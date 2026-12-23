/-
Foam homology without colours.
-/
import Canon.Lemmas.FoamCategories.Lasagna.CircleHomology
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.FoamCategories.Lasagna.FoamChains
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FoamCategories.Lasagna.SphereEvent
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightSplit
import Canon.Models.EmptyTheory
import Canon.Models.FurtherNotions.FoamAlgebra.EmptyClass

/-!
# Foam homology without colours

For `N = 0` a foam with a facet has no colouring, so the homology of every link with a point
vanishes and every movie of a surface with a point has the map zero.
-/

open GlFoam FoamCat Knot
open scoped DirectSum TensorProduct Manifold

noncomputable section

namespace FurtherNotions.FoamAlgebra.NoColours

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (k : Type) [CommRing k]

/-- Without colours a foam with a triangle has the map zero. -/
theorem foamMap_eq_zero {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') (t : Fin W.numTriangles) :
    StateSpace.foamMap 0 ℤ W = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction u using Finsupp.induction_linear with
  | zero => exact (map_zero _)
  | add u v hu hv => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (add_zero _))
  | single F a =>
    have h : (Submodule.Quotient.mk (Finsupp.single F a) : StateSpace 0 ℤ Γ) =
        a • StateSpace.foamClass 0 ℤ F := by
      rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
    refine (congrArg _ h).trans ?_
    rw [map_smul, StateSpace.foamMap_foamClass, StateSpace.foamClass_eq_zero 0 ℤ (F.stack W)
      fun c => ?_, smul_zero, LinearMap.zero_apply]
    have hc := c.2.1 ((F.stack W).toFoam.facet (Fin.natAdd F.numTriangles t))
    have := (F.stack W).thickness_pos ((F.stack W).toFoam.facet (Fin.natAdd F.numTriangles t))
    have h0 : ∀ s : Finset (Fin 0), s.card = 0 := fun s => by simp [Finset.eq_empty_of_isEmpty s]
    rw [h0] at hc
    omega

/-- Without colours a diagram with a segment has no homology. -/
theorem subsingleton_khR {D : DrawnDiagram} (hD : D.IsUncoloured) (e₀ : Fin D.numEdges) :
    Subsingleton (KhR 0 k D) := by
  have hs : ∀ r : D.State, Subsingleton (StateSpace 0 ℤ (D.resolution r)) := fun r => by
    obtain ⟨x, hx⟩ : ∃ x, D.pieceThickness r x ≠ 0 := by
      by_cases h : D.numCrossings = 0
      · refine ⟨.inl e₀, ?_⟩
        have hp : D.IsPlain e₀ := fun c => absurd c.isLt (by omega)
        simp [DrawnDiagram.pieceThickness, hp, hD e₀]
      · refine ⟨.inr (⟨0, Nat.pos_of_ne_zero h⟩, 0), ?_⟩
        rw [pieceThickness_ladder hD]
        simp [ladderLabel]
    obtain ⟨e, -⟩ := D.exists_pieceAt hx
    exact Crossingless.subsingleton_stateSpace 0 ℤ (Γ := D.resolution r) e
      (Nat.pos_of_ne_zero (D.pieceThickness_pieceAt r e))
  have hc : ∀ i, Subsingleton (D.Chain 0 ℤ i) := fun i => ⟨fun x y => funext fun r => (hs r.1).elim _ _⟩
  have h0 : ∀ i, ∀ x : D.SpecialChain 0 ℤ k i, x = 0 := fun i x => by
    have := hc i
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  have hh : ∀ p : ℤ × ℤ, Subsingleton (D.specialHomology 0 ℤ k p.1 p.2 : Type) := fun p =>
    ⟨fun x y => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact congrArg _ (Subtype.ext ((h0 _ _).trans (h0 _ _).symm))⟩
  exact ⟨fun x y => KhR.ext_proj fun i j => (hh (i, j)).elim _ _⟩

variable {k}

/-- A drawn link with a point has no homology without colours. -/
theorem subsingleton_khR_of_nonempty {X : DrawnLink} (h : X.link.carrier ≠ ∅) :
    Subsingleton (KhR 0 k X.diagram) := by
  obtain ⟨-, -, comp, u, -, -, hcov, -⟩ := X.draws
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h
  obtain ⟨i, t, -⟩ := Knot.Link.mem_carrier.1 hx
  exact subsingleton_khR k X.uncoloured (hcov i t).choose

/-- A cobordism between empty links without points between the heights `0` and `1` is empty. -/
theorem carrier_eq_empty {m m' : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (S : LinkCobordism L L') (hL : L.carrier = ∅) (hL' : L'.carrier = ∅)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, (x, t) ∉ S.carrier) : S.carrier = ∅ := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨x, t⟩ hx => ?_
  rcases lt_or_ge t 0 with h0 | h0
  · have := ((hb t (by linarith)).1 x).1 hx
    simp [hL] at this
  rcases lt_or_ge 1 t with h1 | h1
  · have := ((ht t (by linarith)).1 x).1 hx
    simp [hL'] at this
  exact h t ⟨h0, h1⟩ x hx

/-- Without colours a single event with a surface that is not empty has the map zero. -/
theorem event_eq_zero {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
    {f : KhR 0 k X.diagram →ₗ[k] KhR 0 k Y.diagram} (hX : X.link.carrier = ∅)
    (hY : Y.link.carrier = ∅) (hE : E.carrier ≠ ∅)
    (h : IsPlanarEvent 0 k X Y E f ∨ IsMoveEvent 0 k X Y E f ∨ IsFlatEvent 0 k X Y E f) :
    f = 0 := by
  have hn := (EmptyMovie.facts_of_carrier_eq_empty X hX).1
  have traced : ∀ Φ, ¬ IsTracedBy X Y E Φ := fun Φ hΦ =>
    hE (carrier_eq_empty E hX hY fun t ht x hx => by
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hΦ.2 t ht x).1 hx)
      exact absurd i.isLt (by omega))
  rcases h with ⟨-, -, -, Φ, -, -, -, hΦ, -⟩ | ⟨-, -, Φ, -, -, -, hΦ, -⟩ |
    ⟨U, T, d, F, z₀, H, ⟨m, -, -, -, -, -, -, hF⟩, rfl, -, -, -, -, -, hout, hin⟩
  · exact (traced Φ hΦ).elim
  · exact (traced Φ hΦ).elim
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ T.pieces := by
      by_contra hno
      refine hE (carrier_eq_empty E hX hY fun t ht x hx => ?_)
      by_cases hU : planeProj x ∈ X.chart '' U
      · obtain ⟨-, q, -, -, hq⟩ := (hin t ht x hU).1 hx
        obtain ⟨p, hp, -⟩ := Set.mem_iUnion₂.1 hq
        exact hno ⟨p, hp⟩
      · simpa [hX] using (hout t ht x hU).1 hx
    have h0 : ∀ r r', F.component r r' = 0 := fun r r' => by
      by_cases h : SameOuter X.diagram Y.diagram m r r'
      · obtain ⟨W, ⟨hT, -⟩, hW⟩ := (hF r r').2 h
        rw [hT] at hp
        obtain ⟨t, -⟩ := hp
        exact hW.trans (foamMap_eq_zero W t)
      · exact (hF r r').1 h
    have : ∀ i, F.toFun i = 0 := fun i => by
      classical
      refine LinearMap.pi_ext' fun r => LinearMap.ext fun x => funext fun r' => ?_
      obtain ⟨r, hr⟩ := r
      subst hr
      have h := LinearMap.congr_fun (h0 r r'.1) x
      first
        | (rw [GradedChainMap.component, dif_pos r'.2] at h
           first | exact h | (convert h; done))
        | (rw [GradedChainMap.component, dif_pos r'.2.symm] at h
           first | exact h | (convert h; done))
        | simpa [GradedChainMap.component, r'.2] using h
    rw [homologyMap_eq_zero k F this, smul_zero]

/-- **Without colours a movie of a surface that is not empty has the map zero.** -/
theorem movieMap_eq_zero {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR 0 k X.diagram →ₗ[k] KhR 0 k Y.diagram} (hf : IsMovieMap 0 k X Y S f) :
    S.carrier ≠ ∅ → f = 0 := by
  induction hf with
  | @event X Y E S f h hS =>
    intro hS0
    by_cases hX : X.link.carrier = ∅
    · by_cases hY : Y.link.carrier = ∅
      · exact event_eq_zero hX hY (fun h => hS0 ((EmptyMovie.carrier_eq_empty_iff hS).2 h)) h
      · have := subsingleton_khR_of_nonempty (k := k) hY
        exact Subsingleton.elim _ _
    · have := subsingleton_khR_of_nonempty (k := k) hX
      exact Subsingleton.elim _ _
  | @comp X Y Z S₁ S₂ S f g _ _ hS ih₁ ih₂ =>
    intro hS0
    by_cases hY : Y.link.carrier = ∅
    · by_cases h1 : S₁.carrier = ∅
      · by_cases h2 : S₂.carrier = ∅
        · refine absurd ((EmptyMovie.carrier_eq_empty_iff hS).2 ?_) hS0
          show {p | _ ∧ _ ∈ S₁.carrier} ∪ {p | _ ∧ _ ∈ S₂.carrier} = ∅
          simp [h1, h2]
        · rw [ih₂ h2, LinearMap.zero_comp]
      · rw [ih₁ h1, LinearMap.comp_zero]
    · have := subsingleton_khR_of_nonempty (k := k) hY
      rw [Subsingleton.elim f 0, LinearMap.comp_zero]

section Algebra

open Lasagna Lasagna.EmptyTheory

variable (k : Type) [Field k]

/-- The drawn links without points share one class, which spans their homology and is its own
product. -/
theorem exists_class : ∃ (u₀ : KhR 0 k Witness.emptyDiagram) (u : ∀ X : DrawnLink, KhR 0 k X.diagram),
    (∀ a b : k, IsSplitProduct 0 k (a • u₀) (b • u₀) ((a * b) • u₀)) ∧
    ∀ X : DrawnLink, X.link.carrier = ∅ → HEq (u X) u₀ ∧ u X ≠ 0 ∧
      u X ∈ KhR.part 0 k X.diagram (framedDegree 0 X 0) ∧
      KhR.part 0 k X.diagram (framedDegree 0 X 0) ≤ k ∙ u X ∧
      ∀ p, p ≠ 0 → KhR.part 0 k X.diagram (framedDegree 0 X p) = ⊥ := by
  obtain ⟨u₀, hu, hu0, hmul⟩ := exists_emptyClass 0 k
  obtain ⟨w, -, -, hw, hz⟩ : ∃ w ∈ KhR.part 0 k Witness.emptyDiagram (0, 0), w ≠ 0 ∧
      KhR.part 0 k Witness.emptyDiagram (0, 0) ≤ k ∙ w ∧
      ∀ p, p ≠ (0, 0) → ∀ y ∈ KhR.part 0 k Witness.emptyDiagram p, y = 0 :=
    RoundCircle.exists_source_generator 0 k
  have hle : KhR.part 0 k Witness.emptyDiagram (0, 0) ≤ k ∙ u₀ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hw hu)
    have hc0 : c ≠ 0 := fun h => hu0 (by rw [← hc, h, zero_smul])
    exact hw.trans ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2
      ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩))
  have key : ∀ X : DrawnLink, ∃ u : KhR 0 k X.diagram, X.link.carrier = ∅ → HEq u u₀ ∧ u ≠ 0 ∧
      u ∈ KhR.part 0 k X.diagram (framedDegree 0 X 0) ∧
      KhR.part 0 k X.diagram (framedDegree 0 X 0) ≤ k ∙ u ∧
      ∀ p, p ≠ 0 → KhR.part 0 k X.diagram (framedDegree 0 X p) = ⊥ := fun X => by
    by_cases h : X.link.carrier = ∅
    · have hD := (EmptyMovie.facts_of_carrier_eq_empty X h).2
      have hd : ∀ p, framedDegree 0 X p = p := fun p => by
        have : (∑ c, X.diagram.crossingSign c) = 0 := by
          rw [hD]
          exact Finset.sum_eq_zero fun c _ => c.elim0
        simp [framedDegree, this]
      simp only [hd]
      generalize X.diagram = D at hD ⊢
      subst hD
      exact ⟨u₀, fun _ => ⟨HEq.rfl, hu0, hu, hle, fun p hp => eq_bot_iff.2 fun y hy =>
        (Submodule.mem_bot k).2 (hz p hp y hy)⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose u hu using key
  exact ⟨u₀, u, hmul, hu⟩

/-- The class of the empty foam has one product with itself. -/
theorem eq_smul_of_isSplitProduct {D D' D'' : DrawnDiagram} (hD : D = Witness.emptyDiagram)
    (hD' : D' = Witness.emptyDiagram) (hD'' : D'' = Witness.emptyDiagram)
    {u₀ : KhR 0 k Witness.emptyDiagram}
    (hmul : ∀ a b : k, IsSplitProduct 0 k (a • u₀) (b • u₀) ((a * b) • u₀))
    {x : KhR 0 k D} {y : KhR 0 k D'} {w z : KhR 0 k D''} (hx : HEq x u₀) (hy : HEq y u₀)
    (hw : HEq w u₀) {a b : k} (hz : IsSplitProduct 0 k (a • x) (b • y) z) : z = (a * b) • w := by
  subst hD hD' hD''
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hw
  have : IsEmpty (Fin Witness.emptyDiagram.numEdges) := Fin.isEmpty'
  have hs : IsSideBySide Witness.emptyDiagram Witness.emptyDiagram Witness.emptyDiagram :=
    ⟨isEmptyElim, isEmptyElim, rfl, Equiv.equivOfIsEmpty _ _, isEmptyElim, fun _ c => c.elim0⟩
  exact (FurtherProofs.SplitProduct.splitMul_eq 0 k hs isEmptyElim isEmptyElim isEmptyElim
    hz).symm.trans (FurtherProofs.SplitProduct.splitMul_eq 0 k hs isEmptyElim isEmptyElim
      isEmptyElim (hmul a b))

/-- A framed link of the sphere has no point exactly when the link of space below it has none. -/
theorem carrier_eq_empty_iff {n : ℕ} {K : SphereLink}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsVerticalLink K L) : K.carrier = ∅ ↔ L.carrier = ∅ := by
  constructor <;> intro h0 <;> refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  · obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    have : (L.toSphere i t) ∈ K.carrier :=
      ⟨⟨L.toSphere i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩,
        by rw [h.1]; exact ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
    simp [h0] at this
  · obtain ⟨v, hv, -⟩ := hx
    rw [h.1] at hv
    obtain ⟨i, t, -⟩ := hv
    have : L i t ∈ L.carrier := Knot.Link.mem_carrier.2 ⟨i, t, rfl⟩
    simp [h0] at this

/-- **Without colours** the lasagna algebra of the empty link is that of foam homology. -/
theorem isFoamKhRAlgebra_emptyTheory : IsFoamKhRAlgebra (emptyTheory k 0) := by
  obtain ⟨u₀, u, hmul, hu⟩ := exists_class k
  have hmem : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ (p : ℤ × ℤ)
      (x : Part k K p), coefficient k K p x • u X ∈
        KhR.part 0 k X.diagram (framedDegree 0 X p) := fun X K hK p x => by
    by_cases h : p = 0 ∧ K.carrier = ∅
    · obtain ⟨rfl, h⟩ := h
      exact Submodule.smul_mem _ _ (hu X ((carrier_eq_empty_iff hK).1 h)).2.2.1
    · rw [coefficient_of_not k h, zero_smul]
      exact zero_mem _
  let φ : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p : ℤ × ℤ,
      Part k K p →ₗ[k] KhR.part 0 k X.diagram (framedDegree 0 X p) := fun X K hK p =>
    LinearMap.codRestrict _ ((LinearMap.toSpanSingleton k _ (u X)).comp (coefficient k K p))
      (hmem X K hK p)
  have hφ : ∀ X K hK p, Function.Bijective (φ X K hK p) := fun X K hK p => by
    by_cases hX : X.link.carrier = ∅
    · have hK0 := (carrier_eq_empty_iff hK).2 hX
      obtain ⟨-, hu0, -, hle, hp0⟩ := hu X hX
      by_cases hp : p = 0
      · subst hp
        refine ⟨fun x y h => ?_, fun z => ?_⟩
        · have h1 := smul_left_injective k hu0 (congrArg Subtype.val h)
          rw [← scalar_coefficient k K 0 x, ← scalar_coefficient k K 0 y]
          exact congrArg _ h1
        · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle z.2)
          refine ⟨scalar k K 0 c, Subtype.ext ?_⟩
          refine Eq.trans ?_ hc
          exact congrArg (· • u X) (coefficient_scalar k ⟨rfl, hK0⟩ c)
      · refine ⟨fun x y _ => ?_, fun z => ⟨0, ?_⟩⟩
        · rw [← scalar_coefficient k K p x, ← scalar_coefficient k K p y,
            coefficient_of_not k (fun h => hp h.1), coefficient_of_not k (fun h => hp h.1)]
        · exact Subtype.ext ((congrArg Subtype.val (map_zero (φ X K hK p))).trans
            ((Submodule.mem_bot k).1 ((hp0 p hp).le z.2)).symm)
    · have hK0 : ¬ K.carrier = ∅ := fun h => hX ((carrier_eq_empty_iff hK).1 h)
      have := subsingleton_khR_of_nonempty (k := k) hX
      refine ⟨fun x y _ => ?_, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
      rw [← scalar_coefficient k K p x, ← scalar_coefficient k K p y,
        coefficient_of_not k (fun h => hK0 h.2), coefficient_of_not k (fun h => hK0 h.2)]
  have hval : ∀ {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
      {f : KhR 0 k X.diagram →ₗ[k] KhR 0 k Y.diagram}, IsMovieMap 0 k X Y S f →
      X.link.carrier = ∅ → Y.link.carrier = ∅ → S.carrier = ∅ → ∀ c : k,
        f (c • u X) = c • u Y := fun {X Y S f} hf hX hY hS c => by
    rw [map_smul, eq_of_heq ((EmptyMovie.eq_id hf hX hY hS (u X)).trans
      ((hu X hX).1.trans (hu Y hY).1.symm))]
  refine ⟨fun X K hK p => LinearEquiv.ofBijective (φ X K hK p) (hφ X K hK p), ?_, ?_, ?_⟩
  · intro X Y K K' hK hK' g hg hgK G hG h0 h1 S f hS hf p x
    by_cases hY : Y.link.carrier = ∅
    · have hK'0 := (carrier_eq_empty_iff hK').2 hY
      have hK0 : K.carrier = ∅ := by
        rw [OrientedFramedLink.carrier_eq_image hgK] at hK'0
        exact Set.image_eq_empty.1 hK'0
      have hX := (carrier_eq_empty_iff hK).1 hK0
      refine Eq.trans ?_ (hval hf hX hY (carrier_eq_empty S hX hY fun t ht x hx => ?_) _).symm
      · exact congrArg (· • u Y) (coefficient_cast k (rank_eq_of_isMappedTo hgK p) x)
      · have := (hS t ht x).1 hx
        simp [hK0] at this
    · have := subsingleton_khR_of_nonempty (k := k) hY
      exact Subsingleton.elim _ _
  · intro X Y Z L T hX hY hZ E hU hE d v z hz
    by_cases hZ0 : Z.link.carrier = ∅
    · obtain ⟨hX0, hY0⟩ := Set.union_empty_iff.1 (hU.2.2.1.symm.trans hZ0)
      have hE0 : E.surface.carrier = ∅ := hE.2.trans (Set.eq_empty_iff_forall_notMem.2 fun x => by
        rintro ⟨b, p, hp, -⟩
        cases b
        · simp [(carrier_eq_empty_iff hX).2 hX0] at hp
        · simp [(carrier_eq_empty_iff hY).2 hY0] at hp)
      refine Eq.trans ?_ (eq_smul_of_isSplitProduct k (EmptyMovie.facts_of_carrier_eq_empty X hX0).2
        (EmptyMovie.facts_of_carrier_eq_empty Y hY0).2 (EmptyMovie.facts_of_carrier_eq_empty Z hZ0).2
        hmul (hu X hX0).1 (hu Y hY0).1 (hu Z hZ0).1 hz).symm
      refine congrArg (· • u Z) ((coefficient_evaluate k E hE0 d v).trans ?_)
      rw [Fintype.prod_bool, mul_comm]
      rfl
    · have := subsingleton_khR_of_nonempty (k := k) hZ0
      exact Subsingleton.elim _ _
  · intro X Y K K' hK hK' S f E hE hf p x
    by_cases hY : Y.link.carrier = ∅
    · refine (congrArg (· • u Y) (coefficient_value k (N := 0) E (fun _ => p) fun _ => x)).trans ?_
      rw [Fintype.prod_unique]
      show (sign k E.surface * coefficient k K p x) • u Y = f (coefficient k K p x • u X)
      by_cases hX : X.link.carrier = ∅
      · by_cases hS : S.carrier = ∅
        · rw [hval hf hX hY hS, sign, if_pos, one_mul]
          rw [hE.1.2, Set.image_eq_empty, ← Set.subset_empty_iff, ← hS]
          exact fun p hp => hp.1
        · rw [movieMap_eq_zero hf hS, sign, if_neg, zero_mul, zero_smul, LinearMap.zero_apply]
          rw [hE.1.2, Set.image_eq_empty]
          exact fun h => hS (carrier_eq_empty S hX hY fun t ht x hx => by
            have : (x, t) ∈ S.surface := ⟨hx, ht.1, ht.2⟩
            simp [h] at this)
      · have h0 : coefficient k K p x = 0 :=
          coefficient_of_not k (fun h => hX ((carrier_eq_empty_iff hK).1 h.2)) _
        rw [h0, mul_zero, zero_smul, zero_smul, map_zero]
    · have := subsingleton_khR_of_nonempty (k := k) hY
      exact Subsingleton.elim _ _

end Algebra

end FurtherNotions.FoamAlgebra.NoColours

end
