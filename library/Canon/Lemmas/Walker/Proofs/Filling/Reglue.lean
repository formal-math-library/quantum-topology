/-
The words of a reglued Heegaard splitting.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Surgery
import Canon.Lemmas.StableMappingClass.BirmanCraggs.HomologySphere
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.TwistedWords
import Canon.Lemmas.Walker.Assembly.Words
import Canon.Lemmas.Walker.Proofs.Filling.SmallerDisc

/-!
# The words of a reglued Heegaard splitting

The two handlebodies of a Heegaard splitting are glued again along a map `f` of the surface.  The
pieces form a Heegaard splitting of the new manifold.  A chart whose plane is fixed by `f` remains a
chart adapted to the pieces, and the loops of a marking are carried along by the first piece.  So a
marking of the old splitting gives one of the new splitting: the words in the first handlebody are
kept, and in the second one a loop reads what its image under `f` read before.  The words in the
second handlebody may be carried along by an automorphism of the free group, a change of its
generators.

## Main definition

* `ComparisonTheorems.Walker.gluedChart ψ j₁ j₂`: the chart of the reglued manifold.

## Main results

* `ComparisonTheorems.Walker.isHeegaardSplitting_image`: the Heegaard splitting.
* `ComparisonTheorems.Walker.HasTwistedWords.hasWords`: its words.
-/

open Set Topology Function FundamentalGroup
open Casson.IsCassonOrientation FiniteTypeFoundations.Regluing
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

section Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism that keeps base points gives an isomorphism of fundamental groups. -/
theorem exists_mulEquiv_of_homeomorph (E : X ≃ₜ Y) {x : X} {y : Y} (h : E x = y) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup Y y,
      (∀ (p : Path x x) (q : Path y y), (∀ t, q t = E (p t)) →
        e (fromPath (.mk p)) = fromPath (.mk q)) ∧
      ∀ (w : FundamentalGroup X x) (γ : C(Circle, X)), RepresentsLoop w γ →
        RepresentsLoop (e w) ((E : C(X, Y)).comp γ) := by
  refine ⟨MulEquiv.ofBijective _ (bijective_mapOfEq_of_homotopicRel (E : C(X, Y)) E.symm h
    (E.symm_apply_eq.2 h.symm) (E.symm_comp_toContinuousMap ▸ .refl _)
    (E.toContinuousMap_comp_symm ▸ .refl _)), fun p q hpq => ?_, fun w γ hw => hw.map_of_eq _ h⟩
  refine (mapOfEq_apply _ h _).trans ?_
  show (Path.Homotopic.Quotient.map (.mk p) (E : C(X, Y))).cast h.symm h.symm = .mk q
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hpq t).symm))

/-- A part of an embedded piece of a space and its image. -/
def partHomeomorph {H A : Set X} {B : Set Y} {j : X → Y} (hj : IsEmbedding (H.domRestrict j))
    (hA : A ⊆ H) (hB : j '' A = B) : ↥A ≃ₜ ↥B :=
  (hj.comp (IsEmbedding.inclusion hA)).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [← hB, image_eq_range]; rfl))

end Homeomorph

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {g : ℕ} {H₁ H₂ : Set M} {f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {j₁ j₂ : M → N}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A chart adapted to a splitting, carried along by the reglued pieces. -/
def gluedChart (ψ : EuclideanSpace ℝ (Fin 3) → M) (j₁ j₂ : M → N) (v : EuclideanSpace ℝ (Fin 3)) :
    N :=
  open Classical in if v 2 ≤ 0 then j₁ (ψ v) else j₂ (ψ v)

/-- A chart whose plane is fixed by the gluing map remains adapted to the reglued pieces. -/
theorem isDiscChart_gluedChart (h : IsRegluingData oM H₁ H₂ f oN j₁ j₂)
    (hd : IsDiscChart oM H₁ H₂ ψ) (hf : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ range ψ → f y = y) :
    IsDiscChart oN (j₁ '' H₁) (j₂ '' H₂) (gluedChart ψ j₁ j₂) := by
  obtain ⟨he, h1, h2, hs⟩ := hd
  have hlow : ∀ v, v 2 ≤ 0 → gluedChart ψ j₁ j₂ v = j₁ (ψ v) := fun v hv => if_pos hv
  have hup : ∀ v, 0 ≤ v 2 → gluedChart ψ j₁ j₂ v = j₂ (ψ v) := fun v hv => by
    rcases hv.eq_or_lt with h0 | h0
    · rw [hlow v h0.ge]
      refine (h.glue ⟨ψ v, (h1 v).2 h0.ge, (h2 v).2 hv⟩).trans ?_
      rw [hf _ (mem_range_self v)]
    · exact if_neg (not_le.2 h0)
  have hmem1 : ∀ v, gluedChart ψ j₁ j₂ v ∈ j₁ '' H₁ ↔ v 2 ≤ 0 := fun v => by
    refine ⟨fun hv => not_lt.1 fun h0 => ?_, fun hv => hlow v hv ▸ mem_image_of_mem _ ((h1 v).2 hv)⟩
    rw [hup v h0.le] at hv
    obtain ⟨x, hx, hxv⟩ := h.inter_eq.subset ⟨hv, mem_image_of_mem _ ((h2 v).2 h0.le)⟩
    have := h.injOn_snd (f ⟨x, hx⟩).2.2 ((h2 v).2 h0.le) ((h.glue ⟨x, hx⟩).symm.trans hxv)
    exact h0.not_ge ((h1 v).1 (this ▸ (f ⟨x, hx⟩).2.1))
  have hmem2 : ∀ v, gluedChart ψ j₁ j₂ v ∈ j₂ '' H₂ ↔ 0 ≤ v 2 := fun v => by
    refine ⟨fun hv => not_lt.1 fun h0 => ?_, fun hv => hup v hv ▸ mem_image_of_mem _ ((h2 v).2 hv)⟩
    rw [hlow v h0.le] at hv
    obtain ⟨x, hx, hxv⟩ := h.inter_eq.subset ⟨mem_image_of_mem _ ((h1 v).2 h0.le), hv⟩
    have := h.injOn_fst hx.1 ((h1 v).2 h0.le) hxv
    exact h0.not_ge ((h2 v).1 (this ▸ hx.2))
  have hc : Continuous (gluedChart ψ j₁ j₂) := by
    have hp : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 2 := by fun_prop
    rw [← continuousOn_univ, ← show {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0} ∪ {v | 0 ≤ v 2} = univ
      from eq_univ_of_forall fun v => le_total (v 2) 0]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hp continuous_const)
      (isClosed_le continuous_const hp)
    · exact (h.continuousOn_fst.comp he.continuous.continuousOn fun v hv => (h1 v).2 hv).congr hlow
    · exact (h.continuousOn_snd.comp he.continuous.continuousOn fun v hv => (h2 v).2 hv).congr hup
  have hi : Injective (gluedChart ψ j₁ j₂) := fun v w e => by
    rcases le_total (v 2) 0 with hv | hv
    · have hw : w 2 ≤ 0 := (hmem1 w).1 (e ▸ (hmem1 v).2 hv)
      rw [hlow v hv, hlow w hw] at e
      exact he.injective (h.injOn_fst ((h1 v).2 hv) ((h1 w).2 hw) e)
    · have hw : 0 ≤ w 2 := (hmem2 w).1 (e ▸ (hmem2 v).2 hv)
      rw [hup v hv, hup w hw] at e
      exact he.injective (h.injOn_snd ((h2 v).2 hv) ((h2 w).2 hw) e)
  refine ⟨.of_continuous_injective_isOpenMap hc hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3)) rfl continuous_id
      injective_id (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hc hi), hmem1, hmem2, fun v hv => ?_⟩
  obtain ⟨hs1, hs2⟩ := hs v hv
  have ho : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have hint : ψ v ∈ interior H₁ := mem_interior.2
    ⟨ψ '' {v | v 2 < 0}, image_subset_iff.2 fun w hw => (h1 w).2 (le_of_lt hw),
      he.isOpenMap _ ho, mem_image_of_mem _ hv⟩
  have hev : j₁ ∘ ψ =ᶠ[𝓝 v] gluedChart ψ j₁ j₂ :=
    Filter.eventually_of_mem (ho.mem_nhds hv) fun w hw => (hlow w (le_of_lt hw)).symm
  exact ⟨((h.smooth_fst _ hint).comp v hs1).congr_of_eventuallyEq hev.symm,
    ((h.preservesAt _ hint).comp hs2 ((h.smooth_fst _ hint).mdifferentiableAt (by simp))
      (hs1.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev⟩

/-- The punctured surface of the new chart is the image of that of the old one. -/
theorem image_puncturedSurface (h : IsRegluingData oM H₁ H₂ f oN j₁ j₂)
    (hd : IsDiscChart oM H₁ H₂ ψ) : j₁ '' puncturedSurface H₁ H₂ ψ =
      puncturedSurface (j₁ '' H₁) (j₂ '' H₂) (gluedChart ψ j₁ j₂) := by
  have hS : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0 ∧ ‖v‖ < 1}, ψ v ∈ H₁ ∩ H₂ :=
    fun v hv => ⟨(hd.2.1 v).2 hv.1.le, (hd.2.2.1 v).2 hv.1.ge⟩
  rw [puncturedSurface, puncturedSurface, (h.injOn_fst.mono inter_subset_left).image_sdiff_subset
    (image_subset_iff.2 hS), h.inter_eq, image_image]
  exact congrArg _ (image_congr fun v hv => (if_pos hv.1.le).symm)

section Words

variable {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)} {W : WordPair g}

/-- A marking whose base point and whose plane are fixed by the gluing map gives the words of the
reglued splitting, for any generators of the group of the second handlebody. -/
theorem hasWords_of_isMarking (φ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
    (h : IsRegluingData oM H₁ H₂ f oN j₁ j₂)
    (hm : IsMarking oM H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hf : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∈ range ψ → f y = y) (hx : f ⟨x₀, hx₀⟩ = ⟨x₀, hx₀⟩)
    (hu : ∀ k, x₁.repr (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
        (c k)) = W.u k)
    (hv : ∀ k, ∃ (γ : Path (⟨x₀, hψ⟩ : ↥(puncturedSurface H₁ H₂ ψ)) ⟨x₀, hψ⟩)
        (δ : Path (⟨x₀, hx₀.2⟩ : ↥H₂) ⟨x₀, hx₀.2⟩),
        fromPath (.mk γ) = c k ∧ (∀ t, (δ t : M) = f ⟨γ t, (γ t).2.1⟩) ∧
          φ (x₂.repr (fromPath (.mk δ))) = W.v k)
    (hdet : 0 < W.det) : HasWords oN (j₁ '' H₁) (j₂ '' H₂) W.u W.v := by
  have hP := image_puncturedSurface h hm.1
  let F := partHomeomorph h.isClosedEmbedding_fst.isEmbedding (fun _ hy => hy.1.1) hP
  let E₁ := partHomeomorph h.isClosedEmbedding_fst.isEmbedding subset_rfl rfl
  let E₂ := partHomeomorph h.isClosedEmbedding_snd.isEmbedding subset_rfl rfl
  have hx12 : j₁ x₀ = j₂ x₀ := (h.glue ⟨x₀, hx₀⟩).trans (by rw [hx])
  have hψ' : j₁ x₀ ∈ puncturedSurface (j₁ '' H₁) (j₂ '' H₂) (gluedChart ψ j₁ j₂) :=
    hP ▸ mem_image_of_mem _ hψ
  obtain ⟨e, he, heL⟩ := exists_mulEquiv_of_homeomorph F (x := ⟨x₀, hψ⟩) (y := ⟨j₁ x₀, hψ'⟩) rfl
  obtain ⟨e₁, he₁, -⟩ := exists_mulEquiv_of_homeomorph E₁ (x := ⟨x₀, hx₀.1⟩)
    (y := ⟨j₁ x₀, hψ'.1.1⟩) rfl
  obtain ⟨e₂, he₂, -⟩ := exists_mulEquiv_of_homeomorph E₂ (x := ⟨x₀, hx₀.2⟩)
    (y := ⟨j₁ x₀, hψ'.1.2⟩) (Subtype.ext hx12.symm)
  have hw₁ : ∀ k, (x₁.map e₁).repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨j₁ x₀, hψ'⟩
      (c.map e k)) = W.u k := fun k => by
    obtain ⟨γ, -, hγ, -⟩ := hv k
    have hr : ∀ z, (x₁.map e₁).repr (e₁ z) = x₁.repr z := fun z => by simp [FreeGroupBasis.map]
    rw [← hu k, ← hγ, c.map_apply, ← hγ, he γ (γ.map F.continuous) fun t => rfl]
    exact (congrArg _ (he₁ (γ.map (continuous_inclusion fun _ hy => hy.1.1)) _
      fun t => rfl).symm).trans (hr _)
  let x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥(j₂ '' H₂) ⟨j₁ x₀, hψ'.1.2⟩) :=
    ⟨(x₂.map e₂).repr.trans φ⟩
  have hw₂ : ∀ k, x₂'.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨j₁ x₀, hψ'⟩
      (c.map e k)) = W.v k := fun k => by
    obtain ⟨γ, δ, hγ, hδ, hδv⟩ := hv k
    have hr : ∀ z, x₂'.repr (e₂ z) = φ (x₂.repr z) := fun z => by simp [x₂', FreeGroupBasis.map]
    rw [← hδv, c.map_apply, ← hγ, he γ (γ.map F.continuous) fun t => rfl]
    exact (congrArg _ (he₂ δ _ fun t => Subtype.ext ((h.glue ⟨γ t, (γ t).2.1⟩).trans
      (congrArg j₂ (hδ t).symm))).symm).trans (hr _)
  refine ⟨j₁ x₀, hψ'.1, gluedChart ψ j₁ j₂, hψ', (F : C(_, _)).comp ℓ, c.map e, x₁.map e₁,
    x₂', ⟨isDiscChart_gluedChart h hm.1 hf, fun z => ?_, ?_, ?_⟩, hw₁, hw₂⟩
  · refine (congrArg j₁ (hm.2.1 z)).trans (if_pos ?_).symm
    simp
  · rw [fromPath_symm_polygonLoop, commutatorWord_map]
    exact heL _ _ hm.representsLoop_commutatorWord
  · unfold IsPositiveBasis
    unfold WordPair.det at hdet
    convert hdet using 2
    ext q s
    simp only [homologyMatrix, exponentSum, Matrix.of_apply, hw₁, hw₂, FreeGroup.lift_apply_of]
    rfl

/-- **The words of a reglued Heegaard splitting** are the twisted words of the old one, up to an
automorphism of the group of the second handlebody. -/
theorem HasTwistedWords.hasWords [T2Space M] {v : Fin (2 * g) → FreeGroup (Fin g)}
    (hW : HasTwistedWords oM H₁ H₂ f W.u v) (φ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
    (hφ : ∀ k, φ (v k) = W.v k) (h : IsRegluingData oM H₁ H₂ f oN j₁ j₂) (hdet : 0 < W.det) :
    HasWords oN (j₁ '' H₁) (j₂ '' H₂) W.u W.v := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hfx, hf, hu, hv⟩ := hW
  obtain ⟨ℓ', c', hm', hc'⟩ := exists_isMarking_comp_contraction hm
  refine hasWords_of_isMarking φ h hm' (fun y hy => hf y fun hy' => hy'.2 ?_) hfx (fun k => ?_)
    (fun k => ?_) hdet
  · obtain ⟨v, hv⟩ := hy
    have hv' : ψ (contraction v) = y := hv
    exact ⟨contraction v, ⟨le_antisymm ((hm.1.2.1 _).1 (hv' ▸ y.2.1))
      ((hm.1.2.2.1 _).1 (hv' ▸ y.2.2)), norm_contraction_lt_one v⟩, hv⟩
  · obtain ⟨γ, -, hγ, -⟩ := hv k
    rw [← hu k, hc', ← hγ]
    rfl
  · obtain ⟨γ, δ, hγ, hδ, hδv⟩ := hv k
    exact ⟨γ.map (smallerDiscMap H₁ H₂ ψ).continuous, δ, by rw [hc', ← hγ]; rfl, hδ,
      (congrArg φ hδv).trans (hφ k)⟩

end Words

/-- The reglued pieces of a Heegaard splitting form a Heegaard splitting. -/
theorem isHeegaardSplitting_image [T2Space M] [T2Space N] (h : IsRegluingData oM H₁ H₂ f oN j₁ j₂)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hf : IsHomeomorph f) :
    Manifold3.IsHeegaardSplitting g (j₁ '' H₁) (j₂ '' H₂) := by
  have := StableMappingClass.BirmanCraggs.isHeegaardSplitting_of_isRegluing (ψ := hf.homeomorph) hs
    h.isClosedEmbedding_fst h.isClosedEmbedding_snd
    (by rw [range_domRestrict, range_domRestrict, h.cover]) ?_ h.glue
  · rwa [range_domRestrict, range_domRestrict] at this
  · rw [range_domRestrict, range_domRestrict, h.inter_eq]
    refine Eq.trans ?_ (image_comp j₁ Subtype.val _).symm
    exact congrArg _ (Subtype.image_preimage_coe H₁ H₂).symm

end ComparisonTheorems.Walker

end
