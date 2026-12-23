/-
The functional of a band after the map of a cobordism, along the steps of the class step.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.Avoiding
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.FlipRealised
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeRealised
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.SplitBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.StepEnds
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.ClassStep
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.MapInvariance

/-!
# The value of a band is kept by the steps

Let a spine be given by pairs of labels in a set `P` and a rim by pairs of labels.  That a
labelled triangulation has a band there whose functional, after the map of every triangulated
cobordism from a chord-free triangulation, has given values is kept by flips and merges off the
spine.

## Main definitions

* `labelledEdges`: the edges with given labels.
* `HasBandValue`: the band and the values of its functional.

## Main results

* `isFlipStable_hasBandValue`, `isMergeStable_hasBandValue`: the values are kept by the steps.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {V : Type*}

/-- The edges whose labels are a pair in `ΓV`. -/
def labelledEdges {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) (ρ : Fin n → V)
    (ΓV : Set (V × V)) : Set K.OrdEdge :=
  {e | (ρ e.1.1, ρ e.1.2) ∈ ΓV}

open Classical in
/-- **Labelled edges through a bistellar move off the spine.** -/
theorem IsBistellar.renamedEdges_labelledEdges {n n' : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {K' : PreAbstractSimplicialComplex (Fin n')}
    {A B : Finset (Fin n)} {φ : Fin n' → Fin n} (h : IsBistellar K K' A B φ) {ρ : Fin n → V}
    {ΓV : Set (V × V)} {P : Set V} (hP : ΓV ⊆ P ×ˢ P) (hA : A.card ≤ 2 → ∃ i ∈ A, ρ i ∉ P) :
    renamedEdges K' φ (labelledEdges K ρ ΓV) = labelledEdges K' (ρ ∘ φ) ΓV := by
  ext e
  refine ⟨fun ⟨e₀, he₀, h₁, h₂⟩ => ?_, fun he => ?_⟩
  · show (ρ (φ e.1.1), ρ (φ e.1.2)) ∈ ΓV
    rwa [h₁, h₂]
  have himg : ({e.1.1, e.1.2} : Finset (Fin n')).image φ = {φ e.1.1, φ e.1.2} := by simp
  rcases h.mem_or_subset e.2.2 with ⟨hm, -⟩ | ⟨hsub, -⟩
  · exact ⟨⟨(φ e.1.1, φ e.1.2), h.strictMono e.2.1, himg ▸ hm⟩, he, rfl, rfl⟩
  · rw [himg] at hsub
    obtain ⟨i, hi, hiP⟩ := hA ((Finset.card_le_card hsub).trans Finset.card_le_two)
    have hi' := hsub hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    exact absurd (hi'.elim (fun e' => e' ▸ (hP he).1) fun e' => e' ▸ (hP he).2) hiP

/-- An edge at a vertex whose label is off the spine is off the labelled spine. -/
theorem edge_notMem_labelledEdges {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {ρ : Fin n → V} {ΓV : Set (V × V)} {P : Set V} (hP : ΓV ⊆ P ×ˢ P) {y : K.Dart}
    (hy : ρ y.1.1 ∉ P ∨ ρ y.1.2 ∉ P) : Dart.edge y ∉ labelledEdges K ρ ΓV := fun h => by
  have h' := hP h
  rcases lt_or_gt_of_ne y.2.1 with hlt | hlt
  · rw [show (Dart.edge y).1 = y.1 from congrArg Subtype.val (dif_pos hlt)] at h'
    exact hy.elim (fun e => e h'.1) fun e => e h'.2
  · rw [show (Dart.edge y).1 = (y.1.2, y.1.1) from
      congrArg Subtype.val (dif_neg hlt.not_gt)] at h'
    exact hy.elim (fun e => e h'.2) fun e => e h'.1

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} (W : TwoBordism S₀ S)
  (T₀ : SurfaceTriangulation reversed S₀ p)
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} (Sh : BandShape C Rm ι'') [Fintype ι''] (σ : ι'' → ι)
  (ΓV : Set (V × V)) (jV : Rm → V × V)
  (F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k))

/-- The labelled triangulation has a band of the shape `Sh` with the labels of the spine and of
the rim, and the functional of the band after the map of every triangulated cobordism from `T₀`
has the values `F₀`. -/
def HasBandValue (T : SurfaceTriangulation reversed S p)
    (ρ : Fin T.triangulation.numVertices → V) : Prop :=
  ∃ (j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) j
      fun i => Sum.inr (σ i))
    (hs : h.cutRim.IsCutSphere k C T.closure.orientation T.closure.base),
    (∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b) ∧ Nonempty (CobordismTriangulation W T₀ T) ∧
      ∀ (K : CobordismTriangulation W T₀ T) gr θ,
        (h.bandFunctional hs gr θ r.1 D.1⁻¹).comp (K.relative.map k Y r D) = F₀ gr θ

variable {W T₀ Y r D Sh σ ΓV jV F₀} [LinearOrder V] [Fintype ι] {P : Set V}

open Classical in
/-- **The value of a band is kept by flips off the spine.** -/
theorem isFlipStable_hasBandValue (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree) (hP : ΓV ⊆ P ×ˢ P) :
    IsFlipStable (HasBandValue W T₀ Y r D Sh σ ΓV jV F₀) P := by
  intro T T' ρ φ a b c d _ h hpoint hab hcd ⟨j, hband, hs, hj, ⟨K⟩, hval⟩
  obtain ⟨K₁, hK₁⟩ := exists_avoiding K hT₀
  obtain ⟨K', f, j', h', hs', -, -, -, -, -, hj', hF⟩ := h.exists_band_realisation K₁
    (fun y hy hy' => hpoint y hy hy')
    (by simpa using hK₁ {c, d} (Finset.insert_nonempty _ _) h.edge_notMem) Y hband hs
    (fun y hy => edge_notMem_labelledEdges hP (by rw [hy]; exact hab)) r D
  have hset := h.isBistellar.renamedEdges_labelledEdges (ρ := ρ) hP fun _ => hcd.elim
    (fun e => ⟨c, by simp, e⟩) fun e => ⟨d, by simp, e⟩
  revert h' hs' hF
  rw [hset]
  intro h' hs' hF
  refine ⟨j', h', hs', fun b => ?_, ⟨K'⟩, fun K₂ gr θ => ?_⟩
  · rw [← hj b]
    exact Prod.ext (congrArg ρ (hj' b).1) (congrArg ρ (hj' b).2)
  · rw [TVInvariance.map_eq_map Y r D hD K₂ K', hF gr θ, hval K₁]

open Classical in
/-- **The value of a band is kept by merges of a vertex off the spine, both ways.** -/
theorem isMergeStable_hasBandValue (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree) (hP : ΓV ⊆ P ×ˢ P) :
    IsMergeStable (HasBandValue W T₀ Y r D Sh σ ΓV jV F₀) P := by
  intro T T' ρ φ a b c x _ h _ hpos hdisc hpoint hx
  have hpos' : ∀ t : Fin 3 → Fin T'.triangulation.numVertices, StrictMono t →
      Finset.univ.image (φ ∘ t) ∈ T.triangulation.complex.faces →
        (T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) t ↔
          T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) (φ ∘ t)) :=
    fun t _ => hpos t
  have hΓ : ∀ y : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, y.1.1 = x →
      T.closure.toMap.edge y ∉ labelledEdges _ ρ ΓV := fun y hy =>
    edge_notMem_labelledEdges hP (Or.inl (by rw [hy]; exact hx))
  have hset := h.renamedEdges_labelledEdges (ρ := ρ) hP fun hcard => by
    obtain ⟨hab, hac, -, hbc, -, -⟩ := h.merge_ne
    simp [hab, hac, hbc] at hcard
  -- one step from the larger surface
  have key : ∀ (K : CobordismTriangulation W T₀ T)
      {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
      (hband : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base
        (T.closure.colours Y) (labelledEdges _ ρ ΓV) j fun i => Sum.inr (σ i))
      (hs : hband.cutRim.IsCutSphere k C T.closure.orientation T.closure.base),
      ∃ (j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
        (h' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
          (T'.closure.colours Y) (labelledEdges _ (ρ ∘ φ) ΓV) j' fun i => Sum.inr (σ i))
        (hs' : h'.cutRim.IsCutSphere k C T'.closure.orientation T'.closure.base),
        (∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2) ∧
        Nonempty (CobordismTriangulation W T₀ T') ∧
        ∀ (K' : CobordismTriangulation W T₀ T') gr θ,
          (h'.bandFunctional hs' gr θ r.1 D.1⁻¹).comp (K'.relative.map k Y r D) =
            (hband.bandFunctional hs gr θ r.1 D.1⁻¹).comp (K.relative.map k Y r D) := by
    intro K j hband hs
    obtain ⟨K₁, hK₁⟩ := exists_avoiding K hT₀
    obtain ⟨K', f, j', h', hs', -, -, -, -, -, hj', hF⟩ := h.exists_band_merge_realisation K₁
      (fun y hy hy' => hpoint y hy hy') (hK₁ {a, b, c} (Finset.insert_nonempty _ _) h.notMem)
      hpos' hdisc Y hband hs hΓ r D (categoryDim_ne_zero k D.2 hD)
    revert h' hs' hF
    rw [hset]
    intro h' hs' hF
    refine ⟨j', h', hs', hj', ⟨K'⟩, fun K₂ gr θ => ?_⟩
    rw [TVInvariance.map_eq_map Y r D hD K₂ K', TVInvariance.map_eq_map Y r D hD K K₁, hF gr θ]
  constructor
  · rintro ⟨j, hband, hs, hj, ⟨K⟩, hval⟩
    obtain ⟨j', h', hs', hj', hne, hF⟩ := key K hband hs
    refine ⟨j', h', hs', fun b => ?_, hne, fun K' gr θ => (hF K' gr θ).trans (hval K gr θ)⟩
    rw [← hj b]
    exact Prod.ext (congrArg ρ (hj' b).1) (congrArg ρ (hj' b).2)
  · rintro ⟨j₂, h₂, hs₂, hj₂, ⟨K₂⟩, hval⟩
    obtain ⟨K⟩ := h.exists_merge_source (fun y hy hy' => hpoint y hy hy') K₂
    have split : ∀ Γ', renamedEdges T'.triangulation.complex.toPreAbstractSimplicialComplex φ
        (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) = Γ' →
        ∀ (h'' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
          (T'.closure.colours Y) Γ' j₂ fun i => Sum.inr (σ i)),
        h''.cutRim.IsCutSphere k C T'.closure.orientation T'.closure.base →
        ∃ (j : Rm → _) (hband : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base
          (T.closure.colours Y) (labelledEdges _ ρ ΓV) j fun i => Sum.inr (σ i)),
          hband.cutRim.IsCutSphere k C T.closure.orientation T.closure.base ∧
            ∀ b, φ (j₂ b).1.1 = (j b).1.1 ∧ φ (j₂ b).1.2 = (j b).1.2 := by
      rintro _ rfl h'' hs''
      exact h.exists_band_split (S := T.closure) (S' := T'.closure)
        (categoryDim_ne_zero k D.2 hD) hpos' hdisc Y hΓ h'' hs''
    obtain ⟨j, hband, hs, hlab⟩ := split _ hset h₂ hs₂
    refine ⟨j, hband, hs, fun b => ?_, ⟨K⟩, fun K gr θ => ?_⟩
    · rw [← hj₂ b]
      exact Prod.ext (congrArg ρ (hlab b).1.symm) (congrArg ρ (hlab b).2.symm)
    obtain ⟨j', h', hs', hj', -, hF⟩ := key K hband hs
    obtain rfl : j' = j₂ := funext fun b => Subtype.ext (Prod.ext
      (h.strictMono.injective ((hj' b).1.trans (hlab b).1.symm))
      (h.strictMono.injective ((hj' b).2.trans (hlab b).2.symm)))
    exact ((hF K₂ gr θ).symm.trans (hval K₂ gr θ))

end ShortProofs.TuraevViroExtended
