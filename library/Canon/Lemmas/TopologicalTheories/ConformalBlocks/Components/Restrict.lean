/-
Marked points on an open and closed part of a Riemann surface.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reindex
import Canon.Lemmas.ConformalBlock.Factorisation.Separating
import Canon.Lemmas.ConformalBlock.Sugawara.ConformalRelations
import Canon.Lemmas.Knot.SeifertOpens

/-!
# Marked points on the parts of a clopen decomposition

A Riemann surface which is the disjoint union of two open sets `U` and `V` has as functions the
pairs of functions of `U` and of `V`.  So if the points labelled by the left part of `κ₁ ⊕ κ₂` lie
in `U` and those of the right part in `V`, the tuples of expansions are the pairs of tuples of
the parts, and the coinvariants of modules are the tensor product of those of the parts.

## Main definitions

* `FarTopology.ConformalBlocks.restrictPart`: the points of an open part, with their coordinates.
* `FarTopology.ConformalBlocks.coinvariantsSplitEquiv`: the coinvariants of a disjoint union.

## Main results

* `FarTopology.ConformalBlocks.mem_expansions_split_iff`: the expansions of a disjoint union.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open CFT LieAlgebra

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι κ : Type*} (U : TopologicalSpace.Opens X)

omit [RiemannSurface X] in
/-- Differentiability on an open part is differentiability on the surface. -/
theorem mdifferentiableAt_comp_val_iff {f : X → ℂ} {x : U} :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : U => f y) x ↔ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val f x).symm

/-- The marked points with given labels in an open part, with the coordinates restricted. -/
def restrictPart (P : InsertionData X ι) (f : κ ↪ ι) (hf : ∀ k, P.point (f k) ∈ U) :
    InsertionData U κ :=
  ⟨(⟨fun k => ⟨P.point (f k), hf k⟩, fun k l h =>
      f.injective (P.point_injective (congrArg Subtype.val h))⟩,
    fun k => (P.coord (f k)).subtypeRestr ⟨⟨P.point (f k), hf k⟩⟩),
    fun k => ⟨Manifold.subtypeRestr_mem_maximalAtlas (P.2 (f k)).1 _,
      by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact (P.2 (f k)).2.1,
      (congrFun (OpenPartialHomeomorph.subtypeRestr_coe _ _) _).trans (P.2 (f k)).2.2⟩⟩

variable (P : InsertionData X ι) (f : κ ↪ ι) (hf : ∀ k, P.point (f k) ∈ U)

/-- The inverse coordinates of the part are those of the surface, near zero. -/
theorem eventually_coord_symm_restrictPart (k : κ) :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      (((restrictPart U P f hf).coord k).symm s : X) = (P.coord (f k)).symm s := by
  obtain ⟨-, hsrc, hzero⟩ := (restrictPart U P f hf).2 k
  filter_upwards [((restrictPart U P f hf).coord k).open_target.mem_nhds
    (hzero ▸ ((restrictPart U P f hf).coord k).map_source hsrc)] with s hs
  exact (P.coord (f k)).subtypeRestr_symm_apply _ hs

/-- A series is an expansion at a point of the part exactly when it is one on the surface. -/
theorem isExpansionAtZero_restrictPart_iff {F : X → ℂ} {G : U → ℂ} (hFG : ∀ y : U, F y = G y)
    (k : κ) {c : LaurentSeries ℂ} :
    c.IsExpansionAtZero (G ∘ ((restrictPart U P f hf).coord k).symm) ↔
      c.IsExpansionAtZero (F ∘ (P.coord (f k)).symm) := by
  have h : G ∘ ((restrictPart U P f hf).coord k).symm =ᶠ[𝓝[≠] (0 : ℂ)]
      F ∘ (P.coord (f k)).symm := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_coord_symm_restrictPart U P f hf k)]
      with s hs
    rw [comp_apply, comp_apply, ← hs, hFG]
  exact ⟨fun hc => hc.of_eventuallyEq h, fun hc => hc.of_eventuallyEq h.symm⟩

section Split

variable (V : TopologicalSpace.Opens X) (hUV : IsCompl (U : Set X) V) {κ₁ κ₂ : Type*}
  (e : κ₁ ⊕ κ₂ ≃ ι) (hU : ∀ k, P.point (e (.inl k)) ∈ U) (hV : ∀ k, P.point (e (.inr k)) ∈ V)

/-- The left points. -/
abbrev leftPart : InsertionData U κ₁ :=
  restrictPart U P ⟨fun k => e (.inl k), e.injective.comp Sum.inl_injective⟩ hU

/-- The right points. -/
abbrev rightPart : InsertionData V κ₂ :=
  restrictPart V P ⟨fun k => e (.inr k), e.injective.comp Sum.inr_injective⟩ hV

include hUV in
/-- **The functions of a disjoint union are the pairs of functions of the parts.** -/
theorem mem_expansions_split_iff {c : ι → LaurentSeries ℂ} :
    c ∈ P.expansions ↔ (fun k => c (e (.inl k))) ∈ (leftPart U P e hU).expansions ∧
      (fun k => c (e (.inr k))) ∈ (rightPart P V e hV).expansions := by
  classical
  have hnot : ∀ x : X, x ∉ U → x ∈ V := fun x hx => hUV.compl_eq.subset hx
  have hdisj : ∀ x : X, x ∈ U → x ∉ V := fun x hx hx' => Set.disjoint_left.1 hUV.disjoint hx hx'
  constructor
  · rintro ⟨F, hF, hc⟩
    refine ⟨⟨fun y => F y, fun p hp => (mdifferentiableAt_comp_val_iff U).2 (hF _ ?_), fun k =>
        (isExpansionAtZero_restrictPart_iff U P _ hU (fun _ => rfl) k).2 (hc _)⟩,
      ⟨fun y => F y, fun p hp => (mdifferentiableAt_comp_val_iff V).2 (hF _ ?_), fun k =>
        (isExpansionAtZero_restrictPart_iff V P _ hV (fun _ => rfl) k).2 (hc _)⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨k | k, rfl⟩ := e.surjective i
      · exact hp ⟨k, Subtype.ext hi⟩
      · exact hdisj _ p.2 (hi ▸ hV k)
    · rintro ⟨i, hi⟩
      obtain ⟨k | k, rfl⟩ := e.surjective i
      · exact hdisj _ (hU k) (hi.symm ▸ p.2)
      · exact hp ⟨k, Subtype.ext hi⟩
  · rintro ⟨⟨G₁, hG₁, hc₁⟩, G₂, hG₂, hc₂⟩
    let F : X → ℂ := fun x => if h : x ∈ U then G₁ ⟨x, h⟩ else G₂ ⟨x, hnot x h⟩
    have hFU : ∀ y : U, F y = G₁ y := fun y => dif_pos y.2
    have hFV : ∀ y : V, F y = G₂ y := fun y => dif_neg fun h => hdisj _ h y.2
    refine ⟨F, fun p hp => ?_, fun i => ?_⟩
    · by_cases h : p ∈ U
      · refine (mdifferentiableAt_comp_val_iff U (f := F) (x := ⟨p, h⟩)).1 ?_
        rw [show (fun y : U => F y) = G₁ from funext hFU]
        exact hG₁ _ fun ⟨k, hk⟩ => hp ⟨e (.inl k), congrArg Subtype.val hk⟩
      · refine (mdifferentiableAt_comp_val_iff V (f := F) (x := ⟨p, hnot p h⟩)).1 ?_
        rw [show (fun y : V => F y) = G₂ from funext hFV]
        exact hG₂ _ fun ⟨k, hk⟩ => hp ⟨e (.inr k), congrArg Subtype.val hk⟩
    · obtain ⟨k | k, rfl⟩ := e.surjective i
      · exact (isExpansionAtZero_restrictPart_iff U P
          ⟨fun k => e (.inl k), e.injective.comp Sum.inl_injective⟩ hU hFU k).1 (hc₁ k)
      · exact (isExpansionAtZero_restrictPart_iff V P
          ⟨fun k => e (.inr k), e.injective.comp Sum.inr_injective⟩ hV hFV k).1 (hc₂ k)

include hUV in
/-- The expansions of a disjoint union as tuples on a disjoint union of labels. -/
theorem expansions_reindex_eq_sumTuples :
    (P.reindex e).expansions =
      sumTuples (leftPart U P e hU).expansions (rightPart P V e hV).expansions :=
  Submodule.ext fun c => by
    rw [P.mem_expansions_reindex, mem_expansions_split_iff U P V hUV e hU hV, mem_sumTuples]
    simp only [Equiv.symm_apply_apply, comp_def]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {b : LinearMap.BilinForm ℂ g}
  {hb : b.lieInvariant g} {hbs : b.IsSymm} {ℓ : ℂ} [Fintype ι] [DecidableEq ι]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hb hbs ℓ (H i))

omit [DecidableEq ι] in
/-- The relations of relabelled tuples are the relabelled relations. -/
theorem map_reindex_tupleRelations {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (u : ι' ≃ ι)
    [DecidableEq ι] {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    {E' : Submodule ℂ (ι' → LaurentSeries ℂ)}
    (hE : ∀ c, c ∈ E' ↔ (fun i => c (u.symm i)) ∈ E) :
    (tupleRelations ρ E).map (PiTensorProduct.reindex ℂ H u.symm).toLinearMap =
      tupleRelations (fun k => ρ (u k)) E' := by
  rw [tupleRelations, tupleRelations, Submodule.map_span]
  refine congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨c, hc, x, v, rfl⟩, rfl⟩
    exact ⟨fun k => c (u k), (hE _).2 (by simpa using hc), x, _,
        (tupleAction_reindex ρ u c x v).symm⟩
  · rintro ⟨c, hc, x, v, rfl⟩
    obtain ⟨v, rfl⟩ := (PiTensorProduct.reindex ℂ H u.symm).surjective v
    refine ⟨_, ⟨fun i => c (u.symm i), (hE c).1 hc, x, v, rfl⟩, ?_⟩
    simpa using (tupleAction_reindex ρ u (fun i => c (u.symm i)) x v).symm

include hUV in
/-- The relations of a disjoint union, relabelled. -/
theorem map_conformalRelations_split :
    (conformalRelations P ρ).map (PiTensorProduct.reindex ℂ H e.symm).toLinearMap =
      tupleRelations (fun k => ρ (e k))
        (sumTuples (leftPart U P e hU).expansions (rightPart P V e hV).expansions) := by
  rw [conformalRelations_eq_tupleRelations]
  exact map_reindex_tupleRelations ρ e fun c => by
    rw [← expansions_reindex_eq_sumTuples U P V hUV e hU hV, P.mem_expansions_reindex]

/-- **Coinvariants of a disjoint union**: those of the parts, tensored. -/
def coinvariantsSplitEquiv :
    ((⨂[ℂ] i, H i) ⧸ conformalRelations P ρ) ≃ₗ[ℂ]
      ((⨂[ℂ] k, H (e (.inl k))) ⧸
          tupleRelations (fun k => ρ (e (.inl k))) (leftPart U P e hU).expansions) ⊗[ℂ]
        ((⨂[ℂ] k, H (e (.inr k))) ⧸
          tupleRelations (fun k => ρ (e (.inr k))) (rightPart P V e hV).expansions) :=
  (Submodule.Quotient.equiv _ _ (PiTensorProduct.reindex ℂ H e.symm)
    (map_conformalRelations_split U P V hUV e hU hV ρ)).trans
    (sumQuotientEquiv _ _ fun k => ρ (e k))

/-- The equivalence on the class of a pure tensor. -/
theorem coinvariantsSplitEquiv_mk (v : ∀ i, H i) :
    coinvariantsSplitEquiv U P V hUV e hU hV ρ (Submodule.Quotient.mk (PiTensorProduct.tprod ℂ v)) =
      Submodule.Quotient.mk (PiTensorProduct.tprod ℂ fun k => v (e (.inl k))) ⊗ₜ
        Submodule.Quotient.mk (PiTensorProduct.tprod ℂ fun k => v (e (.inr k))) := by
  rw [coinvariantsSplitEquiv, LinearEquiv.trans_apply]
  refine (congrArg (fun t => sumQuotientEquiv _ _ (fun k => ρ (e k)) (Submodule.Quotient.mk t))
    ((PiTensorProduct.reindex_tprod (R := ℂ) (s := H) e.symm v).trans ?_)).trans
    (sumQuotientEquiv_mk (E₁ := (leftPart U P e hU).expansions)
      (E₂ := (rightPart P V e hV).expansions) _ _ _)
  rw [PiTensorProduct.tmulEquivDep_apply]
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun k => by cases k <;> rfl)

end Split

end FarTopology.ConformalBlocks

end
