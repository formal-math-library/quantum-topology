/-
Labelled combinatorial 3-manifolds whose 2-cells correspond have the same invariant.
-/
import Canon.Lemmas.PiTensorProduct.MapAlong
import Canon.Lemmas.TuraevViro.CylinderCells.Value

/-!
# Labelled manifolds whose 2-cells correspond

Let the 2-cells on the boundary spheres of two labelled combinatorial 3-manifolds correspond, with
linear maps between their colours that keep the evaluations of the interior 2-cells and the values
of the graphs on the boundary spheres of the 3-cells. Then the vectors of the two manifolds have the
same pairings.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_contractInterior_mapAlong`: the contractions
  correspond.
* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_transfer`: the pairings of
  the vectors of the two manifolds.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

variable {M M' : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
  {o' : M'.EdgeOrientation} {b' : M'.FirstSides} {σ : (Σ p, M.Face p) ≃ Σ p, M'.Face p}
  (hσ : ∀ i, M'.partner b' (σ i) = σ (M.partner b i))

section Contraction

include hσ

/-- Free 2-cells correspond to free 2-cells. -/
theorem partner_apply_eq_self_iff (i : Σ p, M.Face p) :
    M'.partner b' (σ i) = σ i ↔ M.partner b i = i := by
  rw [hσ, σ.apply_eq_iff_eq]

/-- The free 2-cells correspond. -/
def boundaryFaceEquiv : M.BoundaryFace ≃ M'.BoundaryFace :=
  σ.subtypeEquiv fun i => by
    rw [← M.partner_eq_self_iff b, ← M'.partner_eq_self_iff b', partner_apply_eq_self_iff hσ]

/-- Chosen sides of the interior 2-cells correspond to chosen sides. -/
def SideChoice.map (S : M.SideChoice b) : M'.SideChoice b' :=
  ⟨σ.symm ⁻¹' S.chosen, fun i hi => by
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [Set.mem_preimage, σ.symm_apply_apply] at hi
    exact mt (partner_apply_eq_self_iff hσ i).1 (S.partner_ne i hi), fun i hi => by
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [hσ, Set.mem_preimage, Set.mem_preimage, σ.symm_apply_apply, σ.symm_apply_apply]
    exact S.mem_iff i (mt (partner_apply_eq_self_iff hσ i).2 hi)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}

/-- **The contractions over the interior 2-cells correspond**, when linear maps between the colours
of corresponding 2-cells keep the evaluations of the interior 2-cells. -/
theorem dualDistrib_contractInterior_mapAlong
    (U : ∀ i, M.faceColours o b X i →ₗ[k] M'.faceColours o' b' X' (σ i))
    (hU : ∀ (u : ∀ i, M.faceColours o b X i) (u' : ∀ i, M'.faceColours o' b' X' i),
      (∀ i, u' (σ i) = U i (u i)) → ∀ i (h : M.partner b i ≠ i) (h' : M'.partner b' (σ i) ≠ σ i),
        M'.sidePairing o' b' X' k (σ i) h' (u' (σ i)) (u' (M'.partner b' (σ i))) =
          M.sidePairing o b X k i h (u i) (u (M.partner b i)))
    {φ : ∀ t : M.BoundaryFace, Module.Dual k (M.faceColours o b X t.1)}
    {φ' : ∀ t : M'.BoundaryFace, Module.Dual k (M'.faceColours o' b' X' t.1)}
    (hφ : ∀ t u, φ t u = φ' (boundaryFaceEquiv hσ t) (U t.1 u))
    (z : ⨂[k] i : Σ p, M.Face p, M.faceColours o b X i) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ' t)
        (M'.contractInterior b' k o' X' (PiTensorProduct.mapAlong σ U z)) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (M.contractInterior b k o X z) := by
  have := Fintype.ofFinite M.BoundaryFace
  have := Fintype.ofFinite M'.BoundaryFace
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    obtain ⟨u', hu'⟩ := PiTensorProduct.exists_apply_eq σ fun i => U i (u i)
    simp only [map_smul]
    rw [PiTensorProduct.mapAlong_tprod σ U hu', M.contractInterior_tprod b k o X S,
      M'.contractInterior_tprod b' k o' X' (S.map hσ), map_smul, map_smul,
      PiTensorProduct.dualDistrib_apply, PiTensorProduct.dualDistrib_apply]
    refine congrArg _ (congrArg₂ _ ?_ ?_)
    · refine (finprod_eq_of_bijective (fun s : S.chosen =>
        (⟨σ s.1, by
          change σ.symm (σ s.1) ∈ S.chosen
          rw [σ.symm_apply_apply]
          exact s.2⟩ : (S.map hσ).chosen)) ⟨fun s t h => ?_, fun s => ?_⟩ fun s => ?_).symm
      · exact Subtype.ext (σ.injective (congrArg Subtype.val h))
      · exact ⟨⟨σ.symm s.1, s.2⟩, Subtype.ext (σ.apply_symm_apply s.1)⟩
      · exact (hU u u' hu' s.1 _ _).symm
    · refine (Fintype.prod_equiv (boundaryFaceEquiv hσ) _ _ fun t => ?_).symm
      rw [hφ]
      exact congrArg _ (hu' t.1).symm
  | add z z' hz hz' => simp only [map_add, hz, hz']

end Contraction

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}

/-- **Labelled manifolds whose 2-cells correspond have the same pairings.**  Let linear maps `U`
between the colours of corresponding 2-cells keep the evaluations of the interior 2-cells, and let
the maps `T` between the colours seen from outside, dual to them, keep the values of graphs on the
boundary spheres. Then the vectors of the two labelled manifolds have the same pairings with
corresponding colours of the free 2-cells. -/
theorem dualDistrib_labelledInvariant_transfer [hM : Fintype M.Cell] [hM' : Fintype M'.Cell]
    (U : ∀ i, M.faceColours o b X i →ₗ[k] M'.faceColours o' b' X' (σ i))
    (hU : ∀ (u : ∀ i, M.faceColours o b X i) (u' : ∀ i, M'.faceColours o' b' X' i),
      (∀ i, u' (σ i) = U i (u i)) → ∀ i (h : M.partner b i ≠ i) (h' : M'.partner b' (σ i) ≠ σ i),
        M'.sidePairing o' b' X' k (σ i) h' (u' (σ i)) (u' (M'.partner b' (σ i))) =
          M.sidePairing o b X k i h (u i) (u (M.partner b i)))
    (T : ∀ i, M'.outerColours o' b' X' (σ i) → M.outerColours o b X i)
    (hT : ∀ i x u, M.coFaceColours k o b X i.1 i.2 (T i x) u =
      M'.coFaceColours k o' b' X' (σ i).1 (σ i).2 x (U i u))
    (hev : ∀ χ : ∀ i, M'.outerColours o' b' X' i,
      ∏ p, graphEvaluation k (M'.sphere p).mirror (M'.hasGenus_sphere p).mirror
          (mirrorOrientation (M'.sphere p) (o'.onCell p)) (mirrorBase (M'.sphere p) (b'.1 p))
          (M'.cellLabel X' p) (fun f => χ ⟨p, f⟩) =
        ∏ p, graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
          (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
          (M.cellLabel X p) fun f => T ⟨p, f⟩ (χ (σ ⟨p, f⟩)))
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ t, ψ t = T t.1 (ψ' (boundaryFaceEquiv hσ t))) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  have hfin := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  have hfin' := fun i : Σ p, M'.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M'.sphere i.1) (o'.onCell i.1) (b'.1 i.1).1 (M'.cellLabel X' i.1) i.2)
  obtain rfl : hM = Fintype.ofFinite M.Cell := Subsingleton.elim _ _
  obtain rfl : hM' = Fintype.ofFinite M'.Cell := Subsingleton.elim _ _
  let _ := Fintype.ofFinite M.Cell
  let _ := Fintype.ofFinite M'.Cell
  unfold labelledInvariant
  refine Eq.trans (congrArg (fun z => PiTensorProduct.dualDistrib _
    (M'.contractInterior b' k o' X' z)) ?_) (dualDistrib_contractInterior_mapAlong hσ k U hU
      (fun t u => by rw [hψ]; exact hT t.1 _ u) _)
  refine PiTensorProduct.ext_of_pairing fun φ => ?_
  let χ : ∀ i, M'.outerColours o' b' X' i := fun i =>
    (M'.coFaceColours k o' b' X' i.1 i.2).symm (φ i)
  have hφ : φ = fun i => M'.coFaceColours k o' b' X' i.1 i.2 (χ i) :=
    funext fun i => (LinearEquiv.apply_symm_apply _ _).symm
  rw [hφ, PiTensorProduct.dualDistrib_mapAlong σ U (fun i u => hT i (χ (σ i)) u)]
  refine (PiTensorProduct.dualDistrib_sigmaProd _ _).trans
    (Eq.trans ?_ (PiTensorProduct.dualDistrib_sigmaProd _ _).symm)
  refine (Finset.prod_congr rfl fun p _ => M'.cellVector_pairing k o' b' X' p
    fun f => χ ⟨p, f⟩).trans ((hev χ).trans (Finset.prod_congr rfl fun p _ => ?_))
  exact (M.cellVector_pairing k o b X p fun f => T ⟨p, f⟩ (χ (σ ⟨p, f⟩))).symm

end TuraevViro.CombinatorialThreeManifold
