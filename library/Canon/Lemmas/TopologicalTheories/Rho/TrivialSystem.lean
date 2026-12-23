/-
The pairing with trivial coefficient system over a group and over the trivial group.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Pairing
import Canon.Lemmas.TopologicalFour.LTwoSignature.Signature

/-!
# Trivial coefficient systems

With the constant system the cochains with values in `ℂ[Γ]` are the combinations of cochains with
values in `ℂ`, one for each group element, so the signature of the intersection pairing over `Γ`
is the one over the trivial group.

## Main results

* `FarTopology.Rho.hasPairingSignature_trivial`: from the trivial group to `Γ`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour.InfiniteRank
open TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {n : ℕ}

variable (Γ) in
/-- The inclusion of the group algebra of the trivial group. -/
def unitInclusion : MonoidAlgebra ℂ Unit →+* MonoidAlgebra ℂ Γ :=
  MonoidAlgebra.mapDomainRingHom ℂ (1 : Unit →* Γ)

/-- A scalar at the unit. -/
@[simp]
theorem unitInclusion_single (c : ℂ) :
    unitInclusion Γ (MonoidAlgebra.single PUnit.unit c) = MonoidAlgebra.single 1 c :=
  MonoidAlgebra.mapDomain_single

omit [Group Γ] in
/-- An element over the trivial group is a scalar at the unit. -/
theorem eq_single_unit (r : MonoidAlgebra ℂ Unit) :
    r = MonoidAlgebra.single 1 (r.coeff 1) :=
  MonoidAlgebra.coeff_injective (Finsupp.ext fun u => by cases u; simp)

/-- The inclusion commutes with the involutions. -/
theorem unitInclusion_adjointElement (r : MonoidAlgebra ℂ Unit) :
    unitInclusion Γ (adjointElement r) = adjointElement (unitInclusion Γ r) := by
  rw [eq_single_unit r]
  simp [adjointElement_single]

/-- A cochain over the trivial group as one over `Γ`. -/
def includeCochain (φ : singularCochain X (MonoidAlgebra ℂ Unit) n) :
    singularCochain X (MonoidAlgebra ℂ Γ) n :=
  fun σ => unitInclusion Γ (φ σ)

/-- The coordinate of a cochain at a group element. -/
def coordinate (g : Γ) (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    singularCochain X (MonoidAlgebra ℂ Unit) n :=
  fun σ => MonoidAlgebra.single 1 ((φ σ).coeff g)

/-- Inclusion commutes with the untwisted coboundary. -/
theorem equivariantCoboundary_includeCochain (φ : singularCochain X (MonoidAlgebra ℂ Unit) n) :
    equivariantCoboundary (fun _ => (1 : Γ)) (includeCochain φ) =
      includeCochain (equivariantCoboundary (fun _ => (1 : Unit)) φ) := by
  funext σ
  simp [equivariantCoboundary, includeCochain, edgeValue, ← MonoidAlgebra.one_def]

/-- The coordinates commute with the untwisted coboundary. -/
theorem equivariantCoboundary_coordinate (g : Γ)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) n) :
    equivariantCoboundary (fun _ => (1 : Unit)) (coordinate g φ) =
      coordinate g (equivariantCoboundary (fun _ => (1 : Γ)) φ) := by
  funext σ
  simp only [equivariantCoboundary, coordinate, edgeValue, ← MonoidAlgebra.one_def, one_mul,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.single_add]
  congr 1
  rw [← MonoidAlgebra.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd ((i : ℕ) + 1) with h | h <;> simp [h.neg_one_pow]

/-- Inclusion keeps relative cocycles. -/
theorem includeCochain_mem {S : Set X} {φ : singularCochain X (MonoidAlgebra ℂ Unit) 2}
    (hφ : φ ∈ equivariantCocycles (fun _ => (1 : Unit)) S) :
    includeCochain φ ∈ equivariantCocycles (fun _ => (1 : Γ)) S :=
  ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
      rw [includeCochain, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, map_zero], by
    rw [equivariantCoboundary_includeCochain, hφ.2]
    funext σ
    exact map_zero _⟩

/-- The coordinates of relative cocycles are relative cocycles. -/
theorem coordinate_mem {S : Set X} (g : Γ) {φ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hφ : φ ∈ equivariantCocycles (fun _ => (1 : Γ)) S) :
    coordinate g φ ∈ equivariantCocycles (fun _ => (1 : Unit)) S :=
  ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
      simp [coordinate, mem_relativeCochains_iff_forall.1 hφ.1 σ hσ], by
    rw [equivariantCoboundary_coordinate, hφ.2]
    funext σ
    simp [coordinate]⟩

/-- Inclusion keeps the intersection numbers. -/
theorem equivariantPairing_includeCochain (z : singularChain X 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Unit) 2) :
    equivariantPairing (fun _ => (1 : Γ)) z (includeCochain φ) (includeCochain ψ) =
      unitInclusion Γ (equivariantPairing (fun _ => (1 : Unit)) z φ ψ) := by
  simp [equivariantPairing, Finsupp.linearCombination_apply, map_finsuppSum, includeCochain,
    unitInclusion_adjointElement, edgeValue, ← MonoidAlgebra.one_def]

/-- Intersection numbers see finitely many coordinates of the first cochain. -/
theorem exists_finset_equivariantPairing (z : singularChain X 4)
    (φ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    ∃ F : Finset Γ, ∀ ψ, equivariantPairing (fun _ => (1 : Γ)) z φ ψ =
      ∑ g ∈ F, MonoidAlgebra.single g⁻¹ 1 *
        equivariantPairing (fun _ => (1 : Γ)) z (includeCochain (coordinate g φ)) ψ := by
  classical
  set front := fun σ => φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ)
  refine ⟨z.support.biUnion fun σ => (front σ).coeff.support, fun ψ => ?_⟩
  simp only [equivariantPairing, Finsupp.linearCombination_apply, Finsupp.mul_sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  simp only [mul_smul_comm, ← mul_assoc, ← Finset.smul_sum, ← Finset.sum_mul]
  refine congrArg (fun r => z σ • (r * _ * _)) ?_
  set F := z.support.biUnion fun σ => (front σ).coeff.support
  have hsum : front σ =
      ∑ g ∈ F, includeCochain (Γ := Γ) (coordinate g φ)
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ) *
          MonoidAlgebra.single g 1 := by
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    simp [includeCochain, coordinate, MonoidAlgebra.single_mul_single, Finsupp.single_apply,
      front, F]
    intro h
    by_contra hg
    exact hg (h σ (Finsupp.mem_support_iff.1 hσ))
  conv_lhs => rw [show φ _ = front σ from rfl, hsum, ← adjointAddHom_apply, map_sum]
  simp [adjointElement_mul]

/-- **The signature with trivial system** over the trivial group is that over `Γ`. -/
theorem hasPairingSignature_trivial {z : singularChain X 4} {S : Set X}
    (hB : ∀ x y, cocyclePairing (fun _ => (1 : Γ)) z S x y =
      adjointElement (cocyclePairing (fun _ => (1 : Γ)) z S y x))
    {s : ℝ} (h : HasPairingSignature (cocyclePairing (fun _ => (1 : Unit)) z S) s) :
    HasPairingSignature (cocyclePairing (fun _ => (1 : Γ)) z S) s := by
  classical
  obtain ⟨k, y, hy, hs⟩ := h
  let y' : Fin k → equivariantCocycles (fun _ => (1 : Γ)) S :=
    fun i => ⟨includeCochain (y i).1, includeCochain_mem (y i).2⟩
  refine ⟨k, y', fun x => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := exists_finset_equivariantPairing z x.1
    have hg : ∀ g : Γ, ∃ d : Fin k → MonoidAlgebra ℂ Γ,
        ∀ w ∈ equivariantCocycles (fun _ => (1 : Unit)) S,
          equivariantPairing (fun _ => (1 : Γ)) z (includeCochain (coordinate g x.1))
            (includeCochain w) = ∑ i, d i *
              equivariantPairing (fun _ => (1 : Γ)) z (y' i).1 (includeCochain w) := fun g => by
      obtain ⟨r, hr, d, hd⟩ := hy ⟨_, coordinate_mem g x.2⟩
      have hr0 : r.coeff 1 ≠ 0 := fun h0 => hr (by rw [eq_single_unit r, h0]; simp)
      refine ⟨fun i => MonoidAlgebra.single 1 (r.coeff 1)⁻¹ * unitInclusion Γ (d i), fun w hw => ?_⟩
      have h1 := congrArg (unitInclusion Γ) (hd ⟨w, hw⟩)
      simp only [map_mul, map_sum, cocyclePairing, ← equivariantPairing_includeCochain] at h1
      simp only [y', mul_assoc, ← Finset.mul_sum, ← h1]
      rw [eq_single_unit r, unitInclusion_single, ← mul_assoc, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same, inv_mul_cancel₀ hr0, one_mul,
        ← MonoidAlgebra.one_def, one_mul]
    choose d hd using hg
    refine ⟨1, one_ne_zero, fun i => ∑ g ∈ F, MonoidAlgebra.single g⁻¹ 1 * d g i, fun w => ?_⟩
    have key : ∀ g, equivariantPairing (fun _ => (1 : Γ)) z (includeCochain (coordinate g x.1))
        w.1 = ∑ i, d g i * equivariantPairing (fun _ => (1 : Γ)) z (y' i).1 w.1 := fun g => by
      obtain ⟨G, hG⟩ := exists_finset_equivariantPairing z w.1
      have hv : ∀ v : equivariantCocycles (fun _ => (1 : Γ)) S,
          equivariantPairing (fun _ => (1 : Γ)) z v.1 w.1 =
            ∑ h ∈ G, equivariantPairing (fun _ => (1 : Γ)) z v.1
              (includeCochain (coordinate h w.1)) * MonoidAlgebra.single h 1 := fun v => by
        rw [show equivariantPairing (fun _ => (1 : Γ)) z v.1 w.1 =
          adjointElement (equivariantPairing (fun _ => (1 : Γ)) z w.1 v.1) from hB v w, hG,
          ← adjointAddHom_apply, map_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [adjointAddHom_apply, adjointElement_mul, adjointElement_single, map_one, inv_inv]
        exact congrArg (· * _) (hB v ⟨_, includeCochain_mem (coordinate_mem h w.2)⟩).symm
      rw [hv ⟨_, includeCochain_mem (coordinate_mem g x.2)⟩]
      simp only [hv (y' _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hd g _ (coordinate_mem h w.2), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [one_mul, show cocyclePairing (fun _ => (1 : Γ)) z S x w = _ from hF w.1]
    simp only [key, Finset.mul_sum, Finset.sum_mul, mul_assoc, cocyclePairing]
    exact Finset.sum_comm
  · set A : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Unit) :=
      fun i j => cocyclePairing (fun _ => (1 : Unit)) z S (y i) (y j)
    have hA : adjointMatrix A = A := Matrix.ext fun i j => (hs.1 i j).symm
    have hmap := l2Signature_map (1 : Unit →* Γ) (fun _ _ _ => rfl) hA
    have hs0 : l2Signature A = s := l2Signature_eq (Equiv.refl _) hs
    rw [hs0] at hmap
    have hA' : adjointMatrix (A.map (unitInclusion Γ)) = A.map (unitInclusion Γ) := by
      refine Matrix.ext fun i j => ?_
      rw [adjointMatrix_apply, Matrix.map_apply, Matrix.map_apply,
        ← unitInclusion_adjointElement, ← hs.1 i j]
    refine (congrArg (IsL2Signature · s) (Matrix.ext fun i j => ?_)).mpr
      (hmap ▸ isL2Signature_l2Signature hA' (Equiv.refl _))
    simp [y', A, cocyclePairing, equivariantPairing_includeCochain, Matrix.reindex]
    rfl

end FarTopology.Rho
