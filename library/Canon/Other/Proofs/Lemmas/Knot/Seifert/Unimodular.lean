import Canon.Other.Proofs.Lemmas.Knot.Linking.GridDuality
import Canon.Other.Proofs.Lemmas.Knot.Seifert.CircleMap
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Complement
import Canon.Other.Proofs.Lemmas.Knot.Seifert.LinkingMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Seifert matrices have unimodular skew part

If the linking map of a basis of loops on a Seifert surface is onto and the difference of the two
push-offs is onto in first homology, then the linking map is bijective and `S - Sᵀ` is unimodular.
The linking map of a basis of loops is onto, by duality for maps to the circle.
-/

noncomputable section

open Matrix Filter Topology
open scoped unitInterval

namespace Canon

/-- Two homomorphisms whose difference is onto, followed by a map onto `ℤⁿ` that turns them into a
matrix and its transpose: the skew part of the matrix is unimodular and the map is bijective. -/
theorem isUnit_det_sub_transpose_of_surjective {H M : Type*} [AddCommGroup H] [AddCommGroup M]
    {n : ℕ} {comb : (Fin n → ℤ) → H} (hcomb : Function.Bijective comb) (A B : H →+ M)
    (hAB : Function.Surjective (A - B : H →+ M)) (Λ : M →+ (Fin n → ℤ))
    (hΛ : Function.Surjective Λ) {S : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ c, Λ (A (comb c)) = S *ᵥ c) (hB : ∀ c, Λ (B (comb c)) = Sᵀ *ᵥ c) :
    IsUnit (S - Sᵀ).det ∧ Function.Bijective Λ := by
  have hD : ∀ c, Λ ((A - B : H →+ M) (comb c)) = (S - Sᵀ) *ᵥ c := fun c => by
    rw [AddMonoidHom.sub_apply, map_sub, hA, hB, sub_mulVec]
  have hsurj : Function.Surjective (S - Sᵀ).mulVec := fun v => by
    obtain ⟨m, rfl⟩ := hΛ v
    obtain ⟨h, rfl⟩ := hAB m
    obtain ⟨c, rfl⟩ := hcomb.2 h
    exact ⟨c, (hD c).symm⟩
  have hu : IsUnit (S - Sᵀ).det :=
    (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 hsurj)
  refine ⟨hu, (injective_iff_map_eq_zero Λ).2 fun m hm => ?_, hΛ⟩
  obtain ⟨h, rfl⟩ := hAB m
  obtain ⟨c, rfl⟩ := hcomb.2 h
  rw [hD] at hm
  have hinj : Function.Injective (S - Sᵀ).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hu)
  have h0 : comb 0 = 0 := by
    obtain ⟨d, hd⟩ := hcomb.2 0
    rw [← hinj (a₁ := d) (a₂ := 0) (by rw [← hD, hd, map_zero, map_zero, mulVec_zero]), hd]
  rw [hinj (a₁ := c) (a₂ := 0) (hm.trans (mulVec_zero _).symm), h0, map_zero]

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L) {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
  (hm : ∀ i t, γ i t ∈ F.carrier)

/-- The linking map of a basis of loops is onto: the degrees of every map of the surface to
`ℝ / ℤ` are the linking numbers of some class of the complement, and every homomorphism of the
first homology of the surface gives such degrees. -/
theorem surjective_linkingVector {x : F.carrier} (h0 : ∀ i, γ i 0 = x)
    (hb : Function.Bijective fun c : Fin n → ℤ =>
      ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))
    (y : ↥F.carrierᶜ) :
    Function.Surjective (F.linkingVector hc hp hm y) := by
  intro v
  let comb : (Fin n → ℤ) →+ AbelianizedFundamentalGroup F.carrier x :=
    { toFun := fun c => ∑ i, c i • F.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
      map_zero' := by simp
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
  let ψ : (Fin n → ℤ) →+ ℤ :=
    { toFun := fun c => c ⬝ᵥ v
      map_zero' := zero_dotProduct v
      map_add' := fun c d => add_dotProduct c d v }
  obtain ⟨f, hf⟩ := F.exists_addCircleMap x
    (ψ.comp (AddEquiv.ofBijective comb hb).symm.toAddMonoidHom)
  obtain ⟨z, hz⟩ := exists_linkingWith_eq F.isCompact F.isPathConnected_compl y f
  refine ⟨z, funext fun i => ?_⟩
  let p : Path x x :=
    { toFun := fun t => ⟨γ i t, hm i t⟩
      continuous_toFun := ((hc i).continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simpa using h0 i)
      target' := Subtype.ext (by simpa [show γ i 1 = γ i 0 by simpa using hp i 0] using h0 i) }
  let g : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => f ⟨γ i t, hm i t⟩,
    f.continuous.comp ((hc i).continuous.subtype_mk _)⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (g 0)
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts g 0 a ha
  have hlift : ∀ t, ((Θ t : ℝ) : AddCircle (1 : ℝ)) = f ⟨γ i t, hm i t⟩ := fun t => congrFun hΘ t
  have h1 := hf p ⟨fun t => Θ t, Θ.continuous.comp continuous_subtype_val⟩ fun t => hlift t
  have hclass : (AddEquiv.ofBijective comb hb).symm (abelianizedClass (FundamentalGroup.fromPath ⟦p⟧)) =
      Pi.single i 1 := by
    rw [AddEquiv.symm_apply_eq]
    simp [comb, AddEquiv.ofBijective_apply, Pi.single_apply, p, loopClass]
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hclass] at h1
  have h2 : (F.linkingVector hc hp hm y z i : ℝ) = Θ 1 - Θ 0 :=
    hz (γ i) (hc i) (hp i) (hm i) Θ Θ.continuous hlift
  simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, single_dotProduct, one_mul,
    ContinuousMap.coe_mk] at h1
  exact_mod_cast h2.trans h1.symm

end SeifertSurface

end Canon
