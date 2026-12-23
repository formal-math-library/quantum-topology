import Canon.AlgebraicGeometry.Spectral.FpqcSheaf
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

universe u

open CategoryTheory Opposite

namespace AdditiveGroupFunctor

/-- The additive group `𝔾_a`: a commutative `k`-algebra `A` goes to its additive group, written
multiplicatively, and an algebra map to the same map on additive groups.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (an algebraic group `G`; here the simplest one).
-/
def Ga (k : CommRingCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- For an fpqc covering presieve `P` of `Spec S`, two elements of `S` with the same image under
every arrow of `P` are equal: the product `∏ᵢ Bᵢ` of a finite jointly surjective flat subfamily
is faithfully flat over `S`, hence `S → ∏ᵢ Bᵢ` is injective.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10 (a quotient stack, whose points are torsors that are fpqc sheaves).
-/
theorem eq_of_mem_fpqcPrecoverage {k : Type u} [CommRing k] {S : CommAlgCat.{u} k}
    {P : Presieve (op S)} (hP : P ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op S))
    {t t' : S} (h : ∀ ⦃Y : (CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ op S), P f → f.unop t = f.unop t') :
    t = t' := by
  obtain ⟨hflat, n, Y, f, hf, hsurj⟩ := hP
  let φ : S →+* ((i : Fin n) → (Y i).unop) := RingHom.pi fun i => (f i).unop.hom.toRingHom
  have hφ : φ.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨?_, ?_⟩
    · let _ : ∀ i, Algebra S (Y i).unop := fun i => (f i).unop.hom.toRingHom.toAlgebra
      have hfl : ∀ i, Module.Flat S (Y i).unop := fun i => hflat (f i) (hf i)
      have h2 : Module.Flat S ((i : Fin n) → (Y i).unop) :=
        Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := S)).symm
      exact h2
    · intro p
      obtain ⟨i, q, hq⟩ := hsurj p
      refine ⟨⟨q.asIdeal.comap (Pi.evalRingHom (fun i => (Y i).unop) i), inferInstance⟩, ?_⟩
      rw [← hq]
      rfl
  exact RingHom.FaithfullyFlat.injective hφ (funext fun i => h (f i) (hf i))

/-- `𝔾_a` (as a functor to sets) is separated for every fpqc covering presieve: a family of
elements over `P` has at most one amalgamation. The uniqueness half of the fpqc sheaf condition.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem isSeparatedFor_Ga (k : CommRingCat.{u}) {S : CommAlgCat.{u} k} {P : Presieve (op S)}
    (hP : P ∈ (CommAlgCat.fpqcPrecoverage k).coverings (op S)) :
    Presieve.IsSeparatedFor (unopUnop _ ⋙ Ga k ⋙ forget GrpCat) P := by
  intro x t₁ t₂ h₁ h₂
  let a₁ : S := Multiplicative.toAdd t₁
  let a₂ : S := Multiplicative.toAdd t₂
  have key : a₁ = a₂ := eq_of_mem_fpqcPrecoverage hP fun Y f hf =>
    congrArg Multiplicative.toAdd ((h₁ f hf).trans (h₂ f hf).symm)
  exact congrArg Multiplicative.ofAdd key

section Descent

open TensorProduct

variable {S : Type*} [CommRing S] {n : ℕ} (B : Fin n → Type*) [∀ i, CommRing (B i)]
  [∀ i, Algebra S (B i)]

/-- On `(∏ Bᵢ) ⊗_S (∏ Bⱼ)`, `(sᵢ ⊗ sⱼ) ∘ (prᵢ ⊗ prⱼ)` (projection, then extension by zero) is
multiplication by `eᵢ ⊗ eⱼ`, `eᵢ = Pi.single i 1`.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem map_single_map_proj (i j : Fin n) (w : (∀ i, B i) ⊗[S] (∀ i, B i)) :
    TensorProduct.map (LinearMap.single S B i) (LinearMap.single S B j)
      (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) w) =
      ((Pi.single i 1 : ∀ i, B i) ⊗ₜ[S] (Pi.single j 1 : ∀ i, B i)) * w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    congr 1
    · funext l
      by_cases hl : l = i
      · subst hl
        simp
      · simp [hl]
    · funext l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', mul_add]

/-- An element of `(∏ Bᵢ) ⊗_S (∏ Bⱼ)` killed by every `prᵢ ⊗ prⱼ` is zero (finite index).
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem eq_zero_of_map_proj (w : (∀ i, B i) ⊗[S] (∀ i, B i))
    (h : ∀ i j, TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) w = 0) : w = 0 := by
  have h1 : (1 : (∀ i, B i) ⊗[S] (∀ i, B i)) =
      ∑ i, ∑ j, (Pi.single i 1 : ∀ i, B i) ⊗ₜ[S] (Pi.single j 1 : ∀ i, B i) := by
    rw [Algebra.TensorProduct.one_def]
    have hs : (1 : ∀ i, B i) = ∑ i, (Pi.single i 1 : ∀ i, B i) :=
      (Finset.univ_sum_single (1 : ∀ i, B i)).symm
    conv_lhs => rw [hs]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
  calc w = 1 * w := (one_mul w).symm
    _ = ∑ i, ∑ j, ((Pi.single i 1 : ∀ i, B i) ⊗ₜ[S] (Pi.single j 1 : ∀ i, B i)) * w := by
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← map_single_map_proj, h i j, map_zero]

/-- Descent of an element along a faithfully flat `S → ∏ Bᵢ` (finite index): a family `b` with
`bᵢ ⊗ 1 = 1 ⊗ bⱼ` in every `Bᵢ ⊗_S Bⱼ` comes from `S`. The existence half of the sheaf condition
of `𝔾_a` for the finite subfamily of an fpqc covering; the passage from a compatible family over a
covering presieve to these equations is not in this file.
See more: Ben-Zvi, Brochier, Jordan, Integrating quantum groups over surfaces, §1.3.3, unnumbered,
pdf p. 10.
-/
theorem exists_algebraMap_eq [Module.FaithfullyFlat S (∀ i, B i)] (b : ∀ i, B i)
    (hb : ∀ i j, (b i ⊗ₜ[S] (1 : B j)) = ((1 : B i) ⊗ₜ[S] b j)) :
    ∃ t : S, algebraMap S (∀ i, B i) t = b := by
  have he := (Algebra.IsEffective.of_faithfullyFlat (R := S)
    (S := ∀ i, B i)).eqLocus_includeLeft_includeRight
  have hmem : b ∈ Set.range (algebraMap S (∀ i, B i)) := by
    rw [← he]
    show b ⊗ₜ[S] (1 : ∀ i, B i) = (1 : ∀ i, B i) ⊗ₜ[S] b
    rw [← sub_eq_zero]
    refine eq_zero_of_map_proj B _ fun i j => ?_
    rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, sub_eq_zero]
    exact hb i j
  exact hmem

end Descent

end AdditiveGroupFunctor
