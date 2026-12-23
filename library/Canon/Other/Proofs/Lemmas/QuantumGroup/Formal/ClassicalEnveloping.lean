import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# The classical limit is the enveloping algebra

For a Cartan datum the classical limit of the quantum group over formal power series, presented by
generators and relations as an associative algebra, is the enveloping algebra of the Lie algebra
presented by Serre's relations.

## Main definitions

* `Canon.FormalQuantumGroup.Classical.serreGen`: the generators of Serre's Lie algebra.
* `Canon.FormalQuantumGroup.Classical.envelopingEquiv`: the isomorphism.
-/

noncomputable section

namespace Canon.FormalQuantumGroup.Classical

open CartanMatrix ExpAdjoint LieSubmodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (D : CartanDatum I) (k : Type*) [CommRing k]

/-- The quotient map from the free Lie algebra. -/
def serreMk : FreeLieAlgebra k (Generators I) →ₗ⁅k⁆ D.lieAlgebra k :=
  { (Relations.toIdeal k (Matrix.of D.a)).toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }

/-- The image of a generator in Serre's Lie algebra. -/
def serreGen (x : Generators I) : D.lieAlgebra k := serreMk D k (FreeLieAlgebra.of k x)

variable {D k}

/-- The relations hold in Serre's Lie algebra. -/
theorem serreMk_rel {x : FreeLieAlgebra k (Generators I)}
    (h : x ∈ Relations.toSet k (Matrix.of D.a)) : serreMk D k x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (subset_lieSpan h)

/-- `[h_i, h_j] = 0`. -/
theorem lie_H_H (i j : I) : ⁅serreGen D k (.H i), serreGen D k (.H j)⁆ = 0 := by
  have h : serreMk D k (Relations.HH k (i, j)) = 0 :=
    serreMk_rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))))
  simpa [Relations.HH, serreGen] using h

/-- `[e_i, f_i] = h_i`. -/
theorem lie_E_F_self (i : I) :
    ⁅serreGen D k (.E i), serreGen D k (.F i)⁆ = serreGen D k (.H i) := by
  have h : serreMk D k (Relations.EF k (i, i)) = 0 :=
    serreMk_rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))
  simpa [Relations.EF, serreGen, sub_eq_zero] using h

/-- `[e_i, f_j] = 0` for distinct `i`, `j`. -/
theorem lie_E_F_ne {i j : I} (hij : i ≠ j) :
    ⁅serreGen D k (.E i), serreGen D k (.F j)⁆ = 0 := by
  have h : serreMk D k (Relations.EF k (i, j)) = 0 :=
    serreMk_rel (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))
  simpa [Relations.EF, serreGen, hij] using h

/-- `[h_i, e_j] = a_ij e_j`. -/
theorem lie_H_E (i j : I) :
    ⁅serreGen D k (.H i), serreGen D k (.E j)⁆ = (D.a i j : k) • serreGen D k (.E j) := by
  have h : serreMk D k (Relations.HE k (Matrix.of D.a) (i, j)) = 0 :=
    serreMk_rel (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))))
  simpa [Relations.HE, serreGen, sub_eq_zero, Int.cast_smul_eq_zsmul] using h

/-- `[h_i, f_j] = -a_ij f_j`. -/
theorem lie_H_F (i j : I) :
    ⁅serreGen D k (.H i), serreGen D k (.F j)⁆ = -(D.a i j : k) • serreGen D k (.F j) := by
  have h : serreMk D k (Relations.HF k (Matrix.of D.a) (i, j)) = 0 :=
    serreMk_rel (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))
  simpa [Relations.HF, serreGen, add_eq_zero_iff_eq_neg, neg_smul, Int.cast_smul_eq_zsmul] using h

/-- A Lie homomorphism commutes with powers of `ad`. -/
theorem map_ad_pow {L L' : Type*} [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
    (f : L →ₗ⁅k⁆ L') (x y : L) : ∀ n : ℕ,
    f ((LieAlgebra.ad k L x ^ n) y) = (LieAlgebra.ad k L' (f x) ^ n) (f y)
  | 0 => rfl
  | n + 1 => by
    simp [pow_succ', map_ad_pow f x y n]

omit [DecidableEq I] in
/-- The Serre exponent is one more than that of Mathlib's presentation. -/
theorem toNat_serre {i j : I} (h : i ≠ j) :
    (1 - D.a i j).toNat = (-D.a i j).toNat + 1 := by
  have := D.a_nonpos h; omega

/-- The Serre relation of the `e`. -/
theorem serreGen_adE {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad k _ (serreGen D k (.E i)) ^ (1 - D.a i j).toNat) (serreGen D k (.E j)) = 0 := by
  have h : serreMk D k (Relations.adE k (Matrix.of D.a) (i, j)) = 0 :=
    serreMk_rel (Or.inl (Or.inr ⟨_, rfl⟩))
  rw [toNat_serre hij, pow_succ, Module.End.mul_apply]
  simpa [Relations.adE, serreGen, map_ad_pow] using h

/-- The Serre relation of the `f`. -/
theorem serreGen_adF {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad k _ (serreGen D k (.F i)) ^ (1 - D.a i j).toNat) (serreGen D k (.F j)) = 0 := by
  have h : serreMk D k (Relations.adF k (Matrix.of D.a) (i, j)) = 0 :=
    serreMk_rel (Or.inr ⟨_, rfl⟩)
  rw [toNat_serre hij, pow_succ, Module.End.mul_apply]
  simpa [Relations.adF, serreGen, map_ad_pow] using h

/-- In an associative algebra the powers of the Lie `ad` are those of the commutator. -/
theorem ad_pow_eq_adjoint {A : Type*} [Ring A] [Algebra k A] (x y : A) : ∀ n : ℕ,
    (LieAlgebra.ad k A x ^ n) y = (adjoint k x ^ n) y
  | 0 => rfl
  | n + 1 => by simp [pow_succ', ad_pow_eq_adjoint x y n, Ring.lie_def]

variable (D k)

/-- The generators of the classical limit, as a map on those of Serre's presentation. -/
def classicalGen : Generators I → Classical D.a k
  | .H i => H D.a k i
  | .E i => E D.a k i
  | .F i => F D.a k i

/-- Serre's Lie algebra maps to the classical limit. -/
def serreToClassical : D.lieAlgebra k →ₗ⁅k⁆ Classical D.a k :=
  let φ := FreeLieAlgebra.lift k (classicalGen D k)
  have h : ∀ x ∈ Relations.toSet k (Matrix.of D.a), φ x = 0 := by
    intro x hx
    simp only [Relations.toSet, Set.mem_union, Set.mem_range, Prod.exists] at hx
    rcases hx with ((((⟨i, j, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) |
      ⟨i, j, rfl⟩
    · simp [φ, Relations.HH, classicalGen, Ring.lie_def, H_mul_H i j]
    · by_cases hij : i = j
      · subst hij
        have := ad_E_F_self (a := D.a) (k := k) i
        simp only [adjoint_apply] at this
        simp [φ, Relations.EF, classicalGen, Ring.lie_def, this]
      · have := ad_E_F_ne (a := D.a) (k := k) hij
        simp only [adjoint_apply] at this
        simp [φ, Relations.EF, classicalGen, hij, Ring.lie_def, this]
    · have := ad_H_E (a := D.a) (k := k) i j
      simp only [adjoint_apply] at this
      simp [φ, Relations.HE, classicalGen, Ring.lie_def, this, Int.cast_smul_eq_zsmul]
    · have := ad_H_F (a := D.a) (k := k) i j
      simp only [adjoint_apply] at this
      simp [φ, Relations.HF, classicalGen, Ring.lie_def, this, Int.cast_smul_eq_zsmul, neg_smul]
    · by_cases hij : i = j
      · subst hij
        simp [φ, Relations.adE]
      · have := serre_E (a := D.a) (k := k) hij
        rw [toNat_serre hij, pow_succ, Module.End.mul_apply] at this
        simpa [φ, Relations.adE, classicalGen, map_ad_pow, ad_pow_eq_adjoint, Ring.lie_def] using
            this
    · by_cases hij : i = j
      · subst hij
        simp [φ, Relations.adF]
      · have := serre_F (a := D.a) (k := k) hij
        rw [toNat_serre hij, pow_succ, Module.End.mul_apply] at this
        simpa [φ, Relations.adF, classicalGen, map_ad_pow, ad_pow_eq_adjoint, Ring.lie_def] using
            this
  { (Relations.toIdeal k (Matrix.of D.a)).toSubmodule.liftQ
      (φ : FreeLieAlgebra k (Generators I) →ₗ[k] Classical D.a k) (fun x hx => by
        have : Relations.toIdeal k (Matrix.of D.a) ≤ φ.ker :=
          lieSpan_le.2 fun y hy => LieHom.mem_ker.2 (h y hy)
        exact LieHom.mem_ker.1 (this hx)) with
    map_lie' := fun {x y} => by
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
      exact LieHom.map_lie φ a b }

/-- On the generators the map is the identity. -/
@[simp] theorem serreToClassical_gen (x : Generators I) :
    serreToClassical D k (serreGen D k x) = classicalGen D k x :=
  FreeLieAlgebra.lift_of_apply ..

/-- The symbols in the enveloping algebra. -/
def envelopingGen : I ⊕ I ⊕ I → UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
  Sum.elim (fun i => UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)))
    (Sum.elim (fun i => UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i)))
      fun i => UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i)))

/-- The classical limit maps to the enveloping algebra. -/
def toEnveloping : Classical D.a k →ₐ[k] UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
  lift (FreeAlgebra.lift k (envelopingGen D k)) fun x y h => by
    have key : ∀ u v : D.lieAlgebra k, UniversalEnvelopingAlgebra.ι k ⁅u, v⁆ =
        UniversalEnvelopingAlgebra.ι k u * UniversalEnvelopingAlgebra.ι k v -
          UniversalEnvelopingAlgebra.ι k v * UniversalEnvelopingAlgebra.ι k u := fun u v => by
      rw [LieHom.map_lie, Ring.lie_def]
    have hpow : ∀ u v : D.lieAlgebra k, ∀ n, UniversalEnvelopingAlgebra.ι k
        ((LieAlgebra.ad k _ u ^ n) v) = (adjoint k (UniversalEnvelopingAlgebra.ι k u) ^ n)
          (UniversalEnvelopingAlgebra.ι k v) := fun u v n => by
      rw [map_ad_pow, ad_pow_eq_adjoint]
    cases h with
    | H_H i j =>
      simp only [map_mul, freeH, FreeAlgebra.lift_ι_apply, envelopingGen, Sum.elim_inl]
      rw [← sub_eq_zero, ← key, lie_H_H, map_zero]
    | H_E i j =>
      simp only [map_mul, map_sub, map_smul, freeH, freeE, FreeAlgebra.lift_ι_apply,
        envelopingGen, Sum.elim_inl, Sum.elim_inr]
      rw [← key, lie_H_E, map_smul]
    | H_F i j =>
      simp only [map_mul, map_sub, map_smul, freeH, freeF, FreeAlgebra.lift_ι_apply,
        envelopingGen, Sum.elim_inl, Sum.elim_inr]
      rw [← key, lie_H_F, map_smul]
    | E_F_self i =>
      simp only [map_mul, map_sub, freeH, freeE, freeF, FreeAlgebra.lift_ι_apply,
        envelopingGen, Sum.elim_inl, Sum.elim_inr]
      rw [← key, lie_E_F_self]
    | E_F_ne i j hij =>
      simp only [map_mul, freeE, freeF, FreeAlgebra.lift_ι_apply,
        envelopingGen, Sum.elim_inl, Sum.elim_inr]
      rw [← sub_eq_zero, ← key, lie_E_F_ne hij, map_zero]
    | serre_E i j hij =>
      simp only [map_adjoint_pow, map_zero, freeE, FreeAlgebra.lift_ι_apply, envelopingGen,
        Sum.elim_inl, Sum.elim_inr]
      rw [← hpow, serreGen_adE hij, map_zero]
    | serre_F i j hij =>
      simp only [map_adjoint_pow, map_zero, freeF, FreeAlgebra.lift_ι_apply, envelopingGen,
        Sum.elim_inr]
      rw [← hpow, serreGen_adF hij, map_zero]

/-- The classical limit is the enveloping algebra of Serre's Lie algebra. -/
def envelopingEquiv : Classical D.a k ≃ₐ[k] UniversalEnvelopingAlgebra k (D.lieAlgebra k) :=
  AlgEquiv.ofAlgHom (toEnveloping D k) (UniversalEnvelopingAlgebra.lift k (serreToClassical D k))
    (by
      refine UniversalEnvelopingAlgebra.hom_ext k ?_
      ext y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      let ψ := ((toEnveloping D k).toLieHom.comp
        (serreToClassical D k)).comp (serreMk D k)
      have hψ : ψ = (UniversalEnvelopingAlgebra.ι k).comp (serreMk D k) :=
        FreeLieAlgebra.hom_ext fun x => by
          change toEnveloping D k (serreToClassical D k (serreGen D k x)) =
            UniversalEnvelopingAlgebra.ι k (serreGen D k x)
          rw [serreToClassical_gen]
          cases x <;> simp [classicalGen, toEnveloping, H, E, F, freeH, freeE, freeF, envelopingGen]
      change toEnveloping D k (UniversalEnvelopingAlgebra.lift k (serreToClassical D k)
        (UniversalEnvelopingAlgebra.ι k (serreMk D k z))) =
          UniversalEnvelopingAlgebra.ι k (serreMk D k z)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact LieHom.congr_fun hψ z)
    (by
      ext i <;>
      simp [toEnveloping, H, E, F, freeH, freeE, freeF, envelopingGen, serreToClassical_gen,
        classicalGen])

/-- The isomorphism on `H_i`. -/
@[simp] theorem envelopingEquiv_H (i : I) : envelopingEquiv D k (H D.a k i) =
    UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) := by
  simp [envelopingEquiv, toEnveloping, H, freeH, envelopingGen]

/-- The isomorphism on `E_i`. -/
@[simp] theorem envelopingEquiv_E (i : I) : envelopingEquiv D k (E D.a k i) =
    UniversalEnvelopingAlgebra.ι k (serreGen D k (.E i)) := by
  simp [envelopingEquiv, toEnveloping, E, freeE, envelopingGen]

/-- The isomorphism on `F_i`. -/
@[simp] theorem envelopingEquiv_F (i : I) : envelopingEquiv D k (F D.a k i) =
    UniversalEnvelopingAlgebra.ι k (serreGen D k (.F i)) := by
  simp [envelopingEquiv, toEnveloping, F, freeF, envelopingGen]

end Canon.FormalQuantumGroup.Classical

end
