/-
The homology of degree zero and its functionals.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.Lemmas.StatementNotions.ChainPairing.DegreeZero
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The homology of degree zero and its functionals

A chain map from a complex to the unit complex is a functional on the homology of degree `0`, and a
chain map from the unit complex is a class in it.  If two classes are separated by functionals, then
the homology of degree `0` is not one-dimensional.

## Main results

* `PLBlob.finrank_homology_eq_one_iff`: complexes with one-dimensional homology of degree `0`.
* `PLBlob.eq_zero_iff_pairing`: functionals on a tensor product.
* `PLBlob.finrank_homology_sigma_ne_one`: sums of complexes with classes that are not zero.
-/

open CategoryTheory MonoidalCategory Limits HomologicalComplex

universe w

noncomputable section

namespace PLBlob

section

open FieldTheoryResults.BlobAction StatementNotions.ChainPairing

variable {K : Type w} [CommRing K] {P Q : ChainComplex (ModuleCat.{w} K) ℕ}

/-- The tensor product of two classes. -/
theorem tensor_point {p : 𝟙_ _ ⟶ P} {q : 𝟙_ _ ⟶ Q} {φ : P ⟶ 𝟙_ _} {ψ : Q ⟶ 𝟙_ _}
    (h : p ≫ φ = 𝟙 _) (h' : q ≫ ψ = 𝟙 _) :
    ((λ_ _).inv ≫ (p ⊗ₘ q)) ≫ (φ ⊗ₘ ψ) ≫ (λ_ _).hom = 𝟙 _ := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h, h', id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id]

/-- A functional on a tensor product, if all chains of degree `0` are homologous to multiples of `b`
and of `b'`. -/
theorem eq_zero_iff_pairing {b : P.X 0} {b' : Q.X 0}
    (hb : ∀ z : P.X 0, ∃ (k : K) (y : P.X 1), P.d 1 0 y = z - k • b)
    (hb' : ∀ z : Q.X 0, ∃ (k : K) (y : Q.X 1), Q.d 1 0 y = z - k • b') {f : P ⊗ Q ⟶ 𝟙_ _} :
    f = 0 ↔ pairing f (zero_add 0) b b' = 0 := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  have hd : (𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ)).d 1 0 = 0 := rfl
  have hl (y : P.X 1) (z : Q.X 0) : pairing f (zero_add 0) (P.d 1 0 y) z = 0 := by
    have := pairing_leibniz f (add_zero 1) (zero_add 1) y z
    rw [dif_pos (by simp), dif_neg (by simp), smul_zero, add_zero, hd] at this
    exact this.symm
  have hr (z : P.X 0) (y : Q.X 1) : pairing f (zero_add 0) z (Q.d 1 0 y) = 0 := by
    have := pairing_leibniz f (zero_add 1) (zero_add 1) z y
    rw [dif_neg (by simp), dif_pos (by simp), pow_zero, one_smul, zero_add, hd] at this
    exact this.symm
  refine pairing_ext fun {p q n} hpq x y => ?_
  obtain rfl | hn := eq_or_ne n 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hpq
    obtain ⟨k, u, hu⟩ := hb x
    obtain ⟨l, v, hv⟩ := hb' y
    have hx : x = P.d 1 0 u + k • b := by rw [hu, sub_add_cancel]
    have hy : y = Q.d 1 0 v + l • b' := by rw [hv, sub_add_cancel]
    show pairing f (zero_add 0) x y = 0
    rw [hx, map_add, LinearMap.add_apply, hl, zero_add, map_smul, LinearMap.smul_apply, hy, map_add,
      hr, map_smul, h, smul_zero, add_zero, smul_zero]
  · exact (ModuleCat.subsingleton_of_isZero (isZero_unit_X K hn)).elim _ _

/-- A chain on which a functional is `1` is not a boundary. -/
theorem d_ne_of_unitHom [Nontrivial K] {b : P.X 0} {φ : P ⟶ 𝟙_ _}
    (h : ChainFactorization.unitHom b ≫ φ = 𝟙 _) (y : P.X 1) : P.d 1 0 y ≠ b := by
  rintro rfl
  refine (isEmpty_homotopy_zero K).elim (.ofEq (Eq.trans ?_ h))
  rw [unitHom_comp, ← comp_zero (f := ChainFactorization.unitHom (P.d 1 0 y)), unitHom_comp]
  exact congrArg _ congr($(φ.comm 1 0) y)

end

variable {K : Type w} [Field K] {B : ChainComplex (ModuleCat.{w} K) ℕ}

/-- The homology of degree `0` is one-dimensional if all chains are homologous to multiples of one
that is not a boundary. -/
theorem finrank_homology_eq_one_iff : Module.finrank K (B.homology 0) = 1 ↔
    ∃ b : B.X 0, (∀ y, B.d 1 0 y ≠ b) ∧ ∀ z, ∃ (k : K) (y : B.X 1), B.d 1 0 y = z - k • b := by
  let e : B.homology 0 ≃ₗ[K] B.opcycles 0 := (ChainComplex.isoHomologyι₀ B).toLinearEquiv
  have hs : Function.Surjective (B.pOpcycles 0) := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hk (z : B.X 0) : B.pOpcycles 0 z = 0 ↔ ∃ y : B.X 1, B.d 1 0 y = z := by
    have h := ShortComplex.exact_of_g_is_cokernel
      (.mk (B.d 1 0) (B.pOpcycles 0) (B.d_pOpcycles 1 0)) (B.opcyclesIsCokernel 1 0 (by simp))
    refine ⟨(ShortComplex.moduleCat_exact_iff _).1 h z, ?_⟩
    rintro ⟨y, rfl⟩
    exact congr($(B.d_pOpcycles 1 0) y)
  rw [e.finrank_eq, finrank_eq_one_iff']
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨b, rfl⟩ := hs v
    refine ⟨b, fun y hy => hv ((hk b).2 ⟨y, hy⟩), fun z => ?_⟩
    obtain ⟨k, hk'⟩ := h (B.pOpcycles 0 z)
    exact ⟨k, (hk _).1 (by rw [map_sub, map_smul, hk', sub_self])⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨B.pOpcycles 0 b, fun h0 => ((hk b).1 h0).elim hb, fun w => ?_⟩
    obtain ⟨z, rfl⟩ := hs w
    obtain ⟨k, y, hy⟩ := h z
    exact ⟨k, (map_smul _ _ _).symm.trans
      (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((hk _).2 ⟨_, hy⟩))).symm⟩

/-- Two classes that are separated by functionals. -/
theorem finrank_homology_ne_one {p q : 𝟙_ _ ⟶ B} {φ ψ : B ⟶ 𝟙_ _} (h₁ : p ≫ φ = 𝟙 _)
    (h₂ : q ≫ ψ = 𝟙 _) (h₃ : q ≫ φ = 0) : Module.finrank K (B.homology 0) ≠ 1 := fun h => by
  obtain ⟨b, -, hb⟩ := finrank_homology_eq_one_iff.1 h
  have : Nontrivial ((𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ)).X 0) := inferInstanceAs (Nontrivial K)
  obtain ⟨v, hv⟩ := exists_ne (0 : (𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ)).X 0)
  have key (m : 𝟙_ _ ⟶ B) : ∃ k : K, ∀ φ : B ⟶ 𝟙_ _, (m ≫ φ).f 0 v = k • φ.f 0 b := by
    obtain ⟨k, y, hy⟩ := hb (m.f 0 v)
    refine ⟨k, fun φ => sub_eq_zero.1 ?_⟩
    have h0 : φ.f 0 (B.d 1 0 y) = 0 := (congr($(φ.comm 1 0) y)).symm
    rw [hy, map_sub, map_smul] at h0
    exact h0
  obtain ⟨k, hk⟩ := key p
  obtain ⟨l, hl⟩ := key q
  have h₁' : v = k • φ.f 0 b := (congr($h₁ |>.f 0 v)).symm.trans (hk φ)
  have h₂' : v = l • ψ.f 0 b := (congr($h₂ |>.f 0 v)).symm.trans (hl ψ)
  have h₃' : 0 = l • φ.f 0 b := (congr($h₃ |>.f 0 v)).symm.trans (hl φ)
  rcases smul_eq_zero.1 h₃'.symm with h | h
  · exact hv (h₂'.trans (by rw [h, zero_smul]))
  · exact hv (h₁'.trans (by rw [h, smul_zero]))

open Classical in
/-- **Sums of complexes** with classes that are not zero. -/
theorem finrank_homology_sigma_ne_one {ι : Type} [Nontrivial ι]
    {P : ι → ChainComplex (ModuleCat.{w} K) ℕ} {p : ∀ i, 𝟙_ _ ⟶ P i} {φ : ∀ i, P i ⟶ 𝟙_ _}
    (h : ∀ i, p i ≫ φ i = 𝟙 _) : Module.finrank K ((∐ P).homology 0) ≠ 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let ψ (i : ι) : ∐ P ⟶ 𝟙_ _ := Sigma.desc fun k => if k = i then φ k else 0
  have hψ (i k) : (p k ≫ Sigma.ι P k) ≫ ψ i = if k = i then 𝟙 _ else 0 := by
    rw [Category.assoc, Sigma.ι_desc]
    split_ifs
    exacts [h k, comp_zero]
  exact finrank_homology_ne_one ((hψ i i).trans (if_pos rfl)) ((hψ j j).trans (if_pos rfl))
    ((hψ i j).trans (if_neg hij.symm))

end PLBlob

end
