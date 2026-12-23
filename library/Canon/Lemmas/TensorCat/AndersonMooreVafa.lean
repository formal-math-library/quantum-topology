import Canon.Lemmas.AndersonMooreVafa.Equation
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The Anderson–Moore–Vafa equation in a braided fusion category with a twist

Let `C` be a braided fusion category over an algebraically closed field `k` (the classes of
`Canon.TensorCat.Basic`), with a twist `θ` (`TensorCat.IsTwist`), and let `T a` be the scalar by
which `θ` acts on the chosen representative of the class `a` of simple objects.  Then the scalars
`T a` are non-zero and satisfy the Anderson–Moore–Vafa equation
(Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1), with multiplicities
`TensorCat.fusionCoeff k`.

This is `AndersonMooreVafa.equation` applied to the family of representatives
`TensorCat.SimpleClass.out`; the file supplies its hypotheses: Schur's lemma for the
representatives, a decomposition of every tensor product of two representatives into
representatives, and the action of the double braiding on `Hom(c, a ⊗ b)`.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section Decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects is a finite direct sum of chosen
representatives of classes of simple objects: there are inclusions `ι j` and projections `π j`
of summands `(s j).out` with `ι j ≫ π j = 𝟙`, `ι j ≫ π j' = 0` for `j ≠ j'` and
`∑ j, π j ≫ ι j = 𝟙`. -/
theorem IsSemisimpleObject.exists_decomposition_out {A : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt)) :
    ∃ (n : ℕ) (s : Fin n → SimpleClass C) (ι : ∀ j, (s j).out ⟶ A) (π : ∀ j, A ⟶ (s j).out),
      (∀ j, ι j ≫ π j = 𝟙 (s j).out) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
        ∑ j, π j ≫ ι j = 𝟙 A := by
  classical
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have u : ∀ j, (@SimpleClass.mk C _ _ (S j) (hS j)).out ≅ S j := fun j =>
    (@SimpleClass.nonempty_out_mk_iso C _ _ (S j) (hS j)).some
  refine ⟨n, fun j => @SimpleClass.mk C _ _ (S j) (hS j), fun j => (u j).hom ≫ b.ι j ≫ e.inv,
    fun j => e.hom ≫ b.π j ≫ (u j).inv, ?_, ?_, ?_⟩
  · intro j
    have h1 : b.ι j ≫ b.π j = 𝟙 (S j) := by simp [b.ι_π j j]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, Iso.hom_inv_id]
  · intro j j' hjj'
    have h1 : b.ι j ≫ b.π j' = 0 := by simp [b.ι_π j j', hjj']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, zero_comp, comp_zero]
  · have h1 : ∀ j, (e.hom ≫ b.π j ≫ (u j).inv) ≫ (u j).hom ≫ b.ι j ≫ e.inv
        = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv := fun j => by simp
    simp_rw [h1]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      Iso.hom_inv_id]

end Decomposition

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If an automorphism `θ` of the identity functor of a linear category acts on the
representative of a class `a` of simple objects by the scalar `t`, then `t ≠ 0`. -/
theorem twist_scalar_ne_zero (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) {t : k}
    (ht : θ.hom.app a.out = t • 𝟙 a.out) : t ≠ 0 := by
  rintro rfl
  rw [zero_smul] at ht
  have h1 : θ.hom.app a.out ≫ θ.inv.app a.out = 𝟙 a.out := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  rw [ht, zero_comp] at h1
  exact id_nonzero a.out h1.symm

end Scalar

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)]

/-- **The Anderson–Moore–Vafa equation** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 8.18.1) for
a braided fusion category over an algebraically closed field with a twist `θ`: if `θ` acts on
the representative of the class `a` by the scalar `T a`, then, writing `N x y z` for
`fusionCoeff k x.out y.out z.out`,
`(T i * T j * T m * T r) ^ (∑ p, N i j p * N p m r)
  = ∏ p, T p ^ (N i j p * N p m r + N i m p * N j p r + N j m p * N i p r)`. -/
theorem amv_equation (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsTwist θ) (T : SimpleClass C → k)
    (hT : ∀ a : SimpleClass C, θ.hom.app a.out = T a • 𝟙 a.out) (i j m r : SimpleClass C) :
    (T i * T j * T m * T r)
        ^ (∑ p : SimpleClass C,
            fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
      = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
            * fusionCoeff k p.out m.out r.out
          + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
          + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hT0 : ∀ p, T p ≠ 0 := fun p => twist_scalar_ne_zero k θ p (hT p)
  refine AndersonMooreVafa.equation (k := k) (fun a : SimpleClass C => a.out) ?_ ?_ ?_ T hT0 ?_
    i j m r
  · intro p q hpq
    exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
      hpq (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩)
  · intro p
    exact finrank_endomorphism_simple_eq_one k p.out
  · intro x y
    exact IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple k (x.out ⊗ y.out))
  · intro p q s f
    exact AndersonMooreVafa.comp_braiding_braiding_eq_smul_of_twist (fun X => θ.hom.app X)
      (fun {X Y} g => by simpa using θ.hom.naturality g) hθ (hT p) (hT q) (hT s) (hT0 p) (hT0 q) f

end Fusion

end TensorCat
