/-
A semisimple category with positive forms on the morphisms out of simple objects is a C*-category.
-/
import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.Lemmas.TensorCat.Unitary.NormSq

/-!
# C*-positivity from positive forms

Let `D` be a semisimple locally finite `ℂ`-linear category with a proper dagger.

* `TensorCat.comp_dagger_self_eq_re_smul`: the scalar of `u ≫ u†` is real.
* `TensorCat.daggerInner_re_mul_pos`: its sign is the same for all non-zero morphisms from one
  simple object to one object.
* `TensorCat.isCStarPositive_of_forall_simple_nonneg`: when the signs are positive, the dagger is
  C*-positive.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D]

/-- For a morphism `u` out of a simple object, `u ≫ u†` is a real multiple of the identity. -/
theorem comp_dagger_self_eq_re_smul {S Y : D} [Simple S] (u : S ⟶ Y) :
    u ≫ dagger u = ((daggerInner u u).re : ℂ) • 𝟙 S := by
  rw [Complex.conj_eq_iff_re.1 (conj_daggerInner u u)]
  exact comp_dagger_eq_daggerInner_smul u u

/-- For a morphism `u` out of a simple object, the scalar of `u ≫ u†` is the only real number
`r` with `u ≫ u† = r • 𝟙`. -/
theorem daggerInner_re_eq_of_comp_dagger_self {S Y : D} [Simple S] {u : S ⟶ Y} {r : ℝ}
    (h : u ≫ dagger u = (r : ℂ) • 𝟙 S) : (daggerInner u u).re = r := by
  rw [comp_dagger_self_eq_re_smul] at h
  exact Complex.ofReal_injective (smul_id_injective ℂ (id_nonzero S) h)

variable (hproper : ∀ {X Y : D} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)

include hproper in
/-- For a proper dagger the scalar of `u ≫ u†` vanishes only at `0`. -/
theorem daggerInner_re_ne_zero {S Y : D} [Simple S] {u : S ⟶ Y} (hu : u ≠ 0) :
    (daggerInner u u).re ≠ 0 := fun h => hu <| by
  refine (dagger_eq_zero_iff u).1 (hproper (dagger u) ?_)
  rw [dagger_dagger, comp_dagger_self_eq_re_smul, h, Complex.ofReal_zero, zero_smul]

include hproper in
/-- A proper Hermitian form is definite: the squared norms of two non-zero morphisms from a
simple object to the same object have the same sign. -/
theorem daggerInner_re_mul_pos {S Y : D} [Simple S] {f g : S ⟶ Y} (hf : f ≠ 0) (hg : g ≠ 0) :
    0 < (daggerInner f f).re * (daggerInner g g).re := by
  set a := (daggerInner f f).re with ha
  set b := (daggerInner g g).re with hb
  by_contra hneg
  have hlt : a * b < 0 := lt_of_le_of_ne (not_lt.1 hneg)
    (mul_ne_zero (daggerInner_re_ne_zero hproper hf) (daggerInner_re_ne_zero hproper hg))
  obtain ⟨t, ht⟩ := exists_real_root_of_mul_neg (daggerInner f g).re hlt
  have hgf : g ≫ dagger f = starRingEnd ℂ (daggerInner f g) • 𝟙 S := by
    rw [conj_daggerInner, comp_dagger_eq_daggerInner_smul]
  have hh : (f + (t : ℂ) • g) ≫ dagger (f + (t : ℂ) • g) = 0 := by
    rw [map_add, dagger_smul, Complex.conj_ofReal]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
    rw [comp_dagger_self_eq_re_smul f, comp_dagger_self_eq_re_smul g, hgf,
      comp_dagger_eq_daggerInner_smul f g, ← ha, ← hb]
    simp only [smul_smul, ← add_smul]
    have hc := Complex.add_conj (daggerInner f g)
    have h1 : ((a + 2 * (daggerInner f g).re * t + b * t ^ 2 : ℝ) : ℂ) = 0 := by
      rw [ht, Complex.ofReal_zero]
    push_cast at h1 hc
    convert zero_smul ℂ (𝟙 S) using 2
    linear_combination h1 + (t : ℂ) * hc
  have h0 : f + (t : ℂ) • g = 0 := by
    refine (dagger_eq_zero_iff _).1 (hproper _ ?_)
    rw [dagger_dagger, hh]
  have hf' : f = (-(t : ℂ)) • g := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hab : a = t ^ 2 * b := by
    refine daggerInner_re_eq_of_comp_dagger_self ?_
    rw [hf', dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_self_eq_re_smul g, smul_smul, map_neg, Complex.conj_ofReal, ← hb]
    push_cast
    congr 1
    ring
  have hsq : a * b = (t * b) ^ 2 := by rw [hab]; ring
  linarith [sq_nonneg (t * b)]

include hproper in
/-- **A proper dagger with positive forms on the morphisms out of simple objects is
C*-positive.** -/
theorem isCStarPositive_of_forall_simple_nonneg [IsSemisimple D]
    (hpos : ∀ (S : D) [Simple S] {Y : D} (u : S ⟶ Y), 0 ≤ (daggerInner u u).re) :
    IsCStarPositive D := by
  intro X Y f
  have hk : dagger (f ≫ dagger f) = f ≫ dagger f := by rw [dagger_comp, dagger_dagger]
  have key : ∀ i : SimpleClass D, ∃ (v : Fin (Module.finrank ℂ (i.out ⟶ X)) → (i.out ⟶ X))
      (μ : Fin (Module.finrank ℂ (i.out ⟶ X)) → ℝ),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 i.out else 0) ∧
      (∀ u : i.out ⟶ X, ∑ a, (u ≫ dagger (v a)) ≫ v a = u) ∧
      ∀ a, v a ≫ f ≫ dagger f = (μ a : ℂ) • v a := by
    intro i
    let core : InnerProductSpace.Core ℂ (i.out ⟶ X) :=
      { inner := fun u v => daggerInner v u
        conj_inner_symm := fun u v => conj_daggerInner u v
        re_inner_nonneg := fun u => hpos i.out u
        add_left := fun u v w => daggerInner_add_right w u v
        smul_left := fun u v c => daggerInner_smul_right c v u
        definite := fun u hu => by
          change daggerInner u u = 0 at hu
          by_contra hu0
          exact daggerInner_re_ne_zero hproper hu0 (by rw [hu, Complex.zero_re]) }
    let _ : NormedAddCommGroup (i.out ⟶ X) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℂ (i.out ⟶ X) _ _ _ core
    let _ : InnerProductSpace ℂ (i.out ⟶ X) := InnerProductSpace.ofCore _
    have : Module.Finite ℂ (i.out ⟶ X) := IsLocallyFinite.finite_hom (k := ℂ) i.out X
    have hinner : ∀ u w : i.out ⟶ X, inner ℂ u w = daggerInner w u := fun _ _ => rfl
    have hT : (Linear.rightComp ℂ i.out (f ≫ dagger f)).IsSymmetric := by
      intro x y
      rw [hinner, hinner, Linear.rightComp_apply, Linear.rightComp_apply, daggerInner_comp_left,
        hk]
    let b : OrthonormalBasis (Fin (Module.finrank ℂ (i.out ⟶ X))) ℂ (i.out ⟶ X) :=
      hT.eigenvectorBasis rfl
    refine ⟨fun a => b a, hT.eigenvalues rfl, fun a a' => ?_, fun u => ?_, fun a => ?_⟩
    · rw [comp_dagger_eq_daggerInner_smul, ← hinner, orthonormal_iff_ite.mp b.orthonormal]
      by_cases h : a = a'
      · rw [if_pos h.symm, if_pos h, one_smul]
      · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
    · have h := b.sum_repr' u
      simp only [hinner] at h
      simp only [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
      exact h
    · exact hT.apply_eigenvectorBasis rfl a
  choose w ν hw₁ hw₂ hw₃ using key
  obtain ⟨d, hd⟩ := exists_isometricDecomposition_of_orthonormal X w hw₁ hw₂
  choose β hβ using hd
  have hμ : ∀ a, d.v a ≫ f ≫ dagger f = (ν (d.cls a) (β a) : ℂ) • d.v a := fun a => by
    rw [hβ a, hw₃]
  have hμ0 : ∀ a, 0 ≤ ν (d.cls a) (β a) := fun a => by
    refine (hpos (d.cls a).out (d.v a ≫ f)).trans_eq (daggerInner_re_eq_of_comp_dagger_self ?_)
    rw [dagger_comp, Category.assoc, reassoc_of% hμ a, Linear.smul_comp, d.comp_dagger_self]
  have hsq : ∀ a, ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) *
      ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) = (ν (d.cls a) (β a) : ℂ) :=
    fun a => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 a)]
  refine ⟨∑ a, ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) • (dagger (d.v a) ≫ d.v a), ?_⟩
  rw [d.dagger_sum_smul, d.eq_sum_smul_of_eigen hμ]
  simp only [Complex.conj_ofReal]
  rw [d.sum_smul_comp_sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [hsq a]

end TensorCat
