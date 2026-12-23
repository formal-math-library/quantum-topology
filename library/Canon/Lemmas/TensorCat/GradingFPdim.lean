/-
The components of a faithful grading of a fusion category have the same Frobenius–Perron
dimension.
-/
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# Frobenius–Perron dimensions of the components of a faithful grading

Let `C` be a fusion category over an algebraically closed field `k`, with a faithful grading
`γ` by a finite group `G`.  All components of the grading have the same Frobenius–Perron
dimension (Etingof, Gelaki, Nikshych and Ostrik, *Tensor categories*, Theorem 3.5.2):

* `TensorCat.Grading.card_mul_FPdimCat_component_one`:
  `|G| * FPdim(C₁) = FPdim(C)`, where `C₁` is the component of degree `1`, a fusion
  subcategory of `C`.

Write `d_b` for the Frobenius–Perron dimension of a class `b` of simple objects and `N` for
the fusion multiplicities.  For a class `a` of degree `h` and a degree `g`, the identities
`d_a d_b = ∑ c, N_{ab}^c d_c` and `d_a d_c = ∑ b, N_{a* c}^b d_b`, Frobenius reciprocity
`N_{a* c}^b = N_{ab}^c` and the fact that `N_{ab}^c ≠ 0` forces `deg c = h * deg b` give

`d_a * ∑_{deg b = g} d_b ^ 2 = ∑_{deg b = g, deg c = h * g} N_{ab}^c d_b d_c
  = d_a * ∑_{deg c = h * g} d_c ^ 2`

(`TensorCat.Grading.sum_FPdim_sq_mul_left`).  A faithful grading has a simple object of every
degree, so the sums over the degrees all agree.  The sum over the degree `1` is the
Frobenius–Perron dimension of the subcategory `C₁`
(`TensorCat.FPdimCat_fullSubcategory`): the inclusion of a fusion subcategory preserves
Frobenius–Perron dimensions (`TensorCat.FPdim_fullSubcategory`), and its simple objects are
the simple objects of `C` that lie in it.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

section Subcategory

variable (P : ObjectProperty C) [IsThickMonoidal P]

include k in
/-- The Frobenius–Perron dimension of an object of a fusion subcategory of a fusion category
is the Frobenius–Perron dimension of the underlying object. -/
theorem FPdim_fullSubcategory (X : P.FullSubcategory) : FPdim X = FPdim X.obj := by
  have := IsThickMonoidal.isFusion_fullSubcategory k P
  let _ := IsLocallyFinite.toAbelian k C
  have := preservesFiniteLimits_of_isSemisimple k P.ι
  have := preservesFiniteColimits_of_isSemisimple k P.ι
  exact (FrobeniusPerron.FPdim_map_obj k k P.ι X).symm

/-- The Frobenius–Perron dimension of a fusion subcategory, computed in the ambient fusion
category: add up `FPdim(X) ^ 2` over the classes of simple objects `X` of the ambient category
that lie in the subcategory. -/
theorem FPdimCat_fullSubcategory [Fintype (SimpleClass C)]
    [DecidablePred fun a : SimpleClass C => P a.out] [IsFusion k P.FullSubcategory] :
    FPdimCat k P.FullSubcategory =
      ∑ a : SimpleClass C, (if P a.out then FPdim a.out ^ 2 else 0) := by
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  have h1 : ∀ a : SimpleClass P.FullSubcategory, FPdim a.out ^ 2 = FPdim (e a).1.out ^ 2 :=
    fun a => by
      rw [FPdim_fullSubcategory k P a.out, FrobeniusPerron.FPdim_eq_of_iso (he a).some]
  rw [FPdimCat, finsum_congr h1,
    finsum_comp_equiv e (f := fun x : {a : SimpleClass C // P a.out} => FPdim x.1.out ^ 2),
    finsum_eq_sum_of_fintype, ← Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter fun a : SimpleClass C => P a.out)
      (fun a => by simp) (fun a => FPdim a.out ^ 2)]

end Subcategory

namespace Grading

variable {G : Type*} [Group G] (γ : Grading G C) {deg : SimpleClass C → G}

omit [IsAlgClosed k] [IsFusion k C] in
/-- Let `deg` give a degree of the representative of each class of simple objects.  If the
class `c` occurs in the product of the classes `a` and `b`, its degree is the product of their
degrees. -/
theorem eq_mul_of_fusionCoeff_ne_zero (hdeg : ∀ a, γ.component (deg a) a.out)
    {a b c : SimpleClass C} (h : fusionCoeff k a.out b.out c.out ≠ 0) :
    deg c = deg a * deg b := by
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : c.out ⟶ a.out ⊗ b.out)
  exact γ.eq_of_hom_ne_zero (hdeg c) (γ.tensor_mem (hdeg a) (hdeg b)) hf

omit [IsAlgClosed k] in
include k in
/-- In a faithful grading of a fusion category every degree is the degree of a simple
object. -/
theorem exists_simpleClass_of_isFaithful (hγ : γ.IsFaithful)
    (hdeg : ∀ a, γ.component (deg a) a.out) (h : G) : ∃ a : SimpleClass C, deg a = h := by
  obtain ⟨X, hX, hX0⟩ := hγ h
  obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hX0
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero ha)
  obtain ⟨f, hf⟩ := exists_ne (0 : a.out ⟶ X)
  exact ⟨a, γ.eq_of_hom_ne_zero (hdeg a) hX hf⟩

variable [Fintype (SimpleClass C)] [DecidableEq G]

include k in
/-- In a graded fusion category, adding up `FPdim(X) ^ 2` over the classes of simple objects
`X` of degree `g` gives the same number as adding it up over those of degree `deg a * g`, for
every class `a` of simple objects. -/
theorem sum_FPdim_sq_mul_left (hdeg : ∀ a, γ.component (deg a) a.out) (a : SimpleClass C)
    (g : G) :
    ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) =
      ∑ c : SimpleClass C, (if deg c = deg a * g then FPdim c.out ^ 2 else 0) := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have ha : (0 : ℝ) < FPdim a.out :=
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
  apply mul_left_cancel₀ ha.ne'
  have h1 : FPdim a.out * ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) =
      ∑ b : SimpleClass C, ∑ c : SimpleClass C, if deg b = g then
        (fusionCoeff k a.out b.out c.out : ℝ) * FPdim b.out * FPdim c.out else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [pow_two, ← mul_assoc, FrobeniusPerron.FPdim_out_mul_out k a b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    · simp
  have h2 : FPdim a.out *
      ∑ c : SimpleClass C, (if deg c = deg a * g then FPdim c.out ^ 2 else 0) =
      ∑ c : SimpleClass C, ∑ b : SimpleClass C, if deg c = deg a * g then
        (fusionCoeff k a.out b.out c.out : ℝ) * FPdim b.out * FPdim c.out else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [pow_two, ← mul_assoc, ← FrobeniusPerron.FPdim_dual_out k a,
        FrobeniusPerron.FPdim_out_mul_out k (SimpleClass.dual k a) c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [SimpleClass.fusionCoeff_frobenius_of_split k hsplit a b c]
    · simp
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hN : fusionCoeff k a.out b.out c.out = 0
  · simp [hN]
  · have hc := γ.eq_mul_of_fusionCoeff_ne_zero k hdeg hN
    have hiff : deg b = g ↔ deg c = deg a * g := by
      rw [hc]
      exact ⟨fun h => by rw [h], fun h => mul_left_cancel h⟩
    exact if_congr hiff rfl rfl

include k in
/-- In a faithful grading of a fusion category, the number got by adding up `FPdim(X) ^ 2`
over the classes of simple objects `X` of degree `g` does not depend on `g`. -/
theorem sum_FPdim_sq_eq_one (hγ : γ.IsFaithful) (hdeg : ∀ a, γ.component (deg a) a.out)
    (g : G) :
    ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) =
      ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) := by
  obtain ⟨a, ha⟩ := γ.exists_simpleClass_of_isFaithful k hγ hdeg g
  have h := γ.sum_FPdim_sq_mul_left k hdeg a 1
  rw [ha, mul_one] at h
  exact h.symm

end Grading

/-- In a faithful grading of a fusion category by a finite group all components have the
same Frobenius–Perron dimension: `|G| * FPdim(C₁) = FPdim(C)`. -/
theorem Grading.card_mul_FPdimCat_component_one {G : Type} [Group G] [Finite G]
    (γ : Grading G C) (hγ : γ.IsFaithful) [IsFusion k (γ.component 1).FullSubcategory] :
    (Nat.card G : ℝ) * FPdimCat k (γ.component 1).FullSubcategory = FPdimCat k C := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  choose deg hdeg using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  have h1 : FPdimCat k (γ.component 1).FullSubcategory =
      ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) := by
    rw [FPdimCat_fullSubcategory k (γ.component 1)]
    refine Finset.sum_congr rfl fun b _ => if_congr ⟨fun hb => ?_, fun hb => ?_⟩ rfl rfl
    · exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg b) hb
    · rw [← hb]
      exact hdeg b
  have h2 : FPdimCat k C =
      ∑ g : G, ∑ b : SimpleClass C, (if deg b = g then FPdim b.out ^ 2 else 0) := by
    rw [FPdimCat, finsum_eq_sum_of_fintype, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by simp
  rw [h2, Finset.sum_congr rfl fun g _ => γ.sum_FPdim_sq_eq_one k hγ hdeg g,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, Nat.card_eq_fintype_card]

end TensorCat
