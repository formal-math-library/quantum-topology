import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Abelian groups finitely generated up to an exponent

An abelian group is finitely generated up to an exponent if a positive multiple of all its elements
lies in one finitely generated subgroup. The class is closed under subgroups, quotients, extensions
and products of two, and a character of such a group with values in the nonzero complex numbers has
a positive power with a logarithm.
-/

noncomputable section

namespace Canon

/-- A positive multiple of every element lies in one finitely generated subgroup. -/
def FGUpToExponent (A : Type*) [AddCommGroup A] : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∃ S : Finset A, ∀ a : A, e • a ∈ AddSubgroup.closure (S : Set A)

namespace FGUpToExponent

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A group killed by a positive number is finitely generated up to that exponent. -/
theorem of_nsmul_eq_zero {e : ℕ} (he : 0 < e) (h : ∀ a : A, e • a = 0) : FGUpToExponent A :=
  ⟨e, he, ∅, fun a => by simp [h]⟩

theorem of_subsingleton [Subsingleton A] : FGUpToExponent A :=
  of_nsmul_eq_zero one_pos fun _ => Subsingleton.elim _ _

/-- A finitely generated group. -/
theorem of_fg [AddGroup.FG A] : FGUpToExponent A := by
  obtain ⟨S, hS⟩ : (⊤ : AddSubgroup A).FG := AddGroup.FG.out
  exact ⟨1, one_pos, S, fun a => by simp [hS]⟩

/-- A quotient. -/
theorem of_surjective (h : FGUpToExponent A) (f : A →+ B) (hf : Function.Surjective f) :
    FGUpToExponent B := by
  classical
  obtain ⟨e, he, S, hS⟩ := h
  refine ⟨e, he, S.image f, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  rw [← map_nsmul, Finset.coe_image, ← AddMonoidHom.map_closure]
  exact AddSubgroup.mem_map_of_mem f (hS a)

/-- A subgroup, given by an injective homomorphism. -/
theorem of_injective (h : FGUpToExponent B) (f : A →+ B) (hf : Function.Injective f) :
    FGUpToExponent A := by
  obtain ⟨e, he, S, hS⟩ := h
  let V : Submodule ℤ B := Submodule.span ℤ (S : Set B)
  let U : Submodule ℤ A := V.comap f.toIntLinearMap
  have : Module.Finite ℤ V := Module.Finite.iff_fg.2 ⟨S, rfl⟩
  have hU : U.FG := by
    let φ : U →ₗ[ℤ] V := (f.toIntLinearMap.comp U.subtype).codRestrict V fun u => u.2
    have : Module.Finite ℤ U := Module.Finite.of_injective φ fun x y hxy =>
      Subtype.ext (hf (congrArg Subtype.val hxy))
    exact Module.Finite.iff_fg.1 this
  obtain ⟨T, hT⟩ := hU
  refine ⟨e, he, T, fun a => ?_⟩
  have hmem : e • a ∈ U := by
    change f (e • a) ∈ V
    rw [map_nsmul, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
    exact hS (f a)
  rwa [← hT, ← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at hmem

theorem of_equiv (h : FGUpToExponent A) (e : A ≃+ B) : FGUpToExponent B :=
  h.of_surjective e.toAddMonoidHom e.surjective

/-- The middle of an exact pair of homomorphisms. -/
theorem of_exact (hA : FGUpToExponent A) (hC : FGUpToExponent C) (f : A →+ B) (g : B →+ C)
    (hfg : ∀ b, g b = 0 → b ∈ f.range) : FGUpToExponent B := by
  classical
  obtain ⟨e₁, he₁, S₁, hS₁⟩ := hA
  obtain ⟨e₂, he₂, S₂, hS₂⟩ := hC.of_injective g.range.subtype Subtype.coe_injective
  choose l hl using fun c : g.range => c.2
  refine ⟨e₁ * e₂, Nat.mul_pos he₁ he₂, S₁.image f ∪ S₂.image l, fun b => ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, AddSubgroup.closure_union,
    ← AddMonoidHom.map_closure]
  have h₂ : g (e₂ • b) ∈ (AddSubgroup.closure (l '' (S₂ : Set g.range))).map g := by
    rw [AddMonoidHom.map_closure, Set.image_image]
    have := AddSubgroup.mem_map_of_mem g.range.subtype (hS₂ ⟨g b, b, rfl⟩)
    rw [AddMonoidHom.map_closure] at this
    simpa [hl] using this
  obtain ⟨b', hb', hgb⟩ := h₂
  obtain ⟨a, ha⟩ := hfg (e₂ • b - b') (by rw [map_sub, hgb, sub_self])
  rw [mul_nsmul', show e₂ • b = f a + b' by rw [ha, sub_add_cancel], nsmul_add, ← map_nsmul]
  exact AddSubgroup.add_mem_sup (AddSubgroup.mem_map_of_mem f (hS₁ a))
    (nsmul_mem hb' e₁)

theorem prod (hA : FGUpToExponent A) (hB : FGUpToExponent B) : FGUpToExponent (A × B) :=
  of_exact hA hB (AddMonoidHom.inl A B) (AddMonoidHom.snd A B) fun b hb =>
    ⟨b.1, Prod.ext rfl (Eq.symm hb)⟩

/-- Some positive number kills the elements of finite order in a finitely generated subgroup. -/
theorem exists_nsmul_eq_zero_of_isOfFinAddOrder (S : Finset A) :
    ∃ t : ℕ, 0 < t ∧ ∀ a ∈ AddSubgroup.closure (S : Set A), IsOfFinAddOrder a → t • a = 0 := by
  let V : Submodule ℤ A := Submodule.span ℤ (S : Set A)
  have : Module.Finite ℤ V := Module.Finite.iff_fg.2 ⟨S, rfl⟩
  let U : Submodule ℤ V := Submodule.torsion ℤ V
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian U
  have hfin : ∀ u ∈ T, IsOfFinAddOrder u := fun u hu => by
    obtain ⟨z, hz⟩ := (Submodule.mem_torsion_iff u).1 (hT ▸ Submodule.subset_span hu)
    exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨z, nonZeroDivisors.coe_ne_zero z, hz⟩
  refine ⟨∏ u ∈ T, addOrderOf u, Finset.prod_pos fun u hu => (hfin u hu).addOrderOf_pos,
    fun a ha hfa => ?_⟩
  rw [← Submodule.span_int_eq_addSubgroupClosure] at ha
  have haU : (⟨a, ha⟩ : V) ∈ U := by
    obtain ⟨z, hz, hza⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hfa
    exact (Submodule.mem_torsion_iff _).2
      ⟨⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩, Subtype.ext hza⟩
  rw [← hT] at haU
  refine congrArg Subtype.val (show (∏ u ∈ T, addOrderOf u) • (⟨a, ha⟩ : V) = 0 from ?_)
  generalize (⟨a, ha⟩ : V) = v at haU ⊢
  induction haU using Submodule.span_induction with
  | mem u hu => exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (Finset.dvd_prod_of_mem _ hu)
  | zero => exact nsmul_zero _
  | add x y _ _ hx hy => rw [nsmul_add, hx, hy, add_zero]
  | smul z x _ hx => rw [smul_comm, hx, smul_zero]

/-- A positive power of a character has a logarithm. -/
theorem exists_exp_eq_pow (h : FGUpToExponent A) (χ : A →+ Additive ℂˣ) :
    ∃ m : ℕ, 0 < m ∧ ∃ ψ : A →+ ℂ, ∀ a, Complex.exp (ψ a) = ((χ a).toMul : ℂ) ^ m := by
  obtain ⟨e, he, S, hS⟩ := h
  obtain ⟨t, ht, htS⟩ := exists_nsmul_eq_zero_of_isOfFinAddOrder S
  let T : Submodule ℤ A := Submodule.torsion ℤ A
  let g : A →ₗ[ℤ] A ⧸ T := e • T.mkQ
  let W : Submodule ℤ (A ⧸ T) := Submodule.span ℤ (T.mkQ '' (S : Set A))
  have hW : LinearMap.range g ≤ W := by
    rintro _ ⟨a, rfl⟩
    rw [show W = (Submodule.span ℤ (S : Set A)).map T.mkQ from (Submodule.map_span _ _).symm]
    refine ⟨e • a, ?_, map_nsmul _ _ _⟩
    change e • a ∈ (Submodule.span ℤ (S : Set A)).toAddSubgroup
    rw [Submodule.span_int_eq_addSubgroupClosure]
    exact hS a
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (S.finite_toSet.image _)
  have : Module.Finite ℤ (LinearMap.range g) :=
    Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  let b := Module.Free.chooseBasis ℤ (LinearMap.range g)
  choose l hl using fun i => g.surjective_rangeRestrict (b i)
  let ℓ : A →ₗ[ℤ] ℂ :=
    (b.constr ℤ fun i => ((t * e : ℕ) : ℂ) * Complex.log ((χ (l i)).toMul : ℂ)).comp
      g.rangeRestrict
  refine ⟨t * e, Nat.mul_pos ht he, ℓ.toAddMonoidHom, fun a => ?_⟩
  have hker : ∀ r, g r = 0 → (t * e) • r = 0 := fun r hr => by
    rw [mul_nsmul']
    refine htS _ (hS r) ?_
    have hmem : e • r ∈ T := (Submodule.Quotient.mk_eq_zero T).1 ((map_nsmul T.mkQ e r).trans hr)
    obtain ⟨z, hz⟩ := (Submodule.mem_torsion_iff _).1 hmem
    exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨z, nonZeroDivisors.coe_ne_zero z, hz⟩
  let X : A →+ Additive ℂˣ := AddMonoidHom.mk' (fun x => Additive.ofMul
      (Units.mk0 _ (Complex.exp_ne_zero (ℓ x))) - (t * e) • χ x) fun x y => by
    rw [map_add χ, nsmul_add, ← add_sub_add_comm]
    exact congrArg (· - _) (Additive.toMul.injective (Units.ext (by simp [Complex.exp_add])))
  have hX : X a = 0 := by
    obtain ⟨c, hc⟩ : ∃ c : _ →₀ ℤ, g (c.sum fun i z => z • l i) = g a := by
      refine ⟨b.repr (g.rangeRestrict a), ?_⟩
      have := congrArg Subtype.val (b.linearCombination_repr (g.rangeRestrict a))
      rw [Finsupp.linearCombination_apply] at this
      rw [map_finsuppSum]
      simpa [← hl, Finsupp.sum] using this
    have hzero : ∀ i, X (l i) = 0 := fun i => by
      refine sub_eq_zero.2 (Additive.toMul.injective (Units.ext ?_))
      change Complex.exp (ℓ (l i)) = _
      simp only [ℓ, LinearMap.comp_apply, hl, Module.Basis.constr_basis]
      rw [Complex.exp_nat_mul, Complex.exp_log (Units.ne_zero _), toMul_nsmul,
        Units.val_pow_eq_pow_val]
    have hdiff : X (a - c.sum fun i z => z • l i) = 0 := by
      set r := a - c.sum fun i z => z • l i with hr
      have hgr : g r = 0 := by rw [hr, map_sub, hc, sub_self]
      refine sub_eq_zero.2 (Additive.toMul.injective (Units.ext ?_))
      have h1 : ℓ r = 0 := by
        simp only [ℓ, LinearMap.comp_apply]
        rw [show g.rangeRestrict r = 0 from Subtype.ext hgr, map_zero]
      change Complex.exp (ℓ r) = _
      rw [h1, Complex.exp_zero, ← map_nsmul, hker r hgr, map_zero]
      rfl
    rw [← sub_add_cancel a (c.sum fun i z => z • l i), map_add, hdiff, zero_add, map_finsuppSum]
    exact Finset.sum_eq_zero fun i _ => by simp [hzero i]
  have := congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) (sub_eq_zero.1 hX)
  simpa [toMul_nsmul] using this

end FGUpToExponent

end Canon

end
