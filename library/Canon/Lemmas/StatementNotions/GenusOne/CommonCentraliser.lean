/-
Endomorphisms of a module over a central simple algebra that commute with two independent fields.
-/
import Canon.Lemmas.Unicity.PrimeSimple
import Mathlib.Algebra.Central.End
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Endomorphisms that commute with two independent fields

Let `A` be a central simple algebra over a field `L` and `M` a finite dimensional module over it. A
field `E` of endomorphisms of `M` has `dim A * [E : L] ^ 2 ≤ (dim M) ^ 2`, and in the case of
equality only the elements of `E` commute with `E`. So an endomorphism is a scalar if it commutes
with two fields of this size that have only `L` in common.

## Main results

* `StatementNotions.GenusOne.exists_algHom_of_commute`: the same for commutative algebras with large
  residue fields.
* `StatementNotions.GenusOne.exists_forall_apply_eq_smul`
-/

open Module

namespace StatementNotions.GenusOne

/-- **A central simple algebra is independent of a field that commutes with it.** -/
theorem linearIndependent_toModuleEnd {L A E M ι : Type*} [Field L] [Ring A] [Algebra L A]
    [IsSimpleRing A] [Algebra.IsCentral L A] [FiniteDimensional L A] [Field E] [AddCommGroup M]
    [Module A M] [Nontrivial M] [Module E M] [SMulCommClass A E M] (b : Basis ι L A) :
    LinearIndependent E fun i => Module.toModuleEnd E (S := A) M (b i) := by
  classical
  rw [linearIndependent_iff']
  intro s e he i hi
  obtain ⟨S, hS⟩ := Unicity.exists_finset_sum_mul_mul_eq L A (Algebra.linearMap L A ∘ₗ b.coord i)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have h1 : ∑ j ∈ s, e j • ((Algebra.linearMap L A ∘ₗ b.coord i) (b j) • x) = 0 := by
    simp only [hS, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h2 := congrArg (p.1 • ·) (LinearMap.congr_fun he (p.2 • x))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_zero,
      Finset.smul_sum] at h2
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h2
    rw [mul_smul, mul_smul, smul_comm p.1 (e j)]
    rfl
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by
    rw [LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hj.symm,
      map_zero, zero_smul, smul_zero]] at h1
  rw [LinearMap.comp_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
    Algebra.linearMap_apply, map_one, one_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_right hx

variable {L A E M : Type*} [Field L] [Ring A] [Algebra L A] [IsSimpleRing A] [Algebra.IsCentral L A]
  [FiniteDimensional L A] [Field E] [Algebra L E] [AddCommGroup M] [Module L M] [Module A M]
  [IsScalarTower L A M] [Nontrivial M] [FiniteDimensional L M]

/-- **The dimension of a module over a central simple algebra** with a field of endomorphisms. -/
theorem finrank_mul_sq_le (φ : E →ₐ[L] Module.End A M) :
    finrank L A * finrank L E ^ 2 ≤ finrank L M ^ 2 := by
  let _ : Module E M := .compHom M φ.toRingHom
  have : IsScalarTower L E M := ⟨fun c e x => LinearMap.congr_fun (map_smul φ c e) x⟩
  have : SMulCommClass A E M := ⟨fun a e x => ((φ e).map_smul a x).symm⟩
  have : Module.Finite E M := .of_restrictScalars_finite L E M
  have h := (linearIndependent_toModuleEnd (E := E) (M := M) (finBasis L A)).fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_linearMap] at h
  rw [← finrank_mul_finrank L E M]
  nlinarith [Nat.mul_le_mul_right (finrank L E ^ 2) h]

/-- **The centraliser of a maximal field of endomorphisms** of a module over a central simple
algebra is the field. -/
theorem exists_apply_eq_of_commute {φ : E →ₐ[L] Module.End A M}
    (h : finrank L M ^ 2 ≤ finrank L A * finrank L E ^ 2) {z : Module.End A M}
    (hz : ∀ e, Commute z (φ e)) : ∃ e, φ e = z := by
  let _ : Module E M := .compHom M φ.toRingHom
  have : IsScalarTower L E M := ⟨fun c e x => LinearMap.congr_fun (map_smul φ c e) x⟩
  have : SMulCommClass A E M := ⟨fun a e x => ((φ e).map_smul a x).symm⟩
  have : Module.Finite E M := .of_restrictScalars_finite L E M
  have h1 := linearIndependent_toModuleEnd (E := E) (M := M) (finBasis L A)
  have h2 : Fintype.card (Fin (finrank L A)) = finrank E (M →ₗ[E] M) := by
    refine h1.fintype_card_le_finrank.antisymm ?_
    rw [Fintype.card_fin, finrank_linearMap]
    have h3 : 0 < finrank L M := finrank_pos
    rw [← finrank_mul_finrank L E M] at h h3
    have h4 : 0 < finrank L E ^ 2 := pow_pos (pos_of_mul_pos_left h3 (Nat.zero_le _)) 2
    refine le_of_mul_le_mul_right ?_ h4
    linarith [h]
  have h3 := h1.span_eq_top_of_card_eq_finrank' h2
  let z' : Module.End E M :=
    { z with map_smul' := fun e x => LinearMap.congr_fun (hz e) x }
  have h4 : z' ∈ Subalgebra.center E (Module.End E M) := Subalgebra.mem_center_iff.2 fun f => by
    have hf : f ∈ Submodule.span E (Set.range fun i => Module.toModuleEnd E (S := A) M
      (finBasis L A i)) := h3 ▸ trivial
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact LinearMap.ext fun x => (z.map_smul _ x).symm
    | zero => rw [zero_mul, mul_zero]
    | add f g _ _ hf hg => rw [add_mul, hf, hg, mul_add]
    | smul e f _ hf => rw [smul_mul_assoc, hf, mul_smul_comm]
  obtain ⟨e, he⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out h4)
  exact ⟨e, LinearMap.ext fun x => LinearMap.congr_fun he x⟩

/-- **Endomorphisms that commute with a large commutative algebra** of endomorphisms of a module
over a central simple algebra lie in a field `K`, if `K` is in all residue fields of the algebra. -/
theorem exists_algHom_of_commute {P K : Type*} [CommRing P] [Algebra L P] [Field K] [Algebra L K]
    (h : finrank L M ^ 2 ≤ finrank L A * finrank L K ^ 2) (f : P →ₐ[L] Module.End A M)
    (hP : ∀ m : Ideal P, m.IsMaximal → Nonempty (K →ₐ[L] P ⧸ m)) :
    ∃ g : K →ₐ[L] Module.End A M, ∀ z, (∀ a, Commute z (f a)) → ∃ a, g a = z := by
  let _ : Module P M := .compHom M f.toRingHom
  have : IsScalarTower L P M := ⟨fun c e x => LinearMap.congr_fun (map_smul f c e) x⟩
  have : SMulCommClass A P M := ⟨fun a e x => ((f e).map_smul a x).symm⟩
  have : Module.Finite P M := .of_restrictScalars_finite L P M
  obtain ⟨m, hm, hfm⟩ := Ideal.exists_le_maximal (Module.annihilator P M) (by
    rw [Ne, Module.annihilator_eq_top_iff]
    exact not_subsingleton M)
  obtain ⟨g⟩ := hP m hm
  let N : Submodule A M :=
    { carrier := {x | x ∈ (m • ⊤ : Submodule P M)}
      add_mem' := (m • ⊤ : Submodule P M).add_mem
      zero_mem' := (m • ⊤ : Submodule P M).zero_mem
      smul_mem' := fun a x hx => by
        change a • x ∈ (m • ⊤ : Submodule P M)
        refine Submodule.smul_induction_on hx (fun p hp x _ => ?_) fun x y hx hy => ?_
        · exact (smul_comm a p x) ▸ Submodule.smul_mem_smul hp trivial
        · exact smul_add a x y ▸ add_mem hx hy }
  have hpN (p : P) (hp : p ∈ m) (x : M) : f p x ∈ N :=
    (Submodule.smul_mem_smul hp trivial : p • x ∈ (m • ⊤ : Submodule P M))
  have hfN (p : P) : N ≤ N.comap (f p) := fun x hx =>
    ((m • ⊤ : Submodule P M).smul_mem p hx : p • x ∈ (m • ⊤ : Submodule P M))
  have hN : Nontrivial (M ⧸ N) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun h1 => ?_
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⊤ : Submodule P M) Module.Finite.fg_top fun x _ => (h1 ▸ trivial : x ∈ N)
    refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
    exact (Submodule.sub_mem_iff_right m
      (hfm (Module.mem_annihilator.2 fun x => hr' x trivial))).1 hr
  let q : P →ₐ[L] Module.End A (M ⧸ N) :=
    { toFun := fun p => N.mapQ N (f p) (hfN p)
      map_one' := by ext x; simp
      map_mul' := fun p p' => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun p p' => by ext x; simp
      commutes' := fun c => by ext x; simp }
  let _ := Ideal.Quotient.field m
  let φ : P ⧸ m →ₐ[L] Module.End A (M ⧸ N) := Ideal.Quotient.liftₐ m q fun p hp =>
    LinearMap.ext fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero N).2 (hpN p hp x)
  have : Module.Finite L (M ⧸ N) := .of_surjective (N.mkQ.restrictScalars L) N.mkQ_surjective
  have h1 := finrank_mul_sq_le φ
  -- the residue field is finite over `L`
  have h2 : Module.Finite L (P ⧸ m) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M ⧸ N)
    refine .of_injective (LinearMap.applyₗ' L x ∘ₗ φ.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun e he => by_contra fun h0 => hx ?_)
    refine (LinearMap.congr_fun (map_one φ) x).symm.trans ?_
    rw [← inv_mul_cancel₀ h0, map_mul]
    exact (congrArg (φ e⁻¹) he).trans (map_zero _)
  have : Module.Finite L K := .of_injective g.toLinearMap g.toRingHom.injective
  have h3 : finrank L K ≤ finrank L (P ⧸ m) :=
    LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.toRingHom.injective
  have h4 : finrank L (M ⧸ N) ≤ finrank L M :=
    LinearMap.finrank_le_finrank_of_surjective (f := N.mkQ.restrictScalars L) N.mkQ_surjective
  have h5 : finrank L M ^ 2 ≤ finrank L A * finrank L (P ⧸ m) ^ 2 :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2))
  have h6 : finrank L M = finrank L (M ⧸ N) :=
    ((Nat.pow_le_pow_iff_left two_ne_zero).1 (h5.trans h1)).antisymm h4
  have h7 : finrank L K = finrank L (P ⧸ m) := by
    refine h3.antisymm ((Nat.pow_le_pow_iff_left two_ne_zero).1
      (le_of_mul_le_mul_left (h1.trans ?_) (finrank_pos : 0 < finrank L A)))
    exact (Nat.pow_le_pow_left h4 2).trans h
  have h8 : Function.Injective N.mkQ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := L) (V := M) (V₂ := M ⧸ N) (f := N.mkQ.restrictScalars L) h6).2 N.mkQ_surjective
  have h9 : Function.Surjective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := L) (V := K) (V₂ := P ⧸ m) (f := g.toLinearMap) h7).1 g.toRingHom.injective
  let f' : P ⧸ m →ₐ[L] Module.End A M := Ideal.Quotient.liftₐ m f fun p hp =>
    LinearMap.ext fun x => h8 ((Submodule.Quotient.mk_eq_zero N).2 (hpN p hp x))
  refine ⟨f'.comp g, fun z hz => ?_⟩
  obtain ⟨e, he⟩ := exists_apply_eq_of_commute (φ := f') h5 (z := z) fun e => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective e
    exact hz p
  obtain ⟨a, rfl⟩ := h9 e
  exact ⟨a, he⟩

/-- **An endomorphism that commutes with two independent fields is a scalar.** -/
theorem exists_forall_apply_eq_smul {P₁ P₂ Ω : Type*} [CommRing P₁] [Algebra L P₁] [CommRing P₂]
    [Algebra L P₂] [Field Ω] [Algebra L Ω] {K₁ K₂ : IntermediateField L Ω} [Normal L K₁]
    (hK : K₁ ⊓ K₂ = ⊥) (h₁ : finrank L M ^ 2 ≤ finrank L A * finrank L K₁ ^ 2)
    (h₂ : finrank L M ^ 2 ≤ finrank L A * finrank L K₂ ^ 2) {f₁ : P₁ →ₐ[L] Module.End A M}
    {f₂ : P₂ →ₐ[L] Module.End A M}
    (hP₁ : ∀ m : Ideal P₁, m.IsMaximal → Nonempty (K₁ →ₐ[L] P₁ ⧸ m))
    (hP₂ : ∀ m : Ideal P₂, m.IsMaximal → Nonempty (K₂ →ₐ[L] P₂ ⧸ m)) {z : Module.End A M}
    (hz₁ : ∀ a, Commute z (f₁ a)) (hz₂ : ∀ a, Commute z (f₂ a)) : ∃ c : L, ∀ x, z x = c • x := by
  obtain ⟨g₁, hg₁⟩ := exists_algHom_of_commute h₁ f₁ hP₁
  obtain ⟨g₂, hg₂⟩ := exists_algHom_of_commute h₂ f₂ hP₂
  obtain ⟨a, rfl⟩ := hg₁ z hz₁
  obtain ⟨b, hb⟩ := hg₂ _ hz₂
  have h3 : minpoly L a = minpoly L b := by
    rw [← minpoly.algHom_eq g₂ g₂.toRingHom.injective, hb,
      minpoly.algHom_eq g₁ g₁.toRingHom.injective]
  have h4 : (b : Ω) ∈ K₁ := by
    obtain ⟨c, hc⟩ := (Normal.splits ‹Normal L K₁› a).mem_range_of_isRoot (i := algebraMap K₁ Ω)
      (x := (b : Ω)) (Polynomial.map_ne_zero (minpoly.ne_zero (Normal.isIntegral ‹Normal L K₁› a)))
      (by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot.def,
          Polynomial.eval_map_algebraMap, h3]
        exact (Polynomial.aeval_algebraMap_apply Ω b (minpoly L b)).trans
          (by rw [minpoly.aeval, map_zero]))
    exact hc ▸ c.2
  have h5 : (b : Ω) ∈ (⊥ : IntermediateField L Ω) := hK ▸ ⟨h4, b.2⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h5
  refine ⟨c, fun x => ?_⟩
  rw [← hb, show b = algebraMap L K₂ c from Subtype.ext hc.symm, AlgHom.commutes]
  rfl

end StatementNotions.GenusOne
