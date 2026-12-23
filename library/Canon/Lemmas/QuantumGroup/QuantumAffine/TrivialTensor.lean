/-
Classes and tensor products of trivial modules.
-/
import Canon.Lemmas.QuantumAffine.GrothendieckGroup
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelCharacter
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.QuantumGroup.HernandezLeclerc.Category
import Mathlib.Tactic.LinearCombination

/-!
# Trivial modules of quantum affine `sl(2)`

* `TrivialTensor.of_eq`: all trivial modules have one class.
* `TrivialTensor.isTensorProduct`: the tensor product of two trivial modules is trivial.
* `TrivialTensor.rank`: a homomorphism that sends every class to the dimension.
-/

open Module TensorProduct

namespace QuantumGroup.QuantumAffine.TrivialTensor

open _root_.QuantumAffine QuantumAffineExampleModules

variable {q : ℂˣ}

/-- Trivial modules of quantum affine `sl(2)` are isomorphic, so have one class. -/
theorem of_eq (hq : ¬ IsOfFinOrder q) {V W : TypeOneModule (CartanDatum.typeA 1) q}
    (hV : IsTrivialModule _ q V) (hW : IsTrivialModule _ q W) :
    RepGroup.of _ q V = RepGroup.of _ q W := by
  have hsimple : ∀ U : TypeOneModule (CartanDatum.typeA 1) q, IsTrivialModule _ q U →
      IsSimpleModule (QuantumAffine (CartanDatum.typeA 1) q) U := fun U hU => by
    have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ (n := 0) hU.1
    refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun u hu w => ?_⟩
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hU.1 hu w
    exact ⟨algebraMap ℂ _ c, algebraMap_smul _ c u⟩
  have := hsimple V hV
  have := hsimple W hW
  have : Nontrivial V := IsSimpleModule.nontrivial (QuantumAffine (CartanDatum.typeA 1) q) V
  have : Nontrivial W := IsSimpleModule.nontrivial (QuantumAffine (CartanDatum.typeA 1) q) W
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨e⟩ := nonempty_equiv_of_highest (fun i k hki => absurd (Subsingleton.elim k i) hki)
    hq V W hv hw (fun y => cartan_apply_of_isTrivialModule (qPow_sub_inv_ne_zero hq) V hV y v)
    (fun y => cartan_apply_of_isTrivialModule (qPow_sub_inv_ne_zero hq) W hW y w)
    (fun i n => (hV.2 v i).2 1 n) (fun i n => (hW.2 w i).2 1 n)
  exact RepGroup.of_congr e

/-- Where `k_i` acts as the identity, `k_i^{-1}` does too. -/
theorem k_neg_smul {V : TypeOneModule (CartanDatum.typeA 1) q}
    (hV : ∀ (v : V) i, k (CartanDatum.typeA 1) q 1 i • v = v) (s : ℤˣ) (i : Fin 1) (v : V) :
    k (CartanDatum.typeA 1) q s i • v = v := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hV v i
  · conv_lhs => rw [← hV v i, ← mul_smul]
    have := k_mul_k_neg (C := CartanDatum.typeA 1) (q := q) (-1) i
    rw [neg_neg] at this
    rw [this, one_smul]

/-- For `sl(2)` modules with trivial action tensor to every such module of the right
dimension. -/
theorem isTensorProduct_of_act_trivial {V W T : TypeOneModule (CartanDatum.typeA 1) q}
    (hV : ∀ (v : V) i, k (CartanDatum.typeA 1) q 1 i • v = v ∧
      ∀ s r, x (CartanDatum.typeA 1) q s i r • v = 0)
    (hW : ∀ (w : W) i, k (CartanDatum.typeA 1) q 1 i • w = w ∧
      ∀ s r, x (CartanDatum.typeA 1) q s i r • w = 0)
    (hT : ∀ (t : T) i, k (CartanDatum.typeA 1) q 1 i • t = t ∧
      ∀ s r, x (CartanDatum.typeA 1) q s i r • t = 0)
    (hdim : Module.finrank ℂ T = Module.finrank ℂ V * Module.finrank ℂ W) :
    IsTensorProduct _ q V W T := by
  let φ : V ⊗[ℂ] W ≃ₗ[ℂ] T := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_tensorProduct, hdim])
  have hkT : ∀ (s : ℤˣ) (i : Fin 1) (t : T), k (CartanDatum.typeA 1) q s i • t = t :=
    k_neg_smul fun t i => (hT t i).1
  have hθ : ∀ s : ℤˣ, kTheta (CartanDatum.typeA 1) q [] 0 s = k (CartanDatum.typeA 1) q s 0 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  have he : ∀ {U : TypeOneModule (CartanDatum.typeA 1) q},
      (∀ (u : U) i, k (CartanDatum.typeA 1) q 1 i • u = u ∧
        ∀ s r, x (CartanDatum.typeA 1) q s i r • u = 0) → ∀ u : U,
      eZero (CartanDatum.typeA 1) q [] 0 • u = 0 ∧ fZero (CartanDatum.typeA 1) q [] 0 • u = 0 := by
    intro U hU u
    simp only [eZero, fZero, List.foldr_nil, mul_smul, hθ, k_neg_smul fun u i => (hU u i).1,
      fun s i r => (hU u i).2 s r]
    exact ⟨trivial, trivial⟩
  refine ⟨[], 0, isHighestRootPath_nil, φ, fun v w => ?_⟩
  simp only [(he hT _).1, (he hV _).1, (he hW _).1, (he hT _).2, (he hV _).2, (he hW _).2,
    fun s i r => (hT (φ (v ⊗ₜ w)) i).2 s r, fun s i r => (hV v i).2 s r,
    fun s i r => (hW w i).2 s r, hθ, hkT, k_neg_smul (fun v i => (hV v i).1), k_neg_smul (fun w i => (hW w i).1), zero_tmul, tmul_zero,
    add_zero, map_zero, implies_true, and_self]

/-- For `sl(2)` a trivial module is the tensor product of any two trivial modules. -/
theorem isTensorProduct {V W T : TypeOneModule (CartanDatum.typeA 1) q}
    (hV : IsTrivialModule _ q V) (hW : IsTrivialModule _ q W) (hT : IsTrivialModule _ q T) :
    IsTensorProduct _ q V W T :=
  isTensorProduct_of_act_trivial hV.2 hW.2 hT.2 (by rw [hV.1, hW.1, hT.1])

/-- Some homomorphism sends every class to the dimension of the module. -/
theorem exists_rank {I : Type} (C : CartanDatum I) (q : ℂˣ) :
    ∃ ψ : RepGroup C q →+ ℤ, ∀ M, ψ (RepGroup.of C q M) = Module.finrank ℂ M := by
  let χ : FreeAbelianGroup (TypeOneModule C q) →+ ℤ :=
    FreeAbelianGroup.lift fun M => (Module.finrank ℂ M : ℤ)
  refine ⟨QuotientAddGroup.lift _ χ ((AddSubgroup.closure_le _).2 ?_), fun M =>
    FreeAbelianGroup.lift_apply_of _ M⟩
  rintro _ ⟨N, M, P, f, g, hf, hg, h, rfl⟩
  let f' := f.restrictScalars ℂ
  let g' := g.restrictScalars ℂ
  have h1 : Module.finrank ℂ M = Module.finrank ℂ N + Module.finrank ℂ P := by
    rw [← LinearMap.finrank_range_add_finrank_ker g',
      LinearMap.range_eq_top.2 (show Function.Surjective g' from hg), finrank_top,
      LinearMap.exact_iff.1 (show Function.Exact f' g' from h),
      LinearMap.finrank_range_of_inj (f := f') hf, add_comm]
  simp [χ, h1]

/-- At `q = 2` the classes of the trivial modules span the multiples of one class. -/
theorem classGroup_eq :
    classGroup (CartanDatum.typeA 1) two (IsTrivialModule (CartanDatum.typeA 1) two) =
      AddSubgroup.zmultiples (RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) ((AddSubgroup.zmultiples_le).2
    (AddSubgroup.subset_closure ⟨_, isTrivialModule_unitModule _ _, rfl⟩))
  rintro _ ⟨V, hV, rfl⟩
  rw [of_eq (q := two) (fun h => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact two_pow_ne_one n hn.ne' h1) hV (isTrivialModule_unitModule _ _)]
  exact AddSubgroup.mem_zmultiples _

/-- The class of the trivial module has infinite order. -/
theorem zsmul_inj {m n : ℤ}
    (h : m • RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two) =
      n • RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two)) : m = n := by
  obtain ⟨ψ, hψ⟩ := exists_rank (CartanDatum.typeA 1) two
  simpa [map_zsmul, hψ, (isTrivialModule_unitModule (CartanDatum.typeA 1) two).1]
    using congrArg ψ h

/-- A ring of rational numbers that are all integers maps isomorphically onto the span of the
trivial class, `1` to the class and products to tensor products. -/
theorem exists_ringIso (A : Subring ℚ) (hA : A ≤ (Int.castRingHom ℚ).range) :
    ∃ Φ : A →+ RepGroup (CartanDatum.typeA 1) two, Function.Injective Φ ∧
      Φ.range = classGroup (CartanDatum.typeA 1) two (IsTrivialModule (CartanDatum.typeA 1) two) ∧
      Φ 1 = RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two) ∧
      (∀ a, Φ a = (a : ℚ).num • RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two)) ∧
      ∀ (a b : A) (V W T : TypeOneModule (CartanDatum.typeA 1) two),
        IsTrivialModule _ two V → IsTrivialModule _ two W → IsTensorProduct _ two V W T →
        Φ a = RepGroup.of _ two V → Φ b = RepGroup.of _ two W →
        Φ (a * b) = RepGroup.of _ two T := by
  set cls := RepGroup.of _ two (unitModule (CartanDatum.typeA 1) two) with hcl
  have hnum : ∀ a : A, ((a : ℚ).num : ℚ) = a := fun a => by
    obtain ⟨n, hn⟩ := hA a.2
    simp [← hn]
  have hadd : ∀ a b : A, ((a + b : A) : ℚ).num = (a : ℚ).num + (b : ℚ).num := fun a b =>
    Int.cast_injective (α := ℚ) (by rw [hnum, Subring.coe_add, Int.cast_add, hnum, hnum])
  let Φ : A →+ RepGroup (CartanDatum.typeA 1) two :=
    { toFun := fun a => (a : ℚ).num • cls
      map_zero' := by simp
      map_add' := fun a b => by rw [hadd, add_zsmul] }
  have hΦ : ∀ a, Φ a = (a : ℚ).num • cls := fun _ => rfl
  have hq2 : ¬ IsOfFinOrder two := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact two_pow_ne_one n hn.ne' h1
  have hone : ∀ (x : A) U, IsTrivialModule _ two U → Φ x = RepGroup.of _ two U →
      (x : ℚ) = 1 := by
    intro x U hU hx
    rw [hΦ, of_eq hq2 hU (isTrivialModule_unitModule _ _)] at hx
    rw [← hnum x, zsmul_inj (hx.trans (one_zsmul cls).symm), Int.cast_one]
  refine ⟨Φ, fun a b h => ?_, ?_, by simp [hΦ], hΦ, fun a b V W T hV hW hT ha hb => ?_⟩
  · rw [hΦ, hΦ] at h
    exact Subtype.ext (by rw [← hnum a, ← hnum b, zsmul_inj h])
  · rw [classGroup_eq]
    ext z
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(a : ℚ).num, (hΦ a).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨n, intCast_mem A n⟩, by simp [hΦ, hcl]⟩
  · have hT1 : IsTrivialModule _ two T := isTrivialModule_of_finrank_one _ _
      (fun i n hn => by rw [Fin.eq_zero i, qPow_A1]; exact two_pow_ne_one n hn) T
      (by rw [finrank_of_isTensorProduct hT, hV.1, hW.1])
    rw [hΦ, of_eq hq2 hT1 (isTrivialModule_unitModule _ _), Subring.coe_mul, hone a V hV ha,
      hone b W hW hb]
    simp [hcl]

/-- The trivial module of `sl(2)` is a real simple module. -/
theorem isRealSimple (q : ℂˣ) :
    IsRealSimple (CartanDatum.typeA 1) q (unitModule (CartanDatum.typeA 1) q) :=
  ⟨isSimpleModule_signModule _ q _ _ _, ⟨unitModule _ q,
    isTensorProduct (isTrivialModule_unitModule _ q) (isTrivialModule_unitModule _ q)
      (isTrivialModule_unitModule _ q)⟩, fun T hT =>
    { toIsSimpleOrder := is_simple_module_of_finrank_eq_one (K := ℂ) (by
        rw [finrank_of_isTensorProduct hT, (isTrivialModule_unitModule _ q).1]) }⟩

/-- The parameter `2` has infinite order. -/
theorem not_isOfFinOrder_two : ¬ IsOfFinOrder QuantumAffineExampleModules.two := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact two_pow_ne_one n hn.ne' h1

end QuantumGroup.QuantumAffine.TrivialTensor
