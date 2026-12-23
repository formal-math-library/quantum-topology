import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Int.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Data.ZMod.QuotientRing

/-!
# Surjectivity modulo every prime, and base change of kernels

A map of abelian groups with finitely generated cokernel is surjective if it is so modulo every
prime.
The kernel of a surjection onto a projective module commutes with base change.

## Main statements

* `LinearMap.surjective_of_forall_prime`: the criterion over the integers.
* `IsBaseChange.surjective_of_forall_prime`: the same criterion, read on base changes.
* `IsBaseChange.ker_of_surjective`: base change of the kernel.
* `IsBaseChange.of_retract`: a retract of a base change is a base change.
* `IsBaseChange.finrank_eq_of_free`: base change keeps the rank of a finite free module.
-/

open Function

namespace LinearMap

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A map of abelian groups with finitely generated cokernel is surjective if it is surjective
modulo every prime. -/
theorem surjective_of_forall_prime (f : M →ₗ[ℤ] N) {T : Submodule ℤ N} (hT : T.FG)
    (hfT : range f ⊔ T = ⊤)
    (h : ∀ p : ℕ, p.Prime → ∀ y, ∃ x z, f x + (p : ℤ) • z = y) : Surjective f := by
  let Q := N ⧸ range f
  have : Module.Finite ℤ Q := ⟨by
    have e : T.map (range f).mkQ = ⊤ := by
      simpa [Submodule.map_sup, Submodule.mkQ_map_self] using
        congrArg (Submodule.map (range f).mkQ) hfT
    exact e ▸ hT.map _⟩
  have key (p : ℕ) (hp : p.Prime) : ∃ r : ℤ, r - 1 ∈ Ideal.span {(p : ℤ)} ∧
      ∀ q : Q, r • q = 0 := by
    have hle : (⊤ : Submodule ℤ Q) ≤ Ideal.span {(p : ℤ)} • ⊤ := by
      intro q _
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, z, rfl⟩ := h p hp y
      have h0 : Submodule.Quotient.mk (p := range f) (f x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (mem_range_self f x)
      rw [Submodule.Quotient.mk_add, h0, zero_add, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
      Module.Finite.fg_top hle
    exact ⟨r, hr, fun q => hr' q trivial⟩
  have hann : Module.annihilator ℤ Q = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨n, rfl⟩ := (IsPrincipalIdealRing.principal m).principal
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨r, hr, hr'⟩ := key 2 Nat.prime_two
      obtain rfl : r = 0 := by simpa using hle (Module.mem_annihilator.2 hr')
      norm_num [Ideal.mem_span_singleton] at hr
    · have hp : Prime n := (Ideal.span_singleton_prime hn).1 hm.isPrime
      obtain ⟨r, hr, hr'⟩ := key n.natAbs (Int.prime_iff_natAbs_prime.1 hp)
      rw [Int.span_natAbs] at hr
      have := (Ideal.span {n}).sub_mem (hle (Module.mem_annihilator.2 hr')) hr
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using this))
  intro y
  have := (Module.mem_annihilator.1 (hann.symm ▸ trivial : (1 : ℤ) ∈ Module.annihilator ℤ Q))
    (Submodule.Quotient.mk y)
  rw [one_smul, Submodule.Quotient.mk_eq_zero] at this
  exact this

end LinearMap

namespace IsBaseChange

section Prime

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A map of abelian groups with finitely generated cokernel is surjective if, for every prime `p`,
its base change to `ZMod p` is surjective. -/
theorem surjective_of_forall_prime (f : M →ₗ[ℤ] N) {T : Submodule ℤ N} (hT : T.FG)
    (hfT : LinearMap.range f ⊔ T = ⊤)
    (h : ∀ (p : ℕ) [Fact p.Prime], Surjective (f.baseChange (ZMod p))) : Surjective f := by
  refine f.surjective_of_forall_prime hT hfT fun p hp y => ?_
  have := Fact.mk hp
  obtain ⟨w, hw⟩ := h p (1 ⊗ₜ y)
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective ℤ M (ZMod p)
    (ZMod.ringHom_surjective (algebraMap ℤ (ZMod p))) w
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let e := (TensorProduct.congr (Int.quotientSpanNatEquivZMod p).symm.toAddEquiv.toIntLinearEquiv
    (LinearEquiv.refl ℤ N)).trans (TensorProduct.quotTensorEquivQuotSMul N I)
  have he (z : N) : e (1 ⊗ₜ z) = Submodule.Quotient.mk z := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AddEquiv.toIntLinearEquiv, RingEquiv.toAddEquiv_eq_coe]
    simp
  have h0 : (Submodule.Quotient.mk (f x) : N ⧸ I • (⊤ : Submodule ℤ N)) =
      Submodule.Quotient.mk y :=
    (he _).symm.trans ((congrArg e (by simpa using hw)).trans (he y))
  rw [eq_comm, Submodule.Quotient.eq, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h0
  obtain ⟨z, -, hz⟩ := h0
  exact ⟨x, z, by rw [hz, add_sub_cancel]⟩

end Prime

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module R M] [Module R N] [Module R M'] [Module R N'] [Module S M'] [Module S N']
  [IsScalarTower R S M'] [IsScalarTower R S N']
  {i : M →ₗ[R] M'} {j : N →ₗ[R] N'} {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'}

/-- The map on kernels induced by a commutative square. -/
def kerMap (h : ∀ x, f' (i x) = j (f x)) : LinearMap.ker f →ₗ[R] LinearMap.ker f' where
  toFun x := ⟨i x, by simp [h]⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp)

omit [IsScalarTower R S M'] in
/-- A base change of a surjection is surjective. -/
theorem surjective_of_surjective (hj : IsBaseChange S j) (h : ∀ x, f' (i x) = j (f x))
    (hf : Surjective f) : Surjective f' := by
  intro y
  induction y using hj.inductionOn with
  | zero => exact ⟨0, map_zero _⟩
  | tmul n => obtain ⟨m, rfl⟩ := hf n; exact ⟨i m, h m⟩
  | smul s n hn => obtain ⟨m, rfl⟩ := hn; exact ⟨s • m, map_smul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb; exact ⟨u + v, map_add _ _ _⟩

/-- The kernel of a surjection onto a projective module commutes with base change. -/
theorem ker_of_surjective [Module.Projective R N] (hi : IsBaseChange S i) (hj : IsBaseChange S j)
    (h : ∀ x, f' (i x) = j (f x)) (hf : Surjective f) : IsBaseChange S (kerMap h) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  replace hs (y) : f (s y) = y := LinearMap.congr_fun hs y
  let s' : N' →ₗ[S] M' := hj.lift (i.comp s)
  have hs'j (y) : s' (j y) = i (s y) := hj.lift_eq _ y
  have hs' : f'.comp s' = LinearMap.id :=
    hj.algHom_ext _ _ fun y => by simp [hs'j, h, hs]
  let π : M →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s.comp f).codRestrict _ fun x => by simp [hs]
  let π' : M' →ₗ[S] LinearMap.ker f' :=
    (LinearMap.id - s'.comp f').codRestrict _ fun x => by
      simpa [sub_eq_zero] using (LinearMap.congr_fun hs' (f' x)).symm
  have hπ (x) : π' (i x) = kerMap h (π x) :=
    Subtype.ext (by simp [π, π', kerMap, h, hs'j])
  have hπi (x : LinearMap.ker f) : π x = x := Subtype.ext (by simp [π, LinearMap.mem_ker.1 x.2])
  have hπ'i (x : LinearMap.ker f') : π' x = x :=
    Subtype.ext (by simp [π', LinearMap.mem_ker.1 x.2])
  refine of_lift_unique _ fun Q _ _ _ _ g => ?_
  refine ⟨(hi.lift (g.comp π)).comp (LinearMap.ker f').subtype, ?_, fun G hG => ?_⟩
  · ext x
    simp [kerMap, hi.lift_eq, hπi]
  · have hGπ : G.comp π' = hi.lift (g.comp π) := hi.algHom_ext _ _ fun x => by
      rw [hi.lift_eq, ← hG]
      simp [hπ]
    ext x
    rw [← hGπ]
    simp [hπ'i]

omit [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N'] [Module S N']
  [IsScalarTower R S N'] in
/-- A retract of a base change is a base change. -/
theorem of_retract {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] [Module R A] [Module R A']
    [Module S A'] [IsScalarTower R S A'] {j : A →ₗ[R] A'} (hi : IsBaseChange S i)
    {s : A →ₗ[R] M} {r : M →ₗ[R] A} {s' : A' →ₗ[S] M'} {r' : M' →ₗ[S] A'}
    (hrs : ∀ a, r (s a) = a) (hrs' : ∀ a, r' (s' a) = a) (hs : ∀ a, s' (j a) = i (s a))
    (hr : ∀ x, r' (i x) = j (r x)) : IsBaseChange S j := by
  refine of_lift_unique _ fun Q _ _ _ _ g => ?_
  refine ⟨(hi.lift (g.comp r)).comp s', ?_, fun G hG => ?_⟩
  · ext a
    simp [hs, hi.lift_eq, hrs]
  · have hGr : G.comp r' = hi.lift (g.comp r) := hi.algHom_ext _ _ fun x => by
      rw [hi.lift_eq, ← hG]
      simp [hr]
    ext a
    rw [← hGr]
    simp [hrs']

omit [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N'] [Module S N']
  [IsScalarTower R S N'] in
/-- Base change keeps the rank of a finite free module; the scalars need not act faithfully. -/
theorem finrank_eq_of_free [Nontrivial S] [Module.Free R M] [Module.Finite R M]
    (hi : IsBaseChange S i) : Module.finrank S M' = Module.finrank R M := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  rw [Module.finrank_eq_card_basis (hi.basis (Module.Free.chooseBasis R M)),
    Module.finrank_eq_card_basis (Module.Free.chooseBasis R M)]

end IsBaseChange
