import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.LinearCombination

/-!
# Finite free resolutions over polynomial rings

A module has a finite free resolution if it is reached from a finite free module by finitely
many presentations with finite free sources. This property passes to extensions, to cokernels of
injections and along flat base change. By Serre's theorem it passes from all finitely generated
modules over a Noetherian ring `A` to all those over `A[X]`, so all finitely generated modules
over polynomial rings over a principal ideal domain and over their localisations have such
resolutions, and their finitely generated projective modules are stably free.

## Main statements

* `Canon.FreeResolution.polynomial`: Serre's step from `A` to `A[X]`.
* `Canon.FreeResolution.mvPolynomial`: polynomial rings over a principal ideal domain.
* `Canon.FreeResolution.isStablyFree`: finitely generated projective modules are stably free.
* `Canon.FreeResolution.isStablyFree_localization_mvPolynomial`: in any number of variables.
-/

open TensorProduct Function

universe u v w

namespace Canon

namespace FreeResolution

/-- `M` has a free resolution of length at most `n` by finitely generated modules. -/
def HasLengthLE (R : Type u) [CommRing R] :
    ℕ → (M : Type u) → [AddCommGroup M] → [Module R M] → Prop
  | 0, M, _, _ => Module.Finite R M ∧ Module.Free R M
  | n + 1, M, _, _ => ∃ (k : ℕ) (f : (Fin k → R) →ₗ[R] M),
      Surjective f ∧ HasLengthLE R n (LinearMap.ker f)

/-- Every finitely generated module has a finite free resolution. -/
def ForallFinite (R : Type u) [CommRing R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → ∃ n, HasLengthLE R n M

variable {R : Type u} [CommRing R] {M M' M'' : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {n m : ℕ}

lemma HasLengthLE.equiv (h : HasLengthLE R n M) (e : M ≃ₗ[R] M') : HasLengthLE R n M' := by
  cases n with
  | zero =>
    have := h.1
    have := h.2
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  | succ n =>
    obtain ⟨k, f, hf, hK⟩ := h
    refine ⟨k, e.toLinearMap ∘ₗ f, e.surjective.comp hf, ?_⟩
    rwa [LinearEquiv.ker_comp]

lemma HasLengthLE.finite (h : HasLengthLE R n M) : Module.Finite R M := by
  cases n with
  | zero => exact h.1
  | succ n =>
    obtain ⟨k, f, hf, -⟩ := h
    exact Module.Finite.of_surjective f hf

lemma HasLengthLE.of_surjective {F : Type u} [AddCommGroup F] [Module R F] [Module.Finite R F]
    [Module.Free R F] (f : F →ₗ[R] M) (hf : Surjective f)
    (h : HasLengthLE R n (LinearMap.ker f)) : HasLengthLE R (n + 1) M := by
  let e : (Fin _ → R) ≃ₗ[R] F :=
    ((Module.Free.chooseBasis R F).reindex (Fintype.equivFin _)).equivFun.symm
  refine ⟨_, f ∘ₗ e.toLinearMap, hf.comp e.surjective, h.equiv ?_⟩
  exact (e.ofSubmodule' (LinearMap.ker f)).symm

lemma HasLengthLE.succ {M : Type u} [AddCommGroup M] [Module R M] (h : HasLengthLE R n M) :
    HasLengthLE R (n + 1) M := by
  induction n generalizing M with
  | zero =>
    have := h.1
    have := h.2
    refine .of_surjective (LinearMap.id : M →ₗ[R] M) surjective_id ?_
    have : Subsingleton (LinearMap.ker (LinearMap.id : M →ₗ[R] M)) :=
      ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨k, f, hf, hK⟩ := h
    exact ⟨k, f, hf, ih hK⟩

lemma HasLengthLE.mono (h : HasLengthLE R n M) (hnm : n ≤ m) : HasLengthLE R m M := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma HasLengthLE.extension {M M' M'' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup M''] [Module R M''] (i : M' →ₗ[R] M) (p : M →ₗ[R] M'')
    (hi : Injective i) (hip : Exact i p) (hp : Surjective p) (h' : HasLengthLE R n M')
    (h'' : HasLengthLE R n M'') : HasLengthLE R n M := by
  induction n generalizing M M' M'' with
  | zero =>
    have := h'.1
    have := h'.2
    have := h''.1
    have := h''.2
    obtain ⟨l, hl⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
    let e := i.coprod l
    have hpl : ∀ x, p (l x) = x := fun x => congrFun (congrArg DFunLike.coe hl) x
    have he : Bijective e := by
      refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_), fun y => ?_⟩
      · have h2 : x.2 = 0 := by simpa [e, hip.apply_apply_eq_zero, hpl] using congrArg p hx
        have h1 : x.1 = 0 := hi (by simpa [e, h2] using hx)
        exact Prod.ext h1 h2
      · obtain ⟨a, ha⟩ := (hip (y - l (p y))).1 (by simp [hpl])
        exact ⟨(a, p y), by simp [e, ha]⟩
    exact HasLengthLE.equiv (n := 0) ⟨inferInstance, inferInstance⟩ (LinearEquiv.ofBijective e he)
  | succ n ih =>
    obtain ⟨a, f', hf', hK'⟩ := h'
    obtain ⟨b, f'', hf'', hK''⟩ := h''
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p f'' hp
    have hg' : ∀ x, p (g x) = f'' x := fun x => congrFun (congrArg DFunLike.coe hg) x
    let h := (i ∘ₗ f').coprod g
    refine HasLengthLE.of_surjective h (fun y => ?_) ?_
    · obtain ⟨x, hx⟩ := hf'' (p y)
      obtain ⟨z, hz⟩ := (hip (y - g x)).1 (by simp [hg', hx])
      obtain ⟨w, rfl⟩ := hf' z
      exact ⟨(w, x), by simp [h, hz]⟩
    · let q : LinearMap.ker h →ₗ[R] LinearMap.ker f'' :=
        (LinearMap.snd R (Fin a → R) (Fin b → R)).restrict fun x hx => by
          have := congrArg p (LinearMap.mem_ker.1 hx)
          simpa [h, hip.apply_apply_eq_zero, hg'] using this
      let j : LinearMap.ker f' →ₗ[R] LinearMap.ker h :=
        (LinearMap.inl R (Fin a → R) (Fin b → R)).restrict fun x hx => by
          simp only [LinearMap.mem_ker] at hx ⊢
          simp [h, hx]
      refine ih j q (fun x y hxy => ?_) (fun x => ⟨fun hx => ?_, ?_⟩) (fun x => ?_) hK' hK''
      · exact Subtype.ext (congrArg (fun z : LinearMap.ker h => z.1.1) hxy)
      · have h2 : x.1.2 = 0 := congrArg Subtype.val hx
        have h1 : i (f' x.1.1) = 0 := by
          simpa only [h, LinearMap.coprod_apply, h2, map_zero, add_zero, LinearMap.comp_apply]
            using LinearMap.mem_ker.1 x.2
        exact ⟨⟨x.1.1, hi (by simpa using h1)⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext rfl
      · obtain ⟨z, hz⟩ := (hip (g x.1)).1 (by simpa only [hg', LinearMap.mem_ker] using x.2)
        obtain ⟨y, hy⟩ := hf' z
        exact ⟨⟨(-y, x.1), by simp [h, hy, hz]⟩, Subtype.ext rfl⟩

lemma exists_extension (i : M' →ₗ[R] M) (p : M →ₗ[R] M'') (hi : Injective i) (hip : Exact i p)
    (hp : Surjective p) (h' : ∃ n, HasLengthLE R n M') (h'' : ∃ n, HasLengthLE R n M'') :
    ∃ n, HasLengthLE R n M :=
  let ⟨a, ha⟩ := h'
  let ⟨b, hb⟩ := h''
  ⟨max a b, .extension i p hi hip hp (ha.mono (le_max_left a b)) (hb.mono (le_max_right a b))⟩

lemma exists_cokernel (i : M' →ₗ[R] M) (p : M →ₗ[R] M'') (hi : Injective i) (hip : Exact i p)
    (hp : Surjective p) (h' : ∃ n, HasLengthLE R n M') (h : ∃ n, HasLengthLE R n M) :
    ∃ n, HasLengthLE R n M'' := by
  obtain ⟨a, ha⟩ := h'
  obtain ⟨b, hb⟩ := h
  obtain ⟨k, f, hf, hK⟩ := hb.mono (show b ≤ max a b + 1 by omega)
  refine ⟨max a b + 1, k, p ∘ₗ f, hp.comp hf, ?_⟩
  have hle : LinearMap.ker f ≤ LinearMap.ker (p ∘ₗ f) := LinearMap.ker_le_ker_comp f p
  let e := LinearEquiv.ofInjective i hi
  have hmem : ∀ x ∈ LinearMap.ker (p ∘ₗ f), f x ∈ LinearMap.range i := fun x hx =>
    (hip (f x)).1 hx
  let q : LinearMap.ker (p ∘ₗ f) →ₗ[R] M' := e.symm.toLinearMap ∘ₗ f.restrict hmem
  refine .extension (Submodule.inclusion hle) q (Submodule.inclusion_injective hle)
    (LinearMap.exact_iff.2 ?_) (fun y => ?_) hK (ha.mono (le_max_left a b))
  · ext x
    simp only [q, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.range_inclusion, Submodule.mem_comap]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · obtain ⟨x, hx⟩ := hf (i y)
    exact ⟨⟨x, by simp [hx, hip.apply_apply_eq_zero]⟩,
      e.injective (Subtype.ext (by simp [q, hx, e]))⟩

lemma HasLengthLE.baseChange (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
    {M : Type u} [AddCommGroup M] [Module R M] (h : HasLengthLE R n M) :
    HasLengthLE S n (S ⊗[R] M) := by
  induction n generalizing M with
  | zero =>
    have := h.1
    have := h.2
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨k, f, hf, hK⟩ := h
    refine .of_surjective (f.baseChange S) (LinearMap.lTensor_surjective S hf) ?_
    let j := (LinearMap.ker f).subtype.baseChange S
    have hj : Injective j :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker f).injective_subtype
    have hx : Exact j (f.baseChange S) := lTensor_exact S (LinearMap.exact_subtype_ker_map f) hf
    exact (ih hK).equiv ((LinearEquiv.ofInjective j hj).trans (LinearEquiv.ofEq _ _
      (LinearMap.exact_iff.1 hx).symm))

lemma forallFinite_of_isPrincipalIdealRing (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] : ForallFinite R := fun M _ _ _ => by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  exact ⟨1, k, f, hf, inferInstance, inferInstance⟩

/-- The property passes to localisations. -/
lemma ForallFinite.of_isLocalization (hR : ForallFinite R) (S : Type u) [CommRing S] [Algebra R S]
    (T : Submonoid R) [IsLocalization T S] : ForallFinite S := fun N _ _ hN => by
  let _ : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := IsLocalization.flat S T
  obtain ⟨s, hs⟩ := hN.fg_top
  let M := Submodule.span R (s : Set N)
  have : IsLocalizedModule T M.subtype :=
    { map_units := fun t => by
        rw [Module.End.isUnit_iff]
        obtain ⟨u, hu⟩ := IsLocalization.map_units S t
        refine ⟨fun x y hxy => ?_, fun y => ⟨(↑u⁻¹ : S) • y, ?_⟩⟩
        · have hxy' : (u : S) • x = (u : S) • y := by
            rw [hu, algebraMap_smul, algebraMap_smul]
            simpa using hxy
          simpa [smul_smul] using congrArg ((↑u⁻¹ : S) • ·) hxy'
        · rw [Module.algebraMap_end_apply, ← algebraMap_smul S, smul_smul, ← hu, Units.mul_inv,
            one_smul]
      surj := fun y => by
        obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span T S (s : Set N) y
          (by rw [hs]; trivial)
        exact ⟨(⟨(t : R) • y, ht⟩, t), rfl⟩
      exists_of_eq := fun h => ⟨1, by simpa using Subtype.ext h⟩ }
  obtain ⟨n, hn⟩ := hR M ⟨(Submodule.fg_top M).2 ⟨s, rfl⟩⟩
  exact ⟨n, (hn.baseChange S).equiv (IsLocalizedModule.isBaseChange T S M.subtype).equiv⟩

/-- The property passes along isomorphisms of rings. -/
lemma ForallFinite.of_ringEquiv (hR : ForallFinite R) {S : Type u} [CommRing S] (e : R ≃+* S) :
    ForallFinite S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
  have := IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid R)
    (S := R) (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)
  exact hR.of_isLocalization S ⊥

section Polynomial

open Polynomial

variable {A : Type u} [CommRing A]

/-- An element of an ideal of `A[X]` outside the extension of its trace `I` on `A` gives,
after multiplying by a power of a scalar outside `I`, a generator modulo that extension. -/
lemma exists_principal_modulo (P : Ideal A[X]) (I : Ideal A) (hI : P.comap C = I)
    (hP : ¬ P ≤ I.map C) :
    ∃ f : A[X], f ∈ P ∧ f ∉ I.map C ∧ ∃ a ∉ I, ∀ g ∈ P, ∃ k : ℕ,
      C (a ^ k) * g ∈ Ideal.span {f} ⊔ I.map C := by
  classical
  have hQ : I.map C ≤ P := Ideal.map_le_iff_le_comap.2 hI.ge
  obtain ⟨g₀, hg₀, hg₀'⟩ := SetLike.not_le_iff_exists.1 hP
  have hex : ∃ d, ∃ f ∈ P, f ∉ I.map C ∧ f.natDegree = d := ⟨_, g₀, hg₀, hg₀', rfl⟩
  obtain ⟨f, hfP, hfQ, hfd⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ P, g ∉ I.map C → f.natDegree ≤ g.natDegree := fun g h h' =>
    hfd ▸ Nat.find_min' hex ⟨g, h, h', rfl⟩
  have hfa : f.leadingCoeff ∉ I := fun ha => by
    have hm : C f.leadingCoeff * X ^ f.natDegree ∈ I.map C :=
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C ha)
    have hel : f.eraseLead ∉ I.map C := fun h => hfQ <| by
      rw [← f.eraseLead_add_C_mul_X_pow]; exact add_mem h hm
    have helP : f.eraseLead ∈ P := by
      rw [← f.self_sub_C_mul_X_pow]; exact sub_mem hfP (hQ hm)
    rcases f.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (hmin _ helP hel).not_gt h
    · exact hel (h ▸ zero_mem _)
  refine ⟨f, hfP, hfQ, _, hfa, fun g hg => ?_⟩
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
  by_cases hgQ : g ∈ I.map C
  · exact ⟨0, by simpa using Ideal.mem_sup_right hgQ⟩
  have hle := hmin g hg hgQ
  set g' := C f.leadingCoeff * g - C g.leadingCoeff * X ^ (g.natDegree - f.natDegree) * f with hg'
  have hg'P : g' ∈ P := sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hfP)
  suffices ∃ k, C (f.leadingCoeff ^ k) * g' ∈ Ideal.span {f} ⊔ I.map C by
    obtain ⟨k, hk⟩ := this
    refine ⟨k + 1, ?_⟩
    have h2 : C (f.leadingCoeff ^ k) * (C g.leadingCoeff * X ^ (g.natDegree - f.natDegree) * f) ∈
        Ideal.span {f} ⊔ I.map C := by
      rw [← mul_assoc]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
    have := add_mem hk h2
    rwa [hg', ← mul_add, sub_add_cancel, ← mul_assoc, ← C_mul, ← pow_succ] at this
  by_cases hg'Q : g' ∈ I.map C
  · exact ⟨0, by simpa using Ideal.mem_sup_right hg'Q⟩
  have hnd : g'.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hd.le) ?_)
    refine natDegree_mul_le.trans ?_
    have := natDegree_C_mul_X_pow_le g.leadingCoeff (g.natDegree - f.natDegree)
    omega
  have hc : g'.coeff d = 0 := by
    rw [hg', coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
      ← hd, Nat.sub_sub_self hle, coeff_natDegree, coeff_natDegree, mul_comm, sub_self]
  rcases hnd.lt_or_eq with h | h
  · exact ih _ h g' hg'P rfl
  · refine absurd (show g' = 0 from leadingCoeff_eq_zero.1 ?_) fun h0 => hg'Q (h0 ▸ zero_mem _)
    rw [← coeff_natDegree, h, hc]

/-- Serre's step: the property passes to the polynomial ring. -/
theorem polynomial [IsNoetherianRing A] (hA : ForallFinite A) : ForallFinite A[X] := by
  suffices ∀ I : Ideal A, ∀ (M : Type u) [AddCommGroup M] [Module A[X] M], Module.Finite A[X] M →
      (∀ r ∈ I, ∀ x : M, C r • x = 0) → ∃ n, HasLengthLE A[X] n M from
    fun M _ _ hM => this ⊥ M hM fun r hr x => by simp [Ideal.mem_bot.1 hr]
  intro I
  induction I using IsWellFounded.induction (α := Ideal A) (· > ·) with
  | _ I ih =>
  intro M _ _ hM
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := A[X]) with
  | subsingleton N => exact fun _ => ⟨0, inferInstance, inferInstance⟩
  | exact N₁ N₂ N₃ i p hi hp hip h₁ h₃ =>
    intro hN
    refine exists_extension i p hi hip hp (h₁ fun r hr x => hi ?_) (h₃ fun r hr x => ?_)
    · rw [map_smul, hN r hr, map_zero]
    · obtain ⟨y, rfl⟩ := hp x
      rw [← map_smul, hN r hr, map_zero]
  | quotient N P e =>
    intro hN
    suffices ∃ n, HasLengthLE A[X] n (A[X] ⧸ P.1) from this.imp fun n h => h.equiv e.symm
    have hmem : ∀ r ∈ I, C r ∈ P.1 := fun r hr => by
      have := congrArg e (hN r hr (e.symm 1))
      rwa [map_smul, e.apply_symm_apply, map_zero, ← Algebra.algebraMap_eq_smul_one,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
    have hann : ∀ (J : Ideal A[X]) (K : Ideal A), (∀ r ∈ K, C r ∈ J) →
        ∀ r ∈ K, ∀ x : A[X] ⧸ J, C r • x = 0 := fun J K h r hr x => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right _ _ (h r hr)
    rcases (show I ≤ P.1.comap C from hmem).lt_or_eq with hlt | hIeq
    · exact ih _ hlt _ inferInstance (hann _ _ fun r hr => hr)
    have : I.IsPrime := hIeq ▸ P.2.comap C
    let Q := I.map C
    have hQP : Q ≤ P.1 := Ideal.map_le_iff_le_comap.2 hIeq.le
    have hQ : ∃ n, HasLengthLE A[X] n (A[X] ⧸ Q) :=
      (hA (A ⧸ I) inferInstance).imp fun n h =>
        (h.baseChange A[X]).equiv
          (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A[X] I).symm.toLinearEquiv
    by_cases hle : P.1 ≤ Q
    · rwa [le_antisymm hQP hle] at hQ
    obtain ⟨f, hfP, hfQ, a, ha, hpow⟩ := exists_principal_modulo P.1 I hIeq.symm hle
    have hQprime : Q.IsPrime := Ideal.isPrime_map_C_of_isPrime
    let J := Ideal.span {f} ⊔ Q
    have hJP : J ≤ P.1 := sup_le (by simpa [Ideal.span_le] using hfP) hQP
    -- the quotient by `J` is the cokernel of multiplication by `f` on the quotient by `Q`
    let φ : A[X] ⧸ Q →ₗ[A[X]] A[X] ⧸ Q := f • LinearMap.id
    have hJ : ∃ n, HasLengthLE A[X] n (A[X] ⧸ J) := by
      refine exists_cokernel φ (Submodule.factor le_sup_right) ?_ ?_
        (Submodule.factor_surjective _) hQ hQ
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Q x
        simp only [φ, LinearMap.smul_apply, LinearMap.id_apply, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hx ⊢
        exact (hQprime.mem_or_mem hx).resolve_left hfQ
      · intro x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Q x
        change Submodule.Quotient.mk y = 0 ↔ _
        constructor
        · intro hy
          obtain ⟨z, q, hq, rfl⟩ :=
            Ideal.mem_span_singleton_sup.1 ((Submodule.Quotient.mk_eq_zero J).1 hy)
          refine ⟨Submodule.Quotient.mk z, ?_⟩
          change Submodule.Quotient.mk (f • z) = _
          rw [Submodule.Quotient.eq, smul_eq_mul, mul_comm z f, sub_add_cancel_left]
          exact neg_mem hq
        · rintro ⟨z, hz⟩
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Q z
          replace hz : f * z - y ∈ Q := (Submodule.Quotient.eq Q).1 hz
          exact (Submodule.Quotient.mk_eq_zero J).2
            (Ideal.mem_span_singleton_sup.2 ⟨z, -(f * z - y), neg_mem hz, by ring⟩)
    -- the remaining piece `P / J` is killed by a larger ideal of `A`
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian P.1)
    choose! k hk using hpow
    let K := I ⊔ Ideal.span {a ^ s.sup k}
    have hIK : I < K := left_lt_sup.2 fun h =>
      ha (this.mem_of_pow_mem _ (h (Ideal.mem_span_singleton_self _)))
    have hmul : ∀ r ∈ K, ∀ g ∈ P.1, C r * g ∈ J := fun r hr g hg => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hr
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hd
      rw [map_add, add_mul, map_mul, mul_assoc]
      refine add_mem (Ideal.mem_sup_right (Q.mul_mem_right _ (Ideal.mem_map_of_mem C hc)))
        (J.mul_mem_left _ ?_)
      rw [← hs] at hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        have hxP : x ∈ P.1 := hs ▸ Submodule.subset_span hx
        rw [← Nat.sub_add_cancel (Finset.le_sup (f := k) hx), pow_add, map_mul, mul_assoc]
        exact J.mul_mem_left _ (hk x hxP)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul b x _ h => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ h
    let W := Submodule.map (Submodule.mkQ J) P.1
    refine exists_cokernel W.subtype (Submodule.factor hJP) W.injective_subtype ?_
      (Submodule.factor_surjective _) (ih K hIK W inferInstance fun r hr x => ?_) hJ
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
      change Submodule.Quotient.mk y = 0 ↔ _
      simp only [Submodule.coe_subtype,
        Subtype.range_coe_subtype, Set.mem_ofPred_eq, W, Submodule.mem_map, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      exact ⟨fun hy => ⟨y, (Submodule.Quotient.mk_eq_zero _).1 hy, by simp⟩, fun ⟨z, hz, h⟩ =>
        (Submodule.Quotient.mk_eq_zero _).2 (by simpa using sub_mem hz (hJP h))⟩
    · obtain ⟨x, y, hy, rfl⟩ := x
      refine Subtype.ext ?_
      simp only [Submodule.coe_smul, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
        ZeroMemClass.coe_zero, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact hmul r hr y hy

end Polynomial

/-- Polynomial rings over a principal ideal domain. -/
theorem mvPolynomial (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (σ : Type v) [Finite σ] : ForallFinite (MvPolynomial σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h => exact h.of_ringEquiv (MvPolynomial.renameEquiv R e).toRingEquiv
  | h_empty =>
    have : IsPrincipalIdealRing (MvPolynomial PEmpty.{v + 1} R) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : R →+* _)
        (MvPolynomial.C_surjective PEmpty)
    exact forallFinite_of_isPrincipalIdealRing _
  | h_option h =>
    exact (polynomial h).of_ringEquiv (MvPolynomial.optionEquivLeft R _).symm.toRingEquiv

/-- A projective module with a finite free resolution is stably free. -/
lemma HasLengthLE.isStablyFree {M : Type u} [AddCommGroup M] [Module R M] [Module.Projective R M]
    (h : HasLengthLE R n M) : Module.IsStablyFree R M := by
  induction n generalizing M with
  | zero =>
    have := h.2
    infer_instance
  | succ n ih =>
    obtain ⟨k, f, hf, hK⟩ := h
    obtain ⟨l, hl⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hl' : ∀ x, f (l x) = x := fun x => congrFun (congrArg DFunLike.coe hl) x
    let r : (Fin k → R) →ₗ[R] LinearMap.ker f :=
      (LinearMap.id - l ∘ₗ f).codRestrict _ fun x => by simp [hl']
    have hr : r ∘ₗ (LinearMap.ker f).subtype = LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (by simp [r, LinearMap.mem_ker.1 x.2])
    have := Module.Projective.of_split _ r hr
    have := ih hK
    have := hK.finite
    obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R (LinearMap.ker f)
    let e : (Fin k → R) ≃ₗ[R] M × LinearMap.ker f :=
      { f.prod r with
        invFun := fun p => l p.1 + p.2
        left_inv := fun x => by simp [r]
        right_inv := fun p => Prod.ext (by simp [hl', LinearMap.mem_ker.1 p.2.2])
          (Subtype.ext (by simp [r, hl', LinearMap.mem_ker.1 p.2.2])) }
    have : Module.Free R (M × LinearMap.ker f × N) :=
      Module.Free.of_equiv
        ((e.prodCongr (LinearEquiv.refl R N)).trans (LinearEquiv.prodAssoc R _ _ _))
    exact .of_free_prod R M (LinearMap.ker f × N)

/-- If every finitely generated module has a finite free resolution, every finitely generated
projective module, in any universe, is stably free. -/
theorem isStablyFree (hR : ForallFinite R) (P : Type w) [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] : Module.IsStablyFree R P := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R P
  let e := f.quotKerEquivOfSurjective hf
  have := Module.Projective.of_equiv e.symm
  have : Module.IsStablyFree R (_ ⧸ LinearMap.ker f) :=
    (hR _ inferInstance).choose_spec.isStablyFree
  exact Module.IsStablyFree.equiv e

section Descent

open Matrix

/-- A projective module presented by an idempotent matrix that comes from a ring over which
finitely generated projective modules are stably free is stably free. -/
lemma isStablyFree_of_matrix {B L : Type*} [CommRing B] [CommRing L] [Algebra B L] {n : ℕ}
    (hB : ∀ (Q : Submodule B (Fin n → B)) [Module.Finite B Q] [Module.Projective B Q],
      Module.IsStablyFree B Q)
    {P : Type*} [AddCommGroup P] [Module L P] (r : (Fin n → L) →ₗ[L] P) (l : P →ₗ[L] Fin n → L)
    (hrl : ∀ x, r (l x) = x) (E : Matrix (Fin n) (Fin n) B) (hE : E * E = E)
    (hmap : (E.map (algebraMap B L)).toLin' = l ∘ₗ r) : Module.IsStablyFree L P := by
  let g := E.toLin'
  have hgg : ∀ x, g (g x) = g x := fun x => by
    simp only [g, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hE]
  let Q := LinearMap.range g
  have hid : g.rangeRestrict ∘ₗ Q.subtype = LinearMap.id := LinearMap.ext fun p => by
    obtain ⟨_, x, rfl⟩ := p
    exact Subtype.ext (hgg x)
  have := Module.Projective.of_split _ _ hid
  have := hB Q
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod B Q
  have : Module.Free L (L ⊗[B] Q × L ⊗[B] N) :=
    Module.Free.of_equiv (TensorProduct.prodRight B L L Q N)
  have : Module.IsStablyFree L (L ⊗[B] Q) := .of_free_prod L _ (L ⊗[B] N)
  let ψ := TensorProduct.piScalarRight B L L (Fin n)
  let i := Q.subtype.baseChange L
  let q := g.rangeRestrict.baseChange L
  have key : ∀ z, l (r (ψ z)) = ψ (i (q z)) := fun z => by
    change (l ∘ₗ r) (ψ z) = _
    rw [← hmap]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul c v =>
      ext j
      simp [ψ, i, q, Q, g, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Algebra.smul_def,
        map_sum, Finset.mul_sum, mul_comm, mul_left_comm]
  have hqi : ∀ z, q (i z) = z := fun z => by
    simp only [q, i, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hid,
      LinearMap.baseChange_id, LinearMap.id_apply]
  exact Module.IsStablyFree.equiv (M := L ⊗[B] Q)
    { r ∘ₗ ψ.toLinearMap ∘ₗ i with
      invFun := fun x => q (ψ.symm (l x))
      left_inv := fun z => by simp [key, hqi]
      right_inv := fun x => by
        have := key (ψ.symm (l x))
        rw [LinearEquiv.apply_symm_apply, hrl] at this
        simp [← this, hrl] }

/-- Finitely generated projective modules over a localisation of a polynomial ring over a
principal ideal domain, in any number of variables, are stably free. -/
theorem isStablyFree_localization_mvPolynomial (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {σ : Type v} (S : Submonoid (MvPolynomial σ R))
    (L : Type*) [CommRing L] [Algebra (MvPolynomial σ R) L] [IsLocalization S L]
    (P : Type w) [AddCommGroup P] [Module L P] [Module.Finite L P] [Module.Projective L P] :
    Module.IsStablyFree L P := by
  classical
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' L P
  obtain ⟨l, hl⟩ := Module.projective_lifting_property r LinearMap.id hr
  have hrl : ∀ x, r (l x) = x := fun x => congrFun (congrArg DFunLike.coe hl) x
  let E : Matrix (Fin n) (Fin n) L := LinearMap.toMatrix' (l ∘ₗ r)
  have hE : E * E = E := by
    rw [← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (LinearMap.ext fun x => by simp [hrl])
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite S fun p : Fin n × Fin n =>
    E p.1 p.2
  choose a ha using hb
  have hc : ∀ p : Fin n × Fin n, ∃ c : S,
      (c : MvPolynomial σ R) * ∑ k, a (p.1, k) * a (k, p.2) = c * (b * a p) := fun p => by
    refine (IsLocalization.eq_iff_exists S L).1 ?_
    simp only [map_sum, map_mul, ha, Algebra.smul_def]
    conv_rhs => rw [show E p.1 p.2 = ∑ k, E p.1 k * E k p.2 from
      (congrFun (congrFun hE p.1) p.2).symm.trans Matrix.mul_apply]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  choose c hc using hc
  let c₀ : MvPolynomial σ R := ∏ p, (c p : MvPolynomial σ R)
  let s : Finset σ :=
    (b : MvPolynomial σ R).vars ∪ c₀.vars ∪ Finset.univ.biUnion fun p => (a p).vars
  let ι : MvPolynomial s R →ₐ[R] MvPolynomial σ R := MvPolynomial.rename Subtype.val
  have hι : ∀ x : MvPolynomial σ R, x.vars ⊆ s → ∃ y, ι y = x := fun x hx =>
    MvPolynomial.exists_rename_eq_of_vars_subset_range x Subtype.val Subtype.val_injective
      (by simpa using hx)
  obtain ⟨b', hb'⟩ := hι b (Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨c', hc'⟩ := hι c₀ (Finset.subset_union_right.trans Finset.subset_union_left)
  choose a' ha' using fun p => hι (a p) ((Finset.subset_biUnion_of_mem (fun p => (a p).vars)
    (Finset.mem_univ p)).trans Finset.subset_union_right)
  have ha'' : ∀ p : Fin n × Fin n, c' * ∑ k, a' (p.1, k) * a' (k, p.2) = c' * (b' * a' p) := by
    intro p
    refine MvPolynomial.rename_injective _ Subtype.val_injective ?_
    change ι _ = ι _
    simp only [map_mul, map_sum, ha', hc', hb', c₀]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), mul_assoc, hc p, ← mul_assoc]
  let d := b' * c'
  let f : MvPolynomial s R →+* L := (algebraMap _ L).comp ι.toRingHom
  have hd : IsUnit (f d) := by
    simp only [f, d, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hb',
      hc', c₀, IsUnit.mul_iff, map_prod]
    exact ⟨IsLocalization.map_units L b, IsUnit.prod_univ_iff.2 fun p =>
      IsLocalization.map_units L (c p)⟩
  let _ : Algebra (Localization.Away d) L := (IsLocalization.Away.lift d hd).toAlgebra
  have hf : ∀ x, algebraMap (Localization.Away d) L (algebraMap _ _ x) = f x :=
    IsLocalization.Away.lift_eq d hd
  have hu := IsLocalization.Away.algebraMap_isUnit d (S := Localization.Away d)
  rw [map_mul, IsUnit.mul_iff] at hu
  let E' : Matrix (Fin n) (Fin n) (Localization.Away d) := fun i j =>
    algebraMap _ _ (a' (i, j)) * ↑hu.1.unit⁻¹
  have hE' : E' * E' = E' := by
    ext i j
    refine (hu.1.mul hu.1 |>.mul hu.2).mul_left_cancel ?_
    have := congrArg (algebraMap _ (Localization.Away d)) (ha'' (i, j))
    simp only [map_mul, map_sum] at this
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [E']
    have hu2 : (algebraMap _ (Localization.Away d) b' * ↑hu.1.unit⁻¹) *
        (algebraMap _ (Localization.Away d) b' * ↑hu.1.unit⁻¹) = 1 := by
      rw [IsUnit.mul_val_inv, one_mul]
    calc _ = ∑ k, algebraMap _ (Localization.Away d) c' *
          (algebraMap _ _ (a' (i, k)) * algebraMap _ _ (a' (k, j))) :=
          Finset.sum_congr rfl fun k _ => by
            linear_combination (algebraMap _ (Localization.Away d) (a' (i, k)) *
              algebraMap _ _ (a' (k, j)) * algebraMap _ _ c') *
              hu2
      _ = _ := by
          rw [← Finset.mul_sum, this]
          linear_combination (-(algebraMap _ (Localization.Away d) c' *
            algebraMap _ _ b' * algebraMap _ _ (a' (i, j)))) * IsUnit.mul_val_inv hu.1
  refine isStablyFree_of_matrix (fun Q _ _ =>
    isStablyFree ((mvPolynomial R s).of_isLocalization _ (Submonoid.powers d)) Q) r l hrl E' hE' ?_
  rw [show E'.map (algebraMap _ L) = E from ?_, Matrix.toLin'_toMatrix']
  ext i j
  refine ((IsLocalization.map_units L b).mul_left_cancel ?_)
  have hb1 : algebraMap (Localization.Away d) L ↑hu.1.unit⁻¹ * algebraMap _ L (b : MvPolynomial σ R)
      = 1 := by
    have := congrArg (algebraMap (Localization.Away d) L) (IsUnit.val_inv_mul hu.1)
    rwa [map_mul, map_one, hf, show f b' = algebraMap _ L (b : MvPolynomial σ R) by
      simp [f, hb']] at this
  rw [Matrix.map_apply, map_mul, hf, show f (a' (i, j)) = algebraMap _ L (a (i, j)) by
    simp [f, ha'], ha (i, j), Algebra.smul_def]
  linear_combination (algebraMap (MvPolynomial σ R) L b * E i j) * hb1

end Descent

end FreeResolution

end Canon
