import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Where a scalar is an eigenvalue of an endomorphism

Let `T` be an endomorphism of a finite module `E` over a commutative ring `S`. A scalar `a` is an
eigenvalue of `T` at a prime when `T - a` is not surjective there, or equally when `E` has a nonzero
functional `l` with values in the residue field and `l ∘ T = a • l`. These primes form a closed set.
It is empty only for nilpotent `T`, if all nonzero elements `a` of an algebraically closed field are
tested, and it does not meet the zeros of an ideal `I` if `a` is a unit and a power of `T` maps `E`
into `I • E`. It commutes with base change along a map of rings.

## Main definitions and results

* `Module.End.eigenvalueLocus`: the primes at which a scalar is an eigenvalue.
* `Module.End.mem_eigenvalueLocus_iff`: the description by functionals.
* `Module.End.disjoint_eigenvalueLocus_zeroLocus`: avoiding the zeros of an ideal.
* `Module.End.exists_nonempty_eigenvalueLocus`: eigenvalues of endomorphisms that are not nilpotent.
* `Module.End.mem_eigenvalueLocus_iff_of_baseChange`: base change.
-/

open TensorProduct Polynomial

namespace Module

variable {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]

/-- A prime is in the support of a finite module exactly when the module has a nonzero linear map
to the residue field. -/
theorem mem_support_iff_exists_functional [Module.Finite S E] {p : PrimeSpectrum S} :
    p ∈ Module.support S E ↔ ∃ l : E →ₗ[S] p.asIdeal.ResidueField, l ≠ 0 := by
  rw [mem_support_iff_nontrivial_residueField_tensorProduct]
  constructor
  · intro _
    obtain ⟨v, hv⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[S] E)
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[S] E),
        f v ≠ 0 := by
      by_contra! h
      exact hv ((Module.forall_dual_apply_eq_zero_iff _ v).1 h)
    refine ⟨(f.restrictScalars S).comp (TensorProduct.mk S _ E 1), fun h => hf ?_⟩
    clear hv hf
    induction v using TensorProduct.induction_on with
    | zero => exact map_zero f
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul c x =>
      rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
      exact (congrArg (c • ·) (DFunLike.congr_fun h x)).trans (smul_zero c)
  · rintro ⟨l, hl⟩
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hl
    refine nontrivial_of_ne (1 ⊗ₜ x) 0 fun h => hx ?_
    have h' := congrArg (LinearMap.mul' S p.asIdeal.ResidueField ∘ₗ LinearMap.lTensor _ l) h
    simpa using h'

end Module

namespace Module.End

variable {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]

/-- The points of the spectrum at which `a` is an eigenvalue of `T`: the support of the cokernel
of `T - a`. -/
def eigenvalueLocus (T : Module.End S E) (a : S) : Set (PrimeSpectrum S) :=
  Module.support S (E ⧸ LinearMap.range (T - algebraMap S _ a))

variable {T : Module.End S E} {a : S}

/-- The points with a given eigenvalue form a closed set. -/
theorem isClosed_eigenvalueLocus [Module.Finite S E] : IsClosed (eigenvalueLocus T a) :=
  Module.isClosed_support

/-- Eigenvalues occur on the support of the module only. -/
theorem eigenvalueLocus_subset_support : eigenvalueLocus T a ⊆ Module.support S E :=
  Module.support_subset_of_surjective _ (Submodule.mkQ_surjective _)

/-- A scalar is an eigenvalue at a prime exactly when some nonzero functional with values in the
residue field is an eigenvector of the transpose. -/
theorem mem_eigenvalueLocus_iff [Module.Finite S E] {p : PrimeSpectrum S} :
    p ∈ eigenvalueLocus T a ↔
      ∃ l : E →ₗ[S] p.asIdeal.ResidueField, l ≠ 0 ∧ ∀ x, l (T x) = a • l x := by
  have hle : ∀ l : E →ₗ[S] p.asIdeal.ResidueField,
      LinearMap.range (T - algebraMap S _ a) ≤ LinearMap.ker l ↔ ∀ x, l (T x) = a • l x := by
    intro l
    rw [LinearMap.range_le_ker_iff, LinearMap.ext_iff]
    refine forall_congr' fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul,
      LinearMap.zero_apply, sub_eq_zero]
  rw [eigenvalueLocus, mem_support_iff_exists_functional]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.comp (Submodule.mkQ _), fun h => hl ?_, (hle _).1 ?_⟩
    · exact (LinearMap.cancel_right (Submodule.mkQ_surjective _)).1
        (h.trans (LinearMap.zero_comp _).symm)
    · exact (Submodule.ker_mkQ _).ge.trans (LinearMap.ker_le_ker_comp _ _)
  · rintro ⟨l, hl, h⟩
    refine ⟨Submodule.liftQ _ l ((hle l).2 h), fun h' => hl ?_⟩
    rw [← Submodule.liftQ_mkQ _ l ((hle l).2 h), h', LinearMap.zero_comp]

/-- Conjugate endomorphisms have the same eigenvalues at each point. -/
theorem eigenvalueLocus_eq_of_equiv {E' : Type*} [AddCommGroup E'] [Module S E'] (e : E ≃ₗ[S] E')
    {T' : Module.End S E'} (h : ∀ x, e (T x) = T' (e x)) :
    eigenvalueLocus T a = eigenvalueLocus T' a := by
  refine (Submodule.Quotient.equiv _ _ e ?_).support_eq
  have hc : e.toLinearMap ∘ₗ (T - algebraMap S _ a) =
      (T' - algebraMap S _ a) ∘ₗ e.toLinearMap := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub,
      LinearEquiv.coe_coe, h, map_smul]
  rw [← LinearMap.range_comp, hc, LinearMap.range_comp_of_range_eq_top _ e.range]

/-- If a power of `T` maps the module into the multiples of an ideal, a unit is an eigenvalue of `T`
at no point where the ideal vanishes. -/
theorem disjoint_eigenvalueLocus_zeroLocus [Module.Finite S E] {I : Ideal S} {n : ℕ}
    (h : LinearMap.range (T ^ n) ≤ I • ⊤) (ha : IsUnit a) :
    Disjoint (eigenvalueLocus T a) (PrimeSpectrum.zeroLocus I) := by
  rw [Set.disjoint_left]
  intro p hp hI
  obtain ⟨l, hl, hT⟩ := mem_eigenvalueLocus_iff.1 hp
  have hpow : ∀ (m : ℕ) (x : E), l ((T ^ m) x) = a ^ m • l x := fun m => by
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [pow_succ, Module.End.mul_apply, ih, hT, smul_smul, pow_succ]
  have hzero : ∀ y ∈ I • (⊤ : Submodule S E), l y = 0 := fun y hy => by
    induction hy using Submodule.smul_induction_on' with
    | smul r hr x _ =>
      rw [map_smul, Algebra.smul_def,
        (Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal)).2 (hI hr), zero_mul]
    | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
  refine hl (LinearMap.ext fun x => ((ha.pow n).smul_left_cancel).1 ?_)
  rw [← hpow, hzero _ (h ⟨x, rfl⟩), LinearMap.zero_apply, smul_zero]

/-- Over an algebra of finite type over an algebraically closed field, an endomorphism of a finite
module that is not nilpotent has a nonzero eigenvalue in the field at some point. -/
theorem exists_nonempty_eigenvalueLocus {k : Type*} [Field k] [IsAlgClosed k] [Algebra k S]
    [Algebra.FiniteType k S] [Module.Finite S E] (hT : ¬ IsNilpotent T) :
    ∃ c : k, c ≠ 0 ∧ (eigenvalueLocus T (algebraMap k S c)).Nonempty := by
  have : Algebra.FiniteType k S[X] := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  have : IsJacobsonRing S[X] := isJacobsonRing_of_finiteType (A := k)
  let J : Ideal S[X] := RingHom.ker (aeval T : S[X] →ₐ[S] Module.End S E)
  obtain ⟨m, ⟨hJ, hm⟩, hX⟩ : ∃ m : Ideal S[X], (J ≤ m ∧ m.IsMaximal) ∧ X ∉ m := by
    by_contra! h
    obtain ⟨n, hn⟩ : X ∈ J.radical := by
      rw [Ideal.radical_eq_jacobson]
      exact Ideal.mem_sInf.2 fun I hI => h I hI
    exact hT ⟨n, by simpa [J] using hn⟩
  let : Field (S[X] ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (S[X] ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (S[X] ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (Ideal.Quotient.mk m X)
  have hXc : X - C (algebraMap k S c) ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc, sub_eq_zero]
    rfl
  refine ⟨c, fun h => hX ?_, ?_⟩
  · rwa [h, map_zero, map_zero, sub_zero] at hXc
  · rw [eigenvalueLocus, Module.nonempty_support_iff, Submodule.Quotient.nontrivial_iff]
    intro htop
    obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {X - C (algebraMap k S c)}) (⊤ : Submodule S[X] (Module.AEval' T))
      Module.Finite.fg_top fun y _ => by
        obtain ⟨y, rfl⟩ := (Module.AEval'.of T).surjective y
        obtain ⟨x, rfl⟩ : y ∈ LinearMap.range (T - algebraMap S _ (algebraMap k S c)) :=
          htop ▸ Submodule.mem_top
        have hx : Module.AEval'.of T ((T - algebraMap S _ (algebraMap k S c)) x) =
            (X - C (algebraMap k S c)) • Module.AEval'.of T x := by
          rw [sub_smul, Module.AEval'.X_smul_of, Module.AEval.C_smul, LinearMap.sub_apply, map_sub,
            Module.algebraMap_end_apply, map_smul]
        rw [hx]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    have hrJ : r ∈ J := LinearMap.ext fun x => (Module.AEval'.of T).injective
      ((h _ Submodule.mem_top).trans (map_zero _).symm)
    refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
    rw [← sub_sub_cancel r 1]
    exact m.sub_mem (hJ hrJ) ((Ideal.span_singleton_le_iff_mem m).2 hXc hr)

end Module.End

namespace Module.End

variable {A B S S' E E' : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing S']
  [AddCommGroup E] [AddCommGroup E'] [Module S E] [Module S' E'] [Module A E] [Module B E']
  [Algebra A S] [IsScalarTower A S E] [Algebra B S'] [IsScalarTower B S' E'] {f : A →+* B}
  {σ : S →+* S'} {β : E →ₛₗ[f] E'} (hβσ : ∀ s t, β (s • t) = σ s • β t)
  (hβ : β.IsSemilinearBaseChange)
include hβσ hβ

/-- Functionals extend along a base change of modules over a map of rings. -/
theorem exists_functional_of_baseChange (hσ : ∀ a, σ (algebraMap A S a) = algebraMap B S' (f a))
    (hspan : Submodule.span B (Set.range σ) = ⊤) {K : Type*} [CommRing K] {φ : S →+* K}
    {φ' : S' →+* K} (hφ : ∀ s, φ s = φ' (σ s)) (l : E →ₛₗ[φ] K) :
    ∃ l' : E' →ₛₗ[φ'] K, ∀ x, l' (β x) = l x := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A E' := Module.compHom E' f
  have : IsScalarTower A B E' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : E →ₗ[A] E' :=
    { toFun := β, map_add' := map_add β, map_smul' := fun a t => β.map_smulₛₗ a t }
  have hg : IsBaseChange B g := hβ
  let _ : Algebra B K := (φ'.comp (algebraMap B S')).toAlgebra
  let _ : Algebra A K := ((φ'.comp (algebraMap B S')).comp f).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let l₀ : E →ₗ[A] K :=
    { toFun := l, map_add' := map_add l
      map_smul' := fun a t => by
        rw [← algebraMap_smul S a t, l.map_smulₛₗ, RingHom.id_apply, Algebra.smul_def, hφ, hσ]
        rfl }
  have hl : ∀ x, hg.lift l₀ (β x) = l x := fun x => hg.lift_eq l₀ x
  refine ⟨{ toFun := hg.lift l₀, map_add' := map_add _, map_smul' := fun s x => ?_ }, hl⟩
  refine Submodule.span_induction (p := fun s _ => hg.lift l₀ (s • x) = φ' s • hg.lift l₀ x) ?_ ?_
    (fun r s _ _ hr hs => ?_) (fun b s _ hs => ?_) (hspan ▸ Submodule.mem_top : s ∈ _)
  · rintro _ ⟨s, rfl⟩
    induction x using hg.inductionOn with
    | zero => simp
    | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add]
    | smul b x hx => rw [smul_comm, map_smul, hx, map_smul, smul_comm]
    | tmul x =>
      change hg.lift l₀ (σ s • β x) = φ' (σ s) • hg.lift l₀ (β x)
      rw [← hβσ, hl, hl, l.map_smulₛₗ, hφ]
  · rw [zero_smul, map_zero, map_zero, zero_smul]
  · rw [add_smul, map_add, hr, hs, map_add, add_smul]
  · rw [smul_assoc, map_smul, hs, Algebra.smul_def b s, map_mul, mul_smul]
    rfl

/-- Let `β` be a base change of finite modules over a map of rings that respects two endomorphisms.
The points of the second ring where the endomorphism has a given eigenvalue are those over the
points of the first ring where it has the corresponding one. -/
theorem mem_eigenvalueLocus_iff_of_baseChange [Module.Finite S E] [Module.Finite S' E']
    (hσ : ∀ a, σ (algebraMap A S a) = algebraMap B S' (f a))
    (hspan : Submodule.span B (Set.range σ) = ⊤) {T : Module.End S E} {T' : Module.End S' E'}
    (hT : ∀ x, β (T x) = T' (β x)) {a : S} {q : PrimeSpectrum S'} :
    q ∈ eigenvalueLocus T' (σ a) ↔ PrimeSpectrum.comap σ q ∈ eigenvalueLocus T a := by
  have hgen : Submodule.span B (Set.range β) = ⊤ := by
    let _ : Algebra A B := f.toAlgebra
    let _ : Module A E' := Module.compHom E' f
    have : IsScalarTower A B E' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    refine eq_top_iff.2 fun y _ => IsBaseChange.inductionOn hβ y _ (zero_mem _)
      (fun x => Submodule.subset_span ⟨x, rfl⟩) (fun b _ => Submodule.smul_mem _ b)
      fun _ _ => add_mem
  have hne : ∀ {l : E' →ₗ[S'] q.asIdeal.ResidueField}, l ≠ 0 → ∃ x, l (β x) ≠ 0 := by
    intro l hl
    by_contra! h
    refine hl (LinearMap.ext fun y => Submodule.span_induction (p := fun y _ => l y = 0) ?_
      (map_zero l) (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero]) (fun b y _ hy => ?_)
      (hgen ▸ Submodule.mem_top : y ∈ _))
    · rintro _ ⟨x, rfl⟩
      exact h x
    · rw [← algebraMap_smul S' b y, map_smul, hy, smul_zero]
  constructor
  · intro h
    obtain ⟨l, hl, hlT⟩ := mem_eigenvalueLocus_iff.1 h
    obtain ⟨x, hx⟩ := hne hl
    refine Module.mem_support_iff'.2 ⟨Submodule.Quotient.mk x, fun r hr e => hx ?_⟩
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1
      ((Submodule.Quotient.mk_smul _ r x).trans e)
    have h0 : σ r • l (β x) = 0 := by
      rw [← map_smul, ← hβσ, ← hy, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, hT,
        hβσ, map_sub, hlT, map_smul, sub_self]
    rw [Algebra.smul_def, mul_eq_zero, Ideal.algebraMap_residueField_eq_zero] at h0
    exact h0.resolve_left hr
  · intro h
    obtain ⟨l, hl, hlT⟩ := mem_eigenvalueLocus_iff.1 h
    let j : (PrimeSpectrum.comap σ q).asIdeal.ResidueField →+* q.asIdeal.ResidueField :=
      Ideal.ResidueField.map _ q.asIdeal σ rfl
    have hj : ∀ s, j (algebraMap S _ s) = algebraMap S' _ (σ s) :=
      Ideal.ResidueField.map_algebraMap _ _ σ rfl
    obtain ⟨l', hl'⟩ := exists_functional_of_baseChange hβσ hβ hσ hspan
      (φ := j.comp (algebraMap S _)) (φ' := algebraMap S' q.asIdeal.ResidueField) hj
      { toFun := fun x => j (l x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun s x => by rw [map_smul, Algebra.smul_def, map_mul]; rfl }
    let l'' : E' →ₗ[S'] q.asIdeal.ResidueField :=
      { toFun := l', map_add' := map_add l'
        map_smul' := fun s x => (l'.map_smulₛₗ s x).trans (algebraMap_smul _ s _) }
    have hl'' : ∀ x, l'' (β x) = j (l x) := hl'
    refine mem_eigenvalueLocus_iff.2 ⟨l'', fun h0 => hl (LinearMap.ext fun x => ?_), fun y => ?_⟩
    · exact (map_eq_zero_iff j j.injective).1 (by rw [← hl'', h0, LinearMap.zero_apply])
    · have h0 : l''.comp T' - σ a • l'' = 0 := by
        by_contra h0
        obtain ⟨x, hx⟩ := hne h0
        refine hx ?_
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, ← hT, hl'', hl'', hlT,
          Algebra.smul_def, Algebra.smul_def, map_mul, hj, sub_self]
      exact sub_eq_zero.1 (DFunLike.congr_fun h0 y)

end Module.End
