import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.AffineSections
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Sections of the sheaf of differential operators on affine opens

On an affine open the sections of `D_X` are Grothendieck's differential operators of the ring of
functions, in every characteristic. So over a field of characteristic `p` the affine line has an
operator, the `p`-th divided power of `d/dx`, which functions and derivations do not generate.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial

namespace DerivedGeometry

open DifferentialOperatorSheafTests

attribute [local instance] sectionsAlgebra

section Affine

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- On an affine open, evaluation is a bijection from the sections of the sheaf of differential
operators to the differential operators of the ring of functions. -/
theorem bijOn_eval_of_isAffineOpen (hU : IsAffineOpen U) :
    Set.BijOn (fun P : SectionwiseEnd X U => P ⟨U, le_rfl⟩) (differentialOperatorsOn X U)
      (differentialOperators k Γ(X.left, U)) := by
  refine ⟨fun P hP => exists_isDifferentialOperatorLE_of_isCompact X ⟨P, hP⟩ ⟨U, le_rfl⟩
    hU.isCompact, fun P hP Q hQ h => ?_, fun P hP => ?_⟩
  · exact congrArg Subtype.val (SmoothCrystals.eval_injective_of_isAffineOpen X hU
      (P := ⟨P, hP⟩) (Q := ⟨Q, hQ⟩) h)
  · obtain ⟨n, hn⟩ := hP
    obtain ⟨Q, hQ⟩ := SmoothCrystals.exists_eval_eq_of_isAffineOpen X hU P hn
    exact ⟨Q.1, Q.2, hQ⟩

/-- **The order is measured on an affine open**: an operator whose action on the functions on an
affine open has order at most `n` has order at most `n` on every smaller open. -/
theorem isDifferentialOperatorLE_of_isAffineOpen (hU : IsAffineOpen U)
    (P : differentialOperatorsOn X U) {n : ℕ}
    (h : IsDifferentialOperatorLE Γ(X.left, U) n (P.1 ⟨U, le_rfl⟩))
    (V : {V : X.left.Opens // V ≤ U}) : IsDifferentialOperatorLE Γ(X.left, V.1) n (P.1 V) := by
  refine isDifferentialOperatorLE_of_cover X n P.1 P.2.1
    (fun f : {f : Γ(X.left, U) // X.left.basicOpen f ≤ V.1} => X.left.basicOpen f.1) V
    (fun f => f.2) (fun y hy => ?_) fun f => ?_
  · obtain ⟨f, hf, hyf⟩ := hU.exists_basicOpen_le ⟨y, hy⟩ (V.2 hy)
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hyf⟩
  · obtain ⟨Q, hQ, hQP⟩ := SmoothCrystals.exists_extension_basicOpen X hU h f.1
    obtain ⟨m, hm⟩ := exists_isDifferentialOperatorLE_of_isCompact X P
      ⟨_, X.left.basicOpen_le f.1⟩ (hU.basicOpen f.1).isCompact
    have e : P.1 ⟨_, X.left.basicOpen_le f.1⟩ = Q := LinearMap.ext fun s => by
      simpa using SmoothCrystals.eq_of_restrict_basicOpen X hU (f := f.1) (g := f.1) le_rfl
        (hm.mono (le_max_left m n)) (hQ.mono (le_max_right m n)) (fun t => by
          rw [restrictSections_self, hQP, P.2.1 ⟨U, le_rfl⟩ ⟨_, X.left.basicOpen_le f.1⟩]) s
    exact e ▸ hQ

/-- The sections of the sheaf of differential operators on an affine open, as operators of the
ring of functions. -/
def operatorsOnAffine (hU : IsAffineOpen U) :
    differentialOperatorsOn X U ≃ₐ[k] differentialOperators k Γ(X.left, U) :=
  AlgEquiv.ofBijective
    (((Pi.evalAlgHom k (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
      ⟨U, le_rfl⟩).comp (differentialOperatorsOn X U).val).codRestrict
        (differentialOperators k Γ(X.left, U))
        fun P => (bijOn_eval_of_isAffineOpen hU).mapsTo P.2)
    ⟨fun P Q h => Subtype.ext ((bijOn_eval_of_isAffineOpen hU).injOn P.2 Q.2
        (congrArg Subtype.val h)),
      fun P => by
        obtain ⟨Q, hQ, h⟩ := (bijOn_eval_of_isAffineOpen hU).surjOn P.2
        exact ⟨⟨Q, hQ⟩, Subtype.ext h⟩⟩

theorem mulOn_apply_self (f s : Γ(X.left, U)) : (mulOn X U f).1 ⟨U, le_rfl⟩ s = f * s :=
  congrArg (· * s) (restrictSections_self X U f)

theorem coe_operatorsOnAffine (hU : IsAffineOpen U) (P : differentialOperatorsOn X U) :
    (operatorsOnAffine hU P).1 = P.1 ⟨U, le_rfl⟩ :=
  rfl

end Affine

section Spec

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-- The functions on the spectrum of an algebra. -/
def functionsOnSpec : A ≃ₐ[k] Γ((specOver k A).left, ⊤) :=
  AlgEquiv.ofRingEquiv (f := (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv)
    fun r => (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))) r :)

/-- The differential operators of an algebra are the global differential operators on its
spectrum. -/
def operatorsOnSpec :
    differentialOperators k A ≃ₐ[k] differentialOperatorsOn (specOver k A) ⊤ :=
  (differentialOperatorsEquiv (functionsOnSpec k A)).trans
    (operatorsOnAffine (isAffineOpen_top (Spec (CommRingCat.of A)))).symm

variable {k A}

theorem operatorsOnSpec_apply (P : differentialOperators k A) (a : A) :
    (operatorsOnSpec k A P).1 ⟨⊤, le_rfl⟩ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (P.1 a) := by
  have h : (operatorsOnSpec k A P).1 ⟨⊤, le_rfl⟩ =
      (differentialOperatorsEquiv (functionsOnSpec k A) P).1 :=
    congrArg Subtype.val ((operatorsOnAffine
      (isAffineOpen_top (Spec (CommRingCat.of A)))).apply_symm_apply _)
  exact (DFunLike.congr_fun h _).trans (congrArg (fun b => functionsOnSpec k A (P.1 b))
    ((functionsOnSpec k A).symm_apply_apply a))

/-- A global differential operator on a spectrum is determined by its values on the algebra. -/
theorem differentialOperatorsOn_specOver_ext {P Q : differentialOperatorsOn (specOver k A) ⊤}
    (h : ∀ a : A, P.1 ⟨⊤, le_rfl⟩ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
      Q.1 ⟨⊤, le_rfl⟩ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) : P = Q :=
  Subtype.ext ((bijOn_eval_of_isAffineOpen (isAffineOpen_top (Spec (CommRingCat.of A)))).injOn
    P.2 Q.2 (LinearMap.ext fun s => by
      obtain ⟨a, rfl⟩ := (functionsOnSpec k A).surjective s
      exact h a))

theorem mulOn_specOver_apply (f a : A) :
    (mulOn (specOver k A) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f)).1 ⟨⊤, le_rfl⟩
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (f * a) :=
  (mulOn_apply_self _ _).trans (map_mul (functionsOnSpec k A) f a).symm

/-- Multiplication by an element, on the spectrum. -/
theorem operatorsOnSpec_mulOperator (f : A) : operatorsOnSpec k A (mulOperator f) =
    mulOn (specOver k A) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f) :=
  differentialOperatorsOn_specOver_ext fun a =>
    (operatorsOnSpec_apply _ a).trans (mulOn_specOver_apply f a).symm

/-- A derivation, on the spectrum. -/
theorem operatorsOnSpec_derivation (D : Derivation k A A) {P : differentialOperators k A}
    (h : P.1 = D) : operatorsOnSpec k A P = derivationOperator D :=
  differentialOperatorsOn_specOver_ext fun a => (operatorsOnSpec_apply _ a).trans
    ((congrArg _ (LinearMap.congr_fun h a)).trans (derivationOperator_apply D a).symm)

/-- A derivation commutes with the functions that it kills. -/
theorem mulOn_mul_derivationOperator (D : Derivation k A A) {f : A} (hf : D f = 0) :
    mulOn (specOver k A) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f) *
        derivationOperator D =
      derivationOperator D *
        mulOn (specOver k A) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f) := by
  refine differentialOperatorsOn_specOver_ext fun a => ?_
  have hD : f * D a = D (f * a) := by rw [D.leibniz, hf, smul_zero, add_zero, smul_eq_mul]
  exact (congrArg _ (derivationOperator_apply D a)).trans <| (mulOn_specOver_apply _ _).trans <|
    (congrArg _ hD).trans <| (derivationOperator_apply D _).symm.trans
      (congrArg _ (mulOn_specOver_apply f a).symm)

/-- A global operator that functions and derivations generate is linear over the functions that
all derivations kill. -/
theorem apply_mul_of_mem_adjoin {P : differentialOperators k A}
    (hP : operatorsOnSpec k A P ∈ Algebra.adjoin k (Set.range (mulOn (specOver k A) ⊤) ∪
      Set.range (derivationOperator (k := k) (A := A)))) {f : A}
    (hf : ∀ D : Derivation k A A, D f = 0) (a : A) : P.1 (f * a) = f * P.1 a := by
  let M := mulOn (specOver k A) ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom f)
  have hle : Algebra.adjoin k (Set.range (mulOn (specOver k A) ⊤) ∪
      Set.range (derivationOperator (k := k) (A := A))) ≤ Subalgebra.centralizer k {M} := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, rfl⟩ | ⟨D, rfl⟩) <;> refine (Subalgebra.mem_centralizer_iff k).2 ?_ <;>
      rintro _ rfl
    · exact (map_mul (mulOn (specOver k A) ⊤) _ _).symm.trans
        ((congrArg _ (mul_comm _ _)).trans (map_mul (mulOn (specOver k A) ⊤) _ _))
    · exact mulOn_mul_derivationOperator D (hf D)
  have h := congrArg (fun Q : differentialOperatorsOn (specOver k A) ⊤ =>
    Q.1 ⟨⊤, le_rfl⟩ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
      ((Subalgebra.mem_centralizer_iff k).1 (hle hP) _ rfl)
  refine (functionsOnSpec k A).injective ?_
  exact (operatorsOnSpec_apply P _).symm.trans <| (congrArg _ (mulOn_specOver_apply f a)).symm.trans
    <| h.symm.trans <| (congrArg _ (operatorsOnSpec_apply P a)).trans (mulOn_specOver_apply _ _)

end Spec

section DividedPowers

/-- The divided powers of `d/dx` are differential operators of polynomials. -/
theorem isDifferentialOperatorLE_hasseDeriv {K : Type*} [CommRing K] (n : ℕ) :
    IsDifferentialOperatorLE K[X] n (hasseDeriv n : Module.End K K[X]) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · intro a m
      simp
    · intro a
      have e : scalarCommutator (hasseDeriv (n + 1) : Module.End K K[X]) a =
          ∑ i ∈ Finset.range (n + 1),
            Algebra.lsmul K K K[X] (hasseDeriv (n + 1 - i) a) ∘ₗ hasseDeriv i := by
        refine LinearMap.ext fun m => ?_
        rw [scalarCommutator_apply, smul_eq_mul, smul_eq_mul, hasseDeriv_mul,
          ← Finset.Nat.sum_antidiagonal_swap]
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => hasseDeriv j a * hasseDeriv i m), Finset.sum_range_succ]
        simp
      rw [e]
      refine Finset.sum_induction _ (IsDifferentialOperatorLE K[X] n) (fun _ _ => .add)
        (.zero n) fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simpa using ((IsDifferentialOperatorLE.lsmul (k := K) (M := K[X])
        (hasseDeriv (n + 1 - i) a)).comp (ih i (Nat.lt_succ_of_le hi'))).mono (by simpa using hi')

/-- **Functions and derivations do not generate the differential operators in characteristic
`p`**: on the affine line, the divided power `(d/dx)ᵖ/p!` is a global differential operator that
no polynomial in functions and derivations equals. -/
theorem exists_notMem_adjoin_derivationOperator (p : ℕ) [Fact p.Prime] (K : Type u) [CommRing K]
    [Nontrivial K] [CharP K p] :
    ∃ P : differentialOperatorsOn (specOver K K[X]) ⊤,
      P ∉ Algebra.adjoin K (Set.range (mulOn (specOver K K[X]) ⊤) ∪
        Set.range (derivationOperator (k := K) (A := K[X]))) := by
  refine ⟨operatorsOnSpec K K[X] ⟨hasseDeriv p, p, isDifferentialOperatorLE_hasseDeriv p⟩,
    fun h => ?_⟩
  have h1 : hasseDeriv p (X ^ p * 1 : K[X]) = X ^ p * hasseDeriv p 1 :=
    apply_mul_of_mem_adjoin h (fun D => by simp [Derivation.leibniz_pow]) 1
  rw [hasseDeriv_apply_one _ (Nat.Prime.pos Fact.out), mul_one, mul_zero,
    ← monomial_one_right_eq_X_pow, hasseDeriv_monomial] at h1
  simp at h1

end DividedPowers

section Automorphisms

/-- An endomorphism of a domain over `k` other than the identity has infinite order. -/
theorem algHom_notMem_differentialOperators {k A : Type*} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] {σ : A →ₐ[k] A} (hσ : σ ≠ AlgHom.id k A) :
    σ.toLinearMap ∉ differentialOperators k A := by
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra! h
    exact hσ (AlgHom.ext h)
  suffices H : ∀ (n : ℕ) (P : Module.End k A), (∀ b m, P (b * m) = σ b * P m) → P 1 ≠ 0 →
      ¬ IsDifferentialOperatorLE A n P by
    rintro ⟨n, hn⟩
    exact H n _ (fun b m => map_mul σ b m) (by simp) hn
  intro n
  induction n with
  | zero =>
    intro P hP h1 h
    have := (hP a 1).symm.trans (h a 1)
    exact ha (mul_right_cancel₀ h1 this)
  | succ n ih =>
    intro P hP h1 h
    refine ih (scalarCommutator P a) (fun b m => ?_) ?_ (h a)
    · simp only [scalarCommutator_apply, smul_eq_mul, hP]
      ring
    · rw [scalarCommutator_apply, smul_eq_mul, smul_eq_mul, hP, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 ha) h1

/-- An endomorphism of a field over `k` other than the identity gives a `k`-linear endomorphism
of the structure sheaf of its spectrum which is no differential operator. -/
theorem exists_endomorphism_notMem_differentialOperatorsOn {k K : Type u} [CommRing k] [Field K]
    [Algebra k K] {σ : K →ₐ[k] K} (hσ : σ ≠ AlgHom.id k K) :
    ∃ P : SectionwiseEnd (specOver k K) ⊤,
      (∀ (V W : {V : (specOver k K).left.Opens // V ≤ ⊤}) (h : W.1 ≤ V.1) (s),
        restrictSections (specOver k K) h (P V s) =
          P W (restrictSections (specOver k K) h s)) ∧
      P ∉ differentialOperatorsOn (specOver k K) ⊤ := by
  let τ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hτ : ∀ V : (Spec (CommRingCat.of K)).Opens, V ≤ τ ⁻¹ᵁ V := fun V x hx =>
    (congrArg (· ∈ V) (Subsingleton.elim (α := PrimeSpectrum K) (τ x) x)).mpr hx
  have hX : τ ≫ (specOver k K).hom = (specOver k K).hom := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes))
  let s (V : (specOver k K).left.Opens) : Γ((specOver k K).left, V) →+* Γ((specOver k K).left, V) :=
    (τ.appLE V V (hτ V)).hom
  have hs (V : (specOver k K).left.Opens) (c : k) :
      s V (algebraMap k Γ((specOver k K).left, V) c) =
        algebraMap k Γ((specOver k K).left, V) c := by
    change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (specOver k K).hom.appLE ⊤ V _) ≫
      τ.appLE V V (hτ V)).hom c = _
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
    simp only [hX]
    rfl
  let P : SectionwiseEnd (specOver k K) ⊤ := fun V =>
    { toFun := s V.1
      map_add' := map_add (s V.1)
      map_smul' := fun c x => by simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply] }
  refine ⟨P, fun V W h x => ?_, fun hP => algHom_notMem_differentialOperators hσ ?_⟩
  · change ((τ.appLE V.1 V.1 _) ≫ (specOver k K).left.presheaf.map (homOfLE h).op).hom x =
      ((specOver k K).left.presheaf.map (homOfLE h).op ≫ τ.appLE W.1 W.1 _).hom x
    exact ConcreteCategory.congr_hom ((Scheme.Hom.appLE_map τ _ (homOfLE h).op).trans
      (Scheme.Hom.map_appLE τ _ (homOfLE h).op).symm) x
  · have h := ((differentialOperatorsEquiv (functionsOnSpec k K).symm)
      ⟨_, (bijOn_eval_of_isAffineOpen (isAffineOpen_top (Spec (CommRingCat.of K)))).mapsTo hP⟩).2
    convert h using 1
    refine LinearMap.ext fun a => (functionsOnSpec k K).injective ?_
    refine Eq.trans ?_ ((functionsOnSpec k K).apply_symm_apply _).symm
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom σ.toRingHom)) a).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE τ) _)

end Automorphisms

end DerivedGeometry
