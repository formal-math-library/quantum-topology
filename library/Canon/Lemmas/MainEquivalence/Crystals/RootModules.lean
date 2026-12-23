import Canon.Lemmas.MainEquivalence.AffineImages.PrincipalOpen
import Canon.Lemmas.MainEquivalence.Crystals.RootIdeals
import Canon.Lemmas.MainEquivalence.Crystals.SameElements
import Canon.Lemmas.SatakeCategory.DifferentiallySimple
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Modules over the operators that have a root as horizontal vector

Let `L` be a module over the operators of a smooth domain that is finite over functions. If on an
open set it is the module of functions with another action, and if the same power of this action is
trivial, then `L` is an ideal with a logarithmic connection. An automorphism that changes the ideal
by a factor keeps the module.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_logarithmic_embedding`: the ideal.
* `SatakeTheory.CoarseFunctor.Joint.exists_addEquiv_smul`: automorphisms.
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Spencer MainEquivalence

namespace SatakeTheory.CoarseFunctor.Joint

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B]

omit [Algebra A B] [IsScalarTower k A B] [CommRing B] [Algebra k B] in
/-- The rule for the product of a derivation and a function. -/
theorem derivationOperator_mul_mulOperator (D : Derivation k A A) (a : A) :
    derivationOperator D * mulOperator a =
      mulOperator (D a) + mulOperator a * derivationOperator D :=
  Subtype.ext (LinearMap.ext fun b => (D.leibniz a b).trans
    ((add_comm _ _).trans (congrArg (· + a * D b) (mul_comm b (D a)))))

section Twist

variable [Algebra.FormallyEtale A B]

/-- Derivations extend to localisations as derivations. -/
theorem extendOperator_derivationOperator_mul (S : Submonoid A) [IsLocalization S B]
    (D : Derivation k A A) (x y : B) :
    (extendOperator k A B (derivationOperator D)).1 (x * y) =
      (extendOperator k A B (derivationOperator D)).1 x * y +
        x * (extendOperator k A B (derivationOperator D)).1 y := by
  let T : B →ₗ[k] B := (extendOperator k A B (derivationOperator D)).1
  have hT (a : A) : T (algebraMap A B a) = algebraMap A B (D a) := extendOperator_algebraMap _ a
  have h (a : A) (z : B) :
      T (algebraMap A B a * z) = algebraMap A B (D a) * z + algebraMap A B a * T z := by
    have h := congrArg (fun P => (extendOperator k A B P).1 z)
      (derivationOperator_mul_mulOperator D a)
    simp only [map_mul, map_add, extendOperator_mulOperator] at h
    exact h
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj S x
  have e' : algebraMap A B s * x = algebraMap A B a := (mul_comm _ _).trans e
  have h₁ := h s x
  have h₂ := h s (x * y)
  rw [e', hT] at h₁
  rw [← mul_assoc, e', h] at h₂
  refine (IsLocalization.map_units B s).mul_left_cancel ?_
  change algebraMap A B s * T (x * y) = algebraMap A B s * (T x * y + x * T y)
  linear_combination -h₂ + y * h₁ - T y * e'

variable {σ : differentialOperators k B →+* differentialOperators k B}
  (hσ : ∀ r, σ (mulOperator r) = mulOperator r)

include hσ in
/-- An endomorphism that keeps functions changes derivations by functions. -/
theorem pow_extendOperator_derivationOperator (S : Submonoid A) [IsLocalization S B]
    (D : Derivation k A A) (n : ℕ) :
    (σ ^ n) (extendOperator k A B (derivationOperator D)) =
      extendOperator k A B (derivationOperator D) +
        mulOperator (n * (σ (extendOperator k A B (derivationOperator D))).1 1) := by
  let T := extendOperator k A B (derivationOperator D)
  have hT (x : B) : T * mulOperator x = mulOperator (T.1 x) + mulOperator x * T :=
    Subtype.ext (LinearMap.ext fun y => extendOperator_derivationOperator_mul S D x y)
  have h : σ T = T + mulOperator ((σ T).1 1) := Subtype.ext (LinearMap.ext fun x => by
    have h := congrArg (fun P => (σ P).1 1) (hT x)
    simp only [map_mul, map_add, hσ] at h
    have h' : (σ T).1 (x * 1) = T.1 x * 1 + x * (σ T).1 1 := h
    rw [mul_one, mul_one, mul_comm] at h'
    exact h')
  have hn (n : ℕ) (r : B) : (σ ^ n) (mulOperator r) = mulOperator r := by
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, hσ, hn]
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, map_zero, add_zero]; rfl
  | succ n h₁ =>
    refine ((congrArg (σ ^ n) h).trans ((map_add _ _ _).trans
      (congrArg₂ _ h₁ (hn n _)))).trans ?_
    rw [add_assoc, ← map_add, Nat.cast_succ, add_mul, one_mul]

end Twist

attribute [local instance] functionsModule

open scoped TensorProduct nonZeroDivisors

variable [CharZero k] [Algebra.Smooth k A] [IsDomain A] [Algebra.FormallyEtale A B]

/-- **A finite module that is generically of rank one with a root of a function as horizontal
vector** embeds into the functions with a logarithmic connection. -/
theorem exists_logarithmic_embedding {S : Submonoid A} (hS : S ≤ A⁰) [IsLocalization S B]
    {L : ModuleCat.{u} (differentialOperators k A)} [Module.Finite A L]
    {σ : differentialOperators k B →+* differentialOperators k B}
    (hσ : ∀ r, σ (mulOperator r) = mulOperator r) {m : ℕ} (hm : m ≠ 0)
    (e : (inverseImage k A B).obj L ≅
      (ModuleCat.restrictScalars σ).obj (ModuleCat.of (differentialOperators k B) B))
    (x : ModuleCat.of (differentialOperators k B) B ≅
      (ModuleCat.restrictScalars (σ ^ m)).obj (ModuleCat.of (differentialOperators k B) B)) :
    ∃ (ψ : L →ₗ[A] A) (v : A), v ≠ 0 ∧ ψ ≠ 0 ∧ Function.Injective ψ ∧
      ∀ (D : Derivation k A A) (l : L),
        m * v * ψ (derivationOperator D • l) = m * v * D (ψ l) - D v * ψ l := by
  have hinj : Function.Injective (algebraMap A B) := IsLocalization.injective B hS
  let φ : L →+ B := e.hom.hom.toAddMonoidHom.comp (toInverseImage B L)
  have hφ (P : differentialOperators k A) (l : L) :
      φ (P • l) = (σ (extendOperator k A B P)).1 (φ l) :=
    (congrArg e.hom.hom (toInverseImage_smul L P l)).trans (e.hom.hom.map_smul _ _)
  have hφa (a : A) (l : L) : φ (a • l) = a • φ l := by
    have h := hφ (mulOperator a) l
    rw [extendOperator_mulOperator, hσ] at h
    exact h.trans (Algebra.smul_def a (φ l)).symm
  let φ' : L →ₗ[A] B := { φ with map_smul' := hφa }
  let T (D : Derivation k A A) : differentialOperators k B :=
    extendOperator k A B (derivationOperator D)
  have hT (D) (y z : B) : (T D).1 (y * z) = (T D).1 y * z + y * (T D).1 z :=
    extendOperator_derivationOperator_mul S D y z
  have hTa (D) (a : A) : (T D).1 (algebraMap A B a) = algebraMap A B (D a) :=
    extendOperator_algebraMap _ a
  let u : B := x.hom.hom (1 : B)
  have hu' (D) : (T D).1 u + m * (σ (T D)).1 1 * u = 0 := by
    have h : x.hom.hom ((T D).1 (1 : B)) = ((σ ^ m) (T D)).1 u := x.hom.hom.map_smul (T D) (1 : B)
    have h₀ : (T D).1 (1 : B) = 0 := by
      rw [← map_one (algebraMap A B), hTa, D.map_one_eq_zero, map_zero]
    rw [h₀, pow_extendOperator_derivationOperator hσ S] at h
    exact h.symm.trans (map_zero _)
  have hu : u ≠ 0 := by
    intro hu
    have h : x.hom.hom (1 : B) = x.hom.hom (0 : B) := hu.trans (map_zero _).symm
    have := hinj.nontrivial
    exact one_ne_zero (x.toLinearEquiv.injective h)
  obtain ⟨s, hs, h₁⟩ : IsFractional S (LinearMap.range φ') :=
    FractionalIdeal.isFractional_of_fg
      (LinearMap.range_eq_map φ' ▸ Submodule.FG.map φ' Module.Finite.fg_top)
  obtain ⟨⟨a, t⟩, h₂⟩ := IsLocalization.surj S u
  have hmem (l : L) : ((t : A) * s) • φ' l ∈ LinearMap.range (Algebra.linearMap A B) := by
    obtain ⟨c, hc⟩ := h₁ (φ' l) ⟨l, rfl⟩
    exact ⟨t * c, by rw [mul_smul, ← hc, Algebra.smul_def, Algebra.linearMap_apply, map_mul]⟩
  let ψ : L →ₗ[A] A := (LinearEquiv.ofInjective (Algebra.linearMap A B) hinj).symm.toLinearMap.comp
    (((((t : A) * s) • φ')).codRestrict _ hmem)
  have hψ (l : L) : algebraMap A B (ψ l) = algebraMap A B (t * s) * φ l :=
    (congrArg Subtype.val ((LinearEquiv.ofInjective (Algebra.linearMap A B) hinj).apply_symm_apply
      ((((t : A) * s) • φ').codRestrict _ hmem l))).trans (Algebra.smul_def _ _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  let v : A := (t * s) ^ n * (s * a)
  have hv : algebraMap A B v = algebraMap A B (t * s) ^ (n + 1) * u := by
    rw [map_mul, map_mul, ← h₂, map_mul, map_pow, map_mul]
    ring
  have hts : (t : A) * s ∈ A⁰ := mul_mem (hS t.2) (hS hs)
  have hb : algebraMap A B (t * s) ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hts (hinj (h.trans (map_zero _).symm))
  have hB : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hS
  refine ⟨ψ, v, fun h => ?_, fun h => ?_, ?_, fun D l => hinj ?_⟩
  · rw [h, map_zero] at hv
    exact mul_ne_zero (pow_ne_zero _ hb) hu hv.symm
  · have h₀ (l : L) : φ l = 0 := by
      have := hψ l
      rw [h, LinearMap.zero_apply, map_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_left hb
    have h₃ (y : (inverseImage k A B).obj L) : e.hom.hom y = 0 := by
      induction y using inverseImage_induction with
      | add y z hy hz => rw [map_add, hy, hz, add_zero]
      | smul b l =>
        have h : e.hom.hom (mulOperator b • toInverseImage B L l) =
            (σ (mulOperator b)).1 (φ l) := e.hom.hom.map_smul _ _
        exact h.trans ((congrArg _ (h₀ l)).trans (map_zero _))
    obtain ⟨y, hy⟩ := e.toLinearEquiv.surjective (1 : B)
    exact one_ne_zero (α := B) (hy.symm.trans (h₃ y))
  · have hloc : IsLocalizedModule S (TensorProduct.mk A B L 1) :=
      (isLocalizedModule_iff_isBaseChange S B _).2 (TensorProduct.isBaseChange A L B)
    have hsimple (I : Ideal A) (hI : I ≠ ⊥) (h : ∀ δ : Derivation k A A, ∀ a ∈ I, δ a ∈ I) :
        I = ⊤ := SatakeCategory.eq_top_of_derivation_mem I hI h
    let conn (δ : Derivation k A A) : L →+ L :=
      DistribSMul.toAddMonoidHom L (derivationOperator δ)
    have hconn (δ : Derivation k A A) (a : A) (l : L) :
        conn δ (a • l) = δ a • l + a • conn δ l := by
      change derivationOperator δ • a • l = δ a • l + a • derivationOperator δ • l
      rw [← mulOperator_smul, ← mul_smul, derivationOperator_mul_mulOperator, add_smul, mul_smul,
        mulOperator_smul, mulOperator_smul]
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have := SatakeCategory.isTorsionFree_of_connection hsimple hconn
    refine (injective_iff_map_eq_zero ψ).2 fun l hl => ?_
    have h₀ : φ l = 0 := by
      have := hψ l
      rw [hl, map_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_left hb
    have h : toInverseImage B L l = 0 := (e.toLinearEquiv.map_eq_zero_iff).1 h₀
    obtain ⟨r, h⟩ := hloc.exists_of_eq (x₁ := l) (x₂ := 0) (h.trans (map_zero _).symm)
    rw [smul_zero] at h
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero (hS r.2))).1 h
  · have h₃ := hφ (derivationOperator D) l
    have h₄ := congrArg (fun P => P.1 (φ l)) (pow_extendOperator_derivationOperator hσ S D 1)
    have h₅ := (hTa D (ψ l)).symm.trans ((congrArg (T D).1 (hψ l)).trans (hT D _ _))
    have h₆ := (hTa D v).symm.trans ((congrArg (T D).1 hv).trans (hT D _ _))
    have h₇ : (T D).1 (algebraMap A B (t * s) ^ (n + 1)) =
        (n + 1 : ℕ) * (algebraMap A B (t * s) ^ n * (T D).1 (algebraMap A B (t * s))) := by
      rw [← map_pow, hTa, hTa, Derivation.leibniz_pow, nsmul_eq_mul, Nat.add_sub_cancel,
        smul_eq_mul, map_mul, map_mul, map_natCast, map_pow]
    rw [pow_one] at h₄
    have h₈ : (σ (T D)).1 (φ l) = (T D).1 (φ l) + ((1 : ℕ) * (σ (T D)).1 1) * φ l := h₄
    have h₉ := hu' D
    rw [h₇] at h₆
    have h₁₀ := (hψ (derivationOperator D • l)).trans
      (congrArg (algebraMap A B (t * s) * ·) (h₃.trans h₈))
    have hψl := hψ l
    clear_value ψ v φ T u
    generalize algebraMap A B (t * s) = β at *
    simp only [map_sub, map_mul, map_natCast, h₁₀, h₅, h₆, hv, hψl]
    push_cast at h₉ ⊢
    linear_combination β ^ (n + 2) * φ l * h₉

/-- **An automorphism that changes the ideal by a factor** keeps the module. -/
theorem exists_addEquiv_smul {L : ModuleCat.{u} (differentialOperators k A)} (g : A ≃ₐ[k] A)
    {ψ : L →ₗ[A] A} {v h : A} {m : ℕ} (hm : m ≠ 0) (hv : v ≠ 0) (hh : h ≠ 0) (hψ₀ : ψ ≠ 0)
    (hψ : Function.Injective ψ)
    (hD : ∀ (D : Derivation k A A) (l : L),
      m * v * ψ (derivationOperator D • l) = m * v * D (ψ l) - D v * ψ l)
    (e : g v * h ^ m = v * g h ^ m) :
    ∃ θ : L ≃+ L, ∀ P l, θ (P • l) = differentialOperatorsEquiv g P • θ l := by
  have hsimple (I : Ideal A) (hI : I ≠ ⊥) (h : ∀ δ : Derivation k A A, ∀ a ∈ I, δ a ∈ I) :
      I = ⊤ := SatakeCategory.eq_top_of_derivation_mem I hI h
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have hm' : (m : A) ≠ 0 := Nat.cast_ne_zero.2 hm
  let conj (f : A ≃ₐ[k] A) (D : Derivation k A A) : Derivation k A A :=
    .mk' (f.toLinearMap.comp (D.toLinearMap.comp f.symm.toLinearMap)) fun x y => by simp
  let N : Ideal A := LinearMap.range ψ
  let N' : Ideal A := N.comap (g.symm : A →+* A)
  have hN : N ≠ ⊥ := fun h => hψ₀ (LinearMap.range_eq_bot.1 h)
  have hN' : N' ≠ ⊥ := fun h => hN ((Submodule.eq_bot_iff _).2 fun x hx => by
    have h' : g x ∈ N' := (congrArg (· ∈ N) (g.symm_apply_apply x)).mpr hx
    rw [h] at h'
    exact (map_eq_zero_iff g g.injective).1 h')
  have hgv : g v ≠ 0 := (map_ne_zero_iff g g.injective).2 hv
  have hgh : g h ≠ 0 := (map_ne_zero_iff g g.injective).2 hh
  have hδ (δ : Derivation k A A) : ∀ x ∈ N, ∃ y ∈ N, m * v * y = m * v * δ x - δ v * x := by
    rintro _ ⟨l, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, hD δ l⟩
  have hg (D : Derivation k A A) (x : A) : conj g D (g x) = g (D x) :=
    congrArg (g ∘ D) (g.symm_apply_apply x)
  have hg' (D : Derivation k A A) (x : A) : g (conj g.symm D x) = D (g x) :=
    g.apply_symm_apply _
  have hδ' (δ : Derivation k A A) :
      ∀ x ∈ N', ∃ y ∈ N', m * g v * y = m * g v * δ x - δ (g v) * x := by
    rintro x ⟨l, hl : ψ l = g.symm x⟩
    have h := congrArg g (hD (conj g.symm δ) l)
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, hg', hg', map_natCast, hl,
      g.apply_symm_apply] at h
    exact ⟨_, ⟨_, (g.symm_apply_apply _).symm⟩, h⟩
  have h₁ (l : L) : ∃ l', g h * ψ l' = h * g (ψ l) := by
    obtain ⟨_, ⟨l', rfl⟩, h'⟩ := exists_mul_eq_of_mul_pow_eq hsimple hN hm' hv hgv hgh e hδ hδ'
      (y := g (ψ l)) ⟨l, (g.symm_apply_apply _).symm⟩
    exact ⟨l', h'⟩
  have h₂ (l' : L) : ∃ l, g h * ψ l' = h * g (ψ l) := by
    obtain ⟨x, ⟨l, hl : ψ l = g.symm x⟩, h'⟩ := exists_mul_eq_of_mul_pow_eq hsimple hN' hm' hgv hv
      hh e.symm hδ' hδ (y := ψ l') ⟨l', rfl⟩
    exact ⟨l, by rw [hl, g.apply_symm_apply, h']⟩
  choose θ hθ using h₁
  have hθ' {l l' : L} (h' : g h * ψ l' = h * g (ψ l)) : θ l = l' :=
    hψ (mul_left_cancel₀ hgh ((hθ l).trans h'.symm))
  let θ' : L →+ L :=
    { toFun := θ
      map_zero' := hθ' (by simp)
      map_add' := fun l l' => hθ' (by rw [map_add, map_add, map_add, mul_add, mul_add, hθ, hθ]) }
  refine ⟨AddEquiv.ofBijective θ' ⟨(injective_iff_map_eq_zero θ').2 fun l hl => ?_, fun l' => ?_⟩,
    fun P => ?_⟩
  · have h' := hθ l
    rw [show θ l = 0 from hl, map_zero, mul_zero, eq_comm, mul_eq_zero, or_iff_right hh,
      map_eq_zero_iff g g.injective] at h'
    exact hψ (h'.trans (map_zero ψ).symm)
  · obtain ⟨l, hl⟩ := h₂ l'
    exact ⟨l, hθ' hl⟩
  · let S : Subring (differentialOperators k A) :=
      { carrier := {P | ∀ l, θ' (P • l) = differentialOperatorsEquiv g P • θ' l}
        mul_mem' := fun {P Q} hP hQ l => by rw [mul_smul, hP, hQ, map_mul, mul_smul]
        one_mem' := fun l => by rw [one_smul, map_one, one_smul]
        add_mem' := fun {P Q} hP hQ l => by rw [add_smul, map_add, hP, hQ, map_add, add_smul]
        zero_mem' := fun l => by rw [zero_smul, map_zero, map_zero, zero_smul]
        neg_mem' := fun {P} hP l => by rw [neg_smul, map_neg, hP, map_neg, neg_smul] }
    refine mem_of_derivationOperator_mem S (fun r l => ?_) (fun D l => ?_) P
    · have h' : differentialOperatorsEquiv g (mulOperator r) = mulOperator (g r) :=
        Subtype.ext (LinearMap.ext fun x => (map_mul g _ _).trans
          (congrArg (g r * ·) (g.apply_symm_apply x)))
      refine hθ' ?_
      rw [h', mulOperator_smul, mulOperator_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        map_mul, mul_left_comm, show g h * ψ (θ' l) = _ from hθ l, mul_left_comm]
    · let D' := conj g D
      have h' : differentialOperatorsEquiv g (derivationOperator D) = derivationOperator D' :=
        Subtype.ext (LinearMap.ext fun x => rfl)
      refine hθ' ?_
      have h₃ := hD D' (θ l)
      have h₄ := congrArg g (hD D l)
      have h₅ := congrArg D' (hθ l)
      have h₆ := derivation_mul_eq_of_mul_pow_eq D' hm hv hgh e
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, ← hg, ← hg, map_natCast] at h₄
      simp only [Derivation.leibniz, smul_eq_mul] at h₅
      rw [h']
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm' hv) (mul_ne_zero hgv hgh)) ?_
      change m * v * (g v * g h) * (g h * ψ (derivationOperator D' • θ l)) = _
      linear_combination g v * g h ^ 2 * h₃ - v * g h * h * h₄ + m * v * g v * g h * h₅ -
        (m * v * g v * D' (g h) + g v * g h * D' v) * hθ l + g (ψ l) * h₆

end SatakeTheory.CoarseFunctor.Joint

end
