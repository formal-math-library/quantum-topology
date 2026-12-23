import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ContractsToSmooth
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Points of smooth algebras in complete functions

Let `S` be an algebra over `A` with an ideal `I` whose powers have finite projective quotients.
Over an `A`-algebra `R` let `T` be complete along `I`, its quotients being those of `S` extended to
`R`.  Then the points of a smooth algebra in `T` are the points in `R` of an algebra that contracts
to a smooth one: they are points in the tower of the quotients by the powers `I ^ 2 ^ m`.

## Main definitions and results

* `SatakeTheory.quotientLift`: functions of `R` and `S` as functions of `T` modulo a power of `I`;
* `SatakeTheory.exists_completePoints`: the points.
-/

universe u

open scoped TensorProduct
open Ideal.Quotient (mk mkₐ factorPow)

noncomputable section

namespace SatakeTheory

/-- Completeness along an ideal only depends on its topology. -/
theorem isAdicComplete_of_le {T : Type*} [CommRing T] {I J : Ideal T} [IsAdicComplete I T]
    (hJ : J ≤ I) {c : ℕ} (hc : I ^ c ≤ J) : IsAdicComplete J T where
  haus' x hx := IsHausdorff.haus' (I := I) x fun n => by
    have h := hx n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero] at h ⊢
    exact Ideal.pow_right_mono hJ n h
  prec' f hf := by
    have key {n : ℕ} : I ^ (c * n) ≤ J ^ n := by
      rw [pow_mul]
      exact Ideal.pow_right_mono hc n
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f fun {m n} hmn => by
      have h := hf hmn
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at h ⊢
      exact Ideal.pow_right_mono hJ m h
    refine ⟨L, fun n => ?_⟩
    have h₁ := hf (le_max_left n (c * n))
    have h₂ := hL (max n (c * n))
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at h₁ h₂ ⊢
    have := add_mem h₁ (key (Ideal.pow_le_pow_right (le_max_right n (c * n)) h₂))
    rwa [sub_add_sub_cancel] at this

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal S)
  {R T : Type u} [CommRing R] [Algebra A R] [CommRing T]

/-- Functions of `R` and of `S`, as functions of `T` modulo a power of an ideal. -/
def quotientLift (p : R →+* T) (φ : S →+* T)
    (h : ∀ a, p (algebraMap A R a) = φ (algebraMap A S a)) (n : ℕ) :
    R ⊗[A] (S ⧸ I ^ n) →+* T ⧸ I.map φ ^ n :=
  letI := (φ.comp (algebraMap A S)).toAlgebra
  let φ' : S →ₐ[A] T := { φ with commutes' := fun _ => rfl }
  let p' : R →ₐ[A] T := { p with commutes' := h }
  (Algebra.TensorProduct.lift ((mkₐ A (I.map φ ^ n)).comp p')
    (Ideal.Quotient.liftₐ (I ^ n) ((mkₐ A (I.map φ ^ n)).comp φ') fun _ hs =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.map_pow φ I n ▸ Ideal.mem_map_of_mem φ hs))
    fun _ _ => Commute.all _ _).toRingHom

variable {I}

/-- Maps of functions modulo a power of an ideal agree when they agree on functions. -/
theorem ringHom_ext_mk {n : ℕ} {U : Type*} [Ring U] {f g : R ⊗[A] (S ⧸ I ^ n) →+* U}
    (h : ∀ b s, f (b ⊗ₜ mk _ s) = g (b ⊗ₜ mk _ s)) : f = g := by
  refine RingHom.ext fun z => ?_
  induction z with
  | zero => rw [map_zero, map_zero]
  | tmul b s =>
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact h b s
  | add z w hz hw => rw [map_add, map_add, hz, hw]

variable (I) {p : R →+* T} {φ : S →+* T} (h : ∀ a, p (algebraMap A R a) = φ (algebraMap A S a))

theorem quotientLift_tmul (n : ℕ) (b : R) (s : S) :
    quotientLift I p φ h n (b ⊗ₜ mk _ s) = mk _ (p b * φ s) :=
  rfl

/-- Smaller powers. -/
theorem quotientLift_factor {m n : ℕ} (hmn : m ≤ n) (z : R ⊗[A] (S ⧸ I ^ n)) :
    factorPow (I.map φ) hmn (quotientLift I p φ h n z) = quotientLift I p φ h m
      (Algebra.TensorProduct.map (AlgHom.id A R)
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmn)) z) :=
  RingHom.congr_fun (f := (factorPow (I.map φ) hmn).comp (quotientLift I p φ h n))
    (g := (quotientLift I p φ h m).comp (Algebra.TensorProduct.map (AlgHom.id A R)
        (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right hmn))).toRingHom)
    (ringHom_ext_mk fun _ _ => rfl) z

/-- Other functions over the base. -/
theorem quotientLift_comp {Q : Type u} [CommRing Q] [Algebra A Q] (β : Q →ₐ[A] R) {q : Q →+* T}
    (hq : ∀ a, q (algebraMap A Q a) = φ (algebraMap A S a)) (hβ : ∀ b, p (β b) = q b) (n : ℕ)
    (z : Q ⊗[A] (S ⧸ I ^ n)) : quotientLift I p φ h n
      (Algebra.TensorProduct.map β (AlgHom.id A _) z) = quotientLift I q φ hq n z :=
  RingHom.congr_fun (f := (quotientLift I p φ h n).comp
      (Algebra.TensorProduct.map β (AlgHom.id A _)).toRingHom)
    (g := quotientLift I q φ hq n)
    (ringHom_ext_mk fun b s => congrArg (fun c => mk _ (c * φ s)) (hβ b)) z

omit [CommRing A] [Algebra A S] in
/-- The powers of the image of an ideal, along a map. -/
theorem map_pow_le_comap {T' : Type*} [CommRing T'] {φ' : S →+* T'} {g : T →+* T'}
    (hφ : ∀ s, g (φ s) = φ' s) (n : ℕ) : I.map φ ^ n ≤ (I.map φ' ^ n).comap g := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_map,
    show g.comp φ = φ' from RingHom.ext hφ]

/-- Restriction of functions. -/
theorem quotientMap_quotientLift {T' : Type u} [CommRing T'] {p' : R →+* T'} {φ' : S →+* T'}
    (h' : ∀ a, p' (algebraMap A R a) = φ' (algebraMap A S a)) {g : T →+* T'}
    (hp : ∀ b, g (p b) = p' b) (hφ : ∀ s, g (φ s) = φ' s) (n : ℕ) (z : R ⊗[A] (S ⧸ I ^ n)) :
    Ideal.quotientMap _ g (map_pow_le_comap I hφ n) (quotientLift I p φ h n z) =
      quotientLift I p' φ' h' n z :=
  RingHom.congr_fun
    (f := (Ideal.quotientMap _ g (map_pow_le_comap I hφ n)).comp (quotientLift I p φ h n))
    (g := quotientLift I p' φ' h' n) (ringHom_ext_mk fun b s => by
      change mk _ (g (p b * φ s)) = mk _ (p' b * φ' s)
      rw [map_mul, hp, hφ]) z

/-- Maps out of an extension of scalars agree when they agree on the algebra. -/
theorem algHom_ext_one_tmul {k H U : Type*} [CommRing k] [Algebra k A] [CommRing H] [Algebra k H]
    [Semiring U] [Algebra A U] {f g : A ⊗[k] H →ₐ[A] U} (h : ∀ x, f (1 ⊗ₜ x) = g (1 ⊗ₜ x)) :
    f = g := by
  refine AlgHom.ext fun z => ?_
  induction z with
  | zero => rw [map_zero, map_zero]
  | tmul a x => rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, h]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- Maps out of an algebra extend to an extension of scalars. -/
theorem exists_algHom_one_tmul {k H U : Type*} [CommRing k] [Algebra k A] [CommRing H] [Algebra k H]
    [CommRing U] [Algebra A U] (g : H →+* U)
    (hg : ∀ c, g (algebraMap k H c) = algebraMap A U (algebraMap k A c)) :
    ∃ f : A ⊗[k] H →ₐ[A] U, ∀ x, f (1 ⊗ₜ x) = g x := by
  let _ : Algebra k U := ((algebraMap A U).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A U := .of_algebraMap_eq' rfl
  exact ⟨AlgHom.liftEquiv k A H U { g with commutes' := hg }, fun x => one_smul A (g x)⟩

/-- **The points of a smooth algebra in functions that are complete along an ideal** are the points
of an algebra that contracts to a smooth one. -/
theorem exists_completePoints {k : Type u} [CommRing k] [Algebra k A] (H : Type u) [CommRing H]
    [Algebra k H] [Algebra.Smooth k H] (hf : ∀ n, Module.Finite A (S ⧸ I ^ n))
    (hp : ∀ n, Module.Projective A (S ⧸ I ^ n)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B), ContractsToSmooth A B ∧
      ∃ υ : ∀ m, H →+* B ⊗[A] (S ⧸ I ^ 2 ^ m), ∀ {T : Type u} [CommRing T] [Algebra k T]
        {φ : S →+* T}, (∀ c, φ (algebraMap A S (algebraMap k A c)) = algebraMap k T c) →
        IsAdicComplete (I.map φ) T →
          (∀ {q : B →+* T} (hq : ∀ a, q (algebraMap A B a) = φ (algebraMap A S a)),
            ∃! ψ : H →ₐ[k] T, ∀ m x, mk _ (ψ x) = quotientLift I q φ hq (2 ^ m) (υ m x)) ∧
          ∀ {R : Type u} [CommRing R] [Algebra A R] {p : R →+* T}
            (h : ∀ a, p (algebraMap A R a) = φ (algebraMap A S a)),
            (∀ n, Function.Bijective (quotientLift I p φ h n)) → ∀ ψ : H →ₐ[k] T,
              ∃! β : B →ₐ[A] R, ∀ m x, mk _ (ψ x) = quotientLift I (p.comp β.toRingHom) φ
                (fun a => (congrArg p (β.commutes a)).trans (h a)) (2 ^ m) (υ m x) := by
  have h2 : StrictMono fun m : ℕ => 2 ^ m := pow_right_strictMono₀ one_lt_two
  have hm (m : ℕ) : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos m.le_succ
  let C : ℕ → Type u := fun m => S ⧸ I ^ 2 ^ m
  let t : ∀ m, C (m + 1) →ₐ[A] C m := fun m =>
    Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (hm m))
  obtain ⟨B, _, _, υ, hυ, hB, hc⟩ := exists_towerPoints (H := A ⊗[k] H) C t
    (fun m => Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (hm m)))
    fun m c d hc hd => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      have hc' : c ∈ I ^ 2 ^ m := Ideal.Quotient.eq_zero_iff_mem.1 hc
      have hd' : d ∈ I ^ 2 ^ m := Ideal.Quotient.eq_zero_iff_mem.1 hd
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mem_mul hc' hd'
  refine ⟨B, _, _, hc, fun m => (υ m).toRingHom.comp
    (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom,
      fun {T} _ _ {φ} hk hT => ⟨fun {q} hq => ?_, fun {R} _ _ {p} h hb ψ => ?_⟩⟩
  · let f : ∀ m, H →+* T ⧸ I.map φ ^ 2 ^ m := fun m => (quotientLift I q φ hq (2 ^ m)).comp
      ((υ m).toRingHom.comp (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom)
    have hf {m : ℕ} : (factorPow (I.map φ) (h2.monotone m.le_succ)).comp (f (m + 1)) = f m :=
      RingHom.ext fun x => (quotientLift_factor I hq (hm m) _).trans
        (congrArg (quotientLift I q φ hq (2 ^ m)) (AlgHom.congr_fun (hυ m) (1 ⊗ₜ x)))
    let ψ := IsAdicComplete.StrictMono.liftRingHom (I.map φ) h2 f hf
    have hψ (m x) : mk _ (ψ x) = f m x := IsAdicComplete.StrictMono.mk_liftRingHom _ h2 f hf x
    have hext {y z : T} (hyz : ∀ m, mk (I.map φ ^ 2 ^ m) y = mk _ z) : y = z :=
      congrFun (IsHausdorff.StrictMono.funext' (I.map φ) h2 (f := fun _ : Unit => y)
        (g := fun _ => z) fun m _ => hyz m) ()
    refine ⟨{ ψ with commutes' := fun c => hext fun m => (hψ m _).trans ?_ }, hψ, fun ψ' hψ' =>
      AlgHom.ext fun x => hext fun m => (hψ' m x).trans (hψ m x).symm⟩
    have e : (1 ⊗ₜ algebraMap k H c : A ⊗[k] H) = algebraMap A _ (algebraMap k A c) :=
      (Algebra.TensorProduct.algebraMap_apply' c).symm.trans rfl
    refine (congrArg (quotientLift I q φ hq (2 ^ m)) ((congrArg (υ m) e).trans
      ((υ m).commutes _))).trans ((quotientLift_tmul I hq (2 ^ m) _ 1).trans ?_)
    rw [map_one, mul_one, hq, hk]
  · have hG (m : ℕ) : ∃ G : A ⊗[k] H →ₐ[A] R ⊗[A] C m,
        ∀ x, quotientLift I p φ h (2 ^ m) (G (1 ⊗ₜ x)) = mk _ (ψ x) := by
      let e := RingEquiv.ofBijective _ (hb (2 ^ m))
      obtain ⟨G, hG⟩ := exists_algHom_one_tmul (A := A) (k := k)
        (e.symm.toRingHom.comp ((mk _).comp ψ.toRingHom)) fun c => by
          refine e.symm_apply_eq.2 (Eq.trans ?_ (quotientLift_tmul I h (2 ^ m) _ 1).symm)
          rw [map_one, mul_one, h, hk]
          exact congrArg (mk _) (ψ.commutes c)
      exact ⟨G, fun x => (congrArg e (hG x)).trans (e.apply_symm_apply _)⟩
    choose G hG using hG
    obtain ⟨β, hβ, hβ'⟩ := hB R G fun m => algHom_ext_one_tmul fun x => (hb (2 ^ m)).1
      ((quotientLift_factor I h (hm m) _).symm.trans
        ((congrArg (factorPow (I.map φ) (hm m)) (hG (m + 1) x)).trans (hG m x).symm))
    refine ⟨β, fun m x => (hG m x).symm.trans ?_, fun β' h' => hβ' β' fun m =>
      algHom_ext_one_tmul fun x => (hb (2 ^ m)).1 ?_⟩
    · exact (congrArg (quotientLift I p φ h (2 ^ m)) (AlgHom.congr_fun (hβ m) (1 ⊗ₜ x)).symm).trans
        (quotientLift_comp I h β _ (fun _ => rfl) _ _)
    · exact (quotientLift_comp I h β' _ (fun _ => rfl) _ _).trans
        ((h' m x).symm.trans (hG m x).symm)

end SatakeTheory

end
