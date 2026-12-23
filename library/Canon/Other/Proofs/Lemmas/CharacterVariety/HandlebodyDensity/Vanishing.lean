import Canon.Other.Proofs.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Generators
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Reduction
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Vanishing on all twists of a tuple

A polynomial function of standard generators that vanishes on every twisted handlebody tuple over
`ℂ` does so over every algebra. Vanishing on all twists passes to the twist by a matrix commuting
with the twisted curve, if the trace of the curve is free of torsion: the powers of the curve are
then dense in its torus.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

open LaurentPolynomial (C T)

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {g : ℕ}
  (p : representationRing (FreeGroup (Fin g × Fin 2)))

/-- The value of a function of standard generators at a tuple. -/
noncomputable def value (P : Tuple SL(2, R)) : R :=
  evalRepresentation (FreeGroup.lift (P.standard g)) p

/-- The value of a function commutes with maps of algebras. -/
lemma value_map (f : R →ₐ[ℂ] S) (P : Tuple SL(2, R)) :
    value p (P.map (Matrix.SpecialLinearGroup.map (f : R →+* S))) = f (value p P) := by
  refine (DFunLike.congr_fun (?_ : f.comp (evalRepresentation (FreeGroup.lift (P.standard g))) =
    evalRepresentation (FreeGroup.lift ((P.map _).standard g))) p).symm
  refine map_universalRepresentation_injective fun w => ?_
  rw [map_comp_apply, map_evalRepresentation, map_evalRepresentation, Tuple.standard_map]
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    ((Matrix.SpecialLinearGroup.map (f : R →+* S)).comp (FreeGroup.lift (P.standard g)))
    (FreeGroup.lift (Matrix.SpecialLinearGroup.map (f : R →+* S) ∘ P.standard g))
    fun x => by simp) w

/-- The free generators as loops of the upper sheet. -/
def freeLoops (g : ℕ) (i : ℕ) : FreeGroup (Fin g) :=
  if h : i < g then FreeGroup.of ⟨i, h⟩ else 1

/-- The function vanishes on the tuple and on all its twists along curves of the surface. -/
def VanishesOnTwists (P : Tuple SL(2, R)) : Prop :=
  ∀ L : List Twist, (∀ τ ∈ L, τ.Valid g) → value p (Twist.seq g L P) = 0

variable {p}

/-- Vanishing on all twists only depends on the first `g` entries. -/
lemma VanishesOnTwists.congr {P P' : Tuple SL(2, R)} (hx : ∀ i < g, P.x i = P'.x i)
    (hs : ∀ i < g, P.s i = P'.s i) (h : VanishesOnTwists p P) : VanishesOnTwists p P' :=
  fun L hL => by
    have e := Twist.seq_congr hL hx hs
    rw [value, ← Tuple.standard_congr e.1 e.2]
    exact h L hL

variable (p) in
/-- The function pulled back along a twisted handlebody tuple to the free group of the loops. -/
noncomputable def pullback (L : List Twist) : representationRing (FreeGroup (Fin g)) :=
  evalRepresentation ((universalRepresentation (FreeGroup (Fin g))).comp
    (FreeGroup.lift ((Twist.seq g L (Tuple.handlebody (freeLoops g))).standard g))) p

variable (p) in
/-- The pulled back function takes the values of the function at twisted handlebody tuples. -/
lemma evalRepresentation_pullback (L : List Twist) (ρ : FreeGroup (Fin g) →* SL(2, R)) :
    evalRepresentation ρ (pullback p L) =
      value p (Twist.seq g L (Tuple.handlebody (ρ ∘ freeLoops g))) := by
  have e : Twist.seq g L (Tuple.handlebody (ρ ∘ freeLoops g)) =
      (Twist.seq g L (Tuple.handlebody (freeLoops g))).map ρ := by
    rw [← Twist.seq_map]
    exact congrArg _ (congrArg (Tuple.mk _) (funext fun _ => (map_one ρ).symm))
  rw [value, e, Tuple.standard_map, pullback]
  generalize (Twist.seq g L (Tuple.handlebody (freeLoops g))).standard g = w
  refine DFunLike.congr_fun (?_ : (evalRepresentation ρ).comp
    (evalRepresentation ((universalRepresentation (FreeGroup (Fin g))).comp (FreeGroup.lift w))) =
      evalRepresentation (FreeGroup.lift (ρ ∘ w))) p
  refine map_universalRepresentation_injective fun z => ?_
  rw [map_comp_apply, map_evalRepresentation, map_evalRepresentation, MonoidHom.comp_apply,
    map_evalRepresentation]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (ρ.comp (FreeGroup.lift w))
    (FreeGroup.lift (ρ ∘ w)) fun x => by simp) z

/-- If a function vanishes on all twists of the handlebody tuples over `ℂ`, it does so over every
algebra. -/
lemma vanishesOnTwists_handlebody
    (h : ∀ X : ℕ → SL(2, ℂ), VanishesOnTwists p (Tuple.handlebody X)) (X : ℕ → SL(2, R)) :
    VanishesOnTwists p (Tuple.handlebody X) := by
  intro L hL
  have hp' : pullback p L = 0 := eq_zero_of_forall_unitary_evalRepresentation fun ρ _ => by
    rw [evalRepresentation_pullback]
    exact h _ L hL
  have hX := evalRepresentation_pullback p L (FreeGroup.lift fun i : Fin g => X i)
  rw [hp', map_zero] at hX
  have e := Twist.seq_congr hL
    (P := Tuple.handlebody (FreeGroup.lift (fun i : Fin g => X i) ∘ freeLoops g))
    (P' := Tuple.handlebody X)
    (fun i hi => by simp [Tuple.handlebody, freeLoops, hi]) (fun i _ => rfl)
  rw [value, ← Tuple.standard_congr e.1 e.2]
  exact hX.symm

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℂ K]
  {q : representationRing (FreeGroup (Fin g × Fin 2))}

/-- Vanishing on all twists passes to twisting by a matrix commuting with the twisted curve. -/
lemma VanishesOnTwists.act {τ : Twist} (hτ : τ.Valid g) {m : SL(2, K)} {P : Tuple SL(2, K)}
    (hm : Commute m (τ.center g P)) (ht : IsTorsionFreeTrace (sTr (τ.center g P)))
    (h : VanishesOnTwists q P) : VanishesOnTwists q (τ.act m P) := by
  intro L hL
  obtain ⟨k, u, hu⟩ := exists_eq_conj_diag (ht.sq_ne_four two_ne_zero)
  have hsum : (u : K) + (u : K)⁻¹ = sTr (τ.center g P) := by
    rw [hu, sTr_conj, sTr_diag, Units.val_inv_eq_inv_val]
  have hne : (u : K) ≠ (u⁻¹ : Kˣ) := unit_ne_inv_of_sTr_sq_ne_four (by
    rw [← sTr_conj k, ← hu]; exact ht.sq_ne_four two_ne_zero)
  obtain ⟨v, hv⟩ := exists_diag_of_commute hne (M := k⁻¹ * m * k) (by
    have := (hm.eq : m * _ = _ * m)
    rw [hu] at this
    show _ = _
    calc k⁻¹ * m * k * diag u = k⁻¹ * (m * (k * diag u * k⁻¹)) * k := by group
      _ = k⁻¹ * (k * diag u * k⁻¹ * m) * k := by rw [this]
      _ = diag u * (k⁻¹ * m * k) := by group)
  let X : (LaurentPolynomial K)ˣ := (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
  let ι : SL(2, K) →* SL(2, LaurentPolynomial K) :=
    Matrix.SpecialLinearGroup.map (C : K →+* LaurentPolynomial K)
  let Φ := value q (Twist.seq g L (τ.act (ι k * diag X * (ι k)⁻¹) (P.map ι)))
  let at' : Kˣ → (LaurentPolynomial K →ₐ[ℂ] K) := fun w =>
    { LaurentPolynomial.eval₂ (RingHom.id K) w with
      commutes' := fun c => by
        show LaurentPolynomial.eval₂ (RingHom.id K) w (C (algebraMap ℂ K c)) = _
        simp }
  have hat : ∀ w, at' w Φ = value q (Twist.seq g L (τ.act (k * diag w * k⁻¹) P)) := fun w => by
    let e : SL(2, LaurentPolynomial K) →* SL(2, K) :=
      Matrix.SpecialLinearGroup.map (at' w : LaurentPolynomial K →+* K)
    have he : ∀ A, e (ι A) = A := fun A => by
      ext i j
      show LaurentPolynomial.eval₂ (RingHom.id K) w (C (A.1 i j)) = A.1 i j
      simp
    have hX : Units.map (at' w : LaurentPolynomial K →* K) X = w := by
      ext
      show LaurentPolynomial.eval₂ (RingHom.id K) w (T 1) = _
      simp
    have hd : e (diag X) = diag w := by
      refine (map_diag _ X).trans ?_
      exact congrArg diag hX
    rw [← value_map, ← Twist.seq_map e, ← Twist.act_map e]
    simp only [map_mul, map_inv, he, hd]
    congr 3
    simp [Tuple.map, Function.comp_def, he]
  have hroot : ∀ n : ℕ, at' (u ^ n) Φ = 0 := fun n => by
    have hp : k * diag (u ^ n) * k⁻¹ = τ.center g P ^ n := by rw [map_pow, hu, conj_pow]
    rw [hat, hp, ← Twist.iterate_self hτ, ← Twist.seq_replicate, ← Twist.seq_append]
    refine h _ fun σ hσ => ?_
    rcases List.mem_append.1 hσ with hσ | hσ
    · exact hL σ hσ
    · rw [List.eq_of_mem_replicate hσ]; exact hτ
  have hinj : Function.Injective fun n : ℕ => ((u ^ n : Kˣ) : K) := by
    suffices ∀ a b : ℕ, a < b → ((u ^ a : Kˣ) : K) ≠ (u ^ b : Kˣ) from fun a b e =>
      (lt_trichotomy a b).elim (fun hl => absurd e (this a b hl))
        fun h' => h'.elim id fun hl => absurd e.symm (this b a hl)
    intro a b hab e
    refine ht (u : K) hsum (b - a) (by omega) (mul_left_cancel₀ (pow_ne_zero a u.ne_zero) ?_)
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
    simpa using e.symm
  obtain ⟨N, f, hf⟩ := LaurentPolynomial.exists_T_pow Φ
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f
      ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨n, rfl⟩
    have := congrArg (at' (u ^ n)) hf
    rw [map_mul, hroot, zero_mul] at this
    simpa [at', Polynomial.eval₂_id] using this
  have hΦ : Φ = 0 := by
    rw [hf0, map_zero] at hf
    exact (LaurentPolynomial.isUnit_T (N : ℤ)).mul_left_eq_zero.1 hf.symm
  have hm' : k * diag v * k⁻¹ = m := by rw [← hv]; group
  rw [← hm', ← hat, hΦ, map_zero]

end Canon.CharacterVariety.HandlebodyDensity
