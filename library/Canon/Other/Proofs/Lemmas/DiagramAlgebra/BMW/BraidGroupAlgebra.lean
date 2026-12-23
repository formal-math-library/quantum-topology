import Canon.Other.Proofs.DiagramAlgebra.BMWTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BMW.TraceUniqueness
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The BMW algebra as a quotient of the braid group algebra

If `z` is invertible then the cup-cap is `z⁻¹ (g + g⁻¹) - 1`, so the BMW algebra is a quotient of
the group algebra of the braid group. If moreover `a z - 1` is invertible, all its relations follow
from the braid relations and the two kink relations `g e = a⁻¹ e` and `e g' e = a e`. Hence a
linear functional on the group algebra that kills these two relations defines one on the BMW
algebra.
-/

noncomputable section

namespace Canon.BMWAlgebra

universe u v

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- The element `z⁻¹ (u + u⁻¹) - 1`, which the skein relation makes the cup-cap of a crossing
`u`. -/
def hookOf (z : R) (u : Aˣ) : A :=
  Ring.inverse z • ((u : A) + ↑u⁻¹) - 1

variable {p : BMWParameters R} {n : ℕ}

theorem smul_one_add_hookOf (hz : IsUnit p.z) (u : Aˣ) :
    p.z • (1 + hookOf p.z u) = (u : A) + ↑u⁻¹ := by
  simp [hookOf, smul_smul, Ring.mul_inverse_cancel _ hz]

theorem e_eq_hookOf (hz : IsUnit p.z) (i : Fin (n - 1)) : e p i = hookOf p.z (g p i) := by
  rw [hookOf, g_add_inv, smul_smul, Ring.inverse_mul_cancel _ hz, one_smul]
  abel

theorem hookOf_mul_self (hz : IsUnit p.z) (u : Aˣ)
    (hk : (u : A) * hookOf p.z u = (↑p.a⁻¹ : R) • hookOf p.z u) :
    hookOf p.z u * hookOf p.z u = (p.δ : R) • hookOf p.z u := by
  set e := hookOf p.z u with he
  have hk' : (↑u⁻¹ : A) * e = (p.a : R) • e := by
    have := congrArg (fun x => (p.a : R) • ((↑u⁻¹ : A) * x)) hk
    simpa [← mul_assoc, smul_smul, eq_comm] using this
  have h : p.z • (e * e) = p.z • ((p.δ : R) • e) := by
    have h := congrArg (· * e) (smul_one_add_hookOf hz u)
    simp only [← he, smul_mul_assoc, add_mul, one_mul, hk, hk', ← add_smul, smul_add] at h
    rw [add_comm (↑p.a⁻¹ : R), p.a_add_inv, mul_add, mul_one, add_smul, mul_smul] at h
    rw [add_comm (p.z • (p.δ : R) • e)] at h
    exact add_left_cancel h
  exact (hz.smul_left_cancel).1 h

theorem map_hookOf {B : Type*} [Ring B] [Algebra R B] (F : A →ₐ[R] B) (z : R) (u : Aˣ) :
    F (hookOf z u) = hookOf z (Units.map (F : A →* B) u) := by
  simp [hookOf]

theorem commute_hookOf {z : R} {x : A} {u : Aˣ} (h : Commute x (u : A)) :
    Commute x (hookOf z u) :=
  (((h.add_right h.units_inv_right).smul_right _).sub_right (Commute.one_right x))

theorem commute_self_hookOf {z : R} (u : Aˣ) : Commute (u : A) (hookOf z u) :=
  commute_hookOf (Commute.refl _)

theorem semiconjBy_hookOf {z : R} {w : A} {u v : Aˣ} (h : SemiconjBy w (u : A) v) :
    SemiconjBy w (hookOf z u) (hookOf z v) :=
  SemiconjBy.sub_right
    (SemiconjBy.smul_right (h.add_right h.units_inv_right) _) (SemiconjBy.one_right w)

section Neighbours

variable {u v : Aˣ}

theorem semiconjBy_of_braid (hb : u * v * u = v * u * v) :
    SemiconjBy ((u : A) * v) u v := by
  have := congrArg Units.val hb
  simpa [SemiconjBy, mul_assoc] using this

/-- The second kink relation with the two crossings exchanged. -/
theorem hookOf_mul_mul_hookOf_symm (hb : u * v * u = v * u * v)
    (hh : hookOf p.z u * v * hookOf p.z u = (p.a : R) • hookOf p.z u) :
    hookOf p.z v * u * hookOf p.z v = (p.a : R) • hookOf p.z v := by
  have hb' := congrArg Units.val hb
  simp only [Units.val_mul] at hb'
  have h1 : SemiconjBy ((u : A) * v * u) (hookOf p.z u) (hookOf p.z v) := by
    refine SemiconjBy.mul_left ?_ (commute_self_hookOf u)
    exact semiconjBy_hookOf (semiconjBy_of_braid hb)
  have h2 : SemiconjBy ((u : A) * v * u) v u := by
    calc (u : A) * v * u * v = u * (v * u * v) := by simp [mul_assoc]
      _ = u * (u * v * u) := by rw [hb']
  have h3 := ((h1.mul_right h2).mul_right h1)
  rw [hh] at h3
  have h4 := h1.smul_right (p.a : R)
  have : hookOf p.z v * u * hookOf p.z v * ((u * v * u : Aˣ) : A) =
      ((p.a : R) • hookOf p.z v) * ((u * v * u : Aˣ) : A) := by
    simp only [Units.val_mul]
    exact h3.eq.symm.trans h4.eq
  exact (u * v * u).mul_left_inj.1 this

variable (hz : IsUnit p.z) (haz : IsUnit ((p.a : R) * p.z - 1))
  (hb : u * v * u = v * u * v)
  (hku : (u : A) * hookOf p.z u = (↑p.a⁻¹ : R) • hookOf p.z u)
  (hh : hookOf p.z u * v * hookOf p.z u = (p.a : R) • hookOf p.z u)

include hz haz hb hku hh in
/-- The relation `e g' g = e e'` follows from the braid and kink relations. -/
theorem hookOf_mul_mul_eq :
    hookOf p.z u * v * u = hookOf p.z u * hookOf p.z v := by
  set e := hookOf p.z u with he
  set f := hookOf p.z v with hf
  have hb' := congrArg Units.val hb
  simp only [Units.val_mul] at hb'
  have hue : e * u = (↑p.a⁻¹ : R) • e := (commute_self_hookOf u).eq.symm.trans hku
  have hue' : e * (↑u⁻¹ : A) = (p.a : R) • e := by
    have := congrArg (fun x => (p.a : R) • (x * (↑u⁻¹ : A))) hue
    simpa [mul_assoc, smul_smul, eq_comm] using this
  have hue'' : (↑u⁻¹ : A) * e = (p.a : R) • e :=
    (commute_self_hookOf u).units_inv_left.eq.trans hue'
  have hconj : (u : A) * v * e = f * u * v := by
    simpa [mul_assoc] using (semiconjBy_hookOf (semiconjBy_of_braid hb)).eq
  -- `e f g g' = e`
  have hE : e * f * u * v = e := by
    have h : e * ((↑u⁻¹ : A) * (u * v * e)) = (p.a : R) • e := by
      rw [← mul_assoc (↑u⁻¹ : A), ← mul_assoc (↑u⁻¹ : A)]
      simp [← mul_assoc, hh]
    rw [hconj, ← mul_assoc, hue', smul_mul_assoc] at h
    simpa [mul_assoc] using p.a.isUnit.smul_left_cancel.1 h
  set X := e * v * u with hX
  have hY : e * f = e * (↑v⁻¹ : A) * ↑u⁻¹ := by
    calc e * f = e * f * u * v * ↑v⁻¹ * ↑u⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [hE]
  set D := X - e * f with hD
  have hvinv : (↑v⁻¹ : A) = p.z • (1 + f) - v := by
    rw [hf, smul_one_add_hookOf hz]; abel
  have huinv : (u : A) = p.z • (1 + e) - ↑u⁻¹ := by
    rw [he, smul_one_add_hookOf hz]; abel
  have h1 : X = p.z • (e * v) + p.z • (p.a : R) • e - e * v * ↑u⁻¹ := by
    rw [hX, huinv]
    simp only [mul_sub, mul_add, mul_smul_comm, mul_one, smul_add, mul_assoc]
    rw [← mul_assoc e (v : A) e, hh]
  have h2 : e * f = p.z • (p.a : R) • e + p.z • (e * f * ↑u⁻¹) - e * v * ↑u⁻¹ := by
    conv_lhs => rw [hY, hvinv]
    simp only [mul_sub, mul_add, mul_smul_comm, mul_one, smul_add, sub_mul, add_mul,
      smul_mul_assoc, hue', smul_comm p.z]
  have hDu : D * (u : A) = p.z • D := by
    have : D = p.z • (D * ↑u⁻¹) := by
      calc D = p.z • (e * v) - p.z • (e * f * ↑u⁻¹) := by rw [hD, h1]; nth_rw 1 [h2]; abel
        _ = p.z • (D * ↑u⁻¹) := by rw [hD, sub_mul, smul_sub, hX]; simp [mul_assoc]
    conv_lhs => rw [this]
    simp [mul_assoc]
  have hDv : D * (v : A) = (↑p.a⁻¹ : R) • D := by
    have hXv : X * v = (↑p.a⁻¹ : R) • X := by
      calc X * v = e * (v * u * v) := by simp [hX, mul_assoc]
        _ = e * u * (v * u) := by rw [← hb']; simp [mul_assoc]
        _ = _ := by rw [hue, hX]; simp [mul_assoc]
    have hYv : e * f * v = (↑p.a⁻¹ : R) • (e * f) := by
      have hb'' : (↑v⁻¹ : A) * ↑u⁻¹ * v = u * (↑v⁻¹ * ↑u⁻¹) := by
        have : v⁻¹ * u⁻¹ * v = u * (v⁻¹ * u⁻¹) := by
          calc v⁻¹ * u⁻¹ * v = v⁻¹ * u⁻¹ * (v * u * v) * (v⁻¹ * u⁻¹) := by group
            _ = u * (v⁻¹ * u⁻¹) := by rw [← hb]; group
        simpa using congrArg Units.val this
      rw [hY, mul_assoc, mul_assoc, ← mul_assoc (↑v⁻¹ : A), hb'', ← mul_assoc, hue, smul_mul_assoc,
        mul_assoc]
    rw [hD, sub_mul, hXv, hYv, smul_sub]
  have hzero : (p.z * ↑p.a⁻¹ * (p.z - ↑p.a⁻¹)) • D = 0 := by
    have h := congrArg (D * ·) hb'
    simp only [← mul_assoc, hDu, hDv, smul_mul_assoc, smul_smul] at h
    rw [mul_sub, sub_smul, sub_eq_zero]
    convert h using 2
    ring
  have hu : IsUnit (p.z * ↑p.a⁻¹ * (p.z - ↑p.a⁻¹)) := by
    refine (hz.mul p.a⁻¹.isUnit).mul ?_
    have : p.z - ↑p.a⁻¹ = ↑p.a⁻¹ * ((p.a : R) * p.z - 1) := by simp [mul_sub, ← mul_assoc]
    exact this ▸ p.a⁻¹.isUnit.mul haz
  have : D = 0 := by
    rw [← smul_zero (p.z * ↑p.a⁻¹ * (p.z - ↑p.a⁻¹))] at hzero
    exact hu.smul_left_cancel.1 hzero
  rwa [hD, sub_eq_zero] at this

end Neighbours

variable (hz : IsUnit p.z) (haz : IsUnit ((p.a : R) * p.z - 1))

include hz haz in
/-- Units that satisfy the braid relations and the two kink relations give a representation of
the BMW algebra. -/
theorem exists_algHom_of_units (u : Fin (n - 1) → Aˣ)
    (hcomm : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j → u i * u j = u j * u i)
    (hbraid : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → u i * u j * u i = u j * u i * u j)
    (hkink : ∀ i, (u i : A) * hookOf p.z (u i) = (↑p.a⁻¹ : R) • hookOf p.z (u i))
    (hhook : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j →
      hookOf p.z (u i) * u j * hookOf p.z (u i) = (p.a : R) • hookOf p.z (u i)) :
    ∃ φ : BMWAlgebra p n →ₐ[R] A, ∀ i, φ (g p i) = u i := by
  have hc : ∀ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      Commute (u i : A) (u j) := by
    intro i j h
    rcases h with h | h
    · exact congrArg Units.val (hcomm i j h)
    · exact (congrArg Units.val (hcomm j i h)).symm
  have hb : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      u i * u j * u i = u j * u i * u j := by
    rintro i j (h | h)
    exacts [hbraid i j h, (hbraid j i h).symm]
  have hh : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      hookOf p.z (u i) * u j * hookOf p.z (u i) = (p.a : R) • hookOf p.z (u i) := by
    rintro i j (h | h)
    exacts [hhook i j h, hookOf_mul_mul_hookOf_symm (hbraid j i h) (hhook j i h)]
  have hX (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :=
    hookOf_mul_mul_eq hz haz (hb i j h) (hkink i) (hh i j h)
  have he i : hookOf p.z (u i) * (u i : A) = (↑p.a⁻¹ : R) • hookOf p.z (u i) :=
    (commute_self_hookOf (u i)).eq.symm.trans (hkink i)
  let f : BMWGenerator n → A := fun
    | .g i => u i
    | .gInv i => (↑(u i)⁻¹ : A)
    | .e i => hookOf p.z (u i)
  refine ⟨lift f ?_, fun i => lift_of f _ (.g i)⟩
  intro x y hxy
  induction hxy with
  | g_mul_inv i => simp [f]
  | inv_mul_g i => simp [f]
  | e_mul_self i => simp [f, hookOf_mul_self hz (u i) (hkink i)]
  | braid i j h => simpa [f] using congrArg Units.val (hbraid i j h)
  | g_comm i j h => simpa [f] using (hc i j h).eq
  | g_e_comm i j h => simpa [f] using (commute_hookOf (z := p.z) (hc i j h)).eq
  | e_comm i j h =>
    simpa [f] using (commute_hookOf (z := p.z) (commute_hookOf (z := p.z) (hc i j h).symm).symm).eq
  | e_mul_e_mul_e i j h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, f]
    rw [← hX i j h, mul_assoc, hkink, mul_smul_comm, hh i j h, smul_smul]
    simp
  | g_mul_g_mul_e i j h =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, f]
    rw [← hX j i h.symm, (semiconjBy_hookOf (z := p.z) (semiconjBy_of_braid (hb i j h))).eq,
      mul_assoc]
  | e_mul_g_mul_g i j h => simpa [f] using hX i j h
  | skein i =>
    simp only [map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply, f]
    rw [smul_one_add_hookOf hz]
  | g_mul_e i => simpa [f] using hkink i
  | e_mul_g i => simpa [f] using he i
  | e_mul_g_mul_e i j h => simpa [f] using hh i j h

include hz in
/-- Linear maps out of the BMW algebra that agree on braids are equal. -/
theorem linearMap_ext_braidHom {M : Type v} [AddCommGroup M] [Module R M]
    {f₁ f₂ : BMWAlgebra p n →ₗ[R] M}
    (h : ∀ β, f₁ (braidHom p n β) = f₂ (braidHom p n β)) : f₁ = f₂ := by
  let ψ : MonoidAlgebra R (BraidGroup n) →ₐ[R] BMWAlgebra p n :=
    MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp (braidHom p n))
  have hψ : ∀ x, x ∈ ψ.range := fun x => by
    induction x using induction_generators with
    | algebraMap_mem r => exact Subalgebra.algebraMap_mem _ r
    | gen x =>
      cases x with
      | g i => exact ⟨MonoidAlgebra.of R _ (BraidGroup.σ i), by simp [ψ, g]⟩
      | gInv i => exact ⟨MonoidAlgebra.of R _ (BraidGroup.σ i)⁻¹, by simp [ψ, g]⟩
      | e i =>
        refine ⟨hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)), ?_⟩
        change ψ _ = e p i
        rw [map_hookOf, e_eq_hookOf hz]
        congr 1
        ext
        simp [ψ]
    | mul x y hx hy => exact mul_mem hx hy
    | add x y hx hy => exact add_mem hx hy
  have hy : ∀ y, f₁ (ψ y) = f₂ (ψ y) := fun y => by
    induction y using MonoidAlgebra.induction_on with
    | of β => simpa [ψ] using h β
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hψ x
  exact hy y

include hz haz in
/-- A linear functional on the group algebra of the braid group that kills the two kink relations
descends to the BMW algebra. -/
theorem exists_linearMap_braidHom (φ : MonoidAlgebra R (BraidGroup n) →ₗ[R] R)
    (hkink : ∀ i x y,
      φ (x * (MonoidAlgebra.of R _ (BraidGroup.σ i) *
        hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i))) * y) =
      (↑p.a⁻¹ : R) *
        φ (x * hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) * y))
    (hhook : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j → ∀ x y,
      φ (x * (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) *
        MonoidAlgebra.of R _ (BraidGroup.σ j) *
        hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i))) * y) =
      (p.a : R) *
        φ (x * hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i)) * y)) :
    ∃ tr : BMWAlgebra p n →ₗ[R] R,
      ∀ β, tr (braidHom p n β) = φ (MonoidAlgebra.of R _ β) := by
  let N : Ideal (MonoidAlgebra R (BraidGroup n)) :=
    { carrier := {x | ∀ a b, φ (a * x * b) = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy a b => by simp [mul_add, add_mul, hx a b, hy a b]
      smul_mem' := fun c x hx a b => by simpa [mul_assoc] using hx (a * c) b }
  have : N.IsTwoSided := ⟨fun {a} b ha x y => by simpa [mul_assoc] using ha x (b * y)⟩
  let q := Ideal.Quotient.mkₐ R N
  let w : BraidGroup n →* (MonoidAlgebra R (BraidGroup n) ⧸ N)ˣ :=
    (Units.map (q : _ →* _)).comp (MonoidAlgebra.of R _).toHomUnits
  have hw : ∀ i, hookOf p.z (w (BraidGroup.σ i)) =
      q (hookOf p.z ((MonoidAlgebra.of R _).toHomUnits (BraidGroup.σ i))) :=
    fun i => (map_hookOf q _ _).symm
  obtain ⟨Φ, hΦ⟩ := exists_algHom_of_units hz haz (fun i => w (BraidGroup.σ i))
    (fun i j h => by rw [← map_mul, ← map_mul, BraidGroup.σ_comm h])
    (fun i j h => by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, BraidGroup.σ_braid h])
    (fun i => by
      rw [hw, show ((w (BraidGroup.σ i) : _ˣ) : _ ⧸ N) = q (MonoidAlgebra.of R _ (BraidGroup.σ i))
        from rfl, ← map_mul, ← map_smul]
      refine Ideal.Quotient.eq.2 fun a b => ?_
      rw [mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, map_smul, hkink, smul_eq_mul,
        sub_self])
    (fun i j h => by
      rw [hw, show ((w (BraidGroup.σ j) : _ˣ) : _ ⧸ N) = q (MonoidAlgebra.of R _ (BraidGroup.σ j))
        from rfl, ← map_mul, ← map_mul, ← map_smul]
      refine Ideal.Quotient.eq.2 fun a b => ?_
      rw [mul_sub, sub_mul, map_sub, mul_smul_comm, smul_mul_assoc, map_smul,
          hhook i j h, smul_eq_mul,
        sub_self])
  have hN : (N.restrictScalars R) ≤ LinearMap.ker φ := fun x hx => by simpa using hx 1 1
  refine ⟨(((N.restrictScalars R).liftQ φ hN).comp
    (Submodule.Quotient.restrictScalarsEquiv R N).symm.toLinearMap).comp Φ.toLinearMap,
    fun β => ?_⟩
  have hcomp : (Units.map (Φ : _ →* _)).comp (braidHom p n) = w :=
    BraidGroup.hom_ext fun i => Units.ext (by simpa using hΦ i)
  have : Φ (braidHom p n β) = q (MonoidAlgebra.of R _ β) := by
    simpa [w] using congrArg Units.val (DFunLike.congr_fun hcomp β)
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, this]
  rfl

end Canon.BMWAlgebra

namespace Canon.BMWParameters

theorem isUnit_rationalFunctions_delta : IsUnit rationalFunctions.δ := by
  refine (sub_ne_zero.2 fun h => ?_).isUnit
  rw [div_eq_one_iff_eq RatFunc.X_ne_zero] at h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_C, RatFunc.intDegree_X] at this
  omega

theorem isUnit_rationalFunctions_z : IsUnit rationalFunctions.z :=
  RatFunc.X_ne_zero.isUnit

theorem isUnit_rationalFunctions_a_mul_z_sub_one :
    IsUnit ((rationalFunctions.a : RatFunc (RatFunc ℚ)) * rationalFunctions.z - 1) := by
  refine (sub_ne_zero.2 fun h => ?_).isUnit
  have := congrArg RatFunc.intDegree h
  simp [rationalFunctions, RatFunc.intDegree_mul, RatFunc.X_ne_zero] at this

end Canon.BMWParameters
