/-
Systems of signs on the triangle restricted to the normal forms with one component added.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnGlue
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.BorderNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.GluedPotential
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.StaticComplement
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TriangleJoin

/-!
# Systems of signs along an added component

The joined normal forms are glued at the corners as the normal forms are, when the added component
is constant near the corners.  So a system of signs in dimension `d + 1` restricts, up to one sign
and signs of the three ends, to each system in dimension `d`.  If the added angle at the first
corner is odd, the parity of the middle corner enters.

## Main definitions

* `RefinedNotions.SignedNecks.joinSign`, `RefinedNotions.SignedNecks.angleSign`: the restrictions.
* `RefinedNotions.SignedNecks.paritySign`: the parity of the middle corner.

## Main results

* `RefinedNotions.SignedNecks.exists_joinedSign`: the signs of joined normal forms.
-/

open scoped ComplexConjugate
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy triangleSections triangleTargets triangleForms)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner incomingBorder
  outgoingBorder)
open Supplements.ContactIndependence (withAngle isGeneric_withAngle diagI_withAngle
  anglePotential isPotential_angle isModelFraming_liftBorder_angle angleSigns)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {p q r : ℝ} {a a' b b' c c' : Fin d → ℝ} {R R₁ : ℝ} {κ κ₀ : ℤ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {P : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {s₀ σ₀ σ₀' : SignFunction d} {t σ σ' : SignFunction (d + 1)}

/-- The orientation of the joined normal forms. -/
def joinSign (P : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (σ : SignFunction (d + 1)) :
    SignFunction d := fun S f => σ (joinPotential S P) (liftBorder (lastSplitting d) f)

/-- The orientation of the normal forms on the strip with the crossing of angle `p` added. -/
def angleSign (p : ℝ) (t : SignFunction (d + 1)) : SignFunction d := fun S f =>
  t (anglePotential p S) (liftBorder (lastSplitting d) f)

/-- The parity of an end with one angle added. -/
theorem endParity_withAngle (p : ℝ) (a : Fin d → ℝ) :
    endParity (withAngle p a) = endParity a + ((⌊p / Real.pi⌋ : ℤ) : ZMod 2) := by
  simp [endParity, withAngle, Fin.sum_univ_castSucc]

/-- The parity of the end `b`, if the angle `p` is odd. -/
def paritySign (p : ℝ) (b : Fin d → ℝ) : ℤˣ :=
  (-1) ^ (((⌊p / Real.pi⌋ : ℤ) : ZMod 2) * endParity b).val

/-- A parity that is added to the exponent of a sign. -/
theorem neg_one_pow_add_val (x y z : ZMod 2) {n : ℕ} (hn : (n : ZMod 2) = z) :
    ((-1 : ℤ) ^ ((x + y).val * n)) = (-1) ^ (x.val * n) * (-1) ^ (y * z).val := by
  subst hn
  have h : ∀ w : ZMod 2, ((-1 : ℤ) ^ (w.val * n)) = (-1) ^ (w * (n : ZMod 2)).val := fun w => by
    rw [← neg_one_pow_val_mul, ZMod.val_natCast, mul_comm, pow_mul, mul_comm _ (n % 2), pow_mul,
      ← neg_one_pow_eq_pow_mod_two]
  rw [h, h, neg_one_pow_val_add, add_mul]

/-- The parities of two ends. -/
theorem coe_paritySign_mul (p : ℝ) (b b' : Fin d → ℝ) :
    ((paritySign p b' : ℤ) * paritySign p b) =
      (-1) ^ (((⌊p / Real.pi⌋ : ℤ) : ZMod 2) * (endParity b' + endParity b)).val := by
  rw [mul_add, ← neg_one_pow_val_add]
  simp [paritySign]

/-- A static potential with a crossing added is static. -/
theorem isStatic_angle (h : IsStatic a b R S) :
    IsStatic (withAngle p a) (withAngle p b) R (anglePotential p S) := fun s t =>
  ⟨fun ht => by rw [anglePotential, (h s t).1 ht, diagI_withAngle],
    fun ht => by rw [anglePotential, (h s t).2 ht, diagI_withAngle]⟩

/-- Joined static potentials are static. -/
theorem isTriangleStaticPotential_join (h : IsTriangleStaticPotential a b c R S)
    (h' : IsTriangleStaticPotential (fun _ => p) (fun _ => q) (fun _ => r) R P) :
    IsTriangleStaticPotential (withAngle p a) (withAngle q b) (withAngle r c) R
      (joinPotential S P) :=
  ⟨h.1, fun s t => ⟨fun ht => by
      rw [joinPotential, (h.2 s t).1 ht, (h'.2 s t).1 ht, diagI_withAngle], fun ht => by
      rw [joinPotential, (h.2 s t).2.1 ht, (h'.2 s t).2.1 ht, diagI_withAngle], fun hs ht => by
      rw [cornerPotential_join, joinPotential, (h.2 s t).2.2 hs ht, (h'.2 s t).2.2 hs ht,
        diagI_withAngle]⟩⟩

/-- A lifted border read at the middle corner is lifted. -/
theorem liftBorder_cornerModelBorder {n m : ℕ} (e : FibreSplitting d n m) (f : StripBorder d)
    (T : ℝ) : liftBorder e (cornerModelBorder f T) = cornerModelBorder (liftBorder e f) T := by
  unfold cornerModelBorder
  refine liftBorder_transport e
    (o' := fun v => triangleStrip.indicator fun p =>
      (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
        scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI m)
          (v (stripPointAtCorner T p)))
    (b' := fun ξ q => ξ (cornerPoint (q.1, q.2 - 2 * T))) (fun u => funext fun y => ?_)
    (fun _ => rfl) f
  show e.inl (triangleStrip.indicator _ y) = _
  by_cases hy : y ∈ triangleStrip
  · rw [indicator_of_mem hy, indicator_of_mem hy, map_smul, scaleBy_mulI_apply, inl_smul,
      scaleBy_mulI_apply]
    rfl
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, map_zero]

section Laws

variable (hp : IsGeneric fun _ : Fin 1 => p) (hq : IsGeneric fun _ : Fin 1 => q)
  (hr : IsGeneric fun _ : Fin 1 => r)
  (hP : IsTrianglePotential (fun _ => p) (fun _ => q) (fun _ => r) P)
  (hR : IsTriangleStaticPotential (fun _ => p) (fun _ => q) (fun _ => r) R₁ P)
  (hb : BijOn (triangleModelOperator P) (triangleSections 1) (triangleTargets 1))
include hP hR hb

include hp in
/-- **Gluing joined normal forms at the first corner.** -/
theorem isIncomingSign_join (h₀ : IsIncomingSign a' a b c s₀ σ₀ σ₀' κ₀)
    (h : IsIncomingSign (withAngle p a') (withAngle p a) (withAngle q b) (withAngle r c) t σ σ' κ) :
    IsIncomingSign a' a b c (angleSign p t) (joinSign P σ) (joinSign P σ') κ := by
  intro R S' S f' f hS' hR' hS hRS hf' hf
  obtain ⟨T, hT⟩ := h₀ R S' S f' f hS' hR' hS hRS hf' hf
  obtain ⟨T', hT'⟩ := h (max R R₁) (anglePotential p S') (joinPotential S P)
    (liftBorder (lastSplitting d) f') (liftBorder (lastSplitting d) f) (isPotential_angle hS')
    (isStatic_angle (hR'.mono (le_max_left _ _))) (isTrianglePotential_join hS hP)
    (isTriangleStaticPotential_join (hRS.mono (le_max_left _ _)) (hR.mono (le_max_right _ _)))
    (isModelFraming_liftBorder_angle hp hf') (isTriangleFraming_join hb hf)
  refine ⟨max (max T T') R₁, fun x hx => ⟨(hT x (by
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hx))).1, ?_⟩⟩
  have e := (hT' x ((le_max_right _ _).trans ((le_max_left _ _).trans hx))).2
  have hx₁ : R₁ ≤ x := (le_max_right _ _).trans hx
  have e₁ : incomingField (anglePotential p S') (joinPotential S P) x =
      joinPotential (incomingField S' S x) P := funext fun y => by
    simp only [incomingField, joinPotential, anglePotential]
    split_ifs with hy
    · rw [show P y = _ from (hR.2 y.1 y.2).1 (by linarith)]
    · rfl
  have e₂ : liftBorder (lastSplitting d) ((incomingBorder f' x).append f) =
      (incomingBorder (liftBorder (lastSplitting d) f') x).append
        (liftBorder (lastSplitting d) f) := by
    rw [liftBorder_append, incomingBorder, incomingBorder, liftBorder_transport
      (o' := fun u y => Real.smoothTransition (-y.2) • u (y.1, y.2 + 2 * x))
      (b' := stripShift (2 * x)) _ (fun u => funext fun y => (lastSplitting d).inl.map_smul _ _)
      fun _ => rfl]
  rw [e₁, ← e₂] at e
  exact e

include hr in
/-- **Gluing joined normal forms at the last corner.** -/
theorem isOutgoingSign_join (h₀ : IsOutgoingSign a b c c' σ₀ s₀ σ₀' κ₀)
    (h : IsOutgoingSign (withAngle p a) (withAngle q b) (withAngle r c) (withAngle r c') σ t σ' κ) :
    IsOutgoingSign a b c c' (joinSign P σ) (angleSign r t) (joinSign P σ') κ := by
  intro R S S' f f' hS hRS hS' hR' hf hf'
  obtain ⟨T, hT⟩ := h₀ R S S' f f' hS hRS hS' hR' hf hf'
  obtain ⟨T', hT'⟩ := h (max R R₁) (joinPotential S P) (anglePotential r S')
    (liftBorder (lastSplitting d) f) (liftBorder (lastSplitting d) f')
    (isTrianglePotential_join hS hP)
    (isTriangleStaticPotential_join (hRS.mono (le_max_left _ _)) (hR.mono (le_max_right _ _)))
    (isPotential_angle hS') (isStatic_angle (hR'.mono (le_max_left _ _)))
    (isTriangleFraming_join hb hf) (isModelFraming_liftBorder_angle hr hf')
  refine ⟨max (max T T') R₁, fun x hx => ⟨(hT x
    ((le_max_left _ _).trans ((le_max_left _ _).trans hx))).1, ?_⟩⟩
  have e := (hT' x ((le_max_right _ _).trans ((le_max_left _ _).trans hx))).2
  have hx₁ : R₁ ≤ x := (le_max_right _ _).trans hx
  have e₁ : outgoingField (joinPotential S P) (anglePotential r S') x =
      joinPotential (outgoingField S S' x) P := funext fun y => by
    simp only [outgoingField, joinPotential, anglePotential]
    split_ifs with hy
    · rw [show P y = _ from (hR.2 y.1 y.2).2.1 (by linarith)]
    · rfl
  have e₂ : liftBorder (lastSplitting d) (f.append (outgoingBorder f' x)) =
      (liftBorder (lastSplitting d) f).append
        (outgoingBorder (liftBorder (lastSplitting d) f') x) := by
    rw [liftBorder_append, outgoingBorder, outgoingBorder, liftBorder_transport
      (o' := fun u y => Real.smoothTransition y.2 • u (y.1, y.2 - 2 * x))
      (b' := stripShift (-(2 * x))) _ (fun u => funext fun y => (lastSplitting d).inl.map_smul _ _)
      fun _ => rfl]
  rw [e₁, ← e₂] at e
  exact e

include hq in
/-- **Gluing joined normal forms at the middle corner.** -/
theorem isCornerSign_join (hb₀ : IsGeneric b) (hb₀' : IsGeneric b')
    (ha : IsGeneric (withAngle p a)) (hb' : IsGeneric (withAngle q b'))
    (hc : IsGeneric (withAngle r c))
    (hσ' : IsTriangleModelSign (withAngle p a) (withAngle q b') (withAngle r c) σ')
    (h₀ : IsCornerSign b' b a c s₀ σ₀ σ₀' κ₀)
    (h : IsCornerSign (withAngle q b') (withAngle q b) (withAngle p a) (withAngle r c) t σ σ' κ) :
    IsCornerSign b' b a c (angleSign q t) (joinSign P σ) (joinSign P σ')
      (κ * (paritySign p b' * paritySign p b)) := by
  intro R S S' f f' hS hRS hS' hR' hf hf'
  obtain ⟨T, hT⟩ := h₀ R S S' f f' hS hRS hS' hR' hf hf'
  obtain ⟨T', hT'⟩ := h (max R R₁) (joinPotential S P) (anglePotential q S')
    (liftBorder (lastSplitting d) f) (liftBorder (lastSplitting d) f')
    (isTrianglePotential_join hS hP)
    (isTriangleStaticPotential_join (hRS.mono (le_max_left _ _)) (hR.mono (le_max_right _ _)))
    (isPotential_angle hS') (isStatic_angle (hR'.mono (le_max_left _ _)))
    (isTriangleFraming_join hb hf) (isModelFraming_liftBorder_angle hq hf')
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_cornerGlueField hS hRS hS' hR'
  refine ⟨max (max T T') (max L (R₁ + 1)), fun x hx => ?_⟩
  have hF := (hT x ((le_max_left _ _).trans ((le_max_left _ _).trans hx))).1
  refine ⟨hF, ?_⟩
  have e := (hT' x ((le_max_right _ _).trans ((le_max_left _ _).trans hx))).2
  have hx₁ : R₁ + 1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxL := isTrianglePotential_join (hL x ((le_max_left _ _).trans
    ((le_max_right _ _).trans hx))) hP
  have hR1 : 1 ≤ R₁ := hR.1
  have e₁ : EqOn (cornerGlueField (joinPotential S P) (anglePotential q S') x)
      (joinPotential (cornerGlueField S S' x) P) triangleStrip := fun y hy => by
    simp only [cornerGlueField, joinPotential, anglePotential]
    split_ifs with hlt
    · obtain ⟨hy', hs⟩ := cornerPoint_of_lt_neg_one hy
        (show (cornerCoordinate y).2 < -1 by linarith)
      have hk : conj (cornerDerivative (cornerCoordinate y)) ≠ 0 := by
        simpa using cornerDerivative_ne_zero (show (cornerCoordinate y).2 < 0 by linarith)
      have hP' := (hR.2 (cornerCoordinate y).1 (cornerCoordinate y).2).2.2 hs.1 (by linarith)
      rw [cornerPotential, Prod.mk.eta, hy'] at hP'
      rw [scaleBy_comp_blockMap, ← hP']
      congr 1
      ext v : 1
      simp only [ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, smul_smul, inv_mul_cancel₀ hk,
        one_smul]
    · rfl
  have e₂ : liftBorder (lastSplitting d) ((cornerModelBorder f' x).append f) =
      (cornerModelBorder (liftBorder (lastSplitting d) f') x).append
        (liftBorder (lastSplitting d) f) := by
    rw [liftBorder_append, liftBorder_cornerModelBorder]
  rw [← e₂, hσ'.congr ha hb' hc hxL e₁ (isTriangleFraming_join hb hF), endParity_withAngle] at e
  have e₃ : joinSign P σ' (cornerGlueField S S' x) ((cornerModelBorder f' x).append f) =
      κ * ((-1) ^ (f'.m * (f.m + f.n)) *
        ((-1) ^ ((endParity a + ((⌊p / Real.pi⌋ : ℤ) : ZMod 2)).val * (f'.m + f'.n)) *
          (angleSign q t S' f' * joinSign P σ S f))) := e
  rw [e₃, neg_one_pow_add_val _ _ _ (stripParity_eq hb₀' hb₀ hS' hf'), coe_paritySign_mul]
  ring

end Laws

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {s' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)}
  {sgn' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)}

/-- **The signs of joined normal forms.**  Joined to a component with a bijective normal form, the
orientations of a system in dimension `d + 1` are those of a system in dimension `d` up to one sign,
the signs of the three ends by which the systems on the strip differ, and the parity of the middle
end if the added angle at the first corner is odd. -/
theorem exists_joinedSign (hs : IsSignSystem s) (h : IsTriangleSignSystem s sgn)
    (h' : IsTriangleSignSystem s' sgn') {μ₁ μ₂ μ₃ : (Fin d → ℝ) → ℤˣ}
    (h₁ : IsSystemSign s (angleSigns p s') μ₁) (h₂ : IsSystemSign s (angleSigns q s') μ₂)
    (h₃ : IsSystemSign s (angleSigns r s') μ₃) (hp : IsGeneric fun _ : Fin 1 => p)
    (hq : IsGeneric fun _ : Fin 1 => q) (hr : IsGeneric fun _ : Fin 1 => r)
    (hP : IsTrianglePotential (fun _ => p) (fun _ => q) (fun _ => r) P)
    (hb : BijOn (triangleModelOperator P) (triangleSections 1) (triangleTargets 1)) :
    ∃ κ : ℤˣ, ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S f,
      IsTrianglePotential a b c S → IsTriangleFraming f S →
        sgn' (withAngle p a) (withAngle q b) (withAngle r c) (joinPotential S P)
          (liftBorder (lastSplitting d) f) =
            κ * μ₁ a * (μ₂ b * paritySign p b) * μ₃ c * sgn a b c S f := by
  obtain ⟨R, P₀, hP₀, hR, hseg⟩ := exists_static_segment hp hq hr hP hb
  have e₀ : (fun x => (1 - (0 : ℝ)) • P x + (0 : ℝ) • P₀ x) = P := funext fun x => by module
  have e₁ : (fun x => (1 - (1 : ℝ)) • P x + (1 : ℝ) • P₀ x) = P₀ := funext fun x => by module
  have hb₀ : BijOn (triangleModelOperator P₀) (triangleSections 1) (triangleTargets 1) := by
    have := hseg 1 (right_mem_Icc.2 zero_le_one)
    rwa [e₁] at this
  have hM : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → IsTriangleModelSign
      (withAngle p a) (withAngle q b) (withAngle r c)
        (sgn' (withAngle p a) (withAngle q b) (withAngle r c)) := fun a b c ha hb hc =>
    h'.isModelSign _ _ _ (isGeneric_withAngle hp ha) (isGeneric_withAngle hq hb)
      (isGeneric_withAngle hr hc)
  have h₂' : IsSystemSign s (fun b' b S f => ((paritySign p b' : ℤ) * paritySign p b) *
      angleSigns q s' b' b S f) fun b => μ₂ b * paritySign p b :=
    ⟨fun k b hb => by simp only [h₂.1 k b hb, paritySign, endParity_shiftEnd],
      fun b' b hb' hb S f hS hf => by
        beta_reduce
        rw [h₂.2 b' b hb' hb S f hS hf]
        push_cast
        ring⟩
  obtain ⟨κ, hκ⟩ := exists_triangleSystemSigns_of_laws hs h h₁ h₂' h₃
    (sgn' := fun a b c => joinSign P₀ (sgn' (withAngle p a) (withAngle q b) (withAngle r c)))
    (fun a b c ha hb hc => isTriangleModelSign_join hb₀ hP₀ (hM a b c ha hb hc))
    (fun a' a b c ha' ha hb hc => isIncomingSign_join hp hP₀ hR hb₀
      (h.incoming a' a b c ha' ha hb hc) (h'.incoming _ _ _ _ (isGeneric_withAngle hp ha')
        (isGeneric_withAngle hp ha) (isGeneric_withAngle hq hb) (isGeneric_withAngle hr hc)))
    (fun b' b a c hb' hb ha hc => by
      have h := isCornerSign_join hq hP₀ hR hb₀ hb hb' (isGeneric_withAngle hp ha)
        (isGeneric_withAngle hq hb') (isGeneric_withAngle hr hc) (hM a b' c ha hb' hc)
        (h.corner b' b a c hb' hb ha hc) (h'.corner _ _ _ _ (isGeneric_withAngle hq hb')
          (isGeneric_withAngle hq hb) (isGeneric_withAngle hp ha) (isGeneric_withAngle hr hc))
      have hu : ((paritySign p b' : ℤ) * paritySign p b) *
          (paritySign p b' * paritySign p b) = 1 := by
        rw [mul_mul_mul_comm, Int.units_coe_mul_self, Int.units_coe_mul_self, one_mul]
      have h := isCornerSign_strip h (η := (paritySign p b' : ℤ) * paritySign p b)
        (t' := fun S f => ((paritySign p b' : ℤ) * paritySign p b) * angleSigns q s' b' b S f)
        fun S f _ _ => by rw [← mul_assoc, hu, one_mul]; rfl
      rwa [one_mul, hu] at h)
    (fun a b c c' ha hb hc hc' => isOutgoingSign_join hr hP₀ hR hb₀
      (h.outgoing a b c c' ha hb hc hc') (h'.outgoing _ _ _ _ (isGeneric_withAngle hp ha)
        (isGeneric_withAngle hq hb) (isGeneric_withAngle hr hc) (isGeneric_withAngle hr hc')))
  refine ⟨κ, fun a b c ha hb hc S f hS hf => ?_⟩
  have key := (hM a b c ha hb hc).eq_of_framing (isGeneric_withAngle hp ha)
    (isGeneric_withAngle hq hb) (isGeneric_withAngle hr hc) (u := 0) (v := 1)
    (S := fun τ => joinPotential S fun x => (1 - τ) • P x + τ • P₀ x)
    (f := liftBorder (lastSplitting d) f) (fun τ hτ => ?_) ?_ fun τ hτ => ?_
  · rw [e₀, e₁] at key
    rw [← key]
    exact hκ a b c ha hb hc S f hS hf
  · rw [uIcc_of_le zero_le_one] at hτ
    exact isTrianglePotential_join hS (convex_isTrianglePotential _ _ _ hP hP₀
      (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ))
  · exact isTriangleSupContinuous_join (fun _ _ ε hε => Filter.Eventually.of_forall fun _ x _ => by
      rw [sub_self, smul_zero, norm_zero]; exact hε.le)
      (isTriangleSupContinuous_segment continuousOn_id hP hP₀)
  · rw [uIcc_of_le zero_le_one] at hτ
    exact isTriangleFraming_join (hseg τ hτ) hf

end RefinedNotions.SignedNecks

end
