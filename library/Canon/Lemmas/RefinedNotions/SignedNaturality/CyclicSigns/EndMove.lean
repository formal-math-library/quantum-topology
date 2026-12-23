/-
The sign by which a change of frame at the last corner changes the orientations on the triangle.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.LimitPaths
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerVector
import Canon.Lemmas.RefinedNotions.SignedNaturality.CyclicSigns.EndChange
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingEnds

/-!
# Moving the frame at the last corner

A change of frame on the strip that is one at early times and does not depend on the time at late
times carries a constant diagonal potential to a potential between two diagonal ends.  Moved far
into the last corner of the triangle it changes the orientation of each normal form by the sign of
that potential.

## Main definitions

* `RefinedNotions.SignedNaturality.IsEndMove`: such changes of frame.
* `RefinedNotions.SignedNaturality.lateField`: a field moved into the last corner.

## Main results

* `RefinedNotions.SignedNaturality.IsEndMove.exists_sign_eq`: the law of signs.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip)
open FarFloer.ContactIndependence.TriangleOrientation (outgoingBorder)
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {a b c c' : Fin d → ℝ}
  {E S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {R T ρ : ℝ}

/-- A change of frame on the strip from the diagonal end `c` to the diagonal end `c'`, constant in
time before `-R` and after `R`. -/
structure IsEndMove (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ) (c c' : Fin d → ℝ) : Prop extends
    IsRealChange E (fun _ => 1) m where
  early : ∀ p ∈ strip, p.2 < -R → E p = 1
  late : ∀ p ∈ strip, R < p.2 → E p = m p.1
  eq : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin m (Icc 0 1) s + diagI c * m s = m s * diagI c'

namespace IsEndMove

variable (hE : IsEndMove E m R c c')
include hE

/-- The end of the changed potentials. -/
theorem endLimit (hS : EndLimit S (fun _ => diagI c) 1) :
    EndLimit (gaugedPotential E S) (fun _ => diagI c') 1 :=
  endLimit_gaugedPotential hE.right hE.isUnit_right hS hE.eq

/-- The potential of the change. -/
theorem exists_static (hR : 0 ≤ R) : ∃ P, IsPotential c c' P ∧ IsStatic c c' (R + 1) P ∧
    EqOn (gaugedPotential E fun _ => diagI c) P strip := by
  have hlim := hE.endLimit (EndLimit.const (diagI c) 1)
  have h1 : ∀ p ∈ strip, p.2 < -R → gaugedPotential E (fun _ => diagI c) p = diagI c :=
    fun p hp h => gaugedPotential_eq_self (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds h)] with q using hE.early q) hp
  have h2 : ∀ p ∈ strip, R < p.2 → gaugedPotential E (fun _ => diagI c) p = diagI c' :=
    fun p hp h => by
      have e : E =ᶠ[𝓝[strip] p] fun q => m q.1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds h)] with q using hE.late q
      have e0 := hE.late p hp h
      have hd := fderivWithin_comp_fst hE.right.contDiffOn_limit hp
      have h0 : ((0 : ℝ), (1 : ℝ)).1 • derivWithin m (Icc 0 1) p.1 = 0 := by simp only; module
      rw [gaugedPotential_eq (hE.isUnit p hp) (hE.commute p hp), dbarField, e.fderivWithin_eq e0,
        (hd (1, 0)).trans (one_smul ℝ _), (hd (0, 1)).trans h0, mul_zero, add_zero, e0,
        Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hE.isUnit_right _ hp.1), hE.eq _ hp.1]
  classical
  set P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => if p.2 ≤ -(R + 1) then diagI c else
    if R + 1 ≤ p.2 then diagI c' else gaugedPotential E (fun _ => diagI c) p with hP
  have he : EqOn (gaugedPotential E fun _ => diagI c) P strip := fun p hp => by
    simp only [hP]
    split_ifs with h h'
    exacts [h1 p hp (by linarith), h2 p hp (by linarith), rfl]
  refine ⟨P, isPotential_of_endLimits ?_ ?_ (hlim.congr (T₀ := 0) fun p hp _ => (he hp).symm),
    fun s t => ⟨fun h => if_pos h, fun h => ?_⟩, he⟩
  · refine ContDiffOn.congr (f := gaugedPotential E fun _ => diagI c) ?_ fun p hp => (he hp).symm
    exact (hE.contDiffOn_inverse.mul ((contDiffOn_dbarField hE.contDiffOn).add
      (contDiffOn_const.mul hE.contDiffOn))).congr fun p hp =>
        gaugedPotential_eq (hE.isUnit p hp) (hE.commute p hp)
  · refine (EndLimit.const (diagI c) (-1)).congr (T₀ := R + 1) fun p hp h => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    exact if_pos (by linarith)
  · simp only [hP]
    rw [if_neg (by linarith), if_pos h]

end IsEndMove

/-- The field `E` moved on to the time `2 T`. -/
def lateField (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  E (p.1, p.2 - 2 * T)

/-- A border that is seen in a window does not see a change beyond it. -/
theorem changeBorder_eq_self {f : StripBorder d} (hf : IsTriangleFraming f S)
    (hw : IsTriangleWindowed f ρ) {G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ q ∈ triangleStrip, |q.2| < ρ → G q = 1 ∧ H q = 1) : changeBorder G H f = f := by
  have hψ := fun j => (hf.1 j).1
  have hv := hw.vector
  have hq := hw.equation
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have e1 : (fun j => fieldMul H (ψ j)) = ψ := funext fun j => funext fun p => by
    by_cases hp : p ∈ triangleStrip
    · rcases lt_or_ge (|p.2|) ρ with h' | h'
      · rw [fieldMul_apply, (h p hp h').2]
        rfl
      · rw [fieldMul_apply, show ψ j p = 0 from hv j p hp (Or.inl h'), map_zero]
    · rw [fieldMul_apply, show ψ j p = 0 from hψ j p hp, map_zero]
  have e2 : (fun u => Q (fieldMul G u)) = Q := funext fun u => funext fun i => by
    obtain ⟨p, ℓ, hp, h1, -, hl⟩ := hq i
    have hl' : ∀ v, Q v i = ℓ (v p) := congrFun hl
    rw [hl', hl', fieldMul_apply, (h p hp h1).1]
    rfl
  exact congrArg₂ (fun a b => (⟨m, n, a, b, M⟩ : StripBorder d)) e1 e2

namespace IsEndMove

variable (hE : IsEndMove E m R c c')
include hE

/-- Far in the last corner the change is one near the other corners. -/
theorem isTailChange (hR : 0 ≤ R) (hT : R + 1 ≤ T) : IsTailChange (lateField E T) m 1 0 := by
  have hm : ∀ {p : ℝ × ℝ}, p ∈ strip → (p.1, p.2 - 2 * T) ∈ strip := fun hp => ⟨hp.1, mem_univ _⟩
  exact
    { contDiffOn := hE.contDiffOn.comp
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun p hp => hm hp
      isUnit := fun p hp => hE.isUnit _ (hm hp)
      commute := fun p hp => hE.commute _ (hm hp)
      mem_realVectors := fun p hp => hE.mem_realVectors _ (hm hp)
      left := endLimit_translate hE.contDiffOn hE.left _
      right := endLimit_translate hE.contDiffOn hE.right _
      isUnit_left := hE.isUnit_left
      isUnit_right := hE.isUnit_right
      pos := one_pos
      near := fun p hp h => hE.early _ (hm hp) (by
        have := (le_abs_self p.2).trans (norm_snd_le p)
        simp only
        linarith)
      early := fun p hp h => hE.early _ (hm hp) (by simp only; linarith) }

/-- Far in the last corner the changed static potential is the glued one. -/
theorem eqOn_outgoingField {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hP : EqOn (gaugedPotential E fun _ => diagI c) P strip) {R₁ : ℝ}
    (hS : IsTriangleStaticPotential a b c R₁ S) (hR : R + 1 ≤ T) (hT : R₁ ≤ T) :
    EqOn (gaugedPotential (lateField E T) S) (outgoingField S P T) triangleStrip := fun p hp => by
  have hm : (p.1, p.2 - 2 * T) ∈ strip := ⟨hp.1.1, mem_univ _⟩
  rw [outgoingField]
  split_ifs with h
  · rw [← hP hm, gaugedPotential, gaugedPotential, gaugedLead, gaugedLead,
      show lateField E T = fun p => E (p.1, p.2 - 2 * T) from rfl, fderivWithin_translate,
      (hS.2 p.1 p.2).2.1 (by linarith)]
  · refine gaugedPotential_eq_self ?_ hp.1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_snd continuous_const).mem_nhds (not_le.1 h))] with q hq h'
    exact hE.early _ ⟨hq.1, mem_univ _⟩ (by simp only; linarith)

/-- The operator with the potential of the change is bijective. -/
theorem isModelFraming (hc : IsGeneric c) {P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hP : EqOn (gaugedPotential E fun _ => diagI c) P strip) : IsModelFraming (noBorder d) P := by
  have h := hE.toIsRealChange.isModelFraming hc hc (isPotential_diagI c) (S₀' := P)
    ⟨hE.contDiffOn, hE.commute, fun p hp => by
      rw [← hP hp, gaugedPotential_eq (hE.isUnit p hp) (hE.commute p hp), ← mul_assoc,
        Ring.mul_inverse_cancel _ (hE.isUnit p hp), one_mul]⟩ (isModelFraming_noBorder hc)
  rwa [eq_noBorder (b := changeBorder _ _ _) rfl rfl] at h

/-- **The sign of a change of frame at the last corner.**  A change far in the last corner
multiplies the orientation of a normal form by the sign of its potential. -/
theorem exists_sign_eq (hR : 0 ≤ R) {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hs : IsSignSystem s)
    (hsgn : IsTriangleSignSystem s sgn) (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') (hS : IsTrianglePotential a b c S) {f : StripBorder d}
    (hf : IsTriangleFraming f S) (hw : IsTriangleWindowed f ρ) :
    ∃ T₀, ∀ T ≥ T₀, IsTrianglePotential a b c' (gaugedPotential (lateField E T) S) ∧
      IsTriangleFraming f (gaugedPotential (lateField E T) S) ∧
      sgn a b c' (gaugedPotential (lateField E T) S) f =
        s c c' (gaugedPotential E fun _ => diagI c) (noBorder d) * sgn a b c S f := by
  obtain ⟨P, hP, hPR, hPE⟩ := hE.exists_static hR
  obtain ⟨r, hr, hnear⟩ := exists_isTriangleFraming_of_near ha hb hc hS hf
  obtain ⟨R₁, S₁, hS₁, hR₁, hn₁⟩ := hS.exists_static_near hr
  have hself : IsTriangleNear r S S := fun p _ => by simpa using hr.le
  have hn := hE.isModelFraming hc hPE
  obtain ⟨T₁, hT₁⟩ := hsgn.outgoing a b c c' ha hb hc hc' (max R₁ (R + 1)) _ _ f _ hS₁
    (hR₁.mono (le_max_left _ _)) hP (hPR.mono (le_max_right _ _)) (hnear a b c S₁ ha hb hc hS₁ hn₁)
    hn
  refine ⟨max T₁ (max R₁ (max (R + 1) ρ)), fun T hT => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  have hM := hE.isTailChange hR hT.2.2.1
  have hlim : ∀ {S'}, IsTrianglePotential a b c S' →
      EndLimit (gaugedPotential (lateField E T) S') (fun _ => diagI c') 1 := fun h =>
    endLimit_gaugedPotential hM.right hM.isUnit_right (endLimit_of_convergesAtEnd
      (h.contDiffOn.mono (endRegion_subset_triangleStrip 1)) contDiffOn_const h.right) hE.eq
  have hfr : ∀ {S'}, IsTrianglePotential a b c S' → IsTriangleNear r S' S →
      IsTriangleFraming f (gaugedPotential (lateField E T) S') := fun h hn => by
    have h' := hnear a b c _ ha hb hc h hn
    have := hM.isTriangleFraming h (hlim h) h'
    rwa [changeBorder_eq_self h' hw fun q hq hqT => ?_] at this
    have e : lateField E T q = 1 := hE.early _ ⟨hq.1.1, mem_univ _⟩ (by
      have := le_abs_self q.2
      simp only
      linarith)
    exact ⟨e, by rw [e, Ring.inverse_one]⟩
  have hpot := fun {S'} (h : IsTrianglePotential a b c S') => hM.isTrianglePotential h (hlim h)
  have hsg := hsgn.isModelSign a b c' ha hb hc'
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  let γ (t : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    (1 - t) • gaugedPotential (lateField E T) S p + t • gaugedPotential (lateField E T) S₁ p
  have e1 : sgn a b c' (γ 1) f = sgn a b c' (γ 0) f := by
    refine hsg.eq_of_framing ha hb hc' (S := γ) (u := 0) (v := 1) (f := f) ?_
      (isTriangleSupContinuous_segment continuousOn_id (hpot hS) (hpot hS₁)) ?_ <;> rw [hI]
    · exact fun t ht => convex_isTrianglePotential _ _ _ (hpot hS) (hpot hS₁) (sub_nonneg.2 ht.2)
        ht.1 (sub_add_cancel 1 t)
    · intro t ht
      convert hfr (convex_isTrianglePotential _ _ _ hS hS₁ (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel 1 t)) (hself.segment hn₁ ht) using 1
      funext p
      simp only [γ, gaugedPotential, Pi.add_apply, Pi.smul_apply, add_mul, smul_mul_field, mul_add,
        mul_smul_field]
      module
  have e2 := (hT₁ T hT.1).2
  rw [show f.append (outgoingBorder (noBorder d) T) = f from append_of_empty_right rfl rfl f,
    show (noBorder d).m = 0 from rfl, show (noBorder d).n = 0 from rfl, add_zero, mul_zero,
    pow_zero, one_mul, one_mul, mul_comm] at e2
  have e3 := hsg.congr ha hb hc' (hpot hS₁)
    (hE.eqOn_outgoingField hPE hR₁ hT.2.2.1 hT.2.1).symm (hfr hS₁ hn₁)
  have e4 := (hs.isModelSign c c' hc hc').congr hc hc' hP hPE hn
  have e5 := sign_eq_of_isTriangleNear ha hb hc (hsgn.isModelSign a b c ha hb hc)
    (fun _ h h' => hnear _ _ _ _ ha hb hc h h') hS hS₁ hself hn₁
  have g0 : γ 0 = gaugedPotential (lateField E T) S := funext fun p => by simp only [γ]; module
  have g1 : γ 1 = gaugedPotential (lateField E T) S₁ := funext fun p => by simp only [γ]; module
  exact ⟨hpot hS, hfr hS hself, by rw [← g0, ← e1, g1, ← e3, e2, e4, e5]⟩

end IsEndMove

end RefinedNotions.SignedNaturality

end
