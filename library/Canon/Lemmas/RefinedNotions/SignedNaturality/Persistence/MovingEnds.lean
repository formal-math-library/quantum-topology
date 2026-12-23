/-
Signs of normal forms on the strip and on the triangle when the ends move.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.GluedPotential
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.StaticNear
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.NearModels

/-!
# Normal forms with moving ends

Let the ends of a normal form move a little, together with the potential.  A framing stays one, and
its sign in a system of signs changes by one factor for each end.  The factor is the sign of the
empty border for the diagonal potential between the old end and the new one, so it is read from the
system on the strip and depends on the two ends alone.

## Main definitions

* `RefinedNotions.endSign`: the factor of an end.
* `RefinedNotions.IsSteady`: systems of signs in which near ends have the factor one.

## Main results

* `RefinedNotions.exists_endSign_eq`: near ends have factors that are signs.
* `RefinedNotions.exists_sign_eq_of_moved_strip`: moved ends on the strip.
* `RefinedNotions.exists_sign_eq_of_moved_triangle`: moved ends on the triangle.
* `RefinedNotions.IsSteady.exists_sign_eq_strip`, `RefinedNotions.IsSteady.exists_sign_eq_triangle`: in a
  steady system near normal forms have one sign.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate)
open FarFloer.ContactIndependence.TriangleOrientation (incomingBorder outgoingBorder
  stripPointAtCorner)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

section Borders

variable {U T : Type*}

/-- Borders with the same vectors, functions and matrix are equal. -/
theorem border_eq_of_cast {m n m' n' : ℕ} (hm : m' = m) (hn : n' = n) {ψ : Fin m → T}
    {ψ' : Fin m' → T} {Q : U → Fin n → ℝ} {Q' : U → Fin n' → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {M' : Matrix (Fin n') (Fin m') ℝ} (h₁ : ∀ j, ψ' j = ψ (Fin.cast hm j))
    (h₂ : ∀ u i, Q' u i = Q u (Fin.cast hn i))
    (h₃ : ∀ i j, M' i j = M (Fin.cast hn i) (Fin.cast hm j)) :
    (⟨m', n', ψ', Q', M'⟩ : Border U T) = ⟨m, n, ψ, Q, M⟩ := by
  subst hm hn
  obtain rfl : ψ' = ψ := funext h₁
  obtain rfl : Q' = Q := funext fun u => funext (h₂ u)
  obtain rfl : M' = M := Matrix.ext h₃
  rfl

/-- An empty border in front of a border. -/
theorem append_of_empty_left {e : Border U T} (hm : e.m = 0) (hn : e.n = 0) (f : Border U T) :
    e.append f = f := by
  obtain ⟨m', n', ψ', Q', M'⟩ := e
  obtain rfl : m' = 0 := hm
  obtain rfl : n' = 0 := hn
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have hm (j : Fin (0 + m)) : ∃ k : Fin m, j = Fin.natAdd 0 k :=
    ⟨Fin.cast (zero_add m) j, by ext; simp⟩
  have hn (i : Fin (0 + n)) : ∃ k : Fin n, i = Fin.natAdd 0 k :=
    ⟨Fin.cast (zero_add n) i, by ext; simp⟩
  refine border_eq_of_cast (zero_add m) (zero_add n) (fun j => ?_) (fun u i => ?_) fun i j => ?_
  · obtain ⟨j, rfl⟩ := hm j
    rw [Fin.append_right]
    congr 1
    ext; simp
  · obtain ⟨i, rfl⟩ := hn i
    rw [Fin.append_right]
    congr 1
    ext; simp
  · obtain ⟨i, rfl⟩ := hn i
    obtain ⟨j, rfl⟩ := hm j
    rw [Matrix.of_apply, Fin.addCases_right, Fin.addCases_right]
    congr 1 <;> ext <;> simp

/-- An empty border after a border. -/
theorem append_of_empty_right {e : Border U T} (hm : e.m = 0) (hn : e.n = 0) (f : Border U T) :
    f.append e = f := by
  obtain ⟨m', n', ψ', Q', M'⟩ := e
  obtain rfl : m' = 0 := hm
  obtain rfl : n' = 0 := hn
  obtain ⟨m, n, ψ, Q, M⟩ := f
  refine border_eq_of_cast (add_zero m) (add_zero n)
    (fun j => Fin.append_left _ _ (Fin.cast (add_zero m) j))
    (fun u i => Fin.append_left _ _ (Fin.cast (add_zero n) i)) fun i j => ?_
  obtain ⟨i, rfl⟩ : ∃ k : Fin n, i = Fin.castAdd 0 k := ⟨Fin.cast (add_zero n) i, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ k : Fin m, j = Fin.castAdd 0 k := ⟨Fin.cast (add_zero m) j, rfl⟩
  rw [Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]
  rfl

end Borders

variable {d : ℕ} {a b c a₀ b₀ c₀ : Fin d → ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- The sign of the empty border for the diagonal potential from the end `a'` to the end `a`. -/
def endSign (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d) (a' a : Fin d → ℝ) : ℤ :=
  s a' a (stdPotential a' a) (noBorder d)

/-- The constant potentials are as near as their ends. -/
theorem norm_diagI_sub_le (a b : Fin d → ℝ) : ‖diagI a - diagI b‖ ≤ dist a b :=
  ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun v => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have h : (diagI a - diagI b) v k = ((a k - b k : ℝ) : ℂ) * (Complex.I * v k) := by
      simp [diagI, FloerAnalysis.CR.diagTerm_apply]
      ring
    rw [h, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul (dist_le_pi_dist a b k) (norm_le_pi_norm v k) (norm_nonneg _) dist_nonneg

/-- The diagonal potential between two ends near a third is near its constant potential. -/
theorem norm_stdPotential_sub_le {r : ℝ} (ha : dist a a₀ ≤ r) (hb : dist b a₀ ≤ r) (p : ℝ × ℝ) :
    ‖stdPotential a b p - diagI a₀‖ ≤ r := by
  have := convex_closedBall (diagI a₀) r
    (mem_closedBall_iff_norm.2 ((norm_diagI_sub_le a a₀).trans ha))
    (mem_closedBall_iff_norm.2 ((norm_diagI_sub_le b a₀).trans hb))
    (sub_nonneg.2 (Real.smoothTransition.le_one p.2)) (Real.smoothTransition.nonneg p.2)
    (sub_add_cancel 1 _)
  exact mem_closedBall_iff_norm.1 this

/-- The empty border frames the diagonal potentials between near ends. -/
theorem exists_isModelFraming_stdPotential (ha : IsGeneric a₀) :
    ∃ r > 0, ∀ a b : Fin d → ℝ, IsGeneric a → IsGeneric b → dist a a₀ ≤ r → dist b a₀ ≤ r →
      IsModelFraming (noBorder d) (stdPotential a b) := by
  obtain ⟨r, hr, h⟩ := exists_isModelFraming_of_near ha ha (isPotential_diagI a₀)
    (isModelFraming_noBorder ha)
  exact ⟨r, hr, fun a b ha' hb' hra hrb => h a b _ ha' hb' (isPotential_stdPotential a b).1
    fun p _ => norm_stdPotential_sub_le hra hrb p⟩

/-! ### The strip -/

section Strip

variable {R r : ℝ} {S S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- **A static potential on the strip near a given one.** -/
theorem exists_static_isStripNear (hS : IsPotential a b S) {ε : ℝ} (hε : 0 < ε) :
    ∃ R S₁, IsPotential a b S₁ ∧ IsStatic a b R S₁ ∧ IsStripNear ε S₁ S := by
  have hdiff {σ : ℤˣ} {l : Fin d → ℝ} (h : ConvergesAtEnd S (fun _ => diagI l) σ) :
      EndLimit (fun p => S p - diagI l) (fun _ => 0) σ :=
    ((endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left) contDiffOn_const
      h).comp_contDiff (Φ := fun z => z - diagI l) (contDiff_id.sub contDiff_const)).congr_limit
        fun _ _ => by simp
  obtain ⟨L₁, hL₁⟩ := exists_forall_norm_le_of_endLimit (hdiff hS.left) hε
  obtain ⟨L₂, hL₂⟩ := exists_forall_norm_le_of_endLimit (hdiff hS.right) hε
  set r := max (|L₁|) (|L₂|)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (le_max_left _ _)
  let φ₁ (p : ℝ × ℝ) : ℝ := Real.smoothTransition (-p.2 - r)
  let φ₂ (p : ℝ × ℝ) : ℝ := Real.smoothTransition (p.2 - r)
  have hφ₁ : ContDiff ℝ ∞ φ₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const)
  have hφ₂ : ContDiff ℝ ∞ φ₂ :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)
  let S₁ (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    S p - φ₁ p • (S p - diagI a) - φ₂ p • (S p - diagI b)
  have hst : IsStatic a b (r + 1) S₁ := fun s t => by
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · simp only [S₁, φ₁, φ₂, Real.smoothTransition.one_of_one_le (show 1 ≤ -t - r by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - r ≤ 0 by linarith)]
      module
    · simp only [S₁, φ₁, φ₂, Real.smoothTransition.one_of_one_le (show 1 ≤ t - r by linarith),
        Real.smoothTransition.zero_of_nonpos (show -t - r ≤ 0 by linarith)]
      module
  refine ⟨r + 1, S₁, isPotential_of_endLimits ?_ ?_ ?_, hst, fun p hp => ?_⟩
  · exact (hS.contDiffOn.sub (hφ₁.contDiffOn.smul (hS.contDiffOn.sub contDiffOn_const))).sub
      (hφ₂.contDiffOn.smul (hS.contDiffOn.sub contDiffOn_const))
  · exact (EndLimit.const (diagI a) (-1)).congr (T₀ := r + 1) fun p _ ht =>
      (hst p.1 p.2).1 (by simp at ht; linarith)
  · exact (EndLimit.const (diagI b) 1).congr (T₀ := r + 1) fun p _ ht =>
      (hst p.1 p.2).2 (by simpa using ht)
  · rcases le_or_gt p.2 0 with h0 | h0
    · have e : S₁ p - S p = -(φ₁ p • (S p - diagI a)) := by
        simp only [S₁, φ₂, Real.smoothTransition.zero_of_nonpos (show p.2 - r ≤ 0 by linarith)]
        module
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      rcases le_or_gt r (-p.2) with h | h
      · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
          (hL₁ p hp (by simpa using (le_abs_self L₁).trans ((le_max_left _ _).trans h)))
      · simp [Real.smoothTransition.zero_of_nonpos (show -p.2 - r ≤ 0 by linarith), hε.le]
    · have e : S₁ p - S p = -(φ₂ p • (S p - diagI b)) := by
        simp only [S₁, φ₁, Real.smoothTransition.zero_of_nonpos (show -p.2 - r ≤ 0 by linarith)]
        module
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      rcases le_or_gt r p.2 with h | h
      · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
          (hL₂ p hp (by simpa using (le_abs_self L₂).trans ((le_max_right _ _).trans h)))
      · simp [Real.smoothTransition.zero_of_nonpos (show p.2 - r ≤ 0 by linarith), hε.le]

/-- A border moved there and back. -/
theorem transport_stripShift_stripShift (f : StripBorder d) (T : ℝ) :
    (f.transport (stripShift T) (stripShift (-T))).transport (stripShift (-T)) (stripShift T) =
      f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  show (⟨m, n, fun j q => ψ j (q.1, q.2 - -T - T), fun u => Q fun q => u (q.1, q.2 - -T - T), M⟩ :
    StripBorder d) = _
  simp

/-- **A moved first end on the strip.**  Near a static potential there is one with the moved end,
whose sign changes by the factor. -/
theorem exists_moved_first (hs : IsSignSystem s) (ha : IsGeneric a) (ha₀ : IsGeneric a₀)
    (hb₀ : IsGeneric b₀) (hn : IsModelFraming (noBorder d) (stdPotential a a₀))
    (hr : dist a a₀ ≤ r) (hS : IsPotential a₀ b₀ S) (hR : IsStatic a₀ b₀ R S)
    (hf : IsModelFraming f S) :
    ∃ R' S', IsPotential a b₀ S' ∧ IsStatic a b₀ R' S' ∧ IsStripNear r S' S ∧
      s a b₀ S' f = endSign s a a₀ * s a₀ b₀ S f := by
  have h1 := isPotential_stdPotential a a₀
  have hR' := h1.2.mono (le_max_right R 1)
  replace hR := hR.mono (le_max_left R 1)
  set R₁ := max R 1
  have h0 : 0 ≤ R₁ := zero_le_one.trans (le_max_right _ _)
  obtain ⟨T₀, hT₀⟩ := hs.glue a a₀ b₀ ha ha₀ hb₀ R₁ _ _ _ f h1.1 hR' hS hR hn hf
  obtain ⟨T, hT', hT⟩ : ∃ T, T₀ ≤ T ∧ R₁ + 1 ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨h2, h3⟩ := hT₀ T hT'
  have hP := h1.1.glue hR' hS hR (by rw [abs_of_nonneg h0]; linarith)
  have hb : gluedBorder (noBorder d) f T = f.transport (stripShift T) (stripShift (-T)) :=
    append_of_empty_left rfl rfl _
  have ht := hs.translate a b₀ ha hb₀ _ _ (-T) hP h2
  refine ⟨_, _, hP.translate (-T),
    (hR'.glue hR (by rw [abs_of_nonneg h0]; linarith)).translate (-T), fun p hp => ?_, ?_⟩
  · simp only [glueField]
    split_ifs with h
    · rw [(hR p.1 p.2).1 (by linarith)]
      exact norm_stdPotential_sub_le hr (by simpa using dist_nonneg.trans hr) _
    · simpa using dist_nonneg.trans hr
  · rw [hb, neg_neg, transport_stripShift_stripShift] at ht
    rw [ht, ← hb, h3, show (noBorder d).m = 0 from rfl, zero_mul, pow_zero, one_mul, endSign]

/-- **A moved second end on the strip.** -/
theorem exists_moved_second (hs : IsSignSystem s) (ha₀ : IsGeneric a₀) (hb₀ : IsGeneric b₀)
    (hb : IsGeneric b) (hn : IsModelFraming (noBorder d) (stdPotential b₀ b))
    (hr : dist b b₀ ≤ r) (hS : IsPotential a₀ b₀ S) (hR : IsStatic a₀ b₀ R S)
    (hf : IsModelFraming f S) :
    ∃ S', IsPotential a₀ b S' ∧ IsStripNear r S' S ∧
      s a₀ b S' f = endSign s b₀ b * s a₀ b₀ S f := by
  have h1 := isPotential_stdPotential b₀ b
  have hR' := h1.2.mono (le_max_right R 1)
  replace hR := hR.mono (le_max_left R 1)
  set R₁ := max R 1
  have h0 : 0 ≤ R₁ := zero_le_one.trans (le_max_right _ _)
  obtain ⟨T₀, hT₀⟩ := hs.glue a₀ b₀ b ha₀ hb₀ hb R₁ _ _ f _ hS hR h1.1 hR' hf hn
  obtain ⟨T, hT', hT⟩ : ∃ T, T₀ ≤ T ∧ R₁ + 1 ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨h2, h3⟩ := hT₀ T hT'
  have hP := hS.glue hR h1.1 hR' (by rw [abs_of_nonneg h0]; linarith)
  have hb' : gluedBorder f (noBorder d) T = f.transport (stripShift (-T)) (stripShift T) :=
    append_of_empty_right rfl rfl _
  have ht := hs.translate a₀ b ha₀ hb _ _ T hP h2
  refine ⟨_, hP.translate T, fun p hp => ?_, ?_⟩
  · simp only [glueField]
    split_ifs with h
    · simpa using dist_nonneg.trans hr
    · rw [(hR p.1 p.2).2 (by linarith)]
      exact norm_stdPotential_sub_le (by simpa using dist_nonneg.trans hr) hr _
  · have e := transport_stripShift_stripShift f (-T)
    rw [neg_neg] at e
    rw [hb', e] at ht
    rw [ht, ← hb', h3, show (noBorder d).m = 0 from rfl, show (noBorder d).n = 0 from rfl, add_zero,
      mul_zero, pow_zero, one_mul, endSign, mul_comm]

/-- Moved ends on the strip, with the factor of the second end seen from the old one. -/
theorem exists_sign_eq_of_moved (hs : IsSignSystem s) (ha₀ : IsGeneric a₀) (hb₀ : IsGeneric b₀)
    (hS₀ : IsPotential a₀ b₀ S₀) (hf : IsModelFraming f S₀) :
    ∃ r > 0, ∀ (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → dist a a₀ ≤ r → dist b b₀ ≤ r → IsPotential a b S → IsStripNear r S S₀ →
        IsModelFraming f S ∧ s a b S f = endSign s a a₀ * (endSign s b₀ b * s a₀ b₀ S₀ f) := by
  obtain ⟨r, hr, hnear⟩ := exists_isModelFraming_of_near ha₀ hb₀ hS₀ hf
  obtain ⟨ra, hra, hea⟩ := exists_isModelFraming_stdPotential ha₀
  obtain ⟨rb, hrb, heb⟩ := exists_isModelFraming_stdPotential hb₀
  obtain ⟨R, S₁, hS₁, hR₁, hn₁⟩ := exists_static_isStripNear hS₀ (show 0 < r / 3 by positivity)
  have h₁ := hnear _ _ _ ha₀ hb₀ hS₁ (hn₁.mono (by linarith))
  refine ⟨min (r / 3) (min ra rb), by positivity, fun a b S ha hb hda hdb hS hn => ?_⟩
  simp only [le_min_iff] at hda hdb
  replace hn := hn.mono ((min_le_left _ _).trans (show r / 3 ≤ r by linarith))
  refine ⟨hnear _ _ _ ha hb hS hn, ?_⟩
  obtain ⟨R₂, S₂, hS₂, hR₂, hn₂, e₂⟩ := exists_moved_first hs ha ha₀ hb₀
    (hea _ _ ha ha₀ hda.2.1 (by simpa using hra.le)) hda.1 hS₁ hR₁ h₁
  have hn₂' := hn₂.trans hn₁
  obtain ⟨S₃, hS₃, hn₃, e₃⟩ := exists_moved_second hs ha hb₀ hb
    (heb _ _ hb₀ hb (by simpa using hrb.le) hdb.2.2) hdb.1 hS₂ hR₂
    (hnear _ _ _ ha hb₀ hS₂ (hn₂'.mono (by linarith)))
  rw [sign_eq_of_isStripNear ha hb (hs.isModelSign a b ha hb) (fun _ => hnear _ _ _ ha hb) hS₃ hS
    ((hn₃.trans hn₂').mono (by linarith)) hn, e₃, e₂,
    sign_eq_of_isStripNear ha₀ hb₀ (hs.isModelSign a₀ b₀ ha₀ hb₀) (fun _ => hnear _ _ _ ha₀ hb₀) hS₀
      hS₁ (fun p _ => by simpa using hr.le) (hn₁.mono (by linarith))]
  ring

/-- **The factors of near ends** are signs and do not depend on the direction. -/
theorem exists_endSign_eq (hs : IsSignSystem s) (ha₀ : IsGeneric a₀) :
    ∃ r > 0, ∀ a : Fin d → ℝ, IsGeneric a → dist a a₀ ≤ r →
      (endSign s a a₀ = 1 ∨ endSign s a a₀ = -1) ∧ endSign s a₀ a = endSign s a a₀ := by
  obtain ⟨r, hr, h⟩ := exists_sign_eq_of_moved hs ha₀ ha₀ (isPotential_diagI a₀)
    (isModelFraming_noBorder ha₀)
  obtain ⟨r', hr', h'⟩ := exists_isModelFraming_stdPotential ha₀
  refine ⟨min r r', by positivity, fun a ha hd => ?_⟩
  rw [le_min_iff] at hd
  have e := (hs.isModelSign a a₀ ha ha₀).eq_one_or _ _ (isPotential_stdPotential a a₀).1
    (h' a a₀ ha ha₀ hd.2 (by simpa using hr'.le))
  have e' := (h a a _ ha ha hd.1 hd.1 (isPotential_diagI a)
    fun p _ => (norm_diagI_sub_le a a₀).trans hd.1).2
  rw [sign_noBorder_eq_one hs ha, sign_noBorder_eq_one hs ha₀, mul_one] at e'
  refine ⟨e, ?_⟩
  change endSign s a a₀ = 1 ∨ endSign s a a₀ = -1 at e
  rcases e with e | e <;> rw [e] at e' ⊢ <;> omega

/-- **Moved ends on the strip.**  A framing of a normal form frames those near it with near ends,
and its sign changes by one factor for each end. -/
theorem exists_sign_eq_of_moved_strip (hs : IsSignSystem s) (ha₀ : IsGeneric a₀)
    (hb₀ : IsGeneric b₀) (hS₀ : IsPotential a₀ b₀ S₀) (hf : IsModelFraming f S₀) :
    ∃ r > 0, ∀ (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → dist a a₀ ≤ r → dist b b₀ ≤ r → IsPotential a b S → IsStripNear r S S₀ →
        IsModelFraming f S ∧ s a b S f = endSign s a a₀ * (endSign s b b₀ * s a₀ b₀ S₀ f) := by
  obtain ⟨r, hr, h⟩ := exists_sign_eq_of_moved hs ha₀ hb₀ hS₀ hf
  obtain ⟨r', hr', h'⟩ := exists_endSign_eq hs hb₀
  refine ⟨min r r', by positivity, fun a b S ha hb hda hdb hS hn => ?_⟩
  rw [le_min_iff] at hda hdb
  rw [← (h' b hb hdb.2).2]
  exact h a b S ha hb hda.1 hdb.1 hS (hn.mono (min_le_left _ _))

end Strip

/-! ### The triangle -/

section Triangle

variable {R r : ℝ} {S S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- Where two potentials on the triangle differ by a small number they are near. -/
theorem norm_triangleWeight_smul_le {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : ‖D‖ ≤ r) (p : ℝ × ℝ) :
    ‖triangleWeight p • D‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
  exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans h

/-- **A moved end at the first corner.** -/
theorem exists_moved_left (hsgn : IsTriangleSignSystem s sgn) (ha : IsGeneric a)
    (ha₀ : IsGeneric a₀) (hb : IsGeneric b) (hc : IsGeneric c)
    (hn : IsModelFraming (noBorder d) (stdPotential a a₀)) (hr : dist a a₀ ≤ r)
    (hS : IsTrianglePotential a₀ b c S) (hR : IsTriangleStaticPotential a₀ b c R S)
    (hf : IsTriangleFraming f S) :
    ∃ R' S', IsTrianglePotential a b c S' ∧ IsTriangleStaticPotential a b c R' S' ∧
      IsTriangleNear r S' S ∧ sgn a b c S' f = endSign s a a₀ * sgn a₀ b c S f := by
  have h1 := isPotential_stdPotential a a₀
  obtain ⟨T₀, hT₀⟩ :=
    hsgn.incoming a a₀ b c ha ha₀ hb hc R _ _ _ f h1.1 (h1.2.mono hR.1) hS hR hn hf
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_incoming a a₀ b c R
  obtain ⟨T, h₁, h₂, h₃⟩ : ∃ T, T₀ ≤ T ∧ L ≤ T ∧ R ≤ T :=
    ⟨max T₀ (max L R), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨hP, hst⟩ := hL T h₂ _ _ h1.1 (h1.2.mono hR.1) hS hR
  rw [sideField_neg_one] at hP hst
  refine ⟨_, _, hP, hst, fun p hp => norm_triangleWeight_smul_le ?_ p, ?_⟩
  · simp only [incomingField]
    split_ifs with h
    · rw [(hR.2 p.1 p.2).1 (by linarith)]
      exact norm_stdPotential_sub_le hr (by simpa using dist_nonneg.trans hr) _
    · simpa using dist_nonneg.trans hr
  · have e := (hT₀ T h₁).2
    rw [show (incomingBorder (noBorder d) T).append f = f from append_of_empty_left rfl rfl f,
      show (noBorder d).m = 0 from rfl, zero_mul, pow_zero, one_mul, one_mul] at e
    exact e

/-- **A moved end at the last corner.** -/
theorem exists_moved_right (hsgn : IsTriangleSignSystem s sgn) (ha : IsGeneric a)
    (hb : IsGeneric b) (hc₀ : IsGeneric c₀) (hc : IsGeneric c)
    (hn : IsModelFraming (noBorder d) (stdPotential c₀ c)) (hr : dist c c₀ ≤ r)
    (hS : IsTrianglePotential a b c₀ S) (hR : IsTriangleStaticPotential a b c₀ R S)
    (hf : IsTriangleFraming f S) :
    ∃ R' S', IsTrianglePotential a b c S' ∧ IsTriangleStaticPotential a b c R' S' ∧
      IsTriangleNear r S' S ∧ sgn a b c S' f = endSign s c₀ c * sgn a b c₀ S f := by
  have h1 := isPotential_stdPotential c₀ c
  obtain ⟨T₀, hT₀⟩ :=
    hsgn.outgoing a b c₀ c ha hb hc₀ hc R _ _ f _ hS hR h1.1 (h1.2.mono hR.1) hf hn
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_outgoing a b c₀ c R
  obtain ⟨T, h₁, h₂, h₃⟩ : ∃ T, T₀ ≤ T ∧ L ≤ T ∧ R ≤ T :=
    ⟨max T₀ (max L R), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨hP, hst⟩ := hL T h₂ _ _ hS hR h1.1 (h1.2.mono hR.1)
  rw [sideField_one] at hP hst
  refine ⟨_, _, hP, hst, fun p hp => norm_triangleWeight_smul_le ?_ p, ?_⟩
  · simp only [outgoingField]
    split_ifs with h
    · rw [(hR.2 p.1 p.2).2.1 (by linarith)]
      exact norm_stdPotential_sub_le (by simpa using dist_nonneg.trans hr) hr _
    · simpa using dist_nonneg.trans hr
  · have e := (hT₀ T h₁).2
    rw [show f.append (outgoingBorder (noBorder d) T) = f from append_of_empty_right rfl rfl f,
      show (noBorder d).m = 0 from rfl, show (noBorder d).n = 0 from rfl, add_zero, mul_zero,
      pow_zero, one_mul, one_mul, mul_comm] at e
    exact e

/-- **A moved end at the middle corner.** -/
theorem exists_moved_middle (hsgn : IsTriangleSignSystem s sgn) (ha : IsGeneric a)
    (hb₀ : IsGeneric b₀) (hb : IsGeneric b) (hc : IsGeneric c)
    (hn : IsModelFraming (noBorder d) (stdPotential b b₀)) (hr : dist b b₀ ≤ r)
    (hS : IsTrianglePotential a b₀ c S) (hR : IsTriangleStaticPotential a b₀ c R S)
    (hf : IsTriangleFraming f S) :
    ∃ S', IsTrianglePotential a b c S' ∧ IsTriangleNear (6 * r) S' S ∧
      sgn a b c S' f = endSign s b b₀ * sgn a b₀ c S f := by
  have h1 := isPotential_stdPotential b b₀
  obtain ⟨T₀, hT₀⟩ := hsgn.corner b b₀ a c hb hb₀ ha hc R _ _ f _ hS hR h1.1 (h1.2.mono hR.1) hf hn
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_cornerGlueField hS hR h1.1 (h1.2.mono hR.1)
  obtain ⟨T, h₁, h₂, h₃⟩ : ∃ T, T₀ ≤ T ∧ L ≤ T ∧ R ≤ T :=
    ⟨max T₀ (max L R), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  refine ⟨_, hL T h₂, fun p hp => ?_, ?_⟩
  · by_cases hq : (cornerCoordinate p).2 ≤ -T
    · have hq1 : (cornerCoordinate p).2 ≤ -1 := by linarith [hR.1]
      have hs := fst_lt_half_of_snd_cornerCoordinate_neg hp (by linarith)
      have hk := cornerDerivative_ne_zero (show (cornerCoordinate p).2 < 0 by linarith)
      have hw := norm_weight_smul_le_cornerPotential
        (fun p => cornerGlueField S (stdPotential b b₀) T p - S p) hq1
      have e : cornerPotential (fun p => cornerGlueField S (stdPotential b b₀) T p - S p)
          (cornerCoordinate p) = stdPotential b b₀ (stripPointAtCorner T p) - diagI b₀ := by
        rw [← (hR.2 (cornerCoordinate p).1 (cornerCoordinate p).2).2.2
          (cornerCoordinate_mem hp hs).1.1 (by linarith)]
        simp only [cornerPotential, cornerPoint_cornerCoordinate hp hs, cornerGlueField, if_pos hq,
          ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc, scaleBy_mulI_comp,
          mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hk)]
        congr 1
        exact ContinuousLinearMap.ext fun v => by simp [scaleBy_mulI_apply]
      rw [cornerPoint_cornerCoordinate hp hs, e] at hw
      exact hw.trans (mul_le_mul_of_nonneg_left
        (norm_stdPotential_sub_le hr (by simpa using hr0) _) (by norm_num))
    · rw [cornerGlueField, if_neg hq, sub_self, smul_zero, norm_zero]
      positivity
  · have e := (hT₀ T h₁).2
    rw [show (cornerModelBorder (noBorder d) T).append f = f from append_of_empty_left rfl rfl f,
      show (noBorder d).m = 0 from rfl, show (noBorder d).n = 0 from rfl, zero_mul, add_zero,
      mul_zero, pow_zero, one_mul, one_mul, one_mul] at e
    exact e

/-- **Moved ends on the triangle.**  A framing of a normal form frames those near it with near
ends, and its sign changes by one factor for each end. -/
theorem exists_sign_eq_of_moved_triangle (hs : IsSignSystem s) (hsgn : IsTriangleSignSystem s sgn)
    (ha₀ : IsGeneric a₀) (hb₀ : IsGeneric b₀) (hc₀ : IsGeneric c₀)
    (hS₀ : IsTrianglePotential a₀ b₀ c₀ S₀) (hf : IsTriangleFraming f S₀) :
    ∃ r > 0, ∀ (a b c : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → IsGeneric c → dist a a₀ ≤ r → dist b b₀ ≤ r → dist c c₀ ≤ r →
        IsTrianglePotential a b c S → IsTriangleNear r S S₀ → IsTriangleFraming f S ∧
          sgn a b c S f =
            endSign s a a₀ * (endSign s b b₀ * (endSign s c c₀ * sgn a₀ b₀ c₀ S₀ f)) := by
  obtain ⟨r, hr, hnear⟩ := exists_isTriangleFraming_of_near ha₀ hb₀ hc₀ hS₀ hf
  obtain ⟨ra, hra, hea⟩ := exists_isModelFraming_stdPotential ha₀
  obtain ⟨rb, hrb, heb⟩ := exists_isModelFraming_stdPotential hb₀
  obtain ⟨rc, hrc, hec⟩ := exists_isModelFraming_stdPotential hc₀
  obtain ⟨rc', hrc', hec'⟩ := exists_endSign_eq hs hc₀
  obtain ⟨R, S₁, hS₁, hR₁, hn₁⟩ := hS₀.exists_static_near (show 0 < r / 9 by positivity)
  replace hn₁ : IsTriangleNear (r / 9) S₁ S₀ := hn₁
  have h₁ := hnear _ _ _ _ ha₀ hb₀ hc₀ hS₁ (hn₁.mono (by linarith))
  refine ⟨min (r / 9) (min ra (min rb (min rc rc'))), by positivity,
    fun a b c S ha hb hc hda hdb hdc hS hn => ?_⟩
  simp only [le_min_iff] at hda hdb hdc
  replace hn := hn.mono ((min_le_left _ _).trans (show r / 9 ≤ r by linarith))
  refine ⟨hnear _ _ _ _ ha hb hc hS hn, ?_⟩
  obtain ⟨R₂, S₂, hS₂, hR₂, hn₂, e₂⟩ := exists_moved_left hsgn ha ha₀ hb₀ hc₀
    (hea _ _ ha ha₀ hda.2.1 (by simpa using hra.le)) hda.1 hS₁ hR₁ h₁
  replace hn₂ := hn₂.trans hn₁
  obtain ⟨R₃, S₃, hS₃, hR₃, hn₃, e₃⟩ := exists_moved_right hsgn ha hb₀ hc₀ hc
    (hec _ _ hc₀ hc (by simpa using hrc.le) hdc.2.2.2.1) hdc.1 hS₂ hR₂
    (hnear _ _ _ _ ha hb₀ hc₀ hS₂ (hn₂.mono (by linarith)))
  replace hn₃ := hn₃.trans hn₂
  obtain ⟨S₄, hS₄, hn₄, e₄⟩ := exists_moved_middle hsgn ha hb₀ hb hc
    (heb _ _ hb hb₀ hdb.2.2.1 (by simpa using hrb.le)) hdb.1 hS₃ hR₃
    (hnear _ _ _ _ ha hb₀ hc hS₃ (hn₃.mono (by linarith)))
  replace hn₄ := hn₄.trans hn₃
  rw [sign_eq_of_isTriangleNear ha hb hc (hsgn.isModelSign a b c ha hb hc)
      (fun _ => hnear _ _ _ _ ha hb hc) hS₄ hS (hn₄.mono (by linarith)) hn, e₄, e₃, e₂,
    sign_eq_of_isTriangleNear ha₀ hb₀ hc₀ (hsgn.isModelSign a₀ b₀ c₀ ha₀ hb₀ hc₀)
      (fun _ => hnear _ _ _ _ ha₀ hb₀ hc₀) hS₀ hS₁ (fun p _ => by simpa using hr.le)
      (hn₁.mono (by linarith)), (hec' c hc hdc.2.2.2.2).2]
  ring

end Triangle

/-! ### Steady systems -/

/-- The system is *steady*: near ends have the factor one. -/
def IsSteady (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d) : Prop :=
  ∀ a₀, IsGeneric a₀ → ∃ r > 0, ∀ a, IsGeneric a → dist a a₀ ≤ r → endSign s a a₀ = 1

section Steady

variable {S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Near normal forms on the strip have one sign** in a steady system. -/
theorem IsSteady.exists_sign_eq_strip (h : IsSteady s) (hs : IsSignSystem s) (ha₀ : IsGeneric a₀)
    (hb₀ : IsGeneric b₀) (hS₀ : IsPotential a₀ b₀ S₀) (hf : IsModelFraming f S₀) :
    ∃ r > 0, ∀ (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → dist a a₀ ≤ r → dist b b₀ ≤ r → IsPotential a b S → IsStripNear r S S₀ →
        IsModelFraming f S ∧ s a b S f = s a₀ b₀ S₀ f := by
  obtain ⟨r, hr, hrs⟩ := exists_sign_eq_of_moved_strip hs ha₀ hb₀ hS₀ hf
  obtain ⟨ra, hra, hea⟩ := h a₀ ha₀
  obtain ⟨rb, hrb, heb⟩ := h b₀ hb₀
  refine ⟨min r (min ra rb), by positivity, fun a b S ha hb hda hdb hS hn => ?_⟩
  simp only [le_min_iff] at hda hdb
  have := hrs a b S ha hb hda.1 hdb.1 hS (hn.mono (min_le_left _ _))
  rwa [hea a ha hda.2.1, heb b hb hdb.2.2, one_mul, one_mul] at this

/-- **Near normal forms on the triangle have one sign** for a steady system. -/
theorem IsSteady.exists_sign_eq_triangle (h : IsSteady s) (hs : IsSignSystem s)
    (hsgn : IsTriangleSignSystem s sgn) (ha₀ : IsGeneric a₀) (hb₀ : IsGeneric b₀)
    (hc₀ : IsGeneric c₀) (hS₀ : IsTrianglePotential a₀ b₀ c₀ S₀) (hf : IsTriangleFraming f S₀) :
    ∃ r > 0, ∀ (a b c : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → IsGeneric c → dist a a₀ ≤ r → dist b b₀ ≤ r → dist c c₀ ≤ r →
        IsTrianglePotential a b c S → IsTriangleNear r S S₀ →
          IsTriangleFraming f S ∧ sgn a b c S f = sgn a₀ b₀ c₀ S₀ f := by
  obtain ⟨r, hr, hrs⟩ := exists_sign_eq_of_moved_triangle hs hsgn ha₀ hb₀ hc₀ hS₀ hf
  obtain ⟨ra, hra, hea⟩ := h a₀ ha₀
  obtain ⟨rb, hrb, heb⟩ := h b₀ hb₀
  obtain ⟨rc, hrc, hec⟩ := h c₀ hc₀
  refine ⟨min r (min ra (min rb rc)), by positivity,
    fun a b c S ha hb hc hda hdb hdc hS hn => ?_⟩
  simp only [le_min_iff] at hda hdb hdc
  have := hrs a b c S ha hb hc hda.1 hdb.1 hdc.1 hS (hn.mono (min_le_left _ _))
  rwa [hea a ha hda.2.1, heb b hb hdb.2.2.1, hec c hc hdc.2.2.2, one_mul, one_mul, one_mul]
    at this

end Steady

end RefinedNotions
