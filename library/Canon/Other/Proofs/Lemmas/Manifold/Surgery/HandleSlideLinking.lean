import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# The linking matrix under a handle slide

A slide of component `i` over component `j` adds row and column `j` to row and column `i` of the
linking matrix, up to signs: the slid component has framing number the sum of those of `i` and `j`
plus or minus twice their linking number.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.SpatialFramedLink

/-- Equal curves and framings have equal entries of the linking matrix. -/
lemma linkingMatrix_eq_of_curves {L L' : SpatialFramedLink} {i k : Fin L.numComponents}
    {i' k' : Fin L'.numComponents} (hiff : i = k ↔ i' = k') (hi : L'.curve i' = L.curve i)
    (hk : L'.curve k' = L.curve k) (hv : L'.framing i' = L.framing i) :
    L'.linkingMatrix i' k' = L.linkingMatrix i k := by
  rcases eq_or_ne i k with rfl | h
  · obtain rfl := hiff.1 rfl
    have : L'.pushOff i' = L.pushOff i := by funext s t; simp [pushOff, hi, hv]
    simp [linkingMatrix, framingNumber, this, hi]
  · have h' : i' ≠ k' := fun e => h (hiff.2 e)
    simp [linkingMatrix, h, h', Link.linkingNumber, linkingNumber, hi, hk]

/-- A component with its unit framing is a framed loop. -/
lemma isFramedLoop (L : SpatialFramedLink) (k : Fin L.numComponents) :
    IsFramedLoop (L.curve k) (unitField (L.framing k)) :=
  ⟨⟨(L.smooth k).continuous, L.periodic k, fun s t h => (L.eq_imp k k s t h).2⟩, L.smooth k,
    L.deriv_ne_zero k, (L.isFraming k).unit⟩

/-- The unit framing has the same framing number. -/
lemma hasPushOffLinking_unitField (L : SpatialFramedLink) (k : Fin L.numComponents) :
    HasPushOffLinking (L.curve k) (unitField (L.framing k)) (L.framingNumber k) :=
  HasPushOffLinking.unit (L.smooth k) (L.periodic k) (fun s t h => (L.eq_imp k k s t h).2)
    (L.deriv_ne_zero k) (L.isFraming k) (L.hasPushOffLinking_framingNumber k)

/-- Positive multiples have the same direction. -/
lemma unitField_eq_of_smul {v w : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ v t = c • w s) : unitField v t = unitField w s := by
  obtain ⟨c, hc, e⟩ := h
  simp only [unitField, e, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A banding gives the data of a band sum of the banded component and the copy. -/
lemma IsBandedAlong.isBandSum {L L' : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {i j : Fin L.numComponents} {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : L.IsBandedAlong L' e i j ε φ) :
    IsBandSum φ (L.curve i) (unitField (L.framing i)) (L.pushOff j ε)
      (unitField (L.framing j)) (L'.curve (e i)) (unitField (L'.framing (e i))) := by
  obtain ⟨hij, ⟨hε, hind, hinj, hne⟩, hs, hi, hd, -, -, h1, h2, -, hout,
    hins, v1, v2, v, k1, k2⟩ := h
  have hεI : ε ∈ Icc 0 ε := right_mem_Icc.2 hε.le
  have hC : IsBandChart φ := ⟨hs, hi, hd⟩
  have hP : ContDiff ℝ ∞ (L.pushOff j ε) :=
    (L.smooth j).add ((L.isFraming j).smooth.const_smul ε)
  have hfr : IsFraming (L.pushOff j ε) (L.framing j) :=
    ⟨(L.isFraming j).smooth, (L.isFraming j).periodic, fun t c hc => by
      have := LinearIndependent.pair_iff.1 (hind ε hεI t) c (-1) (by rw [hc]; simp)
      norm_num at this⟩
  have hvert : ∀ {γ v : ℝ → EuclideanSpace ℝ (Fin 3)}, IsVerticalInCube φ γ v →
      ∀ t, ∀ q ∈ bandSquare, φ q = γ t → unitField v t = hC.vertical q := by
    intro γ v hv t q hq e
    exact unitField_eq_of_smul (w := fun _ => fderiv ℝ φ q (EuclideanSpace.single 2 1)) (s := 0)
      (hv t q hq.1 e)
  exact
    { chart := hC
      loop₁ := L.isFramedLoop i
      loop₂ := ⟨⟨hP.continuous,
        fun t => by simp [pushOff, L.periodic j t, (L.isFraming j).periodic t],
        fun t u e => (hinj ε hεI ε hεI t u e).2⟩, hP, fun t h0 =>
        (hind ε hεI t).ne_zero 0 (by simpa using h0), hfr.unit⟩
      loop := L'.isFramedLoop (e i)
      side₁ := h1
      side₂ := h2
      disjoint := disjoint_left.2 fun x ⟨s, hx⟩ ⟨t, hx'⟩ =>
        hne i hij ε hεI t s (hx'.trans hx.symm)
      inside := fun q hq => (hins hq).2
      outside := hout
      vertical₁ := hvert v1
      vertical₂ := hvert v2
      vertical := hvert v
      keeps₁ := fun t s hn e => unitField_eq_of_smul (k1 t s hn e)
      keeps₂ := fun t s hn e => unitField_eq_of_smul (k2 t s hn e) }

/-- A parallel copy links another component like the component itself. -/
lemma IsParallelWidth.linkingNumber_pushOff {L : SpatialFramedLink} {j k : Fin L.numComponents}
    {ε : ℝ} (h : L.IsParallelWidth j ε) (hk : k ≠ j)
    (d : AreDisjointLoops (L.curve k) (L.pushOff j ε)) :
    linkingNumber d = L.toLink.linkingNumber hk := by
  obtain ⟨hε, -, -, hne⟩ := h
  have hP : ContDiff ℝ ∞ (Function.uncurry fun s t => L.pushOff j s t) :=
    ((L.smooth j).comp contDiff_snd).add
      (contDiff_fst.smul ((L.isFraming j).smooth.comp contDiff_snd))
  have hPp : ∀ s, Function.Periodic (L.pushOff j s) 1 := fun s t => by
    simp [pushOff, L.periodic j t, (L.isFraming j).periodic t]
  refine linkingNumber_eq_of_hasLogShift d ?_
  set σ : ℝ → ℝ := fun w => Real.smoothTransition w * ε with hσ
  have hσI : ∀ w, σ w ∈ Icc 0 ε := fun w =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg w) hε.le,
      mul_le_of_le_one_left hε.le (Real.smoothTransition.le_one w)⟩
  have := hasLogShift_of_homotopy (a := 0)
    (k := linkingNumber (L.toLink.areDisjointLoops hk))
    (F := fun w t => gaussPhase (L.curve k) (L.pushOff j (σ w) t))
    (continuous_gaussPhase_comp ((L.smooth k).of_le (by simp)) (L.periodic k)
      (hP.continuous.comp (((Real.smoothTransition.continuous.comp continuous_fst).mul
        continuous_const).prodMk continuous_snd))
      fun p u e' => hne k hk _ (hσI p.1) p.2 u e'.symm)
    (fun w t => by simp only [hPp (σ w) t]) (fun w t => gaussPhase_ne_zero _ _)
    (by simpa [hσ, pushOff] using hasLogShift_gaussPhase (L.toLink.areDisjointLoops hk)) 1
  simpa [hσ, Link.linkingNumber] using this

/-- Banding `i` to a copy of `j` adds row and column `j` to row and column `i` of the linking
matrix, with the signs with which windings add along the band sum. -/
theorem linkingMatrix_of_addsWindings {L L' : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {i j : Fin L.numComponents} {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : L.IsBandedAlong L' e i j ε φ) {a b : ℤˣ}
    (hab : AddsWindings φ (L.curve i) (L.pushOff j ε) (L'.curve (e i)) a b) :
    (∀ k l, k ≠ i → l ≠ i → L'.linkingMatrix (e k) (e l) = L.linkingMatrix k l) ∧
      (∀ k, k ≠ i →
        L'.linkingMatrix (e k) (e i) = a * L.linkingMatrix k i + b * L.linkingMatrix k j) ∧
      L'.linkingMatrix (e i) (e i) = L.linkingMatrix i i + L.linkingMatrix j j +
        2 * ((a * b : ℤˣ) : ℤ) * L.linkingMatrix i j := by
  have H := h.isBandSum
  obtain ⟨hij, hpar, -, -, -, hsame, havoid, -⟩ := h
  obtain ⟨hε, hind, hinj, hne⟩ := id hpar
  have hP : ContDiff ℝ ∞ (Function.uncurry fun s t => L.pushOff j s t) :=
    ((L.smooth j).comp contDiff_snd).add
      (contDiff_fst.smul ((L.isFraming j).smooth.comp contDiff_snd))
  have hPp : ∀ s, Function.Periodic (L.pushOff j s) 1 := fun s t => by
    simp [pushOff, L.periodic j t, (L.isFraming j).periodic t]
  have hPs : ∀ s, ContDiff ℝ ∞ (L.pushOff j s) := fun s =>
    hP.comp (contDiff_const.prodMk contDiff_id)
  have hPl : ∀ s ∈ Icc 0 ε, IsFramedLoop (L.pushOff j s) (unitField (L.framing j)) ∧
      IsFraming (L.pushOff j s) (L.framing j) := by
    intro s hs
    have hfr : IsFraming (L.pushOff j s) (L.framing j) :=
      ⟨(L.isFraming j).smooth, (L.isFraming j).periodic, fun t c hc => by
        have := LinearIndependent.pair_iff.1 (hind s hs t) c (-1) (by rw [hc]; simp)
        norm_num at this⟩
    exact ⟨⟨⟨(hPs s).continuous, hPp s, fun t u h => (hinj s hs s hs t u h).2⟩, hPs s, fun t h0 =>
      (hind s hs t).ne_zero 0 (by simpa using h0), hfr.unit⟩, hfr⟩
  have hne₀ : ∀ k, ∀ s ∈ Ioc 0 ε, ∀ t u, L.pushOff j s t ≠ L.curve k u := by
    intro k s hs t u
    rcases eq_or_ne k j with rfl | hkj
    · intro e'
      have := (hinj s (Ioc_subset_Icc_self hs) 0 (left_mem_Icc.2 hε.le) t u
        (e'.trans (by simp [pushOff]))).1
      exact hs.1.ne' this
    · exact hne k hkj s (Ioc_subset_Icc_self hs) t u
  have dP : ∀ k {s}, s ∈ Ioc 0 ε → AreDisjointLoops (L.curve k) (L.pushOff j s) := fun k {s} hs =>
    ⟨(L.smooth k).of_le (by simp), (hPs s).of_le (by simp), L.periodic k, hPp s,
      fun u t e' => hne₀ k s hs t u e'.symm⟩
  -- the parallel copy links like the component itself
  have copy : ∀ k, linkingNumber (dP k ⟨hε, le_rfl⟩) = L.linkingMatrix k j := by
    intro k
    set dε := dP k ⟨hε, le_rfl⟩
    have push : ∀ s₀ ∈ Ioc 0 ε, ∀ d : AreDisjointLoops (L.curve k) (L.pushOff j s₀),
        linkingNumber d = linkingNumber dε := by
      intro s₀ hs₀ d
      set σ : ℝ → ℝ := fun w => s₀ + Real.smoothTransition w * (ε - s₀) with hσ
      have hσI : ∀ w, σ w ∈ Ioc 0 ε := fun w => by
        have h0 := Real.smoothTransition.nonneg w
        have h1 := Real.smoothTransition.le_one w
        constructor <;> simp only [hσ] <;> nlinarith [hs₀.1, hs₀.2]
      refine (linkingNumber_eq_of_hasLogShift dε ?_).symm
      have := hasLogShift_of_homotopy (a := 0) (k := linkingNumber d)
        (F := fun w t => gaussPhase (L.curve k) (L.pushOff j (σ w) t))
        (continuous_gaussPhase_comp ((L.smooth k).of_le (by simp)) (L.periodic k)
          (hP.continuous.comp (((continuous_const.add ((Real.smoothTransition.continuous.comp
            continuous_fst).mul continuous_const))).prodMk continuous_snd))
          fun p u e' => hne₀ k _ (hσI p.1) p.2 u e'.symm)
        (fun w t => by simp only [hPp (σ w) t]) (fun w t => gaussPhase_ne_zero _ _)
        (by simpa [hσ] using hasLogShift_gaussPhase d) 1
      simpa [hσ] using this
    rcases eq_or_ne k j with rfl | hkj
    · obtain ⟨s₀, hs₀, hval⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT hε)
        (L.hasPushOffLinking_framingNumber k)).exists
      have d : AreDisjointLoops (L.curve k) (L.pushOff k s₀) := dP k hs₀
      have hd : linkingNumber d = L.framingNumber k :=
        linkingNumber_eq_of_eq_intCast d (show gaussLinkingIntegral (L.curve k) (L.pushOff k s₀) = _
          from hval)
      rw [← push s₀ hs₀ d, hd]
      simp [linkingMatrix]
    · rw [linkingMatrix, dif_neg hkj, hpar.linkingNumber_pushOff hkj dε]
  refine ⟨fun k l hk hl =>
    linkingMatrix_eq_of_curves e.injective.eq_iff.symm (hsame k hk).1 (hsame l hl).1 (hsame k hk).2,
    fun k hk => ?_, ?_⟩
  · have hi' : L'.toLink.linkingNumber (e.injective.ne hk) =
        linkingNumber (⟨(L.smooth k).of_le (by simp), (L'.smooth (e i)).of_le (by simp),
          L.periodic k, L'.periodic (e i), fun s t e' => e.injective.ne hk
            (L'.eq_imp _ _ s t (by rw [(hsame k hk).1]; exact e')).1⟩ :
          AreDisjointLoops (L.curve k) (L'.curve (e i))) := by
      simp only [Link.linkingNumber, linkingNumber, (hsame k hk).1]
    rw [linkingMatrix, dif_neg (e.injective.ne hk), hi',
      H.linkingNumber_eq hab _ (L.toLink.areDisjointLoops hk) (dP k ⟨hε, le_rfl⟩)
        fun t h => disjoint_left.1 (havoid k hk) (mem_range_self t)
          (image_mono inter_subset_left h), copy k]
    simp [linkingMatrix, hk, Link.linkingNumber]
  · have hj : L.linkingMatrix j j = L.framingNumber j := by simp [linkingMatrix]
    have hi : L.linkingMatrix i i = L.framingNumber i := by simp [linkingMatrix]
    have hi' : L'.linkingMatrix (e i) (e i) = L'.framingNumber (e i) := by simp [linkingMatrix]
    rw [hi', hi, hj, ← copy i]
    refine H.pushOffLinking_eq hab _ (L.hasPushOffLinking_unitField i) ?_
      (L'.hasPushOffLinking_unitField (e i))
    have hσI : ∀ w, Real.smoothTransition w * ε ∈ Icc 0 ε := fun w =>
      ⟨mul_nonneg (Real.smoothTransition.nonneg w) hε.le,
        mul_le_of_le_one_left hε.le (Real.smoothTransition.le_one w)⟩
    have := HasPushOffLinking.of_family
      (Γ := fun w t => L.pushOff j (Real.smoothTransition w * ε) t)
      (W := fun _ => unitField (L.framing j))
      (hP.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk
        contDiff_snd))
      ((L.isFraming j).unit.smooth.comp contDiff_snd) (fun w => hPp _)
      (fun w s t h => (hPl _ (hσI w)).1.simple.eq_imp s t h)
      (fun w => (hPl _ (hσI w)).1.deriv_ne_zero) (fun w => (hPl _ (hσI w)).1.isFraming)
      (k := L.framingNumber j) (by simpa [pushOff] using L.hasPushOffLinking_unitField j)
    simpa using this

/-- Banding `i` to a copy of `j` adds row and column `j` to row and column `i` of the linking
matrix, up to signs. -/
theorem exists_linkingMatrix_of_isBandedAlong {L L' : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin L'.numComponents} {i j : Fin L.numComponents} {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : L.IsBandedAlong L' e i j ε φ) :
    ∃ a b : ℤˣ,
      (∀ k l, k ≠ i → l ≠ i → L'.linkingMatrix (e k) (e l) = L.linkingMatrix k l) ∧
      (∀ k, k ≠ i →
        L'.linkingMatrix (e k) (e i) = a * L.linkingMatrix k i + b * L.linkingMatrix k j) ∧
      L'.linkingMatrix (e i) (e i) = L.linkingMatrix i i + L.linkingMatrix j j +
        2 * ((a * b : ℤˣ) : ℤ) * L.linkingMatrix i j := by
  obtain ⟨a, b, hab⟩ := h.isBandSum.exists_addsWindings
  exact ⟨a, b, linkingMatrix_of_addsWindings h hab⟩

/-- A handle slide in standard position adds row and column `j` to row and column `i` of the
linking matrix, up to signs. -/
theorem exists_linkingMatrix_of_isBandSlide {L L' : SpatialFramedLink} (h : L.IsBandSlide L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (i j : Fin L.numComponents) (a b : ℤˣ),
      i ≠ j ∧
      (∀ k l, k ≠ i → l ≠ i → L'.linkingMatrix (e k) (e l) = L.linkingMatrix k l) ∧
      (∀ k, k ≠ i →
        L'.linkingMatrix (e k) (e i) = a * L.linkingMatrix k i + b * L.linkingMatrix k j) ∧
      L'.linkingMatrix (e i) (e i) = L.linkingMatrix i i + L.linkingMatrix j j +
        2 * ((a * b : ℤˣ) : ℤ) * L.linkingMatrix i j := by
  obtain ⟨e, i, j, ε, φ, h⟩ := h
  obtain ⟨a, b, h'⟩ := exists_linkingMatrix_of_isBandedAlong h
  exact ⟨e, i, j, a, b, h.1, h'⟩

/-- Reversing components changes linking numbers by signs alone. -/
lemma exists_linkingNumber_reverseComponents (L : SpatialFramedLink)
    (r : Fin L.numComponents → Bool) {i k : Fin L.numComponents} (h : i ≠ k) :
    ∃ σ : ℤˣ, (L.reverseComponents r).toLink.linkingNumber h = σ * L.toLink.linkingNumber h :=
  ⟨_, L.linkingNumber_reverseComponents r h⟩

/-- A handle slide keeps all framing numbers but one, which it changes to the sum of two of them
plus or minus twice a linking number. -/
theorem exists_framingNumber_of_isHandleSlide {L L' : SpatialFramedLink} (h : L.IsHandleSlide L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (i j : Fin L.numComponents) (hij : i ≠ j)
      (σ : ℤˣ), (∀ k, k ≠ i → L'.framingNumber (e k) = L.framingNumber k) ∧
      L'.framingNumber (e i) = L.framingNumber i + L.framingNumber j +
        2 * (σ : ℤ) * L.toLink.linkingNumber hij := by
  obtain ⟨A, B, ⟨r, e₁, ψ, g, H, K⟩, hAB, hB⟩ := h
  obtain ⟨e, i, j, a, b, hij, h₀, -, h₂⟩ := exists_linkingMatrix_of_isBandSlide hAB
  obtain ⟨e₂, he₂⟩ := hB.exists_framingNumber_eq
  have hf : ∀ k, A.framingNumber (e₁ k) = L.framingNumber k := fun k =>
    (framingNumber_eq_of_isotopy e₁ ψ g H K k).trans (L.framingNumber_reverseComponents r k)
  obtain ⟨i, rfl⟩ := e₁.surjective i
  obtain ⟨j, rfl⟩ := e₁.surjective j
  have hij' : i ≠ j := fun h => hij (h ▸ rfl)
  obtain ⟨σ, hσ⟩ := L.exists_linkingNumber_reverseComponents r hij'
  have hl : A.linkingMatrix (e₁ i) (e₁ j) = σ * L.toLink.linkingNumber hij' := by
    rw [linkingMatrix, dif_neg hij, ← hσ]
    exact Link.linkingNumber_eq_of_isotopy e₁ ψ g H hij'
  refine ⟨e₁.trans (e.trans e₂), i, j, hij', a * b * σ, fun k hk => ?_, ?_⟩
  · have := h₀ (e₁ k) (e₁ k) (e₁.injective.ne hk) (e₁.injective.ne hk)
    simp only [linkingMatrix, dif_pos] at this
    exact (he₂ _).trans (this.trans (hf k))
  · rw [hl] at h₂
    simp only [linkingMatrix, dif_pos, hf] at h₂
    refine (he₂ _).trans (h₂.trans ?_)
    simp only [Units.val_mul]
    ring

end Canon.SpatialFramedLink
