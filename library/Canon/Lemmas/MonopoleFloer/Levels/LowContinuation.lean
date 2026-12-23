/-
Continuation maps in low degrees between the complexes of torsion classes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LowMaps
import Canon.Lemmas.MonopoleFloer.Push.Existence
import Canon.Lemmas.MonopoleFloer.Push.HillRanges
import Canon.Lemmas.MonopoleFloer.Push.LowClasses

/-!
# Continuation maps in low degrees for torsion classes

If the first Chern class is torsion and the reducible critical points have large degrees, then the
complexes in low degrees are parts of those of data with low and deep hills.  So maps there and back
between the latter give maps between the former which are inverse to each other in low degrees.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.HasHillMaps.exists_isInvertibleOn`
-/

open Filter MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open CountedDatum (LowMaps)

variable {D D' : SliceDatum}

private theorem Push.IsClosedRange.mono_right {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}
    {P : D.Push p σ k} {R R' L L' : ℝ} {n : ℕ} {A : Set (P.datum n).BlownUpClass}
    (h : P.IsClosedRange (max R R') L A) : P.IsClosedRange R (max L L') A :=
  { h.mono (le_max_left R R') with
    rate_le := fun hx hc => (h.rate_le hx hc).trans (le_max_left _ _) }

variable {η : ℝ} (h : D.HasHillMaps D' η) (hη : 0 < η)
  (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (hf' : HasFlatConnection D'.isLocalFrameOn D'.field)
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) {m m' : ℤ}
  (hr : (D.upTo m).IsRegular) (d : D.OrientationData) (hr' : (D'.upTo m').IsRegular)
  (d' : D'.OrientationData)

include h hη hf hf' ha ha'

/-- **Maps between data with hills** whose complexes contain the given ones in low degrees. -/
private theorem HasHillMaps.exists_lowMaps {p₁ p₂ : D.Slice} {p' : D'.Slice}
    (σ₁ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p₁ σ})
    (σ₂ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p₂ σ})
    (σ' : {σ // IsGenericSection D'.isLocalFrameOn D'.field D'.perturbation p' σ}) :
    ∃ M : LowMaps (hr.counted d) (hr'.counted d') m m' η, M.HasSection σ₁ ∧ M.HasSection σ₂ ∧
      M.HasSection' σ' := by
  obtain ⟨K, hK⟩ := h
  -- the bounds of the rates
  obtain ⟨L, -, hL⟩ := Push.exists_isClosedRange_of_isHillProfile hf ha 0
  obtain ⟨l₁, -, hL₁⟩ := Push.exists_isClosedRange_of_isHillProfile hf' ha' (max (K L) 0)
  set L₁ := max l₁ (K L)
  obtain ⟨l₂, -, hL₂⟩ := Push.exists_isClosedRange_of_isHillProfile hf ha (max (K L₁) (max L 0))
  set L₂ := max l₂ (K L₁)
  obtain ⟨l₃, -, hL₃⟩ :=
    Push.exists_isClosedRange_of_isHillProfile hf' ha' (max (K L₂) (max L₁ 0))
  set L₃ := max l₃ (K L₂)
  obtain ⟨r, hr₀⟩ := hK L L₁ L₂ L₃ (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  -- the hills
  obtain ⟨k, C, C', hC, hk, hkD, hkD', hU, hU'⟩ :=
    exists_isLowHill ha ha' (max r (max L (max l₁ (max l₂ l₃))))
  simp only [max_le_iff] at hC
  obtain ⟨hC, hCL, hC₁, hC₂, hC₃⟩ := hC
  obtain ⟨P⟩ := nonempty_push hf ha σ₁.2 hkD
  obtain ⟨P'⟩ := nonempty_push hf' ha' σ'.2 hkD'
  obtain ⟨e, f, hfP, hfσ⟩ := Push.exists_isLowPart hf ha hr d hkD
    (fun c hc _ => hk.apply_half ▸ hU c hc) σ₁.2 P hη
  obtain ⟨e', f', hfP', hfσ'⟩ := Push.exists_isLowPart hf' ha' hr' d' hkD'
    (fun c hc _ => hk.apply_half ▸ hU' c hc) σ'.2 P' hη
  obtain ⟨τ₁, hτ₁⟩ := hfσ σ₁
  obtain ⟨τ₂, hτ₂⟩ := hfσ σ₂
  obtain ⟨τ', hτ'⟩ := hfσ' σ'
  obtain ⟨n, hfP, hfP', hτ₁, hτ₂, hτ', ⟨A, a⟩, ⟨A₁, a₁⟩, ⟨A₂, a₂⟩, ⟨A₃, a₃⟩, hn⟩ :=
    (hfP.and <| hfP'.and <| hτ₁.and <| hτ₂.and <| hτ'.and <| (hL hk hCL hkD P).and <|
      (hL₁ hk hC₁ hkD' P').and <| (hL₂ hk hC₂ hkD P).and <| (hL₃ hk hC₃ hkD' P').and <|
        hr₀ hk hC P P').exists
  have hA : A ⊆ A₂ := a.subset a₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hA' : A₁ ⊆ A₃ := a₁.subset a₃
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨i, hi, h₀⟩ := hfP a le_rfl
  obtain ⟨i', hi', h₁⟩ := hfP' a₁ (le_max_right _ _)
  obtain ⟨i₂, hi₂, h₂⟩ := hfP a₂ ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨i₃, hi₃, h₃⟩ := hfP' a₃ ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨F, G, F', H, H', h4, h5⟩ := hn a a₁.mono_right a₂.mono_right a₃.mono_right hA hA' (e n)
    (e' n)
  have e₂ : i₂ = fun x => (a.enlargement a₂ hA (e n)).toClass (i x) :=
    funext fun x => Subtype.ext ((hi₂ x).trans (hi x).symm)
  have e₃ : i₃ = fun x => (a₁.enlargement a₃ hA' (e' n)).toClass (i' x) :=
    funext fun x => Subtype.ext ((hi₃ x).trans (hi' x).symm)
  let M : LowMaps (hr.counted d) (hr'.counted d') m m' η :=
    { left := a.counted (e n)
      right := a₁.counted (e' n)
      X := a.enlargement a₂ hA (e n)
      X' := a₁.enlargement a₃ hA' (e' n)
      hasFlatConnection_left := hf
      hasFlatConnection_right := hf'
      isAdmissible_left := P.isAdmissiblePerturbation n
      isAdmissible_right := P'.isAdmissiblePerturbation n
      i := i
      i' := i'
      isLowPart := h₀
      isLowPart' := h₁
      isLowPart_X := e₂ ▸ h₂
      isLowPart_X' := e₃ ▸ h₃
      F := F
      G := G
      F' := F'
      H := H
      H' := H'
      isFactored := h4
      isFactored' := h5 }
  exact ⟨M, ⟨p₁, τ₁ n, fun x y => (congrArg₂ (integralCut _ _) (hi x) (hi y)).trans (hτ₁ x y)⟩,
    ⟨p₂, τ₂ n, fun x y => (congrArg₂ (integralCut _ _) (hi x) (hi y)).trans (hτ₂ x y)⟩,
    ⟨p', τ' n, fun x y => (congrArg₂ (integralCut _ _) (hi' x) (hi' y)).trans (hτ' x y)⟩⟩

/-- **Invertible maps in low degrees** between the complexes of torsion classes. -/
theorem HasHillMaps.exists_isInvertibleOn (h' : D'.HasHillMaps D η) {k : ℤ} (hk : k < m)
    (hk' : k < m') : ∃ F G H H', (hr.counted d).IsInvertibleOn (hr'.counted d') IsNext (7 * η)
        ((hr.counted d).chainsUpTo k) F G H ∧
      (hr'.counted d').IsInvertibleOn (hr.counted d) IsNext (7 * η)
        ((hr'.counted d').chainsUpTo k) G F H' := by
  obtain ⟨σ, hσ⟩ := exists_isGenericSection D.contMDiff_field D.field_ne_zero D.isTame ha
    (Classical.arbitrary _)
  obtain ⟨σ', hσ'⟩ := exists_isGenericSection D'.contMDiff_field D'.field_ne_zero D'.isTame ha'
    (Classical.arbitrary _)
  obtain ⟨M, h1, -, h2⟩ := h.exists_lowMaps hη hf hf' ha ha' hr d hr' d' ⟨σ, hσ⟩ ⟨σ, hσ⟩ ⟨σ', hσ'⟩
  refine M.exists_isInvertibleOn hf ha hf' ha' hη.le hk hk' (fun {p p'} τ τ' {x} hx => ?_)
    (fun {p p'} τ τ' {x} hx => ?_) h1 h2
  · obtain ⟨M, h3, h4, -⟩ := h.exists_lowMaps hη hf hf' ha ha' hr d hr' d' τ τ' ⟨σ', hσ'⟩
    exact M.action_sub_mem_range hf ha h3 h4 hx
  · obtain ⟨M, h3, h4, -⟩ := h'.exists_lowMaps hη hf' hf ha' ha hr' d' hr d τ τ' ⟨σ, hσ⟩
    exact M.action_sub_mem_range hf' ha' h3 h4 hx

end FurtherProofs.MonopoleKnot.SliceDatum
