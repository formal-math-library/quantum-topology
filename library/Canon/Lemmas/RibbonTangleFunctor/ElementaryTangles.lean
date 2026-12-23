import Canon.Lemmas.Topology.RibbonTangle.CrossingTwist
import Canon.Lemmas.Topology.RibbonTangle.CupCap
import Canon.Topology.Knot.RibbonTangle.Functor.Elementary

/-!
# Elementary ribbon tangles exist and are unique

A ribbon tangle that is drawn by given strips between given words is determined up to isotopy. If
all ribbons of a tangle are reversed, then a full twist, a cup or a cap becomes the one with the
opposite letter. So these tangles, and the crossings, exist for all letters.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.reverse`: the tangle with all ribbons reversed.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.IsDrawnBy.isotopic`: tangles drawn by the same strips.
* `ComparisonTheorems.RibbonTangleFunctor.exists_isCrossing`,
  `ComparisonTheorems.RibbonTangleFunctor.exists_isFullTwist`,
  `ComparisonTheorems.RibbonTangleFunctor.exists_isCup`, `ComparisonTheorems.RibbonTangleFunctor.exists_isCap`
-/

open Set Topology unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe w

variable {Lab : Type w}

/-! ### Uniqueness -/

/-- Ends of one direction that start at the same point are in the same slot. -/
theorem ribbonEnd_zero_inj {k l : ℕ} {d : Bool} {h : ℝ}
    (e : ribbonEnd k d h 0 = ribbonEnd l d h 0) : k = l := by
  simpa [ribbonEnd] using e

/-- Bands of two ribbon tangles with the same words that start at the same point have one colour. -/
theorem label_eq_of_toFun_eq {K L : RibbonTangle Lab} (hs : K.source = L.source)
    (ht : K.target = L.target) {b : Fin K.bands} {c : Fin L.bands}
    (h : K.toFun (.inl (b, 0, 0)) = L.toFun (.inl (c, 0, 0))) :
    L.label (.inl c) = K.label (.inl b) := by
  have hK := K.slot_spec b false
  have hL := L.slot_spec c false
  rcases hk : K.slot (b, false) with k | k <;> rcases hl : L.slot (c, false) with l | l <;>
    rw [hk] at hK <;> rw [hl] at hL <;>
    simp only [Bool.false_eq_true, if_false, Bool.not_false] at hK hL <;>
    have e := (hK.2 0).symm.trans (h.trans (hL.2 0))
  · have : K.source[k] = L.source[l] := by simp [hs, ribbonEnd_zero_inj e]
    exact congrArg Prod.fst (hL.1.symm.trans (this.symm.trans hK.1))
  · simpa [ribbonEnd] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  · simpa [ribbonEnd] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  · have : K.target[k] = L.target[l] := by simp [ht, ribbonEnd_zero_inj e]
    exact congrArg Prod.fst (hL.1.symm.trans (this.symm.trans hK.1))

/-- **Tangles drawn by the same strips between the same words are isotopic.** -/
theorem IsDrawnBy.isotopic {K L : RibbonTangle Lab} {s t : List (Lab × Bool)} {n : ℕ}
    {g : Fin n → I × I → ℝ × ℝ × ℝ} (hK : IsDrawnBy K s t g) (hL : IsDrawnBy L s t g) :
    K.Isotopic L := by
  obtain ⟨hs, ht, ha, e, he⟩ := hK
  obtain ⟨hs', ht', ha', e', he'⟩ := hL
  have h (b : Fin K.bands) (p : I × I) :
      K.toFun (.inl (b, p)) = L.toFun (.inl (e.trans e'.symm b, p)) := by
    simp [he, he']
  have : IsEmpty (Fin K.annuli) := by rw [ha]; infer_instance
  have : IsEmpty (Fin L.annuli) := by rw [ha']; infer_instance
  refine ⟨hs.trans hs'.symm, ht.trans ht'.symm, fun p => p.2, e.trans e'.symm,
    Equiv.equivOfIsEmpty _ _, fun _ => Homeomorph.refl _, isEmptyElim, contDiff_snd,
    fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, ?_, h, isEmptyElim, isEmptyElim⟩
  rintro (b | j)
  · exact label_eq_of_toFun_eq (hs.trans hs'.symm) (ht.trans ht'.symm) (h b (0, 0))
  · exact isEmptyElim j

/-! ### Reversed tangles -/

/-- The letter of the same colour and the opposite direction. -/
def reverseLetter (x : Lab × Bool) : Lab × Bool := (x.1, !x.2)

/-- Both parameters of all components reversed. -/
def reverseParameters (m n : ℕ) :
    (Fin m × I × I) ⊕ (Fin n × Circle × I) ≃ₜ (Fin m × I × I) ⊕ (Fin n × Circle × I) :=
  ((Homeomorph.refl _).prodCongr (symmHomeomorph.prodCongr symmHomeomorph)).sumCongr
    ((Homeomorph.refl _).prodCongr ((Homeomorph.inv Circle).prodCongr symmHomeomorph))

/-- The reversed parameters of a point of a band. -/
theorem reverseParameters_inl {m n : ℕ} (b : Fin m) (t s : I) :
    reverseParameters m n (.inl (b, t, s)) = .inl (b, σ t, σ s) := rfl

/-- An end read from its other side is the end of the opposite direction. -/
theorem ribbonEnd_symm (k : ℕ) (d : Bool) (h : ℝ) (s : I) :
    ribbonEnd k d h (σ s) = ribbonEnd k (!d) h s := by
  cases d <;> simp [ribbonEnd] <;> ring

/-- Reversing the core exchanges its ends. -/
theorem symm_end (e : Bool) : σ (if e then 1 else 0 : I) = if !e then 1 else 0 := by
  cases e <;> simp

/-- A reversed point is as far from the reversed end as the point from the end. -/
theorem abs_symm_sub (e : Bool) (t : I) :
    |((σ t : I) : ℝ) - (if !e then 1 else 0)| = |(t : ℝ) - (if e then 1 else 0)| := by
  cases e <;> simp [coe_symm_eq, abs_sub_comm]

/-- A point reflection of the parameters keeps a map immersed. -/
theorem injective_fderiv_comp_sub {g : ℝ × ℝ → ℝ × ℝ × ℝ} (hg : Differentiable ℝ g) (a p : ℝ × ℝ)
    (h : Function.Injective (fderiv ℝ g (a - p))) :
    Function.Injective (fderiv ℝ (fun q => g (a - q)) p) := by
  have e : fderiv ℝ (fun q => g (a - q)) p = -fderiv ℝ g (a - p) := by
    have := (hg (a - p)).hasFDerivAt.comp p ((hasFDerivAt_id p).const_sub a)
    refine this.fderiv.trans ?_
    ext <;> simp
  rw [e]
  exact fun u v huv => h (neg_injective huv)

/-- All ribbons of `K` reversed: they run in the opposite direction and keep their preferred
sides. -/
def reverse (K : RibbonTangle Lab) : RibbonTangle Lab where
  source := K.source.map reverseLetter
  target := K.target.map reverseLetter
  bands := K.bands
  annuli := K.annuli
  toFun := K.toFun.comp (reverseParameters K.bands K.annuli)
  isEmbedding := K.isEmbedding.comp (reverseParameters K.bands K.annuli).isEmbedding
  smooth_band b := by
    obtain ⟨g, hg, hgT, hi⟩ := K.smooth_band b
    exact ⟨fun p => g ((1, 1) - p), hg.comp (by fun_prop), fun t s => hgT (σ t) (σ s), fun t s =>
      injective_fderiv_comp_sub (hg.differentiable (by decide)) _ _ (hi (σ t) (σ s))⟩
  smooth_annulus j := by
    obtain ⟨g, hg, hgT, hi⟩ := K.smooth_annulus j
    refine ⟨fun p => g ((0, 1) - p), hg.comp (by fun_prop), fun θ s => ?_, fun θ s =>
      injective_fderiv_comp_sub (hg.differentiable (by decide)) _ _ ?_⟩
    · have h := hgT (-θ) (σ s)
      rw [Circle.exp_neg] at h
      change g (0 - θ, 1 - (s : ℝ)) = _
      rw [zero_sub]
      exact h
    · simpa using hi (-θ) (σ s)
  label := K.label
  slot := ((Equiv.refl _).prodCongr Bool.involutive_not.toPerm).trans (K.slot.trans
    ((finCongr (List.length_map ..).symm).sumCongr (finCongr (List.length_map ..).symm)))
  slot_spec b e := by
    have h := K.slot_spec b (!e)
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Function.Involutive.coe_toPerm]
    rcases hk : K.slot (b, !e) with k | k <;> rw [hk] at h <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    all_goals
      refine ⟨by simpa [reverseLetter] using congrArg reverseLetter h.1, fun s => ?_⟩
      have := h.2 (σ s)
      rw [ribbonEnd_symm, Bool.not_not] at this
      simpa [reverseParameters_inl, symm_end] using this
  mem_Icc x := K.mem_Icc _
  mem_Ioo x := by
    rcases K.mem_Ioo (reverseParameters _ _ x) with h | ⟨b, e, s, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨b, !e, σ s, (reverseParameters _ _).injective (h.trans ?_)⟩
      rw [reverseParameters_inl, symm_end, Bool.not_not, symm_symm]
  straight := by
    obtain ⟨δ, hδ, h₁, h₂⟩ := K.straight
    refine ⟨δ, hδ, fun b e t s ht => ?_, fun x hx => ?_⟩
    · have h := h₁ b (!e) (σ t) (σ s) (by rwa [abs_symm_sub])
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
        Function.Involutive.coe_toPerm]
      rcases hk : K.slot (b, !e) with k | k <;> rw [hk] at h <;>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
      all_goals
        dsimp only at h
        rw [ribbonEnd_symm, Bool.not_not, abs_symm_sub] at h
        exact h
    · obtain ⟨b, e, t, s, ht, h⟩ := h₂ _ hx
      refine ⟨b, !e, σ t, σ s, by rwa [abs_symm_sub],
        (reverseParameters _ _).injective (h.trans ?_)⟩
      rw [reverseParameters_inl, symm_symm, symm_symm]

/-- A reversed tangle is drawn by the reversed strips. -/
theorem IsDrawnBy.reverse {K : RibbonTangle Lab} {s t : List (Lab × Bool)} {n : ℕ}
    {g : Fin n → I × I → ℝ × ℝ × ℝ} (h : IsDrawnBy K s t g) :
    IsDrawnBy (reverse K) (s.map reverseLetter) (t.map reverseLetter)
      fun i p => g i (σ p.1, σ p.2) := by
  obtain ⟨rfl, rfl, ha, e, he⟩ := h
  exact ⟨rfl, rfl, ha, e, fun b p => he b (σ p.1, σ p.2)⟩

/-- Reversing the parameters of a strip exchanges the two directions. -/
theorem along_symm (d : Bool) (p : I × I) : along d (σ p.1, σ p.2) = along (!d) p := by
  cases d <;> simp [along]

/-- A reversed full twist is a full twist. -/
theorem IsFullTwist.reverse {K : RibbonTangle Lab} {x : Lab × Bool} (h : IsFullTwist K x) :
    IsFullTwist (reverse K) (reverseLetter x) := by
  have := IsDrawnBy.reverse h
  simp only [along_symm] at this
  exact this

/-- A reversed cup is a cup. -/
theorem IsCup.reverse {K : RibbonTangle Lab} {x : Lab × Bool} (h : IsCup K x) :
    IsCup (reverse K) (reverseLetter x) := by
  have := IsDrawnBy.reverse h
  simp only [along_symm] at this
  exact this

/-- A reversed cap is a cap. -/
theorem IsCap.reverse {K : RibbonTangle Lab} {x : Lab × Bool} (h : IsCap K x) :
    IsCap (reverse K) (reverseLetter x) := by
  have := IsDrawnBy.reverse h
  simp only [along_symm] at this
  exact this

/-! ### Existence -/

/-- **Every letter has a full twist.** -/
theorem exists_isFullTwist (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsFullTwist K x := by
  obtain ⟨a, d⟩ := x
  obtain ⟨T, hs, ht, hb, ha, hT⟩ := RibbonTangle.exists_isStdTwist a
  have h : IsFullTwist T (a, true) := ⟨hs, ht, ha, finCongr hb, hT⟩
  cases d
  · exact ⟨_, h.reverse⟩
  · exact ⟨T, h⟩

/-- **Every letter has a cup.** -/
theorem exists_isCup (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsCup K x := by
  obtain ⟨a, d⟩ := x
  obtain ⟨T, hs, ht, hb, ha, hT⟩ := RibbonTangle.exists_isStdCup a
  have h : IsCup T (a, false) := ⟨hs, ht, ha, finCongr hb, hT⟩
  cases d
  · exact ⟨T, h⟩
  · exact ⟨_, h.reverse⟩

/-- **Every letter has a cap.** -/
theorem exists_isCap (x : Lab × Bool) : ∃ K : RibbonTangle Lab, IsCap K x := by
  obtain ⟨a, d⟩ := x
  obtain ⟨T, hs, ht, hb, ha, hT⟩ := RibbonTangle.exists_isStdCap a
  have h : IsCap T (a, false) := ⟨hs, ht, ha, finCongr hb, hT⟩
  cases d
  · exact ⟨T, h⟩
  · exact ⟨_, h.reverse⟩

/-- **Two letters have a crossing of each sign.** -/
theorem exists_isCrossing (ε : Bool) (x y : Lab × Bool) :
    ∃ K : RibbonTangle Lab, IsCrossing K ε x y := by
  obtain ⟨T, hs, ht, hb, ha, hT⟩ := RibbonTangle.exists_isStdCrossing ε x.2 y.2 x.1 y.1
  exact ⟨T, hs, ht, ha, finCongr hb, hT⟩

end ComparisonTheorems.RibbonTangleFunctor

end
