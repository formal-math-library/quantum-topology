import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TwistLoop

/-!
# Curves meeting in one point

Two curves which cross transversely in one point are carried to one another by two twists and an
isotopy: the twist of each along a band of the other gives the curve that rounds their crossing.

## Main results

* `Canon.exists_bands_twist_eq`: the two twisted curves are isotopic;
* `Canon.exists_image_eq_of_ncard_eq_one`: with the cores of the twists named;
* `Canon.isTwistEquivalentIn_of_ncard_eq_one`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A simple closed curve with its parameter shifted. -/
lemma SimpleClosedCurve.exists_shift (γ : SimpleClosedCurve (𝓡 2) F) (c : ℝ) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) F, (∀ t, γ' t = γ (t + c)) ∧ γ'.range = γ.range ∧
      ∀ t, γ'.velocity t = γ.velocity (t + c) := by
  have hu : IsParameterChange fun t : ℝ => t + c :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, ⟨1, .inl rfl, fun t => by push_cast; ring⟩⟩
  refine ⟨γ.reparam _ hu, fun t => rfl, γ.range_reparam hu, fun t => ?_⟩
  change mfderiv 𝓘(ℝ) (𝓡 2) (fun s => γ (s + c)) t (1 : ℝ) = _
  rw [show (fun s : ℝ => γ (s + c)) = fun s => γ (1 * s + c) from funext fun s => by rw [one_mul]]
  refine (γ.mfderiv_affine_comp 1 c t).trans ?_
  simp only [one_mul, one_smul]
  rfl

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Of two curves with one crossing, at parameter zero, the twist of each along a band of the
other is, up to isotopy inside an open set which holds them, one curve: the rounded crossing. The
cross line of either band runs along the twisted curve. -/
theorem exists_bands_twist_eq (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (h0 : a 0 = b 0)
    (ht : a.IsTransverse b) (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) :
    ∃ (β β' : ℝ × ℝ → F) (r : ℝ) (k k' : F → F), 0 < r ∧
      IsAnnularBand (𝓡 2) β ∧ range β ⊆ U ∧ (∀ x, β (x, 0) = b x) ∧
      (∀ s, β (0, s) = a (squeezeLine r s)) ∧
      IsAnnularBand (𝓡 2) β' ∧ range β' ⊆ U ∧ (∀ x, β' (x, 0) = a x) ∧
      (∀ s, β' (0, s) = b (squeezeLine r s)) ∧
      IsIsotopicToIdIn (𝓡 2) U k ∧ IsIsotopicToIdIn (𝓡 2) U k' ∧
      k '' (Band.twist β 1 '' a.range) = k' '' (Band.twist β' 1 '' b.range) := by
  obtain ⟨e, w, hes, hfb, hcore, heU⟩ := exists_isFibredBand o h0 ht
    (fun s t h => (h1 s t h).1) hU hb
  obtain ⟨e', w', δ, hδ, hfb', hcore', heU', hswap⟩ := exists_isFibredBand_swap o hes hfb hcore
    (fun s t h => (h1 t s h.symm).2) hU ha
  -- one width and one size of corner for both bands
  have hw := hfb.band.pos
  have hw' := hfb'.band.pos
  obtain ⟨r, hr, hrw, hrw'⟩ : ∃ r, 0 < r ∧ r < w ∧ r < w' :=
    ⟨min w w' / 2, by positivity, by linarith [min_le_left w w'], by linarith [min_le_right w w']⟩
  obtain ⟨ε, hε, hεr, hεδ⟩ : ∃ ε, 0 < ε ∧ 2 * ε ≤ r ∧ 2 * ε < δ :=
    ⟨min r δ / 4, by positivity, by linarith [min_le_left r δ], by linarith [min_le_right r δ]⟩
  have hr4 : r < 1 / 4 := by linarith [hfb.width_lt]
  -- each curve is carried to the rounded crossing
  have side : ∀ (f : ℝ × ℝ → F) (c d : SimpleClosedCurve (𝓡 2) F) (v : ℝ), IsFibredBand f c v →
      r < v → f '' strip v ⊆ U → c.range ⊆ U → (∀ x, f (x, 0) = d x) →
      ∃ (β : ℝ × ℝ → F) (k : F → F), IsAnnularBand (𝓡 2) β ∧ range β ⊆ U ∧
        (∀ x, β (x, 0) = d x) ∧ (∀ s, β (0, s) = c (squeezeLine r s)) ∧
        IsIsotopicToIdIn (𝓡 2) U k ∧
        k '' (Band.twist β 1 '' c.range) = cornerRange f c v (cornerPath ε) := by
    intro f c d v hf hrv hfU hcU hd
    obtain ⟨Φ, hΦ, -, hTim⟩ := hf.exists_twist_cornerRange hr hrv
    obtain ⟨hβ, hrange⟩ := (hf.band.mono hr hrv.le).isBand_squeezeLine
    set β := fun q : ℝ × ℝ => f (q.1, squeezeLine r q.2) with hβdef
    have hβU : range β ⊆ U := fun x hx => hfU (image_mono
      (fun q hq => lt_trans (show |q.2| < r from hq) hrv) (hrange ▸ hx))
    obtain ⟨γ, γ', hγ, hγ', k, hk, him⟩ := hf.exists_isIsotopicToIdIn_cornerLoops o hU hfU hcU hΦ
      (isCornerPath_cornerPath hε hεr hr4) hrv
    exact ⟨β, k, hβ, hβU, fun x => by simp [hβdef, squeezeLine, hd],
      fun s => hf.fibre _ ((abs_squeezeLine_lt hr s).trans hrv), hk,
      by rw [hTim, ← hγ, him, hγ']⟩
  obtain ⟨β, k, hβ, hβU, hβ0, hβs, hk, hka⟩ := side e a b w hfb hrw heU ha hcore
  obtain ⟨β', k', hβ', hβU', hβ0', hβs', hk', hkb⟩ := side e' b a w' hfb' hrw' heU' hb hcore'
  refine ⟨β, β', r, k, k', hr, hβ, hβU, hβ0, hβs, hβ', hβU', hβ0', hβs', hk, hk', ?_⟩
  rw [hka, hkb, cornerRange_comm hfb hfb' hcore hcore' hswap hε (by linarith) (by linarith) hεδ]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Two curves which cross in one point, shifted so that they cross at parameter zero. -/
theorem exists_shift_crossing {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) :
    ∃ a' b' : SimpleClosedCurve (𝓡 2) F, a'.range = a.range ∧ b'.range = b.range ∧
      a' 0 = b' 0 ∧ a'.IsTransverse b' ∧
      ∀ s t, a' s = b' t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a.range ∩ b.range := by rw [hp]; exact mem_singleton p
  obtain ⟨a', ha', hra, hva⟩ := a.exists_shift s₀
  obtain ⟨b', hb', hrb, hvb⟩ := b.exists_shift t₀
  refine ⟨a', b', hra, hrb, by rw [ha', hb', zero_add, zero_add, hs₀, ht₀], fun s t h => ?_,
    fun s t h => ?_⟩
  · rw [hva, hvb]
    exact ht _ _ (by rw [← ha', ← hb']; exact h)
  · have hmem : a' s ∈ a.range ∩ b.range := ⟨hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨t, h.symm⟩⟩
    rw [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := a.injective_mod s₀ (s + s₀) (by rw [hs₀, ← ha', hmem])
    obtain ⟨n, hn⟩ := b.injective_mod t₀ (t + t₀) (by rw [ht₀, ← hb', ← h, hmem])
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩

/-- Two curves in an open set of an oriented surface which cross transversely in one point are
carried to one another by a composite of twists along bands inside the set with either curve as
core and isotopies inside the set. -/
theorem exists_image_eq_of_ncard_eq_one (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) (G : (F → F) → Prop)
    (hiso : ∀ h, IsIsotopicToIdIn (𝓡 2) U h → G h)
    (htwist : ∀ (n : ℤ) (e : ℝ × ℝ → F), IsAnnularBand (𝓡 2) e → range e ⊆ U →
      (range (fun x => e (x, 0)) = a.range ∨ range (fun x => e (x, 0)) = b.range) →
      G (Band.twist e n))
    (hcomp : ∀ g h, G g → G h → G (g ∘ h)) :
    ∃ T : F → F, G T ∧ T '' a.range = b.range := by
  obtain ⟨a', b', hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  rw [← hra, ← hrb] at htwist ⊢
  obtain ⟨β, β', r, k, k', -, hβ, hβU, hβ0, -, hβ', hβU', hβ0', -, hk, hk', heq⟩ :=
    exists_bands_twist_eq o hU (hra ▸ ha) (hrb ▸ hb) h0 ht' hone
  obtain ⟨l, hl, hlk, -⟩ := hk'.exists_inverse
  refine ⟨Band.twist β' (-1) ∘ l ∘ k ∘ Band.twist β 1,
    hcomp _ _ (htwist _ β' hβ' hβU' (.inl (congrArg range (funext hβ0'))))
      (hcomp _ _ (hiso l hl) (hcomp _ _ (hiso k hk)
        (htwist _ β hβ hβU (.inr (congrArg range (funext hβ0)))))), ?_⟩
  rw [image_comp, image_comp, image_comp, heq, hlk.image_image]
  exact LeftInverse.image_image (fun x => by
    rw [← Band.twist_add hβ', neg_add_cancel, Band.twist_zero hβ']) _

/-- Two curves in an open set of an oriented surface which cross transversely in one point are
twist equivalent inside the set. -/
theorem isTwistEquivalentIn_of_ncard_eq_one (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) :
    IsTwistEquivalentIn U a b := by
  obtain ⟨T, ⟨hT, hfix⟩, him⟩ := exists_image_eq_of_ncard_eq_one o hU ha hb ht h1
    (fun T => IsTwistGenerated (𝓡 2) T ∧ EqOn T id Uᶜ)
    (fun h hh => ⟨.of_isotopy hh.isCompactlyIsotopicToId, fun _ hx => hh.apply_of_notMem hx⟩)
    (fun n e he heU _ => ⟨.twist n he, fun x hx => Band.twist_of_notMem (fun h => hx (heU h)) n⟩)
    fun g h hg hh => ⟨hg.1.comp hh.1, fun x hx => (congrArg g (hh.2 hx)).trans (hg.2 hx)⟩
  exact ⟨T, hT, hfix, him⟩

end Canon
