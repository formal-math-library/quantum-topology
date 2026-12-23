/-
The crossings of two waves beside a passage back to its side.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NonunitPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnSpots

/-!
# Crossings beside a return

Beside a passage back between gaps no passage of the part joins two spots. Two waves from the two
classes of spots cover disjoint times, so over three periods or more they have three passages
across strips of each part, between gaps.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.notMem_spots_of_return`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_three_crossings`
-/

open Set Function Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} (hT : F.IsTautCircle γ)
include hT

/-- **Beside a passage back no passage joins two spots.** -/
theorem notMem_spots_of_return {k j : ℤ} {u w : ℝ} {c : ℝ → ℂ}
    (hj : HasLevel (F.crossingEnds γ k) j) (hc : F.IsPassage γ k u w c) (hu : c u ∉ spots)
    (hw : c w ∉ spots) (hre : (c u).re = (c w).re) {k' : ℤ} {u' w' : ℝ} {c' : ℝ → ℂ}
    (hk' : stripPart k' = stripPart k) (h' : F.IsPassage γ k' u' w' c') (hu' : c' u' ∈ spots) :
    c' w' ∉ spots := fun hw' => by
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul hk'
  -- in the strip of the return
  obtain ⟨d, hd, hdu, hdw⟩ : ∃ d, F.IsPassage γ k u' w' d ∧ d u' ∈ spots ∧ d w' ∈ spots := by
    have h := h'.add_lattice (-m) 0
    rw [show k + 2 * m + 2 * -m = k by ring] at h
    have key : ∀ {z : ℂ}, z ∈ spots → z + (((-m : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) ∈ spots :=
      fun ⟨p, q, hp, hq⟩ => ⟨p + 2 * -m, q, by simp [hp]; ring, by simp [hq]⟩
    exact ⟨_, h, key hu', key hw'⟩
  obtain ⟨right, hX⟩ : ∃ right : Bool, (c u).re = (sideSpot k right).re :=
    hc.left_mem.elim (fun g => ⟨false, g⟩) fun g => ⟨true, g⟩
  have hgu : IsGap (c u).im := hc.left_mem.elim (fun g => isGap_of_notMem_spots (m := k) g hu)
    fun g => isGap_of_notMem_spots (m := k + 1) (by simpa using g) hu
  have hgw : IsGap (c w).im := hc.right_mem.elim (fun g => isGap_of_notMem_spots (m := k) g hw)
    fun g => isGap_of_notMem_spots (m := k + 1) (by simpa using g) hw
  obtain ⟨p, q, hp, hq, hpq, hends⟩ : ∃ p q, IsGap p ∧ IsGap q ∧ p < q ∧
      (c u = ⟨(sideSpot k right).re, p⟩ ∧ c w = ⟨(sideSpot k right).re, q⟩ ∨
        c u = ⟨(sideSpot k right).re, q⟩ ∧ c w = ⟨(sideSpot k right).re, p⟩) := by
    rcases lt_trichotomy (c u).im (c w).im with g | g | g
    · exact ⟨_, _, hgu, hgw, g, .inl ⟨Complex.ext hX rfl, Complex.ext (hre ▸ hX) rfl⟩⟩
    · exact absurd (Complex.ext hre g) (hT.notNull _ _ _ _ hc)
    · exact ⟨_, _, hgw, hgu, g, .inr ⟨Complex.ext hX rfl, Complex.ext (hre ▸ hX) rfl⟩⟩
  -- from the side of the return a spot turns back to a gap
  have hturn : ∀ {τ τ' : ℝ}, τ = u' ∧ τ' = w' ∨ τ = w' ∧ τ' = u' → d τ ∈ spots → d τ' ∈ spots →
      (d τ).re ≠ (sideSpot k right).re := by
    intro τ τ' hτ hs hs' he
    obtain ⟨-, n, -, hn⟩ := id hs
    have hτv : d τ = ⟨(sideSpot k right).re, n⟩ := Complex.ext he hn
    obtain ⟨-, ⟨hg, -⟩, -⟩ := hT.exists_turn_of_spot hc hends hp hq hpq hd (N := n) (z := d τ') (by
      rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hτv, rfl⟩, .inr ⟨rfl, hτv⟩])
    obtain ⟨-, l, -, hl⟩ := hs'
    rw [hl] at hg
    simp [IsGap] at hg
  have e₁ := hturn (.inl ⟨rfl, rfl⟩) hdu hdw
  have e₂ := hturn (.inr ⟨rfl, rfl⟩) hdw hdu
  have hsame : (d w').re = (d u').re := by
    rcases hd.left_mem with g | g <;> rcases hd.right_mem with g' | g' <;> cases right <;>
      simp [sideSpot, g, g'] at e₁ e₂ ⊢
  have e := (hd.step_of_spot hT.isCrossingCircle hT.cross_dividing hj (hT.notNull _ _ _ _ hd)
    (.inl ⟨rfl, rfl⟩) hdu 0 0).1 hdw
  simp only [endHeight_of_mem _ hdu, endHeight_of_mem _ hdw, hsame] at e
  exact hT.notNull _ _ _ _ hd (Complex.ext hsame.symm (by linarith))

omit [T2Space M] in
/-- **Three crossings.** Two waves from the two classes of spots over three periods or more have,
in each part, three passages across between gaps that start at different times modulo `1`. -/
theorem exists_three_crossings {i : Fin 3} (hi : i ≠ 0) {a b a' b' : ℝ} {d d' : ℝ → ℂ}
    (h : F.IsReturn (fun t => (γ t : M)) a b d) (h' : F.IsReturn (fun t => (γ t : M)) a' b' d')
    (hlen : b < a + 1) (ha : (γ a : M) ∈ D) (ha' : (γ a' : M) ∈ D)
    (hoff : ∀ t ∈ Ioo a b, (γ t : M) ∉ D) (hoff' : ∀ t ∈ Ioo a' b', (γ t : M) ∉ D)
    (hcl : latticeClass (d a) ≠ latticeClass (d' a')) {P P' : ℤ} (hP : 3 ≤ |P|) (hP' : 3 ≤ |P'|)
    (hre : (d b).re = (d a).re + P) (hre' : (d' b').re = (d' a').re + P') :
    ∃ f : Fin 3 → ℝ, (∀ x y, ∀ l : ℤ, f x = f y + l → x = y) ∧
      ∀ x, ∃ k w c, stripPart k = i ∧ F.IsPassage γ k (f x) w c ∧ c (f x) ∉ spots ∧
        c w ∉ spots ∧ (c (f x)).re ≠ (c w).re := by
  have hpass : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsReturn (fun t => (γ t : M)) a b d →
      ∀ {k : ℤ} {s t : ℝ}, a < s → s < t → t < b →
      ((d s).re = k / 2 ∧ (d t).re = ((k : ℝ) + 1) / 2 ∨
        (d s).re = ((k : ℝ) + 1) / 2 ∧ (d t).re = k / 2) →
      (∀ x ∈ Ioo s t, (d x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      F.IsPassage γ k s t d ∧ d s ∉ spots ∧ d t ∉ spots ∧ (d s).re ≠ (d t).re := by
    intro a b d hd k s t hs hst ht he hin
    have hI : Icc s t ⊆ Ioo a b := fun x hx => ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩
    refine ⟨⟨hst, hd.continuousOn.mono (hI.trans Ioo_subset_Icc_self), hin,
      fun x hx => (hd.lift x (hI (Ioo_subset_Icc_self hx))).2, ?_, ?_⟩,
      (hd.lift s (hI (left_mem_Icc.2 hst.le))).1, (hd.lift t (hI (right_mem_Icc.2 hst.le))).1, ?_⟩
    · exact he.elim (fun g => .inl g.1) fun g => .inr g.1
    · exact he.elim (fun g => .inr g.2) fun g => .inl g.2
    · rcases he with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g'] <;> intro e <;> linarith
  -- the two waves are apart
  have hmove : ∀ (l : ℤ) (t : ℝ), (γ (t + l) : M) = γ t := fun l t =>
    congrArg Subtype.val (hT.isCrossingCircle.apply_add_int t l)
  have hapart : ∀ (l : ℤ) {x x' : ℝ}, x ∈ Ioo a b → x' ∈ Ioo a' b' → x ≠ x' + l := by
    intro l x x' hx hx' e
    have heq : a = a' + l := by
      rcases lt_trichotomy a (a' + l) with g | g | g
      · exact absurd ((hmove l a').symm ▸ ha')
          (hoff _ ⟨g, by linarith [hx'.1, hx.2]⟩)
      · exact g
      · refine absurd ha ?_
        rw [show a = a - l + l by ring, hmove l]
        exact hoff' _ ⟨by linarith, by linarith [hx.1, hx'.2]⟩
    have hlim : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsReturn (fun t => (γ t : M)) a b d →
        Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] a) (𝓝 (latticeClass (d a))) :=
      fun hd => F.tendsto_torusPoint_of_lift
        ((hd.continuousOn _ (left_mem_Icc.2 hd.lt.le)).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hd.lt)))
        (eventually_of_mem (Ioo_mem_nhdsGT hd.lt) hd.lift)
    have hto : Tendsto (fun s : ℝ => s - l) (𝓝[>] a) (𝓝[>] a') :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun s : ℝ => s - l).tendsto' a a'
        (by linarith)).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun s (hs : a < s) =>
          show a' < s - l by linarith⟩
    refine hcl (tendsto_nhds_unique (hlim h) (((hlim h').comp hto).congr fun s => ?_))
    show F.torusPoint (γ (s - l) : M) = _
    rw [← hmove l (s - l), sub_add_cancel]
  obtain ⟨k₁, k₂, t₁, t₂, t₃, t₄, hk₁, hk₂, h1, h12, h23, h34, h4, he₁, he₂, hin₁, hin₂⟩ :=
    h.exists_two_crossings hi hP hre
  obtain ⟨k₃, -, s₁, s₂, s₃, s₄, hk₃, -, g1, g12, g23, g34, g4, he₃, -, hin₃, -⟩ :=
    h'.exists_two_crossings hi hP' hre'
  have m₁ : t₁ ∈ Ioo a b := ⟨h1, by linarith⟩
  have m₃ : t₃ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have n₁ : s₁ ∈ Ioo a' b' := ⟨g1, by linarith⟩
  have hd : ∀ l : ℤ, t₁ ≠ t₃ + l := fun l e => by
    have e1 : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith)
    have e2 : -1 < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
    omega
  refine ⟨![t₁, t₃, s₁], fun x y l e => ?_, fun x => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp at e ⊢
    · exact hd l e
    · exact hapart l m₁ n₁ e
    · exact hd (-l) (by push_cast; linarith)
    · exact hapart l m₃ n₁ e
    · exact hapart (-l) m₁ n₁ (by push_cast; linarith)
    · exact hapart (-l) m₃ n₁ (by push_cast; linarith)
  · fin_cases x
    · exact ⟨k₁, t₂, d, hk₁, hpass h h1 h12 (by linarith) he₁ hin₁⟩
    · exact ⟨k₂, t₄, d, hk₂, hpass h (show a < t₃ by linarith) h34 h4 he₂ hin₂⟩
    · exact ⟨k₃, s₂, d', hk₃, hpass h' g1 g12 (by linarith) he₃ hin₃⟩

end Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle

end
