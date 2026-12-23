/-
The step of the descent, assembled.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.MiddleLevel
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThinLevel
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveCount
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveLevel
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Band
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.DividingPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Switch
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.SwitchModel
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ThinWave

/-!
# The step of the descent

A least bottom circle has two waves, and against the zero data of the pair one of them is thin in
a part. A thin wave in a part of multiplicity three or more keeps one level there, so it gives a
circle on a band with fewer crossings, and the switch makes it a bottom circle. So does a wave
against a top circle off the dividing disc. What is left is that the top circle meets the dividing
one and thin waves are in parts of multiplicity two alone and keep no level.

## Main results

* `Manifold3.SeifertIsotopy.IsThinIn.exists_levelThrough`
* `Manifold3.SeifertIsotopy.LevelBlocks.isOfType`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_step`
-/

open Set Function Topology MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A thin segment that runs from a spot over two periods or more, in a part of multiplicity
three or more, keeps the level of a winding that turns once. -/
theorem IsThinIn.exists_levelThrough {α β : Fin 3 → ℤ} {i : Fin 3} {c : ℝ → ℂ} {a b : ℝ}
    (h : IsThinIn α β i c a b) (hi : i ≠ 0) (hβ : 3 ≤ β i) (hcop : IsCoprime (α i) (β i))
    (hab : a < b) (hc : ContinuousOn c (Icc a b)) (ha : c a ∈ spots) {p : ℤ} (hp : 2 ≤ |p|)
    (hre : (c b).re = (c a).re + p) :
    ∃ d : ℤ, (α i + β i * d = 1 ∨ α i + β i * d = -1) ∧ IsLevelThrough d i c a b := by
  obtain ⟨k, u, w, hk, hu, huw, hw, hend, hin⟩ := exists_part_passage hi hab hc ha hp hre
  obtain ⟨d, hd, hlev⟩ := h.exists_level hβ hk hu huw hw hend hin
  refine ⟨d, ?_, hlev⟩
  obtain ⟨x, y, hxy⟩ := hcop
  have h0 : α i + β i * d ≠ 0 := fun h0 => by
    have : β i ∣ 1 := ⟨y - x * d, by linear_combination -hxy + x * h0⟩
    have := Int.le_of_dvd one_pos this
    omega
  rw [abs_le] at hd
  omega

namespace LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- The surface with sides that carries blocks has genus two. -/
theorem isOfType (X : LevelBlocks o L A A') : Surface.IsOfType L 2 0 0 :=
  (X.isSweep.isOfType_middle X.small.1 X.small.2 X.mem).of_homeomorph
    ((X.map.image _).trans (Homeomorph.setCongr X.image_level))

/-- **The step**, given the case of multiplicity two for blocks with cores among the given ones
whose dividing circle meets that of the pair least among all such blocks with least bottom. -/
theorem exists_step (X₀ : LevelBlocks o L A A') (hpair : IsPair L A A' E E')
    (hX₀ : X₀.IsReady E E') (hDF : X₀.IsFramed D F)
    (hleast₀ : ∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
      Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hne : (D ∩ E ∩ L).Nonempty)
    (hdiv : ∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
      Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E)
    (hindex2 : ∀ X : LevelBlocks o L A A', X.IsReady E E' → X.CoresIn X₀ →
      ∀ D₁ F₁ (Φ : LevelFrame L A A' D₁ F₁ X.α X.β), X.IsFramed D₁ F₁ → X.IsModelFrame Φ →
      (D₁ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard →
      (∀ D₂ F₂, X.IsFramed D₂ F₂ → (D₁ ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard) →
      (∀ x : L, (x : M) ∈ F₁ → (x : M) ∈ D₁ → (x : M) ∉ E) →
      ∀ (γ : ℝ → M) (a b a' b' : ℝ) (c c' : ℝ → ℂ), Continuous γ → Periodic γ 1 →
      range γ = E ∩ L → (∀ x, InjOn γ (Ico x (x + 1))) → b < a + 1 → b' < a' + 1 →
      γ a ∈ D₁ → γ b ∈ D₁ → γ a' ∈ D₁ → γ b' ∈ D₁ → (∀ t ∈ Ioo a b, γ t ∉ D₁) →
      (∀ t ∈ Ioo a' b', γ t ∉ D₁) → Disjoint (γ '' Ioo a b) (γ '' Ioo a' b') →
      Φ.IsReturn γ a b c → Φ.IsReturn γ a' b' c' → latticeClass (c a) = latticeClass 0 →
      latticeClass (c' a') = latticeClass (1 / 2 : ℝ) →
      (c b = c a + (X.β 0 + X.α 0 * Complex.I) ∨ c b = c a - (X.β 0 + X.α 0 * Complex.I)) →
      (c' b' = c' a' + (X.β 0 + X.α 0 * Complex.I) ∨
        c' b' = c' a' - (X.β 0 + X.α 0 * Complex.I)) →
      ∀ (γ' : ℝ → M) (u v u' v' : ℝ) (i i' : Fin 3) (W W' : M → Circle),
        (∃ K, IsPair L A A' E K ∧ range γ' ⊆ K ∧ (F₁ ∩ K ∩ L).Nonempty) →
        i ≠ 0 → i' ≠ 0 → Φ.IsPartTurn i W → Φ.IsPartTurn i' W' →
        Disjoint (γ' '' Ioo u v) (γ' '' Ioo u' v') →
        (∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ k →
          (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u v).Nonempty) →
        (∀ t₁ t₂ k, 2 ≤ |k| → Φ.IsPiece γ i' t₁ t₂ → HasWinding W' γ t₁ t₂ k →
          (γ '' Ioo t₁ t₂ ∩ γ' '' Ioo u' v').Nonempty) →
        (IsThinIn X.α X.β i c a b ∨ IsThinIn X.α X.β i c' a' b' ∨ IsThinIn X.α X.β i' c a b ∨
          IsThinIn X.α X.β i' c' a' b') →
        (∀ j, j ≠ 0 → (IsThinIn X.α X.β j c a b ∨ IsThinIn X.α X.β j c' a' b') → X.β j = 2) →
        (∀ j d, j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) →
          ¬IsLevelThrough d j c a b ∧ ¬IsLevelThrough d j c' a' b') →
        (F₁ ∩ E ∩ L).Finite → Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F₁) →
        Φ.HasEssentialPieces E →
        (∀ (Y : LevelBlocks o L A A') (D₂ F₂ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
          Y.IsFramed D₂ F₂ → (D₂ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard →
          (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ E) →
          (F₁ ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard) →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard) :
    ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X₀ ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
  -- blocks with the fewest crossings of the dividing circle
  obtain ⟨D₂, F₂, K₂, h₂, heq₂, -, -, -, -, -, htri₂, -⟩ :=
    X₀.exists_zero_data_of_pair hpair hDF (fun D₁ F₁ => hleast₀ X₀ D₁ F₁ hX₀ fun _ h => h)
      fun D₁ F₁ => hdiv X₀ D₁ F₁ hX₀ fun _ h => h
  obtain ⟨⟨X, D₀, F₀⟩, ⟨hX, hcores, hD₀, heq₀, htri₀⟩, hminF⟩ := exists_minimalFor_of_wellFoundedLT
    (fun p : LevelBlocks o L A A' × Set M × Set M => p.1.IsReady E E' ∧ p.1.CoresIn X₀ ∧
      p.1.IsFramed p.2.1 p.2.2 ∧ (p.2.1 ∩ E ∩ L).encard = (D ∩ E ∩ L).encard ∧
      ∀ x : L, (x : M) ∈ p.2.2 → (x : M) ∈ p.2.1 → (x : M) ∉ E)
    (fun p => (p.2.2 ∩ E ∩ L).encard) ⟨(X₀, D₂, F₂), hX₀, fun _ h => h, h₂, heq₂, htri₂⟩
  dsimp only at hX hcores hD₀ heq₀ htri₀
  suffices key : ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
      X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard by
    obtain ⟨X', D', F', h, hc, h'⟩ := key
    exact ⟨X', D', F', h, fun γ hγ => hcores γ (hc γ hγ), h'⟩
  obtain ⟨D₁, F₁, K, h₁, heq₁, hleast', hK, hfE, htE, hminE, htri, hpos⟩ :=
    X.exists_zero_data_of_pair hpair hD₀
      (fun D₁ F₁ h => heq₀.le.trans (hleast₀ X D₁ F₁ hX hcores h))
      fun D₁ F₁ => hdiv X D₁ F₁ hX hcores
  have heq := heq₁.trans heq₀
  have hminY : ∀ (Y : LevelBlocks o L A A') (D₂ F₂ : Set M), Y.IsReady E E' → Y.CoresIn X₀ →
      Y.IsFramed D₂ F₂ → (D₂ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard →
      (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D₂ → (x : M) ∉ E) →
      (F₁ ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard := fun Y D₂ F₂ hY hYc h₂ heq₂ htri₂ =>
    (hminE D₀ F₀ hD₀ rfl htri₀).trans ((le_total _ _).elim id fun h =>
      hminF (j := (Y, D₂, F₂)) ⟨hY, hYc, h₂, heq₂, htri₂⟩ h)
  obtain ⟨Φ, hΦ⟩ := h₁.2.2.1
  have hne' : (D₁ ∩ E ∩ L).Nonempty := encard_pos.1 (heq ▸ encard_pos.2 hne)
  obtain ⟨γ, hγ, hper, hrange, hinj, a, b, a', b', c, c', hab, hab', haD, hbD, haD', hbD', hoff,
    hoff', hdisj, hc, hc', hcl, hcl', hv, hv'⟩ := X.exists_waves hpair.1 h₁ Φ hleast' hne'
  -- each wave is short, as the other one is off it
  have hshort : ∀ {p q p' q' : ℝ}, q ≤ p + 1 → p' < q' → q' ≤ p' + 1 →
      Disjoint (γ '' Ioo p q) (γ '' Ioo p' q') → q < p + 1 := by
    intro p q p' q' hpq hpq' hq' hd
    by_contra hge
    have hone : ∀ t ∈ Ioo p' q', γ t = γ p := fun t ht => by
      by_contra hne
      have h1 := toIcoMod_mem_Ico one_pos p t
      have he : γ (toIcoMod one_pos p t) = γ t := hper.sub_zsmul_eq _
      refine disjoint_left.1 hd ⟨_, ⟨lt_of_le_of_ne h1.1 fun e => hne ?_, ?_⟩, he⟩
        ⟨t, ht, rfl⟩
      · rw [← he, ← e]
      · linarith [h1.2, not_lt.1 hge]
    have h1 : (2 * p' + q') / 3 ∈ Ioo p' q' := ⟨by linarith, by linarith⟩
    have h2 : (p' + 2 * q') / 3 ∈ Ioo p' q' := ⟨by linarith, by linarith⟩
    have := hinj p' ⟨h1.1.le, h1.2.trans_le hq'⟩ ⟨h2.1.le, h2.2.trans_le hq'⟩
      ((hone _ h1).trans (hone _ h2).symm)
    linarith
  -- a level wave is switched
  have hswitch : ∀ {p q : ℝ} {e : ℝ → ℂ} {j : Fin 3} {d : ℤ}, q < p + 1 → γ p ∈ D₁ → γ q ∈ D₁ →
      (∀ t ∈ Ioo p q, γ t ∉ D₁) → Φ.IsReturn γ p q e →
      (e q = e p + (X.β 0 + X.α 0 * Complex.I) ∨ e q = e p - (X.β 0 + X.α 0 * Complex.I)) →
      j ≠ 0 → (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) → IsLevelThrough d j e p q →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard := by
    intro p q e j d hpq hp hq ho he hev hj hd hlev
    obtain ⟨γ₂, γ₁, g₁, hc₂, hp₂, hi₂, hg₁, hγ₁, hhom, hlt⟩ := X.exists_band_circle hpair.1 h₁ Φ
      hleast' hγ hper hrange hinj hpq hp hq ho he hev hj hlev
    rw [← heq]
    exact X.exists_step_of_bandLine ⟨2, X.isOfType⟩ Φ hj (X.exists_model_bandLine hX Φ hΦ hj hd)
      hc₂ hp₂ hi₂ hg₁ hγ₁ hhom hlt
  -- a thin wave of higher multiplicity is level
  have hlevel : ∀ {p q : ℝ} {e : ℝ → ℂ} {j : Fin 3}, Φ.IsReturn γ p q e →
      (e q = e p + (X.β 0 + X.α 0 * Complex.I) ∨ e q = e p - (X.β 0 + X.α 0 * Complex.I)) →
      j ≠ 0 → IsThinIn X.α X.β j e p q → X.β j ≠ 2 →
      ∃ d, (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) ∧ IsLevelThrough d j e p q := by
    intro p q e j he hev hj hthin h2
    have h0 := X.two_le 0
    have hβ : 3 ≤ X.β j := by have := X.two_le j; omega
    rcases hev with h | h
    · exact hthin.exists_levelThrough hj hβ (X.blocks.isCoprime j) he.lt he.continuousOn
        he.mem_start (p := X.β 0) (le_abs.2 (Or.inl h0)) (by simp [h])
    · exact hthin.exists_levelThrough hj hβ (X.blocks.isCoprime j) he.lt he.continuousOn
        he.mem_start (p := -X.β 0) (le_abs.2 (Or.inr (by rwa [neg_neg]))) (by simp [h]; ring)
  by_cases hex : ∃ j d, j ≠ 0 ∧ (X.α j + X.β j * d = 1 ∨ X.α j + X.β j * d = -1) ∧
      (IsLevelThrough d j c a b ∨ IsLevelThrough d j c' a' b')
  · obtain ⟨j, d, hj, hd, h | h⟩ := hex
    exacts [hswitch (hshort hab hc'.lt hab' hdisj) haD hbD hoff hc hv hj hd h,
      hswitch (hshort hab' hc.lt hab hdisj.symm) haD' hbD' hoff' hc' hv' hj hd h]
  push Not at hex
  have hmeet := hK.2.2.1
  have hfin := finite_of_ncard_ne_zero (s := E ∩ K ∩ L) (by rw [hmeet]; norm_num)
  have htwo : (E ∩ K ∩ L).encard = 2 := by rw [← hfin.cast_ncard_eq, hmeet]; rfl
  rcases (hpos Φ).2 γ hγ hper (by simpa using hinj 0) hrange with
    ⟨hF, γ', u, v, u', v', i, i', W, W', hE'', hi, hi', hW, hW', hzd, hm, hm'⟩ | hcircle
  swap
  · -- a circle off the dividing disc makes the first wave level
    obtain ⟨i, W, hi, hW, hn⟩ := hcircle
    have hre : ∀ {p q : ℝ} {e : ℝ → ℂ}, (e q = e p + (X.β 0 + X.α 0 * Complex.I) ∨
        e q = e p - (X.β 0 + X.α 0 * Complex.I)) → ∃ m : ℤ, 2 ≤ |m| ∧ (e q).re = (e p).re + m := by
      intro p q e he
      have h0 := X.two_le 0
      rcases he with h | h
      · exact ⟨X.β 0, le_abs.2 (Or.inl h0), by simp [h]⟩
      · exact ⟨-X.β 0, le_abs.2 (Or.inr (by rwa [neg_neg])), by simp [h]; ring⟩
    obtain ⟨m, hm, hmre⟩ := hre hv
    obtain ⟨m', hm', hmre'⟩ := hre hv'
    obtain ⟨d, hd, hlev⟩ := hc.exists_level_of_encard_le hc' hW hi (X.blocks.isCoprime i)
      (X.two_le i) ((hinj a).mono (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hab))) hdisj hn
      ((encard_le_encard (s := range γ ∩ (K ∩ L)) (t := E ∩ K ∩ L)
        fun x hx => ⟨⟨(hrange.le hx.1).1, hx.2.1⟩, hx.2.2⟩).trans htwo.le) hm hmre hm' hmre'
    exact absurd hlev (hex i d hi hd).1
  have hcount : (range γ ∩ range γ').encard ≤ 2 := by
    refine (encard_le_encard (t := E ∩ K ∩ L) fun x hx => ?_).trans htwo.le
    have := hrange.le hx.1
    exact ⟨⟨this.1, hE'' hx.2⟩, this.2⟩
  refine hindex2 X hX hcores D₁ F₁ Φ h₁ hΦ heq hleast' htri γ a b a' b' c c' hγ hper hrange hinj
    (hshort hab hc'.lt hab' hdisj) (hshort hab' hc.lt hab hdisj.symm) haD hbD haD'
    hbD' hoff hoff' hdisj hc hc' hcl hcl' hv hv' γ' u v u' v' i i' W W' ⟨K, hK, hE'', hF⟩ hi hi'
    hW hW' hzd hm hm' (Φ.exists_isThinIn hc hc' hW hW' hdisj hzd hm hm' hcount)
    (fun j hj hthin => ?_)
    (fun j d hj hd => hex j d hj hd) hfE htE (hpos Φ).1 hminY
  by_contra h2
  rcases hthin with h | h
  · obtain ⟨d, hd, hlev⟩ := hlevel hc hv hj h h2
    exact (hex j d hj hd).1 hlev
  · obtain ⟨d, hd, hlev⟩ := hlevel hc' hv' hj h h2
    exact (hex j d hj hd).2 hlev

end LevelBlocks

end Manifold3.SeifertIsotopy

end
