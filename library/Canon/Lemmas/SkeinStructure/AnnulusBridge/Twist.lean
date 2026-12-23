/-
The framing relation of the skein of a plane region for bands in space.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.TwistField
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PlaneLinks
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PiecePhase

/-!
# The framing relation

A positive twist of the framing of placed bands multiplies their element in the skein of the
plane region by `v⁻¹`.  The bands are first replaced by bands with a wide flat strip which run
the same way; these have the same class, seen by the degrees over phases of their pieces outside
the cube.

## Main results

* `SkeinStructure.BandBridge.bandValue_twist`: the relation for bands in space.
* `SkeinStructure.BandBridge.linkValue_twist`: for placed links.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein
open Skein.StripSurgery (IsWide coord gap)
open Knot.BallCurve (vec)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {F : Set ℂ} {b : Fin n → ℝ × ℝ → R3} {φ : R3 → R3} {i₀ : Fin n}
  {t₀ c e : ℝ}

/-- The half turn of space about the vertical axis. -/
def zTurn : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => vec (-p 0) (-p 1) (p 2)
      map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a p => by ext k; fin_cases k <;> simp }

/-- The half turn in coordinates. -/
theorem zTurn_apply (p : R3) : zTurn p = vec (-p 0) (-p 1) (p 2) :=
  rfl

/-- The half turn is an involution. -/
theorem zTurn_zTurn (p : R3) : zTurn (zTurn p) = p := by
  ext k; fin_cases k <;> simp [zTurn_apply]

/-- The half turn fixes the standard cube. -/
theorem zTurn_image_standardBall : zTurn '' standardBall = standardBall := by
  have h : ∀ p ∈ standardBall, zTurn p ∈ standardBall := fun p hp k => by
    have := hp k
    fin_cases k <;> simpa [zTurn_apply] using this
  refine Subset.antisymm (image_subset_iff.2 h) fun p hp => ⟨zTurn p, h p hp, zTurn_zTurn p⟩

/-- The half turn preserves the orientation. -/
theorem isOrientedBall_zTurn :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (zTurn : R3 → R3) := by
  refine ⟨zTurn.contDiff.contMDiff, fun x => ?_,
    (LeftInverse.injective zTurn_zTurn).injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, zTurn.fderiv,
    Module.Basis.det_apply]
  simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply, zTurn_apply]

/-- The angle of the twist turns the other way seen from behind. -/
theorem twistAngle_neg (t : ℝ) : twistAngle (-t) = 2 * Real.pi - twistAngle t := by
  have h : ∀ x, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    have := (Real.smoothTransition.pos_denom x).ne'
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)), div_self this]
  rw [twistAngle, twistAngle, show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, h]
  ring

/-- The half turn takes the twisted strip to itself, run backwards. -/
theorem zTurn_twistedStrip (t s : ℝ) : zTurn (twistedStrip (t, s)) = twistedStrip (-t, -s) := by
  ext k
  fin_cases k <;>
    simp [zTurn_apply, twistedStrip, twistAngle_neg, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      neg_div]

/-- The half turn keeps the rectangle of the twisted strip. -/
theorem zTurn_image_twistedStrip :
    zTurn '' (twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
      twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have h : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, zTurn (twistedStrip q) ∈
      twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := fun ⟨t, s⟩ ⟨ht, hs⟩ =>
    ⟨(-t, -s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, (zTurn_twistedStrip t s).symm⟩
  refine Subset.antisymm (by rintro - ⟨-, ⟨q, hq, rfl⟩, rfl⟩; exact h q hq) ?_
  rintro - ⟨q, hq, rfl⟩
  exact ⟨_, h q hq, zTurn_zTurn _⟩

/-- A wide strip seen in the turned cube runs the other way. -/
theorem isWide_zTurn (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b (fun p => φ (zTurn p)) i₀ t₀ (-c) (-e) := by
  have hflat : ∀ t s : ℝ, zTurn !₂[-t, -s / 4, 0] = (!₂[t, s / 4, 0] : R3) := fun t s => by
    ext k; fin_cases k <;> simp [zTurn_apply, neg_div]
  refine ⟨h.isBandFamily, h.isOrientedBall.comp_euclidean isOrientedBall_zTurn
    zTurn_image_standardBall.subset, neg_ne_zero.2 h.c_ne, by rw [abs_neg, h.abs_e],
    fun t ht s hs => ?_, fun t ht s hs => ?_, ?_⟩
  · have := h.wide (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [mul_neg, mul_neg, ← neg_mul, ← neg_mul] at this
    rw [this, ← hflat t s, zTurn_zTurn]
  · have := h.strip (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [mul_neg, mul_neg, ← neg_mul, ← neg_mul] at this
    rw [this, ← hflat t s, zTurn_zTurn]
  · rw [← image_image φ zTurn, zTurn_image_standardBall, h.inter,
      ← image_image φ zTurn]
    congr 1
    ext p
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨_, ⟨(-t, -s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
        ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, rfl⟩, hflat t s⟩
    · rintro ⟨-, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      refine ⟨(-t, -s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩,
        ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, ?_⟩
      show (!₂[-t, -s / 4, 0] : R3) = zTurn !₂[t, s / 4, 0]
      rw [← hflat t s, zTurn_zTurn]

/-- A cube in which a wide strip runs forward. -/
theorem exists_forward_cube (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e) :
    ∃ (φ' : R3 → R3) (c' e' : ℝ),
      IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ' i₀ t₀ c' e' ∧ 0 < c' ∧
      φ' '' standardBall = φ '' standardBall ∧
      φ' '' (twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) =
        φ '' (twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  rcases h.c_ne.lt_or_gt with hc | hc
  · exact ⟨_, _, _, isWide_zTurn h, neg_pos.2 hc,
      by rw [← image_image φ zTurn, zTurn_image_standardBall],
      by rw [← image_image φ zTurn, zTurn_image_twistedStrip]⟩
  · exact ⟨φ, c, e, h, hc, rfl, rfl⟩

/-- Bands renumbered, run and faced as told by signs. -/
def reparam {m : ℕ} (b : Fin n → ℝ × ℝ → R3) (σ : Fin m → Fin n) (κ : Fin m → ℝ) (ε : ℝ)
    (i : Fin m) (p : ℝ × ℝ) : R3 :=
  b (σ i) (κ i * p.1, ε * p.2)

/-- Such bands keep a wide strip and cover the same set. -/
theorem isWide_reparam (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    (σ : Fin m ≃ Fin n) {κ : Fin m → ℝ} (hκ : ∀ i, κ i = 1 ∨ κ i = -1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    bandSet (reparam b σ κ ε) = bandSet b ∧
      IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) (reparam b σ κ ε) φ (σ.symm i₀)
        (κ (σ.symm i₀) * t₀) (κ (σ.symm i₀) * c) (ε * e) := by
  have hκsq : ∀ i, κ i * κ i = 1 := fun i => by rcases hκ i with h' | h' <;> simp [h']
  have hεsq : ε * ε = 1 := by rcases hε with h' | h' <;> simp [h']
  have hεabs : |ε| = 1 := by rcases hε with h' | h' <;> simp [h']
  have hset : bandSet (reparam b σ κ ε) = bandSet b := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨σ i, κ i * s, ε * t, by rwa [abs_mul, hεabs, one_mul], rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨σ.symm i, κ (σ.symm i) * s, ε * t, by rwa [abs_mul, hεabs, one_mul], ?_⟩
      simp only [reparam, σ.apply_symm_apply, ← mul_assoc, hκsq, hεsq, one_mul]
  have he : ∀ t s : ℝ, reparam b σ κ ε (σ.symm i₀)
      (κ (σ.symm i₀) * t₀ + κ (σ.symm i₀) * c * t, ε * e * s) = b i₀ (t₀ + c * t, e * s) := by
    intro t s
    simp only [reparam, σ.apply_symm_apply]
    congr 2
    · linear_combination (t₀ + c * t) * hκsq (σ.symm i₀)
    · linear_combination e * s * hεsq
  refine ⟨hset, ((h.isBandFamily.reindex σ.injective).comp_sign fun _ => hε).mulSign hκ,
    h.isOrientedBall,
    mul_ne_zero (by rcases hκ (σ.symm i₀) with h' | h' <;> simp [h']) h.c_ne,
    by rw [abs_mul, hεabs, h.abs_e, one_mul], fun t ht s hs => (he t s).trans (h.wide t ht s hs),
    fun t ht s hs => (he t s).trans (h.strip t ht s hs), ?_⟩
  rw [hset]
  exact h.inter

/-- **The phases of the pieces outside the cube.** -/
theorem exists_phase_of_isWide (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    (i : Fin n) :
    ∃ Θ : R3 → Circle, ContinuousOn Θ (bandSet b ∪ φ '' standardBall) ∧
      ∀ j k, HasDegree (fun s => Θ (b j (s, 0))) k → 0 ≤ k ∧ (j = i → 0 < k) := by
  obtain ⟨J, hC⟩ := exists_isCubeChart h.isOrientedBall
  have hc := h.abs_c_lt
  set d := (1 / 2 - 3 * |c|) / 2 with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d ≤ 1 / 4 := by linarith [abs_nonneg c]
  have hP : ∀ x t, x ∈ Icc (t₀ + 1 / 2) (t₀ + 1 / 2 + d) → |t| ≤ 1 →
      b i (x, t) ∉ φ '' standardBall := by
    intro x t hx ht hm
    have hle := (h.of_mem_image ht hm).2
    rw [StripSurgery.abs_coord, div_le_iff₀ (abs_pos.2 h.c_ne), gap] at hle
    obtain ⟨h1, h2⟩ := abs_le.1 hle
    rcases le_or_gt (round (x - t₀)) 0 with hk | hk
    · have : ((round (x - t₀) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hk
      linarith [hx.1]
    · have : (1 : ℝ) ≤ (round (x - t₀) : ℤ) := by exact_mod_cast hk
      linarith [hx.2]
  obtain ⟨Θ, hΘ, hdeg⟩ := exists_phase h.isBandFamily i hd0 (by linarith) hC.isClosed_cube
    (S := bandSet b ∪ φ '' standardBall)
    ((isClosed_bandSet h.isBandFamily).union hC.isClosed_cube) (fun x hx => hx.1.resolve_right hx.2)
    hP
  refine ⟨Θ, hΘ, fun j k hk => ?_⟩
  have := hdeg _ ((h.isBandFamily.1 j).continuous.comp (Continuous.prodMk_left 0))
    (fun u => Or.inl ⟨j, u, 0, by simp, rfl⟩) (fun u => h.isBandFamily.2.1 j u 0)
    (fun u _ => ⟨j, 1, id, one_pos, strictMono_id.strictMonoOn _, fun _ _ => rfl⟩) k hk
  exact ⟨this.1, fun hji => this.2 ⟨t₀ + 1 / 2 + d / 2, by rw [hji]; rfl⟩⟩

/-- Two families of bands with one set, the centre lines of the second being those of a family
with a wide strip and those of the first having their degrees, have one class. -/
theorem bandClass_eq_of_degrees
    (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
    {b₁ b₂ : Fin n → ℝ × ℝ → R3} (h₁ : IsBandsIn F b₁) (h₂ : IsBandsIn F b₂)
    (hset : bandSet b₁ = bandSet b₂) (hsub : bandSet b₁ ⊆ bandSet b ∪ φ '' standardBall)
    (hcentre : ∀ i s, b₂ i (s, 0) = b i (s, 0))
    (hdeg : ∀ (Θ : R3 → Circle), ContinuousOn Θ (bandSet b) → ∀ i k l,
      HasDegree (fun s => Θ (b₁ i (s, 0))) k → HasDegree (fun s => Θ (b i (s, 0))) l → k = l) :
    bandClass F b₁ h₁ = bandClass F b₂ h₂ := by
  refine bandClass_eq_of_bandSet_eq h₁ h₂ hset fun i => ?_
  obtain ⟨Θ, hΘ, hΘd⟩ := exists_phase_of_isWide h i
  refine ⟨Θ, hΘ.mono hsub, fun k hk => ?_, fun j k hk => ?_⟩
  · obtain ⟨l, hl⟩ := exists_hasDegree (γ := fun s => Θ (b i (s, 0)))
      ((hΘ.mono subset_union_left).comp_continuous
        ((h.isBandFamily.1 i).continuous.comp (Continuous.prodMk_left 0))
        fun s => ⟨i, s, 0, by simp, rfl⟩) fun s => by rw [h.isBandFamily.2.1]
    rw [hdeg Θ (hΘ.mono subset_union_left) i k l hk hl]
    exact (hΘd i l hl).2 rfl
  · simp only [hcentre] at hk
    exact (hΘd j k hk).1

/-- A band whose lower edge is an edge of another one, run forward, has the degree of that one. -/
theorem degree_eq_of_edge {b' : Fin n → ℝ × ℝ → R3} (hb : IsBandFamily (𝓡 3) b)
    (hb' : IsBandFamily (𝓡 3) b') (hset : bandSet b = bandSet b') {i : Fin n} {f : ℝ → ℝ} {y : ℝ}
    (hf : Continuous f) (hf1 : ∀ t, f (t + 1) = f t + 1) (hy : |y| ≤ 1)
    (he : ∀ t, b i (t, -1) = b' i (f t, y)) {Θ : R3 → Circle}
    (hΘ : ContinuousOn Θ (bandSet b')) {k l : ℤ} (hk : HasDegree (fun s => Θ (b i (s, 0))) k)
    (hl : HasDegree (fun s => Θ (b' i (s, 0))) l) : k = l := by
  have hc : Continuous fun s => Θ (b i (s, -1)) := hΘ.comp_continuous
    ((hb.1 i).continuous.comp (Continuous.prodMk_left _))
    fun s => hset ▸ ⟨i, s, -1, by simp, rfl⟩
  obtain ⟨k', hk'⟩ := exists_hasDegree hc fun s => by rw [hb.2.1]
  have e1 : (k' : ℝ) = 1 * k := hasDegree_edge hb (hset ▸ hΘ) i continuous_id (Or.inl rfl)
    (fun s => rfl) (t := -1) (by simp) (by simpa using hk') hk
  have e2 : (k' : ℝ) = 1 * l := hasDegree_edge hb' hΘ i hf (Or.inl rfl) hf1 hy
    (by simpa only [one_mul, ← he] using hk') hl
  have : (k : ℝ) = l := by linarith
  exact_mod_cast this

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- **The framing relation**: a positive twist in a cube over the region multiplies the element
by `v⁻¹`. -/
theorem bandValue_twist {k : Fin n} {a : ℝ × ℝ → R3} (hb : IsBandsIn F b)
    (hc : IsBandsIn F (update b k a)) (hρ : ∃ ρ : ℝ → ℝ, StrictMono ρ ∧ ∀ s, a (s, 0) = b k
        (ρ s, 0))
    (hφ : IsChartIn (thickening F) φ) {b₀ : Fin m → ℝ × ℝ → R3} (hb₀ : IsBandFamily (𝓡 3) b₀)
    (hset₀ : bandSet b = bandSet b₀) (hstrip : IsCrossStrip b₀ φ flatStrip)
    (hin : bandSet b ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : bandSet (update b k a) ∩ φ '' standardBall =
      φ '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : bandSet b \ φ '' standardBall = bandSet (update b k a) \ φ '' standardBall) :
    bandValue F v z (update b k a) hc = (↑v⁻¹ : R) • bandValue F v z b hb := by
  obtain ⟨b', i₁, t₁, c₁, e₁, hw, hset'⟩ := StripSurgery.exists_isWide hb₀ hφ.1 hstrip (hset₀ ▸ hin)
  obtain ⟨σ, hσ⟩ := hb.1.exists_edge_eq hw.isBandFamily (hset₀.trans hset'.symm)
  choose κ es f fa fc fd hκ hes hf hf1 hfa hfd hed using hσ
  obtain ⟨φ', c', e', hw', hc', hK, htw⟩ :=
    exists_forward_cube (isWide_reparam hw σ hκ (Or.inl rfl)).2
  have he' : e' = 1 ∨ e' = -1 := (abs_eq zero_le_one).1 hw'.abs_e
  obtain ⟨hset, hww⟩ := isWide_reparam hw' (Equiv.refl _) (κ := fun _ => 1) (fun _ => Or.inl rfl)
      he'
  rw [show e' * e' = 1 by rcases he' with h' | h' <;> simp [h'], one_mul, one_mul] at hww
  set b'' : Fin n → ℝ × ℝ → R3 :=
    reparam (reparam b' σ κ 1) (Equiv.refl (Fin n)) (fun _ => 1) e' with hb''
  have hset'' : bandSet b'' = bandSet b := by
    rw [hset, (isWide_reparam hw σ hκ (Or.inl rfl)).1, hset', hset₀]
  have hI : IsBandsIn F b'' := ⟨hww.isBandFamily, hset'' ▸ hb.2⟩
  have hball : φ' '' standardBall ⊆ thickening F := hK ▸ hφ.2
  -- the degrees of the centre lines of `b`
  have hdeg : ∀ (Θ : R3 → Circle), ContinuousOn Θ (bandSet b'') → ∀ i k l,
      HasDegree (fun s => Θ (b i (s, 0))) k → HasDegree (fun s => Θ (b'' i (s, 0))) l → k = l := by
    intro Θ hΘ i p q hp hq
    refine degree_eq_of_edge hb.1 hI.1 hset''.symm (hf i) (hf1 i) (y := e' * -es i)
      (by rcases he' with h' | h' <;> rcases hes i with h'' | h'' <;> simp [h', h''])
      (fun t => ?_) hΘ hp hq
    rw [(hed i t).1, hb'']
    simp only [reparam, Equiv.refl_apply, one_mul, ← mul_assoc]
    rw [show e' * e' = 1 by rcases he' with h' | h' <;> simp [h'], one_mul]
  have e₁ : bandClass F b hb = bandClass F b'' hI :=
    bandClass_eq_of_degrees hww hb hI hset''.symm (hset''.symm ▸ subset_union_left)
      (fun _ _ => rfl) hdeg
  -- the twisted bands
  have hT := isBandsIn_twisted hww hI hball
  have hupd : bandSet (update b k a) = bandSet (twisted b'' φ' (Equiv.refl _ |>.symm (σ.symm i₁))
      (κ (σ.symm i₁) * t₁) c' 1) := by
    rw [bandSet_twisted hww, hset'', hK, htw, hout, ← StripSurgery.twistedStrip_image_inter,
      ← hin', sdiff_union_inter]
  have e₂ : bandClass F (update b k a) hc = bandClass F _ hT := by
    refine bandClass_eq_of_degrees hww hc hT hupd ?_ (twisted_zero hww) fun Θ hΘ i p q hp hq => ?_
    · intro x hx
      by_cases hxK : x ∈ φ '' standardBall
      · exact Or.inr (hK ▸ hxK)
      · have : x ∈ bandSet b \ φ '' standardBall := hout ▸ ⟨hx, hxK⟩
        exact Or.inl (hset'' ▸ this.1)
    · obtain ⟨r, hr⟩ := exists_hasDegree (γ := fun s => Θ (b i (s, 0)))
        (hΘ.comp_continuous ((hb.1.1 i).continuous.comp (Continuous.prodMk_left 0))
          fun s => hset'' ▸ ⟨i, s, 0, by simp, rfl⟩) fun s => by rw [hb.1.2.1]
      refine (?_ : p = r).trans (hdeg Θ hΘ i r q hr hq)
      by_cases hik : i = k
      · subst hik
        obtain ⟨ρ, hρm, hρe⟩ := hρ
        exact HasDegree.of_strictMono (p := Θ)
          ((hb.1.1 i).continuous.comp (Continuous.prodMk_left 0))
          ((hc.1.1 i).continuous.comp (Continuous.prodMk_left 0))
          (fun s => hb.1.2.1 i s 0) (fun s => hc.1.2.1 i s 0)
          (fun _ _ => exists_int_of_centre_eq hb.1) (fun _ _ => exists_int_of_centre_eq hc.1) hρm
          (fun s => by simp [hρe]) hr hp
      · simp only [update_of_ne hik] at hp
        exact hp.unique hr
  rw [bandValue_congr (h' := hT) e₂, bandValue_congr (h' := hI) e₁]
  exact bandValue_twisted hww hc' hI hball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- **The framing relation** of placed links. -/
theorem linkValue_twist (hj : IsPlacement F o j) {bM : Fin n → ℝ × ℝ → M} {k : Fin n}
    {a : ℝ × ℝ → M} (hb : IsBandFamily I bM) (hc : IsBandFamily I (update bM k a))
    (h : IsFramingTwistAt o bM k a) :
    linkValue hj v z (OrientedLinkClass.mk (update bM k a) hc) =
      (↑v⁻¹ : R) • linkValue hj v z (OrientedLinkClass.mk bM hb) := by
  obtain ⟨-, -, ⟨ρ, hρm, hρe⟩, L, L', hL, hL', φM, hφ, ⟨m, b₀, hb₀, hLb, i, t₁, c₁, e₁, hc₁, he₁,
      hi⟩,
    hin, hin', hout⟩ := h
  rw [hL] at hin hout hLb
  rw [hL'] at hin' hout
  rw [linkValue_mk, linkValue_mk]
  have e : (fun i p => j (update bM k a i p)) =
      update (fun i p => j (bM i p)) k fun p => j (a p) :=
    funext fun i => (apply_update (fun _ g p => j (g p)) bM k a i)
  have hI : IsBandsIn F (update (fun i p => j (bM i p)) k fun p => j (a p)) := e ▸ hj.isBandsIn hc
  have hball : (j ∘ φM) '' standardBall = j '' (φM '' standardBall) := image_comp j φM _
  have himg : ∀ T : Set R3, (j ∘ φM) '' T = j '' (φM '' T) := image_comp j φM
  have hupd : bandSet (update (fun i p => j (bM i p)) k fun p => j (a p)) =
      j '' bandSet (update bM k a) := by rw [← e, bandSet_comp]
  rw [bandValue_congr (h' := hI) (bandClass_reindex _ hI (Equiv.refl _) fun i =>
      (congrFun e i).symm)]
  refine bandValue_twist (hj.isBandsIn hb) hI ⟨ρ, hρm, fun s => congrArg j (hρe s)⟩
    (hj.isChartIn hφ) (hj.isBandsIn hb₀ : IsBandsIn F _).1 ?_
    ⟨i, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs => congrArg j (hi t ht s hs)⟩ ?_ ?_ ?_
  · rw [bandSet_comp, bandSet_comp, hLb]
  · rw [bandSet_comp, hball, ← image_inter hj.injective, hin, himg]
  · rw [hupd, hball, ← image_inter hj.injective, hin', himg]
  · rw [hupd, bandSet_comp, hball, ← image_sdiff hj.injective, ← image_sdiff hj.injective, hout]

end SkeinStructure.BandBridge
