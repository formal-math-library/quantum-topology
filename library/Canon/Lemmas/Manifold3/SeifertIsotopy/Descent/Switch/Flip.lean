/-
Seifert blocks turned upside down.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Coordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Sides
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageAbsorb
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Levels

/-!
# Blocks turned upside down

If the residue of one top end can be made `± 1`, then after a turn of the blocks the collar of
that end can be absorbed by the lower side. What is left of the upper side is the collar of the
other top end with half of the fibre, which is the lower side of the blocks with that end at the
bottom, the fibre half turned. So these blocks have a middle level isotopic to a given one with
the two sides exchanged.

## Main results

* `Manifold3.SeifertBlocks.exists_isotopic_radius`: the round tori about one core are isotopic.
* `Manifold3.SeifertBlocks.exists_round_of_torus_eq`: those of new blocks and those of the old.
* `Manifold3.SeifertBlocks.collarEnd_swap_iff`, `Manifold3.SeifertBlocks.mem_middleRegion_swap_iff`
* `Manifold3.SeifertBlocks.stdSide_eq_of_swap`: the standard sides in permuted blocks.
* `Manifold3.SeifertBlocks.exists_flipped`
-/

open Set Function Topology unitInterval
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) {ε : ℝ}

omit [CompactSpace M] in
/-- **Round tori about one core** of any two radii are isotopic. -/
theorem exists_isotopic_radius (j : Fin 3) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ∃ g : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ g 1 ∧
      g '' (B.openTorus j '' {c | ‖c.1‖ = r}) ⊆ B.openTorus j '' {c | ‖c.1‖ = r'} := by
  set R := r + r' + 1
  let F : ℝ → ℝ → ℂ → ℂ := fun p q w =>
    ((shiftProfile p q R (max ‖w‖ p) / max ‖w‖ p : ℝ) : ℂ) * w
  have hpos : ∀ {p q s : ℝ}, p ∈ Ioo 0 R → q ∈ Ioo 0 R → p ≤ s → 0 < shiftProfile p q R s := by
    intro p q s hp hq hs
    rcases le_or_gt R s with h | h
    · rw [shiftProfile_of_notMem hp (Or.inr h)]
      linarith [hp.1]
    · refine hq.1.trans_le (not_lt.1 fun hlt => ?_)
      exact hs.not_gt ((shiftProfile_lt_iff hp hq).1 hlt)
  have hnorm : ∀ {p q : ℝ}, p ∈ Ioo 0 R → q ∈ Ioo 0 R → ∀ w : ℂ,
      ‖F p q w‖ = shiftProfile p q R ‖w‖ := by
    intro p q hp hq w
    have hm : 0 < max ‖w‖ p := hp.1.trans_le (le_max_right _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_pos (hpos hp hq (le_max_right _ _)) hm).le]
    rcases le_total ‖w‖ p with h | h
    · rw [max_eq_right h, shiftProfile_of_le hp ⟨norm_nonneg w, h⟩,
        shiftProfile_of_le hp ⟨hp.1.le, le_rfl⟩]
      field_simp [hp.1.ne']
    · rw [max_eq_left h, div_mul_cancel₀ _ (hp.1.trans_le h).ne']
  have hinv : ∀ {p q : ℝ}, p ∈ Ioo 0 R → q ∈ Ioo 0 R → ∀ w : ℂ, F q p (F p q w) = w := by
    intro p q hp hq w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [F]
    have h1 := hnorm hq hp (F p q w)
    rw [hnorm hp hq w, shiftProfile_shiftProfile hp hq] at h1
    simp only [F, ← mul_assoc, ← Complex.ofReal_mul] at h1 ⊢
    set m : ℝ := _ * _
    have hm : 0 ≤ m := mul_nonneg
      (div_pos (hpos hq hp (le_max_right _ _)) (hq.1.trans_le (le_max_right _ _))).le
      (div_pos (hpos hp hq (le_max_right _ _)) (hp.1.trans_le (le_max_right _ _))).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm] at h1
    rw [show m = 1 from (mul_eq_right₀ (norm_ne_zero_iff.2 hw)).1 h1, Complex.ofReal_one, one_mul]
  have hp : r ∈ Ioo 0 R := ⟨hr, by simp only [R]; linarith⟩
  let q : I → ℝ := fun t => (1 - (t : ℝ)) * r + t * r'
  have hq : ∀ t, q t ∈ Ioo 0 R := fun t =>
    (convex_Ioo (0 : ℝ) R) hp ⟨hr', by simp only [R]; linarith⟩ (sub_nonneg.2 t.2.2) t.2.1
      (by ring)
  have hsc : Continuous fun x : I × ℝ => shiftProfile r (q x.1) R x.2 := by
    simp only [shiftProfile, q]
    fun_prop
  let G : I × (ℂ × Circle) → ℂ × Circle := fun x => (F r (q x.1) x.2.1, x.2.2)
  have hG : Continuous G := by
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
    have hm : Continuous fun x : I × (ℂ × Circle) => max ‖x.2.1‖ r := by fun_prop
    exact ((Complex.continuous_ofReal.comp ((hsc.comp (continuous_fst.prodMk hm)).div hm
      fun x => (hr.trans_le (le_max_right _ _)).ne')).mul (by fun_prop))
  obtain ⟨g, hg, hge, -⟩ := exists_isotopicThrough_of_supported (B.isOpenEmbedding_openTorus j) hG
    (fun t => ⟨fun x y h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine Prod.ext ?_ h2
        have := congrArg (F (q t) r) (h1 : F r (q t) x.1 = F r (q t) y.1)
        rwa [hinv hp (hq t), hinv hp (hq t)] at this,
      fun y => ⟨(F (q t) r y.1, y.2), by simp [G, hinv (hq t) hp]⟩⟩)
    (fun x => by
      have hm : 0 < max ‖x.1‖ r := hr.trans_le (le_max_right _ _)
      simp [G, F, q, shiftProfile, hm.ne'])
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_univ (X := Circle)))
    (fun t x hx => by
      have h : R < ‖x.1‖ := not_le.1 fun h => hx ⟨mem_closedBall_zero_iff.2 h, mem_univ _⟩
      have h' : r < ‖x.1‖ := hp.2.trans h
      simp [G, F, max_eq_left h'.le, shiftProfile_of_notMem hp (Or.inr h.le), (hr.trans h').ne'])
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨_, ⟨c, (hc : ‖c.1‖ = r), rfl⟩, rfl⟩
  refine ⟨G (1, c), ?_, (hge c).symm⟩
  show ‖F r (q 1) c.1‖ = r'
  rw [hnorm hp (hq 1), hc, shiftProfile_of_le hp ⟨hr.le, le_rfl⟩, div_mul_cancel₀ _ hr.ne']
  simp [q]

section Swap

variable {e : Fin 3 → Fin 3} {sw : ℂ → ℂ} {s : Fin 3 → ℤ} {u u₀ : ℝ}

/-- The collars under an exchange of the ends. -/
theorem collarEnd_swap_iff (hsw : BijOn sw domain domain)
    (hswr : ∀ j, ∀ v ≤ u₀, ∀ χ, sw (ring j v χ) = ring (e j) v (χ + s j * π))
    (hu : u ≤ -2) (hu₀ : u ≤ u₀) (j : Fin 3) {z : ℂ} (hz : z ∈ domain) :
    collarEnd u (e j) (sw z) ↔ collarEnd u j z := by
  constructor <;> intro hc
  · obtain ⟨v, hv, χ, hzv⟩ := exists_ring_of_collarEnd hu (hsw.mapsTo hz) hc
    rw [show z = ring j v (χ - s j * π) from hsw.injOn hz (ring_mem_domain _ _ _)
      (by rw [hswr j v (hv.trans hu₀), sub_add_cancel, hzv])]
    exact (collarEnd_ring_iff hu (hv.trans hu) j j _).2 ⟨rfl, hv⟩
  · obtain ⟨v, hv, χ, rfl⟩ := exists_ring_of_collarEnd hu hz hc
    rw [hswr j v (hv.trans hu₀)]
    exact (collarEnd_ring_iff hu (hv.trans hu) _ _ _).2 ⟨rfl, hv⟩

/-- The middle under an exchange of the ends. -/
theorem mem_middleRegion_swap_iff (he : Surjective e) (hsw : BijOn sw domain domain)
    (hswr : ∀ j, ∀ v ≤ u₀, ∀ χ, sw (ring j v χ) = ring (e j) v (χ + s j * π))
    (hu : u ≤ -2) (hu₀ : u ≤ u₀) {z : ℂ} (hz : z ∈ domain) :
    sw z ∈ middleRegion u ↔ z ∈ middleRegion u := by
  rw [mem_middleRegion_iff hu (hsw.mapsTo hz), mem_middleRegion_iff hu hz]
  constructor <;> intro hne j v hv χ hz'
  · exact hne (e j) v hv _ (by rw [hz', hswr j v (hv.le.trans hu₀)])
  · obtain ⟨i, rfl⟩ := he j
    exact hne i v hv _ (hsw.injOn hz (ring_mem_domain _ _ _)
      (by rw [hswr i v (hv.le.trans hu₀), sub_add_cancel, hz']) : z = ring i v (χ - s i * π))

end Swap

omit [T2Space M] [CompactSpace M] in
/-- **Standard sides in permuted blocks**, the fibre turned by `h₀` half turns. -/
theorem stdSide_eq_of_swap {α' β' a' b' : Fin 3 → ℤ} (B' : SeifertBlocks o α' β' a' b')
    {e : Fin 3 → Fin 3} (he : Surjective e) {sw : ℂ → ℂ} (hsw : BijOn sw domain domain)
    {s : Fin 3 → ℤ} {u₀ : ℝ} (hswr : ∀ j, ∀ v ≤ u₀, ∀ χ, sw (ring j v χ) = ring (e j) v (χ + s j * π))
    {h₀ : ℤ} (hpants : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + h₀ * π, sw z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B'.torus j (t, 0) = B.torus (e j) (t + d, 0))
    {u : ℝ} (hu : u ≤ -2) (hu₀ : u ≤ u₀) (S : Set (Fin 3)) (h : ℝ) :
    B'.stdSide u S h = B.stdSide u (e '' S) ((-1) ^ h₀ * h) := by
  have hcol := fun j z (hz : z ∈ domain) => collarEnd_swap_iff hsw hswr hu hu₀ j hz
  have hmid := fun z (hz : z ∈ domain) => mem_middleRegion_swap_iff he hsw hswr hu hu₀ hz
  have hiff : ∀ φ, ∀ z ∈ domain,
      (B.pants (φ + h₀ * π, sw z) ∈ B.stdSide u (e '' S) ((-1) ^ h₀ * h) ↔
        B'.pants (φ, z) ∈ B'.stdSide u S h) :=
    fun φ z hz => by
      rw [B.pants_mem_stdSide_iff (hsw.mapsTo hz), B'.pants_mem_stdSide_iff hz, exists_mem_image,
        hmid z hz, Real.cos_add_int_mul_pi,
        show (-1 : ℝ) ^ h₀ * h * ((-1) ^ h₀ * Real.cos φ) =
          ((-1) ^ h₀ * (-1) ^ h₀) * (h * Real.cos φ) by ring,
        ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), (Even.add_self h₀).neg_one_zpow, one_mul]
      exact or_congr_left ⟨fun ⟨i, hi, hc⟩ => ⟨i, hi, (hcol i z hz).1 hc⟩,
        fun ⟨i, hi, hc⟩ => ⟨i, hi, (hcol i z hz).2 hc⟩⟩
  ext x
  rcases B'.cover x with ⟨φ, z, hz, rfl⟩ | ⟨j, t, rfl⟩
  · rw [← hiff φ z hz, hpants φ z hz]
  · obtain ⟨d, hd⟩ := hcore j
    rw [B'.core_mem_stdSide_iff, hd, B.core_mem_stdSide_iff]
    refine ⟨mem_image_of_mem e, fun ⟨i, hi, hij⟩ => ?_⟩
    rwa [← Finite.injective_iff_surjective.2 he hij]

omit [CompactSpace M] in
/-- **Round tori of new blocks.** If near the core `j` the tori of `B'` are those of `B` about
the core `k`, every round torus of `B'` about `j` goes onto one of `B` about `k`. -/
theorem exists_round_of_torus_eq {α' β' a' b' : Fin 3 → ℤ} (B' : SeifertBlocks o α' β' a' b')
    {j k : Fin 3} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ t w, ‖w‖ ≤ ρ → ∃ t' w', ‖w'‖ = ‖w‖ ∧ B'.torus j (t, w) = B.torus k (t', w'))
    {r : ℝ} (hr : 0 < r) :
    ∃ g : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ g 1 ∧ ∃ r' > 0,
      g '' (B'.openTorus j '' {c | ‖c.1‖ = r}) ⊆ B.openTorus k '' {c | ‖c.1‖ = r'} := by
  obtain ⟨g, hg, hgr⟩ := B'.exists_isotopic_radius j hr hρ
  refine ⟨g, hg, ρ, hρ, hgr.trans ?_⟩
  rintro _ ⟨⟨w, z⟩, (hw : ‖w‖ = ρ), rfl⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t', w', hn, he⟩ := h t w hw.le
  exact ⟨(w', Circle.exp t'), hn.trans hw, by rw [B.openTorus_exp, B'.openTorus_exp, he]⟩

/-- **Blocks turned upside down.** If a turn makes `α 2 = ± 1`, blocks with the ends `0` and `1`
exchanged have a middle level that an isotopy carries to the level `t` with the sides exchanged,
and their round tori are isotopic to those of the given blocks. -/
theorem exists_flipped (hB : B.IsSweep ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {t : ℝ}
    (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) {n : ℤ}
    (hn : α 2 + n * β 2 = 1 ∨ α 2 + n * β 2 = -1) :
    ∃ (α' a' : Fin 3 → ℤ) (B' : SeifertBlocks o α' (β ∘ Equiv.swap 0 1) a' (b ∘ Equiv.swap 0 1))
      (ε' : ℝ), B'.IsSweep ε' ∧ ε' ≤ 1 / 8 ∧ IsSaddleProfile (Sweep.profile ε') ∧
      ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
        k '' (B'.height ε' ⁻¹' Iic midValue) = B.height ε ⁻¹' Ici t ∧
        k '' (B'.height ε' ⁻¹' Ici midValue) = B.height ε ⁻¹' Iic t ∧
        ∀ (j : Fin 3) (r : ℝ), 0 < r → ∃ g : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ g 1 ∧
          ∃ r' > 0, g '' (B'.openTorus j '' {c | ‖c.1‖ = r}) ⊆
            B.openTorus (Equiv.swap 0 1 j) '' {c | ‖c.1‖ = r'} := by
  obtain ⟨B₁, -, htorus₁, hheight₁⟩ := B.exists_resected ![0, 0, n]
  have hα₁ : (fun i => α i - ![(![0, 0, n] : Fin 3 → ℤ) 1 + ![0, 0, n] 2, -![0, 0, n] 1,
      -![0, 0, n] 2] i * β i) 2 = 1 ∨ (fun i => α i - ![(![0, 0, n] : Fin 3 → ℤ) 1 + ![0, 0, n] 2,
      -![0, 0, n] 1, -![0, 0, n] 2] i * β i) 2 = -1 := by
    simpa using hn
  obtain ⟨B', sw, u₀, s, -, -, hswb, -, hswr, hpants, htorus⟩ := B₁.exists_permuted 1 1
  obtain ⟨ε₀, hε₀, hsweep⟩ := B'.exists_isSweep
  obtain ⟨ε₁, hε₁, hε₁', hprof⟩ := Sweep.exists_isSaddleProfile
  set ε' := min ε₀ ε₁
  have hpos : 0 < ε' := lt_min hε₀ hε₁
  have hle : ε' ≤ 1 / 8 := (min_le_right _ _).trans hε₁'
  have hg' := hprof ε' hpos (min_le_right _ _)
  set u := min u₀ (-4)
  have hu : u ≤ -4 := min_le_right _ _
  obtain ⟨k₁, hk₁, -, hlo₁, hhi₁⟩ := B₁.exists_stage_sides hB.pos hε' hg hu
  obtain ⟨k₂, hk₂, -, hlo₂, hhi₂⟩ := B'.exists_stage_sides hpos hle hg' hu
  obtain ⟨k₃, hk₃, habs, -, -⟩ :=
    B₁.exists_stage_absorb hα₁ hu (h := -1) (Or.inr rfl)
  obtain ⟨Φ, hΦ, hΦlev, -⟩ := hB.exists_middle_eq ht
  have hswap : ∀ (S : Set (Fin 3)) h, B'.stdSide u S h =
      B₁.stdSide u (Equiv.swap (0 : Fin 3) 1 '' S) (-h) := fun S h =>
    (B₁.stdSide_eq_of_swap B' (Equiv.swap (0 : Fin 3) 1).surjective hswb hswr hpants
      (fun j => by
        obtain ⟨d, c, hdc⟩ := htorus j
        exact ⟨d, fun t => by simpa [turnShift] using hdc t 0 (by simpa using (Real.exp_pos _).le)⟩)
      (by linarith) (min_le_left _ _) S h).trans (by rw [zpow_one, neg_one_mul])
  -- the upper side is the lower side of the new blocks
  have hup : k₃ '' (k₁ '' (B.height ε ⁻¹' Ici midValue)) =
      k₂ '' (B'.height ε' ⁻¹' Iic midValue) := by
    rw [← hheight₁, hhi₁, hlo₂, hswap, image_singleton, Equiv.swap_apply_left, pair_comm 1 2,
      show ({2, 1} : Set (Fin 3)) = insert 2 {1} from rfl, (habs _ (by simp)).1]
  have hdown : k₃ '' (k₁ '' (B.height ε ⁻¹' Iic midValue)) =
      k₂ '' (B'.height ε' ⁻¹' Ici midValue) := by
    have h := (habs {0} (by simp)).2
    rw [neg_neg] at h
    rw [← hheight₁, hlo₁, h, hhi₂, hswap, neg_neg, image_pair, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), pair_comm]
  have hΦle : Φ '' (B.height ε ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic t := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hΦlev x).1.2 hx) fun y hy => ?_
    exact ⟨Φ.symm y, (hΦlev _).1.1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply y⟩
  have hge : ∀ x, t ≤ B.height ε (Φ x) ↔ midValue ≤ B.height ε x := fun x => by
    obtain ⟨h1, h2⟩ := hΦlev x
    constructor <;> intro h <;> by_contra hlt <;> push Not at hlt
    · exact hlt.ne (h2.1 (le_antisymm (h1.2 hlt.le) h))
    · exact hlt.ne (h2.2 (le_antisymm (h1.1 hlt.le) h))
  have hΦge : Φ '' (B.height ε ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici t := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hge x).2 hx) fun y hy => ?_
    exact ⟨Φ.symm y, (hge _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply y⟩
  set P : M ≃ₜ M := k₁⁻¹ * k₃⁻¹ * k₂ with hP
  have hback : ∀ S T, k₃ '' (k₁ '' S) = k₂ '' T → P '' T = S := fun S T h => by
    have hid : P '' T = k₁.symm '' (k₃.symm '' (k₂ '' T)) := by
      rw [image_image, image_image]
      rfl
    rw [hid, ← h, image_image, image_image, image_image]
    simp
  refine ⟨_, _, B', ε', hsweep ε' hpos (min_le_left _ _), hle, hg', Φ.toHomeomorph * P,
    hΦ.mul_one ((hk₁.inv_one.mul_one hk₃.inv_one).mul_one hk₂), ?_, ?_, fun j r hr => ?_⟩
  · rw [show ⇑(Φ.toHomeomorph * P) = Φ ∘ P from rfl, image_comp, hback _ _ hup, hΦge]
  · rw [show ⇑(Φ.toHomeomorph * P) = Φ ∘ P from rfl, image_comp, hback _ _ hdown, hΦle]
  refine B.exists_round_of_torus_eq B' (Real.exp_pos u) (fun t w hw => ?_) hr
  obtain ⟨d, c, hdc⟩ := htorus j
  obtain ⟨d', c', hdc'⟩ := htorus₁ (Equiv.swap 0 1 j)
  have hnorm : ∀ (w : ℂ) (c : ℝ), ‖w * Complex.exp ((c : ℂ) * Complex.I)‖ = ‖w‖ := fun w c => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : ‖(turnShift d c (t, w)).2‖ ≤ Real.exp (-2) := by
    rw [turnShift, hnorm]
    exact hw.trans (Real.exp_le_exp.2 (by linarith))
  exact ⟨_, _, by simp only [hnorm],
    (hdc t w (hw.trans (Real.exp_le_exp.2 (min_le_left _ _)))).trans (hdc' _ _ h1)⟩

end Manifold3.SeifertBlocks

end
