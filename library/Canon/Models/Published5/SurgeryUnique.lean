/-
The result of surgery along a disc is unique up to homeomorphisms of the ambient space.
-/
import Canon.Models.InvarianceOfDomain.Final
import Canon.Models.Published5.SurgeredSurface

/-!
# Surgery along a disc does not depend on the chosen coordinates

Let `S` be a surface and `D` a disc that meets `S` exactly in its boundary circle, and let `e` and
`f` be coordinates near `D` in which `D` is flat and `S` is straight.  A homeomorphism of the
ambient space carries the new surface made with `e` to the one made with `f`.

If `e` and `f` agree below `D`, lower the two discs of the first surface in the coordinates `e`
until they lie below `D`, and raise them again in the coordinates `f`.  In general, the coordinates
`e` can be changed so that they agree with `f` on the whole plane of `D`.  Then the coordinates that
are `e` above this plane and `f` below it agree with `e` on the one side and with `f` on the other.

## Main result

* `Published5.exists_homeomorph_of_isDiscSurgery`: a homeomorphism of the ambient space carries one
  result of surgery to another.
-/

open Set Topology Metric

namespace Published5

variable {M : Type*} [TopologicalSpace M] {S D : Set M} {e f : ℂ × ℝ → M}

/-! ### Homeomorphisms with compact support -/

/-- A map of the coordinates that moves only points of a compact set extends by the identity. -/
theorem continuous_extend [T2Space M] {K : Set (ℂ × ℝ)} {g : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e) (hg : Continuous g) (hK : IsCompact K) (hgK : ∀ p, p ∉ K → g p = p) :
    Continuous (Function.extend e (e ∘ g) id) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases h : w ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [← he.continuousAt_iff]
    have : Function.extend e (e ∘ g) id ∘ e = e ∘ g := funext fun q => he.injective.extend_apply ..
    rw [this]
    exact (he.continuous.comp hg).continuousAt
  · have hw : w ∈ (e '' K)ᶜ := fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    refine continuousAt_id.congr (Filter.eventuallyEq_of_mem
      ((hK.image he.continuous).isClosed.isOpen_compl.mem_nhds hw) fun v hv => ?_)
    by_cases hv' : v ∈ range e
    · obtain ⟨p, rfl⟩ := hv'
      rw [he.injective.extend_apply]
      exact congrArg e (hgK p fun hp => hv ⟨p, hp, rfl⟩).symm
    · exact (Function.extend_apply' _ _ _ hv').symm

/-- A homeomorphism of the coordinates with compact support extends by the identity. -/
theorem exists_homeomorph_extend [T2Space M] {K : Set (ℂ × ℝ)} (he : IsOpenEmbedding e)
    (g : ℂ × ℝ ≃ₜ ℂ × ℝ) (hK : IsCompact K) (hgK : ∀ p, p ∉ K → g p = p) :
    ∃ G : M ≃ₜ M, (∀ p, G (e p) = e (g p)) ∧ ∀ w, w ∉ range e → G w = w := by
  have hgK' : ∀ p, p ∉ K → g.symm p = p := fun p hp => by
    rw [g.symm_apply_eq, hgK p hp]
  have h1 : ∀ (g : ℂ × ℝ → ℂ × ℝ) (p), Function.extend e (e ∘ g) id (e p) = e (g p) :=
    fun g p => he.injective.extend_apply ..
  have h2 : ∀ (g : ℂ × ℝ → ℂ × ℝ) (w), w ∉ range e → Function.extend e (e ∘ g) id w = w :=
    fun g w hw => Function.extend_apply' _ _ _ hw
  have h3 : ∀ g g' : ℂ × ℝ → ℂ × ℝ, (∀ p, g (g' p) = p) → ∀ w,
      Function.extend e (e ∘ g) id (Function.extend e (e ∘ g') id w) = w := fun g g' hg w => by
    by_cases hw : w ∈ range e
    · obtain ⟨p, rfl⟩ := hw
      rw [h1, h1, hg]
    · rw [h2 g' w hw, h2 g w hw]
  exact ⟨{  toFun := Function.extend e (e ∘ g) id
            invFun := Function.extend e (e ∘ g.symm) id
            left_inv := h3 _ _ g.symm_apply_apply
            right_inv := h3 _ _ g.apply_symm_apply
            continuous_toFun := continuous_extend he g.continuous hK hgK
            continuous_invFun := continuous_extend he g.symm.continuous hK hgK' }, h1 g, h2 g⟩

/-! ### A vertical shift -/

/-- A homeomorphism of the line that carries `-1, -1/2, 3` to `-1, 1, 3` and moves no point outside
`[-1, 3]`. -/
noncomputable def raiseHeight (t : ℝ) : ℝ := max t (min (4 * t + 3) ((4 * t + 9) / 7))

theorem raiseHeight_strictMono : StrictMono raiseHeight := fun s t h =>
  max_lt_max h (min_lt_min (by linarith) (by linarith))

theorem le_raiseHeight (t : ℝ) : t ≤ raiseHeight t := le_max_left _ _

theorem raiseHeight_eq {t : ℝ} (ht : t ∉ Icc (-1) 3) : raiseHeight t = t := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  refine max_eq_left (ht.elim (fun h => (min_le_left _ _).trans ?_)
    fun h => (min_le_right _ _).trans ?_) <;> linarith

/-- The amount by which the shift is damped away from the disc. -/
noncomputable def damping (z : ℂ) : ℝ := max 0 (min 1 (2 - ‖z‖))

/-- The vertical shift of the space, which moves no point far from the disc. -/
noncomputable def shiftUp (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, (1 - damping p.1) * p.2 + damping p.1 * raiseHeight p.2)

theorem damping_nonneg (z : ℂ) : 0 ≤ damping z := le_max_left _ _

theorem damping_le_one (z : ℂ) : damping z ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem damping_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : damping z = 1 := by
  rw [damping, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem damping_eq_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : damping z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem shiftUp_strictMono (z : ℂ) : StrictMono fun t => (shiftUp (z, t)).2 := fun s t h => by
  have h1 := damping_nonneg z
  have h2 := damping_le_one z
  have h3 := raiseHeight_strictMono h
  change (1 - damping z) * s + damping z * raiseHeight s <
    (1 - damping z) * t + damping z * raiseHeight t
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h2), mul_lt_mul_of_pos_left h3 h0]

theorem shiftUp_eq {p : ℂ × ℝ} (hp : p ∉ closedBall (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 3) :
    shiftUp p = p := by
  rw [mem_prod, not_and_or, mem_closedBall_zero_iff, not_le] at hp
  refine Prod.ext rfl ?_
  change (1 - damping p.1) * p.2 + damping p.1 * raiseHeight p.2 = p.2
  rcases hp with h | h
  · rw [damping_eq_zero h.le]
    ring
  · rw [raiseHeight_eq h]
    ring

theorem continuous_shiftUp : Continuous shiftUp := by
  unfold shiftUp damping raiseHeight
  fun_prop

/-- The vertical shift is a homeomorphism. -/
theorem exists_shiftUp : ∃ T : ℂ × ℝ ≃ₜ ℂ × ℝ, ∀ p, T p = shiftUp p := by
  have hi : Function.Injective shiftUp := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ((shiftUp_strictMono p.1).injective ?_)
    rw [show (p.1, q.2) = q from Prod.ext h1 rfl]
    exact congrArg Prod.snd h
  have hs : Function.Surjective shiftUp := fun ⟨z, t⟩ => by
    have hev : ∀ t : ℝ, 3 < |t| → (shiftUp (z, t)).2 = t := fun t ht => by
      rw [shiftUp_eq]
      rintro ⟨-, h⟩
      exact ht.not_ge (abs_le.2 ⟨by linarith [h.1], h.2⟩)
    have htop : ∀ t ≥ 4, t = (shiftUp (z, t)).2 := fun t ht =>
      (hev t (by rw [abs_of_nonneg (by linarith)]; linarith)).symm
    have hbot : ∀ t ≤ -4, t = (shiftUp (z, t)).2 := fun t ht =>
      (hev t (by rw [abs_of_nonpos (by linarith)]; linarith)).symm
    obtain ⟨s, hs⟩ := Continuous.surjective (f := fun t => (shiftUp (z, t)).2)
      (continuous_snd.comp (continuous_shiftUp.comp (by fun_prop)))
      (Filter.tendsto_id.congr' (Filter.eventually_atTop.2 ⟨4, htop⟩))
      (Filter.tendsto_id.congr' (Filter.eventually_atBot.2 ⟨-4, hbot⟩)) t
    exact ⟨(z, s), Prod.ext rfl hs⟩
  exact ⟨(Equiv.ofBijective shiftUp ⟨hi, hs⟩).toHomeomorphOfContinuousOpen continuous_shiftUp
    (InvarianceOfDomain.isOpenMap_of_injective rfl continuous_shiftUp hi), fun _ => rfl⟩

/-! ### Coordinates that agree below the disc -/

/-- The surface `S` with the part between the heights `-1` and `-1/2` replaced by discs. -/
def lowered (S : Set M) (e : ℂ × ℝ → M) : Set M :=
  S \ e '' {p | p.2 ∈ Ioo (-1) (-1 / 2)} ∪ e '' {p | ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = -1 / 2)}

theorem shiftUp_mem_cups_iff (p : ℂ × ℝ) : shiftUp p ∈ cups ↔
    ‖p.1‖ = 1 ∧ p.2 ∉ Ioo (-1) (-1 / 2) ∨ ‖p.1‖ ≤ 1 ∧ (p.2 = -1 ∨ p.2 = -1 / 2) := by
  have h1 : raiseHeight (-1) = -1 := by norm_num [raiseHeight]
  have h2 : raiseHeight (-1 / 2) = 1 := by norm_num [raiseHeight]
  have key : ‖p.1‖ ≤ 1 → (shiftUp p).2 = raiseHeight p.2 := fun hp => by
    change (1 - damping p.1) * p.2 + damping p.1 * raiseHeight p.2 = raiseHeight p.2
    rw [damping_eq_one hp]
    ring
  have hlt : 1 ≤ |raiseHeight p.2| ↔ p.2 ∉ Ioo (-1) (-1 / 2) := by
    rw [← not_lt, abs_lt, ← h1, raiseHeight_strictMono.lt_iff_lt, ← h2,
      raiseHeight_strictMono.lt_iff_lt]
    simp [h1, h2]
  have heq : |raiseHeight p.2| = 1 ↔ p.2 = -1 ∨ p.2 = -1 / 2 := by
    rw [abs_eq zero_le_one, or_comm]
    exact or_congr ⟨fun h => raiseHeight_strictMono.injective (h.trans h1.symm), fun h => h ▸ h1⟩
      ⟨fun h => raiseHeight_strictMono.injective (h.trans h2.symm), fun h => h ▸ h2⟩
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h, hlt.1 (key h.le ▸ h')⟩
    · exact Or.inr ⟨h, heq.1 (key h ▸ h')⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h, key h.le ▸ hlt.2 h'⟩
    · exact Or.inr ⟨h, key h ▸ heq.2 h'⟩

/-- The shift in the coordinates `e` raises the lowered discs to their places. -/
theorem exists_raise [T2Space M] (h : IsDiscChart S D e) : ∃ G : M ≃ₜ M,
    (∀ p, G (e p) = e (shiftUp p)) ∧ (∀ w, G w ∈ S ↔ w ∈ S) ∧
      ∀ w, G w ∈ surgered S e ↔ w ∈ lowered S e := by
  obtain ⟨T, hT⟩ := exists_shiftUp
  obtain ⟨G, hG, hG'⟩ := exists_homeomorph_extend h.1 T
    ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 3)))
    fun p hp => (hT p).trans (shiftUp_eq hp)
  refine ⟨G, fun p => by rw [hG, hT], fun w => ?_, fun w => ?_⟩
  · by_cases hw : w ∈ range e
    · obtain ⟨p, rfl⟩ := hw
      rw [hG, hT, h.mem_iff, h.mem_iff]
      rfl
    · rw [hG' w hw]
  · by_cases hw : w ∈ range e
    · obtain ⟨p, rfl⟩ := hw
      rw [hG, hT, mem_surgered_iff h, shiftUp_mem_cups_iff, lowered, mem_union, mem_sdiff,
        h.mem_iff, h.1.injective.mem_set_image, h.1.injective.mem_set_image]
      rfl
    · have h1 : ∀ A, w ∉ e '' A := fun A ⟨p, _, hp⟩ => hw ⟨p, hp⟩
      rw [hG' w hw, surgered, lowered, mem_union, mem_union, mem_sdiff, mem_sdiff]
      simp only [h1, not_false_eq_true, and_true, or_false]

/-- If two charts agree below the disc, a homeomorphism of the space carries the one new surface to
the other. -/
theorem exists_homeomorph_of_eq_below [T2Space M] (h : IsDiscChart S D e) (h' : IsDiscChart S D f)
    (hef : ∀ z t, t ≤ 0 → e (z, t) = f (z, t)) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' surgered S e = surgered S f := by
  obtain ⟨G, hG, hGS, hGe⟩ := exists_raise h
  obtain ⟨F, hF, hFS, hFf⟩ := exists_raise h'
  have hlow : lowered S e = lowered S f := by
    have himg : ∀ A : Set (ℂ × ℝ), (∀ p ∈ A, p.2 ≤ 0) → e '' A = f '' A := fun A hA =>
      image_congr fun p hp => hef p.1 p.2 (hA p hp)
    rw [lowered, lowered, himg _ fun p hp => ?_, himg _ fun p hp => ?_]
    · rcases hp.2 with h | h <;> rw [h] <;> norm_num
    · have : p.2 < -1 / 2 := hp.2
      linarith
  have himage : ∀ {A B : Set M}, (∀ w, F w ∈ B ↔ G w ∈ A) → (G.symm.trans F) '' A = B := by
    intro A B hAB
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine (hAB (G.symm v)).2 ?_
      rwa [G.apply_symm_apply]
    · intro hw
      refine ⟨G (F.symm w), (hAB _).1 (by rwa [F.apply_symm_apply]), ?_⟩
      change F (G.symm (G (F.symm w))) = w
      rw [G.symm_apply_apply, F.apply_symm_apply]
  have hfix : ∀ z, F (G.symm (e (z, 0))) = e (z, 0) := fun z => by
    obtain ⟨T, hT⟩ := exists_shiftUp
    obtain ⟨⟨z', t⟩, hp⟩ : ∃ p, shiftUp p = (z, 0) :=
      ⟨_, (hT _).symm.trans (T.apply_symm_apply (z, 0))⟩
    obtain rfl : z' = z := congrArg Prod.fst hp
    have ht : t ≤ 0 := by
      rw [← (shiftUp_strictMono z').le_iff_le]
      change (shiftUp (z', t)).2 ≤ (shiftUp (z', 0)).2
      rw [hp]
      change 0 ≤ (1 - damping z') * 0 + damping z' * raiseHeight 0
      have := mul_nonneg (damping_nonneg z') (le_raiseHeight 0)
      linarith
    have h1 : G.symm (e (z', 0)) = e (z', t) := by rw [G.symm_apply_eq, hG, hp]
    rw [h1, hef z' t ht, hF, hp, hef z' 0 le_rfl]
  refine ⟨G.symm.trans F, himage fun w => (hFS w).trans (hGS w).symm, ?_,
    himage fun w => (hFf w).trans (hlow ▸ (hGe w).symm)⟩
  have hD : ∀ w ∈ D, F (G.symm w) = w := fun w hw => by
    rw [← h.2.1] at hw
    obtain ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩ := hw
    exact hfix z
  exact (image_congr hD).trans (image_id D)

theorem IsDiscChart.mem_surgered_of_notMem_range (h : IsDiscChart S D e) {w : M}
    (hw : w ∉ range e) : w ∈ surgered S e ↔ w ∈ S :=
  mem_surgered_of_notMem h fun ⟨p, _, hp⟩ => hw ⟨p, hp⟩

/-! ### The two sides of the disc -/

/-- Points of the surface near the disc in one chart are near it in the other. -/
theorem IsDiscChart.exists_near (h : IsDiscChart S D e) (h' : IsDiscChart S D f) {η : ℝ}
    (hη : 0 < η) : ∃ ξ > 0, ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| < ξ → t ≠ 0 →
      ∃ p : ℂ × ℝ, f p = e (u, t) ∧ ‖p.1‖ = 1 ∧ |p.2| < η ∧ p.2 ≠ 0 := by
  obtain ⟨v, w, -, hw, hv, h0, hvw⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) (n := e ⁻¹' (f '' {p | |p.2| < η}))
    ((h'.1.isOpenMap _ (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).preimage
      h.1.continuous) (by
      rintro ⟨u, t⟩ ⟨hu, rfl⟩
      have : e (u, 0) ∈ D :=
        (h.mem_disc_iff _).2 ⟨by simpa using (mem_sphere_zero_iff_norm.1 hu).le, rfl⟩
      rw [← h'.2.1] at this
      obtain ⟨p, hp, hpe⟩ := this
      exact ⟨p, by simpa [hp.2] using hη, hpe⟩)
  obtain ⟨ξ, hξ, hξw⟩ := Metric.isOpen_iff.1 hw 0 (h0 rfl)
  refine ⟨ξ, hξ, fun u t hu ht ht0 => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hvw (show (u, t) ∈ v ×ˢ w from
    ⟨hv (mem_sphere_zero_iff_norm.2 hu), hξw (by simpa using ht)⟩)
  have h1 : ‖p.1‖ = 1 := by rw [← h'.mem_iff, hpe, h.mem_iff]; exact hu
  refine ⟨p, hpe, h1, hp, fun hp0 => ht0 ?_⟩
  have := (h'.mem_disc_iff p).2 ⟨h1.le, hp0⟩
  rw [hpe, h.mem_disc_iff] at this
  exact this.2

/-- Two charts have the same sides if points of the surface at small positive heights in the first
have small positive heights in the second, and likewise for negative heights. -/
def SameSides (e f : ℂ × ℝ → M) : Prop :=
  ∀ η > 0, ∃ ξ > 0, ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| < ξ → t ≠ 0 →
    ∃ p : ℂ × ℝ, f p = e (u, t) ∧ ‖p.1‖ = 1 ∧ |p.2| < η ∧ 0 < t * p.2

theorem SameSides.symm (h : IsDiscChart S D e) (h' : IsDiscChart S D f) (hs : SameSides e f) :
    SameSides f e := by
  intro η hη
  obtain ⟨ξ₀, hξ₀, H⟩ := hs 1 one_pos
  obtain ⟨ξ, hξ, H'⟩ := h'.exists_near h (lt_min hη hξ₀)
  refine ⟨ξ, hξ, fun u t hu ht ht0 => ?_⟩
  obtain ⟨p, hp, hp1, hp2, hp0⟩ := H' u t hu ht ht0
  obtain ⟨q, hq, -, -, hq2⟩ := H p.1 p.2 hp1 (hp2.trans_le (min_le_right _ _)) hp0
  obtain rfl := h'.1.injective (hq.trans hp)
  exact ⟨p, hp, hp1, hp2.trans_le (min_le_left _ _), by rwa [mul_comm]⟩

/-- The chart upside down. -/
theorem IsDiscChart.flip (h : IsDiscChart S D e) :
    IsDiscChart S D fun p => e (p.1, -p.2) := by
  refine ⟨h.1.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding, ?_, ?_⟩
  · rw [← h.2.1]
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, -p.2), ⟨hp.1, by simp [hp.2]⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, -p.2), ⟨hp.1, by simp [hp.2]⟩, by simp⟩
  · ext p
    exact h.mem_iff _

theorem surgered_flip (h : IsDiscChart S D e) :
    surgered S (fun p => e (p.1, -p.2)) = surgered S e := by
  ext w
  by_cases hw : w ∈ range e
  · obtain ⟨p, rfl⟩ := hw
    have := mem_surgered_iff h.flip (p.1, -p.2)
    simp only [neg_neg] at this
    rw [this, mem_surgered_iff h, cups, mem_ofPred_eq, mem_ofPred_eq, abs_neg]
  · rw [mem_surgered_of_notMem h fun ⟨p, _, hp⟩ => hw ⟨p, hp⟩, h.flip.mem_surgered_of_notMem_range]
    exact fun ⟨p, hp⟩ => hw ⟨_, hp⟩

theorem sameSides_of (h : IsDiscChart S D e) (h' : IsDiscChart S D f) {ξ : ℝ} (hξ : 0 < ξ)
    (H : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| < ξ → t ≠ 0 → ∃ p, f p = e (u, t) ∧ 0 < t * p.2) :
    SameSides e f := by
  intro η hη
  obtain ⟨ξ₁, hξ₁, H₁⟩ := h.exists_near h' hη
  refine ⟨min ξ ξ₁, lt_min hξ hξ₁, fun u t hu ht ht0 => ?_⟩
  obtain ⟨p, hp, hp0⟩ := H u t hu (ht.trans_le (min_le_left _ _)) ht0
  obtain ⟨q, hq, hq1, hq2, -⟩ := H₁ u t hu (ht.trans_le (min_le_right _ _)) ht0
  obtain rfl := h'.1.injective (hq.trans hp.symm)
  exact ⟨q, hq, hq1, hq2, hp0⟩

/-- Two charts have the same sides, or the second one has to be turned upside down. -/
theorem sameSides_or (h : IsDiscChart S D e) (h' : IsDiscChart S D f) :
    SameSides e f ∨ SameSides e fun p => f (p.1, -p.2) := by
  obtain ⟨ξ, hξ, H⟩ := h.exists_near h' one_pos
  let P : Set (ℂ × ℝ) := e ⁻¹' (f '' {p | 0 < p.2})
  let N : Set (ℂ × ℝ) := e ⁻¹' (f '' {p | p.2 < 0})
  have hP : IsOpen P :=
    (h'.1.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).preimage h.1.continuous
  have hN : IsOpen N :=
    (h'.1.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).preimage h.1.continuous
  have hdisj : Disjoint P N := by
    rw [Set.disjoint_left]
    rintro q ⟨p, hp, hpe⟩ ⟨p', hp', hpe'⟩
    obtain rfl := h'.1.injective (hpe.trans hpe'.symm)
    exact lt_asymm (show 0 < p.2 from hp) hp'
  have hconn : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, |t| < ξ ∧ t ≠ 0) →
      sphere (0 : ℂ) 1 ×ˢ I ⊆ P ∨ sphere (0 : ℂ) 1 ×ˢ I ⊆ N := by
    intro I hI hIξ
    refine IsPreconnected.subset_or_subset hP hN hdisj ?_
      ((isPreconnected_sphere (by simp) 0 1).prod hI)
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    obtain ⟨p, hp, -, -, hp0⟩ := H u t (mem_sphere_zero_iff_norm.1 hu) (hIξ t ht).1 (hIξ t ht).2
    rcases hp0.lt_or_gt with h0 | h0
    · exact Or.inr ⟨p, h0, hp⟩
    · exact Or.inl ⟨p, h0, hp⟩
  have hmem : ∀ u : ℂ, ∀ t : ℝ, ‖u‖ = 1 → |t| < ξ → t ≠ 0 →
      0 < t ∧ (u, t) ∈ sphere (0 : ℂ) 1 ×ˢ Ioo 0 ξ ∨
        t < 0 ∧ (u, t) ∈ sphere (0 : ℂ) 1 ×ˢ Ioo (-ξ) 0 := by
    intro u t hu ht ht0
    rw [abs_lt] at ht
    rcases ht0.lt_or_gt with h0 | h0
    · exact Or.inr ⟨h0, mem_sphere_zero_iff_norm.2 hu, ht.1, h0⟩
    · exact Or.inl ⟨h0, mem_sphere_zero_iff_norm.2 hu, h0, ht.2⟩
  have key : ∀ s : ℝ, |s| = 1 → ∃ u : ℂ, ∃ t : ℝ, ‖u‖ = 1 ∧ |t| < ξ ∧ t ≠ 0 ∧
      ∃ p : ℂ × ℝ, f p = e (u, t) ∧ 0 < s * p.2 := by
    intro s hs
    obtain ⟨ξ', hξ', H'⟩ := h'.exists_near h hξ
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    obtain ⟨p, hp, hp1, hp2, hp0⟩ := H' 1 (s * (ξ' / 2)) (by simp)
      (by rw [abs_mul, hs, one_mul, abs_of_pos (half_pos hξ')]; exact half_lt_self hξ')
      (mul_ne_zero hs0 (half_pos hξ').ne')
    refine ⟨p.1, p.2, hp1, hp2, hp0, _, hp.symm, ?_⟩
    change 0 < s * (s * (ξ' / 2))
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 hs0) (half_pos hξ')
  rcases hconn (Ioo 0 ξ) isPreconnected_Ioo fun t ht =>
    ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩ with h1 | h1 <;>
  rcases hconn (Ioo (-ξ) 0) isPreconnected_Ioo fun t ht =>
    ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩ with h2 | h2
  · obtain ⟨u, t, hu, ht, ht0, p, hp, hp0⟩ := key (-1) (by simp)
    obtain ⟨q, hq, hqe⟩ : (u, t) ∈ P :=
      (hmem u t hu ht ht0).elim (fun h => h1 h.2) fun h => h2 h.2
    obtain rfl := h'.1.injective (hqe.trans hp.symm)
    have : 0 < q.2 := hq
    linarith
  · left
    refine sameSides_of h h' hξ fun u t hu ht ht0 => ?_
    rcases hmem u t hu ht ht0 with ⟨h0, h⟩ | ⟨h0, h⟩
    · obtain ⟨p, hp, hpe⟩ := h1 h
      exact ⟨p, hpe, mul_pos h0 hp⟩
    · obtain ⟨p, hp, hpe⟩ := h2 h
      exact ⟨p, hpe, mul_pos_of_neg_of_neg h0 hp⟩
  · right
    refine sameSides_of h h'.flip hξ fun u t hu ht ht0 => ?_
    rcases hmem u t hu ht ht0 with ⟨h0, h⟩ | ⟨h0, h⟩
    · obtain ⟨p, hp, hpe⟩ := h1 h
      exact ⟨(p.1, -p.2), by simpa using hpe, mul_pos h0 (neg_pos.2 hp)⟩
    · obtain ⟨p, hp, hpe⟩ := h2 h
      exact ⟨(p.1, -p.2), by simpa using hpe, mul_pos_of_neg_of_neg h0 (neg_lt_zero.2 hp)⟩
  · obtain ⟨u, t, hu, ht, ht0, p, hp, hp0⟩ := key 1 (by simp)
    obtain ⟨q, hq, hqe⟩ : (u, t) ∈ N :=
      (hmem u t hu ht ht0).elim (fun h => h1 h.2) fun h => h2 h.2
    obtain rfl := h'.1.injective (hqe.trans hp.symm)
    have : q.2 < 0 := hq
    linarith


/-! ### Changes of coordinates -/

/-- Coordinates may be changed by a continuous injective map that fixes the plane at height `0` and
keeps the cylinder. -/
theorem IsDiscChart.comp (h : IsDiscChart S D f) {γ : ℂ × ℝ → ℂ × ℝ} (hc : Continuous γ)
    (hi : Function.Injective γ) (h0 : ∀ z, γ (z, 0) = (z, 0))
    (h1 : ∀ p, ‖(γ p).1‖ = 1 ↔ ‖p.1‖ = 1) : IsDiscChart S D (f ∘ γ) := by
  refine ⟨h.1.comp (InvarianceOfDomain.isOpenEmbedding_of_injective rfl hc hi), ?_, ?_⟩
  · rw [← h.2.1, image_comp]
    congr 1
    ext p
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
      rw [h0]
      exact ⟨hz, rfl⟩
    · obtain ⟨z, t⟩ := p
      rintro ⟨hz, rfl⟩
      exact ⟨(z, 0), ⟨hz, rfl⟩, h0 z⟩
  · ext p
    exact (h.mem_iff _).trans (h1 p)

/-- Reparametrisation of the heights. -/
theorem IsDiscChart.heights (h : IsDiscChart S D e) {q : ℝ → ℝ} (hc : Continuous q)
    (hi : Function.Injective q) (h0 : q 0 = 0) : IsDiscChart S D (e ∘ Prod.map id q) :=
  h.comp (continuous_id.prodMap hc) (Function.injective_id.prodMap hi) (fun z => by simp [h0])
    fun _ => Iff.rfl

/-- If two charts agree above the disc, a homeomorphism of the space carries the one new surface to
the other. -/
theorem exists_homeomorph_of_eq_above [T2Space M] (h : IsDiscChart S D e) (h' : IsDiscChart S D f)
    (hef : ∀ z t, 0 ≤ t → e (z, t) = f (z, t)) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' surgered S e = surgered S f := by
  have := exists_homeomorph_of_eq_below h.flip h'.flip fun z t ht => hef z (-t) (by linarith)
  rwa [surgered_flip h, surgered_flip h'] at this

theorem exists_homeomorph_trans {S₁ S₂ S₃ : Set M}
    (h : ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' S₁ = S₂)
    (h' : ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' S₂ = S₃) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' S₁ = S₃ := by
  obtain ⟨H, hS, hD, h1⟩ := h
  obtain ⟨H', hS', hD', h2⟩ := h'
  have key : ∀ A : Set M, (H.trans H') '' A = H' '' (H '' A) := fun A => image_comp H' H A
  exact ⟨H.trans H', by rw [key, hS, hS'], by rw [key, hD, hD'], by rw [key, h1, h2]⟩

/-- The heights of a chart may be squeezed. -/
theorem exists_homeomorph_heights [T2Space M] (h : IsDiscChart S D e) {q : ℝ → ℝ}
    (hc : Continuous q) (hi : StrictMono q) (h0 : q 0 = 0) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧
      H '' surgered S e = surgered S (e ∘ Prod.map id q) := by
  let q₁ : ℝ → ℝ := fun t => if t ≤ 0 then t else q t
  have hc₁ : Continuous q₁ := continuous_id.if_le hc continuous_id continuous_const fun t ht => by
    rw [show t = 0 from ht, h0]
    rfl
  have hi₁ : StrictMono q₁ := fun s t hst => by
    simp only [q₁]
    split_ifs with h1 h2 h2
    · exact hst
    · exact h1.trans_lt (h0 ▸ hi (not_le.1 h2))
    · exact (h1 (hst.le.trans h2)).elim
    · exact hi hst
  have h₁ := h.heights hc₁ hi₁.injective (by simp [q₁])
  refine exists_homeomorph_trans (exists_homeomorph_of_eq_below h h₁ fun z t ht => ?_)
    (exists_homeomorph_of_eq_above h₁ (h.heights hc hi.injective h0) fun z t ht => ?_)
  · simp [q₁, ht]
  · rcases ht.eq_or_lt with rfl | ht
    · simp [q₁, h0]
    · simp [q₁, ht.not_ge]

/-- The chart `e` read in the chart `f`, near the disc and with squeezed heights: a map `K` of the
solid cylinder into itself that fixes the disc at height `0` and keeps the side and the rim. -/
theorem exists_transition [T2Space M] (h : IsDiscChart S D e) (h' : IsDiscChart S D f)
    (hs : SameSides e f) : ∃ (q : ℝ → ℝ) (ψ : ℂ → ℂ) (K : ℂ × ℝ → ℂ × ℝ),
      (Continuous q ∧ StrictMono q ∧ q 0 = 0) ∧
      (∀ b, ‖b‖ ≤ 1 → ‖ψ b‖ ≤ 1 ∧ e (ψ b, 0) = f (b, 0)) ∧
      ContinuousOn K {p | ‖p.1‖ ≤ 1} ∧ InjOn K {p | ‖p.1‖ ≤ 1} ∧
      (∀ b t, ‖b‖ ≤ 1 → f (K (b, t)) = e (ψ b, q t)) ∧
      (∀ b t, ‖b‖ ≤ 1 → ‖(K (b, t)).1‖ ≤ 1 ∧ (‖(K (b, t)).1‖ = 1 ↔ ‖b‖ = 1)) ∧
      (∀ b, ‖b‖ ≤ 1 → K (b, 0) = (b, 0)) ∧ ∀ b t, ‖b‖ ≤ 1 → 0 < t → 0 < (K (b, t)).2 := by
  let ge := (h.1.toOpenPartialHomeomorph e).symm
  let gf := (h'.1.toOpenPartialHomeomorph f).symm
  have hge : ∀ p, ge (e p) = p := fun p => (h.1.toOpenPartialHomeomorph e).left_inv (mem_univ p)
  have hgf : ∀ p, gf (f p) = p := fun p => (h'.1.toOpenPartialHomeomorph f).left_inv (mem_univ p)
  have hgec : ContinuousOn ge (range e) := by
    have := ge.continuousOn
    rwa [show ge.source = range e by simp [ge]] at this
  have hgfc : ContinuousOn gf (range f) := by
    have := gf.continuousOn
    rwa [show gf.source = range f by simp [gf]] at this
  -- the disc
  let ψ : ℂ → ℂ := fun b => (ge (f (b, 0))).1
  have hψ : ∀ b, ‖b‖ ≤ 1 → ‖ψ b‖ ≤ 1 ∧ e (ψ b, 0) = f (b, 0) := fun b hb => by
    have hD : f (b, 0) ∈ D := (h'.mem_disc_iff _).2 ⟨hb, rfl⟩
    rw [← h.2.1] at hD
    obtain ⟨⟨b', t⟩, ⟨hb', rfl⟩, he⟩ := hD
    have : ψ b = b' := by
      change (ge (f (b, 0))).1 = b'
      rw [← he, hge]
    rw [this]
    exact ⟨hb', he⟩
  have hψ1 : ∀ b, ‖b‖ ≤ 1 → (‖ψ b‖ = 1 ↔ ‖b‖ = 1) := fun b hb => by
    have := h.mem_iff (ψ b, 0)
    rw [(hψ b hb).2, h'.mem_iff] at this
    exact this.symm
  -- the heights
  obtain ⟨v, w, -, hw, hv, hw0, hvw⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) (n := e ⁻¹' range f)
    (h'.1.isOpen_range.preimage h.1.continuous) (by
      rintro ⟨b, t⟩ ⟨hb, rfl⟩
      have hD : e (b, 0) ∈ D := (h.mem_disc_iff _).2 ⟨mem_closedBall_zero_iff.1 hb, rfl⟩
      rw [← h'.2.1] at hD
      exact image_subset_range _ _ hD)
  obtain ⟨δ, hδ, hδw⟩ := Metric.isOpen_iff.1 hw 0 (hw0 rfl)
  let q : ℝ → ℝ := fun t => 2 * δ / Real.pi * Real.arctan t
  have hpos : 0 < 2 * δ / Real.pi := by positivity
  have hqc : Continuous q := by fun_prop
  have hqm : StrictMono q := fun s t hst => mul_lt_mul_of_pos_left (Real.arctan_strictMono hst) hpos
  have hq0 : q 0 = 0 := by simp [q]
  have hqδ : ∀ t, |q t| < δ := fun t => by
    have h1 := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    calc |q t| = 2 * δ / Real.pi * |Real.arctan t| := by rw [abs_mul, abs_of_pos hpos]
      _ < 2 * δ / Real.pi * (Real.pi / 2) := mul_lt_mul_of_pos_left h1 hpos
      _ = δ := by field_simp
  have hr : ∀ b t, ‖b‖ ≤ 1 → e (ψ b, q t) ∈ range f := fun b t hb =>
    hvw (show (ψ b, q t) ∈ v ×ˢ w from
      ⟨hv (mem_closedBall_zero_iff.2 (hψ b hb).1), hδw (by simpa using hqδ t)⟩)
  let K : ℂ × ℝ → ℂ × ℝ := fun p => gf (e (ψ p.1, q p.2))
  have hK : ∀ b t, ‖b‖ ≤ 1 → f (K (b, t)) = e (ψ b, q t) := fun b t hb => by
    obtain ⟨p, hp⟩ := hr b t hb
    change f (gf (e (ψ b, q t))) = _
    rw [← hp, hgf]
  have hKc : ContinuousOn K {p | ‖p.1‖ ≤ 1} := by
    refine hgfc.comp (h.1.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop)))
      fun p hp => hr p.1 p.2 hp
    refine continuous_fst.comp_continuousOn (hgec.comp
      (h'.1.continuous.comp (by fun_prop : Continuous fun p : ℂ × ℝ => (p.1, (0 : ℝ)))).continuousOn
      fun p hp => ⟨_, (hψ p.1 hp).2⟩)
  have hK1 : ∀ b t, ‖b‖ ≤ 1 → (‖(K (b, t)).1‖ = 1 ↔ ‖b‖ = 1) := fun b t hb => by
    rw [← h'.mem_iff, hK b t hb, h.mem_iff]
    exact hψ1 b hb
  have hK0 : ∀ b, ‖b‖ ≤ 1 → K (b, 0) = (b, 0) := fun b hb => by
    change gf (e (ψ b, q 0)) = _
    rw [hq0, (hψ b hb).2, hgf]
  have hKle : ∀ b t, ‖b‖ ≤ 1 → ‖(K (b, t)).1‖ ≤ 1 := fun b t hb => by
    by_contra! hlt
    have hb1 : ‖b‖ ≠ 1 := fun h1 => hlt.ne' ((hK1 b t hb).2 h1)
    have hcont : Continuous fun s => ‖(K (b, s)).1‖ := (continuous_norm.comp continuous_fst).comp
      (hKc.comp_continuous (by fun_prop) fun s => hb)
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont (c := 1)
      ⟨0, by rw [hK0 b hb]; exact hb⟩ ⟨t, hlt.le⟩
    exact hb1 ((hK1 b s hb).1 hs)
  refine ⟨q, ψ, K, ⟨hqc, hqm, hq0⟩, hψ, hKc, ?_, hK, fun b t hb => ⟨hKle b t hb, hK1 b t hb⟩, hK0,
    fun b t hb ht => ?_⟩
  · rintro ⟨b, t⟩ hb ⟨b', t'⟩ hb' heq
    have h1 := hK b t hb
    rw [heq, hK b' t' hb'] at h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj (h.1.injective h1)
    have h4 := (hψ b hb).2
    rw [← h2, (hψ b' hb').2] at h4
    exact Prod.ext (Prod.mk.inj (h'.1.injective h4)).1.symm (hqm.injective h3).symm
  · have hne : ∀ b t, ‖b‖ ≤ 1 → 0 < t → (K (b, t)).2 ≠ 0 := fun b t hb ht h0 => by
      have := (h'.mem_disc_iff _).2 ⟨hKle b t hb, h0⟩
      rw [hK b t hb, h.mem_disc_iff] at this
      exact (hq0 ▸ hqm ht).ne' this.2
    obtain ⟨ξ, hξ, H⟩ := hs 1 one_pos
    obtain ⟨d, hd, hdq⟩ := Metric.continuousAt_iff.1 (hqc.continuousAt (x := 0)) ξ hξ
    have hd2 : 0 < q (d / 2) := hq0 ▸ hqm (half_pos hd)
    have hone : ‖(1 : ℂ)‖ ≤ 1 := by simp
    obtain ⟨p, hp, -, -, hp0⟩ := H (ψ 1) (q (d / 2)) ((hψ1 1 hone).2 (by simp))
      (by
        have := hdq (x := d / 2) (by rw [dist_zero_right, Real.norm_of_nonneg (half_pos hd).le]
                                     exact half_lt_self hd)
        rwa [hq0, dist_zero_right] at this) hd2.ne'
    have hp1 : K (1, d / 2) = p := h'.1.injective ((hK 1 _ hone).trans hp.symm)
    by_contra hle
    have hA : IsPreconnected (closedBall (0 : ℂ) 1 ×ˢ Ioi (0 : ℝ)) :=
      (convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Ioi
    obtain ⟨⟨b', t'⟩, ⟨hb', ht'⟩, h0⟩ := hA.intermediate_value (f := fun p => (K p).2)
      (a := (b, t)) (b := (1, d / 2)) ⟨mem_closedBall_zero_iff.2 hb, ht⟩
      ⟨mem_closedBall_zero_iff.2 hone, half_pos hd⟩
      (continuous_snd.comp_continuousOn (hKc.mono fun p hp => mem_closedBall_zero_iff.1 hp.1))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, by
        change 0 ≤ (K (1, d / 2)).2
        rw [hp1]
        exact ((mul_pos_iff_of_pos_left hd2).1 hp0).le⟩)
    exact hne b' t' (mem_closedBall_zero_iff.1 hb') ht' h0

/-- The new surface depends only on how the coordinates lay the discs of the solid cylinder. -/
theorem surgered_subset (h : IsDiscChart S D e)
    (hef : ∀ z t, ‖z‖ ≤ 1 → ∃ z', ‖z'‖ ≤ 1 ∧ f (z', t) = e (z, t))
    (hfe : ∀ z t, ‖z‖ ≤ 1 → ∃ z', ‖z'‖ ≤ 1 ∧ e (z', t) = f (z, t)) :
    surgered S f ⊆ surgered S e := by
  rintro w (⟨hw, hw'⟩ | ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩)
  · refine Or.inl ⟨hw, ?_⟩
    rintro ⟨⟨z, t⟩, ht, rfl⟩
    obtain ⟨z', -, hz'⟩ := hef z t ((h.mem_iff _).1 hw).le
    exact hw' ⟨(z', t), ht, hz'⟩
  · obtain ⟨z', hz', hz''⟩ := hfe z t hz
    exact Or.inr ⟨(z', t), ⟨hz', ht⟩, hz''⟩

/-- The case of two charts with the same sides. -/
theorem exists_homeomorph_of_sameSides [T2Space M] (h : IsDiscChart S D e)
    (h' : IsDiscChart S D f) (hs : SameSides e f) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' surgered S e = surgered S f := by
  obtain ⟨q, ψ, K, ⟨hqc, hqm, hq0⟩, hψ, hKc, hKi, hK, hK1, hK0, hKpos⟩ := exists_transition h h' hs
  let r : ℂ → ℝ := fun z => max 1 ‖z‖
  have hr : ∀ z, 0 < r z := fun z => one_pos.trans_le (le_max_left _ _)
  have hr' : ∀ z, ‖(r z)⁻¹ • z‖ = ‖z‖ / r z := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr z).le, inv_mul_eq_div]
  have hb : ∀ z, ‖(r z)⁻¹ • z‖ ≤ 1 := fun z => by
    rw [hr', div_le_one (hr z)]
    exact le_max_right _ _
  let γ : ℂ × ℝ → ℂ × ℝ := fun p =>
    (r p.1 • (K ((r p.1)⁻¹ • p.1, p.2)).1, (K ((r p.1)⁻¹ • p.1, p.2)).2)
  have hrc : Continuous r := continuous_const.max continuous_norm
  have hγc : Continuous γ := by
    have h1 : Continuous fun p : ℂ × ℝ => K ((r p.1)⁻¹ • p.1, p.2) := by
      have h2 : Continuous fun p : ℂ × ℝ => (r p.1)⁻¹ :=
        (hrc.comp continuous_fst).inv₀ fun p => (hr p.1).ne'
      exact hKc.comp_continuous ((h2.smul continuous_fst).prodMk continuous_snd) fun p => hb p.1
    exact ((hrc.comp continuous_fst).smul h1.fst).prodMk h1.snd
  have hγ1 : ∀ z t, ‖z‖ ≤ 1 → γ (z, t) = K (z, t) := fun z t hz => by
    have : r z = 1 := max_eq_left hz
    simp only [γ, this, inv_one, one_smul]
  have hγ2 : ∀ z t, 1 < ‖z‖ → ‖(γ (z, t)).1‖ = ‖z‖ := fun z t hz => by
    have h1 : r z = ‖z‖ := max_eq_right hz.le
    have h2 : ‖(r z)⁻¹ • z‖ = 1 := by rw [hr', h1, div_self (one_pos.trans hz).ne']
    change ‖r z • (K ((r z)⁻¹ • z, t)).1‖ = _
    rw [norm_smul, ((hK1 _ t (hb z)).2).2 h2, mul_one, Real.norm_of_nonneg (hr z).le, h1]
  have hγn : ∀ p, ‖(γ p).1‖ = 1 ↔ ‖p.1‖ = 1 := fun ⟨z, t⟩ => by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [hγ1 z t hz]
      exact (hK1 z t hz).2
    · rw [hγ2 z t hz]
  have hγr : ∀ p, r (γ p).1 = r p.1 := fun ⟨z, t⟩ => by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [hγ1 z t hz]
      exact (max_eq_left (hK1 z t hz).1).trans (max_eq_left hz).symm
    · exact congrArg (max 1) (hγ2 z t hz)
  have hγi : Function.Injective γ := fun p p' heq => by
    have h1 : r p.1 = r p'.1 := by rw [← hγr, heq, hγr]
    obtain ⟨h2, h3⟩ := Prod.mk.inj heq
    rw [h1] at h2 h3
    have h4 := hKi (h1 ▸ hb p.1) (hb p'.1)
      (Prod.ext (smul_right_injective ℂ (hr p'.1).ne' h2) h3)
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    exact Prod.ext (smul_right_injective ℂ (inv_ne_zero (hr p'.1).ne') h5) h6
  have hγ0 : ∀ z, γ (z, 0) = (z, 0) := fun z => by
    simp only [γ, hK0 _ (hb z), smul_smul, mul_inv_cancel₀ (hr z).ne', one_smul]
  have hγpos : ∀ p : ℂ × ℝ, 0 < p.2 → 0 < (γ p).2 := fun p hp => hKpos _ _ (hb p.1) hp
  let γ' : ℂ × ℝ → ℂ × ℝ := fun p => if p.2 ≤ 0 then p else γ p
  have hγ'c : Continuous γ' := continuous_id.if_le hγc continuous_snd continuous_const
    fun p hp => by
      obtain ⟨z, t⟩ := p
      obtain rfl : t = 0 := hp
      exact (hγ0 z).symm
  have hγ'i : Function.Injective γ' := fun p p' heq => by
    simp only [γ'] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · exact ((heq ▸ h1).not_gt (hγpos p' (not_le.1 h2))).elim
    · exact ((heq ▸ h2 : (γ p).2 ≤ 0).not_gt (hγpos p (not_le.1 h1))).elim
    · exact hγi heq
  have hγ'n : ∀ p, ‖(γ' p).1‖ = 1 ↔ ‖p.1‖ = 1 := fun p => by
    simp only [γ']
    split_ifs
    · rfl
    · exact hγn p
  have h₁ := h.heights hqc hqm.injective hq0
  have h₂ := h'.comp hγc hγi hγ0 hγn
  have h₃ := h'.comp hγ'c hγ'i (fun z => by simp [γ']) hγ'n
  have heq : surgered S (e ∘ Prod.map id q) = surgered S (f ∘ γ) := by
    have h1 : ∀ z t, ‖z‖ ≤ 1 → f (γ (z, t)) = e (ψ z, q t) := fun z t hz => by
      rw [hγ1 z t hz, hK z t hz]
    have h2 : ∀ z t, ‖z‖ ≤ 1 → ∃ z', ‖z'‖ ≤ 1 ∧ f (γ (z', t)) = e (z, q t) := fun z t hz => by
      have hD := (h.mem_disc_iff (z, 0)).2 ⟨hz, rfl⟩
      rw [← h'.2.1] at hD
      obtain ⟨⟨b, s⟩, ⟨hb, rfl⟩, hbe⟩ := hD
      refine ⟨b, hb, ?_⟩
      rw [h1 b t hb, (Prod.mk.inj (h.1.injective ((hψ b hb).2.trans hbe))).1]
    have h3 : ∀ z t, ‖z‖ ≤ 1 → ∃ z', ‖z'‖ ≤ 1 ∧ e (z', q t) = f (γ (z, t)) := fun z t hz =>
      ⟨ψ z, (hψ z hz).1, (h1 z t hz).symm⟩
    exact (surgered_subset (f := e ∘ Prod.map id q) h₂ h3 h2).antisymm
      (surgered_subset (f := f ∘ γ) h₁ h2 h3)
  refine exists_homeomorph_trans (exists_homeomorph_heights h hqc hqm hq0) ?_
  rw [heq]
  refine exists_homeomorph_trans (exists_homeomorph_of_eq_above h₂ h₃ fun z t ht => ?_)
    (exists_homeomorph_of_eq_below h₃ h' fun z t ht => ?_)
  · rcases ht.eq_or_lt with rfl | ht
    · simp [γ', hγ0]
    · simp [γ', ht.not_ge]
  · simp [γ', ht]

/-- **The result of surgery along a disc is unique up to homeomorphisms of the ambient space**,
which can be chosen to carry the old surface and the disc to themselves. -/
theorem exists_homeomorph_of_isDiscSurgery [T2Space M] {S₁ S₂ : Set M}
    (h₁ : IsDiscSurgery S D S₁) (h₂ : IsDiscSurgery S D S₂) :
    ∃ H : M ≃ₜ M, H '' S = S ∧ H '' D = D ∧ H '' S₁ = S₂ := by
  obtain ⟨e, he, rfl⟩ := h₁
  obtain ⟨f, hf, rfl⟩ := h₂
  rcases sameSides_or he hf with hs | hs
  · exact exists_homeomorph_of_sameSides he hf hs
  · have := exists_homeomorph_of_sameSides he hf.flip hs
    rwa [surgered_flip hf] at this

end Published5
