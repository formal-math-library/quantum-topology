import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.FrontOrdered
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusTracks

/-!
# Two words for one braid have tracks carried into each other

The tracks of a word are drawn at any depth profile, so a word between two others may be drawn
in a band of heights of its own. Cancelling a letter with its inverse and Artin's relations keep
one order of the strands in depth, so they are traced by diffeomorphisms supported in the box.

## Main definitions

* `Canon.SlabTangle.timedStrand`: the strand of a word at a depth profile;
* `Canon.SlabTangle.Carries`: a diffeomorphism supported in the box takes tracks to tracks.

## Main results

* `Canon.SlabTangle.carries_of_ofWord_eq`: two words for one braid.
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Set Function
open Real (smoothTransition)
open Canon.BraidWord (strand strandX strandY box FrontOrdered HaveCommonOrder)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {a b u v w : BraidWord N}

/-- The position at the bottom of the strand from each position at the top. -/
def bottomPerm (w : BraidWord N) : Equiv.Perm (Fin N) :=
  (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹

lemma bottom_ofWord (w : BraidWord N) :
    BraidWord.Layer.bottom (BraidWord.Layer.ofWord w) = bottomPerm w :=
  BraidWord.Layer.bottom_ofWord w

lemma strandX_append (v w : BraidWord N) (p : Fin N) (u : ℝ) :
    strandX (v ++ w : BraidWord N) p u = strandX v p u +
      (strandX w (bottomPerm v p) (u - v.length) - ((bottomPerm v p : ℝ) + 1)) := by
  have h := BraidWord.Layer.x_append (BraidWord.Layer.ofWord v) (BraidWord.Layer.ofWord w) p u
  rw [show BraidWord.Layer.ofWord v ++ BraidWord.Layer.ofWord w =
      BraidWord.Layer.ofWord (v ++ w : BraidWord N) from List.map_append.symm] at h
  simpa [BraidWord.Layer.x_ofWord, bottom_ofWord,
    show (BraidWord.Layer.ofWord v).length = v.length from List.length_map _] using h

lemma strandY_append (v w : BraidWord N) (p : Fin N) (u : ℝ) :
    strandY (v ++ w : BraidWord N) p u =
      strandY v p u + strandY w (bottomPerm v p) (u - v.length) := by
  have h := BraidWord.Layer.y_append (BraidWord.Layer.ofWord v) (BraidWord.Layer.ofWord w) p u
  rw [show BraidWord.Layer.ofWord v ++ BraidWord.Layer.ofWord w =
      BraidWord.Layer.ofWord (v ++ w : BraidWord N) from List.map_append.symm] at h
  simpa [BraidWord.Layer.y_ofWord, bottom_ofWord,
    show (BraidWord.Layer.ofWord v).length = v.length from List.length_map _] using h

/-- Below its letters a word has reached its bottom positions. -/
lemma coord_below (w : BraidWord N) (p : Fin N) {u : ℝ} (h : (w.length : ℝ) ≤ u) :
    strandX w p u = (bottomPerm w p : ℝ) + 1 ∧ strandY w p u = 0 :=
  ⟨BraidWord.strandX_below w p h, BraidWord.strandY_below w p h⟩

/-- The strand of a word at the depth `φ z` at height `z`. -/
def timedStrand (w : BraidWord N) (φ : ℝ → ℝ) (p : Fin N) (z : ℝ) : V :=
  !₂[strandX w p (φ z), strandY w p (φ z), z]

lemma strand_eq_timed (w : BraidWord N) :
    strand w = timedStrand w fun z => w.length * (1 - z) := rfl

/-- A depth profile: below the word at the bottom of the box and above it at the top. -/
structure IsProfile (w : BraidWord N) (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  bottom : ∀ z ≤ 0, (w.length : ℝ) ≤ φ z
  top : ∀ z, 1 ≤ z → φ z ≤ 0

lemma isProfile_linear (w : BraidWord N) : IsProfile w fun z => (w.length : ℝ) * (1 - z) where
  contDiff := contDiff_const.mul (contDiff_const.sub contDiff_id)
  bottom z hz := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  top z hz := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)

lemma contDiff_strandXY (w : BraidWord N) (p : Fin N) :
    ContDiff ℝ ∞ (strandX w p) ∧ ContDiff ℝ ∞ (strandY w p) := by
  constructor
  · simpa only [← funext (BraidWord.Layer.x_ofWord w p)] using
      BraidWord.Layer.contDiff_x (BraidWord.Layer.ofWord w) p
  · simpa only [← funext (BraidWord.Layer.y_ofWord w p)] using
      BraidWord.Layer.contDiff_y (BraidWord.Layer.ofWord w) p

lemma timedStrand_of_bottom {φ : ℝ → ℝ} (hφ : IsProfile w φ) (p : Fin N) {z : ℝ} (hz : z ≤ 0) :
    timedStrand w φ p z = !₂[(bottomPerm w p : ℝ) + 1, 0, z] := by
  simp [timedStrand, coord_below w p (hφ.bottom z hz)]

lemma timedStrand_of_top {φ : ℝ → ℝ} (hφ : IsProfile w φ) (p : Fin N) {z : ℝ} (hz : 1 ≤ z) :
    timedStrand w φ p z = !₂[(p : ℝ) + 1, 0, z] := by
  simp [timedStrand, BraidWord.strandX_above w p (hφ.top z hz),
    BraidWord.strandY_above w p (hφ.top z hz)]

/-- A diffeomorphism supported in the box takes each track of `v` to that of `w`, height to
height. -/
def Carries (v w : BraidWord N) : Prop :=
  ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ box N, D x = x) ∧ ∀ p z, D (strand v p z) = strand w p z

lemma Carries.refl (v : BraidWord N) : Carries v v :=
  ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun _ _ => rfl⟩

lemma Carries.symm (h : Carries v w) : Carries w v :=
  let ⟨D, hD, hDs⟩ := h
  ⟨D.symm, fun _ hx => symm_eq_self hD hx, fun p z => by simp [← hDs]⟩

lemma Carries.trans (h : Carries u v) (h' : Carries v w) : Carries u w :=
  let ⟨D, hD, hDs⟩ := h
  let ⟨E, hE, hEs⟩ := h'
  ⟨D.trans E, fun _ hx => trans_eq_self hD hE hx, fun p z => by simp [hDs, hEs]⟩

lemma Carries.bottomPerm_eq (h : Carries v w) : bottomPerm v = bottomPerm w := by
  obtain ⟨D, hD, hDs⟩ := h
  ext p
  have hz : (-1 : ℝ) ≤ 0 := by norm_num
  have e := hDs p (-1)
  rw [strand_eq_timed, strand_eq_timed, timedStrand_of_bottom (isProfile_linear v) p hz,
    timedStrand_of_bottom (isProfile_linear w) p hz, hD _ (fun hb => by
      have := hb.2.2.1
      simp at this
      linarith)] at e
  simpa using congrArg (fun x : V => x 0) e

/-- The tracks of a word at two profiles differ by a diffeomorphism supported in the box. -/
theorem exists_retime {φ ψ : ℝ → ℝ} (hφ : IsProfile w φ) (hψ : IsProfile w ψ) :
    ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ box N, D x = x) ∧
      ∀ p z, D (timedStrand w φ p z) = timedStrand w ψ p z := by
  set P : ℝ → Fin N → ℝ → V := fun s =>
    timedStrand w fun z => (1 - smoothTransition s) * φ z + smoothTransition s * ψ z
  have hP : ∀ s, IsProfile w fun z => (1 - smoothTransition s) * φ z + smoothTransition s * ψ z :=
    fun s =>
    { contDiff := (contDiff_const.mul hφ.contDiff).add (contDiff_const.mul hψ.contDiff)
      bottom := fun z hz => by
        nlinarith [hφ.bottom z hz, hψ.bottom z hz, smoothTransition.nonneg s,
          smoothTransition.le_one s]
      top := fun z hz => by
        nlinarith [hφ.top z hz, hψ.top z hz, smoothTransition.nonneg s,
          smoothTransition.le_one s] }
  suffices h : ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ box N, D x = x) ∧
      ∀ p z, D (P 0 p z) = P 1 p z by
    obtain ⟨D, hD, hDP⟩ := h
    exact ⟨D, hD, fun p z => by
      simpa [P, smoothTransition.zero, smoothTransition.one] using hDP p z⟩
  refine exists_boxDiffeo_of_graphs (P := P) (fun p => ?_)
    (fun s p z => by simp [P, timedStrand]) (fun s p z hz => ?_) fun s _ z _ =>
    ⟨fun p q e => ?_, fun p => ?_⟩
  · have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        (1 - smoothTransition x.1) * φ x.2 + smoothTransition x.1 * ψ x.2 :=
      ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
        (hφ.contDiff.comp contDiff_snd)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul (hψ.contDiff.comp contDiff_snd))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [P, timedStrand]
    exacts [(contDiff_strandXY w p).1.comp hd, (contDiff_strandXY w p).2.comp hd, contDiff_snd]
  · simp only [mem_Ioo, not_and_or, not_lt] at hz
    rcases hz with h | h
    · exact (timedStrand_of_bottom (hP s) p h).trans (timedStrand_of_bottom (hP 0) p h).symm
    · exact (timedStrand_of_top (hP s) p h).trans (timedStrand_of_top (hP 0) p h).symm
  · exact BraidWord.strandXY_injective w
      (by simpa [P, timedStrand] using congrArg (fun x : V => x 0) e)
      (by simpa [P, timedStrand] using congrArg (fun x : V => x 1) e)
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := BraidWord.strand_mem_box w p
      ((1 - smoothTransition s) * φ z + smoothTransition s * ψ z)
    rw [abs_le] at h₃
    simp only [P, timedStrand, mem_Ioo]
    simp
    exact ⟨⟨by linarith, by linarith⟩, by linarith [h₃.1], by linarith [h₃.2]⟩

/-- Words with a common order carry each other's tracks. -/
theorem carries_of_haveCommonOrder (h : HaveCommonOrder v w) : Carries v w := by
  obtain ⟨r, hr, hv, hw, hp⟩ := h
  obtain ⟨P, hsm, hh, hout, hmem, hends⟩ :=
    BraidWord.exists_boxFamily_of_frontOrdered hr hv hw hp
  obtain ⟨g, T, U, hT, -, hUT, -, hTi, hg₀, hg₁, hg₂, -, hTopen⟩ := exists_shrink N
  have hinj : Injective (T 1) := LeftInverse.injective (hUT 1)
  have hfix : ∀ (w : BraidWord N) p z, z ∈ Icc (0 : ℝ) 1 →
      T 1 (strand w p z) = strand w p z := fun w p z hz => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := BraidWord.strand_mem_box w p (w.length * (1 - z))
    rw [abs_le] at h₃
    have h₀ := hg₀ (strandX w p (w.length * (1 - z))) ⟨by linarith, by linarith⟩
    have h₁' := hg₁ (strandY w p (w.length * (1 - z))) ⟨by linarith [h₃.1], by linarith [h₃.2]⟩
    have h₂' := hg₂ z hz
    ext i
    rw [hTi]
    fin_cases i <;> simp [strand, h₀, h₁', h₂']
  -- only the two horizontal coordinates are shrunk
  set Q : ℝ → Fin N → ℝ → V := fun s p z => !₂[T 1 (P s p z) 0, T 1 (P s p z) 1, z] with hQ
  have hQmid : ∀ s p, ∀ z ∈ Icc (0 : ℝ) 1, Q s p z = T 1 (P s p z) := fun s p z hz => by
    ext i
    fin_cases i <;> simp [Q, hTi, hh, hg₂ z hz]
  have hQend : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, Q s p z = strand v p z := fun s p z hz => by
    have hv' : strand v p z 0 ∈ Icc (1 / 2 : ℝ) (N + 1 / 2) ∧
        strand v p z 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := BraidWord.strand_mem_box v p (v.length * (1 - z))
      rw [abs_le] at h₃
      simp [strand]
      exact ⟨⟨by linarith, by linarith⟩, by linarith [h₃.1], by linarith [h₃.2]⟩
    ext i
    fin_cases i <;> simp [Q, hTi, hout s p z hz, hg₀ _ hv'.1, hg₁ _ hv'.2, BraidWord.strand_two]
  suffices h : ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ box N, D x = x) ∧
      ∀ p z, D (Q 0 p z) = Q 1 p z by
    obtain ⟨D, hD, hDQ⟩ := h
    refine ⟨D, hD, fun p z => ?_⟩
    have h0 : Q 0 p z = strand v p z ∧ Q 1 p z = strand w p z := by
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · simp only [hQmid _ _ _ hz, (hends p z).1, (hends p z).2, hfix _ _ _ hz, and_self]
      · have hz' : z ∉ Ioo (0 : ℝ) 1 := fun h => hz (Ioo_subset_Icc_self h)
        exact ⟨hQend 0 p z hz', (hQend 1 p z hz').trans
          ((hout 1 p z hz').symm.trans (hends p z).2)⟩
    rw [← h0.1, hDQ, h0.2]
  refine exists_boxDiffeo_of_graphs (P := Q) (fun p => ?_)
    (fun s p z => by simp [Q]) (fun s p z hz => (hQend s p z hz).trans (hQend 0 p z hz).symm)
    fun s hs z hz => ⟨fun p q e => ?_, fun p => ?_⟩
  · have h : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => T 1 (P x.1 p x.2) i := fun i =>
      (contDiff_coord i).comp (hT.comp (contDiff_const.prodMk (hsm p)))
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [Q]
    exacts [h 0, h 1, contDiff_snd]
  · simp only [hQmid _ _ _ hz] at e
    exact (hmem s hs z hz).1 (hinj e)
  · have hb := (hmem s hs z hz).2 p
    have := hTopen (show P s p z ∈ slotBox N from
      ⟨hb.1, hb.2.1, by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩)
    rw [hQmid _ _ _ hz]
    exact ⟨this.1, this.2.1⟩

/-! ### A word between two others -/

/-- The depth profile that runs through `a`, `v` and `b` in bands of heights of their own. -/
def blockProfile (a v b : BraidWord N) (z : ℝ) : ℝ :=
  a.length * smoothTransition (3 - 3 * z) + v.length * smoothTransition (5 - 9 * z) +
    b.length * smoothTransition (1 - 3 * z)

lemma isProfile_blockProfile (a v b : BraidWord N) :
    IsProfile (a ++ v ++ b) (blockProfile a v b) where
  contDiff := ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))
  bottom z hz := by
    rw [List.length_append, List.length_append]
    simp [blockProfile, smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 3 * z),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - 9 * z),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - 3 * z)]
  top z hz := by
    simp [blockProfile, smoothTransition.zero_of_nonpos (by linarith : 3 - 3 * z ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : 5 - 9 * z ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : 1 - 3 * z ≤ 0)]

/-- Above the band of the middle word the tracks are those of the upper word. -/
lemma timedStrand_block_top (a v b : BraidWord N) (p : Fin N) {z : ℝ} (hz : 5 / 9 ≤ z) :
    timedStrand (a ++ v ++ b) (blockProfile a v b) p z =
      timedStrand a (fun z => a.length * smoothTransition (3 - 3 * z)) p z := by
  have hd : blockProfile a v b z = a.length * smoothTransition (3 - 3 * z) := by
    simp [blockProfile, smoothTransition.zero_of_nonpos (by linarith : 5 - 9 * z ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith : 1 - 3 * z ≤ 0)]
  have hle : (a.length : ℝ) * smoothTransition (3 - 3 * z) ≤ a.length :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (smoothTransition.le_one _)
  simp only [timedStrand, List.append_assoc, strandX_append, strandY_append]
  rw [hd]
  simp [BraidWord.strandX_above _ _ (show (a.length : ℝ) * smoothTransition (3 - 3 * z) -
      a.length ≤ 0 by linarith),
    BraidWord.strandY_above _ _ (show (a.length : ℝ) * smoothTransition (3 - 3 * z) -
      a.length ≤ 0 by linarith),
    BraidWord.strandX_above _ _ (show (a.length : ℝ) * smoothTransition (3 - 3 * z) -
      a.length - v.length ≤ 0 by linarith [(Nat.cast_nonneg v.length : (0 : ℝ) ≤ _)]),
    BraidWord.strandY_above _ _ (show (a.length : ℝ) * smoothTransition (3 - 3 * z) -
      a.length - v.length ≤ 0 by linarith [(Nat.cast_nonneg v.length : (0 : ℝ) ≤ _)])]

/-- Below the band of the middle word the tracks are those of the lower word. -/
lemma timedStrand_block_bottom (a v b : BraidWord N) (p : Fin N) {z : ℝ} (hz : z ≤ 4 / 9) :
    timedStrand (a ++ v ++ b) (blockProfile a v b) p z =
      timedStrand b (fun z => b.length * smoothTransition (1 - 3 * z))
        (bottomPerm v (bottomPerm a p)) z := by
  set d := (b.length : ℝ) * smoothTransition (1 - 3 * z) with hd'
  have hd : blockProfile a v b z = a.length + v.length + d := by
    simp [blockProfile, d, smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 - 3 * z),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ 5 - 9 * z)]
  have hd0 : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (smoothTransition.nonneg _)
  simp only [timedStrand, List.append_assoc, strandX_append, strandY_append]
  rw [hd, show (a.length : ℝ) + v.length + d - a.length = v.length + d by ring,
    show (v.length : ℝ) + d - v.length = d by ring]
  obtain ⟨xa, ya⟩ := coord_below a p
    (show (a.length : ℝ) ≤ a.length + v.length + d by
      linarith [(Nat.cast_nonneg v.length : (0 : ℝ) ≤ _)])
  obtain ⟨xv, yv⟩ := coord_below v (bottomPerm a p)
    (show (v.length : ℝ) ≤ v.length + d by linarith)
  simp [xa, ya, xv, yv, d]

/-- The height of the band of the middle word, from its own height. -/
def bandHeight : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun x := !₂[x 0, x 1, (x 2 + 4) / 9]
  invFun x := !₂[x 0, x 1, 9 * x 2 - 4]
  left_inv x := by
    ext i
    fin_cases i <;> simp
    ring
  right_inv x := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [contDiff_coord 0, contDiff_coord 1,
      ((contDiff_coord 2).add contDiff_const).div_const _]).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [contDiff_coord 0, contDiff_coord 1,
      (contDiff_const.mul (contDiff_coord 2)).sub contDiff_const]).contMDiff

lemma bandHeight_apply (x : V) : bandHeight x = !₂[x 0, x 1, (x 2 + 4) / 9] := rfl

/-- In the band the tracks are those of the middle word. -/
lemma timedStrand_block_band (a v b : BraidWord N) (p : Fin N) {z : ℝ}
    (hz : z ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    timedStrand (a ++ v ++ b) (blockProfile a v b) p z =
      bandHeight (timedStrand v (fun ζ => v.length * smoothTransition (1 - ζ)) (bottomPerm a p)
        (9 * z - 4)) := by
  set d := (v.length : ℝ) * smoothTransition (1 - (9 * z - 4)) with hd'
  have hd : blockProfile a v b z = a.length + d := by
    simp [blockProfile, d, smoothTransition.one_of_one_le (by linarith [hz.2] : 1 ≤ 3 - 3 * z),
      smoothTransition.zero_of_nonpos (by linarith [hz.1] : 1 - 3 * z ≤ 0)]
    left
    ring_nf
  have hd0 : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (smoothTransition.nonneg _)
  have hd1 : d ≤ v.length := mul_le_of_le_one_right (Nat.cast_nonneg _) (smoothTransition.le_one _)
  simp only [timedStrand, List.append_assoc, strandX_append, strandY_append]
  rw [hd, show (a.length : ℝ) + d - a.length = d by ring]
  obtain ⟨xa, ya⟩ := coord_below a p (show (a.length : ℝ) ≤ a.length + d by linarith)
  simp [bandHeight_apply, d, xa, ya,
    BraidWord.strandX_above b _ (show d - v.length ≤ 0 by linarith),
    BraidWord.strandY_above b _ (show d - v.length ≤ 0 by linarith)]

/-- A diffeomorphism supported in the box of the band is supported in the box. -/
lemma conjugate_bandHeight_eq_self {D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hD : ∀ x ∉ box N, D x = x) {x : V}
    (hx : ¬(x ∈ box N ∧ x 2 ∈ Icc (4 / 9 : ℝ) (5 / 9))) : conjugate bandHeight D x = x := by
  refine conjugate_eq_self _ hD ?_
  rintro ⟨y, ⟨h₀, h₁, h₂, h₃⟩, rfl⟩
  simp only [bandHeight_apply, BraidWord.box, mem_ofPred_eq, mem_Icc] at hx
  simp at hx
  simp only [mem_Icc] at h₀ h₁
  exact absurd (hx h₀.1 h₀.2 h₁.1 h₁.2 (by linarith) (by linarith) (by linarith)) (by linarith)

/-- Words that carry each other do so between any others. -/
theorem Carries.context (h : Carries v w) (a b : BraidWord N) :
    Carries (a ++ v ++ b) (a ++ w ++ b) := by
  have hperm := h.bottomPerm_eq
  obtain ⟨D, hD, hDs⟩ := h
  have hS : ∀ u : BraidWord N, IsProfile u fun ζ => u.length * smoothTransition (1 - ζ) := fun u =>
    { contDiff := contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
      bottom := fun z hz => by simp [smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - z)]
      top := fun z hz => by simp [smoothTransition.zero_of_nonpos (by linarith : 1 - z ≤ 0)] }
  obtain ⟨Rv, hRv, hRvs⟩ := exists_retime (hS v) (isProfile_linear v)
  obtain ⟨Rw, hRw, hRws⟩ := exists_retime (isProfile_linear w) (hS w)
  set F := (Rv.trans D).trans Rw
  have hF : ∀ x ∉ box N, F x = x := fun x hx =>
    trans_eq_self (fun y hy => trans_eq_self hRv hD hy) hRw hx
  have hFs : ∀ q ζ, F (timedStrand v (fun ζ => v.length * smoothTransition (1 - ζ)) q ζ) =
      timedStrand w (fun ζ => w.length * smoothTransition (1 - ζ)) q ζ := fun q ζ => by
    simp only [F, Diffeomorph.coe_trans, Function.comp_apply, hRvs]
    rw [← strand_eq_timed, hDs, strand_eq_timed, hRws]
  set G := conjugate bandHeight F
  have hG : ∀ x ∉ box N, G x = x := fun x hx =>
    conjugate_bandHeight_eq_self hF fun h => hx h.1
  have hGs : ∀ p z, G (timedStrand (a ++ v ++ b) (blockProfile a v b) p z) =
      timedStrand (a ++ w ++ b) (blockProfile a w b) p z := fun p z => by
    have out : z ∉ Icc (4 / 9 : ℝ) (5 / 9) →
        G (timedStrand (a ++ v ++ b) (blockProfile a v b) p z) =
        timedStrand (a ++ v ++ b) (blockProfile a v b) p z := fun hz =>
      conjugate_bandHeight_eq_self hF fun h => hz (by simpa [timedStrand] using h.2)
    rcases lt_or_ge z (4 / 9) with h₁ | h₁
    · rw [out fun h => by linarith [h.1], timedStrand_block_bottom a v b p h₁.le,
        timedStrand_block_bottom a w b p h₁.le, hperm]
    rcases lt_or_ge (5 / 9) z with h₂ | h₂
    · rw [out fun h => by linarith [h.2], timedStrand_block_top a v b p h₂.le,
        timedStrand_block_top a w b p h₂.le]
    have hm : z ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by linarith, by linarith⟩
    rw [timedStrand_block_band a v b p hm, timedStrand_block_band a w b p hm, conjugate_apply, hFs]
  obtain ⟨R, hR, hRs⟩ := exists_retime (isProfile_linear _) (isProfile_blockProfile a v b)
  obtain ⟨R', hR', hR's⟩ := exists_retime (isProfile_blockProfile a w b) (isProfile_linear _)
  exact ⟨(R.trans G).trans R', fun x hx =>
    trans_eq_self (fun y hy => trans_eq_self hR hG hy) hR' hx, fun p z => by
    simp only [strand_eq_timed, Diffeomorph.coe_trans, Function.comp_apply]
    rw [hRs, hGs, hR's]⟩

/-- Two words for one braid carry each other's tracks. -/
theorem carries_of_ofWord_eq (h : BraidGroup.ofWord v = BraidGroup.ofWord w) : Carries v w := by
  classical
  let S : Setoid (BraidWord N) := ⟨Carries, Carries.refl, Carries.symm, Carries.trans⟩
  let pre : Fin (N - 1) × Bool → Quotient S → Quotient S := fun l =>
    Quotient.map (fun v => l :: v) fun v v' hR => show Carries _ _ by
      simpa using hR.context [l] []
  have hinv : ∀ i b q, pre (i, b) (pre (i, !b) q) = q := fun i b q =>
    Quotient.inductionOn q fun v => Quotient.sound (show Carries _ _ by
      simpa using (carries_of_haveCommonOrder (BraidWord.haveCommonOrder_cancel i b)).context [] v)
  let gen : Fin (N - 1) → Equiv.Perm (Quotient S) := fun i =>
    ⟨pre (i, true), pre (i, false), hinv i false, hinv i true⟩
  let φ : BraidGroup N →* Equiv.Perm (Quotient S) := BraidGroup.lift gen
    (fun i j hij => Equiv.ext fun q => Quotient.inductionOn q fun v =>
      Quotient.sound (show Carries _ _ by
        simpa using (carries_of_haveCommonOrder
          (BraidWord.haveCommonOrder_far i j hij true true)).context [] v))
    (fun i j hij => Equiv.ext fun q => Quotient.inductionOn q fun v =>
      Quotient.sound (show Carries _ _ by
        simpa using (carries_of_haveCommonOrder
          (BraidWord.haveCommonOrder_braid i j hij.symm true)).context [] v))
  have heval : ∀ u, φ (BraidGroup.ofWord u) (Quotient.mk S []) = Quotient.mk S u := by
    intro u
    induction u with
    | nil => simp [BraidGroup.ofWord]
    | cons l u ih =>
      obtain ⟨i, b⟩ := l
      cases b <;> simp [φ, gen, pre, ← Equiv.Perm.inv_def] at ih ⊢ <;> rw [ih] <;> rfl
  exact Quotient.exact ((heval v).symm.trans (by rw [h, heval]))

end Canon.SlabTangle

end
