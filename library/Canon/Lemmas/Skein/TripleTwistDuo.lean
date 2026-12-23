/-
The full twist of two strips about an axis off their plane.
-/
import Canon.Lemmas.Skein.TripleTwist

/-!
# The full twist of the pair `far`, `inn` about the axis of the cylinder

In the computation of the full twist of three strands the strips `far` and `inn` cross the
cylinder at the points `3 s` and `4 s i`, and the picture `Skein.TripleTwist.picB` has these two
strips replaced by their turn-backs over the zone `B`.  This file treats the two strips alone:
a framed link which shows in the cylinder the strips `far` and `inn` only
(`Skein.TripleTwist.IsDuoSetting`), and the same link with the cylinder twisted once about its
axis.  The twisted pair is moved rigidly, the centre of the turn sliding from the axis to the
midpoint of the pair and the turn being made over the zone `B`; there the two-strand twist
lemma applies to the pair, tilted into its plane, and gives
`[XT] = A⁸ [X] + (A⁶ - A²) [Xe]`, where `Xe` shows the pair with the turn-backs of `picB`
(`Skein.TripleTwist.IsDuoSetting.exists_mk_duoTwist`).

## Main definitions

* `Skein.TripleTwist.duoPos`, `Skein.TripleTwist.duoPic`: the positions of `far` and `inn`, and
  the pictures of two strips.
* `Skein.TripleTwist.duoCapB`: the picture of the pair with its turn-backs over the zone `B`.
* `Skein.TripleTwist.IsDuoData`, `Skein.TripleTwist.IsDuoSetting`: strip data of two strands
  and the setting of the computation.

## Main statements

* `Skein.TripleTwist.triPic_eq_union_duoPic`, `Skein.TripleTwist.picB_eq_union_duoCapB`: the
  pictures of three strips are the strip `out` together with the pictures of the pair.
* `Skein.TripleTwist.IsDuoSetting.exists_mk_duoTwist`: the relation of the twisted pair.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

/-- The positions of the two strips `far`, `inn`, in this order. -/
def duoPos (s : ℝ) : Fin 2 → ℂ := ![farPos s, innPos s]

/-- The first strip of the pair is `far`. -/
@[simp] theorem duoPos_zero (s : ℝ) : duoPos s 0 = farPos s := rfl

/-- The second strip of the pair is `inn`. -/
@[simp] theorem duoPos_one (s : ℝ) : duoPos s 1 = innPos s := rfl

/-- The pair `far`, `inn` consists of the second and the third strip of the triple. -/
theorem duoPos_eq_pos_succ (s : ℝ) (k : Fin 2) : duoPos s k = pos s k.succ := by
  fin_cases k <;> rfl

/-- The two strips of the pair lie in the disc of radius `4 s`. -/
theorem norm_duoPos_le {s : ℝ} (hs : 0 ≤ s) (k : Fin 2) : ‖duoPos s k‖ ≤ 4 * s := by
  rw [duoPos_eq_pos_succ]
  exact norm_pos_le hs _

/-- The two strips of the pair are `5 s` apart. -/
theorem norm_duoPos_sub {s : ℝ} (hs : 0 ≤ s) {i j : Fin 2} (hij : i ≠ j) :
    ‖duoPos s i - duoPos s j‖ = 5 * s := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact norm_farPos_sub_innPos hs
  · rw [norm_sub_rev]
    exact norm_farPos_sub_innPos hs
  · exact absurd rfl hij

/-- The two strips of the pair are `5 s / 2` away from their midpoint. -/
theorem norm_duoPos_sub_midB {s : ℝ} (hs : 0 ≤ s) (k : Fin 2) :
    ‖duoPos s k - midB s‖ = 5 * s / 2 := by
  fin_cases k
  · exact norm_farPos_sub_midB hs
  · exact norm_innPos_sub_midB hs

/-- The picture of two strips of half-width `w` with the centre lines `q k` and the band angles
`φ k`, over the heights `[-δ, δ]`. -/
def duoPic (w δ : ℝ) (q : Fin 2 → ℝ → ℂ) (φ : Fin 2 → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ k, StripTube.strip (q k) fun y => exp (φ k y * I) * w) ∩ slab (Icc (-δ) δ)

/-- The picture of the pair `far`, `inn` with its turn-backs: the two strips at their static
positions, their bands tilted into the plane of the pair over the zone `B`, replaced in the
tube of the zone `B` by their turn-backs. -/
def duoCapB (s w a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (duoPic w δ (fun k _ => duoPos s k) (fun _ y => -(tilt * bumpB a y)) \ tubeB s a) ∪
    capB s w a

variable {s w δ a : ℝ} {q q' : Fin 2 → ℝ → ℂ} {φ φ' : Fin 2 → ℝ → ℝ}
  {p : EuclideanSpace ℝ (Fin 3)}

/-- A point lies in the picture of two strips when its height lies in `[-δ, δ]` and it lies on one
of the strips. -/
theorem mem_duoPic : p ∈ duoPic w δ q φ ↔
    p 0 ∈ Icc (-δ) δ ∧ ∃ k, p ∈ StripTube.strip (q k) fun y => exp (φ k y * I) * w := by
  simp only [duoPic, mem_inter_iff, mem_iUnion, mem_slab]
  exact and_comm

/-- Two pictures of two strips agree if their centre lines and band vectors agree. -/
theorem duoPic_congr (hq : ∀ k y, q k y = q' k y)
    (hφ : ∀ k y, exp (φ k y * I) = exp (φ' k y * I)) : duoPic w δ q φ = duoPic w δ q' φ' := by
  ext p
  rw [mem_duoPic, mem_duoPic]
  exact and_congr_right fun _ => exists_congr fun k =>
    ⟨mem_strip_of_eq (hq k _) (hφ k _), mem_strip_of_eq (hq k _).symm (hφ k _).symm⟩

/-- The image of a picture of two strips under a twist about the axis. -/
theorem axisTwist_image_duoPic (θ : ℝ → ℝ) (w δ : ℝ) (q : Fin 2 → ℝ → ℂ)
    (φ : Fin 2 → ℝ → ℝ) :
    Surface.axisTwist θ '' duoPic w δ q φ =
      duoPic w δ (fun k y => exp (θ y * I) * q k y) fun k y => θ y + φ k y := by
  rw [duoPic, axisTwist_image_inter_slab, image_iUnion]
  simp only [axisTwist_image_strip, duoPic, exp_add_mul_I, mul_assoc]

/-- The pictures of two strips lie in the cylinder of radius `16 s`. -/
theorem duoPic_subset_cyl (hw : 0 ≤ w) (hws : w ≤ s) (hq : ∀ k y, ‖q k y‖ ≤ 15 * s) :
    duoPic w δ q φ ⊆ cyl (Icc (-δ) δ) (16 * s) := by
  intro p hp
  obtain ⟨hJ, k, hk⟩ := mem_duoPic.1 hp
  refine ⟨hJ, ?_⟩
  have h1 := norm_cx_sub_le_of_mem hw hk
  have h2 : ‖cx p‖ ≤ ‖cx p - q k (p 0)‖ + ‖q k (p 0)‖ := by
    have := norm_add_le (cx p - q k (p 0)) (q k (p 0))
    rwa [sub_add_cancel] at this
  linarith [hq k (p 0)]

/-- A picture of three strips is its first strip together with the picture of the other
two. -/
theorem triPic_eq_union_duoPic (w δ : ℝ) (q : Fin 3 → ℝ → ℂ) (φ : Fin 3 → ℝ → ℝ) :
    triPic w δ q φ =
      (StripTube.strip (q 0) fun y => exp (φ 0 y * I) * w) ∩ slab (Icc (-δ) δ) ∪
        duoPic w δ (fun k => q k.succ) fun k => φ k.succ := by
  ext p
  rw [mem_triPic, mem_union, mem_duoPic]
  constructor
  · rintro ⟨hJ, k, hk⟩
    fin_cases k
    · exact Or.inl ⟨hk, hJ⟩
    · exact Or.inr ⟨hJ, 0, hk⟩
    · exact Or.inr ⟨hJ, 1, hk⟩
  · rintro (⟨hk, hJ⟩ | ⟨hJ, k, hk⟩)
    · exact ⟨hJ, 0, hk⟩
    · exact ⟨hJ, k.succ, hk⟩

/-- The picture with the turn-backs of `far` and `inn` is the strip `out` together with the
picture of the pair with its turn-backs. -/
theorem picB_eq_union_duoCapB (hw : 0 < w) (hws : 8 * w ≤ s) :
    picB s w a δ =
      (StripTube.strip (fun _ => outPos s) fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ) ∪
        duoCapB s w a δ := by
  have h0 : (StripTube.strip (pairPos s 0 0 0)
      fun y => exp (pairAngle a 0 1 0 0 0 y * I) * (w : ℂ)) =
      StripTube.strip (fun _ => outPos s) fun _ => (w : ℂ) := by
    congr 1
    · exact funext fun y => pairPos_zero s 0 y
    · funext y
      simp [pairAngle]
  have h1 : duoPic w δ (fun k => pairPos s 0 0 k.succ) (fun k => pairAngle a 0 1 0 0 k.succ) =
      duoPic w δ (fun k _ => duoPos s k) fun _ y => -(tilt * bumpB a y) := by
    refine duoPic_congr (fun k y => ?_) fun k y => ?_
    · rw [pairPos_zero, duoPos_eq_pos_succ]
    · fin_cases k <;> simp [pairAngle]
  have hd : Disjoint ((StripTube.strip (fun _ => outPos s) fun _ => (w : ℂ)) ∩
      slab (Icc (-δ) δ)) (tubeB s a) := by
    have h2 : (StripTube.strip (fun _ => outPos s) fun _ => (w : ℂ)) =
        StripTube.strip (fun _ => outPos s) fun _ => exp (((0 : ℝ) : ℂ) * I) * (w : ℂ) := by
      congr 1
      funext y
      simp
    rw [h2]
    exact (disjoint_strip_ctube hw.le (φ₀ := fun _ => 0) fun y _ => by
      linarith [le_norm_outPos_sub_midB s]).mono_left inter_subset_left
  rw [picB, triPic_eq_union_duoPic, h0, h1, duoCapB, union_sdiff_distrib, hd.sdiff_eq_left,
    union_assoc]

/-! ### Strip data of two strands -/

/-- Strip data of two strands, centre lines `q` and band angles `φ`, which can be reached from
the static pair `far`, `inn`: they agree with the static pair outside the heights `[-δ, δ]`, the
centre lines stay in the disc of radius `15 s` and at least `s` apart. -/
structure IsDuoData (s δ : ℝ) (q : Fin 2 → ℝ → ℂ) (φ : Fin 2 → ℝ → ℝ) : Prop where
  /-- Outside the heights `[-δ, δ]` the strips are those of the static pair. -/
  ends : ∀ k y, y ∉ Icc (-δ) δ → q k y = duoPos s k ∧ exp (φ k y * I) = 1
  /-- The centre lines stay in the disc of radius `15 s`. -/
  norm_le : ∀ k y, ‖q k y‖ ≤ 15 * s
  /-- The centre lines stay at least `s` apart. -/
  sep : ∀ y, s ≤ ‖q 0 y - q 1 y‖

/-- Strip data of two strands are the data of a strip move of the static pair. -/
theorem IsDuoData.isStripMove (hD : IsDuoData s δ q φ) (hs : 0 < s) (hw : 0 < w)
    (hws : 8 * w ≤ s) :
    IsStripMove (Icc (-δ) δ) (16 * s) (s / 6) (s / 3) (fun k _ => duoPos s k)
      (fun _ _ => (w : ℂ)) q φ where
  pos := by positivity
  lt := by linarith
  width := fun i y _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    linarith
  sep₀ := fun i j hij y _ => by
    rw [norm_duoPos_sub hs.le hij]
    linarith
  inside₀ := fun i y _ => by
    have := norm_duoPos_le hs.le i
    linarith
  ends := fun i y hy => hD.ends i y hy
  inside := fun i y _ => by
    have := hD.norm_le i y
    linarith
  sep := fun i j hij y _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    have h1 := hD.sep y
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show w + w < ‖q 0 y - q 1 y‖
      linarith
    · show w + w < ‖q 1 y - q 0 y‖
      rw [norm_sub_rev]
      linarith
    · exact absurd rfl hij

/-- The static pair with its bands turned by an angle which vanishes outside the heights
`[-δ, δ]`. -/
theorem isDuoData_static (hs : 0 < s) {ψ : ℝ → ℝ} (hψ : ∀ y, y ∉ Icc (-δ) δ → ψ y = 0) :
    IsDuoData s δ (fun k _ => duoPos s k) fun _ => ψ := by
  refine ⟨fun k y hy => ⟨rfl, ?_⟩, fun k y => ?_, fun y => ?_⟩
  · rw [hψ y hy]
    simp
  · linarith [norm_duoPos_le hs.le k]
  · rw [duoPos_zero, duoPos_one, norm_farPos_sub_innPos hs.le]
    linarith

/-- The cut-off function of the zone `B` vanishes outside the heights `[-δ, δ]`. -/
theorem bumpB_of_notMem (ha : 0 < a) (haδ : a < δ) {y : ℝ} (hy : y ∉ Icc (-δ) δ) :
    bumpB a y = 0 := by
  rcases lt_or_ge y (-δ) with h | h
  · exact bumpB_of_le ha (by linarith)
  · exact bumpB_of_ge ha (by linarith [not_le.1 fun h2 => hy ⟨h, h2⟩])

/-- The angle, at the time `u`, of the family which carries the full turn of the pair about the
axis over the heights `[-a, a]` (`u = 0`) to the full turn over the zone `B` (`u = 1`). -/
def duoAngle (a u y : ℝ) : ℝ := (1 - u) * Surface.twistAngle a y + u * angB a y

/-- The centre lines of the pair turned rigidly by the angle `duoAngle` about the point
`u * midB s`, which slides from the axis (`u = 0`) to the midpoint of the pair (`u = 1`). -/
def duoMove (s a u : ℝ) (k : Fin 2) (y : ℝ) : ℂ :=
  turn ((u : ℂ) * midB s) (duoAngle a u y) (duoPos s k)

/-- The angle of the family carrying the full turn of the pair to the zone `B` is smooth in the time
and the height. -/
theorem contDiff_duoAngle (a : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => duoAngle a p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul
    ((Surface.contDiff_twistAngle a).comp contDiff_snd)).add
    (contDiff_fst.mul ((contDiff_angB a).comp contDiff_snd))

/-- The centre lines of the pair in that family are smooth in the time and the height. -/
theorem contDiff_duoMove (s a : ℝ) (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => duoMove s a p.1 k p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * midB s :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => exp ((duoAngle a p.1 p.2 : ℝ) * I) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_duoAngle a)).mul contDiff_const)
  exact h1.add (h2.mul (contDiff_const.sub h1))

/-- The pair turned rigidly about the sliding centre is strip data of two strands, the bands
being tilted into the plane of the pair over the zone `B` in proportion to the time. -/
theorem isDuoData_duoMove (hs : 0 < s) (ha : 0 < a) (haδ : a < δ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDuoData s δ (duoMove s a u) fun _ y => duoAngle a u y - u * (tilt * bumpB a y) := by
  have hexp : ∀ y, y ∉ Icc (-δ) δ → exp (duoAngle a u y * I) = 1 := by
    intro y hy
    rcases lt_or_ge y (-δ) with h | h
    · rw [duoAngle, Surface.twistAngle_of_le ha (by linarith), angB_of_le ha (by linarith)]
      simp
    · have h' : δ < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      rw [duoAngle, Surface.twistAngle_of_ge ha (by linarith), angB_of_ge ha (by linarith),
        show (1 - u) * (2 * Real.pi) + u * (2 * Real.pi) = 2 * Real.pi by ring]
      push_cast
      exact Complex.exp_two_pi_mul_I
  refine ⟨fun k y hy => ⟨turn_of_exp_eq_one (hexp y hy) _ _, ?_⟩, fun k y => ?_, fun y => ?_⟩
  · rw [bumpB_of_notMem ha haδ hy, mul_zero, mul_zero, sub_zero]
    exact hexp y hy
  · have h1 := norm_turn_le_add ((u : ℂ) * midB s) (duoAngle a u y) (duoPos s k)
    have h2 : ‖(u : ℂ) * midB s‖ ≤ 5 * s / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1, norm_midB hs.le]
      nlinarith [hu.2]
    have h3 := norm_sub_le (duoPos s k) ((u : ℂ) * midB s)
    have h4 := norm_duoPos_le hs.le k
    show ‖turn ((u : ℂ) * midB s) (duoAngle a u y) (duoPos s k)‖ ≤ 15 * s
    linarith
  · show s ≤ ‖turn ((u : ℂ) * midB s) (duoAngle a u y) (duoPos s 0) -
      turn ((u : ℂ) * midB s) (duoAngle a u y) (duoPos s 1)‖
    rw [norm_turn_sub_turn, duoPos_zero, duoPos_one, norm_farPos_sub_innPos hs.le]
    linarith

/-! ### Pictures of two strips and round tubes -/

/-- The part of a picture of two strips in a round tube over the heights `J'` which contains
both strips. -/
theorem duoPic_inter_ctube {J' : Set ℝ} (hJ : J' ⊆ Icc (-δ) δ) {m : ℂ} {ρ : ℝ} (hw : 0 ≤ w)
    {Q₀ D₀ Q₁ D₁ : ℝ → ℂ} (h0 : ∀ y ∈ J', q 0 y = Q₀ y ∧ exp (φ 0 y * I) * w = D₀ y)
    (h1 : ∀ y ∈ J', q 1 y = Q₁ y ∧ exp (φ 1 y * I) * w = D₁ y)
    (hin : ∀ k, ∀ y ∈ J', ‖q k y - m‖ + w ≤ ρ) :
    duoPic w δ q φ ∩ ctube J' m ρ = (StripTube.strip Q₀ D₀ ∪ StripTube.strip Q₁ D₁) ∩ slab J' := by
  ext p
  constructor
  · rintro ⟨hp, hpT⟩
    have hJp : p 0 ∈ J' := hpT.1
    obtain ⟨-, k, hk⟩ := mem_duoPic.1 hp
    refine ⟨?_, hJp⟩
    fin_cases k
    · obtain ⟨t, ht, htp⟩ := hk
      have htp' : cx p = q 0 (p 0) + t * (exp (φ 0 (p 0) * I) * w) := htp
      exact Or.inl ⟨t, ht, by rw [htp', (h0 _ hJp).1, (h0 _ hJp).2]⟩
    · obtain ⟨t, ht, htp⟩ := hk
      have htp' : cx p = q 1 (p 0) + t * (exp (φ 1 (p 0) * I) * w) := htp
      exact Or.inr ⟨t, ht, by rw [htp', (h1 _ hJp).1, (h1 _ hJp).2]⟩
  · rintro ⟨hp | ⟨t, ht, htp⟩, hJp⟩
    · obtain ⟨t, ht, htp⟩ := hp
      have hk : p ∈ StripTube.strip (q 0) fun y => exp (φ 0 y * I) * w :=
        ⟨t, ht, by beta_reduce; rw [htp, (h0 _ hJp).1, (h0 _ hJp).2]⟩
      exact ⟨mem_duoPic.2 ⟨hJ hJp, 0, hk⟩,
        strip_inter_slab_subset_ctube hw (hin 0) ⟨hk, hJp⟩⟩
    · have hk : p ∈ StripTube.strip (q 1) fun y => exp (φ 1 y * I) * w :=
        ⟨t, ht, by beta_reduce; rw [htp, (h1 _ hJp).1, (h1 _ hJp).2]⟩
      exact ⟨mem_duoPic.2 ⟨hJ hJp, 1, hk⟩,
        strip_inter_slab_subset_ctube hw (hin 1) ⟨hk, hJp⟩⟩

/-- Two pictures of two strips agree outside a round tube over the heights `J'` which contains
the strips of both pictures, if the pictures have the same strips over the other heights. -/
theorem duoPic_sdiff_ctube_congr {J' : Set ℝ} {m : ℂ} {ρ : ℝ} (hw : 0 ≤ w)
    (hin : ∀ k, ∀ y ∈ J', ‖q k y - m‖ + w ≤ ρ) (hin' : ∀ k, ∀ y ∈ J', ‖q' k y - m‖ + w ≤ ρ)
    (hout : ∀ k y, y ∉ J' → q k y = q' k y ∧ exp (φ k y * I) = exp (φ' k y * I)) :
    duoPic w δ q φ \ ctube J' m ρ = duoPic w δ q' φ' \ ctube J' m ρ := by
  have key : ∀ (q₂ q₃ : Fin 2 → ℝ → ℂ) (φ₂ φ₃ : Fin 2 → ℝ → ℝ),
      (∀ k, ∀ y ∈ J', ‖q₂ k y - m‖ + w ≤ ρ) →
      (∀ k y, y ∉ J' → q₂ k y = q₃ k y ∧ exp (φ₂ k y * I) = exp (φ₃ k y * I)) →
      duoPic w δ q₂ φ₂ \ ctube J' m ρ ⊆ duoPic w δ q₃ φ₃ \ ctube J' m ρ := by
    rintro q₂ q₃ φ₂ φ₃ h2 h23 p ⟨hp, hpT⟩
    obtain ⟨hJ, k, hk⟩ := mem_duoPic.1 hp
    have hJ' : p 0 ∉ J' := fun hJ' =>
      hpT (strip_inter_slab_subset_ctube hw (h2 k) ⟨hk, hJ'⟩)
    exact ⟨mem_duoPic.2 ⟨hJ, k, mem_strip_of_eq (h23 k _ hJ').1 (h23 k _ hJ').2 hk⟩, hpT⟩
  exact Subset.antisymm (key _ _ _ _ hin hout)
    (key _ _ _ _ hin' fun k y hy => ⟨(hout k y hy).1.symm, (hout k y hy).2.symm⟩)

/-! ### The setting -/

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {O : Set U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}

/-- The setting of the full twist of the pair `far`, `inn`: a chart `c` of the open subset `U`
of `ℝ³`, of positive Jacobian determinant, whose domain contains the cylinder of radius `16 s`
over the heights `[-δ, δ]`, and bands `b` which show in this cylinder the static pair of strips
of half-width `w ≤ s / 8`, each strip being a window of a band. -/
structure IsDuoSetting (c : EuclideanSpace ℝ (Fin 3) → U) (c' : U → EuclideanSpace ℝ (Fin 3))
    (Z : Set (EuclideanSpace ℝ (Fin 3))) (O : Set U) (b : Fin n → ℝ × ℝ → U) (s w δ : ℝ) :
    Prop where
  /-- The chart. -/
  chart : IsChartOn (𝓡 3) c c' Z
  /-- The chart has positive Jacobian determinant. -/
  det_pos : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
    fderiv ℝ (fun q => (c q : EuclideanSpace ℝ (Fin 3))) p (EuclideanSpace.single j (1 : ℝ))
  /-- The cylinder lies in the domain of the chart. -/
  subset : cyl (Icc (-δ) δ) (16 * s) ⊆ Z
  /-- The outside part of the links is outside the image of the cylinder. -/
  disjoint : Disjoint O (c '' cyl (Icc (-δ) δ) (16 * s))
  /-- The scale is positive. -/
  s_pos : 0 < s
  /-- The half-width of the strips is positive. -/
  w_pos : 0 < w
  /-- The strips are thin. -/
  w_le : 8 * w ≤ s
  /-- The cylinder has positive length. -/
  δ_pos : 0 < δ
  /-- The bands show the static pair. -/
  isPicture : IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O b
    (duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0)
  /-- The strips of the static pair are windows of the bands. -/
  window : ∀ k, HasWindow c b (-δ) δ (fun _ => duoPos s k) fun _ => (w : ℂ)

namespace IsDuoSetting

/-- The static pair as the union of its two strips. -/
theorem duoPic_static_eq (s w δ : ℝ) : duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) =
    (⋃ i, StripTube.strip ((fun (k : Fin 2) (_ : ℝ) => duoPos s k) i)
      ((fun (_ : Fin 2) (_ : ℝ) => (w : ℂ)) i)) ∩ slab (Icc (-δ) δ) := by
  simp [duoPic]

/-- **The framed links of strip data.**  The bands of the setting, moved by the strip move of
smooth strip data of two strands, show the picture of the data, and the strips are windows of
the moved bands. -/
theorem isPicture_move (hS : IsDuoSetting c c' Z O b s w δ) (hD : IsDuoData s δ q φ)
    (hq : ∀ k, ContDiff ℝ ∞ (q k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) :
    IsPicture (𝓡 3) c (cyl (Icc (-δ) δ) (16 * s)) O
        (fun i p => chartMap c c' Z
          (stripMap (s / 6) (s / 3) (fun k _ => duoPos s k) q φ) (b i p)) (duoPic w δ q φ) ∧
      ∀ k, HasWindow c (fun i p => chartMap c c' Z
          (stripMap (s / 6) (s / 3) (fun k _ => duoPos s k) q φ) (b i p)) (-δ) δ (q k)
        fun y => exp (φ k y * I) * w := by
  have hm := hD.isStripMove hS.s_pos hS.w_pos hS.w_le
  have hsub := hS.isPicture.subset
  have h1 := hS.isPicture.move hS.chart hS.subset hS.disjoint hm subset_rfl
    (fun _ => contDiff_const) hq hφ (Y := ∅)
    (by rw [empty_union, inter_eq_left.2 hsub, duoPic_static_eq])
    (fun p hp => absurd hp (notMem_empty p)) (fun p hp => absurd hp (notMem_empty p))
  refine ⟨h1.congr ?_, fun k => ?_⟩
  · rw [Set.sdiff_eq_empty.2 hsub, empty_union, empty_union]
    rfl
  · exact HasWindow.move hS.chart hm hS.subset (by linarith [hS.δ_pos]) subset_rfl (hS.window k)

/-- **The isotopy of a family of strip data.**  The framed links of the two ends of a smooth
family of strip data of two strands have the same class in the skein module. -/
theorem mk_eq_of_family (hS : IsDuoSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) {q : ℝ → Fin 2 → ℝ → ℂ} {φ : ℝ → Fin 2 → ℝ → ℝ}
    (hq : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 k p.2)
    (hφ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 k p.2)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, IsDuoData s δ (q u) (φ u)) {L₀ L₁ : FramedLink (𝓡 3) U}
    (h0 : (L₀ : Set U) = O ∪ c '' duoPic w δ (q 0) (φ 0))
    (h1 : (L₁ : Set U) = O ∪ c '' duoPic w δ (q 1) (φ 1)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₀ =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₁ := by
  have hsub := hS.isPicture.subset
  have hset : ∀ u : ℝ, duoPic w δ (q u) (φ u) =
      (duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) \ cyl (Icc (-δ) δ) (16 * s)) ∪
        (∅ ∪ (⋃ i, IsStripMove.moved (fun _ _ => (w : ℂ)) (q u) (φ u) i) ∩
          slab (Icc (-δ) δ)) := by
    intro u
    rw [Set.sdiff_eq_empty.2 hsub, empty_union, empty_union]
    rfl
  refine SkeinModule.mk_eq_of_isotopic _ R A (IsPicture.bandIsotopic_move hS.isPicture hS.chart
    hS.subset hS.disjoint subset_rfl (fun _ => contDiff_const) hq hφ
    (fun u hu => (hD u hu).isStripMove hS.s_pos hS.w_pos hS.w_le) (Y := ∅)
    (by rw [empty_union, inter_eq_left.2 hsub, duoPic_static_eq])
    (fun p hp => absurd hp (notMem_empty p))
    (fun u _ p hp => absurd hp (notMem_empty p)) ?_ ?_).isotopic
  · rw [h0, hset 0]
  · rw [h1, hset 1]

/-- **The full twist of the pair `far`, `inn` about the axis.**  In the setting of two strips
`far`, `inn` in a cylinder of a chart, let the framed link `X` show the static pair and `XT`
the static pair turned rigidly about the axis of the cylinder by the angle of a full twist.
Then there is a framed link `Xe` which shows the pair with its turn-backs over the zone `B`
(`Skein.TripleTwist.duoCapB`), and `[XT] = A⁸ [X] + (A⁶ - A²) [Xe]`. -/
theorem exists_mk_duoTwist (hS : IsDuoSetting c c' Z O b s w δ) (R : Type*) [CommRing R]
    (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1)) (ha : 0 < a)
    (haδ : a < δ) (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) {X XT : FramedLink (𝓡 3) U}
    (hX : (X : Set U) = O ∪ c '' duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0)
    (hXT : (XT : Set U) = O ∪ c '' (Surface.axisTwist (Surface.twistAngle a) ''
      duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0)) :
    ∃ Xe : FramedLink (𝓡 3) U, (Xe : Set U) = O ∪ c '' duoCapB s w a δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A XT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A X +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Xe := by
  have hs := hS.s_pos
  have hw := hS.w_pos
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbump : ContDiff ℝ ∞ fun y => -(tilt * bumpB a y) :=
    (contDiff_const.mul (contDiff_bumpB a)).neg
  -- the pair with its bands tilted into its plane over the zone `B`
  have hDt : IsDuoData s δ (fun k _ => duoPos s k) fun _ y => -(tilt * bumpB a y) :=
    isDuoData_static hs fun y hy => by rw [bumpB_of_notMem ha haδ hy, mul_zero, neg_zero]
  obtain ⟨hpic, hwin⟩ := hS.isPicture_move hDt (fun _ => contDiff_const) fun _ => hbump
  obtain ⟨X', hX'⟩ := hpic.exists_framedLink
  have hXX' : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A X =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A X' := by
    refine hS.mk_eq_of_family R A (q := fun _ k _ => duoPos s k)
      (φ := fun u _ y => -(u * (tilt * bumpB a y))) (fun _ => contDiff_const)
      (fun _ => (contDiff_fst.mul
        (contDiff_const.mul ((contDiff_bumpB a).comp contDiff_snd))).neg)
      (fun u _ => isDuoData_static hs fun y hy => by
        rw [bumpB_of_notMem ha haδ hy, mul_zero, mul_zero, neg_zero]) ?_ ?_
    · rw [hX]
      congr 2
      exact duoPic_congr (fun _ _ => rfl) fun k y => by simp
    · rw [hX']
      congr 2
      exact duoPic_congr (fun _ _ => rfl) fun k y => by rw [one_mul]
  -- the pair turned about its midpoint over the zone `B`
  have hD1 := isDuoData_duoMove hs ha haδ (δ := δ) h11
  obtain ⟨hpicT, -⟩ := hS.isPicture_move hD1
    (fun k => contDiff_of_prod (f := fun u y => duoMove s a u k y) (contDiff_duoMove s a k) 1)
    fun _ => (contDiff_of_prod (contDiff_duoAngle a) 1).sub
      (contDiff_const.mul (contDiff_const.mul (contDiff_bumpB a)))
  obtain ⟨XB, hXB⟩ := hpicT.exists_framedLink
  have hXTB : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A XT =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A XB := by
    refine hS.mk_eq_of_family R A (q := fun u => duoMove s a u)
      (φ := fun u _ y => duoAngle a u y - u * (tilt * bumpB a y)) (contDiff_duoMove s a)
      (fun _ => (contDiff_duoAngle a).sub (contDiff_fst.mul
        (contDiff_const.mul ((contDiff_bumpB a).comp contDiff_snd))))
      (fun u hu => isDuoData_duoMove hs ha haδ hu) ?_ hXB
    rw [hXT, axisTwist_image_duoPic]
    congr 2
    exact duoPic_congr (fun k y => by simp [duoMove, duoAngle, turn]) fun k y => by
      simp [duoAngle]
  -- the two strips in the tube of the zone `B`
  have hmem : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), a / 8 ≤ y ∧ y ≤ 7 * a / 8 :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbB : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8), bumpB a y = 1 := fun y hy =>
    bumpB_of_mem ha (hmem y hy).1 (hmem y hy).2
  have hJ' : Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8) ⊆ Icc (-δ) δ :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hε1 : exp (((-(tilt * 1) : ℝ) : ℂ) * I) = exp (-(tilt : ℂ) * I) := by
    congr 1
    push_cast
    ring
  have hmove : ∀ k y, duoMove s a 1 k y = turn (midB s) (angB a y) (duoPos s k) := by
    intro k y
    simp [duoMove, duoAngle]
  have hband : ∀ y ∈ Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8),
      exp ((duoAngle a 1 y - 1 * (tilt * bumpB a y) : ℝ) * I) * (w : ℂ) =
        exp (-(tilt : ℂ) * I) *
          (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * (w : ℂ)) := by
    intro y hy
    have h1 : duoAngle a 1 y - 1 * (tilt * bumpB a y) = -(tilt * 1) + angB a y := by
      rw [duoAngle, hbB y hy]
      ring
    rw [h1, exp_add_mul_I, hε1, mul_assoc]
    rfl
  have hP : duoPic w δ (fun k _ => duoPos s k) (fun _ y => -(tilt * bumpB a y)) ∩
      ctube (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) (midB s) (7 * s / 2) =
      (StripTube.strip (fun _ => midB s + exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ))
          (fun _ => exp (-(tilt : ℂ) * I) * (w : ℂ)) ∪
        StripTube.strip (fun _ => midB s - exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ))
          fun _ => exp (-(tilt : ℂ) * I) * (w : ℂ)) ∩
        slab (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) :=
    duoPic_inter_ctube hJ' hw.le
      (fun y hy => ⟨(midB_add s).symm, by rw [hbB y hy, hε1]⟩)
      (fun y hy => ⟨(midB_sub s).symm, by rw [hbB y hy, hε1]⟩)
      fun k y _ => by
        rw [norm_duoPos_sub_midB hs.le]
        linarith
  have hPT : duoPic w δ (duoMove s a 1) (fun _ y => duoAngle a 1 y - 1 * (tilt * bumpB a y)) ∩
      ctube (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) (midB s) (7 * s / 2) =
      (StripTube.strip (fun y => midB s + exp (-(tilt : ℂ) * I) *
            (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * ((5 * s / 2 : ℝ) : ℂ)))
          (fun y => exp (-(tilt : ℂ) * I) *
            (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * (w : ℂ))) ∪
        StripTube.strip (fun y => midB s - exp (-(tilt : ℂ) * I) *
            (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * ((5 * s / 2 : ℝ) : ℂ)))
          fun y => exp (-(tilt : ℂ) * I) *
            (exp (Surface.twistAngle (a / 8) (y - a / 2) * I) * (w : ℂ))) ∩
        slab (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) :=
    duoPic_inter_ctube hJ' hw.le
      (fun y hy => ⟨(hmove 0 y).trans (turn_midB_farPos s _), hband y hy⟩)
      (fun y hy => ⟨(hmove 1 y).trans (turn_midB_innPos s _), hband y hy⟩)
      fun k y _ => by
        rw [hmove, norm_turn_sub, norm_duoPos_sub_midB hs.le]
        linarith
  have hout : duoPic w δ (fun k _ => duoPos s k) (fun _ y => -(tilt * bumpB a y)) \
      ctube (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) (midB s) (7 * s / 2) =
      duoPic w δ (duoMove s a 1) (fun _ y => duoAngle a 1 y - 1 * (tilt * bumpB a y)) \
        ctube (Icc (a / 2 - 3 * a / 8) (a / 2 + 3 * a / 8)) (midB s) (7 * s / 2) :=
    duoPic_sdiff_ctube_congr hw.le
      (fun k y _ => by
        rw [norm_duoPos_sub_midB hs.le]
        linarith)
      (fun k y _ => by
        rw [hmove, norm_turn_sub, norm_duoPos_sub_midB hs.le]
        linarith)
      fun k y hy => by
        have h1 : exp (angB a y * I) = 1 :=
          exp_angB_of_notMem ha fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
        have h2 : duoAngle a 1 y - 1 * (tilt * bumpB a y) =
            angB a y + -(tilt * bumpB a y) := by
          rw [duoAngle]
          ring
        refine ⟨?_, ?_⟩
        · rw [hmove, turn_of_exp_eq_one h1]
        · rw [h2, exp_add_mul_I, h1, one_mul]
  -- the windows of the tilted pair over the zone `B`
  have hwin₁ := ((hwin 0).mono (y₀' := a / 2 - 3 * a / 8) (y₁' := a / 2 + 3 * a / 8)
    (by linarith) (by linarith) (by linarith)).congr
    (q' := fun _ => midB s + exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ))
    (d' := fun _ => exp (-(tilt : ℂ) * I) * (w : ℂ)) (by linarith)
    (fun y _ => (midB_add s).symm) fun y hy => by rw [hbB y hy, hε1]
  have hwin₂ := ((hwin 1).mono (y₀' := a / 2 - 3 * a / 8) (y₁' := a / 2 + 3 * a / 8)
    (by linarith) (by linarith) (by linarith)).congr
    (q' := fun _ => midB s - exp (-(tilt : ℂ) * I) * ((5 * s / 2 : ℝ) : ℂ))
    (d' := fun _ => exp (-(tilt : ℂ) * I) * (w : ℂ)) (by linarith)
    (fun y _ => (midB_sub s).symm) fun y hy => by rw [hbB y hy, hε1]
  -- the two-strand twist lemma
  obtain ⟨n', b', hpic', -, -, hrel⟩ := IsPicture.exists_twistedPair R A hA₁ hA₂ hS.chart
    hS.det_pos hS.subset hS.disjoint hpic hX' hXB
    (duoPic_subset_cyl hw.le (by linarith) hD1.norm_le) (y₀ := a / 2) (z₀ := midB s)
    (ε := exp (-(tilt : ℂ) * I)) norm_exp_neg_tilt (h := 5 * s / 2) (w := w) (a := a / 8)
    (μ := 2 * w) (δ := 3 * a / 8) (ρ := 7 * s / 2) hw (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
    (ctube_subset_cyl hJ' (by rw [norm_midB hs.le]; linarith)) hwin₁ hwin₂ hP hPT hout
  have e1 : a / 2 - 3 * a / 8 = a / 8 := by ring
  have e2 : a / 2 + 3 * a / 8 = 7 * a / 8 := by ring
  rw [e1, e2] at hpic' hrel
  obtain ⟨Xe, hXe⟩ := hpic'.exists_framedLink
  refine ⟨Xe, hXe, ?_⟩
  rw [hXTB, hXX']
  exact hrel Xe hXe

end IsDuoSetting

end Skein.TripleTwist
