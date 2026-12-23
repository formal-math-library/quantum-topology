/-
Half turns of neighbouring punctures.
-/
import Canon.Lemmas.Surface.PlanarMatching.ArtinAction
import Canon.Lemmas.Surface.PlanarMatching.Punctures
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half turns of neighbouring punctures
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace PlanarMatching.Rotation

/-- The phase of a rotation by `t` turns times the profile `β` of the squared distance. -/
def phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * β (Complex.normSq w) : ℝ) : ℂ) * I)

/-- A phase has squared absolute value one. -/
theorem normSq_phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : Complex.normSq (phase β t w) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The phase of opposite time cancels. -/
theorem phase_neg_mul (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : phase β (-t) w * phase β t w = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The phase at a point times a phase is unchanged. -/
theorem phase_mul_phase (β : ℝ → ℝ) (s t : ℝ) (w : ℂ) :
    phase β s (w * phase β t w) = phase β s w := by
  rw [phase, Complex.normSq_mul, normSq_phase, mul_one]
  rfl

/-- The phase is smooth in time and space together. -/
theorem contDiff_phase {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => phase β p.1 p.2 := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => β (Complex.normSq p.2) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hβ.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_fst).mul hn)).mul contDiff_const)

/-- The rotation about `c` by `t` turns times the profile `β`. -/
def rotation (c : ℂ) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := c + (z - c) * phase β t (z - c)
  invFun z := c + (z - c) * phase β (-t) (z - c)
  left_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, mul_comm (phase β t (z - c)),
      phase_neg_mul, mul_one, add_sub_cancel]
  right_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, phase_neg_mul, mul_one,
      add_sub_cancel]
  continuous_toFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))
  continuous_invFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))

variable {c : ℂ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)

/-- A rotation fixes the points where the profile vanishes. -/
theorem rotation_apply_eq_self {t : ℝ} {z : ℂ} (h : z = c ∨ β (Complex.normSq (z - c)) = 0) :
    rotation c β hβ t z = z := by
  show c + (z - c) * phase β t (z - c) = z
  rcases h with rfl | h <;> simp [phase, *]

/-- The rotations are smooth in time and space together. -/
theorem contDiff_rotation : ContDiff ℝ ∞ fun p : ℝ × ℂ => rotation c β hβ p.1 p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))

/-- The inverse rotations are smooth in time and space together. -/
theorem contDiff_rotation_symm :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (rotation c β hβ p.1).symm p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.neg.prodMk (contDiff_snd.sub contDiff_const))))


variable {o}

variable (o)

end PlanarMatching.Rotation

end

noncomputable section

open Set
open scoped unitInterval ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching.AxisPunctures

variable {n : ℕ}

/-- The straight path between two points whose segment misses the punctures. -/
def segPath (a b : complement n)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a.1 b.1 t ∈ complement n) : Path a b where
  toFun t := ⟨AffineMap.lineMap a.1 b.1 (t : ℝ), h t t.2⟩
  continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  target' := Subtype.ext (AffineMap.lineMap_apply_one _ _)

/-- The real part along a segment. -/
theorem segPath_re {a b : complement n} {h} (t : I) :
    (segPath a b h t).1.re = (1 - (t : ℝ)) * a.1.re + t * b.1.re := by
  simp [segPath, AffineMap.lineMap_apply_module]

/-- The imaginary part along a segment. -/
theorem segPath_im {a b : complement n} {h} (t : I) :
    (segPath a b h t).1.im = (1 - (t : ℝ)) * a.1.im + t * b.1.im := by
  simp [segPath, AffineMap.lineMap_apply_module]

/-- The base point lies one below the axis. -/
theorem base_im : (base n).1.im = -1 := by simp [base]

/-- A segment at a level off the axis or on a vertical line through a gap misses the punctures. -/
theorem segment_mem {a b : complement n}
    (h : (∃ y : ℝ, y ≠ 0 ∧ a.1.im = y ∧ b.1.im = y) ∨
      ∃ j : ℕ, a.1.re = (gap n j).1.re ∧ b.1.re = (gap n j).1.re)
    (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : AffineMap.lineMap a.1 b.1 t ∈ complement n := by
  rcases h with ⟨y, hy, ha, hb⟩ | ⟨j, ha, hb⟩
  · refine mem_complement_of_im_ne_zero ?_
    simpa [AffineMap.lineMap_apply_module, ha, hb, ← add_mul] using hy
  · intro k hk
    refine (gap n j).2 k (Complex.ext ?_ ?_)
    · rw [← hk]
      simp [AffineMap.lineMap_apply_module, ha, hb]
      ring
    · rw [gap]; simp

/-- A segment between points of one gap of the axis misses the punctures. -/
theorem segment_mem_gap {a b : complement n} {j : ℕ} (ha : a.1.re ∈ Ioo ((j : ℝ) - 1) j)
    (hb : b.1.re ∈ Ioo ((j : ℝ) - 1) j) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap a.1 b.1 t).re ∈ Ioo ((j : ℝ) - 1) j ∧
      AffineMap.lineMap a.1 b.1 t ∈ complement n := by
  have h : (AffineMap.lineMap a.1 b.1 t).re ∈ Ioo ((j : ℝ) - 1) j := by
    have e : (AffineMap.lineMap a.1 b.1 t).re = (1 - t) * a.1.re + t * b.1.re := by
      simp [AffineMap.lineMap_apply_module]
    rw [e]
    exact (convex_Ioo _ _) ha hb (by linarith [ht.2]) ht.1 (by ring)
  refine ⟨h, fun k hk => ?_⟩
  rw [hk, Complex.natCast_re] at h
  have h1 : ((j : ℝ)) < ((k : ℕ) + 1 : ℕ) := by push_cast; linarith [h.1]
  have h2 : (k : ℕ) < j := by exact_mod_cast h.2
  have := Nat.cast_lt.1 h1
  omega

variable (n)

/-- The point below the gap `j`. -/
def low (j : ℕ) : complement n :=
  ⟨⟨(j : ℝ) - 1 / 2, -1⟩, mem_complement_of_im_ne_zero (by simp)⟩

/-- The point above the gap `j`. -/
def high (j : ℕ) : complement n :=
  ⟨⟨(j : ℝ) - 1 / 2, 1⟩, mem_complement_of_im_ne_zero (by simp)⟩

/-- The low points lie one below the axis. -/
theorem low_im (j : ℕ) : (low n j).1.im = -1 := rfl

/-- The high points lie one above the axis. -/
theorem high_im (j : ℕ) : (high n j).1.im = 1 := rfl

/-- A path from the base point to a gap, along the level `-1` and up. -/
def belowPath (j : ℕ) : Path (base n) (gap n j) :=
  (segPath (base n) (low n j) (segment_mem (.inl ⟨-1, by norm_num, base_im, low_im n _⟩))).trans
    (segPath (low n j) (gap n j) (segment_mem (.inr ⟨j, (gap_re j).symm, rfl⟩)))

/-- A path between two gaps, up, along the level `1` and down. -/
def abovePath (i j : ℕ) : Path (gap n i) (gap n j) :=
  ((segPath (gap n i) (high n i) (segment_mem (.inr ⟨i, rfl, (gap_re i).symm⟩))).trans
    (segPath (high n i) (high n j) (segment_mem (.inl ⟨1, one_ne_zero, high_im n _,
      high_im n _⟩)))).trans
    (segPath (high n j) (gap n j) (segment_mem (.inr ⟨j, (gap_re j).symm, rfl⟩)))

variable {n}

/-- The chosen path below the axis represents the class below. -/
theorem mk_belowPath (j : ℕ) : mk (belowPath n j) = below n j := by
  refine mk_eq_below _ fun t => mem_slit_of_im (by norm_num) ?_
  rw [belowPath, Path.trans_apply]
  split_ifs with h <;> rw [segPath_im]
  · simp [base, low]
  · simp only [low, gap, Complex.ofReal_im]
    linarith [unitInterval.le_one (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 h).le, t.2.2⟩⟩ : I)]

/-- The chosen path above the axis represents the class above. -/
theorem mk_abovePath (i j : ℕ) : mk (abovePath n i j) = above n i j := by
  refine mk_eq_above _ fun t => mem_slit_of_im one_ne_zero ?_
  rw [abovePath, Path.trans_apply]
  split_ifs with h
  · rw [Path.trans_apply]
    split_ifs with h' <;> rw [segPath_im] <;> simp only [gap, high, Complex.ofReal_im]
    · have : 0 ≤ 2 * (2 * (t : ℝ)) := by linarith [t.2.1]
      simpa using this
    · simp
  · rw [segPath_im]
    simp only [gap, high, Complex.ofReal_im]
    linarith [unitInterval.le_one (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 h).le, t.2.2⟩⟩ : I)]

/-- The points of the representative paths: on a level `±1` or over a half-integer. -/
def IsTrack (j l : ℕ) (z : ℂ) : Prop :=
  z.im = 1 ∨ z.im = -1 ∨ z.re = (j : ℝ) - 1 / 2 ∨ z.re = (l : ℝ) - 1 / 2

/-- The path below the axis runs in the track of its gap. -/
theorem isTrack_belowPath (j : ℕ) (t : I) : IsTrack j j (belowPath n j t).1 := by
  rw [belowPath, Path.trans_apply]
  split_ifs
  · refine .inr (.inl ?_)
    rw [segPath_im]; simp [base, low]; ring
  · refine .inr (.inr (.inl ?_))
    rw [segPath_re, gap_re]; simp [low]; ring

/-- The path above the axis runs in the tracks of its two gaps and between them. -/
theorem isTrack_abovePath (i j : ℕ) (t : I) : IsTrack i j (abovePath n i j t).1 := by
  rw [abovePath, Path.trans_apply]
  split_ifs
  · rw [Path.trans_apply]
    split_ifs
    · refine .inr (.inr (.inl ?_))
      rw [segPath_re, gap_re]; simp [high]; ring
    · refine .inl ?_
      rw [segPath_im]; simp [high]
  · refine .inr (.inr (.inr ?_))
    rw [segPath_re, gap_re]; simp [high]; ring

/-- The image of a path class between fixed points. -/
def push (f : C(complement n, complement n)) {a b : complement n} (ha : f a = a) (hb : f b = b)
    (q : Quotient a b) : Quotient a b :=
  (q.map f).cast ha.symm hb.symm

/-- Pushing forward respects composition of paths. -/
theorem push_trans (f : C(complement n, complement n)) {a b c : complement n} (ha : f a = a)
    (hb : f b = b) (hc : f c = c) (q : Quotient a b) (r : Quotient b c) :
    push f ha hc (q.trans r) = (push f ha hb q).trans (push f hb hc r) := by
  induction q, r using Path.Homotopic.Quotient.ind₂ with | _ p p' => ?_
  simp only [push, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg mk (Path.ext (funext fun t => by
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl))

/-- Pushing forward respects reversal of paths. -/
theorem push_symm (f : C(complement n, complement n)) {a b : complement n} (ha : f a = a)
    (hb : f b = b) (q : Quotient a b) : push f hb ha q.symm = (push f ha hb q).symm := by
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [push, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg mk (Path.ext (funext fun _ => rfl))

/-- Pushing forward the class of a path. -/
theorem push_mk (f : C(complement n, complement n)) {a b : complement n} (ha : f a = a)
    (hb : f b = b) (p p' : Path a b) (h : ∀ t, f (p t) = p' t) :
    push f ha hb (mk p) = mk p' := by
  simp only [push, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg mk (Path.ext (funext h))

/-- A map fixing the path below an end keeps its class. -/
theorem push_below_of_fixed (f : C(complement n, complement n)) {j : ℕ}
    (hb : f (base n) = base n) (hg : f (gap n j) = gap n j)
    (h : ∀ z : complement n, IsTrack j j z.1 → f z = z) :
    push f hb hg (below n j) = below n j := by
  rw [← mk_belowPath]
  exact push_mk f _ _ _ _ fun t => h _ (isTrack_belowPath j t)

/-- A map fixing the path above between two gaps keeps its class. -/
theorem push_above_of_fixed (f : C(complement n, complement n)) {i j : ℕ}
    (hi : f (gap n i) = gap n i) (hj : f (gap n j) = gap n j)
    (h : ∀ z : complement n, IsTrack i j z.1 → f z = z) :
    push f hi hj (above n i j) = above n i j := by
  rw [← mk_abovePath]
  exact push_mk f _ _ _ _ fun t => h _ (isTrack_abovePath i j t)

/-- The action on the fundamental group of a map that fixes the base point. -/
def pushHom (f : C(complement n, complement n)) (hb : f (base n) = base n) :
    FundamentalGroup (complement n) (base n) →* FundamentalGroup (complement n) (base n) :=
  FundamentalGroup.mapOfEq f hb

/-- The image of a span, by the images of its three parts. -/
theorem pushHom_span (f : C(complement n, complement n)) (hb : f (base n) = base n) {i j : ℕ}
    (hi : f (gap n i) = gap n i) (hj : f (gap n j) = gap n j) :
    pushHom f hb (span n i j) = FundamentalGroup.fromPath
      (((push f hb hi (below n i)).trans (push f hi hj (above n i j))).trans
        (push f hb hj (below n j)).symm) := by
  rw [pushHom, FundamentalGroup.mapOfEq_apply]
  show push f hb hb (((below n i).trans (above n i j)).trans (below n j).symm) = _
  rw [push_trans f hb hj hb, push_trans f hb hi hj, push_symm]

/-- A map that fixes everything at distance at least `1 / 4` from the punctures acts trivially. -/
theorem pushHom_of_fixed (f : C(complement n, complement n))
    (h : ∀ z : complement n, (∀ k : Fin n, 1 / 4 ≤ ‖z.1 - (k : ℕ)‖) → f z = z)
    (hb : f (base n) = base n) : pushHom f hb = MonoidHom.id _ := by
  have htrack : ∀ i j, ∀ z : complement n, IsTrack i j z.1 → f z = z := fun i j z hz =>
    h z fun k => by
      have key : ∀ m : ℕ, z.1.re = (m : ℝ) - 1 / 2 → 1 / 4 ≤ ‖z.1 - (k : ℕ)‖ := fun m hm => by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, Complex.natCast_re, hm]
        rcases le_or_gt m (k : ℕ) with hle | hle
        · have : (m : ℝ) ≤ (k : ℕ) := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hle
          rw [abs_of_nonneg (by linarith)]; linarith
      rcases hz with hz | hz | hz | hz
      · exact le_trans (by simp [hz]; norm_num) (Complex.abs_im_le_norm _)
      · exact le_trans (by simp [hz]; norm_num) (Complex.abs_im_le_norm _)
      · exact key _ hz
      · exact key _ hz
  have hgap : ∀ j, f (gap n j) = gap n j := fun j =>
    htrack j j _ (.inr (.inr (.inl (gap_re j))))
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨w, rfl⟩ := (bijective_lift_lasso n).2 γ
  refine DFunLike.congr_fun (f := (pushHom f hb).comp (FreeGroup.lift (lasso n)))
    (g := FreeGroup.lift (lasso n)) (FreeGroup.ext_hom _ _ fun k => ?_) w
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, lasso, pushHom_span f hb (hgap _) (hgap _),
    push_below_of_fixed f hb _ (htrack _ _), push_below_of_fixed f hb _ (htrack _ _),
    push_above_of_fixed f _ _ (htrack _ _)]
  rfl

/-- The profile of the half turns: one up to squared radius `2 / 5`, zero from `4 / 5` on. -/
def halfProfile (u : ℝ) : ℝ := Real.smoothTransition ((4 / 5 - u) * (5 / 2))

/-- The profile of the half turns is smooth. -/
theorem contDiff_halfProfile : ContDiff ℝ ∞ halfProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The profile of the half turns is one up to squared radius `2/5`. -/
theorem halfProfile_of_le {u : ℝ} (h : u ≤ 2 / 5) : halfProfile u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile of the half turns vanishes from squared radius `4/5` on. -/
theorem halfProfile_of_ge {u : ℝ} (h : 4 / 5 ≤ u) : halfProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The profile of the half turns falls. -/
theorem antitone_halfProfile : Antitone halfProfile := fun u v h =>
  Real.smoothTransition.monotone (by linarith)

/-- The centre of the half turn of the punctures `i` and `i + 1`. -/
def centre (i : ℕ) : ℂ := ((i : ℝ) + 1 / 2 : ℝ)

/-- The real part of the centre of a half turn. -/
@[simp] theorem centre_re (i : ℕ) : (centre i).re = (i : ℝ) + 1 / 2 := Complex.ofReal_re _

/-- The centre of a half turn is on the axis. -/
@[simp] theorem centre_im (i : ℕ) : (centre i).im = 0 := Complex.ofReal_im _

/-- The counterclockwise half turn of the punctures `i` and `i + 1`, supported in a disc. -/
def halfTurn (i : ℕ) : ℂ ≃ₜ ℂ :=
  Rotation.rotation (centre i) halfProfile contDiff_halfProfile (1 / 2)

/-- A half turn fixes the points far from its centre. -/
theorem halfTurn_apply_of_far {i : ℕ} {z : ℂ} (h : 4 / 5 ≤ Complex.normSq (z - centre i)) :
    halfTurn i z = z :=
  Rotation.rotation_apply_eq_self _ (.inr (halfProfile_of_ge h))

/-- Near its centre a half turn is the point reflection. -/
theorem halfTurn_apply_of_near {i : ℕ} {z : ℂ} (h : Complex.normSq (z - centre i) ≤ 2 / 5) :
    halfTurn i z = 2 * centre i - z := by
  show centre i + (z - centre i) * Rotation.phase halfProfile (1 / 2) (z - centre i) = _
  rw [Rotation.phase, halfProfile_of_le h,
    show 2 * Real.pi * (1 / 2) * 1 = Real.pi by ring, Complex.exp_pi_mul_I]
  ring

/-- The punctures away from a half turn are far from its centre. -/
theorem far_of_im_or_re {i : ℕ} {z : ℂ} (h : z.im = 1 ∨ z.im = -1 ∨
    1 ≤ |z.re - ((i : ℝ) + 1 / 2)|) : 4 / 5 ≤ Complex.normSq (z - centre i) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, centre_re, centre_im]
  rcases h with h | h | h
  · rw [h]; nlinarith [mul_self_nonneg (z.re - ((i : ℝ) + 1 / 2))]
  · rw [h]; nlinarith [mul_self_nonneg (z.re - ((i : ℝ) + 1 / 2))]
  · nlinarith [mul_self_nonneg z.im, abs_mul_abs_self (z.re - ((i : ℝ) + 1 / 2))]

/-- The other punctures are far from the centre of a half turn. -/
theorem natCast_far {i k : ℕ} (h₁ : k ≠ i) (h₂ : k ≠ i + 1) :
    4 / 5 ≤ Complex.normSq ((k : ℂ) - centre i) := by
  refine far_of_im_or_re (.inr (.inr ?_))
  rw [Complex.natCast_re]
  rcases lt_or_gt_of_ne h₁ with h | h
  · have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (i : ℝ) + 2 ≤ k := by exact_mod_cast (show i + 2 ≤ k by omega)
    rw [abs_of_nonneg (by linarith)]; linarith

/-- The two neighbouring punctures are near the centre of their half turn. -/
theorem natCast_near {i k : ℕ} (h : k = i ∨ k = i + 1) :
    Complex.normSq ((k : ℂ) - centre i) = 1 / 4 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, centre_re, centre_im,
    Complex.natCast_re, Complex.natCast_im]
  rcases h with rfl | rfl <;> push_cast <;> ring

/-- A half turn exchanges the two neighbouring punctures and fixes the others. -/
theorem halfTurn_natCast (i : ℕ) (k : ℕ) :
    halfTurn i (k : ℂ) = (Equiv.swap i (i + 1) k : ℕ) := by
  by_cases h₁ : k = i
  · subst h₁
    rw [Equiv.swap_apply_left, halfTurn_apply_of_near (by rw [natCast_near (.inl rfl)]; norm_num),
      centre]
    push_cast; ring
  by_cases h₂ : k = i + 1
  · subst h₂
    rw [Equiv.swap_apply_right, halfTurn_apply_of_near (by rw [natCast_near (.inr rfl)]; norm_num),
      centre]
    push_cast; ring
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, halfTurn_apply_of_far (natCast_far h₁ h₂)]

/-- A half turn keeps the complement of the punctures. -/
theorem halfTurn_mem {i : ℕ} (hi : i + 1 < n) {z : ℂ} (hz : z ∈ complement n) :
    halfTurn i z ∈ complement n := fun k hk => by
  have h := halfTurn_natCast i (Equiv.swap i (i + 1) (k : ℕ))
  rw [Equiv.swap_apply_self, ← hk] at h
  have hlt : Equiv.swap i (i + 1) (k : ℕ) < n := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  exact hz ⟨_, hlt⟩ ((halfTurn i).injective h).symm

/-- The half turn on the punctured plane. -/
def halfTurnMap {i : ℕ} (hi : i + 1 < n) : C(complement n, complement n) :=
  ⟨fun z => ⟨halfTurn i z.1, halfTurn_mem hi z.2⟩,
    ((halfTurn i).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A half turn fixes the tracks away from its middle gap. -/
theorem halfTurnMap_of_track {i j l : ℕ} (hi : i + 1 < n) (hj : j ≠ i + 1) (hl : l ≠ i + 1)
    {z : complement n} (hz : IsTrack j l z.1) : halfTurnMap hi z = z := by
  refine Subtype.ext (halfTurn_apply_of_far (far_of_im_or_re ?_))
  have key : ∀ m : ℕ, m ≠ i + 1 → z.1.re = (m : ℝ) - 1 / 2 →
      1 ≤ |z.1.re - ((i : ℝ) + 1 / 2)| := fun m hm he => by
    rw [he]
    rcases lt_or_gt_of_ne hm with h | h
    · have : (m : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.1 h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (i : ℝ) + 2 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  rcases hz with h | h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (key j hj h)), .inr (.inr (key l hl h))]

/-- A half turn fixes the base point. -/
theorem halfTurnMap_base {i : ℕ} (hi : i + 1 < n) : halfTurnMap hi (base n) = base n :=
  halfTurnMap_of_track hi (j := i) (l := i) (by omega) (by omega) (.inr (.inl (by simp [base])))

/-- A half turn fixes the gaps. -/
theorem halfTurnMap_gap {i : ℕ} (hi : i + 1 < n) (j : ℕ) :
    halfTurnMap hi (gap n j) = gap n j := by
  by_cases hj : j = i + 1
  · subst hj
    refine Subtype.ext (Rotation.rotation_apply_eq_self _ (.inl ?_))
    refine Complex.ext ?_ ?_
    · rw [gap_re, centre_re]; push_cast; ring
    · simp [gap]
  · exact halfTurnMap_of_track hi hj hj (.inr (.inr (.inl (gap_re j))))

/-- The image of the point at height `r` over or under the centre. -/
theorem halfTurn_vertical (i : ℕ) (r : ℝ) :
    (halfTurn i (centre i + (r : ℂ) * Complex.I)).re =
      (centre i).re - r * Real.sin (Real.pi * halfProfile (r * r)) ∧
    (halfTurn i (centre i + (r : ℂ) * Complex.I)).im =
      r * Real.cos (Real.pi * halfProfile (r * r)) := by
  have hn : Complex.normSq ((r : ℂ) * Complex.I) = r * r := by simp
  have h : halfTurn i (centre i + (r : ℂ) * Complex.I) = centre i +
      (r : ℂ) * Complex.I * Complex.exp ((Real.pi * halfProfile (r * r) : ℝ) * Complex.I) := by
    show centre i + (centre i + _ - centre i) * _ = _
    rw [add_sub_cancel_left, Rotation.phase, hn,
      show 2 * Real.pi * (1 / 2) * halfProfile (r * r) = Real.pi * halfProfile (r * r) by ring]
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

/-- The straight path from the point at height `s₀` over the centre down to it. -/
def dropPath {i : ℕ} (s₀ : ℝ) (hs₀ : s₀ ≠ 0) :
    Path (⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩, mem_complement_of_im_ne_zero hs₀⟩ : complement n)
      (gap n (i + 1)) :=
  segPath _ _ (segment_mem (.inr ⟨i + 1, (gap_re _).symm, rfl⟩))

/-- The image of a drop is the upper slit plane first and the lower one after, or the reverse. -/
theorem exists_split_drop {i : ℕ} (hi : i + 1 < n) (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (m : ℕ)
    (hm : m = bif decide (s₀ = 1) then i else i + 2)
    (hs : halfTurnMap hi ⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩,
        mem_complement_of_im_ne_zero (by rcases hs₀ with rfl | rfl <;> norm_num)⟩ =
      ⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩,
        mem_complement_of_im_ne_zero (by rcases hs₀ with rfl | rfl <;> norm_num)⟩) :
    ∃ (p : Path (⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩, mem_complement_of_im_ne_zero
          (by rcases hs₀ with rfl | rfl <;> norm_num)⟩ : complement n) (gap n m))
      (q : Path (gap n m) (gap n (i + 1))),
      (∀ t, p t ∈ slit n s₀) ∧ (∀ t, q t ∈ slit n (-s₀)) ∧
      push (halfTurnMap hi) hs (halfTurnMap_gap hi _)
        (mk (dropPath s₀ (by rcases hs₀ with rfl | rfl <;> norm_num))) =
          (mk p).trans (mk q) := by
  have hs₀0 : s₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> norm_num
  -- the height at which the angle is a quarter turn
  obtain ⟨r₀, ⟨hr0, hr1⟩, hr⟩ : (1 / 2 : ℝ) ∈ (fun r => halfProfile (r * r)) '' Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one
      (contDiff_halfProfile.continuous.comp (continuous_id.mul continuous_id)).continuousOn ?_
    simp only [mem_Icc, Function.comp_apply]
    rw [halfProfile_of_ge (by norm_num), halfProfile_of_le (by norm_num)]
    norm_num
  simp only at hr
  have hb₁ : 2 / 5 < r₀ * r₀ := by
    by_contra h
    rw [halfProfile_of_le (not_lt.1 h)] at hr; norm_num at hr
  have hb₂ : r₀ * r₀ < 4 / 5 := by
    by_contra h
    rw [halfProfile_of_ge (not_lt.1 h)] at hr; norm_num at hr
  -- the two halves of the drop
  have hmem : ∀ t, centre i + ((s₀ * t : ℝ) : ℂ) * Complex.I ∈ complement n := fun t k hk => by
    have h := congrArg Complex.re hk
    simp only [Complex.add_re, centre_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.natCast_re] at h
    have h2 : ((2 * i + 1 : ℕ) : ℝ) = ((2 * (k : ℕ) : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective (R := ℝ) h2
    omega
  let v : ℝ → complement n := fun t => halfTurnMap hi ⟨_, hmem t⟩
  have hv : ∀ t, v t = halfTurnMap hi ⟨_, hmem t⟩ := fun _ => rfl
  have hvc : Continuous v := by
    simp only [funext hv]
    exact (halfTurnMap hi).continuous.comp ((by fun_prop : Continuous fun t : ℝ =>
      centre i + ((s₀ * t : ℝ) : ℂ) * Complex.I).subtype_mk _)
  have him : ∀ t, (v t).1.im = s₀ * t * Real.cos (Real.pi * halfProfile (t * t)) := fun t => by
    rw [hv]
    refine (halfTurn_vertical i (s₀ * t)).2.trans ?_
    rw [show s₀ * t * (s₀ * t) = t * t by rcases hs₀ with rfl | rfl <;> ring]
  have hre : (v r₀).1.re = (i : ℝ) + 1 / 2 - s₀ * r₀ := by
    rw [hv]
    refine (halfTurn_vertical i (s₀ * r₀)).1.trans ?_
    rw [show s₀ * r₀ * (s₀ * r₀) = r₀ * r₀ by rcases hs₀ with rfl | rfl <;> ring, hr,
      centre_re, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hgapm : (v r₀).1.re ∈ Ioo ((m : ℝ) - 1) m ∧ (gap n m).1.re ∈ Ioo ((m : ℝ) - 1) m := by
    refine ⟨?_, by rw [gap_re]; exact ⟨by linarith, by linarith⟩⟩
    rw [hre, hm]
    have h1 : 1 / 2 < r₀ := by nlinarith
    have h2 : r₀ < 1 := by nlinarith
    rcases hs₀ with rfl | rfl <;> norm_num <;> constructor <;> linarith
  -- the connection to the gap
  let c := segPath (v r₀) (gap n m) fun t ht => (segment_mem_gap hgapm.1 hgapm.2 t ht).2
  have hc : ∀ ε t, c t ∈ slit n ε := fun ε t => mem_slit_of_re fun k hk => by
    have h := (segment_mem_gap hgapm.1 hgapm.2 t t.2).1
    rw [show (AffineMap.lineMap (v r₀).1 (gap n m).1 (t : ℝ)).re = (c t).1.re from rfl, hk] at h
    have h1 : (m : ℝ) < ((k : ℕ) + 1 : ℕ) := by push_cast; linarith [h.1]
    have h2 : (k : ℕ) < m := by exact_mod_cast h.2
    have := Nat.cast_lt.1 h1
    omega
  have hv1 : v 1 = ⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩, mem_complement_of_im_ne_zero hs₀0⟩ := by
    rw [hv]
    refine (congrArg _ (Subtype.ext ?_)).trans hs
    exact Complex.ext (by simp; ring) (by simp)
  have hv0 : v 0 = gap n (i + 1) := by
    rw [hv]
    refine (congrArg _ (Subtype.ext ?_)).trans (halfTurnMap_gap hi (i + 1))
    exact Complex.ext (by simp [gap_re]; ring) (by simp [gap])
  let p₁ :
    Path (⟨⟨((i + 1 : ℕ) : ℝ) - 1 / 2, s₀⟩, mem_complement_of_im_ne_zero hs₀0⟩ : complement n)
      (v r₀) :=
    { toFun := fun t => v (1 - (t : ℝ) * (1 - r₀))
      continuous_toFun := hvc.comp (by fun_prop)
      source' := by simpa using hv1
      target' := by simp }
  let q₁ : Path (v r₀) (gap n (i + 1)) :=
    { toFun := fun t => v (r₀ * (1 - (t : ℝ)))
      continuous_toFun := hvc.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hv0 }
  have hp₁ : ∀ t, p₁ t ∈ slit n s₀ := fun t => by
    refine mem_slit_of_im hs₀0 ?_
    show 0 ≤ s₀ * (v (1 - (t : ℝ) * (1 - r₀))).1.im
    set u : ℝ := 1 - (t : ℝ) * (1 - r₀)
    have hu : r₀ ≤ u := by nlinarith [t.2.1, t.2.2]
    have hu' : 0 ≤ Real.cos (Real.pi * halfProfile (u * u)) := by
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
      · nlinarith [Real.pi_pos, Real.smoothTransition.nonneg ((4 / 5 - u * u) * (5 / 2)),
          show halfProfile (u * u) = Real.smoothTransition ((4 / 5 - u * u) * (5 / 2)) from rfl]
      · have : halfProfile (u * u) ≤ 1 / 2 := hr ▸ antitone_halfProfile (by nlinarith)
        nlinarith [Real.pi_pos]
    rw [him, ← mul_assoc, ← mul_assoc,
      show s₀ * s₀ = 1 by rcases hs₀ with rfl | rfl <;> ring, one_mul]
    exact mul_nonneg (hr0.trans hu) hu'
  have hq₁ : ∀ t, q₁ t ∈ slit n (-s₀) := fun t => by
    refine mem_slit_of_im (neg_ne_zero.2 hs₀0) ?_
    show 0 ≤ -s₀ * (v (r₀ * (1 - (t : ℝ)))).1.im
    set u : ℝ := r₀ * (1 - (t : ℝ))
    have hu : 0 ≤ u := mul_nonneg hr0 (by linarith [t.2.2])
    have hu2 : u ≤ r₀ := by nlinarith [t.2.1]
    have hu' : Real.cos (Real.pi * halfProfile (u * u)) ≤ 0 := by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
      · have : 1 / 2 ≤ halfProfile (u * u) := hr ▸ antitone_halfProfile (by nlinarith)
        nlinarith [Real.pi_pos]
      · have : halfProfile (u * u) ≤ 1 := Real.smoothTransition.le_one _
        nlinarith [Real.pi_pos]
    rw [him, ← mul_assoc, ← mul_assoc, neg_mul,
      show s₀ * s₀ = 1 by rcases hs₀ with rfl | rfl <;> ring]
    nlinarith [mul_nonpos_iff.2 (.inl ⟨hu, hu'⟩)]
  refine ⟨p₁.trans c, c.symm.trans q₁, fun t => ?_, fun t => ?_, ?_⟩
  · rw [Path.trans_apply]; split_ifs
    exacts [hp₁ _, hc _ _]
  · rw [Path.trans_apply]; split_ifs
    · rw [Path.symm_apply]; exact hc _ _
    · exact hq₁ _
  have e : (mk (p₁.trans c)).trans (mk (c.symm.trans q₁)) = mk (p₁.trans q₁) := by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (mk c) (mk c).symm,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [e]
  -- the drop is reparametrised
  let φ : I → I := fun t => if (t : ℝ) ≤ 1 / 2 then
    projIcc 0 1 zero_le_one (2 * t * (1 - r₀)) else
    projIcc 0 1 zero_le_one (1 - r₀ * (2 - 2 * t))
  have hφ : Continuous φ := continuous_if_le (by fun_prop) continuous_const
    (continuous_projIcc.comp (by fun_prop)).continuousOn
    (continuous_projIcc.comp (by fun_prop)).continuousOn
    fun t ht => congrArg _ (by rw [ht]; ring)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ]; norm_num
  have hrep : mk (dropPath (n := n) (i := i) s₀ hs₀0) =
      mk ((dropPath (n := n) (i := i) s₀ hs₀0).reparam φ hφ hφ0 hφ1) :=
    Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ φ hφ hφ0 hφ1⟩
  rw [hrep]
  refine push_mk _ _ _ _ _ fun t => ?_
  rw [Path.trans_apply]
  have key : ∀ (u : ℝ), ∀ w : I, (w : ℝ) = 1 - u →
      halfTurnMap hi (dropPath (n := n) (i := i) s₀ hs₀0 w) = v u := fun u w hw => by
    rw [hv]
    refine congrArg _ (Subtype.ext (Complex.ext ?_ ?_))
    · rw [dropPath, segPath_re, gap_re]; simp; ring
    · rw [dropPath, segPath_im, hw]; simp [gap]; ring
  simp only [Path.coe_reparam, Function.comp_apply]
  split_ifs with ht
  · refine key _ _ ?_
    have : (φ t : ℝ) = 2 * t * (1 - r₀) := by
      simp only [φ, if_pos ht]
      rw [projIcc_of_mem]
      exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.1]⟩
    rw [this]
    ring
  · refine key _ _ ?_
    have : (φ t : ℝ) = 1 - r₀ * (2 - 2 * t) := by
      simp only [φ, if_neg ht]
      rw [projIcc_of_mem]
      exact ⟨by nlinarith [t.2.2, not_le.1 ht], by nlinarith [t.2.2]⟩
    rw [this]
    show _ = 1 - r₀ * (1 - (2 * (t : ℝ) - 1))
    ring

/-- The image of the path below to the middle gap of a half turn. -/
theorem push_below_centre {i : ℕ} (hi : i + 1 < n) :
    push (halfTurnMap hi) (halfTurnMap_base hi) (halfTurnMap_gap hi _) (below n (i + 1)) =
      (below n (i + 2)).trans (above n (i + 2) (i + 1)) := by
  have hfix : ∀ z : complement n, z.1.im = -1 → halfTurnMap hi z = z := fun z hz =>
    Subtype.ext (halfTurn_apply_of_far (far_of_im_or_re (.inr (.inl hz))))
  obtain ⟨p, q, hp, hq, he⟩ := exists_split_drop hi (-1) (.inr rfl) (i + 2) (by norm_num)
    (hfix _ rfl)
  rw [← mk_belowPath, belowPath, Path.Homotopic.Quotient.mk_trans,
    push_trans _ _ (hfix (low n (i + 1)) rfl)]
  rw [show push (halfTurnMap hi) (hfix (low n (i + 1)) rfl) (halfTurnMap_gap hi _)
      (mk (segPath (low n (i + 1)) (gap n (i + 1))
        (segment_mem (.inr ⟨i + 1, (gap_re _).symm, rfl⟩)))) = (mk p).trans (mk q) from he,
    push_mk (halfTurnMap hi) _ _ _ (segPath (base n) (low n (i + 1))
      (segment_mem (.inl ⟨-1, by norm_num, base_im, low_im n _⟩))) fun t => hfix _
        (by rw [segPath_im]; simp [base, low]; ring)]
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
  refine congrArg₂ Path.Homotopic.Quotient.trans ?_ ?_
  · refine (Path.Homotopic.Quotient.mk_trans _ _).symm.trans (mk_eq_below _ fun t => ?_)
    refine range_subset_iff.1 ((Path.trans_range _ p).subset.trans
      (union_subset (range_subset_iff.2 fun u => ?_) (range_subset_iff.2 hp))) t
    refine mem_slit_of_im (by norm_num)
      (le_of_le_of_eq ?_ (congrArg ((-1 : ℝ) * ·) (segPath_im u).symm))
    simp [base, low]
  · exact mk_eq_above _ fun t => by simpa using hq t

/-- The image of the path above to the middle gap of a half turn. -/
theorem push_above_centre {i : ℕ} (hi : i + 1 < n) :
    push (halfTurnMap hi) (halfTurnMap_gap hi i) (halfTurnMap_gap hi (i + 1))
      (above n i (i + 1)) = (below n i).symm.trans (below n (i + 1)) := by
  have hfix : ∀ z : complement n, z.1.im = 1 → halfTurnMap hi z = z := fun z hz =>
    Subtype.ext (halfTurn_apply_of_far (far_of_im_or_re (.inl hz)))
  obtain ⟨p, q, hp, hq, he⟩ := exists_split_drop hi 1 (.inl rfl) i (by norm_num) (hfix _ rfl)
  rw [← mk_abovePath, abovePath, Path.Homotopic.Quotient.mk_trans,
    push_trans _ _ (hfix (high n (i + 1)) rfl)]
  rw [show push (halfTurnMap hi) (hfix (high n (i + 1)) rfl) (halfTurnMap_gap hi _)
      (mk (segPath (high n (i + 1)) (gap n (i + 1))
        (segment_mem (.inr ⟨i + 1, (gap_re _).symm, rfl⟩)))) = (mk p).trans (mk q) from he]
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
  set a : Path (gap n i) (high n (i + 1)) :=
    (segPath (gap n i) (high n i) (segment_mem (.inr ⟨i, rfl, (gap_re i).symm⟩))).trans
      (segPath (high n i) (high n (i + 1)) (segment_mem (.inl ⟨1, one_ne_zero, high_im n _,
        high_im n _⟩)))
    with ha
  have hafix : ∀ t, halfTurnMap hi (a t) = a t := fun t => by
    rw [ha, Path.trans_apply]
    split_ifs
    · refine halfTurnMap_of_track hi (j := i) (l := i) (by omega) (by omega)
        (.inr (.inr (.inl ?_)))
      rw [segPath_re, gap_re]; simp [high]; ring
    · exact hfix _ (by rw [segPath_im]; simp [high])
  have hatop : ∀ t, a t ∈ slit n 1 := fun t => mem_slit_of_im one_ne_zero <| by
    rw [ha, Path.trans_apply]
    split_ifs <;> rw [segPath_im] <;> simp [high, gap]
    linarith [t.2.1]
  rw [push_mk _ _ _ a a hafix]
  have h1 : (mk a).trans (mk p) = Quotient.refl _ := by
    refine ((Path.Homotopic.Quotient.mk_trans a p).symm.trans
      (mk_eq_above _ fun t => ?_)).trans (above_self i)
    exact range_subset_iff.1 ((Path.trans_range a p).subset.trans
      (union_subset (range_subset_iff.2 hatop) (range_subset_iff.2 hp))) t
  refine (congrArg (fun r : Quotient (gap n i) (gap n i) => r.trans (mk q)) h1).trans ?_
  rw [Path.Homotopic.Quotient.refl_trans]
  exact mk_eq_symm_trans_below _ fun t => by simpa using hq t

/-- The counterclockwise half turn acts by the inverse of Artin's automorphism. -/
theorem pushHom_halfTurn (i : Fin (n - 1)) (hi : (i : ℕ) + 1 < n) (a : FreeGroup (Fin n)) :
    pushHom (halfTurnMap hi) (halfTurnMap_base hi) (FreeGroup.lift (lasso n) a) =
      FreeGroup.lift (lasso n) ((Artin.artinAut i)⁻¹ a) := by
  refine DFunLike.congr_fun (f := (pushHom (halfTurnMap hi) (halfTurnMap_base hi)).comp
    (FreeGroup.lift (lasso n))) (g := (FreeGroup.lift (lasso n)).comp
      ((Artin.artinAut i)⁻¹).toMonoidHom) (FreeGroup.ext_hom _ _ fun k => ?_) a
  have hk : (Artin.artinAut i)⁻¹ (FreeGroup.of k) = Artin.artinImageInv i k :=
    FreeGroup.lift_apply_of
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, hk]
  set f := halfTurnMap hi with hf
  have hb := halfTurnMap_base hi
  have hfar : ∀ j l, j ≠ (i : ℕ) + 1 → l ≠ (i : ℕ) + 1 →
      pushHom f hb (span n j l) = span n j l := fun j l hj hl => by
    rw [pushHom_span f hb (halfTurnMap_gap hi j) (halfTurnMap_gap hi l),
      push_below_of_fixed f hb _ fun z hz => halfTurnMap_of_track hi hj hj hz,
      push_below_of_fixed f hb _ fun z hz => halfTurnMap_of_track hi hl hl hz,
      push_above_of_fixed f _ _ fun z hz => halfTurnMap_of_track hi hj hl hz]
    rfl
  have hcentre : pushHom f hb (span n i (i + 1)) = span n (i + 1) (i + 2) := by
    rw [pushHom_span f hb (halfTurnMap_gap hi _) (halfTurnMap_gap hi _),
      push_below_of_fixed f hb _ fun z hz => halfTurnMap_of_track hi (by omega) (by omega) hz,
      push_above_centre hi, push_below_centre hi, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, span]
    rw [show ((below n ((i : ℕ) + 2)).trans (above n (i + 2) (i + 1))).symm =
        (above n ((i : ℕ) + 1) (i + 2)).trans (below n (i + 2)).symm from ?_]
    · rw [← Path.Homotopic.Quotient.trans_assoc]
    · have h1 : (above n ((i : ℕ) + 2) (i + 1)).symm = above n (i + 1) (i + 2) := by
        have h := congrArg (fun q => Path.Homotopic.Quotient.trans
          (above n ((i : ℕ) + 2) (i + 1)).symm q) (above_trans (n := n) ((i : ℕ) + 2) (i + 1)
            (i + 2))
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans, above_self,
          Path.Homotopic.Quotient.trans_refl] at h
        exact h.symm
      induction below n ((i : ℕ) + 2) using Path.Homotopic.Quotient.ind with | mk p => ?_
      induction hab : above n ((i : ℕ) + 2) (i + 1) using Path.Homotopic.Quotient.ind with
      | mk q => ?_
      rw [← h1, hab, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_symm]
  have hinv : ∀ j l, span n j l = (span n l j)⁻¹ := fun j l =>
    eq_inv_of_mul_eq_one_left (by rw [span_trans, span_self])
  have hl : (Artin.left i : ℕ) = i := rfl
  have hr : (Artin.right i : ℕ) = i + 1 := rfl
  by_cases h₁ : k = Artin.left i
  · subst h₁
    simp only [Artin.artinImageInv, if_pos, FreeGroup.lift_apply_of, lasso, hl, hr]
    rw [hinv, map_inv, hcentre, ← hinv]
  by_cases h₂ : k = Artin.right i
  · subst h₂
    simp only [Artin.artinImageInv, if_neg h₁, if_pos, map_mul, map_inv,
      FreeGroup.lift_apply_of, lasso, hl, hr]
    conv_lhs => rw [← span_trans ((i : ℕ) + 1 + 1) i (i + 1)]
    rw [map_mul, hcentre, hfar _ _ (by omega) (by omega), ← hinv, mul_assoc, span_trans]
  · have k₁ : (k : ℕ) ≠ i := fun h => h₁ (Fin.ext h)
    have k₂ : (k : ℕ) ≠ i + 1 := fun h => h₂ (Fin.ext h)
    simp only [Artin.artinImageInv, if_neg h₁, if_neg h₂, FreeGroup.lift_apply_of, lasso]
    exact hfar _ _ (by omega) k₂

end PlanarMatching.AxisPunctures

end
