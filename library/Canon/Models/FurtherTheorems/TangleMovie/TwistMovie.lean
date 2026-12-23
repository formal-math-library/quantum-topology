/-
The movie of a strand that is turned in its plane.
-/
import Canon.Models.FurtherTheorems.TangleMovie.KinkCurve
import Canon.Models.FurtherTheorems.TangleMovie.StrandFrame
import Canon.Models.FurtherTheorems.TangleMovie.Trace
import Canon.Lemmas.Knot.Cobordism.SaddleProfile
import Canon.Lemmas.Tangle.OfStrands

/-!
# An isotopy of the plane

The maps `twist α` turn the points of the plane near `(1, 1/2)` about this point.  They move a
strand with two marks: the cobordism `twistCobordism` is swept out by the tangles `twistTangle α`,
and the step `twistStep` shows it.
-/

open Set Filter KhovanovRozansky
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Plane

/-- The part of the angle by which a point is turned: `1` at the centre and `0` away from it. -/
noncomputable def twistWeight (p : ℝ × ℝ) : ℝ := kinkBump (8 * ((p.1 - 1) ^ 2 + (p.2 - 1 / 2) ^ 2))

/-- The map that turns every point `p` about `(1, 1/2)` by the angle `α * twistWeight p`. -/
noncomputable def twistMap (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 + ((p.1 - 1) * Real.cos (α * twistWeight p) - (p.2 - 1 / 2) * Real.sin (α * twistWeight p)),
    1 / 2 +
      ((p.1 - 1) * Real.sin (α * twistWeight p) + (p.2 - 1 / 2) * Real.cos (α * twistWeight p)))

theorem contDiff_twistMap : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => twistMap q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => twistWeight q.2 :=
    contDiff_kinkBump.comp (by fun_prop)
  unfold twistMap
  fun_prop

theorem twistWeight_twistMap (α : ℝ) (p : ℝ × ℝ) : twistWeight (twistMap α p) = twistWeight p := by
  have h := Real.sin_sq_add_cos_sq (α * twistWeight p)
  refine congrArg (fun r => kinkBump (8 * r)) ?_
  show (1 + _ - 1) ^ 2 + (1 / 2 + _ - 1 / 2) ^ 2 = _
  linear_combination ((p.1 - 1) ^ 2 + (p.2 - 1 / 2) ^ 2) * h

theorem twistMap_neg_twistMap (α : ℝ) (p : ℝ × ℝ) : twistMap (-α) (twistMap α p) = p := by
  have h := Real.sin_sq_add_cos_sq (α * twistWeight p)
  rw [twistMap, twistWeight_twistMap, neg_mul, Real.cos_neg, Real.sin_neg]
  refine Prod.ext ?_ ?_
  · show 1 + ((1 + _ - 1) * _ - (1 / 2 + _ - 1 / 2) * _) = p.1
    linear_combination (p.1 - 1) * h
  · show 1 / 2 + ((1 + _ - 1) * _ + (1 / 2 + _ - 1 / 2) * _) = p.2
    linear_combination (p.2 - 1 / 2) * h

theorem twistMap_of_ge (α : ℝ) {p : ℝ × ℝ} (h : 1 / 8 ≤ (p.1 - 1) ^ 2 + (p.2 - 1 / 2) ^ 2) :
    twistMap α p = p := by
  have h0 : twistWeight p = 0 := kinkBump_of_ge (by nlinarith)
  rw [twistMap, h0, mul_zero, Real.cos_zero, Real.sin_zero]
  ext <;> ring

/-- The map `twistMap α` as a diffeomorphism of the plane. -/
noncomputable def twist (α : ℝ) : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := twistMap α
  invFun := twistMap (-α)
  left_inv := twistMap_neg_twistMap α
  right_inv p := by simpa using twistMap_neg_twistMap (-α) p
  contMDiff_toFun := (contDiff_twistMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := (contDiff_twistMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff

theorem twist_apply (α : ℝ) (p : ℝ × ℝ) : twist α p = twistMap α p := rfl

theorem twist_zero (p : ℝ × ℝ) : twist 0 p = p := by
  rw [twist_apply, twistMap, zero_mul, Real.cos_zero, Real.sin_zero]
  ext <;> ring

/-- Nothing moves outside the rectangle. -/
theorem twist_of_notMem (α : ℝ) {p : ℝ × ℝ} (h : p ∉ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) :
    twist α p = p := by
  refine twistMap_of_ge α ?_
  by_contra hcon
  exact h ⟨⟨by nlinarith [sq_nonneg (p.2 - 1 / 2)], by nlinarith [sq_nonneg (p.2 - 1 / 2)]⟩,
    by nlinarith [sq_nonneg (p.1 - 1)], by nlinarith [sq_nonneg (p.1 - 1)]⟩

end Plane

section Strand

/-- The turned strand. -/
noncomputable def twistCurve (α u : ℝ) : ℝ × ℝ × ℝ := ((twist α (1, u)).1, 0, (twist α (1, u)).2)

theorem contDiff_twistCurve : ContDiff ℝ ∞ fun q : ℝ × ℝ => twistCurve q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => twist q.1 (1, q.2) :=
    contDiff_twistMap.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  exact h.fst.prodMk (contDiff_const.prodMk h.snd)

theorem contDiff_twistCurve_right (α : ℝ) : ContDiff ℝ ∞ (twistCurve α) :=
  ContDiff.comp (f := fun u : ℝ => (α, u)) contDiff_twistCurve (contDiff_const.prodMk contDiff_id)

theorem twistCurve_of_ge (α : ℝ) {u : ℝ} (h : u ≤ 1 / 8 ∨ 7 / 8 ≤ u) :
    twistCurve α u = (1, 0, u) := by
  have h1 : twist α (1, u) = (1, u) := twistMap_of_ge α (by rcases h with h | h <;> nlinarith)
  rw [twistCurve, h1]

theorem deriv_twistCurve_ne_zero (α u : ℝ) : deriv (twistCurve α) u ≠ 0 := by
  intro h
  have h1 : HasDerivAt (twistCurve α) 0 u :=
    h ▸ ((contDiff_twistCurve_right α).differentiable (by simp) u).hasDerivAt
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((twist α).symm (TangleB.proj p)).2 :=
    ((twist α).symm.contMDiff.contDiff.comp (contDiff_fst.prodMk contDiff_snd.snd)).snd
  have h3 := (h2.differentiable (by simp) (twistCurve α u)).hasFDerivAt.comp_hasDerivAt u h1
  rw [map_zero] at h3
  have h4 : (fun p : ℝ × ℝ × ℝ => ((twist α).symm (TangleB.proj p)).2) ∘ twistCurve α = id :=
    funext fun u => congrArg Prod.snd ((twist α).symm_apply_apply (1, u))
  exact zero_ne_one (h3.unique (h4 ▸ hasDerivAt_id u))

/-- The turned strand, in the box of width `2` and height `1`. -/
noncomputable def twistTangle (α : ℝ) : TangleB 1 0 :=
  TangleB.ofStrands 2 1 two_pos one_pos (fun _ => twistCurve α)
    (fun _ => contDiff_twistCurve_right α) (fun _ u _ => deriv_twistCurve_ne_zero α u)
    (fun _ _ u _ v _ h => ⟨Subsingleton.elim _ _,
      congrArg Prod.snd ((twist α).injective (congrArg TangleB.proj h))⟩)
    (fun _ u hu => by
      have h1 : twist α (1, u) ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 := by
        by_contra hcon
        have h2 : twist α (1, u) = (1, u) := (twist α).injective (twist_of_notMem α hcon)
        rw [h2] at hcon
        exact hcon ⟨by norm_num, hu⟩
      exact ⟨h1.1.1, h1.1.2, by norm_num [twistCurve], by norm_num [twistCurve], h1.2.1, h1.2.2⟩)
    (fun _ => by
      rw [twistCurve_of_ge α (Or.inl (by norm_num))]
      norm_num [TangleB.endLines])
    (fun _ => by
      rw [twistCurve_of_ge α (Or.inr (by norm_num))]
      norm_num [TangleB.endLines])

theorem twistTangle_flat (α : ℝ) (i : Fin 1 ⊕ Fin 0) (s : ℝ) :
    ((twistTangle α).curve i s).2.1 = 0 := by
  rcases i with i | i
  · rfl
  · exact i.elim0

theorem hasStraightEnds_twistTangle (α : ℝ) : HasStraightEnds (twistTangle α) := by
  refine ⟨1 / 8, by norm_num, fun i u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · show twistCurve α u = twistCurve α 0 + u • inward (twistCurve α 0)
    rw [twistCurve_of_ge _ (Or.inl hu.le), twistCurve_of_ge _ (Or.inl (by norm_num))]
    simp [inward]
  · show twistCurve α u = twistCurve α 1 + (1 - u) • inward (twistCurve α 1)
    rw [twistCurve_of_ge _ (Or.inr (by linarith)), twistCurve_of_ge _ (Or.inr (by norm_num))]
    norm_num [inward]

/-- The strand is turned. -/
theorem isMotion_twist : IsMotion (twistTangle 0) (twistTangle 1)
    (fun t => twistTangle (Knot.saddleTime t)) (1 / 8) where
  pos := by norm_num
  isSmoothFamily := ⟨fun _ => rfl, fun _ => rfl, fun _ => ContDiff.comp
    (f := fun q : ℝ × ℝ => (Knot.saddleTime q.1, q.2)) contDiff_twistCurve
      ((Knot.contDiff_saddleTime.comp contDiff_fst).prodMk contDiff_snd), fun j => j.elim0⟩
  hasStraightEnds := hasStraightEnds_twistTangle 0
  before t ht := by rw [Knot.saddleTime_of_le (by linarith)]
  after t ht := by rw [Knot.saddleTime_of_ge (by linarith)]
  ends t i s hs := by
    have h : s ≤ 1 / 8 ∨ 7 / 8 ≤ s := hs.imp le_of_lt fun h => by linarith
    exact (twistCurve_of_ge _ h).trans (twistCurve_of_ge _ h).symm

/-- The cobordism of a strand that is turned. -/
noncomputable def twistCobordism : TangleCobordism (twistTangle 0) (twistTangle 1) :=
  TangleCobordism.ofMotion isMotion_twist

/-- The frame of the turned strand, with two marks. -/
noncomputable def twistedFrame (α : ℝ) : Frame strandSigns :=
  arcFrame (θ := ![1 / 4, 3 / 4]) (T := twistTangle α) (hasStraightEnds_twistTangle α)
    (hasGenericProjection_of_flat (twistTangle_flat α)) (crossings_eq_empty (twistTangle_flat α))
    (congrArg (fun p => p.2.2) (twistCurve_of_ge α (Or.inl (by norm_num))))
    (congrArg (fun p => p.2.2) (twistCurve_of_ge α (Or.inr (by norm_num))))
    (strictMono_fin_two (by norm_num)) fun r => by fin_cases r <;> norm_num

/-- The turn of the strand takes the first mark to the second one. -/
def TwistRel (x : (twistedFrame 0).diagram.Mark) (y : (twistedFrame 1).diagram.Mark) : Prop :=
  TangleB.proj ((twistedFrame 1).place y) = twist 1 (TangleB.proj ((twistedFrame 0).place x))

theorem twist_proj_twistCurve_zero (α u : ℝ) :
    twist α (TangleB.proj (twistCurve 0 u)) = TangleB.proj (twistCurve α u) :=
  congrArg (twist α) (twist_zero (1, u))

/-- The isotopy of the plane moves the marks along with the strand. -/
theorem twist_place (x : (strandCode 0 2).Mark) : TangleB.proj ((twistedFrame 1).place x) =
    twist 1 (TangleB.proj ((twistedFrame 0).place x)) := by
  rcases x with p | x | ⟨j, -⟩
  · exact (twist_proj_twistCurve_zero 1 _).symm
  · exact (twist_proj_twistCurve_zero 1 _).symm
  · exact j.elim0

/-- The strand is moved by an isotopy of the plane. -/
theorem isPlaneIsotopy_twist : IsPlaneIsotopy twistCobordism.carrier (twistedFrame 0)
    (twistedFrame 1) 0 1 TwistRel := by
  have h0 : Knot.saddleTime 0 = 0 := Knot.saddleTime_of_le (by norm_num)
  have h1 : Knot.saddleTime 1 = 1 := Knot.saddleTime_of_ge (by norm_num)
  refine ⟨fun t => twistTangle (Knot.saddleTime t), fun t => twist (Knot.saddleTime t),
    ⟨isMotion_twist.2, congrArg twistTangle h0, ⟨Equiv.refl _, fun i => ?_⟩,
      fun τ _ => ⟨isMotion_twist.straight τ, fun x => Iff.rfl⟩⟩, ?_, fun p => ?_,
    fun τ p hp => twist_of_notMem _ hp, fun τ _ i s => ?_, fun x y => ?_,
    fun x => ⟨x, twist_place x⟩, fun y => ⟨y, twist_place y⟩⟩
  · exact congrArg (fun α => (twistTangle α).curve i) h1
  · exact contDiff_twistMap.comp ((Knot.contDiff_saddleTime.comp contDiff_fst).prodMk contDiff_snd)
  · show twist (Knot.saddleTime 0) p = p
    rw [h0, twist_zero]
  · rcases i with i | i
    · exact (twist_proj_twistCurve_zero _ s).symm
    · exact i.elim0
  · show _ ↔ _ = twist (Knot.saddleTime 1) _
    rw [h1]
    exact Iff.rfl

/-- Between the times `0` and `1` the cobordism shows the isotopy of the plane. -/
theorem shows_twist : twistCobordism.Shows (twistedFrame 0) (twistedFrame 1) (some .isotopy)
    TwistRel 0 1 := by
  have h (τ : ℝ) : twistCobordism.HasLevel (twistTangle (Knot.saddleTime τ)) τ :=
    TangleCobordism.hasLevel_ofMotion isMotion_twist τ
  refine ⟨one_pos, ?_, ?_, isPlaneIsotopy_twist⟩
  · filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hτ
    have h1 := h τ
    rw [Knot.saddleTime_of_le (le_of_lt hτ)] at h1
    exact h1
  · filter_upwards [isOpen_Ioi.mem_nhds (show (5 / 8 : ℝ) < 1 by norm_num)] with τ hτ
    have h1 := h τ
    rw [Knot.saddleTime_of_ge (le_of_lt hτ)] at h1
    exact h1

/-- The strand does not stay where it is. -/
theorem carrier_twistTangle_ne : (twistTangle 0).carrier ≠ (twistTangle 1).carrier := by
  intro h
  have h1 : twistCurve 1 (1 / 4) ∈ (twistTangle 0).carrier :=
    h ▸ Or.inl (mem_iUnion.2 ⟨0, 1 / 4, by norm_num, rfl⟩)
  have h2 : ∀ p ∈ (twistTangle 0).carrier, p.1 = 1 := by
    rintro p (hp | hp)
    · obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hp
      exact congrArg Prod.fst (twist_zero (1, u))
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  have h3 : 1 + ((1 - 1) * _ - (1 / 4 - 1 / 2) * Real.sin (1 * twistWeight (1, 1 / 4))) = (1 : ℝ) :=
    h2 _ h1
  have h4 : 0 < twistWeight (1, 1 / 4) := by
    rw [twistWeight, kinkBump_of_lt (by norm_num)]
    exact Real.exp_pos _
  have h5 := Real.sin_pos_of_pos_of_le_one h4 (kinkBump_le_one _)
  rw [one_mul] at h3
  linarith

end Strand

end FurtherTheorems.TangleMovie
