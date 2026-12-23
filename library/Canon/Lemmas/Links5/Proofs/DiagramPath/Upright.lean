import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Existence
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PathGraph

/-!
# Arcs that are vertical near the faces

An arc of a ribbon diagram over the plane, seen in space, is vertical near a free end, over a point
of the object on the face. Near a common end two such arcs run through the same framed points.

## Main definitions

* `Links5.DiagramPath.IsUprightAt`: the arc is vertical near an end over a point of an object.

## Main statements

* `Links5.DiagramPath.IsUprightAt.eventually_exists_eq`
* `Links5.DiagramPath.isUprightAt_of_fits`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

/-- The vertical unit vector. -/
def up : Point := EuclideanSpace.single 1 1

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane}

/-- The sense in which an arc leaves a face into the slab. -/
def inward (y : Fin X.size ⊕ Fin Y.size) : ℝ := if y.isRight then -1 else 1

/-- At the end `b` an arc with the velocity `v` is vertical over a point of an object, with its
framing, and leaves the face. -/
structure IsUprightAt (e : ℝ → Point × Point) (v : ℝ → Point) (b : Fin 2)
    (y : Fin X.size ⊕ Fin Y.size) : Prop where
  apply_end : e ((b : ℕ) : ℝ) = objectData y
  vertical : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∃ g : ℝ, e t = objectData y + (g • up, 0)
  leaves : 0 < inward y * ((if b = 1 then -1 else 1) * v ((b : ℕ) : ℝ) 1)

namespace IsUprightAt

variable {e e' : ℝ → Point × Point} {v v' : ℝ → Point} {b : Fin 2} {y : Fin X.size ⊕ Fin Y.size}

/-- Near the end the velocities are vertical and point into the slab or out of it, as at the end. -/
theorem eventually_velocity (h : IsUprightAt e v b y)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (e u).1) (v t) (Icc 0 1) t)
    (hv : ContinuousOn v (Icc 0 1)) : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      ∃ c : ℝ, 0 < inward y * ((if b = 1 then -1 else 1) * c) ∧ v t = c • up := by
  have h1 : ContinuousOn (fun t => inward y * ((if b = 1 then -1 else 1) * v t 1)) (Icc 0 1) := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hv
    exact continuousOn_const.mul (continuousOn_const.mul this)
  filter_upwards [eventually_eventually_nhdsWithin.2 h.vertical, self_mem_nhdsWithin,
    (h1 _ (arcEnd_mem_Icc b)).eventually (lt_mem_nhds h.leaves)] with t ht htI hpos
  refine ⟨v t 1, hpos, ?_⟩
  have hz : ∀ j : Fin 3, j ≠ 1 → v t j = 0 := fun j hj => by
    have hj' := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t (hd t htI)
    refine (uniqueDiffOn_Icc one_pos t htI).eq_deriv _ hj'
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) ((objectData y).1 j)).congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [ht] with u ⟨g, hg⟩
      simp [hg, up, hj]
    · obtain ⟨g, hg⟩ := ht.self_of_nhdsWithin htI
      simp [hg, up, hj]
  ext j
  fin_cases j
  · simpa [up] using hz 0 (by decide)
  · simp [up]
  · simpa [up] using hz 2 (by decide)

/-- Near a common end two arcs run through the same framed points in the same direction. -/
theorem eventually_exists_eq (h : IsUprightAt e v b y) (h' : IsUprightAt e' v' b y)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (e u).1) (v t) (Icc 0 1) t)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (e' u).1) (v' t) (Icc 0 1) t)
    (hv : ContinuousOn v (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, (e t).1 1 ∈ Icc (-1 : ℝ) 1)
    (hin' : ∀ t ∈ Ioo (0 : ℝ) 1, (e' t).1 1 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∃ t' ∈ Icc (0 : ℝ) 1, e' t' = e t ∧
      ∃ k : ℝ, 0 < k ∧ v t = k • v' t' := by
  have hb := arcEnd_mem_Icc b
  have hc : ∀ {e : ℝ → Point × Point} {v : ℝ → Point},
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (e u).1) (v t) (Icc 0 1) t) →
      ContinuousOn (fun t => inward y * (e t).1 1) (Icc 0 1) := fun hd =>
    continuousOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
      fun t ht => (hd t ht).continuousWithinAt)
  have hy : inward y * (objectData y).1 1 = -1 := by
    rw [objectData_eq]
    rcases y with i | j <;> simp [inward]
  obtain ⟨c, hseg, hcI⟩ : ∃ c, uIcc ((b : ℕ) : ℝ) c ⊆ {t | (∃ g : ℝ, e' t = objectData y +
      (g • up, 0)) ∧ (∃ c : ℝ, 0 < inward y * ((if b = 1 then -1 else 1) * c) ∧ v' t = c • up) ∧
        t ∈ Icc (0 : ℝ) 1} ∧ c ∈ Ioo (0 : ℝ) 1 := by
    have hne : (𝓝[Ioo (0 : ℝ) 1] ((b : ℕ) : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo zero_ne_one])
    have hu : Tendsto (fun c => uIcc ((b : ℕ) : ℝ) c) (𝓝[Icc 0 1] ((b : ℕ) : ℝ))
        (𝓝[Icc 0 1] ((b : ℕ) : ℝ)).smallSets :=
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin hb)).uIcc tendsto_id
    exact (((hu.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).eventually
      (eventually_smallSets_subset.2 (h'.vertical.and ((h'.eventually_velocity hd' hv').and
        self_mem_nhdsWithin)))).and self_mem_nhdsWithin).exists
  have hlim : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), inward y * (e t).1 1 < inward y * (e' c).1 1 := by
    refine (hc hd _ hb).eventually (gt_mem_nhds ?_)
    show inward y * (e ((b : ℕ) : ℝ)).1 1 < _
    rw [h.apply_end, hy]
    have := hin' c hcI
    rcases y with i | j <;> simp [inward] <;> [exact this.1; exact this.2]
  filter_upwards [hlim, h.vertical, h.eventually_velocity hd hv, self_mem_nhdsWithin] with t ht
    ⟨g, hg⟩ ⟨a, ha, hva⟩ htI
  have hlow : -1 ≤ inward y * (e t).1 1 := by
    have := hin t htI
    rcases y with i | j <;> simp [inward] <;> [exact this.1; exact this.2]
  obtain ⟨t', ht', he⟩ := intermediate_value_uIcc
    ((hc hd').mono fun u hu => (hseg hu).2.2) (Icc_subset_uIcc
      (show inward y * (e t).1 1 ∈ Icc (inward y * (e' ((b : ℕ) : ℝ)).1 1) (inward y * (e' c).1 1)
        from ⟨by rwa [h'.apply_end, hy], ht.le⟩))
  obtain ⟨⟨g', hg'⟩, ⟨a', ha', hva'⟩, htI'⟩ := hseg ht'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'
  refine ⟨t', htI', ?_, a / a', ?_, ?_⟩
  · have hi : inward y ≠ 0 := by rcases y with i | j <;> simp [inward]
    have := mul_left_cancel₀ hi he
    rw [hg, hg'] at this ⊢
    simp [up] at this
    rw [this]
  · rw [← mul_assoc] at ha ha'
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul ha.ne') with h0 | h0
    · exact div_pos_of_neg_of_neg (neg_of_mul_pos_right ha h0.le) (neg_of_mul_pos_right ha' h0.le)
    · exact div_pos (pos_of_mul_pos_right ha h0.le) (pos_of_mul_pos_right ha' h0.le)
  · rw [hva, hva', smul_smul, div_mul_cancel₀ _ ha0]

end IsUprightAt

section Stage

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {T U : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of an object are apart also after vertical moves of at most the length one. -/
theorem eq_of_objectData_eq {y y' : Fin X.size ⊕ Fin Y.size} {g : ℝ} (hg : g ∈ Icc (-1 : ℝ) 1)
    (h : (objectData y).1 = (objectData y').1 + g • up) : y = y' := by
  have h0 := congrArg (fun x : Point => x 0) h
  have h1 := congrArg (fun x : Point => x 1) h
  have h2 := congrArg (fun x : Point => x 2) h
  rcases y with i | i <;> rcases y' with j | j <;>
    simp [objectData, RibbonGraphCategory.cubePoint, up] at h0 h1 h2
  · exact congrArg _ (X.injective_proj (by ext k; fin_cases k <;> assumption))
  · linarith [hg.1]
  · linarith [hg.2]
  · exact congrArg _ (Y.injective_proj (by ext k; fin_cases k <;> assumption))

/-- At a face the arcs of a diagram seen in space are vertical. -/
theorem isUprightAt_of_fits (h : Fits T U loop edge square) {i : Fin T.graph.numEdges} {b : Fin 2}
    {y : Fin X.size ⊕ Fin Y.size}
    (hy : (edge i ((b : ℕ) : ℝ)).1 = stopPoint T square (.inr y)) {v : ℝ → Point}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => (edge i u).1) (v t) (Icc 0 1) t) :
    IsUprightAt (edge i) v b y := by
  have hb := arcEnd_mem_Icc b
  obtain ⟨a, ha, -, -, hl⟩ := h.exists_stop i b
  obtain rfl := h.stopPoint_injective (ha.symm.trans hy)
  refine ⟨hl.1, ?_, ?_⟩
  swap
  · have := hl.2
    rwa [endVelocity, (hd _ hb).derivWithin (uniqueDiffOn_Icc one_pos _ hb), PiLp.smul_apply,
      smul_eq_mul] at this
  obtain ⟨-, eE, -, -, -, -, -, h5, -⟩ := h
  obtain ⟨η, hη⟩ := U.collar
  have hη' : U.IsCollarWidth η := hη
  -- near the end the arc is near no vertical line over another point
  have hfar : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∀ y', y' ≠ y → ∀ g ∈ Icc (-1 : ℝ) 1,
      (edge i t).1 ≠ (objectData y').1 + g • up := by
    refine eventually_all.2 fun y' => ?_
    by_cases hne : y' = y
    · exact Eventually.of_forall fun t h => absurd hne h
    have hC : IsClosed ((fun g : ℝ => (objectData y').1 + g • up) '' Icc (-1 : ℝ) 1) :=
      (isCompact_Icc.image (by fun_prop)).isClosed
    have hm : (edge i ((b : ℕ) : ℝ)).1 ∉ (fun g : ℝ => (objectData y').1 + g • up) ''
        Icc (-1 : ℝ) 1 := by
      rintro ⟨g, hg, e⟩
      exact hne (eq_of_objectData_eq hg (hy.symm.trans e.symm)).symm
    filter_upwards [(hd _ hb).continuousWithinAt.eventually (hC.isOpen_compl.mem_nhds hm)]
      with t ht _ g hg e
    exact ht ⟨g, hg, e.symm⟩
  have hface : ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), 1 - 2 * η < |(edge i t).1 1| := by
    have habs := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
    refine (habs.continuousAt.comp_continuousWithinAt (hd _ hb).continuousWithinAt).eventually
      (lt_mem_nhds ?_)
    show _ < |(edge i ((b : ℕ) : ℝ)).1 1|
    rw [hl.1, objectData_eq]
    rcases y with j | j <;> simp [hη'.1]
  filter_upwards [hfar, hface, self_mem_nhdsWithin] with t ht hf htI
  have hc : ∀ (Z : SkeinObject V (𝓡 2) Plane) (j : Fin Z.size) (a : ℝ),
      U.IsOverPoint Z j (.inr (eE i)) t → edge i t =
        (RibbonGraphCategory.cubePoint ((Z.point j).proj, a),
          Canon.Skein.SlabDiagram.spaceLinear ((Z.point j).2, (0 : ℝ))) +
          ((2 * ((U.graph.curve (.inr (eE i)) t).2 - a)) • up, 0) := by
    rintro Z j a ⟨hp, hf, -⟩
    rw [← h5 i t htI]
    refine Prod.ext ?_ ?_
    · show RibbonGraphCategory.cubePoint (U.graph.curve (.inr (eE i)) t) = _
      ext k
      fin_cases k <;> simp [RibbonGraphCategory.cubePoint, up, hp]
      ring
    · exact (DFunLike.congr_fun (mfderiv_cubePoint _) _).trans
        ((congrArg Canon.Skein.SlabDiagram.spaceLinear hf).trans (add_zero _).symm)
  have hh : (U.graph.curve (.inr (eE i)) t).2 ∉ Ioo η (1 - η) := fun hm => by
    have e : (edge i t).1 1 = 2 * (U.graph.curve (.inr (eE i)) t).2 - 1 := by
      rw [← h5 i t htI]
      exact cubePoint_one _
    rw [e] at hf
    exact hf.not_ge (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  rcases hη'.exists_isOverPoint (.inr (eE i)) htI hh with ⟨hm, j, hj⟩ | ⟨hm, j, hj⟩
  · have e := hc X j 0 hj
    obtain rfl : .inl j = y := by
      by_contra hne
      exact ht _ hne _ ⟨by linarith [hm.1], by linarith [hm.2, hη'.2.1]⟩ (congrArg Prod.fst e)
    exact ⟨_, e⟩
  · have e := hc Y j 1 hj
    obtain rfl : .inr j = y := by
      by_contra hne
      exact ht _ hne _ ⟨by linarith [hm.1, hη'.2.1], by linarith [hm.2]⟩ (congrArg Prod.fst e)
    exact ⟨_, e⟩

end Stage

end Links5.DiagramPath
