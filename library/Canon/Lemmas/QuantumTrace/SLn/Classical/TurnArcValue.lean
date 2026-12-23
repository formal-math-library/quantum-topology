/-
The value at q = 1 of an upward arc which returns to its side of a triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalArcsValue
import Canon.Lemmas.Skein.SLnTriangle.ArcPush
import Canon.Lemmas.Skein.SLnTriangle.ArcValue
import Canon.Lemmas.Surface.IdealTriangulation.SideHalfPlane

/-!
# The value of a returning arc

An arc of a triangle from a side to the same side is the image of an arc of the half-plane under
the model of that side.  When its end which is higher on the wall is also higher in height, it is
therefore the image of a trivial arc; otherwise its two ends first exchange their heights.  So at
`q = 1` it is a sign or zero, the entry of the matrix of its piece.

## Main statement

* `Skein.hasTurnValue_of_exchange`: the value, given the exchange of ends.
-/

open scoped Manifold ContDiff Topology
open Set Surface Surface.IdealTriangulation Skein.RiseArcs Skein.WebPicture

noncomputable section

namespace Skein

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {n : ℕ}

/-- The constant of a trivial arc at `q = 1`. -/
theorem arcConstant_one_pow {R : Type*} [CommRing R] (i : Fin n) :
    (FramedWeb.arcConstant n ((1 : Rˣ) ^ n) i : R) = (-1) ^ (i.rev : ℕ) := by
  simp [FramedWeb.arcConstant, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]

namespace RiseArcs

/-- A point of the web of one arc over the end `b` is at the height of that end. -/
theorem height_eq_of_mem_carrier {γ : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ}
    {above : Fin 1 → Fin 1 → Prop} (hγ : IsArcs (𝓡∂ 2) γ)
    (h : IsSeparated (𝓡∂ 2) γ η above) (s : Fin 1 → Bool → Fin n) {z : D × ℝ}
    (hz : z ∈ (riseWeb hγ h s).carrier) {b : Bool} (hb : z.1 = γ 0 (endTime b)) :
    z.2 = η 0 (endTime b) := by
  obtain ⟨x, hx, rfl⟩ := hz
  simp only [riseWeb, webFrames, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or] at hx
  obtain ⟨j, t, ht, p, q, r, hp, hq, rfl⟩ := hx
  obtain rfl := Subsingleton.elim j 0
  obtain rfl := hγ.injOn 0 ht (endTime_mem b) hb
  rfl

/-- The image of the lift of an arc by the thickening of a map is the lift of the image arc. -/
theorem pushWeb_riseWeb {ψ : EuclideanHalfSpace 2 → D}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hP : SLnTriangle.IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ))) {m : ℕ}
    {δ : Fin m → ℝ → EuclideanHalfSpace 2} {γ : Fin m → ℝ → D} {η : Fin m → ℝ → ℝ}
    {above above' : Fin m → Fin m → Prop} (hδ : IsArcs (𝓡∂ 2) δ)
    (h : IsSeparated (𝓡∂ 2) δ η above) (hγ : IsArcs (𝓡∂ 2) γ)
    (h' : IsSeparated (𝓡∂ 2) γ η above') (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ψ (δ j t) = γ j t)
    (s : Fin m → Bool → Fin n) : hP.pushWeb (riseWeb hδ h s) = riseWeb hγ h' s := by
  have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (SLnTriangle.IsPushMap.pushCurve (I' := 𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ))
        (verticalCurve (𝓡∂ 2) (δ j) (η j)) t).proj =
      (verticalCurve (𝓡∂ 2) (γ j) (η j) t).proj := fun j t ht => Prod.ext (he j t ht) rfl
  have hend : ∀ x, (endFrame (fun j => SLnTriangle.IsPushMap.pushCurve (I' := 𝓡∂ 2)
      (Prod.map ψ (id : ℝ → ℝ)) (verticalCurve (𝓡∂ 2) (δ j) (η j))) x).proj =
      (endFrame (fun j => verticalCurve (𝓡∂ 2) (γ j) (η j)) x).proj := fun x =>
    hproj _ _ (endTime_mem x.2)
  have he0 : (fun i : Fin 0 => SLnTriangle.IsPushMap.pushCurve (I' := 𝓡∂ 2)
      (Prod.map ψ (id : ℝ → ℝ))
      ((Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (EuclideanHalfSpace 2 × ℝ)) i)) = Fin.elim0 := funext fun i => i.elim0
  refine FramedWeb.ext ((hP.webFrames_push (isWebParam (n := n) hδ h.isApart)).symm.trans ?_) ?_ ?_
  · rw [he0]
    refine congrArg (_ ∪ ·) (iUnion_congr fun j => framedPoints_eq_of_framing (a := fun _ => 0)
      (fun _ _ => one_pos) (hproj j) fun t ht => ?_)
    show mfderiv _ _ (Prod.map ψ (id : ℝ → ℝ)) (δ j t, η j t) ((0, 1) : _ × ℝ) = _
    rw [mfderiv_prodMap (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    refine Eq.trans (b := ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))
      (Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (δ j t))) rfl) ?_
    simp
    rfl
  · refine (hP.webVertices_push _).symm.trans ?_
    simp only [riseWeb, webVertices, hend]
  · refine (hP.webStates_push _ _).symm.trans (funext fun k => ?_)
    ext p
    show (_ ∧ ∃ x, _ ∧ _) ↔ (_ ∧ ∃ x, _ ∧ _)
    simp only [hend]

end RiseArcs

variable {oD : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E}

omit [IsManifold (𝓡∂ 2) ∞ D] in
/-- Both ends of an arc between two points of one side lie on the wall of that side. -/
theorem endWall_eq_edgeSet (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {γ : Fin 1 → ℝ → D} {f : F} {a : Fin 3} {u v : ℝ} (h0 : τ.IsSidePoint f a u (γ 0 0))
    (h1 : τ.IsSidePoint f a v (γ 0 1)) (p : Fin 1 × Bool) :
    endWall (𝓡∂ 2) γ p = τ.edgeSet (τ.side f a) := by
  obtain ⟨j, b⟩ := p
  obtain rfl := Subsingleton.elim 0 j
  cases b
  · obtain ⟨x, hx, -, hxe⟩ := h0
    exact connectedComponentIn_boundary_eq (isBoundaryEdge_of_injective hsep _)
      (hxe ▸ τ.faceMap_mem_edgeSet hx)
  · obtain ⟨x, hx, -, hxe⟩ := h1
    exact connectedComponentIn_boundary_eq (isBoundaryEdge_of_injective hsep _)
      (hxe ▸ τ.faceMap_mem_edgeSet hx)

/-- An arc between two points of one side of a face is the image of an arc of the half-plane
under the model of the side. -/
theorem exists_sideArc (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) {γ : Fin 1 → ℝ → D}
    (hγ : IsArcs (𝓡∂ 2) γ) {f : F} {a : Fin 3} {u v : ℝ} (h0 : τ.IsSidePoint f a u (γ 0 0))
    (h1 : τ.IsSidePoint f a v (γ 0 1)) :
    ∃ (ψ : EuclideanHalfSpace 2 → D) (δ : Fin 1 → ℝ → EuclideanHalfSpace 2),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ halfPlaneOrientation.Preserves oD ψ ∧
      SLnTriangle.IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ)) ∧ IsArcs (𝓡∂ 2) δ ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ψ (δ j t) = γ j t) ∧
      (u < v → (δ 0 1).1 1 < (δ 0 0).1 1) ∧ (v < u → (δ 0 0).1 1 < (δ 0 1).1 1) ∧ u ≠ v := by
  obtain ⟨ψ, χ, hψ, ho, hinj, hbd, hord, hχ⟩ := hτ.exists_sideModel hsep f a
  have hmem : ∀ {w : ℝ} {p : D}, τ.IsSidePoint f a w p →
      p ∈ τ.faceSet f ∧ p ∈ τ.edgeSet (τ.side f a) := by
    rintro w _ ⟨x, hx, -, rfl⟩
    exact ⟨mem_range_self x, τ.faceMap_mem_edgeSet hx⟩
  have hface : ∀ t ∈ Icc (0 : ℝ) 1, γ 0 t ∈ τ.faceSet f := fun t ht =>
    ((isPreconnected_Icc.image _ (hγ.contMDiffOn 0).continuousOn).subset_isClopen
      ⟨isClosed_faceSet_of_injective hsep f, isOpen_faceSet_of_injective hsep f⟩
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), (hmem h0).1⟩) (mem_image_of_mem _ ht)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      ψ (χ (γ 0 t)) = γ 0 t ∧ ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ (γ 0 t) := fun t ht =>
    hχ _ (hface t ht) fun hb => by
      rcases (hγ.mem_boundary_iff 0 t ht).1 hb with rfl | rfl
      exacts [(hmem h0).2, (hmem h1).2]
  have hsmooth : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => χ (γ j t)) (Icc 0 1) := fun j t ht =>
    Subsingleton.elim 0 j ▸ (hs t ht).2.comp_contMDiffWithinAt t (hγ.contMDiffOn 0 t ht)
  have he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ψ (χ (γ j t)) = γ j t := fun j t ht =>
    Subsingleton.elim 0 j ▸ (hs t ht).1
  refine ⟨ψ, fun j t => χ (γ j t), hψ, ho, SLnTriangle.isPushMap_prodMap_halfPlane hψ hinj ho hbd,
    ⟨hsmooth, fun j t ht hz => hγ.velocity_ne_zero j t ht ?_,
      fun j t ht t' ht' e => hγ.injOn j ht ht' (by
        rw [← he j t ht, ← he j t' ht']
        exact congrArg ψ e),
      fun j t ht => ?_⟩, he, fun huv => ?_, fun huv => ?_, fun huv => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one t ht)
    rw [← mfderivWithin_congr (fun r hr => he j r hr) (he j t ht)]
    refine (mfderiv_comp_mfderivWithin t (hψ.mdifferentiableAt (by simp))
      ((hsmooth j t ht).mdifferentiableWithinAt (by simp)) hu).trans ?_
    rw [hz]
    exact ContinuousLinearMap.comp_zero _
  · rw [← hγ.mem_boundary_iff j t ht, mem_boundary_halfPlane, ← hbd, he j t ht]
  · exact (hord _ _ u v (by rwa [he 0 0 (left_mem_Icc.2 zero_le_one)])
      (by rwa [he 0 1 (right_mem_Icc.2 zero_le_one)])).1 huv
  · exact (hord _ _ v u (by rwa [he 0 1 (right_mem_Icc.2 zero_le_one)])
      (by rwa [he 0 0 (left_mem_Icc.2 zero_le_one)])).1 huv
  · subst huv
    exact zero_ne_one (hγ.injOn 0 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (h0.eq h1))

/-- A returning arc whose end which is higher on the wall is also higher in height has the entry
of the matrix of its piece as value. -/
theorem mk_riseWeb_turn_of_order (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (y : τ.smallVertices n → Rˣ)
    {γ : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ} {above : Fin 1 → Fin 1 → Prop}
    (hγ : IsArcs (𝓡∂ 2) γ) (h : IsSeparated (𝓡∂ 2) γ η above) (s : Fin 1 → Bool → Fin n)
    {f : F} {a : Fin 3} {u v : ℝ} (h0 : τ.IsSidePoint f a u (γ 0 0))
    (h1 : τ.IsSidePoint f a v (γ 0 1)) (hord : u < v ↔ η 0 1 < η 0 0) :
    StatedSLnSkein.mk oD R ((1 : Rˣ) ^ n) (riseWeb hγ h s) =
      (SnakePaths.pieceMatrix (fun f b => y (τ.smallVertex f b))
        (((f, a), u), ((f, a), v)) (s 0 false) (s 0 true) : R) • 1 := by
  obtain ⟨ψ, δ, hψ, ho, hP, hδ, he, hlt, hgt, huv⟩ := exists_sideArc hτ hsep hγ h0 h1
  have hwall := endWall_eq_edgeSet hsep h0 h1
  have hne : η 0 0 ≠ η 0 1 :=
    h.end_ne (0, false) (0, true) (by simp) ((hwall _).trans (hwall _).symm)
  have hS : IsSeparated (𝓡∂ 2) δ η above :=
    ⟨h.contDiffOn, fun j j' hjj => absurd (Subsingleton.elim j j') hjj, h.lt_of_above,
      fun p q hpq _ => h.end_ne p q hpq ((hwall p).trans (hwall q).symm)⟩
  have hA : ∀ b, ({δ 0 (endTime b)} : Set (EuclideanHalfSpace 2)) ⊆
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun b => singleton_subset_iff.2
    ((hδ.mem_boundary_iff 0 _ (endTime_mem b)).2 (by cases b <;> simp [endTime]))
  have harc := isSimpleArc_riseWeb hδ hS s (A := {δ 0 (endTime false)})
    (B := {δ 0 (endTime true)}) rfl rfl
  rw [← pushWeb_riseWeb hψ hP hδ hS hγ h he s, SnakePaths.pieceMatrix_turn]
  rcases lt_or_gt_of_ne huv with huv | huv
  · obtain ⟨W', hiso, hf, hv, hst⟩ := StatedSLnSkein.exists_isotopic_capAtWall_of_gt
      (hA false) (hA true) harc
      (by rintro _ rfl _ rfl; exact hlt huv) (fun z hz z' hz' e e' => by
        rw [height_eq_of_mem_carrier hδ hS s hz (b := false) e,
          height_eq_of_mem_carrier hδ hS s hz' (b := true) e']
        exact hord.1 huv)
    rw [StatedSLnSkein.mk_eq_of_isotopic (hP.pushWeb_isotopic hiso),
      StatedSLnSkein.mk_pushWeb_capAtWall hψ ho hP hf hv hst, arcConstant_one_pow, if_pos huv,
      one_mul]
    split_ifs with e
    · rw [e, Fin.rev_rev]
    · rw [zero_smul]
  · have hh : η 0 0 < η 0 1 := lt_of_le_of_ne (not_lt.1 fun e => huv.not_gt (hord.2 e)) hne
    obtain ⟨W', hiso, hf, hv, hst⟩ := StatedSLnSkein.exists_isotopic_capAtWall_of_lt
      (hA false) (hA true) harc
      (by rintro _ rfl _ rfl; exact hgt huv) (fun z hz z' hz' e e' => by
        rw [height_eq_of_mem_carrier hδ hS s hz (b := false) e,
          height_eq_of_mem_carrier hδ hS s hz' (b := true) e']
        exact hh)
    rw [StatedSLnSkein.mk_eq_of_isotopic (hP.pushWeb_isotopic hiso),
      StatedSLnSkein.mk_pushWeb_capAtWall hψ ho hP hf hv hst, arcConstant_one_pow,
      if_neg huv.not_gt, SnakePaths.signPow_one, SnakePaths.neg_one_pow_rev]
    by_cases e : s 0 true = (s 0 false).rev
    · rw [if_pos (by rw [e, Fin.rev_rev]), if_pos e]
    · rw [if_neg (fun e' => e (by rw [e', Fin.rev_rev])), if_neg e, zero_smul]

/-- **The value of a returning arc**, given the exchange of ends. -/
theorem hasTurnValue_of_exchange (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (y : τ.smallVertices n → Rˣ)
    (hX : HasEndExchange n oD R ((1 : Rˣ) ^ n) (IsTransverseArc (D := D))) :
    HasTurnValue n oD R τ y := by
  intro γ η above hγ h s f a u v htr h0 h1
  by_cases hord : u < v ↔ η 0 1 < η 0 0
  · exact mk_riseWeb_turn_of_order hτ hsep y hγ h s h0 h1 hord
  have hwall := endWall_eq_edgeSet hsep h0 h1
  have hne : η 0 0 ≠ η 0 1 :=
    h.end_ne (0, false) (0, true) (by simp) ((hwall _).trans (hwall _).symm)
  have hS : IsSeparated (𝓡∂ 2) γ (fun j t => η j 0 + η j 1 - η j t) fun _ _ => False :=
    ⟨fun j => contDiffOn_const.sub (h.contDiffOn j),
      fun j j' hjj => absurd (Subsingleton.elim j j') hjj, fun _ _ => False.elim,
      fun ⟨j, b⟩ ⟨j', b'⟩ hpq e he => h.end_ne _ _ hpq e (by
        obtain rfl := Subsingleton.elim j j'
        linarith)⟩
  have hfalse : IsSeparated (𝓡∂ 2) γ η fun _ _ => False :=
    ⟨h.contDiffOn, fun j j' hjj => absurd (Subsingleton.elim j j') hjj, fun _ _ => False.elim,
      h.end_ne⟩
  rw [show riseWeb hγ h s = riseWeb hγ hfalse s from rfl]
  obtain ⟨e, he⟩ : ∃ e : Bool, η 0 (endTime e) < η 0 (endTime !e) := by
    rcases lt_or_gt_of_ne hne with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  rw [hX hγ hfalse hS (0, e) (0, !e) (fun j => Subsingleton.elim 0 j ▸ htr)
    ⟨(hwall _).trans (hwall _).symm, fun h' => ?_, he, fun d _ h' => ?_, fun p q _ => ?_⟩ s]
  · refine mk_riseWeb_turn_of_order hτ hsep y hγ hS s h0 h1 ?_
    simp only [add_sub_cancel_left, add_sub_cancel_right]
    rcases lt_or_gt_of_ne hne with e | e
    · exact iff_of_true (by simpa [e.not_gt] using hord) e
    · exact iff_of_false (by simpa [e] using hord) e.not_gt
  · have := hγ.injOn 0 (endTime_mem e) (endTime_mem !e) h'
    cases e <;> simp [endTime] at this
  · obtain ⟨j, b⟩ := d
    obtain rfl := Subsingleton.elim 0 j
    simp only [RiseArcs.endHeight] at h'
    cases e <;> cases b <;> simp [endTime] at h'
  · obtain ⟨j, b⟩ := p
    obtain ⟨j', b'⟩ := q
    obtain rfl := Subsingleton.elim 0 j
    obtain rfl := Subsingleton.elim 0 j'
    cases e <;> cases b <;> cases b' <;>
      simp [RiseArcs.endHeight, endTime]

end Skein
