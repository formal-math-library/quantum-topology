/-
The class of a simple arc of the thickened half-plane in the stated skein algebra.
-/
import Canon.Lemmas.SLnSkein.CapMove
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnTriangle.ArcStraighten
import Canon.QuantumTrace.SLn.TriangleMap

/-!
# The value of a simple arc of the half-plane

A simple arc whose end that is higher on the wall is also higher in height is isotopic to the
trivial arc of the relations at a wall, so it is its constant times `1` when the states are
conjugate and `0` otherwise.

## Main results

* `Skein.StatedSLnSkein.mk_of_isSimpleArc_of_lt`: the tail is the lower end.
* `Skein.StatedSLnSkein.mk_of_isSimpleArc_of_gt`: the head is the lower end.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open WebPicture SLnTriangle

namespace WebPicture

variable {n : ℕ}

/-- Running an edge backwards reverses the directions of its oriented framed points. -/
theorem framedPoints_comp_one_sub
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun r => (F r).proj) (Icc 0 1)) :
    framedPoints (fun r => F (1 - r)) (Icc 0 1) = reverseDirection (framedPoints F (Icc 0 1)) := by
  have hm : MapsTo (fun r : ℝ => 1 - r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hv : ∀ r ∈ Icc (0 : ℝ) 1, curveVelocity (fun r => F (1 - r)) (Icc 0 1) r =
      (-1 : ℝ) • curveVelocity F (Icc 0 1) (1 - r) := fun r hr =>
    curveVelocity_reparam ((hF _ (hm hr)).mdifferentiableWithinAt (by simp))
      ((hasDerivAt_id' r).const_sub 1).hasDerivWithinAt hm
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one r hr))
  have k₁ : ∀ (a : ℝ) (w : ModelVec), -(a • ((-1 : ℝ) • w)) = a • w := fun a w => by module
  have k₂ : ∀ (b c : ℝ) (u w : ModelVec), b • u + c • ((-1 : ℝ) • w) = b • u + (-c) • w :=
    fun b c u w => by module
  ext ⟨p, v, f⟩
  constructor
  · rintro ⟨r, hr, a, b, c, ha, hb, h⟩
    rw [hv r hr] at h
    cases h
    exact ⟨1 - r, hm hr, a, b, -c, ha, hb, tangentPair_ext rfl (k₁ a _) (k₂ b c _ _)⟩
  · rintro ⟨r, hr, a, b, c, ha, hb, h⟩
    obtain ⟨r', hr', rfl⟩ : ∃ r' ∈ Icc (0 : ℝ) 1, r = 1 - r' := ⟨1 - r, hm hr, by ring⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨hv', hf'⟩ := Prod.mk.injEq _ _ _ _ |>.mp (eq_of_heq h')
    refine ⟨r', hr', a, b, -c, ha, hb, ?_⟩
    rw [hv r' hr']
    refine tangentPair_ext rfl ?_ ?_
    · exact (neg_eq_iff_eq_neg.1 hv').trans
        ((congrArg Neg.neg (k₁ a _)).symm.trans (neg_neg _))
    · exact hf'.trans ((k₂ b (-c) _ _).trans (by rw [neg_neg]; rfl)).symm

/-- The trivial arc drawing run upward is the trivial arc. -/
theorem modelCurve_capPosition_one :
    modelCurve (capPosition 1) (fun _ => upVec) = capEdge := by
  funext r
  show modelCurve (fun r => ((!₂[r - r ^ 2, 1 * (r - 1 / 2)], 1 * (r - 1 / 2)) : ModelVec))
    (fun _ => upVec) r = _
  simp only [one_mul]
  rfl

/-- The trivial arc drawing run downward is the trivial arc run backwards. -/
theorem modelCurve_capPosition_neg_one :
    modelCurve (capPosition (-1)) (fun _ => upVec) = fun r => capEdge (1 - r) := by
  rw [← modelCurve_capPosition_one]
  funext r
  have e : capPosition (-1) r = capPosition 1 (1 - r) := by
    simp only [capPosition]
    ring_nf
  exact congrArg (fun p : ModelVec => (⟨modelPoint p, upVec⟩ :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))) e

/-- The trivial arc drawing run upward is the web of the trivial arc. -/
theorem arcWeb_capPosition_one (h : (1 : ℝ) ≠ 0) (s t : Fin n) :
    (isArcDrawing_capPosition h).arcWeb s t = capWeb s t := by
  refine FramedWeb.ext ?_ ?_ ?_ <;>
    simp only [IsArcDrawing.arcWeb, capWeb, modelCurve_capPosition_one]

/-- The trivial arc drawing run downward has the picture of the downward trivial arc. -/
theorem arcWeb_capPosition_neg_one (h : (-1 : ℝ) ≠ 0) (s t : Fin n) :
    ((isArcDrawing_capPosition h).arcWeb s t).frames = capAtWall false ∧
      ((isArcDrawing_capPosition h).arcWeb s t).states = wallStates ![t, s] := by
  refine ⟨?_, ?_⟩
  · rw [IsArcDrawing.frames_arcWeb, modelCurve_capPosition_neg_one,
      framedPoints_comp_one_sub ((isWebParam_capEdge n).2.1 0).1.1,
      show capAtWall false = reverseDirection (capAtWall true) from rfl, ← frames_capWeb t s]
    show _ = reverseDirection ((⋃ i : Fin 0, _) ∪
      (⋃ _ : Fin 1, framedPoints capEdge (Icc 0 1)))
    rw [iUnion_of_empty, empty_union, iUnion_const]
  · rw [← states_capWeb t s]
    have he : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 =>
        modelCurve (capPosition (-1)) fun _ => upVec) x).proj =
        (endFrame (fun _ : Fin 1 => capEdge) (x.1, !x.2)).proj := fun x => by
      rw [modelCurve_capPosition_neg_one]
      obtain ⟨k, b⟩ := x
      cases b <;> simp [endFrame, endTime]
    funext k
    ext p
    simp only [IsArcDrawing.arcWeb, capWeb, webStates, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨⟨l, b⟩, hp, hb⟩ <;>
      refine ⟨(l, !b), ?_, ?_⟩
    · rw [← hp, he]
    · cases b <;> simpa using hb
    · rw [← hp, he]
      simp
    · cases b <;> simpa using hb

end WebPicture

namespace StatedSLnSkein

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}

/-- A web that is a trivial arc at the wall and nothing else is the constant of the arc or
zero. -/
theorem mk_capAtWall_alone {b : Bool} {i j : Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hf : W.frames = capAtWall b)
    (hv : W.vertices = ∅) (hs : W.states = wallStates ![i, j]) :
    mk halfPlaneOrientation R v W = if i = Fin.rev j then
      (FramedWeb.arcConstant n v i : R) • 1 else 0 := by
  have h := mk_capAtWall (R := R) (v := v) (isWallMove_capAtWall hf hv hs)
  have h1 : mk halfPlaneOrientation R v (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1,
    ← FramedWeb.arcConstant_eq_wallConst] at h
  rw [h, ite_smul, zero_smul]

/-- A simple arc gives an arc drawing with vertical framing and injective projection whose web it
is. -/
theorem exists_isArcDrawing_of_isSimpleArc
    {A B : Set (EuclideanHalfSpace 2)} (hA : A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {s t : Fin n}
    (h : W.IsSimpleArc A B s t) :
    ∃ (g : ℝ → ModelVec) (hg : IsArcDrawing g fun _ => upVec),
      InjOn (fun r => (g r).1) (Icc 0 1) ∧ W = hg.arcWeb s t ∧ modelPoint (g 0) ∈ W.carrier ∧
      modelPoint (g 1) ∈ W.carrier ∧ (modelPoint (g 0)).1 ∈ A ∧ (modelPoint (g 1)).1 ∈ B := by
  obtain ⟨γ, hw, hf, hv, hs, h0, h1, hinj, hup⟩ := h
  obtain ⟨-, hedge, -, -, hemb, -, hheight, -⟩ := hw
  obtain ⟨⟨hsm, -, hli⟩, hint⟩ := hedge 0
  let g : ℝ → ModelVec := fun r => ((γ r).proj.1.1, (γ r).proj.2)
  have hp : ∀ r, modelPoint (g r) = (γ r).proj := fun r => modelPoint_coe _
  have hg : ContDiffOn ℝ ∞ g (Icc 0 1) := by
    refine ContMDiffOn.contDiffOn ((ContMDiff.comp_contMDiffOn (𝓡∂ 2).contMDiff
      (contMDiff_fst.comp_contMDiffOn hsm)).prodMk_space (contMDiff_snd.comp_contMDiffOn hsm))
  have hend : ∀ b, (g (endTime b)).1 0 = 0 := fun b => by
    cases b
    · exact (mem_boundary_halfPlane _).1 (hA h0)
    · exact (mem_boundary_halfPlane _).1 (hB h1)
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (g r).1 0 := fun r _ => (γ r).proj.1.2
  have hvel : ∀ r ∈ Icc (0 : ℝ) 1,
      @Eq ModelVec (curveVelocity γ (Icc 0 1) r) (derivWithin g (Icc 0 1) r) := fun r hr =>
    (curveVelocity_congr (F := modelCurve g fun _ => upVec) hr fun q _ => (hp q).symm).trans
      (curveVelocity_modelCurve ((hg r hr).differentiableWithinAt (by simp)) hpos hr)
  have hne : (γ 0).proj.2 ≠ (γ 1).proj.2 := fun e => by
    have hb : ∀ b, (endFrame (fun _ : Fin 1 => γ) (0, b)).proj.1 ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun b => by
      cases b
      · exact hA h0
      · exact hB h1
    have hcc : connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (γ 0).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (γ 1).proj.1 := by
      have hpre : IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
        have he : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range (halfPoint 0) := by
          ext p
          rw [mem_boundary_halfPlane]
          refine ⟨fun hp0 => ⟨p.1 1, Subtype.ext ?_⟩, ?_⟩
          · rw [coe_halfPoint le_rfl]
            ext k
            fin_cases k <;> simp [hp0]
          · rintro ⟨y, rfl⟩
            simp [coe_halfPoint]
        rw [he]
        refine isPreconnected_range ((𝓡∂ 2).continuous_symm.comp
          ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)))
        fin_cases k <;> simp <;> fun_prop
      rw [hpre.connectedComponentIn (hA h0), hpre.connectedComponentIn (hB h1)]
    simpa using congrArg Prod.snd (hheight (0, false) (0, true) (hb _) (hb _) hcc e)
  have hgd : IsArcDrawing g fun _ => upVec :=
    { smooth := hg
      continuous_framing := continuousOn_const
      ends := hend
      interior := fun r hr => (mem_interior_halfPlane _).1 (hint r hr)
      height_ne := hne
      injOn := fun r hr r' hr' e => hinj hr hr' (Subtype.ext (congrArg Prod.fst e : _))
      independent := fun r hr => by
        obtain ⟨c, hc, hc'⟩ := hup r hr
        have h := LinearIndependent.pair_iff.1 (hli r hr)
        refine LinearIndependent.pair_iff.2 fun a b hab => ?_
        have h' := h a (b / c) (by
          show a • (curveVelocity γ (Icc 0 1) r : ModelVec) + (b / c) • ((γ r).2 : ModelVec) = 0
          rw [hvel r hr, hc']
          refine Eq.trans
            (congrArg (a • derivWithin g (Icc 0 1) r + · : ModelVec → ModelVec) ?_) hab
          show (b / c) • (((0, c) : ModelVec)) = b • ((0, 1) : ModelVec)
          simp [hc.ne'])
        exact ⟨h'.1, by simpa [hc.ne'] using h'.2⟩
      upward := fun _ => ⟨1, one_pos, rfl⟩ }
  choose c hc hc' using hup
  have hframes : W.frames = (hgd.arcWeb s t).frames := by
    rw [hf, hgd.frames_arcWeb]
    show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1, framedPoints γ (Icc 0 1)) = _
    rw [iUnion_of_empty, empty_union, iUnion_const]
    classical
    refine framedPoints_eq_of_framing (F := modelCurve g fun _ => upVec)
      (b := fun r => if hr : r ∈ Icc (0 : ℝ) 1 then c r hr else 1) (a := fun _ => 0)
      (fun r hr => by simp only [dif_pos hr]; exact hc r hr) (fun r _ => (hp r).symm) fun r hr => ?_
    simp only [dif_pos hr]
    refine (hc' r hr).trans ?_
    refine Eq.symm ?_
    exact (congrArg (c r hr • upVec + · : ModelVec → ModelVec) (zero_smul ℝ _)).trans
      (by simp [upVec])
  have he : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 => γ) x).proj =
      (endFrame (fun _ : Fin 1 => modelCurve g fun _ => upVec) x).proj := fun x => (hp _).symm
  have hmem : ∀ b, modelPoint (g (endTime b)) ∈ W.carrier := fun b => by
    refine ⟨⟨(γ (endTime b)).proj, (1 : ℝ) • curveVelocity γ (Icc 0 1) (endTime b),
      (1 : ℝ) • (γ (endTime b)).2 + (0 : ℝ) • curveVelocity γ (Icc 0 1) (endTime b)⟩, ?_,
      (hp _).symm⟩
    rw [hf]
    exact Or.inr (mem_iUnion.2 ⟨0, endTime b, endTime_mem b, 1, 1, 0, one_pos, one_pos, rfl⟩)
  refine ⟨g, hgd, fun r hr r' hr' e => hinj hr hr' (Subtype.ext e), FramedWeb.ext hframes ?_ ?_,
    hmem false, hmem true, by rw [hp]; exact h0, by rw [hp]; exact h1⟩
  · rw [hv]
    simp only [IsArcDrawing.arcWeb, webVertices, he]
  · rw [hs]
    funext k
    simp only [IsArcDrawing.arcWeb, webStates, he]

variable {A B : Set (EuclideanHalfSpace 2)} {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
  {s t : Fin n}

/-- A simple arc whose tail is the lower end, lower on the wall and in height, is isotopic to the
trivial arc with the state `s` below. -/
theorem exists_isotopic_capAtWall_of_lt (hA : A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h : W.IsSimpleArc A B s t)
    (hy : ∀ a ∈ A, ∀ b ∈ B, a.1 1 < b.1 1)
    (hh : ∀ z ∈ W.carrier, ∀ z' ∈ W.carrier, z.1 ∈ A → z'.1 ∈ B → z.2 < z'.2) :
    ∃ W', W.Isotopic W' ∧ W'.frames = capAtWall true ∧ W'.vertices = ∅ ∧
      W'.states = wallStates ![s, t] := by
  obtain ⟨g, hg, hinj, rfl, m0, m1, h0, h1⟩ := exists_isArcDrawing_of_isSimpleArc hA hB h
  have hy' := hy _ h0 _ h1
  rw [hg.coe_fst (t := 0) (left_mem_Icc.2 zero_le_one),
    hg.coe_fst (t := 1) (right_mem_Icc.2 zero_le_one)] at hy'
  have hh' : (g 0).2 < (g 1).2 := hh _ m0 _ m1 h0 h1
  exact ⟨capWeb s t, arcWeb_capPosition_one one_ne_zero s t ▸ hg.isotopic_capPosition hinj
    (ε := 1) (by norm_num) (by linarith) (by linarith) s t, frames_capWeb s t,
    vertices_capWeb s t, states_capWeb s t⟩

/-- A simple arc whose head is the lower end, lower on the wall and in height, is isotopic to the
downward trivial arc with the state `t` below. -/
theorem exists_isotopic_capAtWall_of_gt (hA : A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h : W.IsSimpleArc A B s t)
    (hy : ∀ a ∈ A, ∀ b ∈ B, b.1 1 < a.1 1)
    (hh : ∀ z ∈ W.carrier, ∀ z' ∈ W.carrier, z.1 ∈ A → z'.1 ∈ B → z'.2 < z.2) :
    ∃ W', W.Isotopic W' ∧ W'.frames = capAtWall false ∧ W'.vertices = ∅ ∧
      W'.states = wallStates ![t, s] := by
  obtain ⟨g, hg, hinj, rfl, m0, m1, h0, h1⟩ := exists_isArcDrawing_of_isSimpleArc hA hB h
  have hy' := hy _ h0 _ h1
  rw [hg.coe_fst (t := 0) (left_mem_Icc.2 zero_le_one),
    hg.coe_fst (t := 1) (right_mem_Icc.2 zero_le_one)] at hy'
  have hh' : (g 1).2 < (g 0).2 := hh _ m0 _ m1 h0 h1
  obtain ⟨hf, hs⟩ := arcWeb_capPosition_neg_one (by norm_num : (-1 : ℝ) ≠ 0) s t
  exact ⟨_, hg.isotopic_capPosition hinj (ε := -1) (by norm_num) (by linarith) (by linarith) s t,
    hf, IsArcDrawing.vertices_arcWeb _ s t, hs⟩

/-- **The value of a simple arc whose tail is the lower end**, lower on the wall and in height:
the constant of the trivial arc with the state `s` below, or zero. -/
theorem mk_of_isSimpleArc_of_lt (hA : A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h : W.IsSimpleArc A B s t)
    (hy : ∀ a ∈ A, ∀ b ∈ B, a.1 1 < b.1 1)
    (hh : ∀ z ∈ W.carrier, ∀ z' ∈ W.carrier, z.1 ∈ A → z'.1 ∈ B → z.2 < z'.2) :
    mk halfPlaneOrientation R v W =
      if s = Fin.rev t then (FramedWeb.arcConstant n v s : R) • 1 else 0 := by
  obtain ⟨W', hiso, hf, hv, hs⟩ := exists_isotopic_capAtWall_of_lt hA hB h hy hh
  exact (mk_eq_of_isotopic hiso).trans (mk_capAtWall_alone hf hv hs)

/-- **The value of a simple arc whose head is the lower end**, lower on the wall and in height:
the constant of the trivial arc with the state `t` below, or zero. -/
theorem mk_of_isSimpleArc_of_gt (hA : A ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (h : W.IsSimpleArc A B s t)
    (hy : ∀ a ∈ A, ∀ b ∈ B, b.1 1 < a.1 1)
    (hh : ∀ z ∈ W.carrier, ∀ z' ∈ W.carrier, z.1 ∈ A → z'.1 ∈ B → z'.2 < z.2) :
    mk halfPlaneOrientation R v W =
      if t = Fin.rev s then (FramedWeb.arcConstant n v t : R) • 1 else 0 := by
  obtain ⟨W', hiso, hf, hv, hs⟩ := exists_isotopic_capAtWall_of_gt hA hB h hy hh
  exact (mk_eq_of_isotopic hiso).trans (mk_capAtWall_alone hf hv hs)

end StatedSLnSkein

end Skein

end
