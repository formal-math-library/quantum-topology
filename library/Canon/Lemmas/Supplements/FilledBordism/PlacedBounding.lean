/-
A bounding 4-manifold whose boundary has three parts is a bordism with coloured boundary.
-/
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.Supplements.FilledBordism.BandWhole
import Canon.Lemmas.Supplements.FilledBordism.CutRegion
import Canon.Lemmas.Supplements.FilledBordism.WallFace
import Canon.Lemmas.FurtherNotions.FilledBordism.CornerManifold
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledSurface

/-!
# Bounding 4-manifolds among the bordisms with coloured boundary

Let the boundary of a compact oriented 4-manifold consist of an incoming, a middle and an outgoing
part.  The 4-manifold is a bordism between the outer parts with the middle part as its coloured
boundary, once it has corners where the parts meet.

## Main definitions

* `Supplements.IsPart o A oS ι`: the map `ι` identifies a 3-manifold with the part `A` of another.

## Main results

* `Supplements.exists_placed_bounding`: the bordism.
-/

open Bundle Module Set Function Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB FurtherNotions
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- The outer intervals in one direction of a band. -/
theorem ends_of_eq_aroundZeroSteps {k : ℕ} (hk : k ≠ 0) {I : IntSimplex k 0}
    (h : I = aroundZeroSteps k) (s : ExtSimplex 0) :
    I.a 0 s = -2 ∧ I.b 0 s = -1 ∧ I.a (Fin.last k) s = 1 ∧ I.b (Fin.last k) s = 2 := by
  have hk' : Fin.last k ≠ 0 := fun h => hk (congrArg Fin.val h)
  subst h
  simp [aroundZeroSteps, hk']

variable {K S : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 3) K]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 3) S]

/-- The map `ι` identifies the oriented 3-manifold `S` with the part `A` of the oriented 3-manifold
`K`. -/
structure IsPart [IsManifold (𝓡∂ 3) 1 K] (o : Manifold.Orientation (𝓡∂ 3) K) (A : Set K)
    [IsManifold (𝓡∂ 3) 1 S] (oS : Manifold.Orientation (𝓡∂ 3) S) (ι : S → K) : Prop where
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι
  injective : Injective ι
  range_eq : range ι = A
  preserves : oS.Preserves o ι

variable [IsManifold (𝓡∂ 3) ∞ K] [IsManifold (𝓡∂ 3) ∞ S] {o : Manifold.Orientation (𝓡∂ 3) K}
  {oS : Manifold.Orientation (𝓡∂ 3) S} {ι : S → K} {w₀ w₁ : K → ℝ}
  {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}

section Faces

variable {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {W : Bounding (𝓡∂ 3) K o} {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 3)) V]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ V] {oV : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 3)) V}
  {k : W.carrier → V} {κ : ℝ × K → V} {f u : V → ℝ} {r : ℕ} {v : V → Fin r → ℝ} {a b s t : ℝ}
  {hF : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4}
  {L : Fin 1 → SimplexCategory} {C : (((filledBord E).obj (1 : ℕ)).obj (op L)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 L))) _⦋0⦌}
  (hside : IsSide W oV k κ f) (hu : IsCornerHeight κ w₀ w₁ u) (hv : ∀ x, extendZero r (v x) 0 = f x)
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    L).app (op ⦋0⦌) C = p)
  (h : IsBand hF φ (p.1.2 0) oV v u a b)

include hside hu hv hC h

/-- The first part of the boundary is the lower face. -/
theorem IsBand.isFace_lower (hw : IsSidePair (𝓡∂ 3) w₀ w₁) (hS : IsPart o {p | w₀ p ≤ 0} oS ι)
    (hc : height p 0 s = -(3 / 2)) (hd : height p (Fin.last _) t = -(3 / 2)) (ha : a < -(3 / 2))
    (hb : -(3 / 2) < b) : IsFace (positiveFrames hφ C s t) univ (fun v => v.2 3) oS fun x =>
      bandMap v u (κ (-w₀ (ι x), ι x)) := by
  have hκ := hside.isLocalDiffeomorph_collar.contMDiff
  refine h.isFace_wall hC hc hd ha hb hκ hside.injective_collar hS.contMDiff hS.injective rfl
    hw.contMDiff₀ (fun x => hS.range_eq.subset ⟨x, rfl⟩) (one_mul 1) ?_
    (fun q hq => (hu.eq₀ q hq).trans (one_mul _).symm) ?_
  · simpa only [one_mul] using preserves_collar_comp (hκ.mdifferentiable (by simp))
      hside.reverses_collar (hS.contMDiff.mdifferentiable (by simp)) hS.preserves
  · simp only [hv]
    exact (range_comp (fun x => κ (-w₀ x, x)) ι).trans
      ((congrArg (image _) hS.range_eq).trans (hu.lower_eq hside.height_collar))

/-- The last part of the boundary is the upper face. -/
theorem IsBand.isFace_upper (hw : IsSidePair (𝓡∂ 3) w₀ w₁) (hS : IsPart (-o) {p | w₁ p ≤ 0} oS ι)
    (hc : height p 0 s = 3 / 2) (hd : height p (Fin.last _) t = 3 / 2) (ha : a < 3 / 2)
    (hb : 3 / 2 < b) : IsFace (positiveFrames hφ C s t) univ (fun v => v.2 3) oS fun x =>
      bandMap v u (κ (-w₁ (ι x), ι x)) := by
  have hκ := hside.isLocalDiffeomorph_collar.contMDiff
  refine h.isFace_wall hC hc hd ha hb hκ hside.injective_collar hS.contMDiff hS.injective rfl
    hw.contMDiff₁ (fun x => hS.range_eq.subset ⟨x, rfl⟩) (ε := -1) (by norm_num) ?_
    (fun q hq => (hu.eq₁ q hq).trans (by ring)) ?_
  · simpa only [neg_one_mul] using preserves_neg_collar_comp (hκ.mdifferentiable (by simp))
      hside.reverses_collar (hS.contMDiff.mdifferentiable (by simp)) hS.preserves
  · simp only [hv]
    exact (range_comp (fun x => κ (-w₁ x, x)) ι).trans
      ((congrArg (image _) hS.range_eq).trans (hu.upper_eq hside.height_collar))

/-- The middle part of the boundary is the coloured boundary. -/
theorem IsBand.isFace_middle (hS : IsPart o {p | 0 ≤ w₀ p ∧ 0 ≤ w₁ p} oS ι)
    (hc : height p 0 s = -(3 / 2)) (hd : height p (Fin.last _) t = 3 / 2) (ha : a < -(3 / 2))
    (hb : 3 / 2 < b) : IsFace (positiveFrames hφ C s t) {y | y.1 0 = 0} (fun v => v.1 0) oS fun x =>
      bandMap v u (κ (0, ι x)) := by
  have hκ := hside.isLocalDiffeomorph_collar.contMDiff
  refine h.isFace_side hC hc hd ha hb hκ hside.injective_collar hS.contMDiff hS.injective
    (preserves_collar_comp (hκ.mdifferentiable (by simp)) hside.reverses_collar
      (hS.contMDiff.mdifferentiable (by simp)) hS.preserves)
    (fun q => (hv _).trans (hside.height_collar q)) ?_
  simp only [hv]
  exact (range_comp (fun x => κ (0, x)) ι).trans ((congrArg (image _) hS.range_eq).trans
    (hu.side_eq hside.height_collar hside.mem_range_collar))

end Faces

variable {S₀ S₁ : Type} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 3) S₀]
  [IsManifold (𝓡∂ 3) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 3) S₀} {ι₀ : S₀ → K}
  [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 3) S₁] [IsManifold (𝓡∂ 3) ∞ S₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) S₁} {ι₁ : S₁ → K}

/-- **A 4-manifold whose boundary has three parts is a bordism with coloured boundary**, once it has
corners where the parts meet.  The bordism is homeomorphic to it, and diffeomorphic off the
corners. -/
theorem exists_placed_bounding
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
      Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
    [BoundarylessManifold (𝓡∂ 3) K] (W : Bounding (𝓡∂ 3) K o) (hw : IsSidePair (𝓡∂ 3) w₀ w₁)
    (h₀ : IsPart o {p | w₀ p ≤ 0} o₀ ι₀) (h : IsPart o {p | 0 ≤ w₀ p ∧ 0 ≤ w₁ p} oS ι)
    (h₁ : IsPart (-o) {p | w₁ p ≤ 0} o₁ ι₁) :
    ∃ (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
        (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌)
      (hp : ClosedCells.IsClosed 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) p)
      (B : Bordism.CornerPiece) (r : ℕ) (j : B.carrier → (Fin r → ℝ) × (Fin 4 → ℝ))
      (e : W.carrier ≃ₜ B.carrier),
      IsWhole (positiveFrames hφ (ClosedCells.cell hp) (1 / 2) (1 / 2)) B j ∧
      IsFace (positiveFrames hφ (ClosedCells.obj
        (ClosedCells.hasUnitFaces_map (vertexMap fun _ => 0) hp)) (1 / 2) (1 / 2)) univ
        (fun v => v.2 3) o₀ (fun x => j (e (W.collar (halfLineMk 0, ι₀ x)))) ∧
      IsFace (positiveFrames hφ (ClosedCells.cell hp) (1 / 2) (1 / 2)) {y | y.1 0 = 0}
        (fun v => v.1 0) oS (fun x => j (e (W.collar (halfLineMk 0, ι x)))) ∧
      IsFace (positiveFrames hφ (ClosedCells.obj
        (ClosedCells.hasUnitFaces_map (vertexMap Fin.last) hp)) (1 / 2) (1 / 2)) univ
        (fun v => v.2 3) o₁ (fun x => j (e (W.collar (halfLineMk 0, ι₁ x)))) ∧
      (∀ s, Manifold.IsSignature 1 W.orientation s → Manifold.IsSignature 1 B.orientation s) ∧
      ∀ x, (∀ p, w₀ p = 0 ∨ w₁ p = 0 → W.collar (halfLineMk 0, p) ≠ x) →
        ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 3)) B.modelWithCorners ∞ e x ∧
        ContMDiffAt B.modelWithCorners ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ e.symm (e x) ∧
        W.orientation.PreservesAt B.orientation e x := by
  have : CompactSpace K := W.compactSpace_boundary
  obtain ⟨V, _, _, _, _, _, _, oV, k, κ, f, hside⟩ := exists_isSide W
  have hd := hside.isLocalDiffeomorph_collar
  obtain ⟨u, hu, hcu⟩ := exists_isCornerHeight hd hside.injective_collar hw
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  obtain ⟨p, r, v, hp, hband, hv, hclosed⟩ := exists_isBand hF hφ oV hside.contMDiff_height hu
    (fun x hx => by
      obtain ⟨q, rfl⟩ := hside.mem_range_collar x hx
      have hq : q.1 = 0 := clampStep_eq_zero_iff.1 ((hside.height_collar q).symm.trans hx)
      exact exists_mfderiv_ne_zero_of_collar hd hside.contMDiff_height hside.height_collar
        (hq ▸ hasDerivAt_clampStep_zero) one_ne_zero)
    (fun x hx => hcu.exists_mfderiv_ne_zero hd hw hu hx)
    (fun x hx hx' => hcu.exists_mfderiv_eq_zero hd hw hu hside.contMDiff_height
      hside.height_collar hx hx')
  -- the intervals
  have hI : ∀ i : Fin 3, (p.1.1 i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (p.1.1 i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0) := fun i => by
    have h := ends_of_eq_aroundZeroSteps (by fin_cases i <;> exact one_ne_zero)
      (congrFun hp i.castSucc) (ExtSimplex.vertex 0)
    exact ⟨h.1.trans_lt (by norm_num), two_pos.trans_eq h.2.2.2.symm⟩
  obtain ⟨ha₀, hb₀, ha₁, hb₁⟩ := ends_of_eq_aroundZeroSteps one_ne_zero (congrFun hp 3)
    (ExtSimplex.vertex 0)
  have hc₀ : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 =
      -(3 / 2) := (congrArg₂ (fun a b : ℝ => (a + b) / 2) ha₀ hb₀).trans (by norm_num)
  have hc₁ : ((p.1.1 3).a (Fin.last 1) (ExtSimplex.vertex 0) +
      (p.1.1 3).b (Fin.last 1) (ExtSimplex.vertex 0)) / 2 = 3 / 2 :=
    (congrArg₂ (fun a b : ℝ => (a + b) / 2) ha₁ hb₁).trans (by norm_num)
  have hc := (height_half (p := p) 0).trans hc₀
  have hc' := (height_half (p := p) (Fin.last _)).trans hc₁
  -- the faces
  have face₀ := (hband.map (vertexMap fun _ => 0) hI ha₀.ge
    (hb₀.trans_le (by norm_num))).isFace_lower (hφ := hφ) hside hcu hv
      (closedCells.toCell_ofCell 3 _ (zeroIndex 1) _
        (ClosedCells.hasUnitFaces_map (vertexMap fun _ => 0) hclosed)) hw h₀
      ((height_half 0).trans hc₀) ((height_half 0).trans hc₀) (ha₀.trans_lt (by norm_num))
      ((by norm_num : -(3 / 2 : ℝ) < -1).trans_eq hb₀.symm)
  have face₁ := (hband.map (vertexMap Fin.last) hI ((by norm_num : (-2 : ℝ) ≤ 1).trans_eq ha₁.symm)
    hb₁.le).isFace_upper (hφ := hφ) hside hcu hv
      (closedCells.toCell_ofCell 3 _ (zeroIndex 1) _
        (ClosedCells.hasUnitFaces_map (vertexMap Fin.last) hclosed)) hw h₁
      ((height_half 0).trans hc₁) ((height_half 0).trans hc₁) (ha₁.trans_lt (by norm_num))
      ((by norm_num : (3 / 2 : ℝ) < 2).trans_eq hb₁.symm)
  have hC := closedCells.toCell_ofCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ p hclosed
  have face := hband.isFace_middle (hφ := hφ) hside hcu hv hC h hc hc' (by norm_num) (by norm_num)
  -- the 4-manifold with corners
  obtain ⟨B, _, _, _, _, _, _, oB, r', j', hB, hbd⟩ := exists_cornerManifold hφ hC
    (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hc'
    (by norm_num)
  obtain ⟨c, hcc, hci, hcr, hcs, hlow, hmid, hup⟩ := hside.exists_cornered hw hcu
  let S : Set W.carrier := {x | ∀ p, w₀ p = 0 ∨ w₁ p = 0 → W.collar (halfLineMk 0, p) ≠ x}
  have hS : IsOpen S := by
    have h1 : IsClosed ((fun p => W.collar (halfLineMk 0, p)) '' {p | w₀ p = 0 ∨ w₁ p = 0}) :=
      (((isClosed_eq hw.contMDiff₀.continuous continuous_const).union
        (isClosed_eq hw.contMDiff₁.continuous continuous_const)).isCompact.image
          (W.isLocalDiffeomorph_collar.contMDiff.continuous.comp
            (continuous_const.prodMk continuous_id))).isClosed
    convert h1.isOpen_compl using 1
    ext x
    simp [S]
  obtain ⟨e, hje, hes⟩ := hband.exists_homeomorph hC hc hc' (by norm_num) (by norm_num) hB hF hcc
    hci (by simp only [hv]; exact hcr) hS hcs
  let R := max r r'
  have hj : ∀ x y, c x = y → pad r R (bandMap v u y) = pad r' R (j' (e x)) := by
    rintro x _ rfl
    exact extend_injective ((extend_pad (le_max_left ..) _).trans
      ((hje x).symm.trans (extend_pad (le_max_right ..) _).symm))
  refine ⟨p, hclosed, ⟨_, _, modelWithCornersEuclideanQuadrant 4, ⟨B, oB⟩⟩, R, pad r' R ∘ j', e,
    hB.comp_pad (le_max_right r r'),
    (congrArg (IsFace _ _ _ _) (funext fun x => hj _ _ (hlow _ (h₀.range_eq.subset ⟨x, rfl⟩)))).mp
      (face₀.pad (le_max_left r r')),
    (congrArg (IsFace _ _ _ _) (funext fun x => hj _ _ (hmid _ (h.range_eq.subset ⟨x, rfl⟩).1
      (h.range_eq.subset ⟨x, rfl⟩).2))).mp (face.pad (le_max_left r r')),
    (congrArg (IsFace _ _ _ _) (funext fun x => hj _ _ (hup _ (h₁.range_eq.subset ⟨x, rfl⟩)))).mp
      (face₁.pad (le_max_left r r')), fun s hs => ?_, hes⟩
  have : LocallyConnectedSpace B := e.symm.isOpenEmbedding.locallyConnectedSpace
  refine BordismPresentation.SignatureLayer.isSignature_of_homeomorph (M' := B) hs (by simp) e
    (fun x => ?_) dense_univ fun x _ hx => ?_
  · have h1 : (j' (e x)).2 3 = u (c x) := (congrArg (fun y : Ambient => y.2 3) (hje x)).trans
      (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 3 (u (c x)))
    have h2 : (FurtherNotions.extend (j' (e x))).1 0 = f (c x) :=
      (congrArg (fun y : Ambient => y.1 0) (hje x)).trans (hv _)
    refine Iff.trans ?_ (hside.mem_boundary_iff hcu hci hcr hlow hmid hup).symm
    rw [← h1, ← h2]
    exact Set.ext_iff.1 hbd (e x)
  · have hxS : x ∈ S := by
      rintro p - rfl
      exact disjoint_left.1 ((𝓡∂ 1).prod (𝓡∂ 3)).disjoint_interior_boundary hx
        (W.boundary_eq.ge ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
    exact ⟨(hes x hxS).1.mdifferentiableAt (by simp), (hes x hxS).2.2⟩

end Supplements

end
