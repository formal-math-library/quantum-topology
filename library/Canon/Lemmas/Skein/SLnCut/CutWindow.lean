/-
Windows of a cut drawing at the two sides of the wall.
-/
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.SLnCut.DoubleLifts

/-!
# Windows of a cut drawing

A drawing cut along a wall follows, in the image of a box under a wall disc times a change of
heights, a tangle on each of the two sides of the wall, and meets the box nowhere else.  On the
cut surface the two halves of the box are half-boxes at different walls, and the drawing without
the arcs of the tangles lifts to a web with windows at both: plugging the tangles in gives the
lifted drawing back.

## Main definitions

* `Skein.WallTangle.IsCutWindow`: cut drawings with a window.

## Main results

* `Skein.WallTangle.IsCutWindow.exists_isDoubleBase`: the web with windows at two walls.
* `Skein.WallTangle.IsDoubleBase.tangentMap_plugEdge_eq`: the image of the plugged drawings.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE k k' m m' : ℕ}

/-- The edge of a drawing with `m` and `m'` arcs added which is the old edge `j`. -/
def outerEdge (m m' : ℕ) (j : Fin nE) : Fin (nE + m + m') :=
  Fin.castAdd m' (Fin.castAdd m j)

/-- Different old edges stay different among the edges with the arcs added. -/
theorem outerEdge_injective : Function.Injective (outerEdge (nE := nE) m m') :=
  (Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)

/-- The cut drawing `c`, `e` follows in the window of the wall disc `φ` and the change of heights
`f` the tangle `T` on the side `x₀ ≥ 0` and, after the half turn, the tangle `T'` on the other
side: the legs are the windows at the ends `loc`, `loc'` of the first `nE` pieces and the arcs
are the other pieces; the first pieces meet the box in the inner parts of the windows only, their
other ends over the wall in the component of the box have heights outside its heights, and at a
vertex they meet only one another. -/
structure IsCutWindow (A : Set S) (φ : EuclideanSpace ℝ (Fin 2) → S) (f : ℝ → ℝ) (n : ℕ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin (nE + m + m') → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (loc' : Fin k' → Fin nE × Bool) (δ : Fin k → ℝ)
    (δ' : Fin k' → ℝ) (line : Fin k → ℝ) (line' : Fin k' → ℝ) (T : Data n k m)
    (T' : Data n k' m') : Prop where
  /-- The drawing is cut along the wall. -/
  cut : IsCutDrawing A n c e
  /-- The change of heights is increasing. -/
  height : IsHeightChange f
  /-- The tangle on the first side. -/
  tangle : IsTangle (fun i => (loc i).2) line T
  /-- The tangle on the second side. -/
  tangle' : IsTangle (fun i => (loc' i).2) line' T'
  /-- Different legs on the first side have different windows. -/
  loc_injective : Function.Injective loc
  /-- Different legs on the second side have different windows. -/
  loc'_injective : Function.Injective loc'
  /-- The windows on the two sides are different. -/
  loc_ne : ∀ i i', loc i ≠ loc' i'
  /-- The windows on the first side have positive length. -/
  pos : ∀ i, 0 < δ i
  /-- The windows on the second side have positive length. -/
  pos' : ∀ i, 0 < δ' i
  /-- Two windows of the first side on one piece are apart. -/
  lt_half : ∀ i, δ i < 1 / 2
  /-- Two windows of the second side on one piece are apart. -/
  lt_half' : ∀ i, δ' i < 1 / 2
  /-- The windows on the first side are the legs. -/
  leg : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, e (outerEdge m m' (loc i).1) (edgeTime (loc i).2 (δ i) τ) =
    pieceCurve (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inl i) τ
  /-- The arcs on the first side. -/
  arc : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, e (Fin.castAdd m' (Fin.natAdd nE a)) τ =
    pieceCurve (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inr a) τ
  /-- The windows on the second side are the legs. -/
  leg' : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, e (outerEdge m m' (loc' i).1) (edgeTime (loc' i).2 (δ' i) τ) =
    pieceCurve (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f T' (.inl i) τ
  /-- The arcs on the second side. -/
  arc' : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, e (Fin.natAdd (nE + m) a) τ =
    pieceCurve (fun x : EuclideanHalfSpace 2 => φ (-x.1)) f T' (.inr a) τ
  /-- The other pieces meet the box in the inner parts of the windows only. -/
  edge_mem_box : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ wallBall,
    (e (outerEdge m m' j) t).proj = Prod.map φ f q →
      (∃ i b, loc i = (j, b) ∧ depth b t ≤ 3 * δ i / 4) ∨
        ∃ i b, loc' i = (j, b) ∧ depth b t ≤ 3 * δ' i / 4
  /-- The circles avoid the box. -/
  circle_notMem_box : ∀ i t, ∀ q ∈ wallBall, (c i t).proj ≠ Prod.map φ f q
  /-- The other ends over the wall of the box are outside its heights. -/
  height_notMem : ∀ y : Fin nE × Bool, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) →
    (endFrame e (outerEdge m m' y.1, y.2)).proj.1 ∈ A →
    connectedComponentIn A (endFrame e (outerEdge m m' y.1, y.2)).proj.1 =
      connectedComponentIn A (φ 0) →
    (endFrame e (outerEdge m m' y.1, y.2)).proj.2 ∉ f '' Icc (-3) 3
  /-- The vertices of the other pieces are among these pieces. -/
  vertex_mem : ∀ (x : Fin (nE + m + m') × Bool) (y : Fin nE × Bool),
    (endFrame e (outerEdge m m' y.1, y.2)).proj.1 ∈ (𝓡∂ 2).interior S →
    (endFrame e (outerEdge m m' y.1, y.2)).proj.1 ∉ A →
    (endFrame e x).proj = (endFrame e (outerEdge m m' y.1, y.2)).proj →
    x.1 ∈ range (outerEdge m m')

/-- The change of time fixes the end of the edge. -/
theorem edgeTime_endTime {b : Bool} {δ : ℝ} (hδ : 0 < δ) :
    edgeTime b δ (endTime b) = endTime b := by
  conv_lhs => rw [← windowTime_endTime (b := b) hδ]
  exact edgeTime_windowTime hδ

/-- The change of time is continuous. -/
theorem continuous_edgeTime (b : Bool) (δ : ℝ) : Continuous (edgeTime b δ) := by
  cases b <;> unfold edgeTime <;> simp only [cond_true, cond_false] <;> fun_prop

/-- A point of the box gives a point of the wall ball on both sides of the wall. -/
theorem mem_wallBall_of_mem_box {x : ModelVec} (hx : x ∈ box) :
    ((x.1, x.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallBall ∧
      ((-x.1, x.2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ wallBall :=
  ⟨⟨fun l => hx.2.1 l, abs_le.1 hx.2.2⟩,
    ⟨fun l => by simpa using hx.2.1 l, abs_le.1 hx.2.2⟩⟩

/-- The point of the half-disc under a point of the box is in the standard half-disc. -/
theorem modelPoint_mem_standardHalfDisc {x : ModelVec} (hx : x ∈ box) :
    (modelPoint x).1 ∈ standardHalfDisc := by
  intro l
  show |(modelPoint x).1.1 l| ≤ 3
  rw [show (modelPoint x).1.1 = x.1 from congrArg Prod.fst (coe_modelPoint hx.1)]
  exact hx.2.1 l

variable {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  {pr : S₀ → S} {A : Set S} {φ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ}
  {ψ : EuclideanHalfSpace 2 → S₀}

omit [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image in the glued surface of a point of a lifted half-box. -/
theorem map_wallChart_apply {g : EuclideanHalfSpace 2 → S} (hψ : ∀ x, pr (ψ x) = g x)
    (x : EuclideanHalfSpace 2 × ℝ) :
    Prod.map pr (id : ℝ → ℝ) (Prod.map ψ f x) = Prod.map g f x :=
  Prod.ext (hψ x.1) rfl

omit [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image of a point of a lifted half-box is read by the wall disc. -/
theorem map_wallChart_modelPoint (hψ : ∀ x, pr (ψ x) = φ x.1) {x : ModelVec} (hx : 0 ≤ x.1 0) :
    Prod.map pr (id : ℝ → ℝ) (Prod.map ψ f (modelPoint x)) = Prod.map φ f (x.1, x.2) :=
  (map_wallChart_apply hψ _).trans (Prod.ext
    (congrArg φ (congrArg Prod.fst (coe_modelPoint hx))) rfl)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image of a piece in a lifted half-box is the piece under the composed map. -/
theorem tangentMap_pieceCurve {g : EuclideanHalfSpace 2 → S}
    (hpr : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr) (hψd : IsOrientedHalfDisc o₀ ψ) (hf : IsHeightChange f)
    (hψ : ∀ x, pr (ψ x) = g x) (T : Data n k m) (a : Fin k ⊕ Fin m) (τ : ℝ) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
      (pieceCurve ψ f T a τ) = pieceCurve g f T a τ := by
  unfold pieceCurve
  rw [← tangentMap_comp_at (T.curve a τ)
    ((hpr.prodMap contMDiff_id).mdifferentiableAt (by simp))
    ((contMDiff_wallChart hψd hf).mdifferentiableAt (by simp))]
  rw [show Prod.map pr (id : ℝ → ℝ) ∘ Prod.map ψ f = Prod.map g f from
    funext (map_wallChart_apply hψ)]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A lifted piece over a leg or an arc is the leg or arc in the lifted half-box. -/
theorem eqOn_pieceCurve [T2Space S₀] (hj : IsCutMap pr A) (hψd : IsOrientedHalfDisc o₀ ψ)
    (hf : IsHeightChange f) {φ : EuclideanSpace ℝ (Fin 2) → S} (hφ : ∀ x, φ x ∈ A ↔ x 0 = 0)
    (hψ : ∀ x, pr (ψ x) = φ x.1) {side : Fin k → Bool} {line : Fin k → ℝ} {T : Data n k m}
    (hT : IsTangle side line T) (a : Fin k ⊕ Fin m)
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)} (hF : ContinuousOn F (Icc 0 1))
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (F τ) =
        pieceCurve (fun x : EuclideanHalfSpace 2 => φ x.1) f T a τ) :
    EqOn F (pieceCurve ψ f T a) (Icc 0 1) := by
  refine hj.eqOn_of_tangentMap_eq hF
    ((hT.isFramedCurve a).mapCurve (contMDiff_wallChart hψd hf)
      (fun _ _ => injective_mfderiv_wallChart hψd hf _) (uniqueMDiffOn_Icc one_pos)).2.1
    (fun τ hτ => (h τ hτ).trans (tangentMap_pieceCurve hj.contMDiff hψd hf hψ T a τ).symm)
    fun τ hτ => ?_
  have h1 : pr (F τ).proj.1 = φ (modelPoint (T.pos a τ)).1.1 :=
    congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => z.proj.1)
      (h τ (Ioo_subset_Icc_self hτ))
  rw [h1, hφ, show (modelPoint (T.pos a τ)).1.1 = (T.pos a τ).1 from
    congrArg Prod.fst (coe_modelPoint (hT.zero_le a (Ioo_subset_Icc_self hτ)))]
  exact (hT.interior a τ hτ).ne'

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- One side of a window lifts to windows at a half-box. -/
theorem isBase_of_lift [T2Space S₀] (hj : IsCutMap pr A) (hψd : IsOrientedHalfDisc o₀ ψ)
    {ψ' : EuclideanHalfSpace 2 → S₀} (hψd' : IsOrientedHalfDisc o₀ ψ') (hf : IsHeightChange f)
    (hφ : ∀ x, φ x ∈ A ↔ x 0 = 0) (hψ : ∀ x, pr (ψ x) = φ x.1)
    {χ : EuclideanSpace ℝ (Fin 2) → S} (hχ : ∀ x, χ x ∈ A ↔ x 0 = 0)
    (hψ' : ∀ x, pr (ψ' x) = χ x.1)
    (hne : ∀ x ∈ standardHalfDisc, ∀ y ∈ standardHalfDisc, ψ x ≠ ψ' y)
    {c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    (hp : IsWebParam n c₀ e₀) {loc : Fin k → Fin nE × Bool} {loc' : Fin k' → Fin nE × Bool}
    {δ : Fin k → ℝ} {δ' : Fin k' → ℝ} {line : Fin k → ℝ} {line' : Fin k' → ℝ}
    {T : Data n k m} {T' : Data n k' m'} (hT : IsTangle (fun i => (loc i).2) line T)
    (hT' : IsTangle (fun i => (loc' i).2) line' T') (hinj : Function.Injective loc)
    (hpos : ∀ i, 0 < δ i) (hhalf : ∀ i, δ i < 1 / 2) (hpos' : ∀ i, 0 < δ' i)
    (hhalf' : ∀ i, δ' i < 1 / 2)
    (hleg : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (e₀ (loc i).1 (edgeTime (loc i).2 (δ i) τ)) =
        pieceCurve (fun x : EuclideanHalfSpace 2 => φ x.1) f T (.inl i) τ)
    (hleg' : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (e₀ (loc' i).1 (edgeTime (loc' i).2 (δ' i) τ)) =
        pieceCurve (fun x : EuclideanHalfSpace 2 => χ x.1) f T' (.inl i) τ)
    (hbox : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ box,
      Prod.map pr id (e₀ j t).proj = Prod.map φ f (x.1, x.2) →
        (∃ i b, loc i = (j, b) ∧ depth b t ≤ 3 * δ i / 4) ∨
          ∃ i b, loc' i = (j, b) ∧ depth b t ≤ 3 * δ' i / 4)
    (hcirc : ∀ i t, ∀ x ∈ box, Prod.map pr id (c₀ i t).proj ≠ Prod.map φ f (x.1, x.2))
    (hheight : ∀ y, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) → pr (endFrame e₀ y).proj.1 ∈ A →
      connectedComponentIn A (pr (endFrame e₀ y).proj.1) = connectedComponentIn A (φ 0) →
      (endFrame e₀ y).proj.2 ∉ f '' Icc (-3) 3)
    (hwall : connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ' 0)) :
    IsBase o₀ ψ f n c₀ e₀ loc δ line := by
  have hcont : ∀ j b d, 0 < d → d < 1 / 2 →
      ContinuousOn (fun τ => e₀ j (edgeTime b d τ)) (Icc 0 1) := fun j b d hd hd' =>
    (hp.2.1 j).1.2.1.comp (continuous_edgeTime b d).continuousOn fun τ hτ =>
      ((mem_windowSet (by linarith)).1 (edgeTime_mem hd hτ)).1
  have hwin : ∀ i, EqOn (fun τ => e₀ (loc i).1 (edgeTime (loc i).2 (δ i) τ))
      (pieceCurve ψ f T (.inl i)) (Icc 0 1) := fun i =>
    eqOn_pieceCurve hj hψd hf hφ hψ hT _ (hcont _ _ _ (hpos i) (hhalf i)) (hleg i)
  have hwin' : ∀ i, EqOn (fun τ => e₀ (loc' i).1 (edgeTime (loc' i).2 (δ' i) τ))
      (pieceCurve ψ' f T' (.inl i)) (Icc 0 1) := fun i =>
    eqOn_pieceCurve hj hψd' hf hχ hψ' hT' _ (hcont _ _ _ (hpos' i) (hhalf' i)) (hleg' i)
  have hend : ∀ i, (endFrame e₀ (loc i)).proj = Prod.map ψ f (modelPoint (T.endPos (.inl i,
      (loc i).2))) :=
    fun i => by
      have h := congrArg Bundle.TotalSpace.proj (hwin i (endTime_mem (loc i).2))
      simp only [edgeTime_endTime (hpos i)] at h
      exact h
  have hend' : ∀ i, (endFrame e₀ (loc' i)).proj =
      Prod.map ψ' f (modelPoint (T'.endPos (.inl i, (loc' i).2))) := fun i => by
    have h := congrArg Bundle.TotalSpace.proj (hwin' i (endTime_mem (loc' i).2))
    simp only [edgeTime_endTime (hpos' i)] at h
    exact h
  refine ⟨hp, hψd, hf, hinj, hpos, hhalf, fun i t ht h3 h1 => ?_, fun j t ht x hx he => ?_,
    fun i => ⟨_, hT.mem_box_inl i _ (endTime_mem _) (by rw [depth_endTime]; norm_num), hend i⟩,
    fun i t x hx he => hcirc i t x hx ?_, fun y hy hbd hc => ?_⟩
  · have hw := windowTime_mem (hpos i) ((mem_windowSet (by linarith [hhalf i])).2 ⟨ht, h1⟩)
    have h := hwin i hw
    simp only [edgeTime_windowTime (hpos i)] at h
    rw [h, IsBase.pieceCurve_germ hT hw, depth_windowTime (hpos i)]
    rw [depth_windowTime (hpos i), le_div_iff₀ (hpos i)]
    linarith
  · have hπ : Prod.map pr id (e₀ j t).proj = Prod.map φ f (x.1, x.2) := by
      rw [he, map_wallChart_modelPoint hψ hx.1]
    rcases hbox j t ht x hx hπ with h | ⟨i, b, hl, hd⟩
    · exact h
    · exfalso
      have hlt : depth b t ≤ δ' i := by linarith [hpos' i]
      have hw := windowTime_mem (b := b) (hpos' i)
        ((mem_windowSet (by linarith [hhalf' i])).2 ⟨ht, hlt⟩)
      have h := hwin' i (show windowTime (loc' i).2 (δ' i) t ∈ Icc (0 : ℝ) 1 by rw [hl]; exact hw)
      simp only [hl, edgeTime_windowTime (hpos' i)] at h
      have hy : T'.pos (.inl i) (windowTime b (δ' i) t) ∈ box := by
        refine hT'.mem_box_inl i _ hw ?_
        rw [hl, depth_windowTime (hpos' i), div_le_iff₀ (hpos' i)]
        linarith
      exact hne _ (modelPoint_mem_standardHalfDisc hx) _ (modelPoint_mem_standardHalfDisc hy)
        (congrArg Prod.fst (he.symm.trans (congrArg Bundle.TotalSpace.proj h)))
  · rw [he, map_wallChart_modelPoint hψ hx.1]
  · have hψ0 : ψ 0 ∈ (𝓡∂ 2).boundary S₀ := (hψd.2.2.2 0).2 rfl
    by_cases hy' : ∃ i, loc' i = y
    · obtain ⟨i, rfl⟩ := hy'
      rw [hend' i] at hbd hc
      have h0 := (wallChart_mem_boundary_iff hψd' (hT'.zero_le _ (endTime_mem _))).1 hbd
      exact absurd (hc.symm.trans (connectedComponentIn_wallChart hψd' h0)) hwall
    · have hA0 : pr (ψ 0) ∈ A := by
        rw [hψ 0, hφ]
        rfl
      have hsub : pr '' connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0) ⊆ A :=
        (hj.image_connectedComponentIn_boundary hψ0).resolve_right fun h =>
          Set.disjoint_left.1 hj.disjoint_wall_boundary hA0
            (connectedComponentIn_subset _ _ (h (mem_image_of_mem pr
                (mem_connectedComponentIn hψ0))))
      have hmem : (endFrame e₀ y).proj.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ 0) :=
        hc ▸ mem_connectedComponentIn hbd
      refine hheight y hy (fun i hi => hy' ⟨i, hi⟩) (hsub (mem_image_of_mem pr hmem))
        (connectedComponentIn_eq ?_).symm
      have h := (isPreconnected_connectedComponentIn.image pr
        hj.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem pr (mem_connectedComponentIn hψ0)) hsub (mem_image_of_mem pr hmem)
      rwa [hψ 0] at h

variable {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin (nE + m + m') → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {loc' : Fin k' → Fin nE × Bool} {δ : Fin k → ℝ} {δ' : Fin k' → ℝ}
  {line : Fin k → ℝ} {line' : Fin k' → ℝ} {T : Data n k m} {T' : Data n k' m'}

namespace IsCutWindow

/-- **The web with windows at two walls of a cut drawing with a window.** -/
theorem exists_isDoubleBase [T2Space S₀] (hj : IsWallCut o₀ o pr A)
    (hφ : IsOrientedWallDisc o A φ)
    (hW : IsCutWindow A φ f n c e loc loc' δ δ' line line' T T') :
    ∃ (ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₀)
      (c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ))
      (e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)),
      (∀ x, pr (ψ₁ x) = φ x.1) ∧ (∀ x, pr (ψ₂ x) = φ (-x.1)) ∧
      IsDoubleBase o₀ ψ₁ ψ₂ f f n c₀ e₀ loc loc' δ δ' line line' ∧
      (∀ i t, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (c₀ i t) = c i t) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (e₀ j t) = e (outerEdge m m' j) t := by
  have hc := hj.isCutMap
  obtain ⟨ψ₁, ψ₂, hd₁, hd₂, h₁, h₂, hne, -⟩ := hj.exists_halfDisc_lifts hφ
  obtain ⟨c₀, E, hp, -, -, -, -, hcc, hee⟩ := hc.exists_liftedDrawing hW.cut
  set e₀ := fun j => E (outerEdge m m' j) with he₀
  have hdown : ∀ y : Fin nE × Bool, Prod.map pr id (endFrame e₀ y).proj =
      (endFrame e (outerEdge m m' y.1, y.2)).proj := fun y =>
    congrArg Bundle.TotalSpace.proj (hee _ _ (endTime_mem y.2))
  have hp₀ : IsWebParam n c₀ e₀ := by
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hp
    refine ⟨p1, fun j => p2 _, p3, fun i j t t' ht' => p4 i _ t t' ht',
      fun j j' t ht t' ht' h => (p5 _ _ t ht t' ht' h).imp_left
        (And.imp_left fun h => outerEdge_injective h),
      fun x => p6 (outerEdge m m' x.1, x.2), fun x y hx hy hcomp hh => ?_, fun x hx => ?_⟩
    · have := p7 (outerEdge m m' x.1, x.2) (outerEdge m m' y.1, y.2) hx hy hcomp hh
      exact Prod.ext (outerEdge_injective (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
    · obtain ⟨hcard, hv⟩ := p8 (outerEdge m m' x.1, x.2) hx
      have hnb : pr (endFrame e₀ x).proj.1 ∉ (𝓡∂ 2).boundary S ∧ pr (endFrame e₀ x).proj.1 ∉ A :=
        not_or.1 fun h => Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx
          ((hc.mem_boundary_iff _).2 h)
      have hmem : ∀ z, (endFrame E z).proj = (endFrame e₀ x).proj →
          z.1 ∈ range (outerEdge (nE := nE) m m') := by
        intro z hz
        have hz' : Prod.map pr id (endFrame E z).proj = (endFrame e z).proj :=
          congrArg Bundle.TotalSpace.proj (hee _ _ (endTime_mem z.2))
        rw [hz] at hz'
        have hA : pr (endFrame e₀ x).proj.1 = (endFrame e (outerEdge m m' x.1, x.2)).proj.1 :=
          congrArg Prod.fst (hdown x)
        refine hW.vertex_mem z x ?_ ?_ (hz'.symm.trans (hdown x))
        · refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => hnb.1 ?_
          rw [hA]
          exact hb
        · rw [← hA]
          exact hnb.2
      refine ⟨?_, fun y hy => ?_⟩
      · rw [← hcard]
        refine Set.ncard_congr (fun y _ => (outerEdge m m' y.1, y.2)) (fun y hy => hy)
          (fun y y' _ _ h => Prod.ext (outerEdge_injective (Prod.ext_iff.1 h).1)
            (Prod.ext_iff.1 h).2) fun z hz => ?_
        obtain ⟨j, hj'⟩ := hmem z hz
        refine ⟨(j, z.2), ?_, Prod.ext hj' rfl⟩
        show (endFrame E (outerEdge m m' j, z.2)).proj = _
        rw [hj']
        exact hz
      · obtain ⟨h1, h2, h3⟩ := hv (outerEdge m m' y.1, y.2) hy
        exact ⟨h1, h2, h3.imp (fun (h : (outerEdge m m' y.1, y.2) = (outerEdge m m' x.1, x.2)) =>
          Prod.ext (outerEdge_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2) id⟩
  have hφ' := hφ.comp_neg
  have hwall : connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ₁ 0) ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₀) (ψ₂ 0) := by
    intro h
    have h0 : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := fun l => by
      show |(0 : EuclideanSpace ℝ (Fin 2)) l| ≤ 3
      simp
    refine hne 0 h0 0 h0 (hc.eq_of_mem_component _ _ ?_ ?_)
    · rw [h₁, h₂]
      congr 1
      exact (neg_zero).symm
    · rw [h]
      exact mem_connectedComponentIn ((hd₂.2.2.2 0).2 rfl)
  have hneg : ∀ x : ModelVec, Prod.map (fun p => φ (-p)) f (x.1, x.2) = Prod.map φ f (-x.1, x.2) :=
    fun x => rfl
  have hwindow : ∀ (j : Fin nE) (b : Bool) (d τ : ℝ), 0 < d → d < 1 / 2 → τ ∈ Icc (0 : ℝ) 1 →
      tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (e₀ j (edgeTime b d τ)) = e (outerEdge m m' j) (edgeTime b d τ) :=
    fun j b d τ hd hd' hτ => hee _ _ ((mem_windowSet (by linarith)).1 (edgeTime_mem hd hτ)).1
  have hedge : ∀ (j : Fin nE), ∀ t ∈ Icc (0 : ℝ) 1,
      Prod.map pr id (e₀ j t).proj = (e (outerEdge m m' j) t).proj := fun j t ht =>
    congrArg Bundle.TotalSpace.proj (hee _ t ht)
  have hcirc : ∀ i t, Prod.map pr id (c₀ i t).proj = (c i t).proj := fun i t =>
    congrArg Bundle.TotalSpace.proj (hcc i t)
  have hh : ∀ y : Fin nE × Bool, (∀ i, loc i ≠ y) → (∀ i, loc' i ≠ y) →
      pr (endFrame e₀ y).proj.1 ∈ A →
      connectedComponentIn A (pr (endFrame e₀ y).proj.1) = connectedComponentIn A (φ 0) →
      (endFrame e₀ y).proj.2 ∉ f '' Icc (-3) 3 := fun y hy hy' hA hcomp => by
    have h := hdown y
    rw [show (endFrame e₀ y).proj.2 = (endFrame e (outerEdge m m' y.1, y.2)).proj.2 from
      congrArg (fun z : S × ℝ => z.2) h]
    rw [show pr (endFrame e₀ y).proj.1 = (endFrame e (outerEdge m m' y.1, y.2)).proj.1 from
      congrArg Prod.fst h] at hA hcomp
    exact hW.height_notMem y hy hy' hA hcomp
  refine ⟨ψ₁, ψ₂, c₀, e₀, h₁, h₂, ⟨?_, ?_, hW.loc_ne, fun x hx y hy h => ?_, hwall⟩, hcc,
    fun j t ht => hee _ t ht⟩
  · exact isBase_of_lift hc hd₁ hd₂ hW.height hφ.2.2.2 h₁ (χ := fun p => φ (-p)) hφ'.2.2.2 h₂
      hne hp₀ hW.tangle hW.tangle' hW.loc_injective hW.pos hW.lt_half hW.pos' hW.lt_half'
      (fun i τ hτ => (hwindow _ _ _ _ (hW.pos i) (hW.lt_half i) hτ).trans (hW.leg i τ hτ))
      (fun i τ hτ => (hwindow _ _ _ _ (hW.pos' i) (hW.lt_half' i) hτ).trans (hW.leg' i τ hτ))
      (fun j t ht x hx h => hW.edge_mem_box j t ht _ (mem_wallBall_of_mem_box hx).1
        ((hedge j t ht).symm.trans h))
      (fun i t x hx h => hW.circle_notMem_box i t _ (mem_wallBall_of_mem_box hx).1
        ((hcirc i t).symm.trans h)) hh hwall
  · refine isBase_of_lift hc hd₂ hd₁ hW.height (φ := fun p => φ (-p)) hφ'.2.2.2 h₂ (χ := φ)
      hφ.2.2.2 h₁ (fun x hx y hy h => hne y hy x hx h.symm) hp₀ hW.tangle' hW.tangle
      hW.loc'_injective hW.pos' hW.lt_half' hW.pos hW.lt_half
      (fun i τ hτ => (hwindow _ _ _ _ (hW.pos' i) (hW.lt_half' i) hτ).trans (hW.leg' i τ hτ))
      (fun i τ hτ => (hwindow _ _ _ _ (hW.pos i) (hW.lt_half i) hτ).trans (hW.leg i τ hτ))
      (fun j t ht x hx h => (hW.edge_mem_box j t ht _ (mem_wallBall_of_mem_box hx).2
        ((hedge j t ht).symm.trans (h.trans (hneg x)))).symm)
      (fun i t x hx h => hW.circle_notMem_box i t _ (mem_wallBall_of_mem_box hx).2
        ((hcirc i t).symm.trans (h.trans (hneg x))))
      (fun y hy hy' hA hcomp => hh y hy' hy hA (hcomp.trans ?_)) hwall.symm
    simp
  · exact hne _ (modelPoint_mem_standardHalfDisc hx) _ (modelPoint_mem_standardHalfDisc hy)
      (congrArg Prod.fst h)

end IsCutWindow

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The image of the plugged drawings.**  A drawing of the glued surface which follows two
tangles in the windows and is the image of the web outside them is the image of the web with the
tangles plugged in. -/
theorem IsDoubleBase.tangentMap_plugEdge_eq {ψ₁ ψ₂ : EuclideanHalfSpace 2 → S₀}
    {g₁ g₂ : EuclideanHalfSpace 2 → S}
    {c₀ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    {e₀ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ)}
    (hD : IsDoubleBase o₀ ψ₁ ψ₂ f f n c₀ e₀ loc loc' δ δ' line line')
    (hpr : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr) (h₁ : ∀ x, pr (ψ₁ x) = g₁ x) (h₂ : ∀ x, pr (ψ₂ x) = g₂ x)
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc' i).2) line' T')
    (hout : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsOuterTime loc δ j t → IsOuterTime loc' δ' j t →
      e (outerEdge m m' j) t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map pr (id : ℝ → ℝ)) (e₀ j t))
    (hleg : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1,
      e (outerEdge m m' (loc i).1) (edgeTime (loc i).2 (δ i) τ) = pieceCurve g₁ f T (.inl i) τ)
    (harc : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1,
      e (Fin.castAdd m' (Fin.natAdd nE a)) τ = pieceCurve g₁ f T (.inr a) τ)
    (hleg' : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1,
      e (outerEdge m m' (loc' i).1) (edgeTime (loc' i).2 (δ' i) τ) = pieceCurve g₂ f T' (.inl i) τ)
    (harc' : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1,
      e (Fin.natAdd (nE + m) a) τ = pieceCurve g₂ f T' (.inr a) τ)
    (J : Fin (nE + m + m')) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
      (plugEdge ψ₂ f (plugEdge ψ₁ f e₀ loc δ T) (IsDoubleBase.plugLoc m loc') δ' T' J t) =
        e J t := by
  have hB := hD.isBase_plug hT
  have h1 := tangentMap_pieceCurve hpr hD.fst.halfDisc hD.fst.height h₁ T
  have h2 := tangentMap_pieceCurve hpr hD.snd.halfDisc hD.snd.height h₂ T'
  induction J using Fin.addCases with
  | right a =>
    simp only [plugEdge, Fin.append_right]
    rw [h2, harc' a t ht]
  | left K =>
    simp only [plugEdge, Fin.append_left]
    rcases IsBase.outerTime_or (IsDoubleBase.plugLoc m loc') δ' K t with ho | ⟨i, rfl, hd⟩
    · change tangentMap _ _ _ (windowEdge ψ₂ f (plugEdge ψ₁ f e₀ loc δ T) _ δ' T' K t) = _
      rw [hB.windowEdge_of_outer hT' ht ho]
      induction K using Fin.addCases with
      | right a =>
        simp only [plugEdge, Fin.append_right]
        rw [h1, harc a t ht]
      | left j =>
        simp only [plugEdge, Fin.append_left]
        rw [IsDoubleBase.isOuterTime_of_castAdd] at ho
        rcases IsBase.outerTime_or loc δ j t with ho₁ | ⟨i, rfl, hd⟩
        · rw [hD.fst.windowEdge_of_outer hT ht ho₁]
          exact (hout j t ht ho₁ ho).symm
        · have hle : depth (loc i).2 t ≤ δ i := by linarith [hD.fst.pos i]
          rw [hD.fst.windowEdge_of_le hle, h1, ← hleg i _ (windowTime_mem (hD.fst.pos i)
            ((mem_windowSet (by linarith [hD.fst.lt_half i])).2 ⟨ht, hle⟩)),
            edgeTime_windowTime (hD.fst.pos i)]
          rfl
    · have hle : depth (loc' i).2 t ≤ δ' i := by
        have h : depth (loc' i).2 t < 3 * δ' i / 4 := hd
        linarith [hD.snd.pos i]
      change tangentMap _ _ _ (windowEdge ψ₂ f (plugEdge ψ₁ f e₀ loc δ T) _ δ' T' _ t) = _
      rw [hB.windowEdge_of_le (i := i) hle, h2]
      show pieceCurve g₂ f T' _ (windowTime (loc' i).2 (δ' i) t) = _
      rw [← hleg' i _ (windowTime_mem (hD.snd.pos i)
        ((mem_windowSet (by linarith [hD.snd.lt_half i])).2 ⟨ht, hle⟩)),
        edgeTime_windowTime (hD.snd.pos i)]
      rfl

end WallTangle

end Skein
