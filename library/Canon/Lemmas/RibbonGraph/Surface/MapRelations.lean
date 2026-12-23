/-
The image of ribbon diagrams under an embedding of oriented surfaces keeps the relations of the
skein category, after Cooke, Excision of skein categories and factorisation homology, Remark
1.6.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.Surface.CylinderMap
import Canon.Lemmas.RibbonGraph.Surface.Skein

/-!
# Embeddings of surfaces and the relations of the skein category

Let `f` be a smooth, injective map of oriented surfaces whose differential has a positive
determinant everywhere: an orientation-preserving open embedding. The image of a ribbon diagram
under `f × id` is `RibbonGraphB.SurfaceDiagram.map`. This file shows that the image keeps the
four relations of the skein category: stacks, vertical ribbons, linear combinations that vanish
in a cube, and isotopies.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-! ### Stacks and vertical ribbons -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under `f × id` and its retraction to a half of `M × [0, 1]` commute. -/
theorem SurfaceFigure.mapSpace_surfaceSqueeze_map (f : M → N) (top : Bool)
    (T : SurfaceFigure M C) :
    (T.map f).mapSpace (surfaceSqueeze top) = (T.mapSpace (surfaceSqueeze top)).map f := by
  refine Prod.ext ?_ ?_
  · simp only [SurfaceFigure.map, SurfaceFigure.mapSpace, image_image,
      spaceMapDeriv_surfaceSqueeze]
    rfl
  · simp only [SurfaceFigure.map, SurfaceFigure.mapSpace, image_image]
    rfl

/-! ### Parts of figures inside and outside a set -/

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [TopologicalSpace N]
  [ChartedSpace (ℝ × ℝ) N] in
/-- For a map `f` that is injective on `U`, a point over `U` lies in a set over `U` exactly if
its image under `f × id` lies in the image of the set. -/
theorem map_mem_image_iff {f : M → N} {U : Set M} (hinj : InjOn f U) {K : Set (M × ℝ)}
    (hK : ∀ p ∈ K, p.1 ∈ U) {p : M × ℝ} (hp : p.1 ∈ U) :
    (f p.1, p.2) ∈ (fun p : M × ℝ => (f p.1, p.2)) '' K ↔ p ∈ K := by
  constructor
  · rintro ⟨p', hp', h⟩
    have h1 : p'.1 = p.1 := hinj (hK p' hp') hp (congrArg (fun z : N × ℝ => z.1) h)
    have h2 : p'.2 = p.2 := congrArg (fun z : N × ℝ => z.2) h
    rwa [show p = p' from (Prod.ext h1 h2).symm]
  · exact fun h => ⟨p, h, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part inside the image of a set of the image of a figure under `f × id` is the image of
the part of the figure inside the set, for a map `f` that is injective on a set `U` over which
the figure and the set lie. -/
theorem SurfaceFigure.inside_map {f : M → N} {U : Set M} (hinj : InjOn f U)
    {S : SurfaceFigure M C} {K : Set (M × ℝ)} (hS₁ : ∀ z ∈ S.1, z.1.1 ∈ U)
    (hS₂ : ∀ w ∈ S.2, ∀ q, (w.1 q).1 ∈ U) (hK : ∀ p ∈ K, p.1 ∈ U) :
    (S.map f).inside ((fun p : M × ℝ => (f p.1, p.2)) '' K) = (S.inside K).map f := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceFigure.inside, SurfaceFigure.map, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hK'⟩
      exact ⟨z₀, ⟨hz₀, (map_mem_image_iff hinj hK (hS₁ z₀ hz₀)).1 hK'⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, (map_mem_image_iff hinj hK (hS₁ z₀ hz₀)).2 hz₀K⟩
  · ext w
    simp only [SurfaceFigure.inside, SurfaceFigure.map, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨w₀, hw₀, rfl⟩, ⟨_, ⟨q, rfl⟩, hq⟩⟩
      exact ⟨w₀, ⟨hw₀, ⟨_, ⟨q, rfl⟩, (map_mem_image_iff hinj hK (hS₂ w₀ hw₀ q)).1 hq⟩⟩, rfl⟩
    · rintro ⟨w₀, ⟨hw₀, ⟨_, ⟨q, rfl⟩, hq⟩⟩, rfl⟩
      exact ⟨⟨w₀, hw₀, rfl⟩, ⟨_, ⟨q, rfl⟩, (map_mem_image_iff hinj hK (hS₂ w₀ hw₀ q)).2 hq⟩⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part away from the image of a set of the image of a figure under `f × id` is the image
of the part of the figure away from the set, for a map `f` that is injective on a set `U` over
which the figure and the set lie. -/
theorem SurfaceFigure.outside_map {f : M → N} {U : Set M} (hinj : InjOn f U)
    {S : SurfaceFigure M C} {K : Set (M × ℝ)} (hS₁ : ∀ z ∈ S.1, z.1.1 ∈ U)
    (hS₂ : ∀ w ∈ S.2, ∀ q, (w.1 q).1 ∈ U) (hK : ∀ p ∈ K, p.1 ∈ U) :
    (S.map f).outside ((fun p : M × ℝ => (f p.1, p.2)) '' K) = (S.outside K).map f := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceFigure.outside, SurfaceFigure.map, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hK'⟩
      exact ⟨z₀, ⟨hz₀, fun h => hK' ((map_mem_image_iff hinj hK (hS₁ z₀ hz₀)).2 h)⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, fun h => hz₀K ((map_mem_image_iff hinj hK (hS₁ z₀ hz₀)).1 h)⟩
  · ext w
    simp only [SurfaceFigure.outside, SurfaceFigure.map, mem_ofPred_eq, mem_image,
      Set.disjoint_left]
    constructor
    · rintro ⟨⟨w₀, hw₀, rfl⟩, hd⟩
      refine ⟨w₀, ⟨hw₀, ?_⟩, rfl⟩
      rintro _ ⟨q, rfl⟩ hq
      exact hd ⟨q, rfl⟩ ((map_mem_image_iff hinj hK (hS₂ w₀ hw₀ q)).2 hq)
    · rintro ⟨w₀, ⟨hw₀, hd⟩, rfl⟩
      refine ⟨⟨w₀, hw₀, rfl⟩, ?_⟩
      rintro _ ⟨q, rfl⟩ hq
      exact hd ⟨q, rfl⟩ ((map_mem_image_iff hinj hK (hS₂ w₀ hw₀ q)).1 hq)

/-! ### Cubes -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image in `N × ℝ` of a figure in space under the composite of a map `ε` into `M × ℝ` and
`f × id` is the image under `f × id` of its image under `ε`. -/
theorem Figure.push_map {f : M → N}
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (ε y).1) x)
    (T : Figure C) :
    T.push (fun x => (f (ε x).1, (ε x).2)) = (T.push ε).map f := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.push, SurfaceFigure.map, image_image]
    refine image_congr fun z _ => ?_
    rw [spaceDeriv_map (hf _) (hε _), spaceDeriv_map (hf _) (hε _)]
  · simp only [Figure.push, SurfaceFigure.map, image_image]
    rfl

/-- The image of an embedded cube of the surface `U` under `f × id`, for an
orientation-preserving embedding `f` of `U` into the surface `V`, is an embedded cube of
`V`. -/
theorem IsSurfaceCube.map {U : Opens M} {ε : ℝ × ℝ × ℝ → M × ℝ} (hε : IsSurfaceCube U ε)
    (f : M → N) (V : Opens N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    IsSurfaceCube V (fun x => (f (ε x).1, (ε x).2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hε
  refine ⟨hf.comp h1, h2, ?_, fun x hx => ⟨hV _ (h4 x hx).1, (h4 x hx).2.1, ?_⟩⟩
  · intro x hx y hy h
    have e1 : (ε x).1 = (ε y).1 :=
      hinj (h4 x hx).1 (h4 y hy).1 (congrArg (fun z : N × ℝ => z.1) h)
    have e2 : (ε x).2 = (ε y).2 := congrArg (fun z : N × ℝ => z.2) h
    exact h3 hx hy (Prod.ext e1 e2)
  · have e := fun w => spaceDeriv_map (g := ε) (x := x) (hf.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp)) w
    rw [e, e, e, det3_mapDeriv]
    exact mul_pos (hdet _ (h4 x hx).1) (h4 x hx).2.2

/-! ### Conjugation of maps of space by an embedding -/

/-- The chain rule for a map `Ψ` of `N × ℝ` that `f × id` intertwines with a map `Φ` of
`M × ℝ`: the differential of `f × id` intertwines the differentials of `Φ` and `Ψ`. -/
theorem mapDeriv_spaceMapDeriv {f : M → N} {Φ : M × ℝ → M × ℝ} {Ψ : N × ℝ → N × ℝ}
    (h : ∀ p : M × ℝ, Ψ (f p.1, p.2) = (f (Φ p).1, (Φ p).2)) (q : M × ℝ)
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Φ y).1) q)
    (hΨ₁ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Ψ y).1)
      (f q.1, q.2))
    (hΨ₂ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Ψ y).2)
      (f q.1, q.2)) (v : ℝ × ℝ × ℝ) :
    mapDeriv f (Φ q).1 (spaceMapDeriv Φ q v) =
      spaceMapDeriv Ψ (f q.1, q.2) (mapDeriv f q.1 v) := by
  have hF := hasMFDerivAt_map_prod (hf q.1)
  have e1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      ((fun y => (Ψ y).1) ∘ fun y : M × ℝ => (f y.1, y.2)) q = _ :=
    mfderiv_comp q hΨ₁ hF.mdifferentiableAt
  have e1' : ((fun y => (Ψ y).1) ∘ fun y : M × ℝ => (f y.1, y.2)) =
      f ∘ fun y => (Φ y).1 := funext fun y => congrArg Prod.fst (h y)
  have e1'' : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (f ∘ fun y => (Φ y).1) q = _ :=
    mfderiv_comp q (hf (Φ q).1) hΦ
  have e2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      ((fun y => (Ψ y).2) ∘ fun y : M × ℝ => (f y.1, y.2)) q = _ :=
    mfderiv_comp q hΨ₂ hF.mdifferentiableAt
  have e2' : ((fun y => (Ψ y).2) ∘ fun y : M × ℝ => (f y.1, y.2)) = fun y => (Φ y).2 :=
    funext fun y => congrArg Prod.snd (h y)
  rw [e1', e1'', hF.mfderiv] at e1
  rw [e2', hF.mfderiv] at e2
  have k1 := congrArg (fun L => L ((v.1, v.2.1), v.2.2)) e1
  have k2 := congrArg (fun L => L ((v.1, v.2.1), v.2.2)) e2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg Prod.fst k1 :)
  · exact (congrArg Prod.snd k1 :)
  · exact (k2 :)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image under `f × id` of the image of a figure under a map `Φ` of `M × ℝ` is the image
under `Ψ` of its image under `f × id`, when `f × id` intertwines `Φ` and `Ψ`. -/
theorem SurfaceFigure.map_mapSpace {f : M → N} {Φ : M × ℝ → M × ℝ} {Ψ : N × ℝ → N × ℝ}
    (h : ∀ p : M × ℝ, Ψ (f p.1, p.2) = (f (Φ p).1, (Φ p).2))
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hΦ : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Φ y).1) q)
    (hΨ₁ : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y => (Ψ y).1) q)
    (hΨ₂ : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (Ψ y).2) q)
    (T : SurfaceFigure M C) : (T.mapSpace Φ).map f = (T.map f).mapSpace Ψ := by
  refine Prod.ext ?_ ?_
  · simp only [SurfaceFigure.map, SurfaceFigure.mapSpace, image_image]
    refine image_congr fun z _ => ?_
    rw [h, mapDeriv_spaceMapDeriv h z.1 hf (hΦ _) (hΨ₁ _) (hΨ₂ _),
      mapDeriv_spaceMapDeriv h z.1 hf (hΦ _) (hΨ₁ _) (hΨ₂ _)]
  · simp only [SurfaceFigure.map, SurfaceFigure.mapSpace, image_image]
    refine image_congr fun w _ => ?_
    exact Prod.ext (funext fun q => (h _).symm) rfl

/-- The conjugate by `f × id` of a map `Φ` of `M × ℝ` into itself, for a map `f` of the surface
`M` to the surface `N`: the point `(f p, s)` goes to the image under `f × id` of `Φ (p, s)`, and
the points off the image of `f × id` are fixed. -/
def conjSpace (f : M → N) (Φ : M × ℝ → M × ℝ) (q : N × ℝ) : N × ℝ :=
  open Classical in
  if h : ∃ p : M × ℝ, (f p.1, p.2) = q then (f (Φ h.choose).1, (Φ h.choose).2) else q

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [TopologicalSpace N]
  [ChartedSpace (ℝ × ℝ) N] in
/-- For an injective map `f`, the conjugate of `Φ` by `f × id` is intertwined with `Φ` by
`f × id`. -/
theorem conjSpace_apply {f : M → N} (hinj : Function.Injective f) (Φ : M × ℝ → M × ℝ)
    (p : M × ℝ) : conjSpace f Φ (f p.1, p.2) = (f (Φ p).1, (Φ p).2) := by
  have h : ∃ p' : M × ℝ, (f p'.1, p'.2) = (f p.1, p.2) := ⟨p, rfl⟩
  have e : h.choose = p :=
    Prod.ext (hinj (congrArg (fun z : N × ℝ => z.1) h.choose_spec))
      (congrArg (fun z : N × ℝ => z.2) h.choose_spec)
  unfold conjSpace
  rw [dif_pos h, e]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [TopologicalSpace N]
  [ChartedSpace (ℝ × ℝ) N] in
/-- The conjugate of `Φ` by `f × id`, for an injective map `f`, fixes every point whose preimages
under `f × id` are fixed by `Φ`. -/
theorem conjSpace_eq_self {f : M → N} (hinj : Function.Injective f) {Φ : M × ℝ → M × ℝ}
    {q : N × ℝ} (h : ∀ p : M × ℝ, (f p.1, p.2) = q → Φ p = p) : conjSpace f Φ q = q := by
  by_cases hq : ∃ p : M × ℝ, (f p.1, p.2) = q
  · obtain ⟨p, rfl⟩ := hq
    rw [conjSpace_apply hinj, h p rfl]
  · unfold conjSpace
    rw [dif_neg hq]

omit [ChartedSpace (ℝ × ℝ) M] [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) N] [TopologicalSpace N] in
/-- A linear map of the plane with positive determinant is bijective. -/
theorem bijective_of_det_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : 0 < L.det) :
    Function.Bijective L :=
  ⟨injective_of_det_pos hL,
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (injective_of_det_pos hL)⟩

/-- A smooth map of surfaces whose differential has a positive determinant everywhere is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_det_pos [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f := by
  intro x
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ)))
    (Filter.Eventually.of_forall fun y => hf y) (bijective_of_det_pos (hdet x))

/-- The conjugate by `f × id` of a smooth family of maps of `M × ℝ` that fix the points off a
compact set is a smooth family of maps of `N × ℝ`, for an orientation-preserving embedding `f`
of the surface `M` into a Hausdorff surface `N`. -/
theorem contMDiff_conjSpace [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
    [T2Space N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hinj : Function.Injective f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    {H : ℝ → M × ℝ → M × ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2))
    {K : Set (M × ℝ)} (hK : IsCompact K) (hfix : ∀ t, ∀ q ∉ K, H t q = q) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × N × ℝ => conjSpace f (H z.1) z.2) := by
  have hFc : Continuous (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) :=
    (hf.continuous.comp continuous_fst).prodMk continuous_snd
  have hKc : IsClosed ((fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) '' K) := (hK.image hFc).isClosed
  intro z
  by_cases hz : z.2 ∈ (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) '' K
  · obtain ⟨p₀, hp₀, hz2⟩ := hz
    have hloc := isLocalDiffeomorph_of_det_pos hf hdet p₀.1
    have hopen : IsOpen {z : ℝ × N × ℝ | z.2.1 ∈ hloc.localInverse.source} :=
      hloc.localInverse_open_source.preimage (continuous_fst.comp continuous_snd)
    have hzmem : z ∈ {z : ℝ × N × ℝ | z.2.1 ∈ hloc.localInverse.source} := by
      show z.2.1 ∈ hloc.localInverse.source
      rw [← hz2]
      exact hloc.localInverse_mem_source
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun z : ℝ × N × ℝ => ((z.1, (hloc.localInverse z.2.1, z.2.2)) : ℝ × M × ℝ))
        {z : ℝ × N × ℝ | z.2.1 ∈ hloc.localInverse.source} := by
      refine contMDiffOn_fst.prodMk (ContMDiffOn.prodMk ?_
        (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
      exact hloc.localInverse_contMDiffOn.comp
        (contMDiff_fst.comp contMDiff_snd).contMDiffOn fun _ h => h
    have h2 := hH.comp_contMDiffOn h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × N × ℝ => ((f (H z.1 (hloc.localInverse z.2.1, z.2.2)).1,
          (H z.1 (hloc.localInverse z.2.1, z.2.2)).2) : N × ℝ))
        {z : ℝ × N × ℝ | z.2.1 ∈ hloc.localInverse.source} :=
      ((hf.comp contMDiff_fst).prodMk contMDiff_snd).comp_contMDiffOn h2
    refine (h3.contMDiffAt (hopen.mem_nhds hzmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hzmem] with z' hz'
    have e : z'.2 = (f (hloc.localInverse z'.2.1, z'.2.2).1, (hloc.localInverse z'.2.1, z'.2.2).2) :=
      Prod.ext (hloc.localInverse_right_inv hz').symm rfl
    exact (congrArg (conjSpace f (H z'.1)) e).trans (conjSpace_apply hinj _ _)
  · have hopen : IsOpen {z : ℝ × N × ℝ | z.2 ∉ (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) '' K} :=
      hKc.isOpen_compl.preimage continuous_snd
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    exact conjSpace_eq_self hinj fun p hp => hfix _ p fun hpK => hz' ⟨p, hpK, hp⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]

/-! ### Stacks, vertical ribbons and cubes of diagrams -/

/-- The points of the ribbons in the figure of a diagram over the surface `U` lie over `U`. -/
theorem SurfaceDiagram.fst_mem_of_mem_figure {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B) :
    ∀ z ∈ S.figure.1, z.1.1 ∈ U := by
  rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  exact S.strand_fst_mem r hs

/-- The squares in the figure of a diagram over the surface `U` lie over `U`. -/
theorem SurfaceDiagram.fst_mem_of_mem_figure_snd {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B) :
    ∀ w ∈ S.figure.2, ∀ q, (w.1 q).1 ∈ U := by
  rintro _ ⟨c, rfl⟩ q
  exact (S.plaque_mem c q.1 q.2).1

section

variable {U : Opens M} {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (f : M → N) (V : Opens N)
  (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
  (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hf hV hinj hdet in
/-- The image of a stack of two diagrams under an embedding of surfaces is a stack of their
images. -/
theorem SurfaceDiagram.IsStack.map {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U A D} (h : F.IsStack G H) :
    (F.map f V hf hV hinj hdet).IsStack (G.map f V hf hV hinj hdet)
      (H.map f V hf hV hinj hdet) := by
  unfold SurfaceDiagram.IsStack at h ⊢
  simp only [SurfaceDiagram.figure_map, SurfaceFigure.mapSpace_surfaceSqueeze_map]
  refine ⟨?_, ?_⟩
  · change _ '' H.figure.1 = _ '' _ ∪ _ '' _
    rw [h.1, image_union]
  · change _ '' H.figure.2 = _ '' _ ∪ _ '' _
    rw [h.2, image_union]

include hf hV hinj hdet in
/-- The image of a diagram of vertical ribbons under an embedding of surfaces is a diagram of
vertical ribbons. -/
theorem SurfaceDiagram.IsVertical.map {E : SurfaceDiagram U A A} (h : E.IsVertical) :
    (E.map f V hf hV hinj hdet).IsVertical := by
  unfold SurfaceDiagram.IsVertical at h ⊢
  rw [SurfaceDiagram.figure_map, h]
  exact (SurfaceBoundary.cylinder_map A f V hV hinj _).symm

include hf hV hinj hdet in
/-- The images under an embedding of surfaces of the diagrams of a linear combination that
vanishes in a cube form, with the same coefficients, a linear combination that vanishes in a
cube: the image of the cube. -/
theorem SurfaceDiagram.IsCubeRelation.map [BraidedCategory C] [Preadditive C] (k : Type w)
    [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U A B}
    (hT : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).map f V hf hV hinj hdet := by
  obtain ⟨hθ, ε, X, Y, D, hε, h1, h2, h3⟩ := hT
  choose E E' hdef hfig h1 using h1
  have hK : ∀ p ∈ ε '' Icc (0 : ℝ × ℝ × ℝ) 1, p.1 ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hε.2.2.2 x hx).1
  have hi : (fun x => ((f (ε x).1, (ε x).2) : N × ℝ)) '' Icc (0 : ℝ × ℝ × ℝ) 1 =
      (fun p : M × ℝ => (f p.1, p.2)) '' (ε '' Icc (0 : ℝ × ℝ × ℝ) 1) := by
    rw [image_image]
  refine ⟨hθ, fun x => (f (ε x).1, (ε x).2), X, Y, D, hε.map f V hf hV hinj hdet,
    fun i => ⟨E i, E' i, hdef i, hfig i, ?_⟩, fun i j => ?_, h3⟩
  · rw [hi, SurfaceDiagram.figure_map, SurfaceFigure.inside_map hinj
      (T i).fst_mem_of_mem_figure (T i).fst_mem_of_mem_figure_snd hK, h1,
      Figure.push_map (fun p => hf.mdifferentiableAt (by simp))
        (fun x => hε.1.mdifferentiableAt (by simp))]
  · rw [hi, SurfaceDiagram.figure_map, SurfaceDiagram.figure_map, SurfaceFigure.outside_map hinj
      (T i).fst_mem_of_mem_figure (T i).fst_mem_of_mem_figure_snd hK,
      SurfaceFigure.outside_map hinj (T j).fst_mem_of_mem_figure
        (T j).fst_mem_of_mem_figure_snd hK, h2 i j]

end

/-! ### Isotopies -/

section

variable [T2Space N] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  (f : M → N) (V : Opens N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
  (hV : ∀ p ∈ U, f p ∈ V) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hf hV hinj hdet in
/-- The images of two isotopic diagrams under an orientation-preserving embedding of a surface
into a Hausdorff surface are isotopic: the isotopy is conjugated by `f × id`, and its 3-ball
goes to its image. -/
theorem SurfaceDiagram.IsotopicB.map {S S' : SurfaceDiagram U A B} (h : S.IsotopicB S') :
    (S.map f V hf hV hinj.injOn fun p _ => hdet p).IsotopicB
      (S'.map f V hf hV hinj.injOn fun p _ => hdet p) := by
  obtain ⟨H, hsm, h0, ⟨K, ⟨e⟩, hKU, hKfix⟩, hinjS, hfig⟩ := h
  have hcb : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hKs : CompactSpace K := e.symm.compactSpace
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 hKs
  have hfixK : ∀ t, ∀ q ∉ K, H t q = q := fun t q hq =>
    hKfix t q fun hq' => hq (interior_subset hq')
  have hHt : ∀ t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (H t) :=
    fun t => hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hconj : ∀ t (p : M × ℝ), conjSpace f (H t) (f p.1, p.2) = (f (H t p).1, (H t p).2) :=
    fun t p => conjSpace_apply hinj _ p
  have hsm' := contMDiff_conjSpace hf hinj hdet hsm hKc hfixK
  have hΨ : ∀ t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (conjSpace f (H t)) := fun t => hsm'.comp (contMDiff_const.prodMk contMDiff_id)
  have hcomm : ∀ t (T : SurfaceFigure M C),
      (T.mapSpace (H t)).map f = (T.map f).mapSpace (conjSpace f (H t)) := fun t T =>
    SurfaceFigure.map_mapSpace (hconj t) (fun p => hf.mdifferentiableAt (by simp))
      (fun q => (contMDiff_fst.comp (hHt t)).mdifferentiableAt (by simp))
      (fun q => (contMDiff_fst.comp (hΨ t)).mdifferentiableAt (by simp))
      (fun q => (contMDiff_snd.comp (hΨ t)).mdifferentiableAt (by simp)) T
  have hFc : Continuous (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) :=
    (hf.continuous.comp continuous_fst).prodMk continuous_snd
  have hFinj : Function.Injective (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) := fun p p' hpp =>
    Prod.ext (hinj (congrArg (fun z : N × ℝ => z.1) hpp)) (congrArg (fun z : N × ℝ => z.2) hpp)
  have hFo : IsOpenMap (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) :=
    (isLocalDiffeomorph_of_det_pos hf hdet).isOpenMap.prodMap IsOpenMap.id
  refine ⟨fun t => conjSpace f (H t), hsm', fun q => ?_,
    ⟨(fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) '' K, ?_, ?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, ?_⟩
  · exact conjSpace_eq_self hinj fun p _ => h0 p
  · have e' : K ≃ₜ (fun p : M × ℝ => ((f p.1, p.2) : N × ℝ)) '' K :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.image _ K hFinj)
        ((hFc.comp continuous_subtype_val).subtype_mk _)
    exact ⟨e'.symm.trans e⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨closure_mono ?_ (image_closure_subset_closure_image hf.continuous
      ⟨p.1, (hKU hp).1, rfl⟩), (hKU hp).2⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hV y hy
  · intro t q hq
    refine conjSpace_eq_self hinj fun p hp => hKfix t p fun hpK => hq ?_
    exact interior_maximal (image_mono interior_subset) (hFo _ isOpen_interior) ⟨p, hpK, hp⟩
  · rw [SurfaceDiagram.support_map]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ hpp
    have hpp' : conjSpace f (H t) (f p.1, p.2) = conjSpace f (H t) (f p'.1, p'.2) := hpp
    rw [hconj, hconj] at hpp'
    rw [(hinjS t ht).1 hp hp' (hFinj hpp')]
  · obtain ⟨E, hE⟩ := (hinjS t ht).2
    exact ⟨E.map f V hf hV hinj.injOn fun p _ => hdet p, by
      rw [SurfaceDiagram.figure_map, hE, hcomm, SurfaceDiagram.figure_map]⟩
  · rw [SurfaceDiagram.figure_map, forgetParameters_mapSurface, hfig, ← forgetParameters_mapSurface,
      hcomm, SurfaceDiagram.figure_map]

open FurtherNotions.RibbonGraphB.SurfaceDiagram in
omit [T2Space N] in
/-- The image of a smooth family of ribbon diagrams under an embedding of surfaces is a smooth family
of ribbon diagrams. -/
theorem SurfaceDiagram.isDeformationStep_map {E E' : SurfaceDiagram U A B}
    (h : IsDeformationStep E E') (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    IsDeformationStep (E.map f V hf hV hinj hdet) (E'.map f V hf hV hinj hdet) := by
  have key : ∀ (S : SurfaceDiagram U A B) (d : Data C M), data S = d →
      data (S.map f V hf hV hinj hdet) = ⟨d.1, d.2.1,
        fun r s => (f (d.2.2.1 r s).1, (d.2.2.1 r s).2),
        fun r s => mapDeriv f (d.2.2.1 r s).1 (d.2.2.2.1 r s),
        fun c q => (f (d.2.2.2.2 c q).1, (d.2.2.2.2 c q).2)⟩ := by
    rintro S _ rfl
    rfl
  obtain ⟨γ, ν, κ, hs, hS, h0, h1⟩ := h
  refine ⟨fun r p => (f (γ r p).1, (γ r p).2), fun r p => mapDeriv f (γ r p).1 (ν r p),
    fun c p => (f (κ c p).1, (κ c p).2),
    ⟨fun r => ⟨hf.comp_contMDiffOn (hs.strand r).1, (hs.strand r).2⟩,
      fun r => ⟨(ContMDiff.contMDiff_tangentMap hf le_rfl).comp_contMDiffOn (hs.framing r).1,
        (hs.framing r).2⟩,
      fun c => ⟨hf.comp_contMDiffOn (hs.plaque c).1, (hs.plaque c).2⟩⟩,
    fun t ht => ?_, key E _ h0, key E' _ h1⟩
  obtain ⟨S, hS⟩ := hS t ht
  exact ⟨S.map f V hf hV hinj hdet, key S _ hS⟩

include hf hV hinj hdet in
/-- The images of two isomorphic diagrams under an orientation-preserving embedding of a
surface into a Hausdorff surface are isomorphic. -/
theorem SurfaceDiagram.Isomorphic.map {S S' : SurfaceDiagram U A B} (h : S.Isomorphic S') :
    (S.map f V hf hV hinj.injOn fun p _ => hdet p).Isomorphic
      (S'.map f V hf hV hinj.injOn fun p _ => hdet p) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (h.imp (·.map f V hf hV hinj hdet) fun h =>
      SurfaceDiagram.isDeformationStep_map h f V hf hV hinj.injOn fun p _ => hdet p)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end

/-! ### The relations of the skein category for the images -/

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) [T2Space N]
  (f : M → N) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N} (hV : ∀ p ∈ U, f p ∈ V)
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The images of isomorphic diagrams under an orientation-preserving embedding of surfaces
give the same morphism of the skein category. -/
theorem homMk_map_eq_of_isomorphic {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    homMk k θ (T.map f V hf hV hinj.injOn fun p _ => hdet p) =
      homMk k θ (T'.map f V hf hV hinj.injOn fun p _ => hdet p) :=
  homMk_eq_of_isomorphic k θ (h.map f V hf hV hinj hdet)

omit [T2Space N] in
/-- The composite of the morphisms of the images of two diagrams under an embedding of surfaces
is the morphism of the image of each of their stacks. -/
theorem homMk_map_comp_homMk_map {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack G H) :
    homMk k θ (F.map f V hf hV hinj.injOn fun p _ => hdet p) ≫
        homMk k θ (G.map f V hf hV hinj.injOn fun p _ => hdet p) =
      homMk k θ (H.map f V hf hV hinj.injOn fun p _ => hdet p) :=
  homMk_comp_homMk k θ (h.map f V hf hV hinj.injOn fun p _ => hdet p)

omit [T2Space N] in
/-- The image of a diagram of vertical ribbons under an embedding of surfaces gives the
identity of the image of its boundary. -/
theorem homMk_map_eq_id {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    homMk k θ (E.map f V hf hV hinj.injOn fun p _ => hdet p) =
      𝟙 (obj k θ (X.map f V hV hinj.injOn fun p _ => injective_of_det_pos (hdet p))) :=
  homMk_eq_id k θ (h.map f V hf hV hinj.injOn fun p _ => hdet p)

omit [T2Space N] in
/-- The images under an embedding of surfaces of the diagrams of a linear combination that
vanishes in a cube have, with the same coefficients, the sum zero in the skein category. -/
theorem sum_smul_homMk_map_eq_zero {n : ℕ} (a : Fin n → k) (T : Fin n → SurfaceDiagram U X Y)
    (h : SurfaceDiagram.IsCubeRelation k θ a T) :
    ∑ i, a i • homMk k θ ((T i).map f V hf hV hinj.injOn fun p _ => hdet p) = 0 :=
  sum_smul_homMk_eq_zero k θ a _ (h.map f V hf hV hinj.injOn (fun p _ => hdet p) k θ)

end SkeinCat

end RibbonGraphB
