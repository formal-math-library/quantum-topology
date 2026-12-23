/-
A finer labelling of the sides of a family of ideal triangles: the projection of its glued space
onto the glued space of the coarser labelling is a cut along a wall curve.
-/
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.Cut.WallCut
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Skein.StripGluing

/-!
# Ungluing sides of a glued space of ideal triangles

Let `side₁` and `side` be two labellings of the sides of one family of ideal triangles, the
first finer than the second: `side f k = ψ (side₁ f k)`.  The glued space of `side₁` is the
glued space of `side` cut open along the edges whose sides are free for `side₁` and glued for
`side`; the union of these edges is the *seam*.  The map
`Surface.IdealRealization.map id _ ψ _` between the two glued spaces is a cut along the seam, in
the sense of `Skein.IsWallCut`.

## Main definitions

* `Surface.IdealRealization.seam side₁ side`: the union of the images in the glued space of
  `side` of the sides that are free for `side₁` and glued for `side`.

## Main statements

* `Surface.IdealTriangulation.isSmooth_ofSide`: a glued space of ideal triangles is smoothly
  triangulated by its triangles.
* `Surface.IdealRealization.isCutMap_map`: the projection of an ungluing is a cut map.
* `Surface.IdealRealization.isWallCurve_seam`: the seam is a wall curve.
* `Surface.IdealRealization.isWallCut_map`: the projection of an ungluing cuts the glued space
  along the seam.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

/-- A glued space of finitely many ideal triangles is smoothly triangulated by its triangles, for
the orientation given by the charts. -/
theorem IdealTriangulation.isSmooth_ofSide {F E : Type*} [Finite F] {side : F → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] (hsurj : ∀ e, ∃ f k, side f k = e) :
    (IdealTriangulation.ofSide side hsurj hs.out).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace side f,
      fun _ hp => IdealRealization.planeFace_of_mem f hp,
      IdealRealization.contMDiffOn_planeFace f,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩

namespace IdealRealization

variable {F E₁ E : Type*} {side₁ : F → Fin 3 → E₁} {side : F → Fin 3 → E}

/-- The *seam* of a finer labelling `side₁` in the glued space of the labelling `side`: the
points of the sides that are glued to no other side for `side₁`, and to another side for
`side`. -/
def seam (side₁ : F → Fin 3 → E₁) (side : F → Fin 3 → E) : Set (IdealRealization side) :=
  {z | ∃ (f : F) (k : Fin 3) (x : idealTriangle), IsBoundarySide side₁ f k ∧
    ¬ IsBoundarySide side f k ∧ (x : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side f x = z}

/-- A side that is free for a labelling is free for every finer labelling. -/
theorem IsBoundarySide.of_comp {ψ : E₁ → E} (h : ∀ f k, side f k = ψ (side₁ f k)) {f : F}
    {k : Fin 3} (hb : IsBoundarySide side f k) : IsBoundarySide side₁ f k :=
  fun p hp => hb p (by rw [h, h, hp])

/-- Two different sides with the same coarse label and different fine labels, the labelling
being finer: both are free for the finer labelling. -/
theorem isBoundarySide_of_ne {ψ : E₁ → E} (hs : SideLeTwo side)
    (h : ∀ f k, side f k = ψ (side₁ f k)) {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hkl : side f k = side g l) (h₁ : side₁ f k ≠ side₁ g l) : IsBoundarySide side₁ f k := by
  intro p hp
  have hp' : side p.1 p.2 = side f k := by rw [h, h, hp]
  rcases hs p (f, k) (g, l) hp' hkl with e | e | e
  · exact e
  · exact absurd e hne
  · exact absurd (e ▸ hp).symm h₁

variable [Finite F]

/-- The seam is the union of the edges of the glued space of `side` that have a side which is
free for `side₁` and glued for `side`. -/
theorem seam_eq_iUnion [hs : Fact (SideLeTwo side)] (side₁ : F → Fin 3 → E₁)
    (hsurj : ∀ e, ∃ f k, side f k = e) :
    seam side₁ side = ⋃ e : {e : E // ∃ f k, side f k = e ∧ IsBoundarySide side₁ f k ∧
        ¬ IsBoundarySide side f k},
      (IdealTriangulation.ofSide side hsurj hs.out).edgeSet e.1 := by
  ext z
  simp only [seam, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨f, k, x, h1, h2, hx, rfl⟩
    exact ⟨⟨side f k, f, k, rfl, h1, h2⟩, f, k, x, rfl, hx, rfl⟩
  · rintro ⟨⟨e, f, k, rfl, h1, h2⟩, hz⟩
    have hz' : z ∈ (IdealTriangulation.ofSide side hsurj hs.out).faceMap f ''
        {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
      (IdealTriangulation.edgeSet_side (IdealTriangulation.ofSide side hsurj hs.out) f k) ▸ hz
    obtain ⟨x, hx, rfl⟩ := hz'
    exact ⟨f, k, x, h1, h2, hx, rfl⟩

/-- **The seam is a wall curve.** -/
theorem isWallCurve_seam [hs : Fact (SideLeTwo side)] (side₁ : F → Fin 3 → E₁)
    (hsurj : ∀ e, ∃ f k, side f k = e) : Skein.IsWallCurve (𝓡∂ 2) (seam side₁ side) := by
  set lam := IdealTriangulation.ofSide side hsurj hs.out with hlam
  have hsm : lam.IsSmooth (𝓡∂ 2) orientation := IdealTriangulation.isSmooth_ofSide hsurj
  have := lam.finite_edges
  rw [seam_eq_iUnion side₁ hsurj]
  refine Skein.IsWallCurve.iUnion (fun e => ?_) fun e e' hee => ?_
  · obtain ⟨e, f, k, rfl, -, h2⟩ := e
    refine hsm.isWallCurve_edgeSet ?_
    rintro ⟨p, -, huniq⟩
    exact h2 fun q hq => (huniq q hq).trans (huniq (f, k) rfl).symm
  · exact lam.edgeSet_disjoint fun h => hee (Subtype.ext h)

variable [hs₁ : Fact (SideLeTwo side₁)] [hs : Fact (SideLeTwo side)]

/-- **The projection of an ungluing is a cut map**: the map from the glued space of a finer
labelling of the sides onto the glued space of a coarser one cuts it along the seam. -/
theorem isCutMap_map (ψ : E₁ → E) (h : ∀ f k, side f k = ψ (side₁ f k))
    (hsurj₁ : ∀ e, ∃ f k, side₁ f k = e) (hsurj : ∀ e, ∃ f k, side f k = e) :
    Skein.IsCutMap (map (side₁ := side₁) (side := side) id Function.injective_id ψ h)
      (seam side₁ side) := by
  set j := map (side₁ := side₁) (side := side) id Function.injective_id ψ h with hj
  set lam := IdealTriangulation.ofSide side hsurj hs.out with hlam
  set lam₁ := IdealTriangulation.ofSide side₁ hsurj₁ hs₁.out with hlam₁
  have hjmk : ∀ f x, j (mk side₁ f x) = mk side f x := fun f x => rfl
  let U : IdealTriangulation.Ungluing lam F E₁ := ⟨side₁, Equiv.refl F, ψ, h⟩
  have hU : U.proj = j := by
    funext z
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rfl
  have hclosed : IsClosedMap j := hU ▸ U.isClosedMap_proj
  -- the fibres of the projection
  have hfib : ∀ {f g : F} {x y : idealTriangle}, mk side f x = mk side g y →
      mk side₁ f x = mk side₁ g y ∨ ∃ k l, (f, k) ≠ (g, l) ∧ side f k = side g l ∧
        side₁ f k ≠ side₁ g l ∧ (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (y : Fin 3 → ℝ) (l + 2) = 0 := by
    intro f g x y hxy
    rcases (mk_eq_mk_iff hs.out).1 hxy with ⟨rfl, rfl⟩ | ⟨k, l, hne, hkl, hx, hy, h1, h2⟩
    · exact Or.inl rfl
    · by_cases h₁ : side₁ f k = side₁ g l
      · exact Or.inl (mk_eq_mk_of_glued ⟨k, l, hne, h₁, hx, hy, h1, h2⟩)
      · exact Or.inr ⟨k, l, hne, hkl, h₁, hx, hy⟩
  have hseam : ∀ {f g : F} {k l : Fin 3} {x : idealTriangle}, (f, k) ≠ (g, l) →
      side f k = side g l → side₁ f k ≠ side₁ g l → (x : Fin 3 → ℝ) (k + 2) = 0 →
      mk side f x ∈ seam side₁ side := fun {f g k l x} hne hkl h₁ hx =>
    ⟨f, k, x, isBoundarySide_of_ne hs.out h hne hkl h₁,
      fun hb => hne (hb (g, l) hkl.symm).symm, hx, rfl⟩
  have hnotb : ∀ {z : IdealRealization side}, z ∈ seam side₁ side →
      z ∉ (𝓡∂ 2).boundary (IdealRealization side) := by
    rintro _ ⟨f, k, x, -, h2, hx, rfl⟩ hb
    obtain ⟨k', hx', hb'⟩ := (mk_mem_boundary_iff f x).1 hb
    obtain rfl : k' = k := side_unique x.2 hx' hx
    exact h2 hb'
  refine ⟨contMDiff_map _ _ _ _ _,
    (preserves_map (side₁ := side₁) (side := side) id Function.injective_id ψ
      h).injective_mfderiv, fun z => ?_, hclosed, ?_, fun z => ?_, fun z hz => ?_,
    fun z z' hzz => ?_, fun z z' z'' h1 h2 => ?_, fun z z' hzz hcomp => ?_⟩
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    exact ⟨mk side₁ f x, rfl⟩
  · exact (isWallCurve_seam side₁ hsurj).isClosed
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [hjmk]
    constructor
    · intro hz
      refine ⟨?_, hnotb hz⟩
      obtain ⟨g, l, y, hb₁, hb, hy, hgy⟩ := hz
      rcases (mk_eq_mk_iff hs.out).1 hgy with ⟨rfl, rfl⟩ | ⟨k₀, l₀, hne, hkl, hy', hx, -, -⟩
      · exact (mk_mem_boundary_iff g y).2 ⟨l, hy, hb₁⟩
      · obtain rfl : k₀ = l := side_unique y.2 hy' hy
        refine (mk_mem_boundary_iff f x).2 ⟨l₀, hx, ?_⟩
        refine isBoundarySide_of_ne hs.out h (fun e => hne e.symm) hkl.symm fun e => ?_
        exact hne (hb₁ (f, l₀) e).symm
    · rintro ⟨hz, hb⟩
      obtain ⟨k, hx, hk⟩ := (mk_mem_boundary_iff f x).1 hz
      exact ⟨f, k, x, hk, fun hk' => hb ((mk_mem_boundary_iff f x).2 ⟨k, hx, hk'⟩), hx, rfl⟩
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [hjmk] at hz
    obtain ⟨k, hx, hk⟩ := (mk_mem_boundary_iff f x).1 hz
    exact (mk_mem_boundary_iff f x).2 ⟨k, hx, hk.of_comp h⟩
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨g, y, rfl⟩ := exists_rep z'
    rw [hjmk, hjmk] at hzz
    rcases hfib hzz with e | ⟨k, l, hne, hkl, h₁, hx, -⟩
    · exact Or.inl e
    · exact Or.inr (hseam hne hkl h₁ hx)
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨g, y, rfl⟩ := exists_rep z'
    obtain ⟨g', y', rfl⟩ := exists_rep z''
    rw [hjmk, hjmk] at h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3⟩ := hcon
    have g1 : SideGlued side ⟨g, y⟩ ⟨f, x⟩ := by
      rcases (mk_eq_mk_iff hs.out).1 h1.symm with ⟨rfl, rfl⟩ | hg
      · exact absurd rfl c1
      · exact hg
    have g2 : SideGlued side ⟨g, y⟩ ⟨g', y'⟩ := by
      rcases (mk_eq_mk_iff hs.out).1 h2 with ⟨rfl, rfl⟩ | hg
      · exact absurd rfl c2
      · exact hg
    have e := g1.symm.eq_of_glued hs.out g2
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact c3 (by rw [eq_of_heq e])
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨g, y, rfl⟩ := exists_rep z'
    rw [hjmk, hjmk] at hzz
    rcases hfib hzz with e | ⟨k, l, hne, hkl, h₁, hx, hy⟩
    · exact e
    · exfalso
      have hbk : lam₁.IsBoundaryEdge (side₁ f k) :=
        ⟨(f, k), rfl, fun p hp => isBoundarySide_of_ne hs.out h hne hkl h₁ p hp⟩
      have hxk : mk side₁ f x ∈ lam₁.edgeSet (side₁ f k) := ⟨f, k, x, rfl, hx, rfl⟩
      have hyl : mk side₁ g y ∈ lam₁.edgeSet (side₁ g l) := ⟨g, l, y, rfl, hy, rfl⟩
      rw [IdealTriangulation.connectedComponentIn_boundary_eq hbk hxk] at hcomp
      exact Set.disjoint_left.1 (lam₁.edgeSet_disjoint h₁) hcomp hyl

/-- **The projection of an ungluing cuts the glued space along the seam**, a wall curve, and
carries the orientation of the finer glued space to that of the coarser one. -/
theorem isWallCut_map (ψ : E₁ → E) (h : ∀ f k, side f k = ψ (side₁ f k))
    (hsurj₁ : ∀ e, ∃ f k, side₁ f k = e) (hsurj : ∀ e, ∃ f k, side f k = e) :
    Skein.IsWallCut (orientation (side := side₁)) (orientation (side := side))
      (map (side₁ := side₁) (side := side) id Function.injective_id ψ h) (seam side₁ side) :=
  ⟨isCutMap_map ψ h hsurj₁ hsurj, isWallCurve_seam side₁ hsurj, preserves_map _ _ _ _⟩

end IdealRealization

end Surface
