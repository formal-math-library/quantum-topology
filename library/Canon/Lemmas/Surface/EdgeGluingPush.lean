/-
An ideal triangulation is carried by an edge gluing which glues two of its boundary sides with
their directions opposed to an ideal triangulation of the glued surface.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Surface.EdgeGluingSeam
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Pushing an ideal triangulation through an edge gluing

Let `pr : S₀ → S` glue two boundary edges `a` and `b` of a surface `S₀` (`Surface.IsEdgeGluing`),
and let `lam₁` be an ideal triangulation of `S₀` in which `a` and `b` are the sides `k₁` of a
face `f₁` and `k₂` of a face `f₂`.  If `pr` identifies the two sides in the way sides are glued in
a triangulation, the point at the parameter `t` of the first with the point at the parameter
`1 - t` of the second, then the faces of `lam₁`, followed by `pr`, are the faces of an ideal
triangulation of `S`: the triangles are the same, the two sides carry one label, and the seam
`pr '' a` is an interior edge.  It is smooth when `lam₁` is.

## Main results

* `Surface.IdealTriangulation.apply_faceMap_eq_iff_sideGlued_glueEdge`: the fibres of the faces
  followed by `pr` are the gluing classes of the new labelling.
* `Surface.IdealTriangulation.exists_side_eq_glueEdge_of_isQuotientMap`: the triangulation of the
  image of a quotient map that glues two boundary sides.
* `Surface.IsEdgeGluing.exists_idealTriangulation_of_isSidePoint`: the smooth triangulation of
  the glued surface, with the seam as an interior edge.
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v w

namespace Surface

namespace IdealTriangulation

section Topological

variable {S₀ S F E : Type*} [TopologicalSpace S₀] (T : IdealTriangulation S₀ F E)

/-- A point of a boundary side of a face is the image of no other point of the triangles. -/
theorem sigma_eq_of_faceMap_eq_of_isBoundaryEdge {f g : F} {k : Fin 3} {x y : idealTriangle}
    (hb : T.IsBoundaryEdge (T.side f k)) (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (h : T.faceMap g y = T.faceMap f x) : (⟨g, y⟩ : (_ : F) × idealTriangle) = ⟨f, x⟩ :=
  ((T.isBoundaryEdge_iff_existsUnique _).1 hb _ (T.faceMap_mem_edgeSet hx)).unique
    (y₁ := ⟨g, y⟩) (y₂ := ⟨f, x⟩) h rfl

variable {T} {pr : S₀ → S} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The fibres of the faces after a gluing of two boundary sides.**  Let the map `pr` identify
only points of the boundary side `k₁` of the face `f₁` with points of the boundary side `k₂` of
the face `f₂`, let it be injective on the second side, and let it identify the point at the
parameter `t` of the first side with the point at the parameter `1 - t` of the second.  Then two
points of the triangles have the same image under the faces followed by `pr` exactly when they
are equal or are glued by the labelling in which the two sides carry the same label. -/
theorem apply_faceMap_eq_iff_sideGlued_glueEdge (hne : T.side f₁ k₁ ≠ T.side f₂ k₂)
    (hb₁ : T.IsBoundaryEdge (T.side f₁ k₁)) (hb₂ : T.IsBoundaryEdge (T.side f₂ k₂))
    (hfib : ∀ x y, pr x = pr y → x = y ∨
      (x ∈ T.edgeSet (T.side f₁ k₁) ∧ y ∈ T.edgeSet (T.side f₂ k₂)) ∨
      (x ∈ T.edgeSet (T.side f₂ k₂) ∧ y ∈ T.edgeSet (T.side f₁ k₁)))
    (hinj : InjOn pr (T.edgeSet (T.side f₂ k₂)))
    (hglue : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s s', T.IsSidePoint f₁ k₁ t s →
      T.IsSidePoint f₂ k₂ (1 - t) s' → pr s = pr s')
    (p q : (_ : F) × idealTriangle) :
    pr (T.faceMap p.1 p.2) = pr (T.faceMap q.1 q.2) ↔
      p = q ∨ SideGlued (fun f k => glueEdge hne (T.side f k)) p q := by
  have hpair : ((f₁, k₁) : F × Fin 3) ≠ (f₂, k₂) := fun e =>
    hne (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  -- two points of the two sides with the same image are glued by the new labelling
  have key : ∀ p q : (_ : F) × idealTriangle, T.faceMap p.1 p.2 ∈ T.edgeSet (T.side f₁ k₁) →
      T.faceMap q.1 q.2 ∈ T.edgeSet (T.side f₂ k₂) →
      pr (T.faceMap p.1 p.2) = pr (T.faceMap q.1 q.2) →
      SideGlued (fun f k => glueEdge hne (T.side f k)) p q := by
    intro p q hp hq h
    rw [edgeSet_side] at hp hq
    obtain ⟨x, hx, hxp⟩ := hp
    obtain ⟨y, hy, hyq⟩ := hq
    rw [mem_ofPred_eq] at hx hy
    obtain rfl : p = ⟨f₁, x⟩ := T.sigma_eq_of_faceMap_eq_of_isBoundaryEdge hb₁ hx hxp.symm
    obtain rfl : q = ⟨f₂, y⟩ := T.sigma_eq_of_faceMap_eq_of_isBoundaryEdge hb₂ hy hyq.symm
    have hxs : T.IsSidePoint f₁ k₁ ((x : Fin 3 → ℝ) (k₁ + 1)) (T.faceMap f₁ x) :=
      ⟨x, hx, rfl, rfl⟩
    have ht := hxs.pos_lt_one
    have ht0 : 0 < 1 - (x : Fin 3 → ℝ) (k₁ + 1) := by linarith [ht.2]
    have ht1 : 1 - (x : Fin 3 → ℝ) (k₁ + 1) < 1 := by linarith [ht.1]
    have hmem : T.faceMap f₂ ⟨sideAt k₂ (1 - (x : Fin 3 → ℝ) (k₁ + 1)), sideAt_mem k₂ ht0 ht1⟩ ∈
        T.edgeSet (T.side f₂ k₂) := T.faceMap_mem_edgeSet (sideAt_add_two k₂ _)
    have hyy : T.faceMap f₂ y =
        T.faceMap f₂ ⟨sideAt k₂ (1 - (x : Fin 3 → ℝ) (k₁ + 1)), sideAt_mem k₂ ht0 ht1⟩ :=
      hinj (T.faceMap_mem_edgeSet hy) hmem
        (h.symm.trans (hglue _ ht _ _ hxs (T.isSidePoint_faceMap_sideAt f₂ k₂ ht0 ht1)))
    have hy' : (y : Fin 3 → ℝ) = sideAt k₂ (1 - (x : Fin 3 → ℝ) (k₁ + 1)) :=
      congrArg (fun p : (_ : F) × idealTriangle => (p.2 : Fin 3 → ℝ))
        (T.sigma_eq_of_faceMap_eq_of_isBoundaryEdge hb₂ (sideAt_add_two k₂ _) hyy)
    have hsum := idealTriangle_sum x.2 k₁
    refine ⟨k₁, k₂, hpair, (glueEdge_eq_iff hne _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hx, hy, ?_, ?_⟩
    · change (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1)
      rw [hy', sideAt_self]
      ring
    · change (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁
      rw [hy', sideAt_add_one]
      linarith
  -- two points glued across the two sides by the new labelling have the same image
  have key' : ∀ (p q : (_ : F) × idealTriangle) (k l : Fin 3), T.side p.1 k = T.side f₁ k₁ →
      T.side q.1 l = T.side f₂ k₂ → (p.2 : Fin 3 → ℝ) (k + 2) = 0 →
      (q.2 : Fin 3 → ℝ) (l + 2) = 0 → (q.2 : Fin 3 → ℝ) (l + 1) = (p.2 : Fin 3 → ℝ) k →
      pr (T.faceMap p.1 p.2) = pr (T.faceMap q.1 q.2) := by
    rintro ⟨f, x⟩ ⟨g, y⟩ k l e₁ e₂ hx hy hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb₁.unique (y₁ := (f, k)) (y₂ := (f₁, k₁)) e₁ rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb₂.unique (y₁ := (g, l)) (y₂ := (f₂, k₂)) e₂ rfl)
    have hxs : T.IsSidePoint f k ((x : Fin 3 → ℝ) (k + 1)) (T.faceMap f x) := ⟨x, hx, rfl, rfl⟩
    have hsum := idealTriangle_sum x.2 k
    simp only at hx hy hxy
    exact hglue _ hxs.pos_lt_one _ _ hxs ⟨y, hy, by rw [hxy]; linarith, rfl⟩
  constructor
  · intro h
    rcases hfib _ _ h with e | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases T.faceMap_eq_faceMap_iff.1 e with ⟨e₁, e₂⟩ | ⟨k, l, hkl, hs, hrest⟩
      · exact Or.inl (Sigma.ext e₁ (heq_of_eq e₂))
      · exact Or.inr ⟨k, l, hkl, congrArg (glueEdge hne) hs, hrest⟩
    · exact Or.inr (key p q hp hq h)
    · exact Or.inr (key q p hq hp h.symm).symm
  · rintro (rfl | ⟨k, l, hkl, hs, hp, hq, h1, h2⟩)
    · rfl
    · rcases (glueEdge_eq_iff hne _ _).1 hs with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact congrArg pr (T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hkl, e, hp, hq, h1, h2⟩))
      · exact key' p q k l e₁ e₂ hp hq h2
      · exact (key' q p l k e₂ e₁ hq hp h1.symm).symm

variable [TopologicalSpace S]

/-- **The triangulation of the image of a quotient map that glues two boundary sides.**  Let the
quotient map `pr` identify only points of the boundary side `k₁` of the face `f₁` with points of
the boundary side `k₂` of the face `f₂`, let it be injective on the second side, and let it
identify the point at the parameter `t` of the first side with the point at the parameter
`1 - t` of the second.  Then the image has an ideal triangulation with the same triangles whose
faces are the faces of the given one followed by `pr`, the two sides carrying one label. -/
theorem exists_side_eq_glueEdge_of_isQuotientMap (hpr : IsQuotientMap pr)
    (hne : T.side f₁ k₁ ≠ T.side f₂ k₂)
    (hb₁ : T.IsBoundaryEdge (T.side f₁ k₁)) (hb₂ : T.IsBoundaryEdge (T.side f₂ k₂))
    (hfib : ∀ x y, pr x = pr y → x = y ∨
      (x ∈ T.edgeSet (T.side f₁ k₁) ∧ y ∈ T.edgeSet (T.side f₂ k₂)) ∨
      (x ∈ T.edgeSet (T.side f₂ k₂) ∧ y ∈ T.edgeSet (T.side f₁ k₁)))
    (hinj : InjOn pr (T.edgeSet (T.side f₂ k₂)))
    (hglue : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s s', T.IsSidePoint f₁ k₁ t s →
      T.IsSidePoint f₂ k₂ (1 - t) s' → pr s = pr s') :
    ∃ lam : IdealTriangulation S F {e : E // e ≠ T.side f₂ k₂},
      (∀ f k, lam.side f k = glueEdge hne (T.side f k)) ∧
        ∀ f x, lam.faceMap f x = pr (T.faceMap f x) :=
  ⟨{  side := fun f k => glueEdge hne (T.side f k)
      finite_faces := T.finite_faces
      side_surjective := by
        rintro ⟨e, he⟩
        obtain ⟨f, k, rfl⟩ := T.side_surjective e
        exact ⟨f, k, glueEdge_of_ne hne he⟩
      side_le_two := T.sideLeTwo_glueEdge hne hb₁ hb₂
      toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap
        (fun p => pr (T.faceMap p.1 p.2))
        (hpr.comp (T.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk))
        (apply_faceMap_eq_iff_sideGlued_glueEdge hne hb₁ hb₂ hfib hinj hglue) },
    fun _ _ => rfl, fun _ _ => rfl⟩

end Topological

end IdealTriangulation

namespace IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S} {F : Type v} {E : Type w}

/-- **The triangulation of the glued surface.**  Let `pr` glue the boundary edges `a` and `b` of
the surface `S₀`, and let `lam₁` be a smooth ideal triangulation of `S₀` in which `a` is the
boundary side `k₁` of a face `f₁` and `b` the boundary side `k₂` of a face `f₂`.  Suppose that
`pr` identifies the point at the parameter `t` of the first side with the point at the parameter
`1 - t` of the second.  Then the glued surface has a smooth ideal triangulation with the same
triangles, whose faces are the faces of `lam₁` followed by `pr`, and in which the seam `pr '' a`
is an interior edge. -/
theorem exists_idealTriangulation_of_isSidePoint (hpr : IsEdgeGluing o₀ o a b pr)
    {lam₁ : IdealTriangulation S₀ F E} (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₀) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hb₁ : lam₁.IsBoundaryEdge (lam₁.side f₁ k₁))
    (hb₂ : lam₁.IsBoundaryEdge (lam₁.side f₂ k₂)) (ha : a = lam₁.edgeSet (lam₁.side f₁ k₁))
    (hb : b = lam₁.edgeSet (lam₁.side f₂ k₂))
    (hglue : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s s', lam₁.IsSidePoint f₁ k₁ t s →
      lam₁.IsSidePoint f₂ k₂ (1 - t) s' → pr s = pr s') :
    ∃ (E' : Type w) (lam : IdealTriangulation S F E') (e : E'),
      lam.IsSmooth (𝓡∂ 2) o ∧ (∀ f x, pr (lam₁.faceMap f x) = lam.faceMap f x) ∧
      ¬ lam.IsBoundaryEdge e ∧ pr '' a = lam.edgeSet e := by
  subst ha hb
  have hne : lam₁.side f₁ k₁ ≠ lam₁.side f₂ k₂ := fun e => hpr.2.2.1 (by rw [e])
  obtain ⟨lam, hside, hface⟩ := IdealTriangulation.exists_side_eq_glueEdge_of_isQuotientMap
    hpr.isQuotientMap hne hb₁ hb₂ (fun x y => hpr.eq_or_mem_of_eq) hpr.symm.injOn_left hglue
  have e₁ : lam.side f₁ k₁ = ⟨lam₁.side f₁ k₁, hne⟩ :=
    (hside f₁ k₁).trans (IdealTriangulation.glueEdge_of_ne hne hne)
  have e₂ : lam.side f₂ k₂ = ⟨lam₁.side f₁ k₁, hne⟩ :=
    (hside f₂ k₂).trans (IdealTriangulation.glueEdge_right hne)
  refine ⟨_, lam, ⟨lam₁.side f₁ k₁, hne⟩, ?_, fun f x => (hface f x).symm, ?_, ?_⟩
  · obtain ⟨hdim, hf⟩ := h₁
    refine ⟨hdim, fun f => ?_⟩
    obtain ⟨g, hg, hsm, hbas⟩ := hf f
    refine ⟨pr ∘ g, fun p hp => ?_, hpr.contMDiff.comp_contMDiffOn hsm, fun p hp => ?_⟩
    · rw [Function.comp_apply, hg p hp, hface]
    · obtain ⟨bas, hb1, hb2⟩ := hbas p hp
      obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff o₀ o pr).1 hpr.2.2.2.2.1 (g p)
      have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (pr ∘ g)
          (planeToTriangle ⁻¹' idealTriangle) p =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) pr (g p)).comp
            (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
              (planeToTriangle ⁻¹' idealTriangle) p) :=
        mfderiv_comp_mfderivWithin p (hpr.contMDiff.mdifferentiableAt (by simp))
          ((hsm p hp).mdifferentiableWithinAt (by simp))
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
      refine ⟨bas.map A, fun i => ?_, ?_⟩
      · rw [Basis.map_apply, hA, hb1 i, hchain]
        rfl
      · change _ = o.toFun (pr (g p))
        rw [← hAo, ← hb2, ← Basis.orientation_map]
        rfl
  · rintro ⟨p, -, huniq⟩
    have h := (huniq (f₁, k₁) e₁).trans (huniq (f₂, k₂) e₂).symm
    exact hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
  · rw [← e₁, lam.edgeSet_side, lam₁.edgeSet_side, image_image]
    exact image_congr fun x _ => (hface f₁ x).symm

end IsEdgeGluing

end Surface
