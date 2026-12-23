import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Placement
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Coefficients
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomeomorphPush
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Nonzero
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# Orientations of the manifold and of a placement

A placement of the dual handlebody and an oriented triangulation see each disc of a tetrahedron
with the same sense: a disc that preserves the orientation of the manifold is carried by the
placement to one that preserves that of space, and one that reverses it to one that reverses it.

## Main results

* `Canon.HasLocalOrientationClass.of_pushChain`: an open embedding preserving orientation reflects
  local classes;
* `Canon.ChainMail.hasLocalOrientationClass_tetSimplex`: in an oriented triangulation an inner
  simplex, counted with its sign, has the local class of the orientation;
* `Canon.ChainMail.Placement.isTopologicallyOrientationPreserving_disc`.
-/

noncomputable section

open Module Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A map preserving orientations preserves the opposite ones. -/
theorem IsTopologicallyOrientationPreserving.neg_orientations {n : ℕ} {M N : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
    {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}
    (h : IsTopologicallyOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving (-o) (-o') f :=
  ⟨h.1, fun x _ ↦ (h.at x).neg⟩

/-- An open embedding preserving orientation carries only chains of the local class to chains of
the local class. -/
theorem HasLocalOrientationClass.of_pushChain {m : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
    {M' : Type} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M'] [IsManifold (𝓡 (m + 1)) 1 M']
    {o : ManifoldOrientation (𝓡 (m + 1)) M} {o' : ManifoldOrientation (𝓡 (m + 1)) M'}
    {f : C(M, M')} (hf : IsOpenEmbedding f) (ho : IsTopologicallyOrientationPreserving o o' f)
    {x : M} {c : singularChains M (m + 1)} (hc : IsCycleAway {x} c)
    (h : HasLocalOrientationClass o' (f x) (Canon.pushChain f (m + 1) c)) :
    HasLocalOrientationClass o x c := by
  obtain ⟨W, hW, g, hgc, hg⟩ := exists_nhds_hasLocalOrientationClass o finrank_euclideanSpace_fin
    (x := x) BoundarylessManifold.isInteriorPoint
  have hgx := hg x (mem_of_mem_nhds hW)
  have hnull := h.isNullAway_sub BoundarylessManifold.isInteriorPoint
    (hgx.pushChain_of_injective hf.injective ho)
  rw [← map_sub] at hnull
  have hd : IsCycleAway {x} (c - g) :=
    hc.sub (hgc.mono (singleton_subset_iff.2 (mem_of_mem_nhds hW)))
  -- excision to the range and back along the embedding
  set e := hf.isEmbedding.toHomeomorph
  let r : C(M, range f) := e
  have hr : (subtypeInclusion (range f)).comp r = f := ContinuousMap.ext fun y ↦ rfl
  rw [← hr, pushChain_comp] at hnull
  have hrm : MapsTo r ({x}ᶜ : Set M) (Subtype.val ⁻¹' {f x} : Set (range f))ᶜ :=
    fun y hy he ↦ hy (hf.injective he)
  have hback := (IsNullAway.of_pushChain isClosed_singleton
    (by rw [hf.isOpen_range.interior_eq]; exact singleton_subset_iff.2 ⟨x, rfl⟩)
    (hd.pushChain r hrm) hnull).pushChain (e.symm : C(range f, M)) (B := {x})
      fun y hy he ↦ hy (by
        have := congrArg f (show e.symm y = x from he)
        rwa [show f (e.symm y) = (y : M') from congrArg Subtype.val (e.apply_symm_apply y)] at this)
  rw [← pushChain_comp, show (e.symm : C(range f, M)).comp r = ContinuousMap.id M from
    ContinuousMap.ext fun y ↦ e.symm_apply_apply y, pushChain_id] at hback
  exact hgx.congr hback

namespace ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The shrinking fixes the centre. -/
theorem shrinkPoint_barycentre : shrinkPoint SimplexSphere.barycentre = SimplexSphere.barycentre :=
  Subtype.ext (funext fun i ↦ by
    show 1 / 6 + SimplexSphere.barycentre i / 3 = SimplexSphere.barycentre i
    rw [SimplexSphere.barycentre_apply]
    norm_num)

/-- The standard simplex and its shrinking agree away from the centre. -/
theorem isNullAway_shrinkPoint : IsNullAway {SimplexSphere.barycentre}
    (SingularSimplex.toChain (ContinuousMap.id _ : SingularSimplex (stdSimplex ℝ (Fin 4)) 3) -
      SingularSimplex.toChain (⟨shrinkPoint, continuous_shrinkPoint⟩ :
        SingularSimplex (stdSimplex ℝ (Fin 4)) 3)) := by
  let r : unitInterval → ℝ := fun s ↦ 1 / 3 + 2 / 3 * s
  have hr : ∀ s, 0 < r s ∧ r s ≤ 1 := fun s ↦
    ⟨by show 0 < 1 / 3 + 2 / 3 * (s : ℝ); linarith [s.2.1],
      by show 1 / 3 + 2 / 3 * (s : ℝ) ≤ 1; linarith [s.2.2]⟩
  let H : C(unitInterval × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
    ⟨fun p ↦ ⟨fun i ↦ (1 - r p.1) / 4 + r p.1 * p.2 i, fun i ↦ by
        have h₁ := mul_nonneg (hr p.1).1.le (p.2.2.1 i)
        show (0 : ℝ) ≤ (1 - r p.1) / 4 + r p.1 * p.2.1 i
        linarith [(hr p.1).2, show 0 ≤ r p.1 * p.2.1 i from h₁],
        by
          have h := stdSimplex.sum_eq_one p.2
          simp only [Fin.sum_univ_four] at h ⊢
          linear_combination r p.1 * h⟩,
      (continuous_pi fun i ↦ by
        have := (continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_snd (X := unitInterval) (Y := stdSimplex ℝ (Fin 4))))
        fun_prop).subtype_mk _⟩
  refine isNullAway_sub_of_homotopy H (fun t ↦ Subtype.ext (funext fun i ↦ ?_))
    (fun t ↦ Subtype.ext (funext fun i ↦ ?_)) fun s t ⟨k, hk⟩ he ↦ ?_
  · show (1 - r 0) / 4 + r 0 * t.1 i = 1 / 6 + t.1 i / 3
    simp [r]
    ring
  · show (1 - r 1) / 4 + r 1 * t.1 i = t.1 i
    simp [r]
    norm_num
  · have : (1 - r s) / 4 + r s * t k = SimplexSphere.barycentre k :=
      congrArg (fun u : stdSimplex ℝ (Fin 4) ↦ u k) he
    rw [hk, SimplexSphere.barycentre_apply] at this
    norm_num at this
    linarith [hr s]

/-- An inner simplex is injective. -/
theorem tetSimplex_injective (t : T.Simplex 3) : Injective (tetSimplex t) := fun u v e ↦
  Subtype.ext (funext fun i ↦ by
    have := congrArg (fun x : Space T ↦ x.1 (t i)) e
    simp only [tetSimplex_apply] at this
    linarith)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {h : Space T ≃ₜ M}

omit [T2Space M] in
/-- In an oriented triangulation the inner simplex of a tetrahedron, counted with its sign, has
the local class of the orientation at its centre. -/
theorem hasLocalOrientationClass_tetSimplex (hT : T.IsOrientedTriangulation h o)
    (t : T.Simplex 3) :
    HasLocalOrientationClass (n := 3) o (h (tetSimplex t SimplexSphere.barycentre))
      ((T.sign t : ℤ) • SingularSimplex.toChain
        (ContinuousMap.comp ⟨h, h.continuous⟩ (tetSimplex t))) := by
  have hx : tetSimplex t SimplexSphere.barycentre =
      OrderedSimplicialComplex.Simplex.toRealization t SimplexSphere.barycentre :=
    congrArg (OrderedSimplicialComplex.Simplex.toRealization t) shrinkPoint_barycentre
  have hpos : ∀ k, 0 < SimplexSphere.barycentre (n := 3) k := fun k ↦ by
    rw [SimplexSphere.barycentre_apply]
    positivity
  rw [hx]
  set f := (⟨h, h.continuous⟩ : C(Space T, M)).comp
    (OrderedSimplicialComplex.Simplex.toRealization t)
  have hf : Injective f := fun u v e ↦ Subtype.ext (funext fun k ↦ by
    have e' := congrArg (fun x : Space T ↦ x.1 (t k)) (h.injective e)
    simp only [OrderedSimplicialComplex.Simplex.toRealization_apply] at e'
    exact e')
  have hone : HasLocalOrientationClass (n := 3) o (f SimplexSphere.barycentre)
      ((T.sign t : ℤ) • SingularSimplex.toChain f) := by
    refine (IsFundamentalCycle.hasLocalOrientationClass (m := 2) hT _).congr ?_
    simpa using (isNullAway_sum_sub_single (f := fun r : T.Simplex 3 ↦ (T.sign r : ℤ))
      (x := f SimplexSphere.barycentre)
      (τ := fun r ↦ ContinuousMap.comp ⟨h, h.continuous⟩
        (OrderedSimplicialComplex.Simplex.toRealization r)) (i := t) fun r hr ⟨s, hs⟩ ↦
          OrderedSimplicialComplex.Simplex.toRealization_ne hr hpos s (h.injective hs)).neg
  refine hone.congr ?_
  have := ((isNullAway_shrinkPoint.pushChain f (B := {f SimplexSphere.barycentre})
    fun u hu e ↦ hu (hf e)).zsmul (T.sign t : ℤ)).neg
  simp only [map_sub, pushChain_toChain, ContinuousMap.comp_id, zsmul_sub, neg_sub] at this
  exact this

/-- A disc of a tetrahedron that preserves the orientation of a triangulated manifold is carried
by a placement to one that preserves the orientation of space, and one that reverses it to one
that reverses it. -/
theorem Placement.isTopologicallyOrientationPreserving_disc {L : SpatialFramedLink}
    (P : Placement T L) (H : Smoothing.HandleStraightens 0) (hT : T.IsOrientedTriangulation h o)
    {t : T.Simplex 3} {d : E → Space T} (hd : IsOpenEmbedding d)
    (hlow : ∀ z, d z ∈ lowSet T (2 / 3)) (hcell : tetCell T t ⊆ range d) :
    (IsTopologicallyOrientationPreserving (standardOrientation 3) o (h ∘ d) →
      IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3)
        (fun z ↦ P.map ⟨d z, hlow z⟩)) ∧
    (IsTopologicallyOrientationPreserving (standardOrientation 3) (-o) (h ∘ d) →
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-standardOrientation 3)
        (fun z ↦ P.map ⟨d z, hlow z⟩)) := by
  set e := hd.isEmbedding.toHomeomorph
  have hrange : ∀ u, tetSimplex t u ∈ range d := fun u ↦ hcell (tetSimplex_mem_tetCell t u)
  let σ₀ : SingularSimplex E 3 :=
    ⟨fun u ↦ e.symm ⟨tetSimplex t u, hrange u⟩,
      e.symm.continuous.comp ((tetSimplex t).continuous.subtype_mk _)⟩
  have hσ : ∀ u, d (σ₀ u) = tetSimplex t u := fun u ↦
    congrArg Subtype.val (e.apply_symm_apply _)
  set z₀ := σ₀ SimplexSphere.barycentre with hz₀
  have hcyc : IsCycleAway {z₀} (SingularSimplex.toChain σ₀) := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id σ₀, ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σ₀ ?_ (singularBoundary_id_mem_simplexFrontier 2)
    rintro u ⟨k, hk⟩ hu
    have := tetSimplex_injective t ((hσ u).symm.trans ((congrArg d hu).trans (hσ _)))
    rw [this, SimplexSphere.barycentre_apply] at hk
    norm_num at hk
  let g : C(E, M) := ⟨h ∘ d, h.continuous.comp hd.continuous⟩
  have hg : IsOpenEmbedding g := h.isOpenEmbedding.comp hd
  -- the disc in space
  let p : C(E, E) := ⟨fun z ↦ P.map ⟨d z, hlow z⟩,
    P.map.continuous.comp (hd.continuous.subtype_mk _)⟩
  have hp : Injective p := fun a b e ↦ hd.injective (Subtype.ext_iff.1 (P.injective e))
  have hint : ∀ x : E, x ∈ manifoldInterior 3 E := fun x ↦ by
    rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial
  have hpo : IsOpenEmbedding p := .of_continuous_injective_isOpenMap p.continuous hp
    (isOpenMap_of_injective_interior hint hint p.continuous hp)
  have hclass : HasLocalOrientationClass (n := 3) (standardOrientation 3) (p z₀)
      (pushChain p 3 ((T.sign t : ℤ) • SingularSimplex.toChain σ₀)) := by
    rw [map_zsmul, pushChain_toChain]
    convert P.oriented t using 3
    · exact congrArg P.map (Subtype.ext (hσ _))
    · exact ContinuousMap.ext fun u ↦ congrArg P.map (Subtype.ext (hσ u))
  -- the disc in space preserves or reverses orientation
  have hdich : IsTopologicallyOrientationPreserving (standardOrientation 3) (standardOrientation 3)
        p ∨
      IsTopologicallyOrientationPreserving (standardOrientation 3) (-standardOrientation 3) p := by
    obtain ⟨R, hR, -⟩ := exists_isometry_preserving_and_reversing H (standardOrientation 3) hpo
    have hl := (R true).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (0 : E)
    have key : ∀ o' : ManifoldOrientation (𝓡 3) E,
        PreservesOrientationAt (standardOrientation 3) o' (R true) 0 →
        IsTopologicallyOrientationPreserving o' (standardOrientation 3) p := fun o' hR' ↦
      isTopologicallyOrientationPreserving_of_at p.continuous hp
        ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
          (R true).continuous.continuousOn (R true).injective.injOn isOpen_univ (mem_univ _)
          p.continuous.continuousOn hp.injOn
          (hR'.isTopologicallyOrientationPreservingAt (R true).continuous
            (hl.mdifferentiableAt (by simp)) (bijective_differential hl (by simp)))).1 (hR.at 0))
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := standardOrientation 3)
      (bijective_differential hl (by simp)) with hR' | hR'
    · exact Or.inl (key _ hR')
    · exact Or.inr (by simpa using (key _ hR').neg_orientations)
  have key : ∀ s : ManifoldOrientation (𝓡 3) E,
      IsTopologicallyOrientationPreserving s o g →
      IsTopologicallyOrientationPreserving s (-standardOrientation 3) p → False := by
    intro s hs hsp
    have hc : HasLocalOrientationClass (n := 3) s z₀ ((T.sign t : ℤ) •
        SingularSimplex.toChain σ₀) := by
      refine HasLocalOrientationClass.of_pushChain hg hs (hcyc.zsmul _) ?_
      rw [map_zsmul, pushChain_toChain]
      convert hasLocalOrientationClass_tetSimplex hT t using 3
      · exact congrArg h (hσ _)
      · exact ContinuousMap.ext fun u ↦ congrArg h (hσ u)
    exact hclass.not_neg (hc.pushChain_of_injective hp hsp)
  refine ⟨fun hs ↦ hdich.resolve_right fun hn ↦ key _ hs hn, fun hs ↦ ?_⟩
  refine hdich.resolve_left fun hn ↦ key (-standardOrientation 3) ?_ hn.neg_orientations
  have := hs.neg_orientations
  rw [neg_neg] at this
  exact this

end ChainMail

end Canon

end
