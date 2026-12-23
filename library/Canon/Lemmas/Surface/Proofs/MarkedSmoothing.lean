/-
Homeomorphisms of closed surfaces made smooth with given points at rest.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothPoints
import Canon.Lemmas.Surface.OpenSmoothing
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Smoothing homeomorphisms of closed surfaces with marked points

A homeomorphism of closed surfaces becomes a diffeomorphism after an isotopy that fixes finitely
many given points.

Route: the homeomorphism is first made smooth at the given points, one after the other, and then
everywhere else.

## Main results

* `Surface.exists_isotopic_isLocalDiffeomorph_rel`: the isotopy.
* `Surface.exists_diffeomorph_rel`: the diffeomorphism, with its orientation.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Surface

open Canon (IsIsotopicToIdRel)
open Published2.Links.SmoothPoints

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- **One point.**  A homeomorphism of surfaces becomes a local diffeomorphism at a given point
after an isotopy which fixes the point and all points off a given neighbourhood. -/
theorem exists_isotopic_isLocalDiffeomorphAt (b : X ≃ₜ Y) (p : X) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ e : X ≃ₜ X, IsIsotopicToIdRel (insert p Uᶜ) e ∧
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (b ∘ e) p := by
  obtain ⟨Φ, hΦ⟩ := Port.exists_complexChart p
  let χ : OpenPartialHomeomorph X ℂ :=
    Φ.toOpenPartialHomeomorph.transHomeomorph (Homeomorph.addRight (-Φ p))
  have hχp : p ∈ χ.source := hΦ
  have hχ0 : χ p = 0 := add_neg_cancel (Φ p)
  have h0t : (0 : ℂ) ∈ χ.target := hχ0 ▸ χ.map_source hχp
  have hχs : χ.symm 0 = p := hχ0 ▸ χ.left_inv hχp
  obtain ⟨r', hr', hr't⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds h0t)
    ((χ.symm.continuousAt h0t).preimage_mem_nhds (hχs.symm ▸ hU : U ∈ 𝓝 (χ.symm 0))))
  obtain ⟨r, hr, hrr'⟩ := exists_between hr'
  have hrt : closedBall 0 r ⊆ χ.target := fun z hz =>
    (hr't (closedBall_subset_ball hrr' hz)).1
  set O : Set X := χ.symm '' ball 0 r
  have hO : IsOpen O := χ.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hrt)
  have hpO : p ∈ O := ⟨0, mem_ball_self hr, hχs⟩
  obtain ⟨T, hT, hTd⟩ := exists_isMotionIn_isLocalDiffeomorphAt b isClosed_empty
    (fun x hx => absurd hx (notMem_empty x)) (isCompact_singleton (x := p)) hO
    (singleton_subset_iff.2 hpO)
  let T₁ : X ≃ₜ X := (show Continuous (T 1) from hT.continuous.comp
    (by fun_prop : Continuous fun x : X => ((1 : unitInterval), x))).homeoOfEquivCompactToT2
      (f := .ofBijective _ (hT.bijective 1))
  -- the point is brought back
  have hOc : IsPreconnected (b '' O) := ((convex_ball (0 : ℂ) r).isPreconnected.image _
    (χ.continuousOn_symm.mono (ball_subset_closedBall.trans hrt))).image b b.continuous.continuousOn
  obtain ⟨g, hg, hgO, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 2)
    (b.isOpenMap O hO) hOc (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_image_of_mem b (hT.apply_mem 1 hpO)) (mem_image_of_mem b hpO)
  let u : X ≃ₜ X := T₁.trans (b.trans (g.toHomeomorph.trans b.symm))
  have hu : ∀ x, u x = b.symm (g (b (T 1 x))) := fun x => rfl
  have huO : ∀ x, x ∉ O → u x = x := fun x hx => by
    rw [hu, hT.off 1 x hx, hgO _ fun ⟨y, hy, hyx⟩ => hx (b.injective hyx ▸ hy), b.symm_apply_apply]
  refine ⟨u, (isIsotopicToIdRel_of_chart χ hrt huO h0t
    (by rw [hχs, hu, hg, b.symm_apply_apply])).mono ?_, ?_⟩
  · rw [hχs]
    refine insert_subset_insert (compl_subset_compl.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (hr't (closedBall_subset_ball hrr' hz)).2
  · refine (IsLocalDiffeomorphAt.comp (n := ∞) _ _ (hTd p (.inr rfl))
      (g.isLocalDiffeomorph _)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    exact b.apply_symm_apply _

/-- **Smoothing relative to marked points.**  A homeomorphism of closed surfaces becomes a local
diffeomorphism after an isotopy which fixes finitely many given points. -/
theorem exists_isotopic_isLocalDiffeomorph_rel (b : X ≃ₜ Y) {P : Set X} (hP : P.Finite) :
    ∃ e : X ≃ₜ X, IsIsotopicToIdRel P e ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b ∘ e) := by
  obtain ⟨e, he, hd⟩ := exists_isotopic_forall_isLocalDiffeomorphAt (J := 𝓡 2) (J' := 𝓡 2) hP
    isClosed_empty (disjoint_empty P)
    (fun b p _ U hU => exists_isotopic_isLocalDiffeomorphAt b p hU) b
  have hR : IsOpen {x | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (b ∘ e) x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨V, hV, hPV, hVR⟩ := normal_exists_closure_subset hP.isClosed hR hd
  obtain ⟨T, hT, hTd⟩ := exists_isMotionIn_isLocalDiffeomorphAt (e.trans b) (K := closure V)
    isClosed_closure (fun x hx => hVR hx) hV.isClosed_compl.isCompact hP.isClosed.isOpen_compl
    (compl_subset_compl.2 hPV)
  let T₁ : X ≃ₜ X := (show Continuous (T 1) from hT.continuous.comp
    (by fun_prop : Continuous fun x : X => ((1 : unitInterval), x))).homeoOfEquivCompactToT2
      (f := .ofBijective _ (hT.bijective 1))
  refine ⟨T₁.trans e, (IsIsotopicToIdRel.of_bijective T hT.continuous hT.bijective hT.zero
    (fun x => rfl) fun t x hx => hT.off t x fun h => h hx).trans (he.mono subset_union_left),
    fun x => hTd x ?_⟩
  by_cases hx : x ∈ V
  · exact .inl (subset_closure hx)
  · exact .inr hx

/-- The smooth map is a diffeomorphism, with the same orientations as the homeomorphism. -/
theorem exists_diffeomorph_rel [BoundarylessManifold (𝓡 2) X] (b : X ≃ₜ Y) {P : Set X}
    (hP : P.Finite) : ∃ (g : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y) (K : C(unitInterval × X, X)),
      (∀ s, Bijective fun x => K (s, x)) ∧ (∀ x, K (0, x) = x) ∧ (∀ x, b (K (1, x)) = g x) ∧
        (∀ s, ∀ x ∈ P, K (s, x) = x) ∧ ∀ (o : Manifold.Orientation (𝓡 2) X)
          (o' : Manifold.Orientation (𝓡 2) Y), o.HomeomorphPreserves o' b → o.Preserves o' g := by
  obtain ⟨e, ⟨E, hE, hE0, hE1, hEP⟩, he⟩ := exists_isotopic_isLocalDiffeomorph_rel b hP
  let g := he.diffeomorphOfBijective (b.bijective.comp e.bijective)
  have hE' (p) : (E.symm p).1 = p.1 := by rw [← hE, E.apply_symm_apply]
  let F (s : unitInterval) : X ≃ₜ X :=
    { toFun := fun x => (E (s, x)).2
      invFun := fun x => (E.symm (s, x)).2
      left_inv := fun x => by
        have h : (s, (E (s, x)).2) = E (s, x) := Prod.ext (hE (s, x)).symm rfl
        simp only [h, E.symm_apply_apply]
      right_inv := fun x => by
        have h : (s, (E.symm (s, x)).2) = E.symm (s, x) := Prod.ext (hE' (s, x)).symm rfl
        simp only [h, E.apply_symm_apply] }
  have hF : F 1 = e := Homeomorph.ext fun x => congrArg Prod.snd (hE1 x)
  have hFc : Continuous fun p : unitInterval × X => F p.1 p.2 := continuous_snd.comp E.continuous
  refine ⟨g, ⟨fun p => F p.1 p.2, hFc⟩, fun s => (F s).bijective,
    fun x => congrArg Prod.snd (hE0 x), fun x => congrArg b (DFunLike.congr_fun hF x),
    fun s x hx => congrArg Prod.snd (hEP s x hx), fun o o' hb => ?_⟩
  refine (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves g).2 ?_
  have h := homeomorphPreserves_of_isotopy (J := 𝓡 2) (o := o) hFc
    (Homeomorph.ext fun x => congrArg Prod.snd (hE0 x))
    (fun _ _ _ => BoundarylessManifold.isInteriorPoint) 1
  rw [hF] at h
  exact h.trans_of_isInteriorPoint hb fun _ _ => BoundarylessManifold.isInteriorPoint

end Surface
