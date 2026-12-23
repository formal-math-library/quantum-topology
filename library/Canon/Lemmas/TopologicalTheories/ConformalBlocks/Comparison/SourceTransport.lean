/-
Glueing data carried along a diffeomorphism of the surface which is glued.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Glueing data carried along a diffeomorphism of the surface which is glued

A diffeomorphism of marked surfaces from the surface which is glued carries glueing data to glueing
data of the image surface, the collapse being followed by the diffeomorphism.

## Main results

* `FarTopology.ConformalBlocks.exists_glueing_of_source_markedDiffeo`: the carried data, for a
  glued surface with vanishing first cohomology.
* `FarTopology.ConformalBlocks.exists_glueing_of_source_markedDiffeo_of_push`: the carried data,
  when the diffeomorphism carries the Lagrangian subgroup over.
-/

open BordismB BordismB.MarkedSurface AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Glueing data are carried along a diffeomorphism of marked surfaces from the surface which is
glued, when the Lagrangian subgroup of the glued surface is the induced one. -/
theorem exists_glueing_of_source_markedDiffeo_of_eq (G : S.Glueing p q c S')
    (f : Morphism.MarkedDiffeo S T)
    (hL : ∀ K : C(S'.surface.carrier, Pinch (f.1 p) (f.1 q)),
      (∀ y, K y = pinchMap (f.1 p) (f.1 q) (f.1 (G.collapse y))) →
      S'.lagrangian = (T.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1
        (pinchMap (f.1 p) (f.1 q)))).map (singularCohomologyB.map ℤ ℤ 1 K)) :
    ∃ (p' q' : T.points)
      (c' : Module.RaySpace (TangentSpace (𝓡 2) (p' : T.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q' : T.surface.carrier)))
      (G' : T.Glueing p' q' c' S'),
      f.1 p = p' ∧ f.1 q = q' ∧ ∀ y, G'.collapse y = f.1 (G.collapse y) := by
  let Ap := (f.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
    (p : S.surface.carrier)).toLinearEquiv
  let Aq := (f.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
    (q : S.surface.carrier)).toLinearEquiv
  let p' : T.points := ⟨f.1 p, (f.2.apply_mem_points_iff _).2 p.2⟩
  let q' : T.points := ⟨f.1 q, (f.2.apply_mem_points_iff _).2 q.2⟩
  let c' : Module.RaySpace (TangentSpace (𝓡 2) (p' : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q' : T.surface.carrier)) := fun u =>
    Module.Ray.map Aq (c (Module.Ray.map Ap.symm u))
  have hmd : MDifferentiable (𝓡 2) (𝓡 2) f.1 := f.1.mdifferentiable Morphism.infty_ne_zero
  have hrange : Set.range (fun u => G.seam (Module.Ray.map Ap.symm u)) = Set.range G.seam :=
    (Module.Ray.map Ap.symm).surjective.range_comp G.seam
  obtain ⟨hpq, A₀, hA₀, hA₀o, hA₀r⟩ := G.isGlueingMap
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hc, hΨ, hΨ0, hpos, hneg⟩ :=
    G.exists_polar
  refine ⟨p', q', c', {
    isGlueingMap := ?_
    seam := fun u => G.seam (Module.Ray.map Ap.symm u)
    collapse := f.1 ∘ G.collapse
    injective_seam := G.injective_seam.comp (Module.Ray.map Ap.symm).injective
    collapse_seam := fun u => congrArg f.1 (G.collapse_seam _)
    bijOn_collapse := ?_
    contMDiffOn_collapse := by
      rw [hrange]
      exact f.1.contMDiff.comp_contMDiffOn G.contMDiffOn_collapse
    preservesAt_collapse := fun y hy => by
      rw [hrange] at hy
      exact (f.2.1 _).comp (G.preservesAt_collapse y hy) (hmd _)
        ((G.contMDiffOn_collapse.contMDiffAt
          (G.isClosed_range_seam.isOpen_compl.mem_nhds hy)).mdifferentiableAt (by simp))
    exists_polar := ?_
    continuous_pinch := ?_
    mem_points_iff := fun y => by
      rw [hrange]
      exact (G.mem_points_iff y).trans (and_congr_right'
        (f.2.apply_mem_points_iff _).symm)
    ray_eq := fun y x hyx => ?_
    lagrangian_eq := ?_ }, rfl, rfl, fun y => rfl⟩
  · refine ⟨fun h => hpq (Subtype.ext (f.1.injective (congrArg Subtype.val h))),
      Ap.symm.trans (A₀.trans Aq), fun r => ?_, ?_, ?_⟩
    · show Module.Ray.map Aq (c (Module.Ray.map Ap.symm r)) = _
      rw [hA₀]
      induction r using Module.Ray.ind with
      | h v hv => simp only [Module.Ray.map_apply]; rfl
    · obtain ⟨D, hD, hDo⟩ := f.2.1 (p : S.surface.carrier)
      obtain rfl : D = Ap := LinearEquiv.ext fun v => (hD v).trans rfl
      obtain ⟨E, hE, hEo⟩ := f.2.1 (q : S.surface.carrier)
      obtain rfl : E = Aq := LinearEquiv.ext fun v => (hE v).trans rfl
      replace hDo := (Manifold.Orientation.reindex_finCongr_self rfl _).symm.trans hDo
      replace hEo := (Manifold.Orientation.reindex_finCongr_self rfl _).symm.trans hEo
      show Orientation.map _ (Ap.symm.trans (A₀.trans Aq))
        (T.surface.orientation.toFun (f.1 p)) = -T.surface.orientation.toFun (f.1 q)
      rw [← hDo, ← hEo]
      refine (Manifold.Orientation.map_trans_apply _ _ _).symm.trans (Eq.trans ?_
        ((congrArg (Orientation.map _ Aq) hA₀o).trans (Orientation.map_neg _ _)))
      refine Eq.trans (congrArg (fun E => Orientation.map _ E (S.surface.orientation.toFun _)) ?_)
        (Manifold.Orientation.map_trans_apply A₀ Aq _)
      exact LinearEquiv.ext fun v => congrArg (fun w => Aq (A₀ w)) (Ap.symm_apply_apply v)
    · show Module.Ray.map Aq (c (Module.Ray.map Ap.symm (T.ray p'))) = T.ray q'
      rw [f.2.2.2 p p'.2, f.2.2.2 q q'.2]
      refine congrArg _ (Eq.trans (congrArg c ?_) hA₀r)
      induction S.ray p using Module.Ray.ind with
      | h v hv => simp only [Module.Ray.map_apply]; congr 1; exact Ap.symm_apply_apply v
  · rw [hrange]
    refine ⟨fun y hy => ?_, f.1.injective.comp_injOn G.bijOn_collapse.injOn, fun z hz => ?_⟩
    · have h := G.bijOn_collapse.mapsTo hy
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      exact fun h' => h (h'.imp (fun e => f.1.injective e) fun e => f.1.injective e)
    · obtain ⟨x, rfl⟩ := f.1.surjective z
      have hx : x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ :
          Set S.surface.carrier) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        exact fun h' => hz (h'.imp (congrArg f.1) (congrArg f.1))
      obtain ⟨y, hy, rfl⟩ := G.bijOn_collapse.surjOn hx
      exact ⟨y, hy, rfl⟩
  · refine ⟨f.1 ∘ P, f.1 ∘ Q, A.trans Ap, B.trans Aq, Ψ, ε, hε, f.1.contMDiff.comp hP,
      congrArg f.1 hP0, fun v => ?_, f.1.contMDiff.comp hQ, congrArg f.1 hQ0, fun v => ?_,
      fun θ => ?_, hΨ, fun θ => ?_, fun r θ h1 h2 => congrArg f.1 (hpos r θ h1 h2),
      fun r θ h1 h2 => congrArg f.1 (hneg r θ h1 h2)⟩
    · rw [LinearEquiv.trans_apply, hA]
      have h := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (hmd (P 0))
        (hP.mdifferentiableAt (by simp)) v
      rw [hP0] at h
      exact h.symm
    · rw [LinearEquiv.trans_apply, hB]
      have h := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (hmd (Q 0))
        (hQ.mdifferentiableAt (by simp)) v
      rw [hQ0] at h
      exact h.symm
    · show Module.Ray.map Aq (c (Module.Ray.map Ap.symm (Module.Ray.map (A.trans Ap)
        (planeRay θ)))) = Module.Ray.map (B.trans Aq) (planeRay (-θ))
      have e1 : Module.Ray.map Ap.symm (Module.Ray.map (A.trans Ap) (planeRay θ)) =
          Module.Ray.map A (planeRay θ) := by
        induction planeRay θ using Module.Ray.ind with
        | h v hv => simp only [Module.Ray.map_apply]; congr 1; exact Ap.symm_apply_apply _
      rw [e1, hc]
      induction planeRay (-θ) using Module.Ray.ind with
      | h v hv => simp only [Module.Ray.map_apply]; rfl
    · refine (hΨ0 θ).trans (congrArg G.seam ?_)
      induction planeRay θ using Module.Ray.ind with
      | h v hv => simp only [Module.Ray.map_apply]; congr 1; exact (Ap.symm_apply_apply _).symm
  · let φ : Pinch (p : S.surface.carrier) q → Pinch (p' : T.surface.carrier) q' :=
      Quotient.map f.1 fun a b h => by
        rcases h with h | h | h
        · exact Or.inl (congrArg f.1 h)
        · exact Or.inr (Or.inl ⟨congrArg f.1 h.1, congrArg f.1 h.2⟩)
        · exact Or.inr (Or.inr ⟨congrArg f.1 h.1, congrArg f.1 h.2⟩)
    have hφ : Continuous φ := f.1.continuous.quotient_map' _
    exact hφ.comp G.continuous_pinch
  · obtain ⟨x₀, rfl⟩ : ∃ x₀ : S.points, (⟨f.1 x₀, (f.2.apply_mem_points_iff _).2 x₀.2⟩ : T.points)
        = x := ⟨⟨f.1.symm x, (f.2.symm.apply_mem_points_iff _).2 x.2⟩,
      Subtype.ext (f.1.apply_symm_apply _)⟩
    have hy : G.collapse y = x₀ := f.1.injective hyx
    obtain ⟨D, hD, hDr⟩ := G.ray_eq y x₀ hy
    refine ⟨D.trans (f.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (x₀ : S.surface.carrier)).toLinearEquiv, fun v => ?_, ?_⟩
    · rw [LinearEquiv.trans_apply, hD]
      have h := mfderiv_comp_apply (y : S'.surface.carrier) (hmd (G.collapse y))
        ((G.contMDiffOn_collapse.contMDiffAt (G.isClosed_range_seam.isOpen_compl.mem_nhds
          ((G.mem_points_iff y).1 y.2).1)).mdifferentiableAt (by simp)) v
      rw [hy] at h
      exact h.symm
    · rw [f.2.2.2 x₀ ((f.2.apply_mem_points_iff _).2 x₀.2), ← hDr]
      induction S'.ray y using Module.Ray.ind with
      | h v hv => simp only [Module.Ray.map_apply]; rfl
  · exact hL _ fun _ => rfl

/-- Glueing data are carried along a diffeomorphism of marked surfaces from the surface which is
glued, when the glued surface has vanishing first cohomology. -/
theorem exists_glueing_of_source_markedDiffeo (G : S.Glueing p q c S')
    (f : Morphism.MarkedDiffeo S T)
    [Subsingleton (singularCohomologyB ℤ S'.surface.carrier ℤ 1)] :
    ∃ (p' q' : T.points)
      (c' : Module.RaySpace (TangentSpace (𝓡 2) (p' : T.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q' : T.surface.carrier)))
      (G' : T.Glueing p' q' c' S'),
      f.1 p = p' ∧ f.1 q = q' ∧ ∀ y, G'.collapse y = f.1 (G.collapse y) :=
  exists_glueing_of_source_markedDiffeo_of_eq G f fun K _ => by
    ext b
    rw [Subsingleton.elim b 0]
    simp

/-- Glueing data are carried along a diffeomorphism of marked surfaces from the surface which is
glued which carries its Lagrangian subgroup over. -/
theorem exists_glueing_of_source_markedDiffeo_of_push (G : S.Glueing p q c S')
    (f : Morphism.MarkedDiffeo S T)
    (hf : Morphism.push (Quot.mk _ f) S.lagrangian = T.lagrangian) :
    ∃ (p' q' : T.points)
      (c' : Module.RaySpace (TangentSpace (𝓡 2) (p' : T.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q' : T.surface.carrier)))
      (G' : T.Glueing p' q' c' S'),
      f.1 p = p' ∧ f.1 q = q' ∧ ∀ y, G'.collapse y = f.1 (G.collapse y) := by
  refine exists_glueing_of_source_markedDiffeo_of_eq G f fun K hK => ?_
  let K₀ : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
    ⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩
  let φ : C(Pinch (p : S.surface.carrier) q, Pinch (f.1 p) (f.1 q)) :=
    ⟨Quotient.map f.1 fun a b h => by
        rcases h with h | h | h
        · exact Or.inl (congrArg f.1 h)
        · exact Or.inr (Or.inl ⟨congrArg f.1 h.1, congrArg f.1 h.2⟩)
        · exact Or.inr (Or.inr ⟨congrArg f.1 h.1, congrArg f.1 h.2⟩),
      f.1.continuous.quotient_map' _⟩
  let ψ : C(Pinch (f.1 p) (f.1 q), Pinch (p : S.surface.carrier) q) :=
    ⟨Quotient.map f.1.symm fun a b h => by
        rcases h with h | h | h
        · exact Or.inl (congrArg f.1.symm h)
        · exact Or.inr (Or.inl ⟨h.1 ▸ f.1.symm_apply_apply _, h.2 ▸ f.1.symm_apply_apply _⟩)
        · exact Or.inr (Or.inr ⟨h.1 ▸ f.1.symm_apply_apply _, h.2 ▸ f.1.symm_apply_apply _⟩),
      f.1.symm.continuous.quotient_map' _⟩
  have hmap : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (g : C(Y, Z)) (h : C(X, Y)) a, singularCohomologyB.map ℤ ℤ 1 h
        (singularCohomologyB.map ℤ ℤ 1 g a) = singularCohomologyB.map ℤ ℤ 1 (g.comp h) a :=
    fun g h a => by rw [singularCohomologyB.map_comp]; rfl
  rw [G.lagrangian_eq, ← hf]
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨b, hb, rfl⟩
  · refine ⟨singularCohomologyB.map ℤ ℤ 1 ψ b, ?_, ?_⟩
    · show singularCohomologyB.map ℤ ℤ 1 ⟨f.1, f.1.continuous⟩
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (f.1 p) (f.1 q))
          (singularCohomologyB.map ℤ ℤ 1 ψ b)) ∈ S.lagrangian
      rw [hmap, hmap, show ψ.comp ((pinchMap (f.1 p) (f.1 q)).comp ⟨f.1, f.1.continuous⟩) =
        pinchMap (p : S.surface.carrier) q from ContinuousMap.ext fun x =>
          congrArg (Quotient.mk _) (f.1.symm_apply_apply x)]
      exact hb
    · rw [hmap, show ψ.comp K = K₀ from ContinuousMap.ext fun y => (congrArg ψ (hK y)).trans
        (congrArg (Quotient.mk _) (f.1.symm_apply_apply (G.collapse y)))]
  · refine ⟨singularCohomologyB.map ℤ ℤ 1 φ b, ?_, ?_⟩
    · show singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q)
        (singularCohomologyB.map ℤ ℤ 1 φ b) ∈ S.lagrangian
      rw [hmap]
      change singularCohomologyB.map ℤ ℤ 1
        ((pinchMap (f.1 p) (f.1 q)).comp ⟨f.1, f.1.continuous⟩) b ∈ S.lagrangian
      rw [← hmap]
      exact hb
    · rw [hmap]
      exact congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k b)
        (ContinuousMap.ext fun y => (hK y).symm)

end FarTopology.ConformalBlocks
