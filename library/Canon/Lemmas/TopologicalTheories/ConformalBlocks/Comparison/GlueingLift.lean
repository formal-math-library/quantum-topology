/-
Diffeomorphisms of marked surfaces lift to glued surfaces.
-/
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GermIsotopy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PolarPosition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams

/-!
# Lifting diffeomorphisms to glued surfaces

A diffeomorphism of marked surfaces which carries one pair of points of a glueing to another is
isotopic to one which, in polar coordinates in standard position, is the identity near the two
points.  Such a diffeomorphism extends over the seam.  So every diffeomorphism lifts to the glued
surfaces, and two glueings of one surface at one pair differ by a diffeomorphism glued from the
identity.

## Main results

* `FarTopology.ConformalBlocks.exists_glued_of_germs`: extension over the seam.
* `FarTopology.ConformalBlocks.exists_isGluedMorphism`: every diffeomorphism lifts.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Module Filter Function Set
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

/-- The collapse is a local diffeomorphism off the seam. -/
theorem isLocalDiffeomorphAt_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ G.collapse y := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [G.isClosed_range_seam.isOpen_compl.mem_nhds hy] with z hz
      using G.contMDiffAt_collapse hz
  · obtain ⟨A, hA, -⟩ := G.preservesAt_collapse y hy
    have e : (mfderiv (𝓡 2) (𝓡 2) G.collapse y : _ → _) = A := funext fun v => (hA v).symm
    rw [e]
    exact A.bijective

/-- A diffeomorphism can be moved so as to carry given local coordinates at a marked point to
given ones at its image. -/
theorem exists_isotopic_germ_comp (φ : Morphism.MarkedDiffeo S T) (x : S.points) (x₂ : T.points)
    (hx : φ.1 x = x₂) {U : Set T.surface.carrier} (hU : IsOpen U)
    (hxU : (x₂ : T.surface.carrier) ∈ U) {P : E₂ → S.surface.carrier} {P₂ : E₂ → T.surface.carrier}
    {A : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (x : S.surface.carrier)}
    {A₂ : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (x₂ : T.surface.carrier)}
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 = x)
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v)
    (hP₂ : ContMDiff (𝓡 2) (𝓡 2) ∞ P₂) (hP₂0 : P₂ 0 = x₂)
    (hA₂ : ∀ v, A₂ v = mfderiv (𝓡 2) (𝓡 2) P₂ 0 v)
    (o : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂)))
    (ho : Orientation.map _ A o = S.surface.orientation.toFun x)
    (ho₂ : Orientation.map _ A₂ o = T.surface.orientation.toFun x₂)
    (hr : Module.Ray.map A (planeRay 0) = S.ray x)
    (hr₂ : Module.Ray.map A₂ (planeRay 0) = T.ray x₂) :
    ∃ k : Morphism.MarkedDiffeo T T,
      Morphism.Isotopic ⟨Diffeomorph.refl (𝓡 2) T.surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl T⟩ k ∧
      (∀ y ∉ U, k.1 y = y) ∧ ∀ᶠ v in 𝓝 (0 : E₂), k.1 (φ.1 (P v)) = P₂ v := by
  obtain ⟨x₂, hx₂⟩ := x₂
  dsimp only at hx
  subst hx
  let Dx : TangentSpace (𝓡 2) (x : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (φ.1 x : T.surface.carrier) :=
    (φ.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (x : S.surface.carrier)).toLinearEquiv
  refine exists_isotopic_germ ⟨φ.1 x, hx₂⟩ hU hxU (A₁ := A.trans Dx) (φ.1.contMDiff.comp hP)
    (congrArg φ.1 hP0) (fun v => ?_) hP₂ hP₂0 hA₂ o ?_ ?_ hr₂
  · have h := mfderiv_comp_apply (0 : E₂) (φ.1.mdifferentiable Morphism.infty_ne_zero (P 0))
      (hP.mdifferentiableAt (by simp)) v
    rw [hP0] at h
    exact (congrArg (mfderiv (𝓡 2) (𝓡 2) φ.1 (x : S.surface.carrier)) (hA v)).trans h.symm
  · obtain ⟨D, hD, hDo⟩ := φ.2.1 (x : S.surface.carrier)
    obtain rfl : D = Dx := LinearEquiv.ext fun v => (hD v).trans rfl
    replace hDo := (Manifold.Orientation.reindex_finCongr_self rfl _).symm.trans hDo
    rw [Manifold.Orientation.map_trans_apply, ho, ho₂]
    exact hDo
  · rw [rayMap_trans, hr]
    exact (φ.2.2.2 x hx₂).symm

/-- A diffeomorphism which, in polar coordinates in standard position, is the identity near the
two points extends over the seam. -/
theorem exists_glued_of_germs (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    (h : Morphism.MarkedDiffeo S T) (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    {P Q : E₂ → S.surface.carrier} {A : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier)}
    {Ψ : ℝ × ℝ → S'.surface.carrier} {ε : ℝ} (hε : 0 < ε)
    {P₂ Q₂ : E₂ → T.surface.carrier}
    {A₂ : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p₂ : T.surface.carrier)}
    {Ψ₂ : ℝ × ℝ → T'.surface.carrier} {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 = p)
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) (hQ : ContMDiff (𝓡 2) (𝓡 2) ∞ Q)
    (hQ0 : Q 0 = q) (hΨ : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ))
    (hΨ0 : ∀ θ, Ψ (0, θ) = G.seam (Module.Ray.map A (planeRay θ)))
    (hpos : ∀ r θ, 0 < r → r < ε → G.collapse (Ψ (r, θ)) = P (polar r θ))
    (hneg : ∀ r θ, -ε < r → r < 0 → G.collapse (Ψ (r, θ)) = Q (polar (-r) (-θ)))
    (hΨ₂ : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ₂ (0, θ))
    (hΨ₂0 : ∀ θ, Ψ₂ (0, θ) = G₂.seam (Module.Ray.map A₂ (planeRay θ)))
    (hpos₂ : ∀ r θ, 0 < r → r < ε₂ → G₂.collapse (Ψ₂ (r, θ)) = P₂ (polar r θ))
    (hneg₂ : ∀ r θ, -ε₂ < r → r < 0 → G₂.collapse (Ψ₂ (r, θ)) = Q₂ (polar (-r) (-θ)))
    (hPP : ∀ᶠ v in 𝓝 (0 : E₂), h.1 (P v) = P₂ v) (hQQ : ∀ᶠ v in 𝓝 (0 : E₂), h.1 (Q v) = Q₂ v) :
    ∃ h' : Morphism.MarkedDiffeo S' T',
      ∀ y ∉ range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y) := by
  classical
  have hne : Nonempty S'.surface.carrier := ⟨Ψ (0, 0)⟩
  have hne₂ : Nonempty T'.surface.carrier := ⟨Ψ₂ (0, 0)⟩
  let D : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (p₂ : T.surface.carrier) := A.symm.trans A₂
  have hmem : ∀ y ∉ range G.seam, h.1 (G.collapse y) ∈
      ({(p₂ : T.surface.carrier), (q₂ : T.surface.carrier)}ᶜ : Set T.surface.carrier) := by
    intro y hy hm
    refine G.bijOn_collapse.mapsTo hy ?_
    rcases hm with e | e
    · exact Or.inl (h.1.injective (e.trans hp.symm))
    · exact Or.inr (h.1.injective (e.trans hq.symm))
  -- the map of the glued surfaces
  let F : S'.surface.carrier → T'.surface.carrier := fun y =>
    if hy : y ∈ range G.seam then G₂.seam (Module.Ray.map D hy.choose)
    else invFunOn G₂.collapse (range G₂.seam)ᶜ (h.1 (G.collapse y))
  have hFseam : ∀ u, F (G.seam u) = G₂.seam (Module.Ray.map D u) := fun u => by
    have hu : G.seam u ∈ range G.seam := ⟨u, rfl⟩
    show (if hy : G.seam u ∈ range G.seam then G₂.seam (Module.Ray.map D hy.choose) else _) = _
    rw [dif_pos hu, G.injective_seam hu.choose_spec]
  have hFoff : ∀ y ∉ range G.seam,
      F y ∉ range G₂.seam ∧ G₂.collapse (F y) = h.1 (G.collapse y) := fun y hy => by
    have e : F y = invFunOn G₂.collapse (range G₂.seam)ᶜ (h.1 (G.collapse y)) := dif_neg hy
    obtain ⟨z, hz, hze⟩ := G₂.bijOn_collapse.surjOn (hmem y hy)
    rw [e]
    exact ⟨invFunOn_mem (⟨z, hz, hze⟩ : ∃ a ∈ (range G₂.seam)ᶜ, _ = _),
      invFunOn_eq (⟨z, hz, hze⟩ : ∃ a ∈ (range G₂.seam)ᶜ, _ = _)⟩
  have hinj : Injective F := fun y z e => by
    by_cases hy : y ∈ range G.seam <;> by_cases hz : z ∈ range G.seam
    · obtain ⟨u, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hz
      rw [hFseam, hFseam] at e
      rw [(Module.Ray.map D).injective (G₂.injective_seam e)]
    · obtain ⟨u, rfl⟩ := hy
      exact absurd ⟨_, (hFseam u).symm.trans e⟩ (hFoff z hz).1
    · obtain ⟨u, rfl⟩ := hz
      exact absurd ⟨_, (hFseam u).symm.trans e.symm⟩ (hFoff y hy).1
    · exact G.bijOn_collapse.injOn hy hz (h.1.injective
        ((hFoff y hy).2.symm.trans ((congrArg G₂.collapse e).trans (hFoff z hz).2)))
  have hsurj : Surjective F := fun w => by
    by_cases hw : w ∈ range G₂.seam
    · obtain ⟨u, rfl⟩ := hw
      exact ⟨G.seam ((Module.Ray.map D).symm u), by
        rw [hFseam, Equiv.apply_symm_apply]⟩
    · obtain ⟨y, hy, hye⟩ := G.bijOn_collapse.surjOn (a := h.1.symm (G₂.collapse w)) (by
        have hm := G₂.bijOn_collapse.mapsTo hw
        rintro (e | e)
        · exact hm (Or.inl (by rw [← hp, ← e, h.1.apply_symm_apply]))
        · exact hm (Or.inr (by
            rw [mem_singleton_iff] at e ⊢
            rw [← hq, ← e, h.1.apply_symm_apply])))
      exact ⟨y, G₂.bijOn_collapse.injOn (hFoff y hy).1 hw
        ((hFoff y hy).2.trans (by rw [hye, h.1.apply_symm_apply]))⟩
  -- off the seam
  have hFloc : ∀ y ∉ range G.seam, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ F y ∧
      S'.surface.orientation.PreservesAt T'.surface.orientation F y ∧
        G₂.collapse ∘ F =ᶠ[𝓝 y] h.1 ∘ G.collapse := by
    intro y hy
    obtain ⟨hz, hze⟩ := hFoff y hy
    have hd := isLocalDiffeomorphAt_collapse G₂ hz
    have hd₁ := isLocalDiffeomorphAt_collapse G hy
    have hg1 : hd.localInverse (h.1 (G.collapse y)) = F y := by
      rw [← hze]
      exact hd.localInverse_left_inv hd.localInverse_mem_target
    have hg2 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hd.localInverse (h.1 (G.collapse y)) := by
      rw [← hze]
      exact hd.localInverse_isLocalDiffeomorphAt
    have hcomp : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (h.1 ∘ G.collapse) y :=
      IsLocalDiffeomorphAt.comp (𝓡 2) T.surface.carrier hd₁ (h.1.isLocalDiffeomorph _)
    have hnear : ∀ᶠ w in 𝓝 y, w ∉ range G.seam :=
      G.isClosed_range_seam.isOpen_compl.mem_nhds hy
    have e : hd.localInverse ∘ (h.1 ∘ G.collapse) =ᶠ[𝓝 y] F := by
      have hc : Tendsto (h.1 ∘ G.collapse) (𝓝 y) (𝓝 (h.1 (G.collapse y))) :=
        hcomp.contMDiffAt.continuousAt
      have hright : ∀ᶠ x in 𝓝 (h.1 (G.collapse y)),
          G₂.collapse (hd.localInverse x) = x ∧ hd.localInverse x ∉ range G₂.seam := by
        refine Filter.Eventually.and ?_ ?_
        · rw [← hze]
          exact hd.localInverse_eventuallyEq_right
        · exact hg2.contMDiffAt.continuousAt.preimage_mem_nhds
            (G₂.isClosed_range_seam.isOpen_compl.mem_nhds (by rw [hg1]; exact hz))
      filter_upwards [hc.eventually hright, hnear] with w hw hws
      exact G₂.bijOn_collapse.injOn hw.2 (hFoff w hws).1 (hw.1.trans (hFoff w hws).2.symm)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 2) T'.surface.carrier hcomp hg2) e, ?_, ?_⟩
    · have hgo : T.surface.orientation.PreservesAt T'.surface.orientation hd.localInverse
          (h.1 (G.collapse y)) := by
        rw [← hze]
        exact Manifold.Orientation.PreservesAt.of_comp_right (G₂.preservesAt_collapse _ hz)
          ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
            hd.localInverse_eventuallyEq_left.symm)
          (hd.localInverse_mdifferentiableAt (by simp))
          (hd.contMDiffAt.mdifferentiableAt (by simp))
      have hco : S'.surface.orientation.PreservesAt T.surface.orientation
          (h.1 ∘ G.collapse) y :=
        Manifold.Orientation.PreservesAt.comp (g := h.1) (h.2.1 _) (G.preservesAt_collapse y hy)
          (h.1.mdifferentiable (by simp) _) (hd₁.contMDiffAt.mdifferentiableAt (by simp))
      exact (Manifold.Orientation.PreservesAt.comp (g := hd.localInverse) (f := h.1 ∘ G.collapse)
        hgo hco (hg2.contMDiffAt.mdifferentiableAt (by simp))
        (hcomp.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq e
    · filter_upwards [hnear] with w hw using (hFoff w hw).2
  -- along the seam
  have hΨΨ : ∀ θ, ∀ᶠ x in 𝓝 ((0 : ℝ), θ), F (Ψ x) = Ψ₂ x := by
    intro θ
    have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) P 0) := by
      have e : (mfderiv (𝓡 2) (𝓡 2) P 0 : _ → _) = A := funext fun v => (hA v).symm
      rw [e]
      exact A.bijective
    have hPne : ∀ᶠ v in 𝓝 (0 : E₂), v ≠ 0 → P v ≠ p := by
      have hl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P 0 :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hP y) hbij
      filter_upwards [hl.localInverse_eventuallyEq_left] with v hv hv0 e
      refine hv0 ?_
      rw [← hP0] at e
      exact hv.symm.trans ((congrArg hl.localInverse e).trans
        (hl.localInverse_left_inv hl.localInverse_mem_target))
    have hQne : ∀ᶠ v in 𝓝 (0 : E₂), Q v ≠ p := by
      refine hQ.continuous.continuousAt.eventually_ne ?_
      rw [hQ0]
      exact fun e => G.isGlueingMap.1 (Subtype.ext e.symm)
    have h1 : Tendsto (fun x : ℝ × ℝ => polar x.1 x.2) (𝓝 (0, θ)) (𝓝 0) :=
      tendsto_polar_zero (continuous_fst.tendsto' _ _ rfl) (continuous_snd.tendsto _)
    have h2 : Tendsto (fun x : ℝ × ℝ => polar (-x.1) (-x.2)) (𝓝 (0, θ)) (𝓝 0) :=
      tendsto_polar_zero (continuous_fst.neg.tendsto' _ _ neg_zero) (continuous_snd.neg.tendsto _)
    have hr : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, θ), |x.1| < min ε ε₂ := by
      have hc : Continuous fun x : ℝ × ℝ => |x.1| := continuous_fst.abs
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using lt_min hε hε₂))
    filter_upwards [hr, h1.eventually hPP, h1.eventually hPne, h2.eventually hQQ,
      h2.eventually hQne] with ⟨r, t⟩ hr hPr hPr' hQr hQr'
    rw [lt_min_iff, abs_lt, abs_lt] at hr
    -- a point over which both collapses take matching values
    have key : G.collapse (Ψ (r, t)) ≠ p →
        G₂.collapse (Ψ₂ (r, t)) = h.1 (G.collapse (Ψ (r, t))) → F (Ψ (r, t)) = Ψ₂ (r, t) := by
      intro hne he
      have hy : Ψ (r, t) ∉ range G.seam := fun hs => hne ((G.mem_range_seam_iff _).1 hs)
      have hy₂ : Ψ₂ (r, t) ∉ range G₂.seam := fun hs => hne (h.1.injective
        ((he.symm.trans ((G₂.mem_range_seam_iff _).1 hs)).trans hp.symm))
      exact G₂.bijOn_collapse.injOn (hFoff _ hy).1 hy₂ ((hFoff _ hy).2.trans he.symm)
    rcases lt_trichotomy r 0 with h0 | rfl | h0
    · refine key ?_ ?_ <;> rw [hneg r t hr.1.1 h0]
      · exact hQr'
      · rw [hneg₂ r t hr.2.1 h0, hQr]
    · rw [hΨ0, hFseam, hΨ₂0, rayMap_trans]
      exact congrArg (fun u => G₂.seam (Module.Ray.map A₂ u))
        ((Module.Ray.map A).symm_apply_apply _)
    · refine key ?_ ?_ <;> rw [hpos r t h0 hr.1.2]
      · exact hPr' fun e => polar_one_ne_zero t (by
          rw [polar_eq_smul] at e
          exact (smul_eq_zero.1 e).resolve_left h0.ne')
      · rw [hpos₂ r t h0 hr.2.2, hPr]
  have hF : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F := by
    intro y
    by_cases hy : y ∈ range G.seam
    · obtain ⟨u, rfl⟩ := hy
      obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
      have e : G.seam u = Ψ (0, θ) := by
        rw [hΨ0, hθ]
        exact congrArg G.seam ((Module.Ray.map A).apply_symm_apply u).symm
      rw [e]
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hΨ θ) (hΨ₂ θ) (hΨΨ θ)
    · exact (hFloc y hy).1
  let f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier :=
    hF.diffeomorphOfBijective ⟨hinj, hsurj⟩
  have hfF : ∀ y, f y = F y := fun y => rfl
  have hiff : ∀ y, f y ∈ T'.points ↔ y ∈ S'.points := fun y => by
    rw [hfF, G₂.mem_points_iff, G.mem_points_iff]
    by_cases hy : y ∈ range G.seam
    · obtain ⟨u, rfl⟩ := hy
      rw [hFseam]
      simp
    · rw [(hFoff y hy).2, h.2.apply_mem_points_iff]
      simp [hy, (hFoff y hy).1]
  have horient : S'.surface.orientation.Preserves T'.surface.orientation f := fun y =>
    Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
      (f.isLocalDiffeomorph y) (closure_mono (fun z hz => (hFloc z hz).2.1)
        (G.dense_compl_range_seam y))
  refine ⟨⟨f, horient, ?_, fun y hy => ?_⟩, fun y hy => (hFoff y hy).2⟩
  · ext z
    refine ⟨?_, fun hz => ⟨f.symm z, ?_, f.apply_symm_apply z⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hiff y).2 hy
    · show f.symm z ∈ S'.points
      exact (hiff _).1 (by rw [f.apply_symm_apply]; exact hz)
  · have hys : (y : S'.surface.carrier) ∉ range G.seam := ((G.mem_points_iff y).1 y.2).1
    let x : S.points := ⟨G.collapse y, ((G.mem_points_iff y).1 y.2).2⟩
    have hx₂ : h.1 x ∈ T.points := (h.2.apply_mem_points_iff _).2 x.2
    obtain ⟨D₁, hD₁, hr₁⟩ := G.ray_eq y x rfl
    obtain ⟨D₂, hD₂, hr₂⟩ := G₂.ray_eq ⟨f y, hy⟩ ⟨h.1 x, hx₂⟩ (hFoff y hys).2
    refine (Module.Ray.map D₂).injective ?_
    rw [hr₂, h.2.2.2 x hx₂, ← hr₁]
    generalize S'.ray y = V
    induction V using Module.Ray.ind with
    | h v hv =>
      simp only [Module.Ray.map_apply]
      congr 1
      refine Eq.trans ?_ (hD₂ _).symm
      show mfderiv (𝓡 2) (𝓡 2) h.1 (G.collapse y) (D₁ v) =
        mfderiv (𝓡 2) (𝓡 2) G₂.collapse (F y) (mfderiv (𝓡 2) (𝓡 2) F y v)
      have h1 := mfderiv_comp_apply (x := (y : S'.surface.carrier)) (g := G₂.collapse) (f := F)
        ((isLocalDiffeomorphAt_collapse G₂ (hFoff y hys).1).mdifferentiableAt (by simp))
        ((hFloc y hys).1.mdifferentiableAt (by simp)) v
      have h2 := mfderiv_comp_apply (x := (y : S'.surface.carrier)) (g := h.1) (f := G.collapse)
        (h.1.mdifferentiable (by simp) _)
        ((isLocalDiffeomorphAt_collapse G hys).mdifferentiableAt (by simp)) v
      exact ((congrArg (mfderiv (𝓡 2) (𝓡 2) h.1 (G.collapse y)) (hD₁ v)).trans h2.symm).trans
        ((DFunLike.congr_fun (hFloc y hys).2.2.mfderiv_eq v).symm.trans h1)

/-- **Every diffeomorphism which matches two pairs of glued points lifts to the glued surfaces.**
In particular two glueings of one surface at one pair differ by a diffeomorphism glued from the
identity. -/
theorem exists_isGluedMorphism (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    (h : Morphism.MarkedDiffeo S T) (hp : h.1 p = p₂) (hq : h.1 q = q₂) :
    ∃ h' : Morphism.MarkedDiffeo S' T',
      G.IsGluedMorphism G₂ ⟨Quot.mk _ h, 0⟩ ⟨Quot.mk _ h', 0⟩ := by
  let o := (Module.finBasis ℝ E₂).orientation
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hΨ, hΨ0, hpos, hneg, hAo, hBo, hAr,
    hBr⟩ := exists_polar_position G o
  obtain ⟨P₂, Q₂, A₂, B₂, Ψ₂, ε₂, hε₂, hP₂, hP₂0, hA₂, hQ₂, hQ₂0, hB₂, hΨ₂, hΨ₂0, hpos₂, hneg₂,
    hA₂o, hB₂o, hA₂r, hB₂r⟩ := exists_polar_position G₂ o
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
    t2_separation fun e : (p₂ : T.surface.carrier) = q₂ => G₂.isGlueingMap.1 (Subtype.ext e)
  obtain ⟨k, ⟨K, hK, hK0, hK1⟩, hkU, hkP⟩ := exists_isotopic_germ_comp h p p₂ hp hU hpU
    hP hP0 hA hP₂ hP₂0 hA₂ o hAo hA₂o hAr hA₂r
  obtain ⟨l, ⟨L, hL, hL0, hL1⟩, hlV, hlQ⟩ := exists_isotopic_germ_comp h q q₂ hq hV hqV
    hQ hQ0 hB hQ₂ hQ₂0 hB₂ o hBo hB₂o hBr hB₂r
  -- the moved diffeomorphism
  let H : ℝ → Morphism.MarkedDiffeo S T := fun t => (h.trans (K t)).trans (L t)
  have hiso : Morphism.Isotopic h (H 1) := by
    refine ⟨H, hL.comp (contMDiff_fst.prodMk
      (hK.comp (contMDiff_fst.prodMk (h.1.contMDiff.comp contMDiff_snd)))), ?_, rfl⟩
    refine Subtype.ext (Diffeomorph.ext fun x => ?_)
    show (L 0).1 ((K 0).1 (h.1 x)) = h.1 x
    rw [hK0, hL0]
    rfl
  have hH : ∀ x, (H 1).1 x = l.1 (k.1 (h.1 x)) := fun x => by
    show (L 1).1 ((K 1).1 (h.1 x)) = _
    rw [hK1, hL1]
  have hHP : ∀ᶠ v in 𝓝 (0 : E₂), (H 1).1 (P v) = P₂ v := by
    have hu : ∀ᶠ v in 𝓝 (0 : E₂), P₂ v ∈ U :=
      hP₂.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hP₂0]; exact hpU))
    filter_upwards [hkP, hu] with v h1 h2
    rw [hH, h1]
    exact hlV _ fun h3 => Set.disjoint_left.1 hUV h2 h3
  have hHQ : ∀ᶠ v in 𝓝 (0 : E₂), (H 1).1 (Q v) = Q₂ v := by
    have hv : ∀ᶠ v in 𝓝 (0 : E₂), h.1 (Q v) ∈ V :=
      (h.1.continuous.comp hQ.continuous).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by rw [Function.comp_apply, hQ0, hq]; exact hqV))
    filter_upwards [hlQ, hv] with v h1 h2
    rw [hH, hkU _ fun h3 => Set.disjoint_left.1 hUV h3 h2, h1]
  obtain ⟨h', hh'⟩ := exists_glued_of_germs G G₂ (H 1) ((hiso.apply_eq p.2).symm.trans hp)
    ((hiso.apply_eq q.2).symm.trans hq) hε hε₂ hP hP0 hA hQ hQ0 hΨ hΨ0 hpos hneg hΨ₂ hΨ₂0 hpos₂
    hneg₂ hHP hHQ
  exact ⟨h', rfl, H 1, h', (Quot.sound hiso).symm, rfl, (hiso.apply_eq p.2).symm.trans hp,
    (hiso.apply_eq q.2).symm.trans hq, hh'⟩

end FarTopology.ConformalBlocks
