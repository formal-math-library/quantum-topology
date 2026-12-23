/-
Diffeomorphisms fixing a point straightened on a disc about it.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.Convex.Contractible

/-!
# Straightening a diffeomorphism at a fixed point

A diffeomorphism of a surface without boundary which fixes the centre of a smoothly embedded
plane is isotopic, through homeomorphisms fixing the centre, to one which is the identity near
the unit disc.

Route: pushes supported in the plane undo the diffeomorphism on the disc; their track of the
centre runs in the plane, so is null-homotopic, and they are isotopic to the identity fixing it.

## Main results

* `StableMappingClass.isotopicThrough_fixing_one_of_isPush`.
* `StableMappingClass.exists_diffeoGroup_eqOn_disc_isotopicThrough_fixing`.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X]

/-- A push inside an injective image of the plane which fixes the centre of that image is
isotopic to the identity through homeomorphisms fixing the centre. -/
theorem isotopicThrough_fixing_one_of_isPush (o : Manifold.Orientation (𝓡 2) X)
    {e : EuclideanSpace ℝ (Fin 2) → X} (he : Topology.IsEmbedding e) {Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X}
    (hΦ : Manifold.IsPush o (range e) Φ) (hΦ0 : Φ (e 0) = e 0) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing ({e 0} : Set X)) Φ.toHomeomorph 1 := by
  obtain ⟨ψ, hψ, -, -, hψ0, hψ1, C, -, hC, hid⟩ := hΦ
  let K : I → X ≃ₜ X := fun t => (ψ t).toHomeomorph
  let p : Path (e 0) (e 0) :=
    { toFun := fun t => ψ t (e 0)
      continuous_toFun := hψ.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      source' := by simp [hψ0]
      target' := by simp [hψ1, hΦ0] }
  have hmem : ∀ t : I, p t ∈ range e := by
    intro t
    show ψ t (e 0) ∈ range e
    by_contra hne
    exact hne ⟨0, ((ψ t).injective (hid t _ fun h => hne (hC h))).symm⟩
  let h := he.toHomeomorph
  have h0 : h.symm ⟨e 0, mem_range_self 0⟩ = 0 :=
    h.injective ((h.apply_symm_apply _).trans (Subtype.ext rfl))
  let γ : Path (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    { toFun := fun t => h.symm ⟨p t, hmem t⟩
      continuous_toFun := h.symm.continuous.comp (p.continuous.subtype_mk hmem)
      source' := by simpa using h0
      target' := by simpa using h0 }
  have hγ : γ.map he.continuous = p := by
    ext t
    exact congrArg Subtype.val (h.apply_symm_apply ⟨p t, hmem t⟩)
  have hp : p.Homotopic (Path.refl (e 0)) := by
    rw [← hγ, show Path.refl (e 0) = (Path.refl (0 : EuclideanSpace ℝ (Fin 2))).map he.continuous
      from Path.ext rfl]
    exact (SimplyConnectedSpace.paths_homotopic γ (Path.refl 0)).map ⟨e, he.continuous⟩
  have := Surface.isotopicThrough_fixing_of_homotopic_tracks (o := o) (G := ⊤) le_top
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) BoundarylessManifold.isInteriorPoint
    (F := K) (hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd))
    (fun _ => Subgroup.mem_top _) (Homeomorph.ext fun y => hψ0 y) (F' := fun _ => 1)
    continuous_snd (fun _ => Subgroup.one_mem _) rfl (p := p) (fun _ => rfl)
    (p' := Path.refl (e 0)) (fun _ => rfl) hp
  rwa [top_inf_eq, show K 1 = Φ.toHomeomorph from Homeomorph.ext fun y => hψ1 y] at this

/-- A diffeomorphism which fixes the centre of a smoothly embedded plane is isotopic, fixing the
centre, to one which is the identity near the unit disc. -/
theorem exists_diffeoGroup_eqOn_disc_isotopicThrough_fixing (o : Manifold.Orientation (𝓡 2) X)
    {e : EuclideanSpace ℝ (Fin 2) → X}
    (he : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e) (hinj : Injective e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z))
    {d : X ≃ₜ X} (hd : d ∈ Surface.diffeoGroup o (∅ : Set X)) (hdx : d (e 0) = e 0) :
    ∃ F ∈ Surface.diffeoGroup o (∅ : Set X), ∃ U : Set X, IsOpen U ∧ e '' closedBall 0 1 ⊆ U ∧
      EqOn F id U ∧ Homeomorph.IsotopicThrough (Homeomorph.fixing ({e 0} : Set X)) F d := by
  have hlocal : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => he.contMDiffAt) (hbij z)
  have hemb : Topology.IsOpenEmbedding e :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.continuous hinj
      hlocal.isLocalHomeomorph.isOpenMap
  obtain ⟨oE, hor⟩ :=
    Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hlocal o
  have hemd : ∀ z, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) e z :=
    fun z => (he z).mdifferentiableAt (by simp)
  -- the scale at which `d` keeps the disc in the plane
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1
    ((hemb.isOpen_range.preimage d.continuous).preimage he.continuous) 0
    ⟨0, hdx.symm⟩
  set ε : ℝ := δ / 3 with hεdef
  have hε : 0 < ε := by positivity
  let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ε • ContinuousLinearMap.id ℝ _
  have hSdet : 0 < LinearMap.det (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    by simp [S]; positivity
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    invFun e (d (e (S z)))
  let W : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2
  have hW : ∀ z ∈ W, d (e (S z)) ∈ range e := fun z hz => by
    refine hδU ?_
    rw [mem_ball_zero_iff] at hz ⊢
    simp only [S, _root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg hε.le]
    nlinarith [hεdef]
  have heψ : ∀ z ∈ W, e (ψ z) = d (e (S z)) := fun z hz => invFun_eq (hW z hz)
  have hdsm := Surface.contMDiff_of_mem_diffeoGroup hd
  have hψsm : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ z := by
    intro z hz
    have hl := hlocal (ψ z)
    have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (fun w => d (e (S w))) z :=
      (hdsm.comp (he.comp S.contDiff.contMDiff)).contMDiffAt
    have hinv : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (invFun e) (d (e (S z))) := by
      rw [← heψ z hz]
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      exact hinj ((invFun_eq ⟨_, hl.localInverse_right_inv hy⟩).trans
        (hl.localInverse_right_inv hy).symm)
    exact hinv.comp z hc
  have hψinj : InjOn ψ W := by
    intro z hz w hw h
    have h' := congrArg e h
    rw [heψ z hz, heψ w hw] at h'
    have h'' := hinj (d.injective h')
    simpa [S, hε.ne'] using h''
  have hψdet : ∀ z ∈ W, 0 < (fderiv ℝ ψ z).det := by
    intro z hz
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ z := (hψsm z hz).mdifferentiableAt (by simp)
    have hSd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) S z :=
      (S.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) oE).PreservesAt o
        ((d : X → X) ∘ e ∘ S) z :=
      Manifold.Orientation.PreservesAt.comp (hd.1.1.2.2 (e (S z)))
        ((hor (S z)).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos oE
          (by rw [ContinuousLinearMap.fderiv]; exact hSdet)) (hemd _) hSd)
        (hdsm.mdifferentiableAt (by simp)) ((hemd _).comp z hSd)
    have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) oE).PreservesAt o
        (e ∘ ψ) z := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (heψ w hw).symm
    have h3 := (hor (ψ z)).of_comp_left h2 (hemd _) hψd
    have h4 := (Manifold.carriesOrientation_iff_sign_det oE oE oE
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ z)).1 h3
    simp only [if_true, one_mul, mfderiv_eq_fderiv] at h4
    exact sign_eq_one_iff.1 h4.symm
  have hψ0 : ψ 0 = 0 := hinj (by rw [heψ 0 (mem_ball_self (by norm_num))]; simpa using hdx)
  -- the two supported families
  obtain ⟨Θc, hΘc, hΘc1⟩ := Manifold.exists_supportedFamily_eqOn_ball
    (isOpen_univ : IsOpen (univ : Set (EuclideanSpace ℝ (Fin 2)))) (subset_univ _)
    S.contDiff.contDiffOn
    (fun z _ w _ h => by simpa [S, hε.ne'] using h)
    (fun z _ => by
      rw [ContinuousLinearMap.fderiv]
      exact (LinearEquiv.smulOfNeZero ℝ _ ε hε.ne').bijective)
    (by rw [ContinuousLinearMap.fderiv]; exact hSdet)
  obtain ⟨Θ, hΘ, hΘ1⟩ := Manifold.exists_supportedFamily_eqOn_ball
    (isOpen_ball : IsOpen W) (closedBall_subset_ball one_lt_two)
    (fun z hz => (contMDiffAt_iff_contDiffAt.1 (hψsm z hz)).contDiffWithinAt) hψinj
    (fun z hz => (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      (hψdet z hz).ne').bijective)
    (hψdet 0 (mem_ball_self (by norm_num)))
  obtain ⟨Φc, hΦc, hΦce⟩ := hΘc.exists_isPush oE isOpen_univ he.contMDiffOn
    (fun z _ => hor z) hinj.injOn (o := o)
  obtain ⟨Φ, hΦ, hΦe⟩ := hΘ.exists_isPush oE isOpen_univ he.contMDiffOn
    (fun z _ => hor z) hinj.injOn (o := o)
  rw [image_univ] at hΦc hΦ
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_self zero_le_one
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    interior ({z | Θc 1 z = S z} ∩ {z | Θ 1 z = ψ z} ∩ W)
  have hmemPush : ∀ {Ψ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X}, Manifold.IsPush o (range e) Ψ →
      Ψ.toHomeomorph ∈ Surface.diffeoGroup o (∅ : Set X) := fun {Ψ} h =>
    ⟨⟨⟨Ψ.contMDiff, Ψ.symm.contMDiff, h.preserves⟩, fun _ hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, image_empty _⟩
  have hc0 : Φc (e 0) = e 0 := by
    rw [hΦce 0 (mem_univ _), hΘc1.self_of_nhdsSet 0 h0]
    simp
  have hΦ0 : Φ (e 0) = e 0 := by
    rw [hΦe 0 (mem_univ _), hΘ1.self_of_nhdsSet 0 h0, hψ0]
  have hΦ0' : Φ.symm (e 0) = e 0 := (congrArg Φ.symm hΦ0.symm).trans (Φ.symm_apply_apply _)
  refine ⟨Φ.symm.toHomeomorph * d * Φc.toHomeomorph,
    mul_mem (mul_mem (hmemPush hΦ.symm) hd) (hmemPush hΦc), e '' V,
    hemb.isOpenMap _ isOpen_interior, image_mono ?_, ?_, ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 (inter_mem (inter_mem hΘc1 hΘ1)
      (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball one_lt_two)))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hzc, hzψ⟩, hzW⟩ := interior_subset hz
    show Φ.symm (d (Φc (e z))) = e z
    rw [hΦce z (mem_univ _), hzc, ← heψ z hzW, ← hzψ, ← hΦe z (mem_univ _),
      Diffeomorph.symm_apply_apply]
  · simpa using ((isotopicThrough_fixing_one_of_isPush o hemb.isEmbedding hΦ.symm hΦ0').mul
      (Homeomorph.IsotopicThrough.refl fun y hy => (mem_singleton_iff.1 hy) ▸ hdx)).mul
      (isotopicThrough_fixing_one_of_isPush o hemb.isEmbedding hΦc hc0)

end StableMappingClass
