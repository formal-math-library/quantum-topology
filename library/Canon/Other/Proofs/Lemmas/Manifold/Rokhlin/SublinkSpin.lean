import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinGluing
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkOfSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SurgeryCover
import Canon.Other.Proofs.Lemmas.Topology.PuncturedSolidTorus

/-!
# The spin structure of a characteristic sublink

On a surgery the class modulo two that is one on the disc circles of a characteristic sublink
vanishes on the circles that bound discs in the new solid tori, so it gives exactly one spin
structure with the parity of the sublink.

## Main results

* `Canon.existsUnique_turnOdd_extension`
* `Canon.SpatialFramedLink.existsUnique_spin_of_isCharacteristicSet`
-/

noncomputable section

open Module Set Function Metric
open scoped Manifold ContDiff Topology Real

namespace Canon

open SpinBall (PosMatrix matrixParity)
open Skein.FrameParity (E3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- A homomorphism odd on turns extends from the frames over an intersection to those over a set
with a field exactly once if its values along the field extend exactly once. -/
theorem existsUnique_turnOdd_extension {U V : Set M} (e : C(↥V, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x)
    (u₀ : singularHomology 1 ↥(framesOver o U) →+ ZMod 2) (hu₀ : IsTurnOdd u₀)
    (hβ : ∃! β : singularHomology 1 ↥V →+ ZMod 2,
      restrictHom (inter_subset_right (s := U)) β = u₀.comp (singularHomologyMap 1
        ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp
          (fieldLift (e.comp (ContinuousMap.inclusion inter_subset_right)) fun _ => he _)))) :
    ∃! u : singularHomology 1 ↥(framesOver o V) →+ ZMod 2, IsTurnOdd u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u =
        restrictHom inter_subset_left u₀ := by
  let e' : C(↥(U ∩ V), PositiveFrames o 3) :=
    e.comp (ContinuousMap.inclusion inter_subset_right)
  have he' : ∀ x, PositiveFrames.foot o 3 (e' x) = x := fun x => he _
  -- the two sides on a curve of the field over the intersection
  have hside : ∀ {T : Set (PositiveFrames o 3)} (h : framesOver o (U ∩ V) ⊆ T)
      (w : singularHomology 1 ↥T →+ ZMod 2) (c : C(Circle, ↥(U ∩ V))),
      restrictHom h w (closedCurveClass ((fieldLift e' he').comp c)) =
        w (closedCurveClass (((ContinuousMap.inclusion h).comp (fieldLift e' he')).comp c)) :=
    fun h w c => restrictHom_closedCurveClass h w _
  obtain ⟨β, hβ, huniq⟩ := hβ
  obtain ⟨u, ⟨hu, huc⟩, huu⟩ := existsUnique_turnOdd_of_field e he β
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => huu v ⟨hv.1, fun c => ?_⟩⟩
  · refine IsTurnOdd.ext_of_field (W := U ∩ V) (hu.restrictHom _) (hu₀.restrictHom _) e' he'
      fun c => ?_
    refine ((hside _ u c).trans (huc ((ContinuousMap.inclusion inter_subset_right).comp c))).trans
      (Eq.trans ?_ (hside _ u₀ c).symm)
    have h := DFunLike.congr_fun hβ (closedCurveClass c)
    rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
      singularHomologyMap_closedCurveClass] at h
    exact h
  · have hres : restrictHom (inter_subset_right (s := U))
        (v.comp (singularHomologyMap 1 (fieldLift e he))) = u₀.comp (singularHomologyMap 1
          ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp
            (fieldLift e' he'))) :=
      addMonoidHom_ext_closedCurveClass fun d => by
        rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          singularHomologyMap_closedCurveClass, singularHomologyMap_closedCurveClass]
        exact (hside _ v d).symm.trans
          ((DFunLike.congr_fun hv.2 _).trans (hside _ u₀ d))
    rw [← huniq _ hres, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- A characteristic sublink is that of exactly one spin structure of the surgery. -/
theorem existsUnique_spin_of_isCharacteristicSet
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {C : Finset (Fin F.numComponents)} (hC : IsCharacteristicSet F.linkingMatrix C) :
    ∃! s : ManifoldSpinStructure o 3, F.HasSublinkParity C s ψ := by
  classical
  set U : Set M := range g.spatial
  have hU : IsOpen U := g.isOpenEmbedding_spatial.isOpen_range
  let hUhom : ↥F.toLink.complement ≃ₜ ↥U := g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
  let eU : C(↥U, PositiveFrames o 3) :=
    g.exteriorFrame.comp ⟨hUhom.symm, hUhom.symm.continuous⟩
  have heU : ∀ x, PositiveFrames.foot o 3 (eU x) = x := fun x => by
    show g.spatial (hUhom.symm x) = x.1
    exact congrArg Subtype.val (hUhom.apply_symm_apply x)
  obtain ⟨α, hα⟩ := hτ.1.exists_hom_discCircle fun j => if j ∈ C then (1 : ZMod 2) else 0
  obtain ⟨u₀, ⟨hu₀, hu₀c⟩, -⟩ := existsUnique_turnOdd_of_field eU heU
    (α.comp (singularHomologyMap 1 ⟨hUhom.symm, hUhom.symm.continuous⟩))
  have hval : ∀ c : C(Circle, ↥F.toLink.complement),
      u₀ (closedCurveClass ((fieldLift eU heU).comp
        ((⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp c))) =
      α (closedCurveClass c) := fun c => by
    rw [hu₀c, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact congrArg (fun d => α (closedCurveClass d))
      (ContinuousMap.ext fun z => hUhom.symm_apply_apply (c z))
  -- the pieces: the solid tori and a ball about the added point
  obtain ⟨W, hWo, hWd, hWs, hWU, hcover, eW, heW⟩ := g.exists_pointBall
  choose η e hη hfoot he using g.exists_solidFrame
  let P : Option (Fin F.numComponents) → Set M := fun a =>
    a.elim W (Link.IsSurgeryGluing.solidTorus σ)
  have hPo : ∀ a, IsOpen (P a) := fun a => by
    cases a
    exacts [hWo, g.isOpen_solidTorus _]
  have hdisj : Pairwise fun a b => Disjoint (P a) (P b) := fun a b hab => by
    cases a <;> cases b
    exacts [absurd rfl hab, hWd _, (hWd _).symm,
      g.disjoint_solidTorus fun h => hab (congrArg some h)]
  have hconn : ∀ a, IsPathConnected (U ∩ P a) := fun a => by
    cases a with
    | none => exact hWU.isPathConnected
    | some i =>
      rw [inter_comm]
      exact g.isPathConnected_inter_spatial (g.isOpen_solidTorus i)
        (Link.IsSurgeryGluing.isPreconnected_solidTorus_param.image _
          (g.continuous_solid i).continuousOn)
        ⟨σ i (0, 0), _, ⟨trivial, mem_ball_self one_pos⟩, rfl⟩
  have hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ ZMod 2, IsTurnOdd u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u =
        restrictHom inter_subset_left u₀ := fun a => by
    cases a with
    | none =>
      have := hWs.simplyConnectedSpace
      have := hWU.simplyConnectedSpace
      refine existsUnique_turnOdd_extension eW heW u₀ hu₀ ⟨0, ?_, fun β _ => ?_⟩
      · refine addMonoidHom_ext_closedCurveClass fun c => ?_
        have h0 : closedCurveClass (X := ↥(U ∩ W)) c = 0 := closedCurveClass_eq_zero c
        exact (congrArg _ h0).trans ((map_zero _).trans (((congrArg _ h0).trans (map_zero _)).symm))
      · exact addMonoidHom_ext_closedCurveClass fun c => by
          rw [closedCurveClass_eq_zero, map_zero, map_zero]
    | some i =>
      obtain ⟨Φ, hΦ⟩ := g.exists_solidTorusHomeomorph i
      obtain ⟨m, hm, -⟩ := g.exists_discBoundary i (r := 1 / 2) (by norm_num) (by norm_num)
      obtain ⟨c, A, hc, hA, hcm, hcomb⟩ :=
        g.exists_longitude hτ i (e i) (he i) (r := 1 / 2) (by norm_num) (by norm_num) m hm
      have hmU : ∀ z, (m z).1 ∈ U ∩ P (some i) := fun z => ⟨⟨c z, hcm z⟩, (m z).2⟩
      let m' : C(Circle, ↥(U ∩ P (some i))) := ⟨fun z => ⟨(m z).1, hmU z⟩, by fun_prop⟩
      refine existsUnique_turnOdd_extension (e i) (hfoot i) u₀ hu₀
        (existsUnique_hom_solidTorus inter_subset_right Φ (fun p => ?_) _ (r := 1 / 2)
          (by norm_num) (by norm_num) m' (fun z => ?_) ?_)
      · have h0 : ∀ a : Circle, ∀ w : ↥(ball (0 : ℂ) 1),
            Link.onSolidTorus (σ i) (a, w.1) = σ i (Complex.arg a / (2 * π), w.1) := fun _ _ => rfl
        constructor
        · intro hp hz
          have h1 : (Φ p).1 ∈ range g.spatial ∩ Link.IsSurgeryGluing.solidTorus σ i := hp
          rw [g.solidTorus_inter_spatial, hΦ, h0] at h1
          obtain ⟨q, ⟨-, -, hq⟩, hqe⟩ := h1
          exact hq ((g.solid_eq_imp hqe).2.1.symm.trans hz)
        · intro hz
          show (Φ p).1 ∈ range g.spatial ∩ Link.IsSurgeryGluing.solidTorus σ i
          rw [g.solidTorus_inter_spatial, hΦ, h0]
          exact mem_image_of_mem _ ⟨trivial, p.2.2, hz⟩
      · refine ⟨?_, (hm z).trans ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
          norm_num
        · rw [hΦ]
          show _ = σ i (Complex.arg (((1 : Circle) : ℂ)) / (2 * π), _)
          simp
      · refine (congrArg u₀ (singularHomologyMap_closedCurveClass _ _)).trans ?_
        let cU : C(Circle, ↥U) :=
          (⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp c
        refine (hu₀.apply_closedCurveClass eU heU _ cU A fun z => ?_).trans ?_
        · show (e i) (m z) = PositiveFrames.combine (A z) (g.exteriorFrame (hUhom.symm (cU z)))
          rw [show hUhom.symm (cU z) = c z from hUhom.symm_apply_apply (c z)]
          exact DFunLike.congr_fun hcomb z
        · rw [hval, hA, apply_longitude_eq_sum hτ α i (by norm_num) c hc]
          simp only [hα, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
          rw [hC i, show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl]
          exact CharTwo.add_self_eq_zero _
  obtain ⟨s, hs, huniq⟩ := existsUnique_spin_of_pieces hU hPo hdisj
    (fun x => (hcover x).imp id fun h => h.elim (fun h => ⟨none, h⟩) fun ⟨j, h⟩ => ⟨some j, h⟩)
    eU heU hconn u₀ hu₀ hpiece
  -- the parity is the class on the disc circles
  have hdisc : ∀ (t : ManifoldSpinStructure o 3) (c : C(Circle, ↥F.toLink.complement)),
      t.monodromy (closedCurveClass (g.exteriorFrame.comp c)) =
        (t.monodromy.comp (singularHomologyMap 1 (subtypeInclusion (framesOver o U))))
          (closedCurveClass ((fieldLift eU heU).comp
            ((⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp c))) := fun t c => by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact congrArg (fun d => t.monodromy (closedCurveClass d)) (ContinuousMap.ext fun z =>
      (congrArg g.exteriorFrame (hUhom.symm_apply_apply (c z))).symm)
  refine ⟨s, (hasSublinkParity_iff g C s).2 fun j => ?_, fun t ht => huniq t ?_⟩
  · rw [hdisc, hs, hval, hα]
  · have hodd : IsTurnOdd
        (t.monodromy.comp (singularHomologyMap 1 (subtypeInclusion (framesOver o U)))) :=
      fun γ hγ => by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
        exact t.monodromy_planeTurn _ hγ
    have hα' : t.monodromy.comp (singularHomologyMap 1 g.exteriorFrame) = α :=
      hτ.1.hom_ext_discCircle fun j => by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hα]
        exact (hasSublinkParity_iff g C t).1 ht j
    refine hodd.ext_of_field hu₀ eU heU fun c => ?_
    obtain ⟨d, rfl⟩ : ∃ d, (⟨hUhom, hUhom.continuous⟩ : C(↥F.toLink.complement, ↥U)).comp d = c :=
      ⟨(⟨hUhom.symm, hUhom.symm.continuous⟩ : C(↥U, ↥F.toLink.complement)).comp c,
        ContinuousMap.ext fun z => hUhom.apply_symm_apply (c z)⟩
    rw [← hdisc, hval, ← hα', AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

/-- A characteristic sublink is that of some spin structure of the surgery. -/
theorem exists_spin_of_isCharacteristicSet
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {C : Finset (Fin F.numComponents)} (hC : IsCharacteristicSet F.linkingMatrix C) :
    ∃ s : ManifoldSpinStructure o 3, F.HasSublinkParity C s ψ :=
  (existsUnique_spin_of_isCharacteristicSet hτ g hC).exists

end SpatialFramedLink

end Canon

end
