import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SphereHomeomorph
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Knot.Tube.Precomp
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverAtlas
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Filling a homeomorphism of tube exteriors

A homeomorphism of the exteriors of two tubes that carries the one parametrised boundary torus to
the other extends by the tubes to a homeomorphism of the sphere. If the tubes are smooth and
preserve orientation it has a smooth germ of positive Jacobian at a point of the core, so it is
isotopic to the identity and the directed cores are ambient isotopic.

## Main results

* `Canon.IsTube.exists_fill_of_extension`, `Canon.IsTube.exists_fill`
* `Canon.areAmbientIsotopicOriented_of_exteriorHomeomorph`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point of the solid torus outside the open part lies on the boundary torus. -/
theorem exists_boundaryMap_eq {p : SolidTorus} (hp : p ∉ SolidTorus.openPart) :
    ∃ t, SolidTorus.boundaryMap t = p := by
  have h1 : ‖(p.2 : ℂ)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 hp)
  exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), Prod.ext rfl (Subtype.ext rfl)⟩

/-- The tube and its exterior cover the space. -/
theorem mem_range_or_mem_knotExterior {Z : Type*} (ρ : SolidTorus → Z) (z : Z) :
    z ∈ range ρ ∨ z ∈ knotExterior ρ :=
  or_iff_not_imp_left.2 fun hz hz' => hz <| by
    obtain ⟨-, p, -, rfl⟩ := mem_iUnion.1 hz'
    exact mem_range_self p

/-- A map of the solid torus and a homeomorphism of tube exteriors which agree on the boundary
torus of the first tube define together a continuous map. -/
private theorem exists_fillMap [T2Space X] {τ : SolidTorus → X} {τ' : SolidTorus → Y}
    (hτ : IsTube τ) {g : SolidTorus → Y} (hg : Continuous g)
    (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : ∀ t, (h (hτ.isTubeFamily.boundaryTorus () t) : Y) = g (SolidTorus.boundaryMap t)) :
    ∃ F : X → Y, Continuous F ∧ (∀ p, F (τ p) = g p) ∧ ∀ x : knotExterior τ, F x = h x := by
  classical
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hmem : ∀ p : SolidTorus,
      p ∈ SolidTorus.openPart → τ p ∈ (⋃ _ : Unit, τ '' SolidTorus.openPart) :=
    fun p hp => mem_iUnion.2 ⟨(), p, hp, rfl⟩
  let F : X → Y := fun x => if hx : x ∈ range τ then g hx.choose
    else h ⟨x, (mem_range_or_mem_knotExterior τ x).resolve_left hx⟩
  have hFτ : ∀ p, F (τ p) = g p := fun p => by
    have hx : τ p ∈ range τ := mem_range_self p
    simp only [F, dif_pos hx]
    rw [hτ.isEmbedding.injective hx.choose_spec]
  have hFh : ∀ x : knotExterior τ, F x = h x := fun x => by
    by_cases hx : (x : X) ∈ range τ
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨t, rfl⟩ := exists_boundaryMap_eq fun hop => x.2 (hp ▸ hmem p hop)
      rw [← hp, hFτ]
      have e : hτ.isTubeFamily.boundaryTorus () t = x := Subtype.ext hp
      rw [← e, hb]
    · simp only [F, dif_neg hx]
  have hext : IsClosed (knotExterior τ) := by
    have ho : IsOpen (⋃ _ : Unit, τ '' SolidTorus.openPart) := by
      refine isOpen_iUnion fun _ => ?_
      have e : τ '' SolidTorus.openPart = f '' {p | ‖p.2‖ < 1} := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1, p.2), hp, (hfτ p).symm⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, hfτ _⟩
      rw [e]
      exact hf.isOpenMap _ (isOpen_lt continuous_snd.norm continuous_const)
    exact ho.isClosed_compl
  refine ⟨F, ?_, hFτ, hFh⟩
  rw [← continuousOn_univ, show (univ : Set X) = range τ ∪ knotExterior τ from
    (eq_univ_of_forall fun x => mem_range_or_mem_knotExterior τ x).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isCompact_range hτ.isEmbedding.continuous).isClosed hext
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (range τ).domRestrict F = g ∘ hτ.isEmbedding.toHomeomorph.symm := funext fun x => by
      obtain ⟨p, hp⟩ := x.2
      have : hτ.isEmbedding.toHomeomorph.symm x = p :=
        hτ.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext hp.symm)
      simp only [Function.comp_apply, this, Set.domRestrict_apply, ← hp, hFτ]
    rw [e]
    exact hg.comp (Homeomorph.continuous _)
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (continuous_subtype_val.comp h.continuous).congr fun x => (hFh x).symm

/-- A homeomorphism of tube exteriors extends over the tubes to a homeomorphism of the spaces,
given a homeomorphism of the solid torus which has the same effect on the boundary torus. -/
theorem IsTube.exists_fill_of_extension [T2Space X] [T2Space Y] {τ : SolidTorus → X}
    {τ' : SolidTorus → Y} (hτ : IsTube τ) (hτ' : IsTube τ')
    (h : knotExterior τ ≃ₜ knotExterior τ') {φ : Torus ≃ₜ Torus}
    (hb : ∀ t, h (hτ.isTubeFamily.boundaryTorus () t) = hτ'.isTubeFamily.boundaryTorus () (φ t))
    {Ψ : SolidTorus ≃ₜ SolidTorus}
    (hΨ : ∀ t, Ψ (SolidTorus.boundaryMap t) = SolidTorus.boundaryMap (φ t)) :
    ∃ H : X ≃ₜ Y, (∀ p, H (τ p) = τ' (Ψ p)) ∧ ∀ x : knotExterior τ, H x = h x := by
  obtain ⟨F, hF, hFτ, hFh⟩ := exists_fillMap hτ (hτ'.isEmbedding.continuous.comp Ψ.continuous) h
    fun t => (congrArg Subtype.val (hb t)).trans (congrArg τ' (hΨ t).symm)
  obtain ⟨G, hG, hGτ, hGh⟩ := exists_fillMap hτ' (hτ.isEmbedding.continuous.comp Ψ.symm.continuous)
    h.symm fun t => by
      obtain ⟨u, rfl⟩ := φ.surjective t
      rw [← hb u, h.symm_apply_apply, Function.comp_apply, ← hΨ u, Ψ.symm_apply_apply]
      rfl
  refine ⟨⟨⟨F, G, fun x => ?_, fun y => ?_⟩, hF, hG⟩, hFτ, hFh⟩
  · rcases mem_range_or_mem_knotExterior τ x with ⟨p, rfl⟩ | hx
    · rw [hFτ, Function.comp_apply, hGτ, Function.comp_apply, Ψ.symm_apply_apply]
    · rw [hFh ⟨x, hx⟩, hGh, h.symm_apply_apply]
  · rcases mem_range_or_mem_knotExterior τ' y with ⟨p, rfl⟩ | hy
    · rw [hGτ, Function.comp_apply, hFτ, Function.comp_apply, Ψ.apply_symm_apply]
    · rw [hGh ⟨y, hy⟩, hFh, h.apply_symm_apply]

/-- A homeomorphism of tube exteriors that carries one parametrised boundary torus to the other
extends over the tubes to a homeomorphism of the spaces. -/
theorem IsTube.exists_fill [T2Space X] [T2Space Y] {τ : SolidTorus → X} {τ' : SolidTorus → Y}
    (hτ : IsTube τ) (hτ' : IsTube τ') (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : ∀ t, h (hτ.isTubeFamily.boundaryTorus () t) = hτ'.isTubeFamily.boundaryTorus () t) :
    ∃ H : X ≃ₜ Y, (∀ p, H (τ p) = τ' p) ∧ ∀ x : knotExterior τ, H x = h x :=
  hτ.exists_fill_of_extension hτ' h (φ := Homeomorph.refl Torus) hb
    (Ψ := Homeomorph.refl SolidTorus) fun _ => rfl

variable {τ τ' : SolidTorus → SphereThree}

/-- Near a point of the open part a smooth orientation-preserving tube is, in the coordinates of
the cylinder and of space, smooth with positive Jacobian. -/
private theorem exists_chart {f : Circle × ℂ → SphereThree}
    (hfs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    (hfi : ∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p))
    (hfτ : ∀ p : SolidTorus, τ p = f (p.1, p.2)) (hop : IsOrientationPreservingTube τ) {v : E3}
    (hv : ‖(circlePlane v).2‖ < 1) (hN : f (circlePlane v) ≠ northPole) :
    ∃ D : Set E3, IsOpen D ∧ v ∈ D ∧ (∀ u ∈ D, f (circlePlane u) ≠ northPole ∧
        ‖(circlePlane u).2‖ < 1) ∧
      ContDiffOn ℝ ∞ (fun u => ofSphereThree (f (circlePlane u))) D ∧
      (∀ u ∈ D, Function.Injective (fderiv ℝ (fun u => ofSphereThree (f (circlePlane u))) u)) ∧
      0 < LinearMap.det
        (fderiv ℝ (fun u => ofSphereThree (f (circlePlane u))) v).toLinearMap := by
  set F : E3 → E3 := fun u => ofSphereThree (f (circlePlane u)) with hF
  set D : Set E3 := {u | f (circlePlane u) ≠ northPole} ∩ {u | ‖(circlePlane u).2‖ < 1} with hD
  have hDo : IsOpen D := (isOpen_ne_fun (hfs.continuous.comp circlePlane.continuous)
    continuous_const).inter (isOpen_lt (circlePlane.continuous.snd.norm) continuous_const)
  have hFs : ContDiffOn ℝ ∞ F D := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_ofSphereThree.comp (hfs.comp contMDiff_circlePlane).contMDiffOn fun u hu => hu.1)
  have hFd : ∀ u ∈ D, Function.Injective (fderiv ℝ F u) := fun u hu a b hab => by
    have hev : toSphereThree ∘ F =ᶠ[𝓝 u] f ∘ circlePlane :=
      eventually_of_mem (hDo.mem_nhds hu) fun w hw => toSphereThree_ofSphereThree hw.1
    have h1 := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
    rw [mfderiv_comp u (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((hFs.contDiffAt (hDo.mem_nhds hu)).contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp u (hfs.mdifferentiableAt (by simp))
        (contMDiff_circlePlane.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h1
    refine (bijective_mfderiv_circlePlane u).1 (hfi _ ?_)
    exact ((congrArg (fun T => T a) h1).symm.trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) toSphereThree (F u)) hab)).trans (congrArg (fun T => T b) h1)
  refine ⟨D, hDo, ⟨hN, hv⟩, fun u hu => hu, hFs, hFd, ?_⟩
  obtain ⟨f₂, hf₂, hf₂τ, hfo⟩ := hop
  have hev : (fun u : E3 => ofSphereThree (f₂ (circlePlane u))) =ᶠ[𝓝 v] F :=
    eventually_of_mem (hDo.mem_nhds ⟨hN, hv⟩) fun u hu => by
      show ofSphereThree (f₂ (circlePlane u)) = ofSphereThree (f (circlePlane u))
      have e := (hf₂τ ((circlePlane u).1, ⟨(circlePlane u).2,
        mem_closedBall_zero_iff.2 hu.2.le⟩)).symm.trans (hfτ _)
      exact congrArg ofSphereThree e
  have hop' : IsOrientationPreservingAt F v := by
    refine (hfo v fun e => hN ?_).congr_of_eventuallyEq hev
    have e' := (hf₂τ ((circlePlane v).1, ⟨(circlePlane v).2,
      mem_closedBall_zero_iff.2 hv.le⟩)).symm.trans (hfτ _)
    exact e'.symm.trans e
  have hdne : (fderiv ℝ F v).det ≠ 0 := fun h0 =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 (hFd v ⟨hN, hv⟩))
  let L := ((fderiv ℝ F v).toContinuousLinearEquivOfDetNeZero hdne)
  refine (isOrientationPreservingAt_iff_det_pos (L := L) ?_ ?_).1 hop'
  · simpa [L] using ((hFs.contDiffAt (hDo.mem_nhds ⟨hN, hv⟩)).differentiableAt
      (by simp)).hasFDerivAt
  · exact eventually_of_mem (hDo.mem_nhds ⟨hN, hv⟩) fun u hu =>
      (hFs.continuousOn.continuousAt (hDo.mem_nhds hu))

/-- Two smooth orientation-preserving tubes whose exteriors are homeomorphic by a homeomorphism
that carries one parametrised boundary torus to the other have ambient isotopic directed cores. -/
theorem areAmbientIsotopicOriented_of_exteriorHomeomorph (hs : IsSmoothTube τ)
    (hs' : IsSmoothTube τ') (ho : IsOrientationPreservingTube τ)
    (ho' : IsOrientationPreservingTube τ') (hτ : IsTube τ) (hτ' : IsTube τ')
    (h : knotExterior τ ≃ₜ knotExterior τ')
    (hb : ∀ t, h (hτ.isTubeFamily.boundaryTorus () t) = hτ'.isTubeFamily.boundaryTorus () t) :
    AreAmbientIsotopicOriented (τ ∘ SolidTorus.core) (τ' ∘ SolidTorus.core) := by
  obtain ⟨H, hH, -⟩ := hτ.exists_fill hτ' h hb
  obtain ⟨f, hf, hfs, hfi, hfτ⟩ := hs
  obtain ⟨f', hf', hfs', hfi', hfτ'⟩ := hs'
  let pt : ℝ → E3 := fun x => !₂[x, 0, 0]
  have hpt : ∀ x, circlePlane (pt x) = (Circle.exp x, 0) := fun x =>
    Prod.ext (by simp [circlePlane, pt])
      (Complex.ext (by simp [circlePlane, pt]) (by simp [circlePlane, pt]))
  -- a point of the core that neither tube sends to the pole
  obtain ⟨x, hx, hx'⟩ : ∃ x, f (Circle.exp x, 0) ≠ northPole ∧
      f' (Circle.exp x, 0) ≠ northPole := by
    by_contra hcon
    push Not at hcon
    have key : ∀ {g : Circle × ℂ → SphereThree}, Function.Injective g → ∀ {x y : ℝ},
        g (Circle.exp x, 0) = northPole → g (Circle.exp y, 0) = northPole →
        Circle.exp x = Circle.exp y := fun hg x y h1 h2 =>
      congrArg Prod.fst (hg (h1.trans h2.symm))
    have hne : ∀ {x y : ℝ}, 0 < y - x → y - x < 2 * Real.pi →
        Circle.exp x ≠ Circle.exp y := fun {x y} h1 h2 e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
      have : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hm0 : (0 : ℤ) < m := by exact_mod_cast this.1
      have hm1 : m < 1 := by exact_mod_cast this.2
      omega
    have h01 := hne (x := 0) (y := 1) (by norm_num) (by linarith [Real.two_le_pi])
    have h02 := hne (x := 0) (y := 2) (by norm_num) (by linarith [Real.two_le_pi])
    have h12 := hne (x := 1) (y := 2) (by norm_num) (by linarith [Real.two_le_pi])
    by_cases h0 : f (Circle.exp 0, 0) = northPole
    · have h1 := hcon 1 fun e => h01 (key hf.injective h0 e)
      exact h12 (key hf'.injective h1 (hcon 2 fun e => h02 (key hf.injective h0 e)))
    · by_cases h1 : f (Circle.exp 1, 0) = northPole
      · exact h02 (key hf'.injective (hcon 0 h0)
          (hcon 2 fun e => h12 (key hf.injective h1 e)))
      · exact h01 (key hf'.injective (hcon 0 h0) (hcon 1 h1))
  set v := pt x with hv
  have hv1 : ‖(circlePlane v).2‖ < 1 := by rw [hpt, norm_zero]; exact one_pos
  obtain ⟨D, hDo, hvD, hDm, hFs, hFd, hdet⟩ :=
    exists_chart hfs hfi hfτ ho hv1 (by rw [hpt]; exact hx)
  obtain ⟨D', hD'o, hvD', hDm', hFs', -, hdet'⟩ :=
    exists_chart hfs' hfi' hfτ' ho' hv1 (by rw [hpt]; exact hx')
  set F : E3 → E3 := fun u => ofSphereThree (f (circlePlane u)) with hFdef
  set F' : E3 → E3 := fun u => ofSphereThree (f' (circlePlane u)) with hF'def
  obtain ⟨B, hBs, hBF⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hDo hFs.contMDiffOn hvD (by
    rw [mfderiv_eq_fderiv]
    exact ⟨hFd v hvD, LinearMap.surjective_of_injective
      (f := (fderiv ℝ F v).toLinearMap) (hFd v hvD)⟩)
  -- the germ of the filled map
  set W : Set E3 := B.target ∩ B.symm ⁻¹' (D ∩ D') with hW
  have hWo : IsOpen W := B.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage B.open_target
    (hDo.inter hD'o)
  have hFv : F v ∈ B.target ∧ B.symm (F v) = v := by
    rw [hBF hBs]
    exact ⟨B.map_source hBs, B.left_inv hBs⟩
  have hrep : ∀ y ∈ W, H (toSphereThree y) = f' (circlePlane (B.symm y)) := fun y hy => by
    obtain ⟨hy1, hyD, hyD'⟩ := hy
    obtain ⟨hn, hlt⟩ := hDm _ hyD
    have hy' : F (B.symm y) = y := (hBF (B.map_target hy1)).trans (B.right_inv hy1)
    set u := B.symm y
    rw [← hy']
    show H (toSphereThree (ofSphereThree (f (circlePlane u)))) = _
    rw [toSphereThree_ofSphereThree hn]
    have e := hH ((circlePlane u).1, ⟨(circlePlane u).2, mem_closedBall_zero_iff.2 hlt.le⟩)
    rwa [hfτ, hfτ'] at e
  have hWv : F v ∈ W := ⟨hFv.1, by rw [mem_preimage, hFv.2]; exact ⟨hvD, hvD'⟩⟩
  have hg : ContDiffOn ℝ ∞ (fun y => ofSphereThree (H (toSphereThree y))) W :=
    (hFs'.comp ((contMDiffOn_iff_contDiffOn.1 B.contMDiffOn_invFun).mono inter_subset_left)
      fun y hy => hy.2.2).congr fun y hy => congrArg ofSphereThree (hrep y hy)
  refine ⟨Homeomorph.refl Circle, AreIsotopic.refl _, H, ?_, fun z => hH _⟩
  refine areIsotopic_refl_of_germ H hWo hWv (fun y hy e => (hDm' _ hy.2.2).1
    ((hrep y hy).symm.trans e)) hg ?_
  have hcomp : (fun y => ofSphereThree (H (toSphereThree y))) ∘ F =ᶠ[𝓝 v] F' := by
    have hS : IsOpen (D ∩ B.source) := hDo.inter B.open_source
    filter_upwards [hS.mem_nhds ⟨hvD, hBs⟩, hD'o.mem_nhds hvD'] with u hu hu'
    have h1 : B.symm (F u) = u := by rw [hBF hu.2]; exact B.left_inv hu.2
    have h2 : F u ∈ W := ⟨by rw [hBF hu.2]; exact B.map_source hu.2,
      by rw [mem_preimage, h1]; exact ⟨hu.1, hu'⟩⟩
    show ofSphereThree (H (toSphereThree (F u))) = F' u
    rw [hrep _ h2, h1]
  have hc := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp v ((hg.contDiffAt (hWo.mem_nhds hWv)).differentiableAt (by simp))
    ((hFs.contDiffAt (hDo.mem_nhds hvD)).differentiableAt (by simp))] at hc
  rw [← hc, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hdet'
  exact (pos_iff_pos_of_mul_pos hdet').2 hdet

end Canon

end
