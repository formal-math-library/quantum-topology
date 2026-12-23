import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Bridge.Proofs.SimplyConnectedFour.SpinCores
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Complement

/-!
# The tubes of a surgery with spin result are good

In a closed four-manifold a class which is one on all turns over a simply connected open set is
one on every tube in it of a simultaneous surgery whose result is spin.

## Main results

* `SimplyConnectedFour.IsSurgerySystem.apply_frameLoop_eq_one`: the values.
-/

open Set Function Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {Z M : ClosedFour} {n : ℕ} {U : Fin n → CircleModel → Z.carrier}
  {G : Fin n → SphereModel → M.carrier} {K : Z.carrier → M.carrier}

/-- A circle tube of a closed manifold, as a tube of the closed four-manifold. -/
theorem IsSurgerySystem.isCircleTube (h : IsSurgerySystem Z M U G K) (i : Fin n) :
    IsCircleTube Z (U i) :=
  ⟨(h.circleTube i).isLocalDiffeomorph, (h.circleTube i).injective, (h.circleTube i).preserves⟩

/-- A sphere tube of a closed manifold, as a tube of the closed four-manifold. -/
theorem IsSurgerySystem.isSphereTube (h : IsSurgerySystem Z M U G K) (i : Fin n) :
    IsSphereTube M (G i) :=
  ⟨(h.sphereTube i).isLocalDiffeomorph, (h.sphereTube i).injective, (h.sphereTube i).preserves⟩

/-- **Spin surgery makes every tube good**: the class of a simply connected open set holding the
tubes is one on every tube of a simultaneous surgery with spin result. -/
theorem IsSurgerySystem.apply_frameLoop_eq_one (h : IsSurgerySystem Z M U G K)
    (hM : IsSpinOn M.orientation univ) {O : Set Z.carrier} (hO : IsOpen O)
    [SimplyConnectedSpace ↥O] (hUO : ∀ i p, U i p ∈ O)
    {u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2} (hu : IsTurnOdd u) (j : Fin n) :
    u (closedCurveClass ((h.isCircleTube j).frameLoop (B := O) fun θ => hUO j (0, θ))) = 1 := by
  obtain ⟨v, hv⟩ := hM
  have hT := h.isCircleTube j
  let γ := hT.parallelLoop
  set S : Set Z.carrier := O \ circleCores U with hS_def
  have hcl : IsClosed (circleCores U) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((h.circleTube i).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed
  have hSo : IsOpen S := hO.sdiff hcl
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hS : SimplyConnectedSpace ↥S := by
    have h0 := isSimplyConnected_compl_cores (X := ↥O) (E := EuclideanSpace ℝ (Fin 3)) (C := Circle)
      (by rw [finrank_euclideanSpace_fin]; norm_num) (T := fun i p => ⟨U i p, hUO i p⟩)
      (fun i => IsOpenEmbedding.of_comp _ hO.isOpenEmbedding_subtypeVal
        (h.circleTube i).isOpenEmbedding)
      (fun i k hik => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1
        (h.disjoint_circles hik) ⟨p, congrArg Subtype.val hp⟩ ⟨q, congrArg Subtype.val hq⟩)
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image] at h0
    refine (Homeomorph.setCongr ?_).toHomotopyEquiv.simplyConnectedSpace_iff.1 h0
    ext x
    simp only [hS_def, mem_image, mem_compl_iff, mem_iUnion, mem_range, mem_sdiff, circleCores,
      Subtype.exists, exists_and_right, exists_eq_right, Subtype.mk.injEq]
    exact ⟨fun ⟨hx, hn⟩ => ⟨hx, hn⟩, fun ⟨hx, hn⟩ => ⟨hx, hn⟩⟩
  have hfoot : ∀ θ, Canon.PositiveFrames.foot Z.orientation.toOther 4 (γ θ).1 =
      U j (parallelPoint, θ) := fun θ => rfl
  have hmem : ∀ θ, Canon.PositiveFrames.foot Z.orientation.toOther 4 (γ θ).1 ∈ S := fun θ => by
    rw [hfoot]
    exact ⟨hUO j _, h.notMem_circleCores j parallelPoint_ne_zero⟩
  let γS : C(Circle, ↥(framesOn Z.orientation S)) :=
    ⟨fun θ => ⟨(γ θ).1, hmem θ⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let Pa : C(Circle, ↥(framesOn Z.orientation O)) :=
    ⟨fun θ => ⟨(γ θ).1, (hmem θ).1⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hd : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 K S := fun z hz =>
    (((h.isLocalDiffeomorphAt z hz.2).contMDiffAt).of_le (by simp)).contMDiffWithinAt
  have hp : ∀ z ∈ S, Z.orientation.PreservesAt M.orientation K z := fun z hz =>
    h.preservesAt z hz.2
  let push := pushOn K hSo hd hp (mapsTo_univ K S)
  rw [hT.closedCurveClass_frameLoop_eq_parallel (hUO j) (γ := Pa) fun θ => rfl]
  have huv := eq_of_simplyConnected (hu.restrictHom (sdiff_subset : S ⊆ O))
    (hv.pull hSo hd hp (mapsTo_univ K S))
  have h1 := DFunLike.congr_fun huv (closedCurveClass γS)
  rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
    singularHomologyMap_closedCurveClass] at h1
  exact h1.trans (hT.apply_parallel (h.isSphereTube j)
    (fun p hp' => h.isLocalDiffeomorphAt _ (h.notMem_circleCores j hp'))
    (fun p hp' => h.preservesAt _ (h.notMem_circleCores j hp')) (h.map_tube j)
    isOpen_univ (fun _ => mem_univ _) hv _ fun θ i => rfl)

end SimplyConnectedFour
