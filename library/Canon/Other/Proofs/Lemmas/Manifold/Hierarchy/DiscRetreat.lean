import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Topology.Homotopy.Lifting

/-!
# Discs retreat into a subset

Discs retreat from a set into a subset when every loop of the subset that bounds a disc in the set
bounds one in the subset; between open sets this is injectivity on fundamental groups.

## Main definitions

* `Canon.Chartwise.DiscsRetreat`

## Main results

* `Canon.Chartwise.DiscsRetreat.trans`, `Canon.Chartwise.DiscsRetreat.of_injective`,
  `Canon.Chartwise.DiscsRetreat.of_retraction`, `Canon.Chartwise.DiscsRetreat.of_pushes`,
  `Canon.Chartwise.DiscsRetreat.of_push`, `Canon.Chartwise.DiscsRetreat.preimage`
* `Canon.Chartwise.HasInjectiveEdge.discsRetreat`
* `Canon.Chartwise.DiscsRetreat.exists_lift_rim`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N]

/-- Every loop of `S` that bounds a disc in `O` bounds a disc in `S`. -/
def DiscsRetreat (O S : Set N) : Prop :=
  ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O →
    MapsTo f (sphere 0 1) S →
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧ MapsTo f' (closedBall 0 1) S ∧
      (sphere 0 1).EqOn f' f

variable {O T S : Set N}

/-- Discs retreat by way of an intermediate set. -/
theorem DiscsRetreat.trans (h₁ : DiscsRetreat O T) (h₂ : DiscsRetreat T S) (hST : S ⊆ T) :
    DiscsRetreat O S := fun f hf hfO hfS => by
  obtain ⟨f₁, hf₁, hf₁T, he₁⟩ := h₁ f hf hfO fun z hz => hST (hfS hz)
  obtain ⟨f₂, hf₂, hf₂S, he₂⟩ := h₂ f₁ hf₁ hf₁T fun z hz => he₁ hz ▸ hfS hz
  exact ⟨f₂, hf₂, hf₂S, he₂.trans he₁⟩

/-- The radial retraction of the plane to the unit disc. -/
def discRetraction (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

theorem continuous_discRetraction : Continuous discRetraction :=
  ((continuous_const.max continuous_norm).inv₀
    fun _ => (lt_max_of_lt_left one_pos).ne').smul continuous_id

theorem discRetraction_mem (z : ℂ) : discRetraction z ∈ closedBall (0 : ℂ) 1 := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [mem_closedBall_zero_iff, discRetraction, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
    inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right _ _

theorem discRetraction_of_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : discRetraction z = z := by
  rw [discRetraction, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul]

/-- The loop round the rim of a disc in `S` is null-homotopic in `S`. -/
theorem nullhomotopic_of_disc {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfS : MapsTo f (closedBall 0 1) S) (γ : C(Circle, S)) (he : ∀ z : Circle, (γ z : N) = f z) :
    γ.Nullhomotopic := by
  let F : C(ℂ, S) := ⟨fun z => ⟨f (discRetraction z), hfS (discRetraction_mem z)⟩,
    (hf.comp_continuous continuous_discRetraction discRetraction_mem).subtype_mk _⟩
  let ι : C(Circle, ℂ) := ⟨(↑), continuous_subtype_val⟩
  have hγ : γ = F.comp ι := ContinuousMap.ext fun z => Subtype.ext ((he z).trans
    (congrArg f (discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)).symm))
  rw [hγ]
  exact ((id_nullhomotopic ℂ).comp_right F).comp_left ι

/-- A null-homotopic loop of `S` bounds a disc in `S`. -/
theorem exists_disc_of_nullhomotopic (γ : C(Circle, S)) (hγ : γ.Nullhomotopic) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) S ∧
      ∀ z : Circle, f z = γ z := by
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hγ
  set L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z, L (discRetraction z) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_closedBall_zero_iff, L.norm_map]
    exact mem_closedBall_zero_iff.1 (discRetraction_mem z)
  refine ⟨fun z => (F ⟨_, hL z⟩ : S), ?_, fun z _ => (F _).2, fun z => ?_⟩
  · exact (continuous_subtype_val.comp (F.continuous.comp
      ((L.continuous.comp continuous_discRetraction).subtype_mk hL))).continuousOn
  · have h1 : discRetraction (z : ℂ) = z :=
      discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
    have h2 := hF z (h1 ▸ hL z)
    simp only [h1]
    exact congrArg Subtype.val h2

/-- Discs retreat when every loop of `S` that is null-homotopic in `O` is so in `S`. -/
theorem DiscsRetreat.of_nullhomotopic
    (h : ∀ (γ : C(Circle, S)) (γ' : C(Circle, O)), (∀ z, (γ z : N) = γ' z) →
      γ'.Nullhomotopic → γ.Nullhomotopic) : DiscsRetreat O S := fun f hf hfO hfS => by
  have hmem : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  have hc : Continuous fun z : Circle => f z := hf.comp_continuous continuous_subtype_val hmem
  let γ : C(Circle, S) :=
    ⟨fun z => ⟨f z, hfS (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))⟩, hc.subtype_mk _⟩
  let γ' : C(Circle, O) := ⟨fun z => ⟨f z, hfO (hmem z)⟩, hc.subtype_mk _⟩
  obtain ⟨f', hf', hf'S, he⟩ := exists_disc_of_nullhomotopic γ
    (h γ γ' (fun z => rfl) (nullhomotopic_of_disc hf hfO γ' fun z => rfl))
  exact ⟨f', hf', hf'S, fun z hz => he ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩⟩

/-- What discs retreating means for loops. -/
theorem DiscsRetreat.nullhomotopic (hr : DiscsRetreat O S) (γ : C(Circle, S)) (γ' : C(Circle, O))
    (he : ∀ z, (γ z : N) = γ' z) (hnull : γ'.Nullhomotopic) : γ.Nullhomotopic := by
  obtain ⟨f, hf, hfO, hfe⟩ := exists_disc_of_nullhomotopic γ' hnull
  obtain ⟨f', hf', hf'S, he'⟩ := hr f hf hfO fun z hz => by
    rw [show f z = γ ⟨z, mem_sphere_zero_iff_norm.2 (by simpa using hz)⟩ from
      (hfe ⟨z, _⟩).trans (he _).symm]
    exact Subtype.coe_prop _
  exact nullhomotopic_of_disc hf' hf'S γ fun z => by
    rw [he' (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)), hfe, he]

/-- Discs retreat when the inclusion is injective on fundamental groups. -/
theorem DiscsRetreat.of_injective (ι : C(S, O)) (hι : ∀ x, (ι x : N) = x)
    (h : ∀ x, Injective (FundamentalGroup.map ι x)) : DiscsRetreat O S :=
  .of_nullhomotopic fun γ γ' he hnull => nullhomotopic_of_injective ι γ (h _) <| by
    rwa [show ι.comp γ = γ' from ContinuousMap.ext fun z => Subtype.ext ((hι _).trans (he z))]

/-- Discs retreat along a retraction. -/
theorem DiscsRetreat.of_retraction (ρ : C(O, S)) (hρ : ∀ a : O, (a : N) ∈ S → (ρ a : N) = a) :
    DiscsRetreat O S := fun f hf hfO hfS =>
  ⟨fun z => ρ ⟨f (discRetraction z), hfO (discRetraction_mem z)⟩,
    (continuous_subtype_val.comp (ρ.continuous.comp ((hf.comp_continuous
      continuous_discRetraction discRetraction_mem).subtype_mk _))).continuousOn,
    fun z _ => (ρ _).2, fun z hz => by
      refine (hρ _ ?_).trans ?_
      · simpa [discRetraction_of_mem (sphere_subset_closedBall hz)] using hfS hz
      · show f (discRetraction z) = f z
        rw [discRetraction_of_mem (sphere_subset_closedBall hz)]⟩

/-- Discs retreat from a set into a closed side if they retreat between their open parts, into
which both can be pushed within themselves. -/
theorem DiscsRetreat.of_pushes {V U : Set N} (hr : DiscsRetreat V U) (hSV : S ⊆ V) (hUS : U ⊆ S)
    (P : C(I × O, O)) (hP₀ : ∀ x, P (0, x) = x) (hP₁ : ∀ x, (P (1, x) : N) ∈ V)
    (hPV : ∀ t, ∀ x : O, (x : N) ∈ V → (P (t, x) : N) ∈ V)
    (Q : C(I × S, S)) (hQ₀ : ∀ x, Q (0, x) = x) (hQ₁ : ∀ x, (Q (1, x) : N) ∈ U) :
    DiscsRetreat O S := by
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  -- the loop in `V`, its pushed copy and their copies in `U`
  let γV : C(Circle, V) := ⟨fun z => ⟨γ z, hSV (γ z).2⟩, by fun_prop⟩
  let γP : C(Circle, V) := ⟨fun z => ⟨P (1, γ' z), hP₁ _⟩, by fun_prop⟩
  let pushP : C(O, V) := ⟨fun x => ⟨P (1, x), hP₁ x⟩, by fun_prop⟩
  have hγP : γP.Nullhomotopic := hnull.comp_right pushP
  have hγV : γV.Homotopic γP := ⟨{
    toFun := fun q => ⟨P (q.1, γ' q.2), hPV _ _ (he q.2 ▸ hSV (γ q.2).2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [γV, hP₀, he])
    map_one_left := fun z => rfl }⟩
  let γU : C(Circle, U) := ⟨fun z => ⟨Q (1, γ z), hQ₁ _⟩, by fun_prop⟩
  let γQ : C(Circle, V) := ⟨fun z => ⟨Q (1, γ z), hSV (Q (1, γ z)).2⟩, by fun_prop⟩
  have hγVQ : γV.Homotopic γQ := ⟨{
    toFun := fun q => ⟨Q (q.1, γ q.2), hSV (Q _).2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [γV, hQ₀])
    map_one_left := fun z => rfl }⟩
  have hQnull : γQ.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hγP
    exact ⟨y, hγVQ.symm.trans (hγV.trans hy)⟩
  obtain ⟨f, hf, hfU, hfe⟩ :=
    exists_disc_of_nullhomotopic γU (hr.nullhomotopic γU γQ (fun z => rfl) hQnull)
  -- back into the side along the push
  let γS : C(Circle, S) := ⟨fun z => Q (1, γ z), by fun_prop⟩
  have hγS : γ.Homotopic γS := ⟨{
    toFun := fun q => Q (q.1, γ q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => hQ₀ _
    map_one_left := fun z => rfl }⟩
  obtain ⟨y, hy⟩ := nullhomotopic_of_disc hf (hfU.mono_right hUS) γS fun z => (hfe z).symm
  exact ⟨y, hγS.trans hy⟩

/-- Discs retreat into a subset when they retreat into a part of it into which it can be pushed
within itself. -/
theorem DiscsRetreat.of_push {U : Set N} (hr : DiscsRetreat O U) (hSO : S ⊆ O) (hUS : U ⊆ S)
    (Q : C(I × S, S)) (hQ₀ : ∀ x, Q (0, x) = x) (hQ₁ : ∀ x, (Q (1, x) : N) ∈ U) :
    DiscsRetreat O S := by
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  let γU : C(Circle, U) := ⟨fun z => ⟨Q (1, γ z), hQ₁ _⟩, by fun_prop⟩
  let γQ : C(Circle, O) := ⟨fun z => ⟨Q (1, γ z), hSO (Q (1, γ z)).2⟩, by fun_prop⟩
  have hγQ : γ'.Homotopic γQ := ⟨{
    toFun := fun q => ⟨Q (q.1, γ q.2), hSO (Q _).2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [hQ₀, he])
    map_one_left := fun z => rfl }⟩
  obtain ⟨y, hy⟩ := hnull
  obtain ⟨f, hf, hfU, hfe⟩ := exists_disc_of_nullhomotopic γU
    (hr.nullhomotopic γU γQ (fun z => rfl) ⟨y, hγQ.symm.trans hy⟩)
  let γS : C(Circle, S) := ⟨fun z => Q (1, γ z), by fun_prop⟩
  have hγS : γ.Homotopic γS := ⟨{
    toFun := fun q => Q (q.1, γ q.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z => hQ₀ _
    map_one_left := fun z => rfl }⟩
  obtain ⟨w, hw⟩ := nullhomotopic_of_disc hf (hfU.mono_right hUS) γS fun z => (hfe z).symm
  exact ⟨w, hγS.trans hw⟩

/-- Discs retreat between preimages under a homeomorphism. -/
theorem DiscsRetreat.preimage {M : Type*} [TopologicalSpace M] (hr : DiscsRetreat O S)
    (G : M ≃ₜ N) : DiscsRetreat (G ⁻¹' O) (G ⁻¹' S) := fun f hf hfO hfS => by
  obtain ⟨f', hf', hf'S, he⟩ := hr (G ∘ f) (G.continuous.comp_continuousOn hf) hfO hfS
  exact ⟨G.symm ∘ f', G.symm.continuous.comp_continuousOn hf',
    fun z hz => by simpa using hf'S hz, fun z hz => by simp [he hz]⟩

/-- Discs retreat from a side with injective edge into the edge. -/
theorem HasInjectiveEdge.discsRetreat {h : N → ℝ} (hh : HasInjectiveEdge h) :
    DiscsRetreat {x | 0 ≤ h x} {x | h x = 0} := by
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  obtain ⟨f, hf, hfh, hfe⟩ := exists_disc_of_nullhomotopic γ' hnull
  set L := Complex.orthonormalBasisOneI.repr
  have hc : MapsTo L.symm (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (closedBall (0 : ℂ) 1) :=
    fun p hp => mem_closedBall_zero_iff.2 (by
      rw [L.symm.norm_map]
      exact mem_closedBall_zero_iff.1 hp)
  let r : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun p => ⟨L.symm p, mem_sphere_zero_iff_norm.2 (by
      rw [L.symm.norm_map]
      exact mem_sphere_zero_iff_norm.1 p.2)⟩, by fun_prop⟩
  let s : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => ⟨L z, mem_sphere_zero_iff_norm.2 (by rw [L.norm_map, Circle.norm_coe])⟩, by fun_prop⟩
  have hnull' := hh (f ∘ L.symm) (γ.comp r) (hf.comp L.symm.continuous.continuousOn hc)
    (fun p hp => hfh (hc hp)) fun p => by
      show (γ (r p) : N) = f (r p)
      rw [hfe, he]
  rw [show γ = (γ.comp r).comp s from ContinuousMap.ext fun z =>
    congrArg γ (Subtype.ext (L.symm_apply_apply (z : ℂ)).symm)]
  exact hnull'.comp_left s

/-- A map to the circle has a lift along the rim of a disc in `O` with rim in `S`. -/
theorem DiscsRetreat.exists_lift_rim (hr : DiscsRetreat O S) {g : N → Circle}
    (hg : ContinuousOn g S) {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfO : MapsTo f (closedBall 0 1) O) (hfS : MapsTo f (sphere 0 1) S) :
    ∃ θ : ℂ → ℝ, ContinuousOn θ (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, Circle.exp (θ z) = g (f z) := by
  obtain ⟨f', hf', hf'S, he⟩ := hr f hf hfO hfS
  let G : C(ℂ, Circle) := ⟨fun z => g (f' (discRetraction z)), hg.comp_continuous
    (hf'.comp_continuous continuous_discRetraction discRetraction_mem)
    fun z => hf'S (discRetraction_mem z)⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (G 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 t ht
  refine ⟨θ, θ.continuous.continuousOn, fun z hz => ?_⟩
  rw [← he hz]
  exact (congrFun hθ z).trans
    (congrArg (g ∘ f') (discRetraction_of_mem (sphere_subset_closedBall hz)))

end Canon.Chartwise

end
