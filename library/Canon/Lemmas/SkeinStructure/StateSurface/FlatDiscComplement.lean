/-
Complements of flat closed discs.
-/
import Canon.Lemmas.Covering.Separation
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complements of flat closed discs

Removing a flat closed disc from a simply connected space in which it has a Euclidean chart
leaves a simply connected space.

## Main results

* `SkeinStructure.simplyConnectedSpace_compl_of_convex`
* `SkeinStructure.simplyConnectedSpace_compl_flatDisc`
-/

open Set Topology Metric Module

namespace SkeinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The complement of a point of a space of dimension three is simply connected. -/
theorem simplyConnectedSpace_compl_zero (hE : finrank ℝ E = 3) :
    SimplyConnectedSpace ↥({0}ᶜ : Set E) := by
  have hs : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ)) :=
    SimplyConnectedSpace.prod
  have : SimplyConnectedSpace ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (homeomorphUnitSphereProd _).toHomotopyEquiv.simplyConnectedSpace
  let f : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let g : ↥({0}ᶜ : Set E) ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    f.toHomeomorph.subtype fun x => by simp
  exact g.toHomotopyEquiv.simplyConnectedSpace

/-- The complement of a bounded convex set containing the origin is simply connected in a space
of dimension three. -/
theorem simplyConnectedSpace_compl_of_convex (hE : finrank ℝ E = 3) {K : Set E}
    (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) (hb : Bornology.IsBounded K) :
    SimplyConnectedSpace ↥Kᶜ := by
  obtain ⟨R, hR, hsub⟩ := hb.exists_pos_norm_le
  have hne : ∀ {x : E}, x ∉ K → x ≠ 0 := fun hx h => hx (h ▸ h0)
  have hout : ∀ {x : E} (c : ℝ), 1 ≤ c → x ∉ K → c • x ∉ K := fun {x} c hc hx h => by
    have := hK.smul_mem_of_zero_mem h0 h (t := c⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hc⟩
    rw [inv_smul_smul₀ (by positivity)] at this
    exact hx this
  let s : E → ℝ := fun x => 1 + (R + 1) / ‖x‖
  have hs1 : ∀ {x : E}, 1 ≤ s x := le_add_of_nonneg_right (by positivity)
  have hfar : ∀ {x : E}, x ≠ 0 → s x • x ∉ K := fun {x} hx h => by
    have h1 := hsub _ h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_pos.trans_le hs1), add_mul, one_mul,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)] at h1
    linarith [norm_nonneg x]
  have hsc : Continuous fun x : ↥({0}ᶜ : Set E) => s x := by
    refine continuous_const.add (continuous_const.div (by fun_prop) fun x => ?_)
    exact norm_ne_zero_iff.2 x.2
  let i : C(↥Kᶜ, ↥({0}ᶜ : Set E)) :=
    ⟨fun x => ⟨x.1, hne x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let j : C(↥({0}ᶜ : Set E), ↥Kᶜ) :=
    ⟨fun x => ⟨s x.1 • x.1, hfar x.2⟩, (hsc.smul continuous_subtype_val).subtype_mk _⟩
  have := simplyConnectedSpace_compl_zero hE
  let t : unitInterval → E → ℝ := fun u x => (1 - (u : ℝ)) * s x + u
  have ht : ∀ u x, 1 ≤ t u x := fun u x => by
    have := mul_le_mul_of_nonneg_left (hs1 (x := x)) (sub_nonneg.2 u.2.2)
    simp only [t]; linarith [u.2.1]
  refine ContinuousMap.HomotopyEquiv.simplyConnectedSpace (Y := ↥({0}ᶜ : Set E))
    ⟨i, j, ⟨⟨⟨fun p => ⟨t p.1 p.2.1 • p.2.1, hout _ (ht _ _) p.2.2⟩, ?_⟩, ?_, ?_⟩⟩,
      ⟨⟨⟨fun p => ⟨t p.1 p.2.1 • p.2.1, fun h => p.2.2 ?_⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · have h := hsc.comp (i.continuous.comp continuous_snd (X := unitInterval × ↥Kᶜ))
    exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul h).add
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · exact fun x => Subtype.ext (by simp [t, i, j])
  · exact fun x => Subtype.ext (by simp [t])
  · exact (smul_eq_zero.1 h).resolve_left (zero_lt_one.trans_le (ht p.1 p.2.1)).ne'
  · exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hsc.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  · exact fun x => Subtype.ext (by simp [t, i, j])
  · exact fun x => Subtype.ext (by simp [t])

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X]

/-- A flat closed disc does not disconnect, and leaves a simply connected complement. -/
theorem simplyConnectedSpace_compl_flatDisc {e : ℂ × ℝ → X} (he : IsOpenEmbedding e) :
    SimplyConnectedSpace ↥(e '' (closedBall (0 : ℂ) 1 ×ˢ {0}))ᶜ := by
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {0} with hKdef
  have hKc : IsCompact K := (isCompact_closedBall 0 1).prod isCompact_singleton
  have hcl : IsClosed (e '' K) := (hKc.image he.continuous).isClosed
  have hdim : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hsc : SimplyConnectedSpace ↥Kᶜ := simplyConnectedSpace_compl_of_convex hdim
    ((convex_closedBall 0 1).prod (convex_singleton 0)) ⟨mem_closedBall_self zero_le_one, rfl⟩
    hKc.isBounded
  -- the punctured chart
  let g : C(↥Kᶜ, ↥(e '' K)ᶜ) := ⟨fun x => ⟨e x.1, fun h => x.2
    ((he.injective.mem_set_image).1 h)⟩, (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hrange : range (fun x => (g x).1) = range e \ e '' K := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, rfl⟩, (g x).2⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨⟨x, fun h => hx ⟨x, h, rfl⟩⟩, rfl⟩
  refine Separation.simplyConnectedSpace_of_union hcl.isOpen_compl he.isOpen_range
    (eq_univ_of_forall fun x => (em (x ∈ e '' K)).elim
      (fun h => .inr (image_subset_range _ _ h)) .inl) ?_ fun x p hp => ?_
  · have hBA : IsPathConnected (range e \ e '' K) := by
      rw [← hrange]
      exact isPathConnected_range (continuous_subtype_val.comp g.continuous)
    obtain ⟨b, hb⟩ := hBA.nonempty
    refine ⟨b, hb.2, fun {y} hy => ?_⟩
    by_contra hno
    set P := pathComponentIn (e '' K)ᶜ y
    have hPA : P ⊆ (e '' K)ᶜ := pathComponentIn_subset
    have hdisj : ∀ z ∈ P, z ∉ range e := fun z hz hze => hno
      (((hBA.joinedIn b hb z ⟨hze, hPA hz⟩).mono fun w hw => hw.2).trans (JoinedIn.symm hz))
    have hPo : IsOpen P := hcl.isOpen_compl.pathComponentIn y
    have hPc : IsClosed P := by
      refine isClosed_of_closure_subset fun z hz => ?_
      have hzA : z ∈ (e '' K)ᶜ := fun hzK => by
        obtain ⟨w, hw, hwP⟩ := mem_closure_iff.1 hz _ he.isOpen_range (image_subset_range _ _ hzK)
        exact hdisj w hwP hw
      obtain ⟨w, hw, hwP⟩ := mem_closure_iff.1 hz _
        (hcl.isOpen_compl.pathComponentIn z) (mem_pathComponentIn_self hzA)
      exact JoinedIn.trans hwP (JoinedIn.symm hw)
    have hu := isClopen_iff.1 ⟨hPc, hPo⟩
    rcases hu with h | h
    · exact (h ▸ mem_pathComponentIn_self hy : y ∈ (∅ : Set X))
    · exact hdisj b (h ▸ mem_univ b) hb.1
  · choose f hf using fun t => (show (p t).1 ∈ range (fun z => (g z).1) from
      hrange ▸ ⟨hp t, (p t).2⟩)
    have hfc : Continuous f := by
      refine (he.isEmbedding.comp IsEmbedding.subtypeVal).isInducing.continuous_iff.2 ?_
      exact (continuous_subtype_val.comp p.continuous).congr fun t => (hf t).symm
    have hf1 : f 1 = f 0 := (he.isEmbedding.comp IsEmbedding.subtypeVal).injective <| by
      exact (hf 1).trans ((congrArg Subtype.val (p.target.trans p.source.symm)).trans (hf 0).symm)
    let q : Path (f 0) (f 0) := ⟨⟨f, hfc⟩, rfl, hf1⟩
    have hg0 : x = g (f 0) := Subtype.ext ((congrArg Subtype.val p.source).symm.trans (hf 0).symm)
    have hq : p = (q.map g.continuous).cast hg0 hg0 := Path.ext (funext fun t =>
      Subtype.ext (hf t).symm)
    subst hg0
    rw [hq, Path.cast_rfl_rfl]
    exact (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map g

end SkeinStructure
