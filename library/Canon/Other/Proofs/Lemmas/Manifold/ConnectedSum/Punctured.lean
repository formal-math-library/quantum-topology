import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets
import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Equiv

/-!
# First homology without a point

A punctured ball in dimension at least three is simply connected. So removing a point from a
manifold of that dimension keeps the fundamental group, so vanishing first homology stays, as it
does on uniting two such spaces along a path connected piece.
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial projection of a punctured ball to the unit sphere. -/
def ballToSphere (r : ℝ) : C(↥(ball (0 : E) r \ {0}), ↥(sphere (0 : E) 1)) where
  toFun v := ⟨‖(v : E)‖⁻¹ • (v : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2.2)]⟩
  continuous_toFun := continuous_induced_rng.2
    (((continuous_norm.comp continuous_subtype_val).inv₀ fun v => norm_ne_zero_iff.2 v.2.2).smul
      continuous_subtype_val)

/-- The sphere of half the radius in a punctured ball. -/
def sphereToBall {r : ℝ} (hr : 0 < r) : C(↥(sphere (0 : E) 1), ↥(ball (0 : E) r \ {0})) where
  toFun u := ⟨(r / 2) • (u : E), by
    have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    refine ⟨?_, smul_ne_zero (by positivity) (ne_of_mem_sphere u.2 one_ne_zero)⟩
    rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_subtype_val.const_smul (r / 2))

/-- Projecting the half-radius sphere back gives the identity. -/
theorem ballToSphere_comp_sphereToBall {r : ℝ} (hr : 0 < r) :
    (ballToSphere (E := E) r).comp (sphereToBall hr) = ContinuousMap.id _ := by
  ext u : 2
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  show ‖(r / 2) • (u : E)‖⁻¹ • (r / 2) • (u : E) = u
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- A punctured ball is homotopy equivalent to the sphere. -/
def puncturedBallHomotopyEquiv {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv ↥(ball (0 : E) r \ {0}) ↥(sphere (0 : E) 1) where
  toFun := ballToSphere r
  invFun := sphereToBall hr
  left_inv := ⟨{
    toFun := fun p => ⟨((1 - (p.1 : ℝ)) * (r / 2 / ‖(p.2 : E)‖) + p.1) • (p.2 : E), by
      have h0 : 0 < ‖(p.2 : E)‖ := norm_pos_iff.2 p.2.2.2
      have hlt : ‖(p.2 : E)‖ < r := mem_ball_zero_iff.1 p.2.2.1
      have hs := p.1.2.1
      have hs' := p.1.2.2
      have hc : 0 < (1 - (p.1 : ℝ)) * (r / 2 / ‖(p.2 : E)‖) + p.1 := by
        rcases hs'.lt_or_eq with h | h
        · have : 0 < (1 - (p.1 : ℝ)) * (r / 2 / ‖(p.2 : E)‖) :=
            mul_pos (by linarith) (by positivity)
          linarith
        · rw [h]; norm_num
      refine ⟨?_, smul_ne_zero hc.ne' p.2.2.2⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le, add_mul, mul_assoc,
        div_mul_cancel₀ _ h0.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlt.le hs]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.smul (Continuous.add (Continuous.mul ?_ ?_) ?_) ?_) _
      · fun_prop
      · exact continuous_const.div (continuous_norm.comp
          (continuous_subtype_val.comp continuous_snd)) fun p => norm_ne_zero_iff.2 p.2.2.2
      · fun_prop
      · fun_prop
    map_zero_left := fun v => Subtype.ext (by
      show ((1 - (0 : ℝ)) * (r / 2 / ‖(v : E)‖) + 0) • (v : E) = (r / 2) • ‖(v : E)‖⁻¹ • (v : E)
      rw [sub_zero, one_mul, add_zero, smul_smul, div_eq_mul_inv (r / 2)])
    map_one_left := fun v => Subtype.ext (by
      show ((1 - (1 : ℝ)) * (r / 2 / ‖(v : E)‖) + 1) • (v : E) = v
      rw [sub_self, zero_mul, zero_add, one_smul]) }⟩
  right_inv := by rw [ballToSphere_comp_sphereToBall hr]

/-- A punctured ball of dimension at least three is simply connected. -/
theorem isSimplyConnected_ball_diff_zero [FiniteDimensional ℝ E] (hE : 2 < Module.finrank ℝ E)
    {r : ℝ} (hr : 0 < r) : IsSimplyConnected (ball (0 : E) r \ {0}) :=
  have : SimplyConnectedSpace ↥(sphere (0 : E) 1) := simplyConnectedSpace_sphere hE
  (puncturedBallHomotopyEquiv hr).simplyConnectedSpace

end Ball

section Homology

variable {X : Type*} [TopologicalSpace X]

/-- Trivial first homology means that every based loop is a product of commutators. -/
theorem subsingleton_firstHomology_iff {x : X} :
    Subsingleton (AbelianizedFundamentalGroup X x) ↔
      ∀ g : FundamentalGroup X x, g ∈ commutator (FundamentalGroup X x) := by
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · rw [← Abelianization.ker_of]
    exact congrArg Additive.toMul (Subsingleton.elim (Additive.ofMul (Abelianization.of g))
      (0 : AbelianizedFundamentalGroup X x))
  · refine ⟨fun a b => Additive.toMul.injective ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective b.toMul
    rw [← hg, ← hg']
    have hg : Abelianization.of g = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of]; exact h g
    have hg' : Abelianization.of g' = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of]; exact h g'
    exact hg.trans hg'.symm

/-- In a path connected space the first homology at one base point decides it at all. -/
theorem subsingleton_firstHomology_of_pathConnected [PathConnectedSpace X] {x : X}
    (h : Subsingleton (AbelianizedFundamentalGroup X x))
      (y : X) : Subsingleton (AbelianizedFundamentalGroup X y) := by
  have e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x)
  exact (MulEquiv.toAdditive (e.abelianizationCongr)).toEquiv.subsingleton

/-- Removing a point with a punctured-ball neighbourhood keeps the fundamental group. -/
theorem bijective_map_compl_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 < Module.finrank ℝ E)
    [PathConnectedSpace X] {i : E → X} (hi : IsOpenEmbedding i) {U : Set X} (hU : IsOpen U)
    (hUi : U = {i 0}ᶜ) [PathConnectedSpace U]
    (hnhds : ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsSimplyConnected W)
    [LocallyPathConnectedSpace X] (x : U) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x) := by
  obtain ⟨e, he⟩ : (ball (0 : E) 1 \ {0}).Nonempty :=
    (isSimplyConnected_ball_diff_zero hE one_pos).nonempty
  have hiU : ∀ v, i v ∈ U ↔ v ≠ 0 := fun v => by simp [hUi, hi.injective.eq_iff]
  have hUB : ∀ r : ℝ, U ∩ i '' ball 0 r = i '' (ball 0 r \ {0}) := fun r => by
    ext y
    constructor
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hiU v).1 hy⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
      exact ⟨(hiU v).2 hv0, v, hv, rfl⟩
  let x₀ : U := ⟨i e, (hiU e).2 he.2⟩
  let j : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  suffices h : Function.Bijective (FundamentalGroup.map j x₀) by
    let p := PathConnectedSpace.somePath x₀ x
    have hc : FundamentalGroup.map j x =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map j.continuous) ∘
          FundamentalGroup.map j x₀ ∘ (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm :=
      funext fun g => by
        simp only [Function.comp_apply]
        rw [← map_equivOfPath, MulEquiv.apply_symm_apply]
    rw [hc]
    exact (MulEquiv.bijective _).comp (h.comp (MulEquiv.bijective _))
  have hsurj : Function.Surjective (FundamentalGroup.map j x₀) := fun g => by
    refine mem_subgroup_of_two_open (A := U) (B := i '' ball 0 1) hU (hi.isOpenMap _ isOpen_ball)
      (fun y => ?_) (isPathConnected_iff_pathConnectedSpace.2 ‹_›)
      (((convex_ball (0 : E) 1).isPathConnected ⟨0, mem_ball_self one_pos⟩).image hi.continuous)
      (hUB 1 ▸ (isSimplyConnected_ball_diff_zero hE one_pos).isPathConnected.image hi.continuous)
      (x₀ := (x₀ : X)) ⟨x₀.2, e, he.1, rfl⟩ (FundamentalGroup.map j x₀).range (fun p hp => ?_) g
    · by_cases hy : y ∈ U
      · exact .inl hy
      · refine .inr ⟨0, mem_ball_self one_pos, ?_⟩
        simp only [hUi, mem_compl_iff, mem_singleton_iff, not_not] at hy
        exact hy.symm
    rcases hp with hp | hp
    · exact ⟨FundamentalGroup.fromPath (mk
        { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
          source' := Subtype.ext p.source
          target' := Subtype.ext p.target }), rfl⟩
    · have hball : IsSimplyConnected (i '' ball 0 1) :=
        hi.isEmbedding.isSimplyConnected_image.2
          (have := (convex_ball (0 : E) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
           SimplyConnectedSpace.ofContractible _)
      exact ⟨1, (map_one _).trans (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
        (hball.path_homotopic (q := Path.refl _) hp (by simpa [Path.refl_range] using
          (⟨e, he.1, rfl⟩ : (x₀ : X) ∈ i '' ball 0 1))).symm))⟩
  have hbasis : ∀ p ∉ U, ∀ V ∈ 𝓝 p, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((↑) ⁻¹' W : Set U) := fun p hp V hV => by
    have hp' : p = i 0 := by simpa [hUi] using hp
    subst hp'
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hi.continuous.continuousAt.preimage_mem_nhds hV)
    refine ⟨i '' ball 0 r, hi.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hr, rfl⟩,
      image_subset_iff.2 hrV, ?_⟩
    rw [IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_comm, hUB]
    exact (isSimplyConnected_ball_diff_zero hE hr).isPathConnected.image hi.continuous
  have hkill : ∀ p : X, ∃ V ∈ 𝓝 p, ∀ (a : U) (c : Path x₀ a) (l : Path a a),
      (∀ t, (l t : X) ∈ V) → MonoidHom.id (FundamentalGroup U x₀)
          (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) = 1 := fun p => by
    suffices ∃ V ∈ 𝓝 p, ∃ W ⊆ U, V ∩ U ⊆ W ∧ IsSimplyConnected W by
      obtain ⟨V, hV, W, hWU, hVW, hW⟩ := this
      refine ⟨V, hV, fun a c l hl => ?_⟩
      have hW' : IsSimplyConnected (Subtype.val ⁻¹' W : Set U) := by
        refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
        rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hWU]
      have hla : (a : X) ∈ W := hVW ⟨by simpa using hl 0, a.2⟩
      have h1 : mk l = mk (Path.refl a) := Path.Homotopic.Quotient.eq.2 (hW'.path_homotopic
        (range_subset_iff.2 fun t => hVW ⟨hl t, (l t).2⟩)
        (by simpa [Path.refl_range] using hla))
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h1,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
      exact map_one _
    by_cases hp : p ∈ U
    · obtain ⟨W, hWU, hW, hpW, hsc⟩ := hnhds p hp
      exact ⟨W, hW.mem_nhds hpW, W, hWU, inter_subset_left, hsc⟩
    · have hp' : p = i 0 := by simpa [hUi] using hp
      refine ⟨i '' ball 0 1, (hi.isOpenMap _ isOpen_ball).mem_nhds
        ⟨0, mem_ball_self one_pos, hp'.symm⟩, i '' (ball 0 1 \ {0}), ?_, ?_,
        hi.isEmbedding.isSimplyConnected_image.2 (isSimplyConnected_ball_diff_zero hE one_pos)⟩
      · rw [← hUB]; exact inter_subset_left
      · rw [← hUB, inter_comm]
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending (MonoidHom.id (FundamentalGroup U x₀)) hU hbasis hkill
  refine ⟨(injective_iff_map_eq_one _).2 fun γ hγ => ?_, hsurj⟩
  have h := congrArg (fun f : Equiv.Perm _ => f 1) (hΨ γ)
  rw [hγ, map_one Ψ] at h
  refine inv_eq_one.1 ?_
  simpa using h.symm

/-- Removing a point with a punctured-ball neighbourhood keeps the first homology trivial. -/
theorem subsingleton_firstHomology_compl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 < Module.finrank ℝ E)
    [PathConnectedSpace X] {i : E → X} (hi : IsOpenEmbedding i) {U : Set X} (hU : IsOpen U)
    (hUi : U = {i 0}ᶜ) [PathConnectedSpace U]
    (hnhds : ∀ x ∈ U, ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsSimplyConnected W)
    [LocallyPathConnectedSpace X] (hX : ∀ x, Subsingleton (AbelianizedFundamentalGroup X x))
      (x : U) :
    Subsingleton (AbelianizedFundamentalGroup U x) :=
  have := hX x
  (MulEquiv.toAdditive (MulEquiv.ofBijective _
    (bijective_map_compl_singleton hE hi hU hUi hnhds x)).abelianizationCongr).toEquiv.subsingleton

/-- Two open sets with trivial first homology meeting in a path connected set have a union with
trivial first homology. -/
theorem subsingleton_firstHomology_of_cover [PathConnectedSpace X] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hcov : ∀ x, x ∈ A ∨ x ∈ B) (hAc : IsPathConnected A)
    (hBc : IsPathConnected B) (hAB : IsPathConnected (A ∩ B))
    (hA1 : ∀ a : A, Subsingleton (AbelianizedFundamentalGroup A a))
    (hB1 : ∀ b : B, Subsingleton (AbelianizedFundamentalGroup B b)) (x : X) :
    Subsingleton (AbelianizedFundamentalGroup X x) := by
  obtain ⟨x₀, hx₀⟩ := hAB.nonempty
  refine subsingleton_firstHomology_of_pathConnected (x := x₀)
    (subsingleton_firstHomology_iff.2 fun γ => ?_) x
  refine mem_subgroup_of_two_open hA hB hcov hAc hBc hAB hx₀ _ (fun p hp => ?_) γ
  have key : ∀ (S : Set X) (h : x₀ ∈ S), (∀ s : S, Subsingleton (AbelianizedFundamentalGroup S s)) →
      range p ⊆ S → FundamentalGroup.fromPath (mk p) ∈ commutator (FundamentalGroup X x₀) := by
    intro S h hS hpS
    let g : FundamentalGroup S ⟨x₀, h⟩ := FundamentalGroup.fromPath (mk
      { toFun := fun t => ⟨p t, hpS ⟨t, rfl⟩⟩
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target })
    have hg := Subgroup.mem_map_of_mem
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) ⟨x₀, h⟩)
      (subsingleton_firstHomology_iff.1 (hS ⟨x₀, h⟩) g)
    rw [commutator_def, Subgroup.map_commutator] at hg
    exact Subgroup.commutator_mono le_top le_top hg
  exact hp.elim (key A hx₀.1 hA1) (key B hx₀.2 hB1)

/-- An embedded space with trivial first homology has an image with trivial first homology. -/
theorem subsingleton_firstHomology_range {A : Type*} [TopologicalSpace A] {f : A → X}
    (hf : IsEmbedding f) (h : ∀ a : A, Subsingleton (AbelianizedFundamentalGroup A a))
      (b : range f) :
    Subsingleton (AbelianizedFundamentalGroup (range f) b) := by
  obtain ⟨a, rfl⟩ := hf.toHomeomorph.surjective b
  refine subsingleton_firstHomology_iff.2 fun g => ?_
  let e : C(A, range f) := ⟨hf.toHomeomorph, hf.toHomeomorph.continuous⟩
  induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
  let q : Path a a :=
    { toFun := fun t => hf.toHomeomorph.symm (p t)
      source' := by simp
      target' := by simp }
  have hg : FundamentalGroup.map e a (FundamentalGroup.fromPath (mk q)) =
      FundamentalGroup.fromPath (mk p) :=
    congrArg mk (Path.ext (funext fun t => hf.toHomeomorph.apply_symm_apply (p t)))
  have hm := Subgroup.mem_map_of_mem (FundamentalGroup.map e a)
    (subsingleton_firstHomology_iff.1 (h a) (FundamentalGroup.fromPath (mk q)))
  rw [hg, commutator_def, Subgroup.map_commutator] at hm
  exact Subgroup.commutator_mono le_top le_top hm

end Homology

end Canon
