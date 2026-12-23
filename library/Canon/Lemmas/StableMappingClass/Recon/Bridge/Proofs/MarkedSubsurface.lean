/-
A surface with several boundary circles inside the model surface with one.
-/
import Canon.Lemmas.StableMappingClass.Closing.Proofs.DiscComplement
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.ModelSurface
import Canon.Lemmas.StableMappingClass.Recon.Structures.DiscModel

/-!
# A surface with several circles inside the model surface

For `n ≥ 1` the capped model surface of genus `g` contains, away from its boundary, a surface of
genus `g` with `n` boundary circles, capped in the same closed surface by `n` discs: the first is
an enlargement of the disc of the model, the others are small discs away from it.

## Main results

* `StableMappingClass.Recon.exists_markedSubsurface`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- The plane shrunk into the disc of radius three, the open unit disc covering the closed one. -/
theorem exists_shrink_covering_unitDisc :
    ∃ q : Plane → Plane, ContDiff ℝ ∞ q ∧ Injective q ∧
      (∀ z, Bijective (fderiv ℝ q z)) ∧ (∀ z, ‖q z‖ < 3) ∧ closedBall 0 1 ⊆ q '' ball 0 1 := by
  have h3 : Injective fun z : Plane => (3 : ℝ) • z := smul_right_injective Plane three_ne_zero
  refine ⟨fun z => discSquash 3 ((3 : ℝ) • z),
    (contDiff_discSquash 3).comp (contDiff_const_smul _),
    (injective_discSquash three_pos).comp h3, fun z => ?_,
    fun z => norm_discSquash_lt three_pos _, fun w hw => ?_⟩
  · have hd : HasFDerivAt (fun z : Plane => discSquash 3 ((3 : ℝ) • z))
        ((fderiv ℝ (discSquash 3) ((3 : ℝ) • z)).comp ((3 : ℝ) • ContinuousLinearMap.id ℝ Plane))
        z :=
      ((contDiff_discSquash 3).differentiable (by simp) _).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul (3 : ℝ))
    rw [hd.fderiv]
    have hi := (injective_fderiv_discSquash three_pos ((3 : ℝ) • z)).comp h3
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (((fderiv ℝ (discSquash 3)
      ((3 : ℝ) • z)).comp ((3 : ℝ) • ContinuousLinearMap.id ℝ Plane) : Plane →L[ℝ] Plane) :
        Plane →ₗ[ℝ] Plane))).1 hi⟩
  · set v : Plane := (3 : ℝ)⁻¹ • w with hv
    have hw1 := mem_closedBall_zero_iff.1 hw
    have hv1 : ‖v‖ ≤ 1 / 3 := by
      rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    refine ⟨OpenPartialHomeomorph.univUnitBall.symm v, mem_ball_zero_iff.2 ?_, ?_⟩
    · show ‖(√(1 - ‖v‖ ^ 2))⁻¹ • v‖ < 1
      have h0 : (1 : ℝ) / 2 ≤ √(1 - ‖v‖ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg v])]
        nlinarith [norm_nonneg v]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div,
        div_lt_one (by linarith)]
      linarith
    · show discSquash 3 _ = w
      rw [discSquash, inv_smul_smul₀ (three_ne_zero (α := ℝ)),
        OpenPartialHomeomorph.univUnitBall.right_inv
          (show v ∈ ball (0 : Plane) 1 from mem_ball_zero_iff.2 (hv1.trans_lt (by norm_num))),
        hv, smul_inv_smul₀ (three_ne_zero (α := ℝ))]

/-- **A surface with several circles inside the model surface**, away from its boundary, capped
in the same closed surface. -/
theorem exists_markedSubsurface {g : ℕ} (D : ModelSurface g) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S)
      (κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) n) (e : S → D.bordered),
      Surface.IsOfType S g n 0 ∧
      o.Preserves (QuantumRep.closedModelOrientation g) κ.map ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧ Injective e ∧ o.Preserves D.orientation e ∧
      Disjoint (range e) ((𝓡∂ 2).boundary D.bordered) ∧
      ∀ x, D.capping.map (e x) = κ.map x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, hq, hqi, hqd, hq3, hq1⟩ := exists_shrink_covering_unitDisc
  let X := Canon.HandlebodyProfile.Surface g
  let d := D.capping.disc 0
  have hdc := (D.capping.contMDiff_disc 0).continuous
  -- the enlarged disc
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ (d ∘ q) := (D.capping.contMDiff_disc 0).comp hq.contMDiff
  have hfd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) (d ∘ q) z) := fun z => by
    rw [mfderiv_comp z ((D.capping.contMDiff_disc 0).mdifferentiable (by simp) _)
      (hq.contMDiff.mdifferentiable (by simp) z), mfderiv_eq_fderiv]
    exact (D.capping.bijective_mfderiv_disc 0 _).comp (hqd z)
  have hfl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d ∘ q) := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hf y) (hfd z)
  have hfi : Injective (d ∘ q) := (D.capping.injective_disc 0).comp hqi
  let P₀ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞ :=
    { toPartialEquiv := hfi.injOn.toPartialEquiv (d ∘ q) univ
      open_source := isOpen_univ
      open_target := hfl.isOpenMap _ isOpen_univ
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := forall_mem_image.2 fun z hz =>
        (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hfi.injOn hz
          (hfl z)).contMDiffAt.contMDiffWithinAt }
  -- the other discs
  let U : Set X := (d '' closedBall 0 3)ᶜ
  have hU : IsOpen U := ((isCompact_closedBall 0 3).image hdc).isClosed.isOpen_compl
  obtain ⟨v, hv⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  rw [mem_sphere_zero_iff_norm] at hv
  let p : Fin m → X := fun i => d ((((i : ℕ) : ℝ) + 4) • v)
  have hp : Injective p := fun i j h => by
    have h' := smul_left_injective ℝ (fun hv0 => by simp [hv0] at hv)
      (D.capping.injective_disc 0 h)
    exact Fin.val_injective (by exact_mod_cast add_right_cancel h')
  have hpU : ∀ i, p i ∈ U := fun i ⟨w, hw, hwp⟩ => by
    obtain rfl := D.capping.injective_disc 0 hwp
    rw [mem_closedBall_zero_iff, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (by positivity)] at hw
    linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  obtain ⟨P', hP', hd'⟩ := Manifold.exists_smallDiscs hp (U := fun _ => U) fun i => ⟨hU, hpU i⟩
  let P : Fin (m + 1) → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞ :=
    Fin.cons P₀ P'
  have hsrc : ∀ i, (P i).source = univ := Fin.cases rfl fun i => (hP' i).1
  have h0' : ∀ i, Disjoint (range P₀) (range (P' i)) := fun i => by
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    exact (hP' i).2.2 hz ⟨q z, mem_closedBall_zero_iff.2 (hq3 z).le, rfl⟩
  have hd : Pairwise fun i j => Disjoint (range (P i)) (range (P j)) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact h0' j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (h0' i).symm
      | succ j => exact hd' fun h => hij (congrArg Fin.succ h)
  have hemb := fun i => Manifold.isOpenEmbedding_of_source_eq_univ (hsrc i)
  have hL := Closing.isOfType_compl_discs hemb hd
  obtain ⟨_, _, hval, hder, hbd⟩ := Manifold.exists_isManifold_compl_discs hsrc hd
    (nonempty_coe_sort.1 hL.connectedSpace.toNonempty)
  have := hL.compactSpace
  have := hL.t2Space
  let o := (QuantumRep.closedModelOrientation g).comap
    (Subtype.val : ↥(⋃ i, P i '' ball 0 1)ᶜ → X) (hval.of_le (by simp)) hder
  let κ : QuantumRep.Capping ↥(⋃ i, P i '' ball 0 1)ᶜ X (m + 1) :=
    { map := Subtype.val
      disc := fun i => P i
      contMDiff_map := hval
      injective_map := Subtype.val_injective
      bijective_mfderiv_map := hder
      contMDiff_disc := fun i => contMDiffOn_univ.1 (hsrc i ▸ (P i).contMDiffOn_toFun)
      injective_disc := fun i => (hemb i).injective
      bijective_mfderiv_disc := fun i => Manifold.bijective_mfderiv_of_source_eq_univ (hsrc i)
      disjoint := hd
      range_map := Subtype.range_coe
      image_boundary := by
        ext y
        refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hbd x).1 hx, fun hy => ?_⟩
        refine ⟨⟨y, fun hb => ?_⟩, (hbd _).2 hy, rfl⟩
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hb
        obtain ⟨j, z', hz', he⟩ := mem_iUnion.1 hy
        obtain rfl : j = i := by
          by_contra hji
          exact disjoint_left.1 (hd hji) ⟨z', rfl⟩ ⟨z, he.symm⟩
        obtain rfl := (hemb j).injective he
        exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hz') }
  -- the surface lies in the interior of the model
  have hold : ∀ x : ↥(⋃ i, P i '' ball 0 1)ᶜ, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      d z ≠ (x : X) := fun x z hz hzx => by
    obtain ⟨z', hz', rfl⟩ := hq1 hz
    refine x.2 (mem_iUnion.2 ⟨0, z', hz', ?_⟩)
    rw [show ⇑(P 0) = d ∘ q from rfl]
    exact hzx
  have hmem : ∀ x, (κ.map x) ∈ range D.capping.map := fun x => by
    rw [D.capping.range_map]
    intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact hold x z (ball_subset_closedBall hz) hzx
  obtain ⟨e, he, hec⟩ := exists_contMDiff_lift D.capping.contMDiff_map D.capping.injective_map
    D.capping.bijective_mfderiv_map hval hmem
  refine ⟨↥(⋃ i, P i '' ball 0 1)ᶜ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, κ, e, hL, Manifold.Orientation.preserves_comap _ _ _ hder, he,
    fun a b hab => Subtype.val_injective ((hec a).symm.trans ((congrArg _ hab).trans (hec b))),
    fun x => ?_, disjoint_left.2 ?_, hec⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := D.capping.map)
      (D.preserves_capping (e x)) ?_ (D.capping.contMDiff_map.mdifferentiable (by simp) _)
      (he.mdifferentiable (by simp) x)
    rw [show D.capping.map ∘ e = Subtype.val from funext hec]
    exact Manifold.Orientation.preserves_comap _ _ _ hder x
  · rintro _ ⟨x, rfl⟩ hx
    have h := D.capping.image_boundary ▸ mem_image_of_mem D.capping.map hx
    rw [hec] at h
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 h
    obtain rfl := Subsingleton.elim i 0
    exact hold x z (sphere_subset_closedBall hz) hzx

end StableMappingClass.Recon
