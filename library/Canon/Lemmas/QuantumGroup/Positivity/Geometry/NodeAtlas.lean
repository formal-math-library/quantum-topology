/-
The charts of the flags of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeParam
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.BoundedCover

/-!
# The charts of the flags

A chart of the flags of a nested configuration is a choice of one coordinate at every node; its
parameters are the free coefficients of the equations.  A point of one chart lies in another one
where the matrices of the coordinates of its frames in the other kernel sets are invertible, and
the parameters there are coefficients of the changed frames.  The parameters of norm at most `1`
cover.

* `HodgeRiemann.Configuration.PickIndex`, `HodgeRiemann.Configuration.nodeDim`
* `HodgeRiemann.Configuration.chartParam`: the parameters as coefficients.
* `HodgeRiemann.Configuration.IsValid.range_nodeParam`: the domains.
* `HodgeRiemann.Configuration.IsValid.nodeParametrisation`
* `HodgeRiemann.Configuration.IsValid.nodeAtlas`
* `HodgeRiemann.Configuration.IsValid.nodeSpace_trans`: a transition keeps the spaces.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

/-- Equal frames have equal spaces. -/
theorem echelonSpace_congr {X : Type*} {K : Finset X} {g g' : X → X → ℂ}
    (h : ∀ a ∈ K, g a = g' a) : echelonSpace K g = echelonSpace K g' :=
  SetLike.ext fun y => by
    rw [mem_echelonSpace, mem_echelonSpace, Finset.sum_congr rfl fun a ha => by rw [h a ha]]

/-- The entries of the inverse of a smooth family of invertible matrices are smooth, over `ℝ` as
over `ℂ`. -/
theorem contDiffAt_matrix_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {m : Type*}
    [Fintype m] [DecidableEq m] {M : E → Matrix m m ℂ}
    (hM : ∀ i j, ContDiff 𝕜 ∞ fun z => M z i j) {z : E} (hz : (M z).det ≠ 0) (i j : m) :
    ContDiffAt 𝕜 ∞ (fun y => (M y)⁻¹ i j) z := by
  have hdet : ∀ A : E → Matrix m m ℂ, (∀ i j, ContDiff 𝕜 ∞ fun y => A y i j) →
      ContDiff 𝕜 ∞ fun y => (A y).det := fun A hA => by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => hA _ _)
  have hadj : ContDiff 𝕜 ∞ fun y => (M y).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [contDiff_const, hM a b]
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdet M hM).contDiffAt.inv hz).mul hadj.contDiffAt

/-- The determinant of a holomorphic family of matrices is continuous. -/
theorem continuous_det_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : Type*} [Fintype m] [DecidableEq m] {M : E → Matrix m m ℂ}
    (hM : ∀ i j, ContDiff ℂ ∞ fun z => M z i j) : Continuous fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun a _ => (hM _ _).continuous)

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

variable (c) in
/-- The choices of one coordinate at every node: the indices of the charts. -/
abbrev PickIndex : Type := {σ : Fin c.numNodes → X // c.IsPick σ}

instance : Fintype c.PickIndex := Fintype.ofFinite _

variable (c) in
/-- The free coordinates of a choice. -/
abbrev Slot (σ : c.PickIndex) : Type :=
  Σ r, ↥(c.kernel σ.1 r \ c.lowSet σ.1 (c.low r))

variable (c) in
/-- The number of free parameters of the flags. -/
def nodeDim : ℕ :=
  ∑ r, ((c.blockSet (c.nodeBlock r)).card - c.codim r -
    ((c.low r).map fun s => (c.blockSet (c.nodeBlock r)).card - c.codim s).getD 0)

theorem IsValid.card_slot (h : c.IsValid) (σ : c.PickIndex) :
    Fintype.card (c.Slot σ) = c.nodeDim := by
  rw [Fintype.card_sigma, nodeDim]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset (lowSet_subset_kernel h σ.2 r)]
  have hk := h.card_kernel σ.1 r σ.2
  rcases hl : c.low r with _ | s
  · simp only [lowSet, Finset.card_empty, Option.map_none, Option.getD_none]
    omega
  · have hs := h.card_kernel σ.1 s σ.2
    rw [h.low_block r s hl] at hs
    simp only [lowSet, Option.map_some, Option.getD_some]
    omega

/-- A numbering of the free coordinates. -/
def IsValid.slotEquiv (h : c.IsValid) (σ : c.PickIndex) : c.Slot σ ≃ Fin c.nodeDim :=
  Fintype.equivFinOfCardEq (h.card_slot σ)

/-- The coefficients given by parameters. -/
def IsValid.chartParam (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (r : Fin c.numNodes) (a : X) : ℂ :=
  if ha : a ∈ c.kernel σ.1 r \ c.lowSet σ.1 (c.low r) then u (h.slotEquiv σ ⟨r, a, ha⟩) else 0

theorem IsValid.chartParam_apply (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (s : c.Slot σ) : h.chartParam σ u s.1 s.2 = u (h.slotEquiv σ s) := by
  rw [chartParam, dif_pos s.2.2]

theorem IsValid.contDiff_chartParam (h : c.IsValid) (σ : c.PickIndex) (r : Fin c.numNodes)
    (a : X) : ContDiff ℂ ∞ fun u => h.chartParam σ u r a := by
  unfold chartParam
  split_ifs
  exacts [contDiff_apply ℂ ℂ _, contDiff_const]

/-- The frame of a node in a chart. -/
def IsValid.chartFrame (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (r : Fin c.numNodes) : X → X → ℂ :=
  c.frame σ.1 (h.chartParam σ u) r

theorem IsValid.contDiff_chartFrame (h : c.IsValid) (σ : c.PickIndex) (r : Fin c.numNodes)
    (a x : X) : ContDiff ℂ ∞ fun u => h.chartFrame σ u r a x :=
  contDiff_frame (h.contDiff_chartParam σ) r a x

/-- The spaces of the nodes at parameters. -/
def IsValid.nodeParam (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    Fin c.numNodes → Submodule ℂ (X → ℂ) :=
  c.nodeSpace σ.1 (h.chartParam σ u)

/-- The kernel sets of two choices have one cardinality. -/
def IsValid.kernelEquiv (h : c.IsValid) (σ τ : c.PickIndex) (r : Fin c.numNodes) :
    c.kernel τ.1 r ≃ c.kernel σ.1 r :=
  Finset.equivOfCardEq (by
    have h1 := h.card_kernel σ.1 r σ.2
    have h2 := h.card_kernel τ.1 r τ.2
    omega)

theorem IsValid.nodeParam_flag (h : c.IsValid) (hn : c.IsNested) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    (∀ r, h.nodeParam σ u r ≤ c.optSpace (h.nodeParam σ u) (c.nodeBlock r) (c.up r)) ∧
      ∀ r, c.optLowSpace (h.nodeParam σ u) (c.low r) ≤ h.nodeParam σ u r :=
  ⟨fun r => by rw [nodeParam, optSpace_nodeSpace]; exact space_le_up σ.2 r,
    fun r => by rw [nodeParam, optLowSpace_nodeSpace]; exact lowSpace_le h hn σ.2 r⟩

/-- Echelon frames of a flag on the kernel sets of a choice give its parameters. -/
theorem IsValid.nodeParam_eq_of_frames (h : c.IsValid) (τ : c.PickIndex)
    {S : Fin c.numNodes → Submodule ℂ (X → ℂ)}
    (hup : ∀ r, S r ≤ c.optSpace S (c.nodeBlock r) (c.up r))
    (hlow : ∀ r, c.optLowSpace S (c.low r) ≤ S r) {e : Fin c.numNodes → X → X → ℂ}
    (he : ∀ r, IsEchelon (c.kernel τ.1 r) (e r) ∧ echelonSpace (c.kernel τ.1 r) (e r) = S r) :
    h.nodeParam τ (fun i => e ((h.slotEquiv τ).symm i).1 ((h.slotEquiv τ).symm i).2
      (τ.1 ((h.slotEquiv τ).symm i).1)) = S := by
  refine Eq.trans ?_ (space_eq_of_flag h τ.2 hup hlow (fun r => (he r).1) fun r => (he r).2)
  funext r
  refine echelonSpace_congr fun a ha => frame_congr (fun s b hb => ?_) r a ha τ.2 h
  rw [chartParam, dif_pos hb, Equiv.symm_apply_apply]

/-- The points of a chart with parameters in another one. -/
theorem IsValid.range_nodeParam (h : c.IsValid) (hn : c.IsNested) (σ τ : c.PickIndex) :
    h.nodeParam σ ⁻¹' Set.range (h.nodeParam τ) = {u | ∀ r,
      (changeMatrix (h.kernelEquiv σ τ r) (h.chartFrame σ u r)).det ≠ 0} := by
  ext u
  refine ⟨fun ⟨w, hw⟩ r => IsEchelon.det_changeMatrix_ne_zero (isEchelon_frame τ.2 r)
    (congrFun hw r), fun hu => ⟨_, h.nodeParam_eq_of_frames τ (h.nodeParam_flag hn σ u).1
      (h.nodeParam_flag hn σ u).2 (e := fun r => changedFrame (h.kernelEquiv σ τ r)
        (h.chartFrame σ u r)) fun r => (isEchelon_frame σ.2 r).changedFrame_spec (hu r)⟩⟩

theorem IsValid.isOpen_range_nodeParam (h : c.IsValid) (hn : c.IsNested) (σ τ : c.PickIndex) :
    IsOpen (h.nodeParam σ ⁻¹' Set.range (h.nodeParam τ)) := by
  rw [h.range_nodeParam hn, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun r => isOpen_compl_singleton.preimage
    (continuous_det_of_contDiff fun i j => h.contDiff_chartFrame σ r _ _)

theorem IsValid.injective_nodeParam (h : c.IsValid) (σ : c.PickIndex) :
    Function.Injective (h.nodeParam σ) := fun u w huw => funext fun i => by
  have h1 := param_eq_of_space_eq σ.2 (congrFun huw ((h.slotEquiv σ).symm i).1)
    ((h.slotEquiv σ).symm i).2.2
  rwa [h.chartParam_apply, h.chartParam_apply, Equiv.apply_symm_apply] at h1

theorem IsValid.isClosed_nodeParam_eq (h : c.IsValid) (σ τ : c.PickIndex) :
    IsClosed {uw : (Fin c.nodeDim → ℂ) × (Fin c.nodeDim → ℂ) |
      h.nodeParam τ uw.1 = h.nodeParam σ uw.2} := by
  have heq : {uw : (Fin c.nodeDim → ℂ) × (Fin c.nodeDim → ℂ) |
      h.nodeParam τ uw.1 = h.nodeParam σ uw.2} = ⋂ r, ⋂ a ∈ c.kernel σ.1 r, ⋂ x,
        {uw | residual (c.kernel τ.1 r) (h.chartFrame τ uw.1 r)
          (h.chartFrame σ uw.2 r a) x = 0} := by
    ext ⟨u, w⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hEq r a ha x
      have hmem : h.chartFrame σ w r a ∈ h.nodeParam τ u r := by
        rw [hEq]
        exact (isEchelon_frame σ.2 r).mem ha
      exact congrFun (LinearMap.mem_ker.1 hmem) x
    · intro hx
      funext r
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · exact echelonSpace_le fun a ha => LinearMap.mem_ker.2 (funext fun x => hx r a ha x)
      · have hσ := (isEchelon_frame (z := h.chartParam σ w) σ.2 r).finrank_echelonSpace
        have hτ := (isEchelon_frame (z := h.chartParam τ u) τ.2 r).finrank_echelonSpace
        have h1 := h.card_kernel σ.1 r σ.2
        have h2 := h.card_kernel τ.1 r τ.2
        exact hσ.trans ((by omega : (c.kernel σ.1 r).card = (c.kernel τ.1 r).card).trans hτ.symm)
  rw [heq]
  refine isClosed_iInter fun r => isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_iInter fun x => isClosed_eq ?_ continuous_const
  simp only [residual_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ((h.contDiff_chartFrame σ r a x).continuous.comp continuous_snd).sub
    (continuous_finsetSum _ fun b _ =>
      ((h.contDiff_chartFrame σ r a b).continuous.comp continuous_snd).mul
        ((h.contDiff_chartFrame τ r b x).continuous.comp continuous_fst))

/-- The parametrisation of the flags. -/
def IsValid.nodeParametrisation (h : c.IsValid) (hn : c.IsNested) :
    Parametrisation c.PickIndex c.nodeDim (Fin c.numNodes → Submodule ℂ (X → ℂ)) :=
  Parametrisation.ofBounded h.nodeParam h.injective_nodeParam (h.isOpen_range_nodeParam hn)
    (fun σ τ => ⟨fun u i => changedFrame (h.kernelEquiv σ τ ((h.slotEquiv τ).symm i).1)
        (h.chartFrame σ u ((h.slotEquiv τ).symm i).1) ((h.slotEquiv τ).symm i).2
        (τ.1 ((h.slotEquiv τ).symm i).1), by
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rw [h.range_nodeParam hn] at hu
        refine (contDiffAt_pi.2 fun i => ?_).contDiffWithinAt
        have ha := (Finset.mem_sdiff.1 ((h.slotEquiv τ).symm i).2.2).1
        simp only [changedFrame, dif_pos ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ContDiffAt.sum fun x _ =>
          (contDiffAt_matrix_inv (fun _ _ => h.contDiff_chartFrame σ _ _ _) (hu _) _ _).mul
            (h.contDiff_chartFrame σ _ _ _).contDiffAt
      · rw [h.range_nodeParam hn] at hu
        exact h.nodeParam_eq_of_frames τ (h.nodeParam_flag hn σ u).1 (h.nodeParam_flag hn σ u).2
          (e := fun r => changedFrame (h.kernelEquiv σ τ r) (h.chartFrame σ u r))
          fun r => (isEchelon_frame σ.2 r).changedFrame_spec (hu r)⟩)
    h.isClosed_nodeParam_eq
    fun τ u => by
      obtain ⟨hup, hlow⟩ := h.nodeParam_flag hn τ u
      obtain ⟨σ, hσ, e, he⟩ := exists_bounded_pick h τ.2 hup hlow fun r => by
        exact (congrArg (· + c.codim r)
          (isEchelon_frame (z := h.chartParam τ u) τ.2 r).finrank_echelonSpace).trans
            (h.card_kernel τ.1 r τ.2)
      exact ⟨⟨σ, hσ⟩, _, fun i => (he ((h.slotEquiv ⟨σ, hσ⟩).symm i).1).2.2 _
        ((h.slotEquiv ⟨σ, hσ⟩).symm i).2.2,
        h.nodeParam_eq_of_frames ⟨σ, hσ⟩ hup hlow fun r => ⟨(he r).1, (he r).2.1⟩⟩

/-- The charts of the flags. -/
def IsValid.nodeAtlas (h : c.IsValid) (hn : c.IsNested) : ChartAtlas c.PickIndex c.nodeDim :=
  (h.nodeParametrisation hn).chartAtlas

/-- A transition keeps the spaces of the nodes. -/
theorem IsValid.nodeSpace_trans (h : c.IsValid) (hn : c.IsNested) {σ τ : c.PickIndex}
    {u : Fin c.nodeDim → ℂ} (hu : u ∈ (h.nodeAtlas hn).dom σ τ) :
    h.nodeParam τ ((h.nodeAtlas hn).trans σ τ u) = h.nodeParam σ u :=
  (h.nodeParametrisation hn).apply_trans hu

end Configuration

end HodgeRiemann
