import Canon.Lemmas.Topology.TorusChain.Atlas
import Canon.Lemmas.Topology.TorusChain.Topology
import Canon.Lemmas.Topology.TorusChain.Connected
import Canon.Lemmas.Topology.TorusChain.Neck

/-!
# The smooth structure of a chain of tori

`StandardSurface.ChainSpace g` is a compact connected Hausdorff smooth surface.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.Smooth

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- The covering projection `ℝ² → Y2 = (ℝ/ℤ)²`. -/
def proj (v : EuclideanSpace ℝ (Fin 2)) : Y2 := (((v 0 : ℝ) : T), ((v 1 : ℝ) : T))

/-- `proj` is the inverse of the translation chart `chart2 a`, after the translation by `-a`. -/
theorem proj_eq_symm (a₁ a₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    proj v = (chart2 a₁ a₂).symm (v - pt a₁ a₂) := by
  change proj v = ((((v - pt a₁ a₂) 0 + a₁ : ℝ) : T), (((v - pt a₁ a₂) 1 + a₂ : ℝ) : T))
  simp only [PiLp.sub_apply, pt_zero, pt_one, sub_add_cancel]
  rfl

/-- The translation charts of `Y2` lie in its maximal atlas. -/
theorem chart2_mem (a₁ a₂ : ℝ) : chart2 a₁ a₂ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Y2 :=
  IsManifold.subset_maximalAtlas ⟨a₁, a₂, rfl⟩

/-- The shift of the chart centred at `proj u`: `u - (1/2, 1/2)`. -/
def sh (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := pt (u 0 - 1 / 2) (u 1 - 1 / 2)

/-- The translation chart centred at `proj u`. -/
def cu (u : EuclideanSpace ℝ (Fin 2)) : OpenPartialHomeomorph Y2 (EuclideanSpace ℝ (Fin 2)) := chart2 (u 0 - 1 / 2) (u 1 - 1 / 2)

/-- `u - sh u = (1/2, 1/2)` lies in the target of the chart `cu u`. -/
theorem sub_sh_mem (u : EuclideanSpace ℝ (Fin 2)) : u - sh u ∈ (cu u).target := by
  change (u - sh u) 0 ∈ Ioo (0:ℝ) 1 ∧ (u - sh u) 1 ∈ Ioo (0:ℝ) 1
  simp only [sh, PiLp.sub_apply, pt_zero, pt_one, sub_sub_cancel]
  norm_num

/-- `proj` is `C^∞`. -/
theorem contMDiff_proj : ContMDiff (𝓡 2) (𝓡 2) ∞ proj := by
  intro v
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (cu v).symm (v - sh v) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (chart2_mem _ _)).contMDiffAt
      ((cu v).open_target.mem_nhds (sub_sh_mem v))
  have h2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w - sh v) v :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  exact (h1.comp v h2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => proj_eq_symm (v 0 - 1 / 2) (v 1 - 1 / 2) w)

/-- `proj u` lies in the source of the chart centred at it. -/
theorem proj_mem_source (u : EuclideanSpace ℝ (Fin 2)) : proj u ∈ (cu u).source := by
  rw [proj_eq_symm (u 0 - 1 / 2) (u 1 - 1 / 2)]
  exact (cu u).map_target (sub_sh_mem u)

/-- The chart centred at `proj u` reads `proj u` as `u - sh u`. -/
theorem cu_proj (u : EuclideanSpace ℝ (Fin 2)) : cu u (proj u) = u - sh u := by
  rw [proj_eq_symm (u 0 - 1 / 2) (u 1 - 1 / 2)]
  exact (cu u).right_inv (sub_sh_mem u)

/-- The local section `z ↦ cu u z + sh u` of `proj` near `proj u`. -/
theorem proj_section (u : EuclideanSpace ℝ (Fin 2)) {z : Y2} (hz : z ∈ (cu u).source) :
    proj (cu u z + sh u) = z := by
  rw [proj_eq_symm (u 0 - 1 / 2) (u 1 - 1 / 2)]
  change (cu u).symm (cu u z + sh u - sh u) = z
  rw [add_sub_cancel_right]
  exact (cu u).left_inv hz

/-- A map of `Y2` that lifts through `proj` to a map of `ℝ²`, `C^∞` on an open set `A`, is `C^∞`
on `proj '' A`. -/
theorem contMDiffOn_of_lift {F : Y2 → Y2} {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsOpen A) {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL : ContDiffOn ℝ ∞ L A) (hF : ∀ u ∈ A, F (proj u) = proj (L u)) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ F (proj '' A) := by
  rintro _ ⟨u₀, hu₀, rfl⟩
  have hsrc := proj_mem_source u₀
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (cu u₀) (proj u₀) :=
    (contMDiffOn_of_mem_maximalAtlas (chart2_mem _ _)).contMDiffAt
      ((cu u₀).open_source.mem_nhds hsrc)
  have ht : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w + sh u₀) (cu u₀ (proj u₀)) :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  have hσ := ht.comp (proj u₀) hc
  have hσ0 : cu u₀ (proj u₀) + sh u₀ = u₀ := by
    rw [cu_proj, sub_add_cancel]
  have hL' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ L (cu u₀ (proj u₀) + sh u₀) := by
    rw [hσ0]
    exact (hL.contDiffAt (hA.mem_nhds hu₀)).contMDiffAt
  have hcomp := (contMDiff_proj _).comp (proj u₀) (hL'.comp (proj u₀) hσ)
  have hA' : (fun w : EuclideanSpace ℝ (Fin 2) => w + sh u₀) ∘ cu u₀ ⁻¹' A ∈ 𝓝 (proj u₀) :=
    hσ.continuousAt.preimage_mem_nhds (by
      change A ∈ 𝓝 (cu u₀ (proj u₀) + sh u₀)
      rw [hσ0]
      exact hA.mem_nhds hu₀)
  refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(cu u₀).open_source.mem_nhds hsrc, hA'] with z hz hzA
  have h := hF _ hzA
  rw [Function.comp_apply, proj_section u₀ hz] at h
  exact h

/-- Angles `2π u` of a point `u` of `ℝ²` given in turns. -/
def ang (u : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (2 * π * u 0, 2 * π * u 1)

/-- Turns `θ / 2π` of a pair of angles. -/
def turn (θ : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := pt (θ.1 / (2 * π)) (θ.2 / (2 * π))

/-- `ang` is linear, hence `C^∞`. -/
theorem contDiff_ang : ContDiff ℝ ∞ ang := by
  have h0 : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
    contDiff_fst.comp NeckPlane.toPlane.contDiff
  have h1 : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 2) => u 1 :=
    contDiff_snd.comp NeckPlane.toPlane.contDiff
  exact (contDiff_const.mul h0).prodMk (contDiff_const.mul h1)

/-- `turn` is `C^∞`. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  have h : turn = fun θ => (2 * π)⁻¹ • NeckPlane.toPlane.symm θ := by
    funext θ
    refine E2_ext ?_ ?_ <;> simp only [turn, pt_zero, pt_one, PiLp.smul_apply, smul_eq_mul] <;>
      rw [div_eq_inv_mul] <;> rfl
  rw [h]
  exact (contDiff_const (c := (2 * π)⁻¹)).smul NeckPlane.toPlane.symm.contDiff

/-- `ang ∘ turn = id`. -/
theorem ang_turn (θ : ℝ × ℝ) : ang (turn θ) = θ := by
  have hπ : (2 * π) ≠ 0 := by positivity
  simp only [ang, turn, pt_zero, pt_one]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- `toY2⁻¹ ∘ proj` in angles: `u ↦ (exp (2π u 0), exp (2π u 1))`. -/
theorem toY2_symm_proj (u : EuclideanSpace ℝ (Fin 2)) :
    toY2.symm (proj u) = (Circle.exp (ang u).1, Circle.exp (ang u).2) := by
  simp only [toY2, Homeomorph.prodCongr_symm, Homeomorph.symm_symm, Homeomorph.coe_prodCongr,
    Prod.map, proj, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, ang, div_one]

/-- `toY2` in angles: `(exp s, exp t) ↦ proj (turn (s, t))`. -/
theorem toY2_exp (θ : ℝ × ℝ) :
    toY2 (Circle.exp θ.1, Circle.exp θ.2) = proj (turn θ) := by
  have h := toY2.apply_symm_apply (proj (turn θ))
  rw [toY2_symm_proj, ang_turn] at h
  exact h

/-- On the neck annulus, the angles are less than `π` in size. -/
theorem abs_lt_pi_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : |x| < π := by
  have h1 : |x| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg y]
  linarith [Real.pi_gt_three]

/-- `neckMap` in angles on the annulus about `0`: it is `neckPlane`. -/
theorem neckMap_exp {θ : ℝ × ℝ} (hθ : θ ∈ NeckPlane.neckAnnulus) :
    neckMap (Circle.exp θ.1, Circle.exp θ.2) =
      (Circle.exp (NeckPlane.neckPlane θ).1, Circle.exp (NeckPlane.neckPlane θ).2) := by
  have hr : θ.1 ^ 2 + θ.2 ^ 2 < 1 := hθ.2
  have hr' : θ.2 ^ 2 + θ.1 ^ 2 < 1 := by linarith
  have h1 := Topo.arg_exp_of_abs_lt (abs_lt_pi_of_sq hr)
  have h2 := Topo.arg_exp_of_abs_lt (abs_lt_pi_of_sq hr')
  simp only [neckMap, distSqOne, h1, h2, NeckPlane.neckPlane, NeckPlane.rsq]

/-- `-exp θ = exp (θ - π)` on the circle. -/
theorem neg_exp (t : ℝ) : -(Circle.exp t : ℂ) = (Circle.exp (t - π) : ℂ) := by
  have h := Topo.exp_pi_sub (π - t)
  rw [sub_sub_cancel, neg_sub] at h
  rw [h, neg_neg]

/-- The inverse neck map in angles on the annulus about `(π, 0)`: it is `Neck.neckInv`. -/
theorem neckInv_exp {θ : ℝ × ℝ} (hθ : θ ∈ NeckPlane.neckAnnulusPi) :
    Topo.neckInv (Circle.exp θ.1, Circle.exp θ.2) =
      (Circle.exp (NeckPlane.neckInv θ).1, Circle.exp (NeckPlane.neckInv θ).2) := by
  have hr : (θ.1 - π) ^ 2 + θ.2 ^ 2 < 1 := hθ.2
  have hr' : θ.2 ^ 2 + (θ.1 - π) ^ 2 < 1 := by linarith
  have h1 : Complex.arg (-(Circle.exp θ.1 : ℂ)) = θ.1 - π := by
    rw [neg_exp]
    exact Topo.arg_exp_of_abs_lt (abs_lt_pi_of_sq hr)
  have h2 := Topo.arg_exp_of_abs_lt (abs_lt_pi_of_sq hr')
  simp only [Topo.neckInv, distSqNegOne, h1, h2, NeckPlane.neckInv,
    NeckPlane.neckCentred, NeckPlane.rsq]

/-- The neck annulus in turns. -/
def annT : Set (EuclideanSpace ℝ (Fin 2)) := ang ⁻¹' NeckPlane.neckAnnulus

/-- The image annulus, about `(1/2, 0)`, in turns. -/
def annPiT : Set (EuclideanSpace ℝ (Fin 2)) := ang ⁻¹' NeckPlane.neckAnnulusPi

/-- The squared radius of the plane is continuous. -/
theorem continuous_rsq : Continuous NeckPlane.rsq :=
  NeckPlane.contDiff_rsq.continuous

/-- The neck annulus in turns is open. -/
theorem isOpen_annT : IsOpen annT :=
  ((isOpen_lt continuous_const continuous_rsq).inter
    (isOpen_lt continuous_rsq continuous_const)).preimage contDiff_ang.continuous

/-- The image annulus in turns is open. -/
theorem isOpen_annPiT : IsOpen annPiT := by
  have hs : Continuous fun q : ℝ × ℝ => (q.1 - π, q.2) := NeckPlane.contDiff_shift.continuous
  exact (((isOpen_lt continuous_const continuous_rsq).inter
    (isOpen_lt continuous_rsq continuous_const)).preimage hs).preimage contDiff_ang.continuous

/-- `neckY` lifts to `turn ∘ neckPlane ∘ ang` on the annulus. -/
theorem neckY_proj {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ annT) :
    neckY (proj u) = proj (turn (NeckPlane.neckPlane (ang u))) := by
  simp only [neckY, Function.comp_apply]
  rw [toY2_symm_proj, neckMap_exp hu, toY2_exp]

/-- The inverse of `neckY` on its image: `Topo.neckInv`, read on `Y2`. -/
def psiY : Y2 → Y2 := toY2 ∘ Topo.neckInv ∘ toY2.symm

/-- `psiY` lifts to `turn ∘ Neck.neckInv ∘ ang` on the image annulus. -/
theorem psiY_proj {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ annPiT) :
    psiY (proj u) = proj (turn (NeckPlane.neckInv (ang u))) := by
  simp only [psiY, Function.comp_apply]
  rw [toY2_symm_proj, neckInv_exp hu, toY2_exp]

/-- The neck annulus of the torus is the image of the annulus in turns. -/
theorem toY2_neckSrc_subset : toY2 '' neckSrc ⊆ proj '' annT := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨turn (Complex.arg (p.1 : ℂ), Complex.arg (p.2 : ℂ)), ?_, ?_⟩
  · change ang (turn _) ∈ NeckPlane.neckAnnulus
    rw [ang_turn]
    exact hp
  · rw [← toY2_exp, Circle.exp_arg, Circle.exp_arg]

/-- The neck map is smooth with smooth inverse. -/
theorem neckSmooth' : NeckSmooth := by
  have hL : ContDiffOn ℝ ∞ (fun u => turn (NeckPlane.neckPlane (ang u))) annT :=
    contDiff_turn.comp_contDiffOn (NeckPlane.neckPlane_contDiffOn_annulus.comp
      contDiff_ang.contDiffOn fun _ h => h)
  have hL' : ContDiffOn ℝ ∞ (fun u => turn (NeckPlane.neckInv (ang u))) annPiT :=
    contDiff_turn.comp_contDiffOn (NeckPlane.neckInv_contDiffOn_annulus.comp
      contDiff_ang.contDiffOn fun _ h => h)
  refine ⟨(contMDiffOn_of_lift isOpen_annT hL fun u hu => neckY_proj hu).mono
    toY2_neckSrc_subset, psiY, (contMDiffOn_of_lift isOpen_annPiT hL' fun u hu =>
      psiY_proj hu).mono ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := toY2_neckSrc_subset hy
    refine ⟨_, ?_, (neckY_proj hu).symm⟩
    change ang (turn _) ∈ NeckPlane.neckAnnulusPi
    rw [ang_turn]
    exact NeckPlane.neckPlane_mapsTo hu
  · rintro _ ⟨p, hp, rfl⟩
    simp only [psiY, neckY, Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [Topo.neckInv_neckMap hp]

/-- The set of the points `p` with `A → p ∈ S`, for a fixed proposition `A`, is open when `S` is. -/
theorem isOpen_imp {α : Type*} [TopologicalSpace α] (A : Prop) {S : Set α} (hS : IsOpen S) :
    IsOpen {p | A → p ∈ S} := by
  by_cases hA : A
  · have h : {p | A → p ∈ S} = S := by
      ext p
      exact ⟨fun h => h hA, fun h _ => h⟩
    rw [h]
    exact hS
  · have h : {p | A → p ∈ S} = univ := by
      ext p
      exact ⟨fun _ => trivial, fun _ h => (hA h).elim⟩
    rw [h]
    exact isOpen_univ

/-- The regions of the pieces are open. -/
theorem isOpen_chainRegion (g : ℕ) (k : Fin (chainLength g)) : IsOpen (chainRegion g k) := by
  cases g with
  | zero =>
    by_cases hk : k.val = 0
    · simp only [chainRegion, hk, ↓reduceIte]
      exact isOpen_lt Topo.continuous_distSqOne continuous_const
    · simp only [chainRegion, hk, ↓reduceIte]
      exact isOpen_lt Topo.continuous_distSqNegOne continuous_const
  | succ g =>
    exact (isOpen_imp _ (isOpen_lt continuous_const Topo.continuous_distSqOne)).inter
      (isOpen_imp _ (isOpen_lt continuous_const Topo.continuous_distSqNegOne))

/-- The pieces are openly embedded: open regions, `Topo.pieceEmb`, and the
classes of at most two points (`mk_eq_mk_iff`). -/
theorem pieceEmb' : PieceEmb := fun g =>
  ⟨isOpen_chainRegion g, fun k => Topo.pieceEmb g k,
    fun _ _ h => Topo.mk_eq_mk_iff.mp h⟩

/-- The charts of `Σ_g`: `chainCharted` at the proved `PieceEmb`. -/
instance instChartedSpace (g : ℕ) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ChainSpace g) :=
  chainCharted pieceEmb' g

/-- `Σ_g` is a `C^∞` surface. -/
instance instIsManifold (g : ℕ) : IsManifold (𝓡 2) ∞ (ChainSpace g) :=
  chain_isManifold pieceEmb' neckSmooth' g

/-- `Σ_g` is Hausdorff. -/
instance instT2Space (g : ℕ) : T2Space (ChainSpace g) :=
  Topo.chainT2 g

/-- `Σ_g` is compact. -/
instance instCompactSpace (g : ℕ) : CompactSpace (ChainSpace g) :=
  Topo.chainCompact g

/-- `Σ_g` is connected. -/
instance instConnectedSpace (g : ℕ) : ConnectedSpace (ChainSpace g) :=
  Conn.chainConnected g

end StandardSurface.TorusChain.Smooth
