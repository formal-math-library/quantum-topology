import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspFrame
import Canon.Lemmas.Links5.Proofs.ConeDeformation.TubePoint

/-!
# Charts of an end developed onto a tube

A chart of a tube end is a map from the universal cover of a deleted tube, in cylindrical
coordinates, to hyperbolic space, along which the developing map is the covering of the tube and
which is equivariant for the group of the end. Its parts near the geodesic are the neighbourhoods of
the cusp.

## Main definitions

* `IsTubeChart`: charts of a tube end.

## Main results

* `IsTubeChart.isOpenEmbedding`: a chart is an open embedding.
* `IsTubeChart.exists_forall_height_ne`: the part of a chart near the geodesic misses a horosphere
  that is developed off the geodesic.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)} {u v : ℂ} {R : ℝ}
  {ψ : ℝ × ℂ → UpperHalfSpace}

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_dev (P : DevelopingPair S.homeomorph) : IsLocalHomeomorph P.dev := by
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨φ, hφ, hp⟩ := P.exists_mem_atlas (S.homeomorph.symm (Quotient.mk _ p))
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hp
  obtain ⟨e, he, hpe⟩ := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph p
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hg
  refine ⟨((e.trans φ).trans g.toHomeomorph.toOpenPartialHomeomorph).restr U, ?_, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hUo]
    have hp' : e p ∈ φ.source := hpe ▸ hp
    exact ⟨⟨⟨he, hp'⟩, trivial⟩, hpU⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hUo] at hq
    exact (hU hq.2).trans (congrArg (fun x => g (φ x)) (congrFun hpe q))

/-- The hyperbolic sine of the distance of the developed point from the geodesic of the frame
`g`. -/
def axisRatio (P : DevelopingPair S.homeomorph) (g : SL(2, ℂ)) (p : UpperHalfSpace) : ℝ :=
  ‖(g⁻¹ • P.dev p).z‖ / (g⁻¹ • P.dev p).t

/-- The distance from the geodesic is continuous. -/
theorem continuous_axisRatio (P : DevelopingPair S.homeomorph) (g : SL(2, ℂ)) :
    Continuous (axisRatio P g) := by
  have h : Continuous fun p => g⁻¹ • P.dev p := (moebius g⁻¹).continuous.comp P.continuous_dev
  exact ((continuous_fst.comp UpperHalfSpace.continuous_coords).comp h).norm.div
    ((continuous_snd.comp UpperHalfSpace.continuous_coords).comp h) fun p =>
    (UpperHalfSpace.t_pos _).ne'

/-- A covering transformation whose holonomy is a translation along the geodesic keeps the distance
from it. -/
theorem axisRatio_apply_of_hol {γ : S.Γ} {w : ℂ}
    (hγ : ∀ p, P.hol γ (g • p) = g • UpperHalfSpace.axial w p) (p : UpperHalfSpace) :
    axisRatio P g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = axisRatio P g p := by
  have h1 : P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = P.hol γ (P.dev p) := P.dev_apply γ p
  rw [axisRatio, axisRatio, h1, ← smul_inv_smul g (P.dev p), hγ, inv_smul_smul, inv_smul_smul,
    axial_eq_affineMatrix_smul, affineMatrix_smul_z, affineMatrix_smul_t, add_zero, norm_mul,
    Complex.norm_exp,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The group of an end whose holonomies are translations along the geodesic keeps the distance from
it. -/
theorem axisRatio_zpow_mul_zpow (hm : ∀ p, P.hol m (g • p) = g • UpperHalfSpace.axial u p)
    (hl : ∀ p, P.hol l (g • p) = g • UpperHalfSpace.axial v p) (i j : ℤ) (p : UpperHalfSpace) :
    axisRatio P g (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      axisRatio P g p := by
  let K : Subgroup S.Γ :=
    { carrier := {γ | ∀ p, axisRatio P g ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
        axisRatio P g p}
      one_mem' := fun p => rfl
      mul_mem' := fun {γ δ} hγ hδ p => (hγ ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)).trans (hδ p)
      inv_mem' := fun {γ} hγ p => by
        rw [← hγ (((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)]
        exact congrArg _ (IsometryEquiv.apply_inv_self (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) }
  exact K.mul_mem (K.zpow_mem (show m ∈ K from axisRatio_apply_of_hol hm) i)
    (K.zpow_mem (show l ∈ K from axisRatio_apply_of_hol hl) j) p

/-- The map `ψ` of cylindrical coordinates up to the distance `R` is a chart of an end of the
structure `P`: in the frame `g` of the geodesic the developing map is given by the coordinates,
translation of the coordinates by `u` and `v` is the action of `m` and `l`, and `ψ` is injective. -/
structure IsTubeChart (P : DevelopingPair S.homeomorph) (m l : S.Γ) (g : SL(2, ℂ)) (u v : ℂ)
    (R : ℝ) (ψ : ℝ × ℂ → UpperHalfSpace) : Prop where
  pos : 0 < R
  continuousOn : ContinuousOn ψ (tubeDomain R)
  dev_apply : ∀ x ∈ tubeDomain R, P.dev (ψ x) = g • tubePoint x.1 x.2
  left : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + u) = (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x)
  right : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + v) = (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x)
  injOn : InjOn ψ (tubeDomain R)

/-- A smaller tube has fewer coordinates. -/
theorem tubeDomain_mono {R' : ℝ} (h : R' ≤ R) : tubeDomain R' ⊆ tubeDomain R :=
  prod_mono (Ioo_subset_Ioo_right h) Subset.rfl

/-- The cylindrical coordinates of a tube form a connected set. -/
theorem isPreconnected_tubeDomain (R : ℝ) : IsPreconnected (tubeDomain R) :=
  isPreconnected_Ioo.prod isPreconnected_univ

/-- A map that takes translation by `v` to an isometry takes multiples to powers. -/
theorem apply_add_intCast_mul {f : ℂ → UpperHalfSpace} {T : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : ∀ w, f (w + v) = T (f w)) (j : ℤ) (w : ℂ) : f (w + j * v) = (T ^ j) (f w) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ), zpow_one_add, IsometryEquiv.mul_apply, ← ih, ← hf]
    push_cast
    ring_nf
  | pred n ih =>
    have e : w + ((-n : ℤ) : ℂ) * v = w + ((-n - 1 : ℤ) : ℂ) * v + v := by push_cast; ring
    rw [e, hf] at ih
    apply T.injective
    rw [ih, ← IsometryEquiv.mul_apply, ← zpow_one_add, add_sub_cancel]

/-- If the translations of the coordinates by `u` and `v` are the action of `m` and `l`, then those
by the lattice are the action of the group that they generate. -/
theorem zpow_mul_zpow_of_forall
    (hm : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + u) = (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x))
    (hl : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + v) = (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x))
    {x : ℝ × ℂ} (hx : x ∈ tubeDomain R) (i j : ℤ) :
    ψ (x.1, x.2 + (i * u + j * v)) =
      ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) := by
  have hl := apply_add_intCast_mul (f := fun w => ψ (x.1, w))
    (fun w => hl (x.1, w) ⟨hx.1, trivial⟩) j x.2
  have hm := apply_add_intCast_mul (f := fun w => ψ (x.1, w))
    (fun w => hm (x.1, w) ⟨hx.1, trivial⟩) i (x.2 + j * v)
  rw [add_comm (i * u : ℂ), ← add_assoc]
  refine hm.trans ?_
  simp only [hl]
  rfl

/-- If translation of the coordinates by `w` is the action of `γ`, then the holonomy of `γ` is the
translation by `w` along the geodesic. -/
theorem hol_apply_of_forall {γ : S.Γ} {w : ℂ} (hψ : IsOpenEmbedding ((tubeDomain R).domRestrict ψ))
    (hdev : ∀ x ∈ tubeDomain R, P.dev (ψ x) = g • tubePoint x.1 x.2)
    (hγ : ∀ x ∈ tubeDomain R, ψ (x.1, x.2 + w) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x))
    (hR : 0 < R) (p : UpperHalfSpace) : P.hol γ (g • p) = g • UpperHalfSpace.axial w p := by
  have hopen : IsOpen (P.dev '' (ψ '' tubeDomain R)) :=
    (isLocalHomeomorph_dev P).isOpenMap _ (by simpa [image_eq_range] using hψ.isOpen_range)
  have hne : (P.dev '' (ψ '' tubeDomain R)).Nonempty :=
    (((nonempty_Ioo.2 hR).prod univ_nonempty).image _).image _
  have e := UpperHalfSpace.isometryEquiv_eq_of_eqOn hopen hne (g := P.hol γ)
    (h := moebius (g * affineMatrix w 0 * g⁻¹)) (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h1 : P.dev (ψ (x.1, x.2 + w)) = P.hol γ (P.dev (ψ x)) := by
        rw [hγ x hx]
        exact P.dev_apply γ (ψ x)
      rw [← h1, hdev (x.1, x.2 + w) ⟨hx.1, trivial⟩, hdev x hx]
      show g • tubePoint x.1 (x.2 + w) = (g * affineMatrix w 0 * g⁻¹) • g • tubePoint x.1 x.2
      rw [mul_smul, inv_smul_smul, mul_smul, ← axial_eq_affineMatrix_smul, axial_tubePoint])
  rw [e]
  show (g * affineMatrix w 0 * g⁻¹) • g • p = _
  rw [mul_smul, inv_smul_smul, mul_smul, axial_eq_affineMatrix_smul]

/-- If translation of the coordinates by `w` is the action of `γ`, then `γ` keeps the parts of the
image. -/
theorem image_of_forall {γ : S.Γ} {w : ℂ} {r : ℝ}
    (hγ : ∀ x ∈ tubeDomain r, ψ (x.1, x.2 + w) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x)) :
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' tubeDomain r) = ψ '' tubeDomain r := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(x.1, x.2 + w), ⟨hx.1, trivial⟩, hγ x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨(x.1, x.2 - w), ⟨hx.1, trivial⟩, rfl⟩, ?_⟩
    rw [← hγ (x.1, x.2 - w) ⟨hx.1, trivial⟩]
    simp

namespace IsTubeChart

variable (h : IsTubeChart P m l g u v R ψ)

include h

/-- A chart of a smaller tube. -/
theorem mono {R' : ℝ} (h0 : 0 < R') (hR : R' ≤ R) : IsTubeChart P m l g u v R' ψ where
  pos := h0
  continuousOn := h.continuousOn.mono (tubeDomain_mono hR)
  dev_apply x hx := h.dev_apply x (tubeDomain_mono hR hx)
  left x hx := h.left x (tubeDomain_mono hR hx)
  right x hx := h.right x (tubeDomain_mono hR hx)
  injOn := h.injOn.mono (tubeDomain_mono hR)

/-- A chart is equivariant for the group of the end. -/
theorem zpow_mul_zpow {x : ℝ × ℂ} (hx : x ∈ tubeDomain R) (i j : ℤ) :
    ψ (x.1, x.2 + (i * u + j * v)) =
      ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ x) :=
  zpow_mul_zpow_of_forall h.left h.right hx i j

/-- A chart is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding ((tubeDomain R).domRestrict ψ) := by
  have hc : Continuous ((tubeDomain R).domRestrict ψ) :=
    continuousOn_iff_continuous_domRestrict.1 h.continuousOn
  have hcomp : IsLocalHomeomorph (P.dev ∘ (tubeDomain R).domRestrict ψ) := by
    have h1 : IsLocalHomeomorph ((tubeDomain R).domRestrict fun x => tubePoint x.1 x.2) := by
      rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
      exact (isCoveringMapOn_tubePoint R).isLocalHomeomorphOn.mono
        fun x _ => tubePoint_mem_deletedTube x.2
    have e : P.dev ∘ (tubeDomain R).domRestrict ψ =
        moebius g ∘ (tubeDomain R).domRestrict fun x => tubePoint x.1 x.2 :=
      funext fun x => h.dev_apply x.1 x.2
    rw [e]
    exact (moebius g).toHomeomorph.isLocalHomeomorph.comp h1
  exact (hcomp.of_comp (isLocalHomeomorph_dev P) hc).isOpenEmbedding_of_injective
    (injOn_iff_injective.1 h.injOn)

/-- The holonomy of the first generator. -/
theorem hol_left (p : UpperHalfSpace) : P.hol m (g • p) = g • UpperHalfSpace.axial u p :=
  hol_apply_of_forall h.isOpenEmbedding h.dev_apply h.left h.pos p

/-- The holonomy of the second generator. -/
theorem hol_right (p : UpperHalfSpace) : P.hol l (g • p) = g • UpperHalfSpace.axial v p :=
  hol_apply_of_forall h.isOpenEmbedding h.dev_apply h.right h.pos p

/-- The distance from the geodesic at a point of the chart. -/
theorem axisRatio_apply {x : ℝ × ℂ} (hx : x ∈ tubeDomain R) :
    axisRatio P g (ψ x) = Real.sinh x.1 := by
  rw [axisRatio, h.dev_apply x hx, inv_smul_smul, norm_tubePoint_z hx.1.1,
    mul_div_cancel_right₀ _ (tubePoint _ _).t_pos.ne']

/-- The group of the end keeps the distance from the geodesic. -/
theorem axisRatio_zpow_mul_zpow (i j : ℤ) (p : UpperHalfSpace) :
    axisRatio P g (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      axisRatio P g p :=
  Links5.ConeDeformation.axisRatio_zpow_mul_zpow h.hol_left h.hol_right i j p

/-- The part of a chart near the geodesic misses a horosphere that is developed off the geodesic. -/
theorem exists_forall_height_ne {g₀ : SL(2, ℂ)} {a b : ℂ} (hc : IsCuspFrame S m l g₀ a b) {T : ℝ}
    (hT : 0 < T) (hdev : ∀ p, height g₀ p = T → (g⁻¹ • P.dev p).z ≠ 0) :
    ∃ δ > 0, δ ≤ R ∧ ∀ x ∈ tubeDomain δ, height g₀ (ψ x) ≠ T := by
  obtain ⟨C, hC, hCT⟩ := hc.exists_pos_bound (f := axisRatio P g) (d := T) hT
    (continuous_axisRatio P g).continuousOn
    (fun p hp => div_pos (norm_pos_iff.2 (hdev p (le_antisymm hp.2 hp.1))) (UpperHalfSpace.t_pos _))
    h.axisRatio_zpow_mul_zpow
  refine ⟨min R (Real.arsinh C), lt_min h.pos (Real.arsinh_pos_iff.2 hC), min_le_left _ _,
    fun x hx hxT => ?_⟩
  have h1 := hCT (ψ x) ⟨hxT.ge, hxT.le⟩
  rw [h.axisRatio_apply ⟨⟨hx.1.1, hx.1.2.trans_le (min_le_left _ _)⟩, trivial⟩,
    ← Real.arsinh_le_arsinh, Real.arsinh_sinh] at h1
  exact (hx.1.2.trans_le (min_le_right _ _)).not_ge h1

/-- The parts of a chart are connected. -/
theorem isPreconnected_image {r : ℝ} (hr : r ≤ R) : IsPreconnected (ψ '' tubeDomain r) :=
  (isPreconnected_tubeDomain r).image _ (h.continuousOn.mono (tubeDomain_mono hr))

/-- The group of the end keeps the parts of a chart. -/
theorem image_left {r : ℝ} (hr : r ≤ R) :
    (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' tubeDomain r) = ψ '' tubeDomain r :=
  image_of_forall fun x hx => h.left x (tubeDomain_mono hr hx)

/-- The group of the end keeps the parts of a chart. -/
theorem image_right {r : ℝ} (hr : r ≤ R) :
    (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' tubeDomain r) = ψ '' tubeDomain r :=
  image_of_forall fun x hx => h.right x (tubeDomain_mono hr hx)

/-- The image of a chart is developed onto the deleted tube. -/
theorem image_dev : P.dev '' (ψ '' tubeDomain R) =
    Metric.thickening R ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) \
      ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) := by
  rw [← image_smul_deletedTube, ← image_tubePoint, image_image, image_image]
  exact image_congr h.dev_apply

/-- A chart is a homeomorphism onto its image. -/
theorem exists_homeomorph :
    ∃ e : tubeDomain R ≃ₜ (ψ '' tubeDomain R : Set UpperHalfSpace), ∀ x, (e x : UpperHalfSpace) =
      ψ x :=
  ⟨h.isOpenEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [image_eq_range]; rfl)), fun _ => rfl⟩

/-- The developing map covers the deleted tube by the image of a chart. -/
theorem isCoveringMapOn :
    IsCoveringMapOn ((ψ '' tubeDomain R).domRestrict P.dev) (P.dev '' (ψ '' tubeDomain R)) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph
  have h1 := (isCoveringMapOn_tubePoint R).homeomorph_comp (moebius g).toHomeomorph
  have h2 : (moebius g).toHomeomorph ∘ ((tubeDomain R).domRestrict fun x => tubePoint x.1 x.2) =
      (ψ '' tubeDomain R).domRestrict P.dev ∘ e := funext fun x => by
    show g • tubePoint x.1.1 x.1.2 = P.dev (e x)
    rw [he, h.dev_apply x.1 x.2]
  rw [h2, IsCoveringMapOn.comp_homeomorph_iff] at h1
  have h3 : P.dev '' (ψ '' tubeDomain R) = (moebius g).toHomeomorph.symm ⁻¹' deletedTube R := by
    rw [h.image_dev, ← image_smul_deletedTube]
    exact (moebius g).toHomeomorph.image_eq_preimage_symm _
  rw [h3]
  exact h1

/-- The logarithm of the developed point in a chart. -/
theorem exists_log : ∃ ζ : UpperHalfSpace → ℂ, ContinuousOn ζ (ψ '' tubeDomain R) ∧
    ∀ x ∈ tubeDomain R, ζ (ψ x) = (tubeLog x).1 := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph
  refine ⟨fun p => if hp : p ∈ ψ '' tubeDomain R then (tubeLog (e.symm ⟨p, hp⟩)).1 else 0, ?_,
    fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 := continuous_fst.comp ((isEmbedding_tubeLog R).continuous.comp e.symm.continuous)
    convert h1 using 1
    exact funext fun p => dif_pos p.2
  · have h1 : (⟨ψ x, mem_image_of_mem _ hx⟩ : (ψ '' tubeDomain R : Set UpperHalfSpace)) =
        e ⟨x, hx⟩ := Subtype.ext (he ⟨x, hx⟩).symm
    beta_reduce
    rw [dif_pos (mem_image_of_mem _ hx), h1, e.symm_apply_apply]

/-- **A chart all of whose parts near the geodesic are neighbourhoods of the cusp gives a tube
end.** -/
theorem isTubeEnd {g₀ : SL(2, ℂ)} {a b : ℂ} (hc : IsCuspFrame S m l g₀ a b)
    (hH : ∀ r ∈ Ioc 0 R, ∃ T, {p | T < height g₀ p} ⊆ ψ '' tubeDomain r) :
    P.IsTubeEnd m l u v := by
  obtain ⟨T₀, hT₀⟩ := hH R ⟨h.pos, le_rfl⟩
  have hT : 0 < max T₀ 0 + 1 := by positivity
  obtain ⟨δ, hδ, hδR, hδT⟩ := h.exists_forall_height_ne hc hT fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hT₀ (show T₀ < height g₀ p by linarith [le_max_left T₀ 0])
    rw [h.dev_apply x hx, inv_smul_smul]
    exact (tubePoint_mem_deletedTube hx).1
  have h' := h.mono hδ hδR
  obtain ⟨T₁, hT₁⟩ := hH δ ⟨hδ, hδR⟩
  have hlow : ψ '' tubeDomain δ ⊆ {p | max T₀ 0 + 1 < height g₀ p} := by
    have hp : g₀ • UpperHalfSpace.mk 0 (max T₁ (max T₀ 0 + 1) + 1) (by positivity) ∈
        {p | max T₁ (max T₀ 0 + 1) < height g₀ p} := by
      show _ < height g₀ _
      rw [height_smul]
      exact lt_add_one _
    refine subset_of_disjoint_horosphere (h.isPreconnected_image hδR) ?_
      (hT₁ (setOf_lt_height_subset g₀ (le_max_left _ _) hp))
      (setOf_lt_height_subset g₀ (le_max_right _ _) hp)
    rintro _ ⟨x, hx, rfl⟩
    exact hδT x hx
  obtain ⟨ζ, hζ, hζx⟩ := h'.exists_log
  have hT₁' : 0 < max T₁ 1 := by positivity
  refine ⟨g₀ * dilationMatrix _ hT, g₀ * dilationMatrix _ hT₁', g, δ, ψ '' tubeDomain δ, ζ, ?_, ?_,
    h.image_left hδR, h.image_right hδR, h'.image_dev, h'.isCoveringMapOn,
    fun p => ⟨h.hol_left p, h.hol_right p⟩, hζ, ?_, ?_⟩
  · rw [horoball_eq_setOf_lt]
    exact (setOf_lt_height_subset g₀ (le_max_left _ _)).trans hT₁
  · rwa [horoball_eq_setOf_lt]
  · rintro _ ⟨x, hx, rfl⟩
    rw [h'.dev_apply x hx, inv_smul_smul, hζx x hx]
    exact (exp_tubeLog hx.1.1 x.2).symm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← h'.left x hx, ← h'.right x hx, hζx x hx, hζx (x.1, x.2 + u) ⟨hx.1, trivial⟩,
      hζx (x.1, x.2 + v) ⟨hx.1, trivial⟩]
    exact ⟨by simp only [tubeLog]; ring, by simp only [tubeLog]; ring⟩

end IsTubeChart

end Links5.ConeDeformation

end
