import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellMinimal
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellSeparation
import Canon.Other.Proofs.Lemmas.Topology.ClopenPiece

/-!
# An annulus across the image of a shell

An open embedding of the cylindrical shell into a smooth 3-manifold which is regular away from the
middle has on its image a smooth function with regular zeros that is the radius less three halves
away from the middle, negative at the inner end and positive at the outer one, whose zeros are a
connected surface with connected sides and with the fundamental group of the image.

## Main results

* `Canon.Smoothing.exists_endAnnulus`: that function.
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SecondCountableTopology N] {e : E3 → N}
  (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

variable (hreg : ∀ x ∈ shellCylinder, 1 ≤ |x 0| → x ∈ regularSet e)
include hreg

/-- The image of a shell regular away from the middle has an annular level with the fundamental
group of the image, connected, with connected sides. -/
theorem exists_endAnnulus : ∃ H : N → ℝ,
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellCylinder) ∧
    (∀ y ∈ e '' shellCylinder, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) ∧
    (∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ shellCylinder,
      (cylinderRadius x ≤ 1 + δ → H (e x) < 0) ∧ (2 - δ ≤ cylinderRadius x → 0 < H (e x))) ∧
    IsConnected (shellZeros e H) ∧
    IsConnected {y ∈ e '' shellCylinder | H y < 0} ∧
    IsConnected {y ∈ e '' shellCylinder | 0 < H y} ∧
    ∀ s, Bijective (FundamentalGroup.map
      (⟨inclusion (fun _ hy => hy.1), continuous_inclusion _⟩ :
        C(shellZeros e H, e '' shellCylinder)) s) := by
  obtain ⟨H₀, h₀, hdisc⟩ := exists_isShellLevel_minimal he hreg
  obtain ⟨c, hc, hcW, hsign, hc0, -⟩ := h₀.exists_middleSlab he
  have hinj := injective_of_level_slab
    (h₀.smooth.continuousOn.mono (image_mono inter_subset_right))
    (isOpen_image_middle he) hc hcW hsign hc0 hdisc
  obtain ⟨H, h, ⟨A, hA, hZ⟩, hconn, hneg, hpos⟩ := h₀.exists_separated he
  obtain ⟨Φ, -, hΦ, -⟩ := h.exists_squeeze he
  have htransfer : ∀ P : ℝ → Prop, IsConnected {y | y ∈ e '' shellMiddle ∧ P (H y)} →
      IsConnected {y ∈ e '' shellCylinder | P (H y)} := fun P hP => by
    have hP' : IsConnected {y : e '' shellMiddle | P (H y)} := by
      refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
      · obtain ⟨y, hy, hy'⟩ := hP.nonempty
        exact ⟨⟨y, hy⟩, hy'⟩
      · convert hP.isPreconnected using 1
        ext y
        exact ⟨fun ⟨w, hw, hwy⟩ => hwy ▸ ⟨w.2, hw⟩, fun ⟨hy, hy'⟩ => ⟨⟨y, hy⟩, hy', rfl⟩⟩
    have hpre := (hP'.image Φ.symm Φ.symm.continuous.continuousOn).image Subtype.val
      continuous_subtype_val.continuousOn
    convert hpre using 1
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, ⟨Φ ⟨y, hy⟩, show P (H (Φ ⟨y, hy⟩ : N)) by rwa [hΦ],
        Φ.symm_apply_apply _⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(Φ.symm w).2, ?_⟩
      rwa [← hΦ, Φ.apply_symm_apply]
  obtain ⟨τ, hτ1, hτ2, hslab⟩ := h.slab
  refine ⟨H, h.smooth, h.regular, fun x hx hx0 => hslab x hx (hτ2.le.trans hx0), h.ends,
    htransfer (· = 0) hconn, htransfer (· < 0) hneg, htransfer (0 < ·) hpos, fun s => ?_⟩
  let φ : shellZeros e H ≃ₜ {y | y ∈ e '' shellMiddle ∧ H y = 0} :=
    { toFun := fun y => ⟨Φ ⟨y, y.2.1⟩, (Φ ⟨y, y.2.1⟩).2, (hΦ _).trans y.2.2⟩
      invFun := fun y => ⟨Φ.symm ⟨y, y.2.1⟩, (Φ.symm ⟨y, y.2.1⟩).2, by
        rw [← hΦ, Φ.apply_symm_apply]
        exact y.2.2⟩
      left_inv := fun y => Subtype.ext (congrArg (fun w : e '' shellCylinder => (w : N))
        (Φ.symm_apply_apply ⟨y, y.2.1⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun w : e '' shellMiddle => (w : N))
        (Φ.apply_symm_apply ⟨y, y.2.1⟩))
      continuous_toFun := (continuous_subtype_val.comp
        (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  set i : C(shellZeros e H, e '' shellCylinder) :=
    ⟨inclusion (fun _ hy => hy.1), continuous_inclusion _⟩
  have hΦb := fundamentalGroup_map_bijective_of_homeomorph Φ (i s)
  refine (Bijective.of_comp_iff' hΦb _).1 ?_
  obtain ⟨f, hf⟩ := exists_homotopyEquiv_meridian he (t₀ := (τ + 2) / 2)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hfZ : ∀ z, (f.toFun z : N) ∈ {y | y ∈ e '' shellMiddle ∧ H y = 0} := fun z =>
    ⟨(f.toFun z).2, by
      rw [hf, hslab _ (shellPoint_mem z (by norm_num) (by norm_num))
        (by rw [shellPoint_apply_zero]; exact le_trans (by linarith) (le_abs_self _)),
        cylinderRadius_shellPoint (by norm_num), sub_self]⟩
  have := h.locallyPathConnectedSpace_middle he
  have : ConnectedSpace {y | y ∈ e '' shellMiddle ∧ H y = 0} := Subtype.connectedSpace hconn
  have : PathConnectedSpace {y | y ∈ e '' shellMiddle ∧ H y = 0} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb := (fundamentalGroup_map_bijective_of_isClopen (fun _ hy => hy.1) (fun _ hy => hy.1)
    hinj hA hZ f hfZ 1 (φ s)).comp
    (fundamentalGroup_map_bijective_of_homeomorph φ s)
  refine (congrArg Bijective (funext fun p => ?_)).mp hb
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  rfl

end Canon.Smoothing
