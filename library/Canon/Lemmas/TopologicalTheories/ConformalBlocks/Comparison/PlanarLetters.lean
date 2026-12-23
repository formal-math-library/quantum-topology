/-
Words in the moves of the standard sphere and the motions of the twists in the plane.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarTransfer
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMotions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereRelations
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Bordism.MarkedMorphismComp

/-!
# Words and the motions of their letters

A family of diffeomorphisms of the sphere fixing a neighbourhood of the first standard point is
a family of the plane in the chart opposite it.  The end of a motion whose extension is one of
the standard marked sphere permutes the marks and keeps upward, and the twist at a point is the
end of a motion turning upward at that point alone at constant speed.

## Main definitions and results

* `BordismB.MarkedSurface.IsWord φ`: `φ` is isotopic to a product of twists at points, half twists
  of consecutively numbered points and inverses.
* `BordismB.MarkedSurface.exists_planeFamily`: sphere families in the chart.
* `BordismB.MarkedSurface.Extends.exists_perm`: the converse of `exists_extends`.
* `BordismB.MarkedSurface.exists_turns_motion`: the motions of products of twists at points.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The diffeomorphism of the standard marked sphere is isotopic to a word in the twists at points
and the half twists of consecutively numbered points. -/
inductive IsWord {n : ℕ} [NeZero n] :
    Morphism.MarkedDiffeo (standardSphere n) (standardSphere n) → Prop
  | point (j : Fin n) (k : ℤ) : IsWord (pointTurn n j k)
  | half (hn : 2 ≤ n) (j : Fin n) (hj : (j : ℕ) + 1 < n) : IsWord (halfTurn n hn j)
  | comp {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} :
      IsWord φ → IsWord ψ → IsWord (φ.trans ψ)
  | inv {φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} :
      IsWord φ → IsWord ⟨φ.1.symm, φ.2.symm⟩
  | isotopic {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} :
      Morphism.Isotopic φ ψ → IsWord φ → IsWord ψ

variable {m : ℕ}

/-- **A family of the sphere fixing a neighbourhood of the first point is one of the plane.** -/
theorem exists_planeFamily (Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ψ q.1 q.2)
    {V : Set (ClosedOrientedManifold.sphere 2).carrier} (hV : V ∈ 𝓝 (standardPoint (m + 1) 0))
    (hfix : ∀ τ, ∀ p ∈ V, Ψ τ p = p) :
    ∃ F, IsPlaneFamily F ∧
      ∀ τ z, Ψ τ (equatorChart Real.pi z) = equatorChart Real.pi (F τ z) := by
  set e := equatorChart Real.pi
  have hemb := isOpenEmbedding_equatorChart Real.pi
  obtain ⟨U, hUV, hU, hU0⟩ := mem_nhds_iff.1 hV
  have hstay : ∀ (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier),
      f (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 → ∀ z,
        ⟪Surface.equatorPoint Real.pi, (f (e z)).1⟫ ≠ -1 := fun f hf z => by
    rcases eq_standardPoint_zero_or_mem_range m (f (e z)) with h | ⟨w, hw⟩
    · exact absurd ⟨z, f.injective (h.trans hf.symm)⟩ (standardPoint_zero_notMem_range m)
    · rw [← hw]
      exact inner_chartVec_ne _ _
  have hp0 : ∀ τ, Ψ τ (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 := fun τ =>
    hfix τ _ (hUV hU0)
  have hp0' : ∀ τ, (Ψ τ).symm (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 := fun τ => by
    conv_lhs => rw [← hp0 τ]
    exact (Ψ τ).symm_apply_apply _
  have hsymm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (Ψ q.1).symm q.2 := fun q =>
    Manifold.contMDiffAt_symm_family hΨ (t := q.1) (y := q.2) BoundarylessManifold.isInteriorPoint
  have hback : ∀ p : (ClosedOrientedManifold.sphere 2).carrier,
      ⟪Surface.equatorPoint Real.pi, p.1⟫ ≠ -1 → e (equatorCoord Real.pi p.1) = p := fun p h =>
    Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 p.2) h)
  have hsm : ∀ (Θ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Θ q.1 q.2) →
      (∀ τ, Θ τ (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) →
      ContDiff ℝ ∞ fun q : ℝ × ℂ => equatorCoord Real.pi (Θ q.1 (e q.2)).1 := fun Θ hΘ hΘ0 =>
    contDiff_iff_contDiffAt.2 fun q => by
      have hi : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun q : ℝ × ℂ => (q.1, e q.2)) :=
        (contDiff_fst.contMDiff).prodMk ((contMDiff_equatorChart _).comp contDiff_snd.contMDiff)
      have hc : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
          fun q : ℝ × ℂ => (Θ q.1 (e q.2)).1 :=
        (contMDiff_coe_sphere (n := 2) (m := ∞)).comp (hΘ.comp hi)
      exact (contDiffAt_equatorCoord (hstay (Θ q.1) (hΘ0 q.1) q.2)).comp (g := equatorCoord Real.pi)
        (f := fun q : ℝ × ℂ => (Θ q.1 (e q.2)).1) q hc.contDiff.contDiffAt
  obtain ⟨R, hR⟩ : ∃ R, ∀ z : ℂ, R ≤ ‖z‖ → e z ∈ U := by
    have hK : IsCompact (e ⁻¹' Uᶜ) := by
      refine hemb.isEmbedding.isCompact_iff.2 ?_
      rw [image_preimage_eq_inter_range, inter_eq_left.2]
      · exact hU.isClosed_compl.isCompact
      · intro p hp
        exact (eq_standardPoint_zero_or_mem_range m p).resolve_left fun h => hp (h ▸ hU0)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact ⟨R + 1, fun z hz => by
      by_contra h
      linarith [hR z h]⟩
  refine ⟨fun τ z => equatorCoord Real.pi (Ψ τ (e z)).1, ⟨hsm Ψ hΨ hp0,
    ⟨fun τ z => equatorCoord Real.pi ((Ψ τ).symm (e z)).1, hsm (fun τ => (Ψ τ).symm) hsymm hp0',
      fun τ z => ?_, fun τ z => ?_⟩, R, fun τ z hz => ?_⟩,
    fun τ z => (hback _ (hstay _ (hp0 τ) z)).symm⟩
  · show equatorCoord Real.pi ((Ψ τ).symm (e (equatorCoord Real.pi (Ψ τ (e z)).1))).1 = z
    rw [hback _ (hstay _ (hp0 τ) z), Diffeomorph.symm_apply_apply]
    exact equatorCoord_chartVec _ z
  · show equatorCoord Real.pi (Ψ τ (e (equatorCoord Real.pi ((Ψ τ).symm (e z)).1))).1 = z
    rw [hback _ (hstay _ (hp0' τ) z), Diffeomorph.apply_symm_apply]
    exact equatorCoord_chartVec _ z
  · rw [hfix τ _ (hUV (hR z hz))]
    exact equatorCoord_chartVec _ z

/-- A sphere family starting at the identity gives a motion starting at the identity. -/
theorem planeFamily_zero {F : ℝ → ℂ → ℂ}
    {Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (h : ∀ τ z, Ψ τ (equatorChart Real.pi z) = equatorChart Real.pi (F τ z))
    (h0 : ∀ p, Ψ 0 p = p) (z : ℂ) : F 0 z = z :=
  injective_equatorChart Real.pi ((h 0 z).symm.trans (h0 _))

/-- **A diffeomorphism of the standard marked sphere carries the north vector of a point to a
positive multiple of that of the image.** -/
theorem exists_smul_mfderiv_standardVector {n : ℕ}
    (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)) {j l : Fin n}
    (hp : φ.1 (standardPoint n j) = standardPoint n l) :
    ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 2) (𝓡 2) φ.1 (standardPoint n j) (standardVector n j) :
      EuclideanSpace ℝ (Fin 2)) = r • (standardVector n l : EuclideanSpace ℝ (Fin 2)) := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) φ.1 (standardPoint n j)
  have hray := @standardSphere_ray_numbering n
  obtain ⟨hp', h⟩ := φ.2.ray_eq (standardNumbering n j)
  have h' := ((Morphism.ray_congr (standardSphere n) hp hp'
    (standardNumbering n l).2).symm.trans h).trans
      ((congrArg (Module.Ray.map _) (hray j)).trans (Module.Ray.map_apply _ _ _))
  have hsame : SameRay ℝ (T (standardVector n j)) (standardVector n l : EuclideanSpace ℝ (Fin 2)) :=
    ((ray_eq_iff _ _).1 ((hray l).symm.trans h')).symm
  let ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := φ.1
  let T' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) ψ.symm (ψ (standardPoint n j))
  have hT' : ∀ u, T' (T u) = u := fun u => by
    refine ((mfderiv_comp_apply (standardPoint n j)
      (ψ.symm.mdifferentiable Morphism.infty_ne_zero _)
      (ψ.mdifferentiable Morphism.infty_ne_zero _) u).symm).trans ?_
    rw [show (⇑ψ.symm ∘ ⇑ψ) = id from funext fun y => ψ.symm_apply_apply y, mfderiv_id]
    rfl
  obtain ⟨r, s, hr, hs, hrs⟩ := hsame.exists_pos
    (fun h0 => standardVector_ne_zero n j ((hT' _).symm.trans ((congrArg T' h0).trans T'.map_zero)))
    (standardVector_ne_zero n l)
  refine ⟨s / r, by positivity, ?_⟩
  have h1 : r⁻¹ • (r • T (standardVector n j)) =
      (s / r) • (standardVector n l : EuclideanSpace ℝ (Fin 2)) := by
    rw [hrs, div_eq_inv_mul]
    exact smul_smul (α := EuclideanSpace ℝ (Fin 2)) r⁻¹ s (standardVector n l)
  rwa [inv_smul_smul₀ hr.ne'] at h1

/-- **The map in the chart of a diffeomorphism of the standard marked sphere permutes the marks
and keeps upward.** -/
theorem Extends.exists_perm
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))} {f : ℂ → ℂ}
    (hφ : Extends φ f) (hf : ∀ k, DifferentiableAt ℝ f (markPoint m k)) :
    ∃ σ : _root_.Equiv.Perm (Fin m),
      Carries (markPoint m) (fun k => markPoint m (σ k)) (fun _ => 0) f := by
  have hmem : ∀ k : Fin m, ∃ l : Fin m, f (markPoint m k) = markPoint m l := fun k => by
    obtain ⟨l, -, hl⟩ := Finset.mem_map.1 ((φ.2.apply_mem_points_iff _).2
      (Finset.mem_map.2 ⟨k.succ, Finset.mem_univ _, rfl⟩ :
        standardPoint (m + 1) k.succ ∈ standardPoints (m + 1)))
    change standardPoint (m + 1) l = φ.1 (standardPoint (m + 1) k.succ) at hl
    induction l using Fin.cases with
    | zero =>
      exact absurd (standardPoint_injective _ (φ.1.injective (hφ.1.trans hl)))
        (Fin.succ_ne_zero k).symm
    | succ l =>
      refine ⟨l, injective_equatorChart Real.pi ?_⟩
      rw [← hφ.2, equatorChart_markPoint, equatorChart_markPoint]
      exact hl.symm
  choose σ hσ using hmem
  have hinj : Function.Injective σ := fun k l h => by
    have h' : φ.1 (equatorChart Real.pi (markPoint m k)) =
        φ.1 (equatorChart Real.pi (markPoint m l)) := by rw [hφ.2, hφ.2, hσ, hσ, h]
    rw [equatorChart_markPoint, equatorChart_markPoint] at h'
    exact Fin.succ_injective _ (standardPoint_injective _ (φ.1.injective h'))
  refine ⟨_root_.Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
    fun k => ⟨hσ k, ?_⟩⟩
  set v : EuclideanSpace ℝ (Fin 2) := standardVector (m + 1) k.succ with hv
  set w : EuclideanSpace ℝ (Fin 2) := standardVector (m + 1) (σ k).succ with hw
  obtain ⟨a, ha, hna⟩ := exists_mfderiv_equatorChart_I k.succ Real.pi _ (equatorChart_markPoint k)
  obtain ⟨b, hb, hnb⟩ :=
    exists_mfderiv_equatorChart_I (σ k).succ Real.pi _ (equatorChart_markPoint (σ k))
  have hp : φ.1 (standardPoint (m + 1) k.succ) = standardPoint (m + 1) (σ k).succ := by
    rw [← equatorChart_markPoint, hφ.2, hσ, equatorChart_markPoint]
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) φ.1 (standardPoint (m + 1) k.succ)
  obtain ⟨r, hr, hrw⟩ := exists_smul_mfderiv_standardVector φ hp
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart Real.pi) (markPoint m (σ k))
  have hA : A (fderiv ℝ f (markPoint m k) Complex.I) = a • T v := by
    have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => φ.1 (equatorChart Real.pi z)) (markPoint m k)
        Complex.I : EuclideanSpace ℝ (Fin 2)) = a • T v := by
      refine (mfderiv_comp_apply (markPoint m k) (φ.1.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_equatorChart Real.pi).mdifferentiableAt (by simp)) Complex.I).trans ?_
      rw [equatorChart_markPoint]
      exact (congrArg T hna).trans (T.map_smul a v)
    rw [← e1, show (fun z => φ.1 (equatorChart Real.pi z)) = equatorChart Real.pi ∘ f from
      funext hφ.2]
    exact (mfderiv_equatorChart_comp_apply Real.pi (hf k).hasFDerivAt (hσ k) Complex.I).symm
  refine ⟨a * r / b, by positivity,
    (bijective_mfderiv_equatorChart Real.pi (markPoint m (σ k))).1 ?_⟩
  show A _ = A _
  rw [hA]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [A.map_smul, show A Complex.I = b • w from hnb, smul_smul, div_mul_cancel₀ _ hb.ne',
    mul_smul]
  exact congrArg (a • ·) hrw

/-- The final angles of a motion whose end extends are full turns. -/
theorem Extends.exists_perm_angle
    {φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    {F : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ} (hF : IsMotion (markPoint m) F a)
    (hφ : Extends φ (F 1)) :
    ∃ σ : _root_.Equiv.Perm (Fin m), (∀ k, F 1 (markPoint m k) = markPoint m (σ k)) ∧
      ∀ k, Complex.exp ((a k 1 : ℂ) * Complex.I) = 1 := by
  obtain ⟨σ, hσ⟩ := hφ.exists_perm fun k => hF.differentiable 1 _
  refine ⟨σ, fun k => (hσ k).1, fun k => ?_⟩
  obtain ⟨-, c, hc, h⟩ := hσ k
  obtain ⟨-, d, hd, h'⟩ := hF.carries 1 k
  rw [h] at h'
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h'
  have hn := congrArg norm h'
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hd.le, mul_one, mul_one] at hn
  subst hn
  have h2 := smul_right_injective ℂ hc.ne' h'
  have h3 : Complex.exp ((a k 1 : ℂ) * Complex.I) * Complex.I = 1 * Complex.I := by
    rw [one_mul]
    exact h2.symm
  exact mul_right_cancel₀ Complex.I_ne_zero h3

/-- The angle of a standard point after the first, seen from the opposite point. -/
theorem cos_half_standardAngle_ne {m : ℕ} (k : Fin m) :
    Real.cos ((standardAngle (m + 1) k.succ - Real.pi) / 2) ≠ 0 := by
  have h1 : 0 < standardAngle (m + 1) k.succ := by
    rw [standardAngle]
    exact div_pos (mul_pos Real.two_pi_pos (by simp; positivity)) (by positivity)
  have h2 : standardAngle (m + 1) k.succ < 2 * Real.pi := by
    rw [standardAngle, div_lt_iff₀ (by positivity)]
    have : (((k.succ : Fin (m + 1)) : ℕ) : ℝ) < (m + 1 : ℕ) := by
      exact_mod_cast (k.succ : Fin (m + 1)).is_lt
    nlinarith [Real.pi_pos]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

/-- The change of centre undoes the opposite change. -/
theorem equatorMobius_equatorMobius_neg (x : ℝ) {w : ℂ} (h : 1 - ((-x : ℝ) : ℂ) * w ≠ 0) :
    equatorMobius x (equatorMobius (-x) w) = w := by
  have hsq : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    have : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  push_cast at h
  have h' : 1 + w * (x : ℂ) ≠ 0 := by
    contrapose! h
    linear_combination h
  have e1 : 1 - (x : ℂ) * ((w - x) / (1 + w * x)) = (1 + (x : ℂ) ^ 2) / (1 + w * x) := by
    rw [eq_div_iff h', sub_mul, mul_assoc, div_mul_cancel₀ _ h']
    ring
  have e2 : (w - (x : ℂ)) / (1 + w * x) + x = w * (1 + (x : ℂ) ^ 2) / (1 + w * x) := by
    rw [eq_div_iff h', add_mul, div_mul_cancel₀ _ h']
    ring
  rw [equatorMobius, equatorMobius]
  push_cast
  rw [show (w + -(x : ℂ)) / (1 - -(x : ℂ) * w) = (w - x) / (1 + w * x) by ring_nf, e1, e2,
    div_div_div_cancel_right₀ h', mul_div_cancel_right₀ _ hsq]

/-- At its own mark the turn of a small cap is the multiplication by a unit number. -/
theorem hasFDerivAt_pointCap {m : ℕ} (k : Fin m) (c : ℝ) {f : ℂ → ℂ}
    (hf : ∀ w, pointCap (m + 1) k.succ c (equatorChart Real.pi w) = equatorChart Real.pi (f w)) :
    HasFDerivAt f ((1 : ℝ) • ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((c : ℂ) * Complex.I)))
      (markPoint m k) ∧ f (markPoint m k) = markPoint m k := by
  set θ := standardAngle (m + 1) k.succ with hθ
  set x := Real.tan ((θ - Real.pi) / 2) with hx
  have hmark : markPoint m k = (x : ℂ) := rfl
  set E := Complex.exp ((c : ℂ) * Complex.I) with hE
  have hcos := cos_half_standardAngle_ne k
  have hsq : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    have : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hmid : 1 - ((-x : ℝ) : ℂ) * (x : ℂ) ≠ 0 := by
    push_cast
    rwa [neg_mul, sub_neg_eq_add, ← sq]
  -- near the mark the map is the turn read through the change of centre
  have hloc : f =ᶠ[𝓝 (x : ℂ)]
      fun w => equatorMobius x (equatorMobius (-x) w * E) := by
    have hc : Tendsto (fun w : ℂ => equatorMobius (-x) w) (𝓝 (x : ℂ)) (𝓝 0) := by
      have h0 : equatorMobius (-x) (x : ℂ) = 0 := by simp [equatorMobius]
      have h := ((hasDerivAt_equatorMobius hmid).continuousAt.tendsto)
      rwa [h0] at h
    have hc' : Tendsto (fun w : ℂ => equatorMobius (-x) w * E) (𝓝 (x : ℂ)) (𝓝 0) := by
      simpa using hc.mul_const E
    have hne : ∀ᶠ u : ℂ in 𝓝 0, 1 - (x : ℂ) * u ≠ 0 :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp) :
        Tendsto (fun u : ℂ => 1 - (x : ℂ) * u) (𝓝 0) (𝓝 1)).eventually_ne one_ne_zero
    have hcap : ∀ᶠ u : ℂ in 𝓝 0, Real.cos (Real.pi / (4 * (m + 1 : ℕ))) ≤
        ⟪Surface.equatorPoint θ, chartVec θ u⟫ := by
      have h0 : ⟪Surface.equatorPoint θ, chartVec θ 0⟫ = 1 := by simp [inner_chartVec]
      have hlt : Real.cos (Real.pi / (4 * (m + 1 : ℕ))) < 1 := by
        rw [← Real.cos_zero]
        refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (m + 1 : ℕ) := by simp
        nlinarith [Real.pi_pos]
      exact ((continuous_const.inner (contDiff_chartVec θ).continuous).tendsto' 0 1 h0
        ).eventually (Ici_mem_nhds hlt)
    have hden : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), 1 - ((-x : ℝ) : ℂ) * w ≠ 0 :=
      (Continuous.tendsto' (by fun_prop) _ _ rfl :
        Tendsto (fun w : ℂ => 1 - ((-x : ℝ) : ℂ) * w) (𝓝 (x : ℂ)) _).eventually_ne hmid
    filter_upwards [hc.eventually hne, hc'.eventually hne, hc.eventually hcap, hden]
      with w hw hw' hcw hw0
    set u := equatorMobius (-x) w
    have hu : equatorMobius x u = w := equatorMobius_equatorMobius_neg x hw0
    refine injective_equatorChart Real.pi ((hf w).symm.trans (Subtype.ext ?_))
    show (pointCap (m + 1) k.succ c (equatorChart Real.pi w)).1 = chartVec Real.pi _
    rw [pointCap_val]
    show Surface.equatorTurn θ _ (chartVec Real.pi w) = _
    rw [show chartVec Real.pi w = chartVec θ u by
        conv_lhs => rw [← hu]
        rw [← equatorChart_add Real.pi hcos hw, add_sub_cancel],
      equatorTurn_equatorChart, capAngle_of_le (cos_pointRadius (m + 1)) hcw,
      show θ = Real.pi + (θ - Real.pi) by ring, equatorChart_add Real.pi hcos hw']
  have hF0 : f (x : ℂ) = (x : ℂ) := by
    rw [hloc.eq_of_nhds]
    simp [equatorMobius]
  refine ⟨?_, hF0⟩
  rw [hmark, one_smul]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hloc
  have h0 : equatorMobius (-x) (x : ℂ) * E = 0 := by simp [equatorMobius]
  have hD := HasDerivAt.comp_of_eq (x : ℂ)
    (hasDerivAt_equatorMobius (k := x) (z := 0) (by simp))
    ((hasDerivAt_equatorMobius hmid).mul_const E) h0.symm
  refine (hD.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext w
  simp [mul_comm]
  field_simp
  exact .inl trivial

/-- The small cap about a standard point in the chart: near its mark the turn about it, near the
others and near the first point the identity. -/
theorem exists_pointTurn_motion (j : Fin m) (z : ℤ) :
    ∃ F, IsMotion (markPoint m) F (fun k τ => if k = j then 2 * Real.pi * z * τ else 0) ∧
      (∀ τ k, F τ (markPoint m k) = markPoint m k) ∧
      (∀ τ k, HasFDerivAt (F τ) ((1 : ℝ) • ContinuousLinearMap.mul ℝ ℂ (Complex.exp
        (((if k = j then 2 * Real.pi * z * τ else 0 : ℝ) : ℂ) * Complex.I))) (markPoint m k)) ∧
      Extends (pointTurn (m + 1) j.succ z) (F 1) := by
  set θ := standardAngle (m + 1) j.succ with hθ
  have hfixed : ∀ c, ∀ p : (ClosedOrientedManifold.sphere 2).carrier,
      ⟪Surface.equatorPoint θ, p.1⟫ ≤ Real.cos (Real.pi / (2 * (m + 1 : ℕ))) →
        pointCap (m + 1) j.succ c p = p := fun c p hp =>
    Subtype.ext ((pointCap_val _ _ c p).trans (Surface.equatorTurn_of_cos_eq_one
      (by rw [capAngle_of_ge (cos_pointRadius (m + 1)) hp, Real.cos_zero])))
  have hnear : ∀ l : Fin (m + 1), j.succ ≠ l → {p : (ClosedOrientedManifold.sphere 2).carrier |
      ⟪Surface.equatorPoint θ, p.1⟫ < Real.cos (Real.pi / (2 * (m + 1 : ℕ)))} ∈
        𝓝 (standardPoint (m + 1) l) := fun l hl => by
    refine (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).mem_nhds ?_
    show ⟪_, (standardPoint (m + 1) l).1⟫ < _
    rw [standardPoint_val, Surface.inner_equatorPoint]
    have hn : (2 : ℝ) ≤ (m + 1 : ℕ) := by
      exact_mod_cast (by have := j.pos; omega : 2 ≤ m + 1)
    refine (cos_standardAngle_sub_le hl).trans_lt
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
  have hV : ∀ τ : ℝ, ∀ p ∈ {p : (ClosedOrientedManifold.sphere 2).carrier |
      ⟪Surface.equatorPoint θ, p.1⟫ < Real.cos (Real.pi / (2 * (m + 1 : ℕ)))},
        pointCap (m + 1) j.succ (2 * Real.pi * z * τ) p = p := fun τ p hp =>
    hfixed (2 * Real.pi * z * τ) p (Set.mem_ofPred.1 hp).le
  have hsm := contMDiff_pointCap_family (m + 1) j.succ (2 * Real.pi * z)
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := m)
    (fun τ => pointCap (m + 1) j.succ (2 * Real.pi * z * τ)) hsm
    (V := {p : (ClosedOrientedManifold.sphere 2).carrier |
      ⟪Surface.equatorPoint θ, p.1⟫ < Real.cos (Real.pi / (2 * (m + 1 : ℕ)))})
    (hnear 0 (Fin.succ_ne_zero j)) hV
  have hd : ∀ τ k, HasFDerivAt (F τ) ((1 : ℝ) • ContinuousLinearMap.mul ℝ ℂ (Complex.exp
      (((if k = j then 2 * Real.pi * z * τ else 0 : ℝ) : ℂ) * Complex.I))) (markPoint m k) ∧
        F τ (markPoint m k) = markPoint m k := fun τ k => by
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl]
      exact hasFDerivAt_pointCap k _ (hFe τ)
    · rw [if_neg hk]
      have hev : F τ =ᶠ[𝓝 (markPoint m k)] id := by
        have h := ((contMDiff_equatorChart Real.pi).continuous.tendsto' _ _
          (equatorChart_markPoint k)).eventually
            (hnear k.succ fun h => hk (Fin.succ_injective _ h).symm)
        filter_upwards [h] with w hw
        exact injective_equatorChart Real.pi ((hFe τ w).symm.trans (hfixed _ _ (le_of_lt hw)))
      refine ⟨((hasFDerivAt_id _).congr_of_eventuallyEq hev).congr_fderiv ?_, hev.eq_of_nhds⟩
      ext w
      simp
  refine ⟨F, ⟨hF, planeFamily_zero hFe fun p => by rw [mul_zero]; exact pointCap_zero _ _ p,
    fun k => ?_, fun k => by simp, fun τ k => ⟨rfl, 1, one_pos, ?_⟩⟩,
    fun τ k => (hd τ k).2, fun τ k => (hd τ k).1, ?_, fun w => ?_⟩
  · by_cases hk : k = j <;> simp only [hk, if_true, if_false]
    exacts [contDiff_const.mul contDiff_id, contDiff_const]
  · rw [(hd τ k).1.fderiv]
    simp
  · exact pointTurn_apply (m + 1) j.succ 0 z
  · rw [← hFe 1 w, mul_one]
    rfl

/-- **Products of twists at points are the ends of motions with still tracks**, turning upward at
each point by its number of turns. -/
theorem exists_turns_motion (z : Fin m → ℤ) :
    ∃ F, ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsMotion (markPoint m) F (fun k τ => 2 * Real.pi * z k * τ) ∧
      (∀ τ k, F τ (markPoint m k) = markPoint m k) ∧ Extends φ (F 1) ∧ IsWord φ := by
  suffices h : ∀ s : Finset (Fin m), ∃ F,
      ∃ φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      IsMotion (markPoint m) F (fun k τ => if k ∈ s then 2 * Real.pi * z k * τ else 0) ∧
      (∀ τ k, F τ (markPoint m k) = markPoint m k) ∧ Extends φ (F 1) ∧ IsWord φ by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ w => w, pointTurn (m + 1) 0 0, ⟨⟨contDiff_snd, ⟨fun _ w => w, contDiff_snd,
      fun _ _ => rfl, fun _ _ => rfl⟩, 0, fun _ _ _ => rfl⟩, fun _ => rfl,
      fun _ => by simp [contDiff_const], fun _ => by simp, fun τ k => ⟨rfl, 1, one_pos, ?_⟩⟩,
      fun _ _ => rfl, ⟨?_, fun w => ?_⟩, .point 0 0⟩
    · simp
    · exact pointTurn_apply (m + 1) 0 0 0
    · rw [pointTurn_zero]
      rfl
  | insert j s hj ih =>
    obtain ⟨F, φ, hF, hFx, hφ, hw⟩ := ih
    obtain ⟨G, hG, hGx, hGd, hψ⟩ := exists_pointTurn_motion j (z j)
    refine ⟨fun τ w => G τ (F τ w), φ.trans (pointTurn (m + 1) j.succ (z j)),
      ⟨hF.toIsPlaneFamily.comp hG.toIsPlaneFamily,
        fun w => by rw [hF.apply_zero, hG.apply_zero], fun k => ?_, fun k => by simp,
        fun τ k => ?_⟩, fun τ k => (congrArg (G τ) (hFx τ k)).trans (hGx τ k), ⟨?_, fun w => ?_⟩,
      hw.comp (.point _ _)⟩
    · by_cases hk : k ∈ insert j s <;> simp only [hk, if_true, if_false]
      exacts [contDiff_const.mul contDiff_id, contDiff_const]
    · have h := Carries.comp (u := fun k => G τ (F τ (markPoint m k))) (hF.carries τ)
        (fun k => hF.differentiable τ _) (g := G τ)
        (η := fun k => if k = j then 2 * Real.pi * z j * τ else 0) fun k => by
          show G τ (F τ (markPoint m k)) = _ ∧ _
          rw [hFx]
          exact ⟨rfl, 1, one_pos, hGd τ k⟩
      obtain ⟨h1, c, hc, h2⟩ := h k
      refine ⟨rfl, c, hc, h2.trans ?_⟩
      by_cases hk : k = j
      · subst hk
        simp [hj]
      · simp [hk]
    · show (pointTurn (m + 1) j.succ (z j)).1 (φ.1 (standardPoint (m + 1) 0)) = _
      rw [hφ.1]
      exact hψ.1
    · show (pointTurn (m + 1) j.succ (z j)).1 (φ.1 (equatorChart Real.pi w)) = _
      rw [hφ.2]
      exact hψ.2 _

end MarkedSurface

end BordismB
