import Canon.Geometry.Manifold.QuotientNormalBundle
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The normal bundle of a point

For a point `c` of a smooth manifold `M`, seen as the constant map from a one-point manifold `P`,
the tangent subbundle is zero and the total space of the normal bundle is the tangent space
`T_cM`. A map `g : T_cM → M` gives the map `lift g` on that total space; it is a topological
embedding when `g` is, its composite with the quotient map from the pullback of `TM` is smooth
when `g` is, and the differential of this composite is onto exactly where the differential of `g`
is.
-/

namespace Manifold.NormalBundlePoint

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀) (P : Type*) [TopologicalSpace P]
  [ChartedSpace H₀ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold J ∞ M] (c : M)

/-- The constant map to `c`, as a smooth map. -/
abbrev constMap : C^∞⟮I₀, P; J, M⟯ := ContMDiffMap.const c

/-- The trivialization of the tangent bundle at `c` is the identity on the fibre over `c`. -/
theorem trivializationAt_tangent_self (w : TangentSpace J c) :
    (trivializationAt F (TangentSpace J) c ⟨c, w⟩).2 = w := by
  rw [TangentBundle.trivializationAt_apply]
  exact tangentCoordChange_self (I := J) (mem_extChartAt_source c)

/-- The fibre coordinate of the pullback of `TM` by a constant map in a trivialization. -/
theorem trivializationAt_pullback_snd (x₀ : P)
    (z : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _))) :
    (trivializationAt F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)) x₀ z).2 = z.2 :=
  trivializationAt_tangent_self J c z.2

/-- The fibre coordinate on the total space of the pullback of `TM` by the constant map. -/
def fibreCoord (z : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _))) : F :=
  z.2

/-- The fibre coordinate on the pullback of `TM` by the constant map is smooth. -/
theorem contMDiff_fibreCoord :
    ContMDiff (I₀.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fibreCoord I₀ P J c) := by
  intro z
  have h : ContMDiffAt (I₀.prod 𝓘(ℝ, F)) (I₀.prod 𝓘(ℝ, F)) ∞
      (id : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)) → _) z :=
    contMDiffAt_id
  rw [contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' =>
    (trivializationAt_pullback_snd I₀ P J c _ z').symm)

/-- The inclusion `w ↦ (x₀, w)` of the fibre over `x₀` into the total space of the pullback of
`TM` by the constant map is smooth. -/
theorem contMDiff_totalSpaceMk (x₀ : P) :
    ContMDiff 𝓘(ℝ, F) (I₀.prod 𝓘(ℝ, F)) ∞ (fun w : F =>
      (⟨x₀, w⟩ : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)))) := by
  intro w
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_const, ?_⟩
  exact contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' =>
    trivializationAt_pullback_snd I₀ P J c _ _)

/-- The differential of the fibre coordinate is onto at every point. -/
theorem surjective_mfderiv_fibreCoord
    (z : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _))) :
    Function.Surjective (mfderiv (I₀.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fibreCoord I₀ P J c) z) := by
  have hψ := (contMDiff_totalSpaceMk I₀ P J c z.1).mdifferentiableAt
    (x := fibreCoord I₀ P J c z) (by simp)
  have hφ := (contMDiff_fibreCoord I₀ P J c).mdifferentiableAt (x := z) (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := I₀.prod 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, F))
    (fibreCoord I₀ P J c z) (g := fibreCoord I₀ P J c) hφ hψ
  have hid : fibreCoord I₀ P J c ∘ (fun w : F =>
      (⟨z.1, w⟩ : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)))) = id :=
    rfl
  rw [hid, mfderiv_id] at hcomp
  intro v
  refine ⟨mfderiv 𝓘(ℝ, F) (I₀.prod 𝓘(ℝ, F)) (fun w : F =>
      (⟨z.1, w⟩ : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _))))
      (fibreCoord I₀ P J c z) v, ?_⟩
  exact (congrArg (fun A : F →L[ℝ] F => A v) hcomp).symm

/-- The tangent subbundle of a constant map is zero. -/
theorem tangent_const (x : P) :
    (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 x = ⊥ := by
  change LinearMap.range (mfderiv I₀ J (fun _ : P => c) x).toLinearMap = ⊥
  rw [mfderiv_const]
  exact LinearMap.range_zero

/-- The map on the total space of the normal bundle of the point `c`, the tangent space `T_cM`,
given by a map `g` of `T_cM` to `M`: the class of `w` goes to `g w`. -/
def lift (g : F → M) :
    quotientNormalBundle.Space J ⇑(constMap I₀ P J c)
      (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 → M :=
  fun p => g (Submodule.quotEquivOfEqBot _ (tangent_const I₀ P J c p.1) p.2)

/-- The map `lift g` sends the class of a tangent vector `w` at `c` to `g w`. -/
theorem lift_mk (g : F → M) (x : P) (w : F) :
    lift I₀ P J c g (quotientNormalBundle.mk J ⇑(constMap I₀ P J c)
      (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 x w) = g w := by
  unfold lift quotientNormalBundle.mk
  congr 1

/-- The composite of `lift g` with the quotient map from the pullback of `TM` is `g` after the
fibre coordinate. -/
theorem lift_comp_ofPullback (g : F → M) :
    lift I₀ P J c g ∘ quotientNormalBundle.ofPullback J ⇑(constMap I₀ P J c)
      (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 = g ∘ fibreCoord I₀ P J c :=
  funext fun z => lift_mk I₀ P J c g z.1 z.2

/-- On the fibre over `x₀` the composite of `lift g` with the quotient map from the pullback of
`TM` is `g`. -/
theorem lift_comp_ofPullback_mk (g : F → M) (x₀ : P) :
    (lift I₀ P J c g ∘ quotientNormalBundle.ofPullback J ⇑(constMap I₀ P J c)
      (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1) ∘ (fun w : F =>
      (⟨x₀, w⟩ : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)))) = g :=
  funext fun w => lift_mk I₀ P J c g x₀ w

/-- The composite of `lift g` with the quotient map from the pullback of `TM` is smooth when `g`
is. -/
theorem contMDiff_lift_comp (g : F → M) (hg : ContMDiff 𝓘(ℝ, F) J ∞ g) :
    ContMDiff (I₀.prod 𝓘(ℝ, F)) J ∞
      (lift I₀ P J c g ∘ quotientNormalBundle.ofPullback J ⇑(constMap I₀ P J c)
        (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1) := by
  rw [lift_comp_ofPullback]
  exact hg.comp (contMDiff_fibreCoord I₀ P J c)

/-- The differential of the composite of `lift g` with the quotient map from the pullback of `TM`
is onto at `z` exactly when the differential of `g` is onto at the fibre coordinate of `z`. -/
theorem surjective_mfderiv_lift_comp_iff (g : F → M)
    (z : TotalSpace F (⇑(constMap I₀ P J c) *ᵖ (TangentSpace J : M → Type _)))
    (hg : MDifferentiableAt 𝓘(ℝ, F) J g (fibreCoord I₀ P J c z)) :
    Function.Surjective (mfderiv (I₀.prod 𝓘(ℝ, F)) J
      (lift I₀ P J c g ∘ quotientNormalBundle.ofPullback J ⇑(constMap I₀ P J c)
        (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1) z) ↔
      Function.Surjective (mfderiv 𝓘(ℝ, F) J g (fibreCoord I₀ P J c z)) := by
  rw [lift_comp_ofPullback]
  have hφ := (contMDiff_fibreCoord I₀ P J c).mdifferentiableAt (x := z) (by simp)
  rw [mfderiv_comp z hg hφ]
  constructor
  · intro h
    exact Function.Surjective.of_comp h
  · intro h
    exact h.comp (surjective_mfderiv_fibreCoord I₀ P J c z)

/-- The total space of the normal bundle of a point `c` of `M` is the tangent space `T_cM`. -/
def spaceHomeomorph [Unique P] :
    quotientNormalBundle.Space J ⇑(constMap I₀ P J c)
      (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 ≃ₜ F where
  toFun p := Submodule.quotEquivOfEqBot _ (tangent_const I₀ P J c p.1) p.2
  invFun w := quotientNormalBundle.mk J ⇑(constMap I₀ P J c)
    (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1 default w
  left_inv := by
    rintro ⟨x, v⟩
    obtain rfl : x = default := Subsingleton.elim _ _
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (Submodule.quotEquivOfEqBot _ (tangent_const I₀ P J c default)).symm_apply_apply v
  right_inv := fun w => rfl
  continuous_toFun := by
    refine continuous_coinduced_dom.2 ?_
    exact (contMDiff_fibreCoord I₀ P J c).continuous
  continuous_invFun := by
    have h : Continuous (quotientNormalBundle.ofPullback J ⇑(constMap I₀ P J c)
        (quotientNormalBundle I₀ J ⇑(constMap I₀ P J c)).1) :=
      continuous_coinduced_rng
    exact h.comp (contMDiff_totalSpaceMk I₀ P J c default).continuous

/-- Over a one-point manifold, `lift g` is a topological embedding when `g` is. -/
theorem isEmbedding_lift [Unique P] (g : F → M) (hg : Topology.IsEmbedding g) :
    Topology.IsEmbedding (lift I₀ P J c g) :=
  hg.comp (spaceHomeomorph I₀ P J c).isEmbedding

end

end Manifold.NormalBundlePoint
