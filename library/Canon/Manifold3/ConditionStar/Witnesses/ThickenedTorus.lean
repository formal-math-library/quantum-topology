/-
The thickened torus as a fibred 3-manifold with two boundary tori.
-/
import Canon.Manifold3.Models.CircleProduct
import Canon.Manifold3.BoundaryTori.Sanity
import Canon.Manifold3.FibersOverCircle.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Lemmas.Manifold3.BettiThree
import Canon.Lemmas.CircleFibration.FibreType

/-!
# The thickened torus

The thickened torus `S¹ × (S¹ × [0, 1])`, the product of the circle and the closed annulus
charted over the half-space (`Manifold3.CircleProd Manifold3.ThickenedTorus.AnnulusOverHalfSpace`),
is a compact, connected, oriented 3-manifold whose boundary consists of two tori.  The circle
coordinate is a fibration over the circle with fibre the annulus, a surface of complexity `0`.

* `AlgebraicTopology.not_nonempty_homeomorph_circle_prod_of_retract_torus`: a space that
  retracts onto a torus is not homeomorphic to the product of the circle and a simply connected
  space.
* `Manifold3.not_nonempty_homeomorph_thickenedTorus_circle_prod`: the thickened torus is
  neither `S¹ × S²` nor the solid torus.
* `Manifold3.fibersOverCircle_angle_thickenedTorus`: the class of the circle coordinate of the
  thickened torus is fibred.
* `Manifold3.thurstonNormOfHom_angle_thickenedTorus`,
  `Manifold3.toNat_bettiNumber_three_thickenedTorus`: that class has Thurston norm `0`, and the
  third Betti number of the thickened torus is `0`.
-/

namespace AlgebraicTopology

/-- A space that retracts onto a torus is not homeomorphic to the product of the circle and a
simply connected space: the fundamental group of such a product is cyclic, and it would contain
the group `ℤ²` of the torus. -/
theorem not_nonempty_homeomorph_circle_prod_of_retract_torus {X : Type} [TopologicalSpace X]
    (F : Type) [TopologicalSpace F] [SimplyConnectedSpace F] (i : C(Circle × Circle, X))
    (r : C(X, Circle × Circle)) (hri : ∀ p, r (i p) = p) : ¬ Nonempty (X ≃ₜ Circle × F) := by
  rintro ⟨h⟩
  let k : C(Circle × Circle, Circle × F) := (h : C(X, Circle × F)).comp i
  have hk : Function.Injective (FundamentalGroup.map k (1, 1)) :=
    FundamentalGroup.map_injective_of_comp_eq_id k (r.comp (h.symm : C(Circle × F, X)))
      (by ext p <;> simp [k, hri]) (1, 1)
  obtain ⟨z, hz⟩ := exists_forall_mem_zpowers_fundamentalGroup_circle_prod F (k (1, 1))
  let E := FundamentalGroup.torusEquiv 1 1
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (hz (FundamentalGroup.map k (1, 1) (E.symm (Multiplicative.ofAdd 1, 1))))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (hz (FundamentalGroup.map k (1, 1) (E.symm (1, Multiplicative.ofAdd 1))))
  have hpow : E.symm (Multiplicative.ofAdd 1, 1) ^ n = E.symm (1, Multiplicative.ofAdd 1) ^ m := by
    apply hk
    rw [map_zpow, map_zpow, ← hm, ← hn, ← zpow_mul, ← zpow_mul, mul_comm]
  have hE := congrArg E hpow
  rw [map_zpow, map_zpow, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hE
  have hn0 : n = 0 := by
    have := congrArg (fun w => Multiplicative.toAdd w.1) hE
    simpa using this
  rw [hn0, zpow_zero] at hn
  have h1 : E.symm (1, Multiplicative.ofAdd 1) = 1 := hk (hn.symm.trans (map_one _).symm)
  have h2 : ((1, Multiplicative.ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) = 1 := by
    have h3 := congrArg E h1
    rw [MulEquiv.apply_symm_apply] at h3
    exact h3.trans E.map_one
  have h4 := congrArg (fun w => Multiplicative.toAdd w.2) h2
  simp at h4

end AlgebraicTopology

namespace Manifold3

open scoped Manifold ContDiff

open ThickenedTorus

/-- The thickened torus is not homeomorphic to the product of the circle and a simply connected
space, such as the sphere or the disc: it retracts onto a torus. -/
theorem not_nonempty_homeomorph_thickenedTorus_circle_prod (F : Type) [TopologicalSpace F]
    [SimplyConnectedSpace F] :
    ¬ Nonempty (CircleProd AnnulusOverHalfSpace ≃ₜ Circle × F) := by
  let eA : (Circle × Set.Icc (0 : ℝ) 1) ≃ₜ AnnulusOverHalfSpace :=
    Manifold.ModelChange.homeomorph _ _ _
  let i : C(Circle × Circle, CircleProd AnnulusOverHalfSpace) :=
    ⟨fun q => CircleProd.mk q.1 (eA (q.2, ⊥)),
      CircleProd.continuous_mk continuous_fst
        (eA.continuous.comp (continuous_snd.prodMk continuous_const))⟩
  let r : C(CircleProd AnnulusOverHalfSpace, Circle × Circle) :=
    ⟨fun p => (CircleProd.angle p, (eA.symm (CircleProd.fibre p)).1),
      CircleProd.continuous_angle.prodMk
        (continuous_fst.comp (eA.symm.continuous.comp CircleProd.continuous_fibre))⟩
  exact AlgebraicTopology.not_nonempty_homeomorph_circle_prod_of_retract_torus F i r
    fun p => rfl

/-- The annulus `S¹ × [0, 1]`, charted over the half-plane, is a compact surface of complexity
`0`. -/
theorem hasChiMinus_annulusOverHalfSpace : Surface.HasChiMinus AnnulusOverHalfSpace 0 :=
  Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _)
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.isOfType_cylinder)

/-- **The thickened torus is fibred.**  The circle coordinate of the thickened torus
`S¹ × (S¹ × [0, 1])` is a locally trivial map to the circle with fibre the annulus, so its class
fibers over the circle. -/
theorem fibersOverCircle_angle_thickenedTorus (x₀ : CircleProd AnnulusOverHalfSpace) :
    FibersOverCircle ((Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd AnnulusOverHalfSpace, Circle)) x₀)) := by
  refine (fibersOverCircle_iff_exists_fiber _).2 ⟨AnnulusOverHalfSpace, inferInstance, 0,
    ⟨CircleProd.angle, CircleProd.continuous_angle⟩, hasChiMinus_annulusOverHalfSpace,
    fun b => ?_, fun γ => rfl⟩
  obtain ⟨e, he⟩ := Bundle.Trivialization.exists_of_homeomorph
    (proj := (CircleProd.angle : CircleProd AnnulusOverHalfSpace → Circle)) CircleProd.toProd
    fun _ => rfl
  exact ⟨e, he ▸ Set.mem_univ b⟩

/-- The class of the circle coordinate of the thickened torus has Thurston norm `0`: it is dual
to an annulus. -/
theorem thurstonNormOfHom_angle_thickenedTorus (x₀ : CircleProd AnnulusOverHalfSpace) :
    thurstonNormOfHom ((Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd AnnulusOverHalfSpace, Circle)) x₀)) = 0 := by
  refine le_antisymm ?_ zero_le
  have hf : ∀ b : Circle, ∃ e : Bundle.Trivialization
      (((⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd AnnulusOverHalfSpace, Circle))) ⁻¹' {b})
      (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd AnnulusOverHalfSpace, Circle)), b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := Bundle.Trivialization.exists_of_homeomorph
      (proj := (CircleProd.angle : CircleProd AnnulusOverHalfSpace → Circle)) CircleProd.toProd
      fun _ => rfl
    have hb : b ∈ e.baseSet := he ▸ Set.mem_univ b
    obtain ⟨e', he'⟩ := e.exists_preimage_singleton hb
    exact ⟨e', he' ▸ hb⟩
  obtain ⟨e, he⟩ := Bundle.Trivialization.exists_of_homeomorph
    (proj := (CircleProd.angle : CircleProd AnnulusOverHalfSpace → Circle)) CircleProd.toProd
    fun _ => rfl
  have hb : CircleProd.angle x₀ ∈ e.baseSet := he ▸ Set.mem_univ _
  have hc := Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (e.preimageSingletonHomeomorph hb).symm hasChiMinus_annulusOverHalfSpace
  have h := Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre
    (x₀ := x₀) (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
      C(CircleProd AnnulusOverHalfSpace, Circle))
    (φ := (Circle.windingNumber (CircleProd.angle x₀)).comp
      (FundamentalGroup.map (⟨CircleProd.angle, CircleProd.continuous_angle⟩ :
        C(CircleProd AnnulusOverHalfSpace, Circle)) x₀)) hf (fun γ => rfl) hc
  exact_mod_cast h

/-- The third Betti number of the thickened torus is `0`: its boundary is not empty. -/
theorem toNat_bettiNumber_three_thickenedTorus :
    (AlgebraicTopology.bettiNumber 3 (CircleProd AnnulusOverHalfSpace)).toNat = 0 := by
  obtain ⟨T⟩ := nonempty_boundaryTori_thickenedTorus
  exact toNat_bettiNumber_three_of_boundary_nonempty
    ⟨_, T.range_subset_boundary 0 ⟨(1, 1), rfl⟩⟩

end Manifold3
