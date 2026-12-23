/-
The Lagrangian subgroup induced along the collapse of a surface cut along a circle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Classes
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The induced Lagrangian subgroup

Let a surface be cut along a circle and `L` a Lagrangian subgroup of the cut surface.  The classes
pulled back from the pinched cut surface of the classes whose pull-back to the cut surface is in
`L` form a Lagrangian subgroup of the surface.  It is isotropic as the pairings agree.  A class
orthogonal to it has value zero on the circle, for otherwise the ranks of the two first
cohomologies would differ by one, and both are even; so it comes from the pinched surface and
is in the subgroup.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.even_finrank_of_isAlt`: nondegenerate alternating
  forms live in even rank.
* `FarTopology.ConformalBlocks.CurveGlueing.mem_map_comap_of_orthogonal`: the algebra.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.isCupLagrangian_induced`: the induced
  subgroup is Lagrangian.
-/

open AlgebraicTopology Set Function Module Manifold
open BordismB (ClosedOrientedManifold Pinch pinchMap)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- **A nondegenerate alternating form in characteristic zero lives in even rank.** -/
theorem even_finrank_of_isAlt {R V : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    {B : LinearMap.BilinForm R V} (halt : B.IsAlt)
    (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) : Even (finrank R V) := by
  classical
  let b := Module.finBasis R V
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b (B := B)).1
    ((halt.isRefl.nondegenerate_iff_separatingLeft).2 hnd)
  have hT : (LinearMap.BilinForm.toMatrix b B).transpose = -LinearMap.BilinForm.toMatrix b B := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply]
    exact (LinearMap.IsAlt.neg halt _ _).symm
  by_contra hodd
  have h := congrArg Matrix.det hT
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
    (Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h
  rw [neg_one_mul, eq_comm, neg_eq_self] at h
  exact hdet h

/-- **The algebra of the induced subgroup.**  Let `n : B → V` be onto and `k : B → V'` have for
image the kernel of a functional, with kernel killed by `n`, and compatible with nondegenerate
alternating forms.  Then what is orthogonal to `k (n⁻¹ L)` is in it, if this holds for `L`. -/
theorem mem_map_comap_of_orthogonal {R B V V' : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CharZero R] [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [Module.Finite R V]
    [Module.IsTorsionFree R V] [Module.Finite R V'] [Module.IsTorsionFree R V']
    {n : B →ₗ[R] V} {k : B →ₗ[R] V'} {β : LinearMap.BilinForm R V}
    {β' : LinearMap.BilinForm R V'} (hn : Surjective n)
    (hker : ∀ b, k b = 0 → n b = 0) {ψ : V' →ₗ[R] R}
    (hψ : ∀ x, ψ x = 0 ↔ x ∈ LinearMap.range k) (hβ : ∀ a b, β' (k a) (k b) = β (n a) (n b))
    (halt : β.IsAlt) (halt' : β'.IsAlt) (hnd : ∀ a, (∀ b, β a b = 0) → a = 0)
    (hnd' : ∀ a, (∀ b, β' a b = 0) → a = 0) {L : Submodule R V}
    (hL : ∀ a, (∀ l ∈ L, β a l = 0) → a ∈ L) {x : V'}
    (hx : ∀ y ∈ (L.comap n).map k, β' x y = 0) : x ∈ (L.comap n).map k := by
  by_cases h0 : ψ x = 0
  · obtain ⟨b, rfl⟩ := (hψ x).1 h0
    refine Submodule.mem_map_of_mem (hL _ fun l hl => ?_)
    obtain ⟨b', rfl⟩ := hn l
    rw [← hβ]
    exact hx _ (Submodule.mem_map_of_mem hl)
  exfalso
  -- otherwise the two kernels agree, and the two ranks differ by one
  have hKeq : LinearMap.ker k = LinearMap.ker n := by
    refine le_antisymm (fun b hb => hker b hb) fun b hb => ?_
    refine hnd' _ fun y => ?_
    obtain ⟨b₁, hb₁⟩ := (hψ (ψ x • y - ψ y • x)).1 (by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
    have hxb : β' x (k b) = 0 :=
      hx _ (Submodule.mem_map_of_mem
        (show n b ∈ L by rw [LinearMap.mem_ker.1 hb]; exact zero_mem _))
    have h : β' (k b₁) (k b) = 0 := by rw [hβ, LinearMap.mem_ker.1 hb, map_zero]
    rw [hb₁, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hxb, smul_zero, sub_zero, smul_eq_zero] at h
    rw [← LinearMap.IsAlt.neg halt', h.resolve_left h0, neg_zero]
  have hk : finrank R (LinearMap.range k) = finrank R V := by
    rw [(k.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hKeq).trans
      (n.quotKerEquivOfSurjective hn))).finrank_eq]
  have hkψ : LinearMap.ker ψ = LinearMap.range k := Submodule.ext hψ
  have hone : finrank R (LinearMap.range ψ) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_self R)) ?_
    have : Nontrivial (LinearMap.range ψ) :=
      ⟨⟨⟨_, x, rfl⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  rw [ψ.quotKerEquivRange.finrank_eq, hone, hkψ, hk] at hsum
  obtain ⟨p, hp⟩ := even_finrank_of_isAlt halt hnd
  obtain ⟨q, hq⟩ := even_finrank_of_isAlt halt' hnd'
  omega

/-- A cocycle which vanishes on the simplices in a component pairs to zero with the classes of
this component. -/
theorem apply_eq_zero_of_vanishing_on_component {S : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {p : S.carrier}
    {α : singularCocyclesB ℤ S.carrier ℤ 1}
    (hα : ∀ σ, (∀ z, SingularSimplex.toMap σ z ∈ connectedComponent p) → α.1 σ = 0)
    {b : singularCohomologyB ℤ S.carrier ℤ 1} (hb : b ∈ S.componentClasses p) :
    β (Submodule.Quotient.mk α) b = 0 := by
  obtain ⟨z, -, h⟩ := hβ
  obtain ⟨η, rfl, hη⟩ := exists_cocycle_vanishing_off (n := 0) _ b (LinearMap.mem_ker.1 hb)
  have h0 : cochainCup (LinearMap.mul ℤ ℤ) 1 1 α.1 η.1 = 0 := by
    funext τ
    rw [cochainCup_apply]
    rcases toMap_mem_connectedComponent_or τ p with hτ | hτ
    · rw [hα _ (toMap_map_mem _ (frontFace 1 (1 + 1)) τ hτ)]
      simp
    · rw [hη _ (toMap_map_mem _ (backFace 1 (1 + 1)) τ hτ)]
      simp
  rw [h, h0]
  simp

variable {M A : ClosedOrientedManifold 2} {φ : EuclideanSpace ℝ (Fin 2) → M.carrier}
  {i : Bool → EuclideanSpace ℝ (Fin 2) → A.carrier}
  {R ε : ℝ} {c : M.carrier → A.carrier}

/-- The parts of the classes of the induced subgroup in the summands of the components are in
the subgroup. -/
theorem IsCutAlong.exists_parts_mem_induced (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (hφ : ContinuousOn φ (Metric.sphere 0 1))
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y))
    {L : Submodule ℤ (singularCohomologyB ℤ A.carrier ℤ 1)} (hL : A.IsCupLagrangian L)
    {x : singularCohomologyB ℤ M.carrier ℤ 1}
    (hx : x ∈ (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
      (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩)) :
    x ∈ ⨆ y, (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
      (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩) ⊓ M.componentClasses y := by
  classical
  set n := pinchMap (i true 0) (i false 0)
  set k : C(M.carrier, Pinch (i true 0) (i false 0)) := ⟨_, hk⟩
  obtain ⟨β, hβ, hsup, hlag⟩ := hL
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨θ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  let cut : M.carrier → singularCocyclesB ℤ (Pinch (i true 0) (i false 0)) ℤ 1 := fun y =>
    ⟨componentCut (k y) 1 θ.1, componentCut_mem_singularCocycles ℤ (k y) θ.2⟩
  have hpull : ∀ y, (singularCocycleMap ℤ ℤ 1 k (cut y) : singularCocyclesB ℤ M.carrier ℤ 1) =
      ⟨componentCut y 1 (singularCocycleMap ℤ ℤ 1 k θ).1,
        componentCut_mem_singularCocycles ℤ y (singularCocycleMap ℤ ℤ 1 k θ).2⟩ := fun y => by
    refine Subtype.ext (funext fun σ => ?_)
    have hpre := Set.ext_iff.1 (hc.preimage_connectedComponent_pinch hφ hk y)
      (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    simp only [mem_preimage] at hpre
    show componentCut (k y) 1 θ.1 _ = _
    by_cases h : SingularSimplex.InComponent y σ
    · refine (componentCut_apply_of_inComponent θ.1 ?_).trans
        (componentCut_apply_of_inComponent (singularCocycleMap ℤ ℤ 1 k θ).1 h).symm
      exact hpre.2 h
    · refine (componentCut_apply_of_not_inComponent θ.1 ?_).trans
        (componentCut_apply_of_not_inComponent (singularCocycleMap ℤ ℤ 1 k θ).1 h).symm
      exact fun h' => h (hpre.1 h')
  have hn : ∀ y, singularCohomologyB.map ℤ ℤ 1 n (Submodule.Quotient.mk (cut y)) ∈ L := fun y => by
    refine BordismB.ClosedOrientedManifold.IsCupLagrangian.mem_of_forall_apply_eq_zero
      ⟨β, hβ, hsup, hlag⟩ hβ fun l hl => ?_
    rw [hsup] at hl
    refine Submodule.iSup_induction _ (motive := fun l => β _ l = 0) hl (fun p l' hl' => ?_)
      (map_zero _) fun l₁ l₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
    have hcomp : ∀ {σ : (TopCat.toSSet.obj (TopCat.of A.carrier)).obj (Opposite.op ⟨1⟩)},
        (∀ z, SingularSimplex.toMap σ z ∈ connectedComponent p) →
        n (SingularSimplex.toMap σ (stdSimplex.vertex 0)) ∈ connectedComponent (n p) :=
      fun hσ => n.continuous.mapsTo_connectedComponent p (hσ _)
    by_cases hp : n p ∈ connectedComponent (k y)
    · have h : β (singularCohomologyB.map ℤ ℤ 1 n (Submodule.Quotient.mk θ)) l' -
          β (singularCohomologyB.map ℤ ℤ 1 n (Submodule.Quotient.mk (cut y))) l' = 0 := by
        rw [← LinearMap.sub_apply, ← map_sub]
        refine Eq.trans (congrArg (fun v => β v l') (show _ = Submodule.mkQ _
          (singularCocycleMap ℤ ℤ 1 n θ - singularCocycleMap ℤ ℤ 1 n (cut y)) from
            (map_sub _ _ _).symm)) (apply_eq_zero_of_vanishing_on_component hβ
          (fun σ hσ => ?_) hl'.2)
        show θ.1 _ - componentCut (k y) 1 θ.1 _ = 0
        rw [componentCut_apply_of_inComponent, sub_self]
        show n (SingularSimplex.toMap σ (stdSimplex.vertex 0)) ∈ connectedComponent (k y)
        rw [connectedComponent_eq hp]
        exact hcomp hσ
      rw [BordismB.ClosedOrientedManifold.IsCupLagrangian.apply_eq_zero ⟨β, hβ, hsup, hlag⟩ hβ
        _ hb l' hl'.1, zero_sub, neg_eq_zero] at h
      exact h
    · refine apply_eq_zero_of_vanishing_on_component hβ
        (α := singularCocycleMap ℤ ℤ 1 n (cut y)) (fun σ hσ => ?_) hl'.2
      show componentCut (k y) 1 θ.1 _ = 0
      refine componentCut_apply_of_not_inComponent _ fun h => hp ?_
      have h' : n (SingularSimplex.toMap σ (stdSimplex.vertex 0)) ∈ connectedComponent (k y) := h
      rw [connectedComponent_eq h', ← connectedComponent_eq (hcomp hσ)]
      exact mem_connectedComponent
  have := M.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents M.carrier)
  have hsum : singularCohomologyB.map ℤ ℤ 1 k (Submodule.Quotient.mk θ) =
      ∑ c : ConnectedComponents M.carrier,
        singularCohomologyB.map ℤ ℤ 1 k (Submodule.Quotient.mk (cut (Quotient.out c))) := by
    have h : ∑ c : ConnectedComponents M.carrier,
        singularCocycleMap ℤ ℤ 1 k (cut (Quotient.out c)) = singularCocycleMap ℤ ℤ 1 k θ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [hpull]
      exact sum_componentCut Quotient.out Quotient.out_eq 1 _
    change Submodule.mkQ _ (singularCocycleMap ℤ ℤ 1 k θ) =
      ∑ c : ConnectedComponents M.carrier,
        Submodule.mkQ _ (singularCocycleMap ℤ ℤ 1 k (cut (Quotient.out c)))
    rw [← map_sum, h]
  rw [hsum]
  refine Submodule.sum_mem _ fun c _ => Submodule.mem_iSup_of_mem (Quotient.out c)
    ⟨Submodule.mem_map_of_mem (hn _), ?_⟩
  change singularCohomologyB.map ℤ ℤ 1
    ((ContinuousMap.id M.carrier).restrict (connectedComponent (Quotient.out c))ᶜ) _ = 0
  rw [singularCohomologyB.map_mk, hpull, singularCohomologyB.map_mk,
    singularCohomologyB.mk_eq_zero_iff]
  change singularCochainMap ℤ ℤ 1 _ (componentCut _ 1 _) ∈ _
  rw [singularCochainMap_restrict_componentCut]
  exact Submodule.zero_mem _

/-- **The induced subgroup is Lagrangian.** -/
theorem IsCutAlong.isCupLagrangian_induced (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (hR : 1 < R) (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y))
    {L : Submodule ℤ (singularCohomologyB ℤ A.carrier ℤ 1)} (hL : A.IsCupLagrangian L) :
    M.IsCupLagrangian
      ((L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
        (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩)) := by
  have hsph : ContinuousOn φ (Metric.sphere 0 1) := fun x hx =>
    (hφ ⟨x, by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
      exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩⟩).contMDiffAt.continuousAt.continuousWithinAt
  set n := pinchMap (i true 0) (i false 0)
  set N := singularCohomologyB.map ℤ ℤ 1 n
  set K := singularCohomologyB.map ℤ ℤ 1 (⟨_, hk⟩ : C(M.carrier, Pinch (i true 0) (i false 0)))
  obtain ⟨β, hβ⟩ := exists_isCupPairing_one ℤ A
  obtain ⟨β', hβ'⟩ := exists_isCupPairing_one ℤ M
  obtain ⟨ψ, hψ⟩ := hc.exists_linearMap_eq_zero_iff hR hφ hinj hk
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) A.carrier
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) M.carrier
  have := isTorsionFree_singularCohomologyB_one A.carrier
  have := isTorsionFree_singularCohomologyB_one M.carrier
  have hiso : ∀ a ∈ (L.comap N).map K, ∀ b ∈ (L.comap N).map K, β' a b = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hc.apply_map_pinch hsph hk hβ hβ']
    exact BordismB.ClosedOrientedManifold.IsCupLagrangian.apply_eq_zero hL hβ _ ha _ hb
  have hsup : (L.comap N).map K = ⨆ y, (L.comap N).map K ⊓ M.componentClasses y :=
    le_antisymm (fun x hx => hc.exists_parts_mem_induced hsph hk hL hx)
      (iSup_le fun _ => inf_le_left)
  refine ⟨β', hβ', hsup, fun y => ⟨fun a ha b hb => hiso _ ha _ hb, fun N' hle hN' a ha => ?_⟩⟩
  refine mem_map_comap_of_orthogonal (n := N) (k := K)
    (fun v => exists_map_pinchMap_eq_of_ne A hc.centre_ne v)
    (fun b hb => hc.map_pinchMap_eq_zero hsph hk hb) hψ
    (fun a b => hc.apply_map_pinch hsph hk hβ hβ' a b)
    (ClosedOrientedManifold.IsCupPairing.isAlt (S := A) hβ)
    (ClosedOrientedManifold.IsCupPairing.isAlt (S := M) hβ')
    (fun v => eq_zero_of_forall_apply_eq_zero hβ) (fun v => eq_zero_of_forall_apply_eq_zero hβ')
    (fun v hv => BordismB.ClosedOrientedManifold.IsCupLagrangian.mem_of_forall_apply_eq_zero
      hL hβ hv) fun l hl => ?_
  rw [hsup] at hl
  refine Submodule.iSup_induction _ (motive := fun l => β' _ l = 0) hl (fun z l' hl' => ?_)
    (map_zero _) fun l₁ l₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
  by_cases hyz : connectedComponent y = connectedComponent z
  · have e : ∀ U V : Set M.carrier, U = V →
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, M.carrier))) =
        LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Vᶜ, M.carrier))) := by
      rintro U V rfl
      rfl
    exact hN' a ha ⟨l', (e _ _ hyz).ge hl'.2⟩ (hle hl'.1)
  · exact BordismB.ClosedOrientedManifold.IsCupPairing.apply_eq_zero_of_connectedComponent_ne
      hβ' hyz (LinearMap.mem_ker.1 a.2) (LinearMap.mem_ker.1 hl'.2)

end FarTopology.ConformalBlocks.CurveGlueing

end
