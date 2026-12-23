/-
The classes of a surface, of the surface cut along a circle and of the pinched cut surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Components
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapClasses
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapCup
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealLagrangian
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.RelativeCohomology.Collapse

/-!
# Classes along a cut

A surface and the surface cut along a circle map to the pinched cut surface.  The classes which
come from there to the surface are those of value zero on the circle, every class of the cut
surface comes from there, the two cup pairings agree, and as they are nondegenerate a class
which dies on the surface dies on the cut surface.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.eq_zero_of_forall_apply_eq_zero`: integral cup
  pairings are nondegenerate.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.apply_map_pinch`: the pairings agree.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.map_pinchMap_eq_zero`: the kernels.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.map_circle_eq_zero_iff`,
  `exists_linearMap_eq_zero_iff`: the classes coming from the pinched surface.
-/

open AlgebraicTopology Set Function Filter Topology Metric Manifold TopologicalSpace
open SingularSimplex SingularCochain
open BordismB (MarkedSurface ClosedOrientedManifold FundamentalCycle Pinch pinchMap)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- **The integral cup pairing of a closed surface is nondegenerate.** -/
theorem eq_zero_of_forall_apply_eq_zero {S : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (h : ∀ b, β a b = 0) : a = 0 := by
  obtain ⟨L, hL⟩ := exists_isCupLagrangian S
  let T : MarkedSurface := ⟨S, ∅, fun x => absurd x.2 (Finset.notMem_empty _), L, hL⟩
  have hT : T.cupForm = β :=
    ClosedOrientedManifold.IsCupPairing.eq (k := 1) T.isCupPairing_cupForm hβ
  obtain ⟨βR, hβR⟩ := exists_isCupPairing_real_one S
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) S.carrier
  have hreal : intClassMap S.carrier 1 a = 0 := by
    refine hβR.nondegenerate.1 _ fun y => ?_
    have hy : y ∈ Submodule.span ℝ (range (intClassMap S.carrier 1)) := by
      rw [span_range_intClassMap (m := 0) (hn.1 1)]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      refine (cupPairing_apply_intClassMap T hβR a b).trans ?_
      rw [hT, h b, Int.cast_zero]
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [map_smul, hu, smul_zero]
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have e := congrArg (singularCohomologyB.evalLoop ℝ ℝ γ) hreal
  rw [map_zero, intClassMap_mk] at e
  exact Int.cast_eq_zero.1 (e : ((α : singularCochain _ ℤ 1) (ofPath γ) : ℝ) = 0)

/-- Every class of a surface comes from the surface with two points identified. -/
theorem exists_map_pinchMap_eq_of_ne (S : ClosedOrientedManifold 2) {p q : S.carrier}
    (hpq : p ≠ q) (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    ∃ b, singularCohomologyB.map ℤ ℤ 1 (pinchMap p q) b = a := by
  classical
  obtain ⟨L, hL⟩ := exists_isCupLagrangian S
  let T : MarkedSurface := ⟨S, {p, q}, fun _ => BordismB.MarkedSurface.planeRay 0, L, hL⟩
  exact exists_map_pinchMap_eq (S := T) (p := ⟨p, Finset.mem_insert_self _ _⟩)
    (q := ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    (fun h => hpq (congrArg Subtype.val h)) a

variable {M A : ClosedOrientedManifold 2} {φ : EuclideanSpace ℝ (Fin 2) → M.carrier}
  {i : Bool → EuclideanSpace ℝ (Fin 2) → A.carrier}
  {R ε : ℝ} {c : M.carrier → A.carrier}

/-- **The cup pairings agree on classes of the pinched cut surface.** -/
theorem IsCutAlong.apply_map_pinch (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (hφ : ContinuousOn φ (sphere 0 1))
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y))
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ A.carrier ℤ 1)}
    (hβ : A.IsCupPairing (p := 1) (q := 1) ℤ β)
    {β' : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 1)}
    (hβ' : M.IsCupPairing (p := 1) (q := 1) ℤ β')
    (a b : singularCohomologyB ℤ (Pinch (i true 0) (i false 0)) ℤ 1) :
    β' (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩ a) (singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩ b) =
      β (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)) a)
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)) b) := by
  have hC : IsClosed (φ '' sphere 0 1) :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image_of_continuousOn hφ).isClosed
  exact apply_map_eq_apply_map_pinch hβ hβ' hc.centre_ne c ⟨(φ '' sphere 0 1)ᶜ, hC.isOpen_compl⟩
    (fun y hy => (hc.isLocalDiffeomorphAt_collapse y hy).contMDiffAt.contMDiffWithinAt)
    hc.preservesAt_collapse hc.bijOn_collapse
    (fun y hy => hc.collapse_circle y (not_not.1 hy)) hk a b

/-- **A class of the pinched surface which dies on the surface dies on the cut surface.** -/
theorem IsCutAlong.map_pinchMap_eq_zero (hc : IsCutAlong M.orientation φ A.orientation i R ε c)
    (hφ : ContinuousOn φ (sphere 0 1))
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y))
    {b : singularCohomologyB ℤ (Pinch (i true 0) (i false 0)) ℤ 1}
    (hb : singularCohomologyB.map ℤ ℤ 1 ⟨_, hk⟩ b = 0) :
    singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)) b = 0 := by
  obtain ⟨β, hβ⟩ := exists_isCupPairing_one ℤ A
  obtain ⟨β', hβ'⟩ := exists_isCupPairing_one ℤ M
  refine eq_zero_of_forall_apply_eq_zero hβ fun a => ?_
  obtain ⟨a', rfl⟩ := exists_map_pinchMap_eq_of_ne A hc.centre_ne a
  rw [← hc.apply_map_pinch hφ hk hβ hβ', hb, map_zero, LinearMap.zero_apply]

/-- **The classes which come from the pinched cut surface are those which die on the circle.** -/
theorem IsCutAlong.map_circle_eq_zero_iff
    (hc : IsCutAlong M.orientation φ A.orientation i R ε c) (hR : 1 < R)
    (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y))
    {γ : C(Circle, M.carrier)} (hγ : ∀ z, γ z = φ (Complex.orthonormalBasisOneI.repr z))
    (x : singularCohomologyB ℤ M.carrier ℤ 1) :
    singularCohomologyB.map ℤ ℤ 1 γ x = 0 ↔ x ∈ LinearMap.range
      (singularCohomologyB.map ℤ ℤ 1 (⟨_, hk⟩ : C(M.carrier, Pinch (i true 0) (i false 0)))) := by
  set k : C(M.carrier, Pinch (i true 0) (i false 0)) := ⟨_, hk⟩
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have h1 : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ = 1 → x ∈ S := fun {x} hx => by
    rw [mem_ofPred_eq, hx]
    exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have hφc : ∀ x ∈ S, ContinuousAt φ x := fun x hx => (hφ ⟨x, hx⟩).contMDiffAt.continuousAt
  let L : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z : Circle, ‖L z‖ = 1 := fun z => (L.norm_map _).trans (Circle.norm_coe z)
  refine ⟨fun hx => ?_, ?_⟩
  swap
  · rintro ⟨b, rfl⟩
    obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
    refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun z δ => ?_
    refine (singularCohomologyB.evalLoop_map γ δ _).trans
      ((singularCohomologyB.evalLoop_map k (δ.map γ.continuous) _).trans ?_)
    have hkγ : ∀ z : Circle, k (γ z) = pinchMap (i true 0) (i false 0) (i true 0) := fun z =>
      (hc.pinchMap_collapse_eq_iff _).2 ⟨_, mem_sphere_zero_iff_norm.2 (hL z), (hγ z).symm⟩
    rw [show (δ.map γ.continuous).map k.continuous = (Path.refl _).cast (hkγ z) (hkγ z) from
      Path.ext (funext fun t => hkγ (δ t))]
    show (β : singularCochain (Pinch (i true 0) (i false 0)) ℤ 1)
      (ofPath ((Path.refl _).cast _ _)) = 0
    rw [ofPath_cast]
    exact map_ofPath_refl (singularCocyclesB_mem_oneCocycles β) _
  -- the class dies on the shell, as the shell retracts to the circle
  let g : S → M.carrier := fun v => φ v
  have hgo : IsOpenEmbedding g := .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun v => (hφc v v.2).comp continuous_subtype_val.continuousAt)
    (fun v w h => Subtype.ext (hinj v.2 w.2 h)) <| isOpenMap_iff_nhds_le.2 fun v => by
      obtain ⟨Φ, hvΦ, hΦ⟩ := hφ v
      rw [show g = φ ∘ (Subtype.val : S → EuclideanSpace ℝ (Fin 2)) from rfl, ← Filter.map_map,
        hSo.isOpenEmbedding_subtypeVal.map_nhds_eq,
        Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hvΦ) hΦ), comp_apply, hΦ hvΦ]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hvΦ).ge
  have hpos : ∀ v : S, 0 < ‖v.1‖ := fun v =>
    (inv_pos.2 (zero_lt_one.trans hR)).trans v.2.1
  have hr : ∀ v : S, L.symm (‖v.1‖⁻¹ • v.1) ∈ Submonoid.unitSphere ℂ := fun v => by
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, L.symm.norm_map]
    exact norm_smul_inv_norm (norm_pos_iff.1 (hpos v))
  let r : C(S, Circle) := ⟨fun v => ⟨L.symm (‖v.1‖⁻¹ • v.1), hr v⟩,
    Continuous.subtype_mk (L.symm.continuous.comp (((continuous_norm.comp
      continuous_subtype_val).inv₀ (fun v => (hpos v).ne')).smul continuous_subtype_val)) hr⟩
  let s : I → S → ℝ := fun t v => (1 - (t : ℝ)) + t * ‖v.1‖⁻¹
  have hs : ∀ t v, s t v • v.1 ∈ S := fun t v => by
    have h := convex_Ioo R⁻¹ R ⟨v.2.1, v.2.2⟩ ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    have hs0 : 0 ≤ s t v :=
      add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 (inv_nonneg.2 (norm_nonneg _)))
    rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hs0, add_mul, mul_assoc,
      inv_mul_cancel₀ (hpos v).ne']
    simpa using h
  let κ : C(S, M.carrier) := ⟨g, hgo.continuous⟩
  have hhom : κ.Homotopic (γ.comp r) := ⟨
    { toFun := fun p => φ (s p.1 p.2 • p.2.1)
      continuous_toFun := continuous_iff_continuousAt.2 fun p => by
        refine (hφc _ (hs p.1 p.2)).comp (f := fun p : I × S => s p.1 p.2 • p.2.1)
          (Continuous.continuousAt ?_)
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
              fun p => (hpos p.2).ne'))).smul (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun v => by simp [s, κ, g]
      map_one_left := fun v => by
        show φ (s 1 v • v.1) = γ (r v)
        rw [hγ]
        show φ (s 1 v • v.1) = φ (L (L.symm (‖v.1‖⁻¹ • v.1)))
        rw [L.apply_symm_apply]
        simp [s] }⟩
  have hκ : singularCohomologyB.map ℤ ℤ 1 κ x = 0 := by
    rw [singularCohomologyB.map_eq_of_homotopic ℤ ℤ 1 hhom, singularCohomologyB.map_comp,
      LinearMap.comp_apply]
    rw [hx, map_zero]
  have hU : singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), M.carrier)) x = 0 := by
    let e : C(↥(range g), S) :=
      ⟨hgo.isEmbedding.toHomeomorph.symm, Homeomorph.continuous _⟩
    rw [show (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), M.carrier)) = κ.comp e from
      ContinuousMap.ext fun u => congrArg Subtype.val
        (hgo.isEmbedding.toHomeomorph.apply_symm_apply u).symm,
      singularCohomologyB.map_comp, LinearMap.comp_apply, hκ, map_zero]
  -- so it is relative to the preimage of a neighbourhood of the double point
  obtain ⟨ζ, rfl, hζ⟩ := exists_cocycle_vanishing_off (n := 0) (range g) x hU
  have := t2Space_pinch (i true 0) (i false 0)
  set W : Set (Pinch (i true 0) (i false 0)) := (k '' (range g)ᶜ)ᶜ with hW
  have hWo : IsOpen W :=
    (k.continuous.isClosedMap _ hgo.isOpen_range.isClosed_compl).isOpen_compl
  have hpW : pinchMap (i true 0) (i false 0) (i true 0) ∈ W := by
    rintro ⟨y, hy, he⟩
    obtain ⟨v, hv, rfl⟩ := (hc.pinchMap_collapse_eq_iff y).1 he
    exact hy ⟨⟨v, h1 (mem_sphere_zero_iff_norm.1 hv)⟩, rfl⟩
  have hsub : k ⁻¹' W ⊆ range g := fun y hy => by_contra fun h => hy ⟨y, h, rfl⟩
  obtain ⟨α, hα⟩ := (relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage ℤ ℤ k
    isClosed_singleton (singleton_subset_iff.2 (hWo.interior_eq.symm ▸ hpW))
    (hc.isHomeomorph_restrictPreimage_pinch hk) 1 (mapsTo_preimage k W)).2
    (Submodule.Quotient.mk ⟨ζ.1, mem_relativeCochains_iff_forall.2 fun τ hτ =>
      hζ τ fun z => hsub (hτ z), ζ.2⟩)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  exact ⟨relativeCohomology.forget ℤ _ ℤ W 1 (Submodule.Quotient.mk a),
    congrArg (relativeCohomology.forget ℤ M.carrier ℤ (k ⁻¹' W) 1) hα⟩

/-- **The classes which come from the pinched cut surface are those of value zero on the
circle.** -/
theorem IsCutAlong.exists_linearMap_eq_zero_iff
    (hc : IsCutAlong M.orientation φ A.orientation i R ε c) (hR : 1 < R)
    (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y)) :
    ∃ ψ : singularCohomologyB ℤ M.carrier ℤ 1 →ₗ[ℤ] ℤ,
      ∀ x, ψ x = 0 ↔ x ∈ LinearMap.range (singularCohomologyB.map ℤ ℤ 1
        (⟨_, hk⟩ : C(M.carrier, Pinch (i true 0) (i false 0)))) := by
  let L : ℂ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 2)) := Complex.orthonormalBasisOneI.repr
  let γ : C(Circle, M.carrier) := ⟨fun z => φ (L z), continuous_iff_continuousAt.2 fun z =>
    (hφ ⟨_, by
      rw [mem_ofPred_eq, L.norm_map, Circle.norm_coe]
      exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩⟩).contMDiffAt.continuousAt.comp
      (f := fun z : Circle => L z) (L.continuous.comp continuous_subtype_val).continuousAt⟩
  exact ⟨(singularCohomologyOneCircle ℤ ℤ).toLinearMap.comp (singularCohomologyB.map ℤ ℤ 1 γ),
    fun x => (singularCohomologyOneCircle ℤ ℤ).map_eq_zero_iff.trans
      (hc.map_circle_eq_zero_iff hR hφ hinj hk (fun _ => rfl) x)⟩

end FarTopology.ConformalBlocks.CurveGlueing

end
