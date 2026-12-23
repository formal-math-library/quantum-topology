/-
The linking number of the classes of two disjoint closed curves of the 3-sphere does not depend on
the curves or on the rotated chart in which it is computed.
-/
import Canon.Lemmas.Knot.Blanchfield.PairingValue
import Canon.Lemmas.Knot.Blanchfield.SheetIndex
import Canon.Lemmas.Knot.Blanchfield.SpaceIndex
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.StandardForms.Blanchfield.Chart
import Canon.Lemmas.StandardForms.Blanchfield.Sheets

/-!
# Linking numbers of classes in the sphere

Two closed curves in disjoint subsets `A`, `B` of the 3-sphere, seen as curves of `ℝ³` in the chart
of a rotation, have as Gauss linking number the intersection number in the sphere of the first
with a 2-chain bounded by the second.  So this integer depends only on their classes in `H₁(A)`
and `H₁(B)`, and not on the rotation.

## Main results

* `StandardForms.Blanchfield.exists_rotation_diffeomorph`: a rotation as a diffeomorphism.
* `StandardForms.Blanchfield.crossingIndex_eq_of_homologous`: invariance of the index.
* `StandardForms.Blanchfield.curveLinkingNumber_eq_of_class_eq`: uniqueness of the linking number.
-/

open CategoryTheory AlgebraicTopology Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.Blanchfield

/-- A rotation of `ℝ⁴` is an orientation preserving diffeomorphism of the sphere. -/
theorem exists_rotation_diffeomorph
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, (Φ x : EuclideanSpace ℝ (Fin 4)) = R x) ∧
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv R
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv R).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv R.symm).of_le le_top }
  refine ⟨Φ, fun x => rfl, ?_⟩
  show (Manifold.sphereOrientation 3).Preserves _ (Manifold.sphereEquiv R)
  rw [Manifold.preserves_sphereEquiv_iff 3 R, hR]
  exact one_pos

section Index

variable {X : Type} [TopologicalSpace X] [T2Space X]
  (π : C(X, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- **Invariance of the index.**  Chains in disjoint sets `A` and `B`, the first a cycle that
bounds in the whole space, have the same index as homologous chains of the same sets. -/
theorem crossingIndex_eq_of_homologous {A B : Set X} (hAB : Disjoint A B)
    {α α' : singularChain X 1} {σ σ' : singularChain X 2} {w v Γ : singularChain X 2}
    (hα' : α' ∈ singularChainsIn X A 1)
    (hσB : singularChainBoundary X 2 σ ∈ singularChainsIn X B 1)
    (hσ'B : singularChainBoundary X 2 σ' ∈ singularChainsIn X B 1)
    (hw : w ∈ singularChainsIn X A 2) (hv : v ∈ singularChainsIn X B 2)
    (hwb : singularChainBoundary X 2 w = α - α')
    (hvb : singularChainBoundary X 2 v =
      singularChainBoundary X 2 σ - singularChainBoundary X 2 σ')
    (hΓ : singularChainBoundary X 2 Γ = α') :
    crossingIndex π hπ α σ = crossingIndex π hπ α' σ' := by
  have hb2 : ∀ d : singularChain X 2,
      singularChainBoundary X 1 (singularChainBoundary X 2 d) = 0 :=
    fun d => Manifold.singularChainBoundary_boundary_eq_zero d
  have h0 : ∀ (d : singularChain X 2) (c : singularChain X 2),
      ChainsDisjoint (singularChainBoundary X 1 (singularChainBoundary X 2 d)) c :=
    fun d c => by rw [hb2]; exact ChainsDisjoint.zero_left
  have hwA : singularChainBoundary X 2 w ∈ singularChainsIn X A 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) hw
  have hvB : singularChainBoundary X 2 v ∈ singularChainsIn X B 1 :=
    singularChainBoundary_mem_singularChainsIn (n := 2) hv
  -- replace the cycle
  have hsplit : α = singularChainBoundary X 2 w + singularChainBoundary X 2 Γ := by
    rw [hwb, hΓ, sub_add_cancel]
  have hw0 : crossingIndex π hπ (singularChainBoundary X 2 w) σ = 0 := by
    rw [crossingIndex_boundary_symm π hπ (ChainsDisjoint.of_mem hwA hσB hAB)]
    exact crossingIndex_eq_zero_of_disjoint π hπ (ChainsDisjoint.of_mem hσB hw hAB.symm)
  have hΓA : singularChainBoundary X 2 Γ ∈ singularChainsIn X A 1 := hΓ ▸ hα'
  rw [hsplit, crossingIndex_add_left π hπ (h0 _ _) (ChainsDisjoint.of_mem hwA hσB hAB) (h0 _ _)
    (ChainsDisjoint.of_mem hΓA hσB hAB), hw0, zero_add, ← hΓ]
  -- replace the chain
  have hz : singularChainBoundary X 2 (σ - σ' - v) = 0 := by
    rw [map_sub, map_sub, hvb, sub_self]
  have hzd : ∀ c : singularChain X 1,
      ChainsDisjoint c (singularChainBoundary X 2 (σ - σ' - v)) := fun c => by
    rw [hz]; exact ChainsDisjoint.zero_left.symm
  have hzero : crossingIndex π hπ (singularChainBoundary X 2 Γ) (σ - σ' - v) = 0 := by
    rw [crossingIndex_boundary_symm π hπ (hzd _), hz]
    exact crossingIndex_eq_zero_of_disjoint π hπ ChainsDisjoint.zero_left
  have hΓv : crossingIndex π hπ (singularChainBoundary X 2 Γ) v = 0 :=
    crossingIndex_eq_zero_of_disjoint π hπ (ChainsDisjoint.of_mem hΓA hv hAB)
  have hσeq : σ = (σ - σ' - v) + v + σ' := by abel
  have hvσ : ChainsDisjoint (singularChainBoundary X 2 Γ)
      (singularChainBoundary X 2 (σ - σ' - v + v)) := by
    rw [map_add, hz, zero_add]
    exact ChainsDisjoint.of_mem hΓA hvB hAB
  conv_lhs => rw [hσeq]
  rw [crossingIndex_add_right π hπ (h0 _ _) hvσ (h0 _ _) (ChainsDisjoint.of_mem hΓA hσ'B hAB),
    crossingIndex_add_right π hπ (h0 _ _) (hzd _) (h0 _ _) (ChainsDisjoint.of_mem hΓA hvB hAB),
    hzero, hΓv, zero_add, zero_add]

end Index

variable {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The Gauss linking number of two curves of a rotated chart as an index in the sphere. -/
theorem exists_chains_of_exhibition (hAB : Disjoint A B)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {x y : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (α : C(Circle, A)) (β : C(Circle, B))
    (hα : ∀ s, ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x s)))
    (hβ : ∀ s, ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y s))) :
    ∃ Γ σ : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      singularChainBoundary _ 2 Γ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (loopChain α) ∧
      singularChainBoundary _ 2 σ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (loopChain β) ∧
      curveLinkingNumber x y =
        crossingIndex (ContinuousMap.id _)
          (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩)
          (singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (loopChain α)) σ := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Φ, hΦ, hΦo⟩ := exists_rotation_diffeomorph R hR
  let ι : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun z => Φ (stereoInv z), Φ.continuous.comp continuous_stereoInv⟩
  have hιi : Function.Injective ι := Φ.injective.comp stereoInv_injective
  have hιloc : IsLocallyInjective ι := fun z => ⟨univ, isOpen_univ, mem_univ z, hιi.injOn⟩
  have hιs : ContDiff ℝ ∞ (fun z => (ι z : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Φ.contMDiff.comp contMDiff_stereoInv))
  have hxι : ∀ s, (α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι (x s) :=
    fun s => Subtype.ext ((hα s).trans (hΦ _).symm)
  have hyι : ∀ s, (β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι (y s) :=
    fun s => Subtype.ext ((hβ s).trans (hΦ _).symm)
  have hlift : ∀ {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (c : C(Circle, C))
      (z : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ s, (c (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι (z s)) →
      ∃ c' : C(Circle, EuclideanSpace ℝ (Fin 3)), (∀ s, c' (Circle.exp s) = z s) ∧
        ι.comp c' = (⟨Subtype.val, continuous_subtype_val⟩ : C(C, _)).comp c := by
    intro C c z hz
    have hmem : ∀ w, (c w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range ι := fun w => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      exact ⟨z s, (hz s).symm⟩
    choose c' hc' using hmem
    have hemb : IsEmbedding ι := Φ.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv
    refine ⟨⟨c', hemb.continuous_iff.2 ?_⟩, fun s => hιi ((hc' _).trans (hz s)),
      ContinuousMap.ext hc'⟩
    rw [show (⇑ι) ∘ c' = fun w => (c w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) from
      funext hc']
    fun_prop
  obtain ⟨γ, hγ, hγι⟩ := hlift α x hxι
  obtain ⟨δ, hδ, hδι⟩ := hlift β y hyι
  obtain ⟨Γ, hΓ⟩ := exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain γ)
  obtain ⟨σ, hσ⟩ := exists_boundary_eq_of_normedSpace (singularChainBoundary_loopChain δ)
  have hne : ∀ z w, γ z ≠ δ w := fun z w hzw => by
    have h1 : (α z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = β w :=
      ((ContinuousMap.congr_fun hγι z).symm.trans (congrArg ι hzw)).trans
        (ContinuousMap.congr_fun hδι w)
    exact Set.disjoint_left.1 hAB (α z).2 (h1 ▸ (β w).2)
  refine ⟨singularChainPush 2 ι Γ, singularChainPush 2 ι σ, ?_, ?_, ?_⟩
  · rw [singularChainBoundary_singularChainPush, hΓ, singularChainPush_loopChain, hγι,
      singularChainPush_loopChain]
  · rw [singularChainBoundary_singularChainPush, hσ, singularChainPush_loopChain, hδι,
      singularChainPush_loopChain]
  · have hex : ∀ {c : C(Circle, EuclideanSpace ℝ (Fin 3))} {z : ℝ → EuclideanSpace ℝ (Fin 3)},
        (∀ s, c (Circle.exp s) = z s) → (fun s => c (Circle.exp s)) = z := fun h => funext h
    have hlk := crossingIndex_loopChain_eq_curveLinkingNumber hιloc
      (hιs.differentiable (by simp)) (det_frame_pos Φ hΦo) γ δ
      (by rw [hex hγ]; exact hx.of_le (by norm_cast)) (by rw [hex hδ]; exact hy.of_le (by norm_cast))
      hne hσ
    rw [hex hγ, hex hδ] at hlk
    rw [← hlk, singularChainPush_loopChain, ← hγι, ← singularChainPush_loopChain]
    refine (crossingIndex_push _ _ ι hιloc ι hιi (ContinuousMap.id_comp ι) ?_ ?_).symm
    · rw [singularChainBoundary_loopChain]
      exact ChainsDisjoint.zero_left
    · rw [hσ]
      exact ChainsDisjoint.of_mem (loopChain_mem_range γ) (loopChain_mem_range δ)
        (Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hne z w (hz.trans hw.symm))

/-- **Uniqueness.**  Curves with the same classes in two disjoint sets, seen in rotated charts,
have the same linking number. -/
theorem curveLinkingNumber_eq_of_class_eq (hAB : Disjoint A B)
    {R R' : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR' : LinearMap.det (R'.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {x y x' y' : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y')
    {α α' : C(Circle, A)} {β β' : C(Circle, B)}
    (hα : ∀ s, ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x s)))
    (hβ : ∀ s, ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y s)))
    (hα' : ∀ s, ((α' (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R' (stereoInv (x' s)))
    (hβ' : ∀ s, ((β' (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R' (stereoInv (y' s)))
    (hαc : chainClass (Homeomorph.refl A) (loopChain α) =
      chainClass (Homeomorph.refl A) (loopChain α'))
    (hβc : chainClass (Homeomorph.refl B) (loopChain β) =
      chainClass (Homeomorph.refl B) (loopChain β')) :
    curveLinkingNumber x y = curveLinkingNumber x' y' := by
  obtain ⟨Γ, σ, -, hσ, hl⟩ := exists_chains_of_exhibition hAB R hR hx hy α β hα hβ
  obtain ⟨Γ', σ', hΓ', hσ', hl'⟩ := exists_chains_of_exhibition hAB R' hR' hx' hy' α' β' hα' hβ'
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub (singularChainBoundary_loopChain α')
    (singularChainBoundary_loopChain α) hαc
  obtain ⟨v, hv⟩ := exists_boundary_eq_sub (singularChainBoundary_loopChain β')
    (singularChainBoundary_loopChain β) hβc
  rw [hl, hl']
  refine crossingIndex_eq_of_homologous _ _ hAB ?_ ?_ ?_
    (w := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ w)
    (v := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ v)
    (LinearMap.mem_range_self _ w) (LinearMap.mem_range_self _ v) ?_ ?_ hΓ'
  · exact LinearMap.mem_range_self _ (loopChain α')
  · rw [hσ]; exact LinearMap.mem_range_self _ (loopChain β)
  · rw [hσ']; exact LinearMap.mem_range_self _ (loopChain β')
  · rw [singularChainBoundary_singularChainPush, hw, map_sub]
  · rw [singularChainBoundary_singularChainPush, hv, map_sub, hσ, hσ']

end StandardForms.Blanchfield
