/-
Dual surgery systems of fillings of the three-sphere, inside given balls.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.DualSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.FillingSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.BallComplement
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CapRestrict
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueForms

/-!
# Dual surgery systems of fillings of the three-sphere

An isometry between the forms of two simply connected fillings of the three-sphere is realised by
surgeries of both fillings, on circles in given balls, with a common result: capped, the fillings
are stabilised and the isometry, exchanging the halves of the new planes, is induced by a
diffeomorphism, which is moved to carry the one cap onto the other.  A ball is surgered in the
same way on two systems, one the exchange of the other.

## Main results

* `SimplyConnectedFour.exists_dualSystems_relative`: two fillings and an isometry.
* `SimplyConnectedFour.exists_ballDualSystems`: the two systems of a ball.
-/

open Set Function Topology Metric Manifold
open HandleCalculus HandleCalculus.Wall
open AlgebraicTopology
open IntegralForm (exists_bound_diffeomorph_of_stablyDiffeomorphic)
open BordismB (IsStabilisation glue glueInl glueInr)
open scoped Manifold ContDiff

noncomputable section

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The empty three-manifold. -/
private abbrev E3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.empty 3

/-- The three-sphere as a closed oriented manifold. -/
private abbrev B3 : BordismB.ClosedOrientedManifold 3 := BordismB.ClosedOrientedManifold.sphere 3

namespace SimplyConnectedFour

variable {M M' : BordismB E3 B3} {D : BordismB B3 E3} {W W' : ClosedFour}

/-- The classes of a filling in a manifold diffeomorphic to its capped one. -/
private abbrev capped (ψ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier) :
    H₂ M.carrier →ₗ[ℤ] H₂ W.carrier :=
  push₂ ((⟨ψ, ψ.continuous⟩ : C((glue M D).carrier, W.carrier)).comp (inlMap M D))

/-- The form of a filling is that of a manifold diffeomorphic to its capped one. -/
private theorem apply_capped [SimplyConnectedSpace M.carrier] [SimplyConnectedSpace D.carrier]
    {ψ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier}
    (hψ : (glue M D).orientation.Preserves W.orientation ψ)
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)} (hQ : IsHomologyIntersectionForm W.orientation Q)
    {R : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hR : IsHomologyIntersectionForm M.orientation R)
    (a b : H₂ M.carrier) : Q (capped ψ a) (capped ψ b) = R a b := by
  have := connectedSpace_end
  have := simplyConnectedSpace_glue M D
  obtain ⟨S, hS, -⟩ := existsUnique_form (glue M D).orientation
  obtain ⟨P, -, -, hP, -, -, hPS, -, -⟩ := glue_forms M D isIntegralHomologySphere_end hS
  rw [hP R hR, capped, ← push₂_comp, ← push₂_comp, ← hPS]
  exact hS.apply_map_diffeomorph hQ ψ hψ _ _

/-- A positive diffeomorphism, read in two capped manifolds, is positive. -/
private theorem preserves_conj {ψ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier}
    {ψ' : (glue M' D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier}
    {φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier}
    (hψ : (glue M D).orientation.Preserves W.orientation ψ)
    (hψ' : (glue M' D).orientation.Preserves W'.orientation ψ')
    (hφ : W.orientation.Preserves W'.orientation φ) :
    (glue M D).orientation.Preserves (glue M' D).orientation (ψ.trans (φ.trans ψ'.symm)) :=
  ((hψ'.of_inverse ψ'.apply_symm_apply (ψ'.contMDiff.mdifferentiable (by simp))
      (ψ'.symm.contMDiff.mdifferentiable (by simp))).comp hφ
    (ψ'.symm.contMDiff.mdifferentiable (by simp)) (φ.contMDiff.mdifferentiable (by simp))).comp hψ
    ((φ.trans ψ'.symm).contMDiff.mdifferentiable (by simp))
    (ψ.contMDiff.mdifferentiable (by simp))

/-- A map of fillings which is, up to homotopy, one of capped manifolds, on classes. -/
private theorem capped_push₂ {ψ : (glue M D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier}
    {ψ' : (glue M' D).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier}
    {φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier} {u : C(M.carrier, M'.carrier)}
    (h : ((inlMap M' D).comp u).Homotopic
      ((⟨ψ.trans (φ.trans ψ'.symm), (ψ.trans (φ.trans ψ'.symm)).continuous⟩ :
        C((glue M D).carrier, (glue M' D).carrier)).comp (inlMap M D))) (a : H₂ M.carrier) :
    capped ψ' (push₂ u a) =
      push₂ (⟨φ, φ.continuous⟩ : C(W.carrier, W'.carrier)) (capped ψ a) := by
  simp only [capped, push₂_comp]
  refine LinearMap.congr_fun (push₂_congr ?_) a
  have h' := (ContinuousMap.Homotopic.refl
    (⟨ψ', ψ'.continuous⟩ : C((glue M' D).carrier, W'.carrier))).comp h
  rw [← ContinuousMap.comp_assoc] at h'
  convert h' using 2
  exact ContinuousMap.ext fun x => (ψ'.apply_symm_apply (φ (ψ (glueInl M D x)))).symm

/-- The classes of cores of a system, for the sum or difference of two classes of the sphere. -/
private theorem coreClass_zsmul (k : ℤ) (γ : H₂ S2) {G : SphereModel → M.carrier}
    (hG : IsSphereTubeIn M G) : coreClass (k • γ) hG = k • coreClass γ hG :=
  map_zsmul _ _ _

/-- Dual classes for one generator are dual for every other. -/
private theorem haveDualClasses_zsmul {R : LinearMap.BilinForm ℤ (H₂ M.carrier)} {k : ℤ}
    (hk : k * k = 1) {γ : H₂ S2} {n : ℕ} {G G' : Fin n → SphereModel → M.carrier}
    {hG : ∀ i, IsSphereTubeIn M (G i)} {hG' : ∀ i, IsSphereTubeIn M (G' i)}
    (h : HaveDualClasses R γ hG hG') : HaveDualClasses R (k • γ) hG hG' := fun i j => by
  rw [coreClass_zsmul, coreClass_zsmul, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, hk,
    one_smul, h i j]

/-- The sum pairing two families of coordinates of planes, on unit vectors. -/
private theorem sum_single_single {n : ℕ} (i j : Fin n) :
    ∑ l, ((Pi.single i 1 : Fin n → ℤ) l * (Pi.single j 1 : Fin n → ℤ) l + (0 : ℤ) * 0) =
      if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp [Pi.single_apply]

/-- **Dual surgery systems of two fillings**: an isometry of their forms is realised by surgeries
on circles in given balls with a common result. -/
theorem exists_dualSystems_relative {X X' : BordismB E3 B3}
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace X'.carrier]
    {P : LinearMap.BilinForm ℤ (H₂ X.carrier)}
    (hP : IsHomologyIntersectionForm X.orientation P)
    {P' : LinearMap.BilinForm ℤ (H₂ X'.carrier)}
    (hP' : IsHomologyIntersectionForm X'.orientation P')
    (ψ : H₂ X.carrier ≃ₗ[ℤ] H₂ X'.carrier) (hψ : ∀ x y, P' (ψ x) (ψ y) = P x y)
    {i : EuclideanSpace ℝ (Fin 4) → X.carrier} (hi : X.IsBall i)
    {i' : EuclideanSpace ℝ (Fin 4) → X'.carrier} (hi' : X'.IsBall i') :
    ∃ (n : ℕ) (M : BordismB E3 B3) (_ : ConnectedSpace M.carrier)
      (U : Fin n → CircleModel → X.carrier) (G : Fin n → SphereModel → M.carrier)
      (K : X.carrier → M.carrier) (U' : Fin n → CircleModel → X'.carrier)
      (G' : Fin n → SphereModel → M.carrier) (K' : X'.carrier → M.carrier)
      (h : IsSurgerySystem X M U G K) (h' : IsSurgerySystem X' M U' G' K')
      (k : C(↥(i '' closedBall 0 1)ᶜ, M.carrier))
      (k' : C(↥(i' '' closedBall 0 1)ᶜ, M.carrier)),
      (∀ j, range (U j) ⊆ i '' ball 0 1) ∧ (∀ j, range (U' j) ⊆ i' '' ball 0 1) ∧
      (∀ x, k x = K x.1) ∧ (∀ x, k' x = K' x.1) ∧
      ∀ R : LinearMap.BilinForm ℤ (H₂ M.carrier),
        IsHomologyIntersectionForm M.orientation R →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
          HaveDualClasses R γ h.sphereTube h'.sphereTube ∧
          (∀ x x', R (push₂ k x) (push₂ k' x') =
            P' (ψ (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X.carrier)) x))
              (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X'.carrier)) x')) ∧
          (∀ x l, R (push₂ k x) (coreClass γ (h'.sphereTube l)) = 0) ∧
          ∀ j x', R (coreClass γ (h.sphereTube j)) (push₂ k' x') = 0 := by
  obtain ⟨D, hD, hD2, hcap⟩ := exists_cap
  have := connectedSpace_end
  have := simplyConnectedSpace_glue X D
  have := simplyConnectedSpace_glue X' D
  obtain ⟨Q, hQ, -⟩ := existsUnique_form (glue X D).orientation
  obtain ⟨Q', hQ', -⟩ := existsUnique_form (glue X' D).orientation
  obtain ⟨P₀, -, -, hu, -, -, hPQ, -, -⟩ := glue_forms X D isIntegralHomologySphere_end hQ
  obtain rfl := hu P hP
  obtain ⟨P₀', -, -, hu', -, -, hPQ', -, -⟩ := glue_forms X' D isIntegralHomologySphere_end hQ'
  obtain rfl := hu' P' hP'
  let e := LinearEquiv.ofBijective (push₂ (inlMap X D)) (bijective_push₂_inlMap X D)
  let e' := LinearEquiv.ofBijective (push₂ (inlMap X' D)) (bijective_push₂_inlMap X' D)
  let g := e.symm.trans (ψ.trans e')
  have hge : ∀ x, g (push₂ (inlMap X D) x) = push₂ (inlMap X' D) (ψ x) := fun x => by
    show e' (ψ (e.symm (e x))) = e' (ψ x)
    rw [e.symm_apply_apply]
  have hg : ∀ a b, Q' (g a) (g b) = Q a b := fun a b => by
    obtain ⟨x, rfl⟩ := (bijective_push₂_inlMap X D).2 a
    obtain ⟨y, rfl⟩ := (bijective_push₂_inlMap X D).2 b
    rw [hge, hge, hPQ', hψ, hPQ]
  obtain ⟨n, hn⟩ := exists_bound_diffeomorph_of_stablyDiffeomorphic
    (isStablyDiffeomorphic_of_formsIsometric ⟨Q, Q', g, hQ, hQ', form_injective hQ, hg⟩)
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨M, hM, U, G, K, h, W, ψw, C, Qw, E, -, hψw, hW, hC, hUC, hQw, hform, hEa, hEk, -, -⟩ :=
    exists_fillingSystem hγ D hQ hi n
  obtain ⟨M', hM', U', G', K', h', W', ψw', C', Qw', E', -, hψw', hW', hC', hUC', hQw', hform',
    hEa', hEk', -, -⟩ := exists_fillingSystem hγ D hQ' hi' n
  -- the halves of the planes are exchanged
  let T : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier := (E.trans
    ((g.toAddEquiv.prodCongr AddEquiv.prodComm).trans E'.symm)).toIntLinearEquiv
  have hT : ∀ z, E' (T z) = (g (E z).1, (E z).2.2, (E z).2.1) := fun z => by
    simp [T]
    rfl
  obtain ⟨φ, hφ, hφT⟩ := hn n le_rfl hW hW' hQw hQw' T fun a b => by
    rw [hform', hform, hT, hT, hg]
    congr 1
    exact Finset.sum_congr rfl fun l _ => add_comm _ _
  have := simplyConnectedSpace_glue M' D
  obtain ⟨u, hu, hout, huh⟩ := hcap M M' inferInstance (ψw.trans (φ.trans ψw'.symm))
    (preserves_conj hψw hψw' hφ)
  let uc : C(M.carrier, M'.carrier) := ⟨u, u.continuous⟩
  have hJ : ∀ a, E' (capped ψw' (push₂ uc a)) =
      (g (E (capped ψw a)).1, (E (capped ψw a)).2.2, (E (capped ψw a)).2.1) := fun a => by
    rw [capped_push₂ huh, hφT, hT]
  have hM₁ := h.map u hu (fun a => a.elim) hout
  have hcores : ∀ x ∈ (i '' closedBall 0 1)ᶜ, x ∈ Cᶜ := fun x hx hxC =>
    hx (image_mono ball_subset_closedBall (hC hxC))
  have hcores' : ∀ x ∈ (i' '' closedBall 0 1)ᶜ, x ∈ C'ᶜ := fun x hx hxC =>
    hx (image_mono ball_subset_closedBall (hC' hxC))
  let k₀ : C(↥Cᶜ, M.carrier) := ⟨fun x => K x,
    continuousOn_iff_continuous_domRestrict.1 fun x hx =>
      (h.isLocalDiffeomorphAt x fun hc => hx (by
        obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hc
        exact hUC j (mem_range_self _))).contMDiffAt.continuousAt.continuousWithinAt⟩
  let k₀' : C(↥C'ᶜ, M'.carrier) := ⟨fun x => K' x,
    continuousOn_iff_continuous_domRestrict.1 fun x hx =>
      (h'.isLocalDiffeomorphAt x fun hc => hx (by
        obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hc
        exact hUC' j (mem_range_self _))).contMDiffAt.continuousAt.continuousWithinAt⟩
  let ι : C(↥(i '' closedBall 0 1)ᶜ, ↥Cᶜ) :=
    ⟨fun x => ⟨x, hcores x x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι' : C(↥(i' '' closedBall 0 1)ᶜ, ↥C'ᶜ) :=
    ⟨fun x => ⟨x, hcores' x x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨n, M', inferInstance, U, _, _, U', G', K', hM₁, h', uc.comp (k₀.comp ι), k₀'.comp ι',
    fun j => (hUC j).trans hC, fun j => (hUC' j).trans hC', fun _ => rfl, fun _ => rfl,
    fun R hR δ hδ => ?_⟩
  obtain ⟨m, hm, rfl⟩ := exists_zsmul_of_generators hγ hδ
  have hR' : ∀ a b, R a b = Qw' (capped ψw' a) (capped ψw' b) := fun a b =>
    (apply_capped hψw' hQw' hR a b).symm
  -- the four kinds of classes in the coordinates of the stabilisation
  have cG : ∀ j, E' (capped ψw' (coreClass γ (hM₁.sphereTube j))) = (0, Pi.single j 1, 0) :=
    fun j => by
      rw [← push₂_coreClass_image γ (h.sphereTube j) (hM₁.sphereTube j) uc fun _ => rfl, hJ,
        hEa j, map_zero]
  have cG' : ∀ j, E' (capped ψw' (coreClass γ (h'.sphereTube j))) = (0, 0, Pi.single j 1) := hEa'
  have ck : ∀ x, E' (capped ψw' (push₂ (uc.comp (k₀.comp ι)) x)) = (push₂ (inlMap X' D)
      (ψ (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X.carrier)) x)), 0, 0) := fun x => by
    rw [← push₂_comp uc, hJ, ← push₂_comp k₀, hEk k₀ (fun _ => rfl), hge, push₂_comp]
    rfl
  have ck' : ∀ x, E' (capped ψw' (push₂ (k₀'.comp ι') x)) = (push₂ (inlMap X' D)
      (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X'.carrier)) x), 0, 0) := fun x => by
    rw [← push₂_comp k₀', hEk' k₀' (fun _ => rfl), push₂_comp ⟨Subtype.val, _⟩]
    rfl
  refine ⟨haveDualClasses_zsmul hm fun j l => ?_, fun x x' => ?_, fun x l => ?_, fun j x => ?_⟩
  · rw [hR', hform', cG, cG']
    simpa using sum_single_single j l
  · rw [hR', hform', ck, ck', hPQ']
    simp
  · rw [coreClass_zsmul, map_zsmul, hR', hform', ck, cG']
    simp
  · rw [coreClass_zsmul, map_zsmul, LinearMap.smul_apply, hR', hform', cG, ck']
    simp

/-- **Dual surgery systems of a ball**: a ball is surgered on two systems of any number of
circles with a common result, whose spheres have dual classes and whose double with the ball has
even form. -/
theorem exists_ballDualSystems (k : ℕ) {X : BordismB E3 B3}
    (hX : Nonempty (X.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (M : BordismB E3 B3) (_ : ConnectedSpace M.carrier)
      (U : Fin k → CircleModel → X.carrier) (G : Fin k → SphereModel → M.carrier)
      (K : X.carrier → M.carrier) (U' : Fin k → CircleModel → X.carrier)
      (G' : Fin k → SphereModel → M.carrier) (K' : X.carrier → M.carrier)
      (h : IsSurgerySystem X M U G K) (h' : IsSurgerySystem X M U' G' K'),
      SimplyConnectedSpace (glue M X.reverse).carrier ∧ HasEvenForm (glue M X.reverse) ∧
      ∀ R : LinearMap.BilinForm ℤ (H₂ M.carrier),
        IsHomologyIntersectionForm M.orientation R →
        ∀ γ : H₂ S2, (∀ y, ∃ m : ℤ, y = m • γ) →
          HaveDualClasses R γ h.sphereTube h'.sphereTube := by
  obtain ⟨e⟩ := hX
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace X.carrier := e.contractibleSpace
  have hX2 : Subsingleton (H₂ X.carrier) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift ℤ))
      (show (2 : ℕ) ≠ 0 by norm_num) X.carrier
  obtain ⟨D, hD, hD2, hcap⟩ := exists_cap
  have := connectedSpace_end
  have := simplyConnectedSpace_glue X D
  obtain ⟨Q, hQ, -⟩ := existsUnique_form (glue X D).orientation
  have hQ0 : Subsingleton (H₂ (glue X D).carrier) :=
    (bijective_push₂_inlMap X D).2.subsingleton
  obtain ⟨i, hi, -⟩ := exists_isBall_subset (BordismB.isGluing_glue X D)
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 4) (M := X.carrier) (n := ∞) (by simp))
    ((𝓡∂ 4).dense_interior (M := X.carrier)).nonempty subset_rfl
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨M, hM, U, G, K, h, W, ψw, C, Qw, E, σ, hψw, -, -, -, hQw, hform, hEa, -, hσ, hEσ⟩ :=
    exists_fillingSystem hγ D hQ hi k
  have := simplyConnectedSpace_glue M D
  obtain ⟨u, hu, hout, huh⟩ := hcap M M inferInstance (ψw.trans (σ.trans ψw.symm))
    (preserves_conj hψw hψw hσ)
  let uc : C(M.carrier, M.carrier) := ⟨u, u.continuous⟩
  have h' := h.map u hu (fun a => a.elim) hout
  have hform₀ : ∀ z z', Qw z z' =
      ∑ j, ((E z).2.1 j * (E z').2.2 j + (E z).2.2 j * (E z').2.1 j) := fun z z' => by
    rw [hform, Subsingleton.elim (E z).1 0, map_zero, LinearMap.zero_apply, zero_add]
  have : SimplyConnectedSpace X.reverse.carrier := inferInstanceAs (SimplyConnectedSpace X.carrier)
  have : Subsingleton (H₂ X.reverse.carrier) := hX2
  refine ⟨M, inferInstance, U, G, K, U, _, _, h, h', simplyConnectedSpace_glue M X.reverse,
    fun S hS z => ?_, fun R hR δ hδ => ?_⟩
  · have := simplyConnectedSpace_glue M X.reverse
    obtain ⟨a, rfl⟩ := (bijective_push₂_inlMap M X.reverse).2 z
    obtain ⟨R, -, hR, -, -, -, hRS, -, -⟩ :=
      glue_forms M X.reverse isIntegralHomologySphere_end hS
    rw [hRS, ← apply_capped hψw hQw hR a a, hform₀]
    exact Finset.even_sum _ fun j _ => ⟨(E (capped ψw a)).2.1 j * (E (capped ψw a)).2.2 j, by ring⟩
  obtain ⟨m, hm, rfl⟩ := exists_zsmul_of_generators hγ hδ
  refine haveDualClasses_zsmul hm fun j l => ?_
  have hc' : E (capped ψw (coreClass γ (h'.sphereTube l))) = (0, Pi.single l 1, 0) := by
    rw [← push₂_coreClass_image γ (h.sphereTube l) (h'.sphereTube l) uc fun _ => rfl,
      capped_push₂ huh, hEσ, hEa l]
  rw [← apply_capped hψw hQw hR, hform₀, hEa j, hc']
  simpa using sum_single_single j l

end SimplyConnectedFour

end
