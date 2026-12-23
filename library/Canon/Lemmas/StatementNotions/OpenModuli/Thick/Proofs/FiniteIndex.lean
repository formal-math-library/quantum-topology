/-
Groups of automorphisms of a surface with a complex structure, up to isotopy.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.FiniteCosets
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Exceptional
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Continuation
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.SurfaceAutomorphisms
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceEmbeddings

/-!
# Automorphisms of a surface up to isotopy

A group of automorphisms of a surface with a complex structure is finite up to isotopy. On discs and
annuli the complex structure need not be preserved.

## Main results

* `StatementNotions.OpenModuli.relIndex_isotopyGroup_ne_zero`
-/

open Set Function Topology Manifold TopologicalSpace Metric Filter Bundle
open StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A subgroup has finite index in another one if finitely many values tell its cosets apart. -/
theorem relIndex_ne_zero_of_finite {P T : Type*} [Group P] {H K : Subgroup P} [Finite T]
    (f : K → T) (h : ∀ a b : K, f a = f b → (a⁻¹ * b : P) ∈ H) : H.relIndex K ≠ 0 := by
  have : Finite (K ⧸ H.subgroupOf K) := finite_univ_iff.1
    (finite_setOf_coset f (p := fun _ => True) fun a b _ _ => h a b)
  exact Subgroup.index_ne_zero_of_finite

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A diffeomorphism that keeps a component restricts to it. -/
theorem exists_diffeomorph_component {φ : Equiv.Perm S}
    (hφ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) {C : Opens S} {x : S}
    (hC : (C : Set S) = connectedComponent x) (hx : φ x ∈ connectedComponent x) :
    ∃ k : C ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C, ∀ y, (k y : S) = φ y := by
  refine Manifold.exists_diffeomorph_opens (fun y _ => hφ y) φ.injective.injOn ?_
  have h := (hφ.diffeomorphOfBijective φ.bijective).toHomeomorph.image_connectedComponentIn
    (mem_univ x)
  rw [connectedComponentIn_univ, image_univ, Homeomorph.range_coe, connectedComponentIn_univ] at h
  rw [hC]
  exact h.trans (connectedComponent_eq hx).symm

variable {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x} {K : Set S}
  {G : Subgroup (Equiv.Perm S)}

/-- Finitely many values tell how a group of automorphisms acts on a component that is neither a
disc nor an annulus. -/
theorem exists_finite_rigid (o : Manifold.Orientation (𝓡∂ 2) S) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ fun x =>
      TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) x (J x))
    (hK : IsOpen K) {x : S} (hb : (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty)
    (hx : (connectedComponent x ∩ K).Nonempty ∨ IsCompact (connectedComponent x))
    (hxe : ¬ IsExceptional x) (hG : ∀ φ ∈ G, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hGC : ∀ φ ∈ G, φ x ∈ connectedComponent x) (hGK : ∀ φ ∈ G, ∀ y ∈ K, φ y = y)
    (hGJ : ∀ φ ∈ G, ∀ y ∈ connectedComponent x, ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ y (J y v) =
      J (φ y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ y v)) :
    ∃ (T : Type) (_ : Finite T) (f : G → T), ∀ φ ψ : G, f φ = f ψ →
      ∀ y ∈ connectedComponent x, φ.1 y = ψ.1 y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose k hk using fun φ : G =>
    exists_diffeomorph_component (hG φ φ.2) (C := C) rfl (hGC φ φ.2)
  have hC : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ((↑) : C → S) := isLocalDiffeomorph_subtype_val C
  obtain ⟨J', hJ2', hJ', hJJ⟩ := exists_pullback_structure hC hJ2 hJ
  have hkJ : ∀ φ y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (k φ) y (J' y v) =
      J' (k φ y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (k φ) y v) := fun φ y v => by
    have h1 : ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (k φ y)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (k φ) y v) = mfderiv (𝓡∂ 2) (𝓡∂ 2) φ.1 (y : S)
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) y v) := fun v => by
      have h2 := mfderiv_comp y (hC.mdifferentiable (by simp) (k φ y))
        ((k φ).mdifferentiable (by simp) y)
      have h3 := mfderiv_comp y ((hG φ φ.2).mdifferentiable (by simp) (y : S))
        (hC.mdifferentiable (by simp) y)
      rw [show (φ.1 : S → S) ∘ ((↑) : C → S) = (↑) ∘ k φ from funext fun y => (hk φ y).symm] at h3
      exact DFunLike.congr_fun (h2.symm.trans h3) v
    refine ((hC (k φ y)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    show mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (k φ y) _ =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ((↑) : C → S) (k φ y) _
    rw [h1, hJJ, hGJ φ φ.2 y y.2, hJJ, h1, hk]
  rcases hx with ⟨z, hzC, hzK⟩ | hc
  · refine ⟨Unit, inferInstance, fun _ => (), fun φ ψ _ y hy => ?_⟩
    have h : ∀ φ, (k φ ⟨y, hy⟩ : S) = y := fun φ => congrArg Subtype.val
      (eq_of_eventually_eq hJ2' hJ' ((k φ).mdifferentiable (by simp)) (hkJ φ) (x₀ := ⟨z, hzC⟩) (by
        filter_upwards [(hK.preimage continuous_subtype_val).mem_nhds hzK] with w hw using
          Subtype.ext ((hk φ w).trans (hGK φ φ.2 w hw))) ⟨y, hy⟩)
    exact (hk φ ⟨y, hy⟩).symm.trans ((h φ).trans ((h ψ).symm.trans (hk ψ ⟨y, hy⟩)))
  · have : CompactSpace C := isCompact_iff_compactSpace.1 hc
    obtain ⟨b, hbC, hb⟩ := hb
    have hfin := finite_holomorphic (o.restrictOpens C)
      ⟨⟨b, hbC⟩, ((hC ⟨b, hbC⟩).isBoundaryPoint_iff (by simp)).2 hb⟩
      ⟨fun e => hxe (.inl ⟨e⟩)⟩ ⟨fun e => hxe (.inr ⟨e.trans annulusHomeo⟩)⟩ hJ2' hJ'
    refine ⟨_, hfin.to_subtype, fun φ => ⟨k φ, hkJ φ⟩, fun φ ψ h y hy => ?_⟩
    have h' : k φ = k ψ := congrArg Subtype.val h
    rw [← hk φ ⟨y, hy⟩, ← hk ψ ⟨y, hy⟩, h']

omit [T2Space S] in
/-- Finitely many values tell how a group of diffeomorphisms permutes the boundary circles of a
compact component. -/
theorem exists_finite_circles {x : S} (hc : IsCompact (connectedComponent x))
    (hG : ∀ φ ∈ G, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hGC : ∀ φ ∈ G, ∀ y, φ y ∈ connectedComponent y) :
    ∃ (T : Type) (_ : Finite T) (f : G → T), ∀ φ ψ : G, f φ = f ψ → ∀ y ∈ connectedComponent x,
      y ∈ (𝓡∂ 2).boundary S → (φ⁻¹ * ψ).1 y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hc
  have hbd : ∀ y : C, y ∈ (𝓡∂ 2).boundary C ↔ (y : S) ∈ (𝓡∂ 2).boundary S := fun y =>
    (isLocalDiffeomorph_subtype_val (n := ∞) C y).isBoundaryPoint_iff (by simp)
  let B : Set S := (𝓡∂ 2).boundary S ∩ connectedComponent x
  have hi : Continuous fun y : (𝓡∂ 2).boundary C => (⟨y.1, (hbd _).1 y.2, y.1.2⟩ : B) := by
    fun_prop
  have := finite_connectedComponents_boundary (S := C)
  have : Finite (ConnectedComponents B) := .of_surjective hi.connectedComponentsMap fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨.mk ⟨⟨y.1, y.2.2⟩, (hbd _).2 y.2.1⟩, rfl⟩
  obtain ⟨f, hf⟩ := exists_component_map B
  let Φ : G → S ≃ₜ S := fun φ =>
    { φ.1 with
      continuous_toFun := (hG φ φ.2).contMDiff.continuous
      continuous_invFun := (hG _ (φ⁻¹).2).contMDiff.continuous }
  have hΦ : ∀ φ y, Φ φ y ∈ B ↔ y ∈ B := fun φ y => by
    refine and_congr (((hG φ φ.2) y).isBoundaryPoint_iff (by simp)).symm ?_
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
      connectedComponent_eq (hGC φ φ.2 y)]
    rfl
  refine ⟨_, inferInstance, fun φ => f ⟨Φ φ, hΦ φ⟩, fun φ ψ h y hy hyb => ?_⟩
  exact connectedComponentIn_mono y inter_subset_left
    (hf ⟨Φ ψ, hΦ ψ⟩ ⟨Φ φ, hΦ φ⟩ h.symm y ⟨hyb, hy⟩)

/-- **Automorphisms up to isotopy.** In a group of diffeomorphisms that preserve a complex
structure, except on discs and annuli, those isotopic to the identity have finite index. -/
theorem relIndex_isotopyGroup_ne_zero [Finite (ConnectedComponents S)]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞ fun x =>
      TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) x (J x))
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) (hK : IsOpen K)
    (hKe : ∀ x ∈ K, ¬ IsExceptional x)
    (hx : ∀ x : S, (connectedComponent x ∩ K).Nonempty ∨ IsCompact (connectedComponent x))
    (hG : ∀ φ ∈ G, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ) (hGo : ∀ φ ∈ G, o.Preserves o φ)
    (hGK : ∀ φ ∈ G, ∀ x ∈ K, φ x = x)
    (hGJ : ∀ φ ∈ G, ∀ x, ¬ IsExceptional x → ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J x v) =
      J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) : (isotopyGroup (𝓡∂ 2) K).relIndex G ≠ 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hcont : ∀ φ : G, Continuous φ.1 := fun φ => (hG φ φ.2).contMDiff.continuous
  let G' : Subgroup (Equiv.Perm S) :=
    { carrier := {φ | φ ∈ G ∧ ∀ x, (φ x : ConnectedComponents S) = x}
      one_mem' := ⟨one_mem _, fun _ => rfl⟩
      mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, fun x => (h.2 _).trans (h'.2 x)⟩
      inv_mem' := fun {φ} h => ⟨inv_mem h.1, fun x =>
        (h.2 (φ⁻¹ x)).symm.trans (congrArg _ (φ.apply_symm_apply x))⟩ }
  refine Subgroup.relIndex_ne_zero_trans (K := G') ?_ ?_
  · have hGC : ∀ φ ∈ G', ∀ x, φ x ∈ connectedComponent x := fun φ hφ x =>
      ConnectedComponents.coe_eq_coe'.1 (hφ.2 x)
    have h : ∀ i : ConnectedComponents S, ∃ (T : Type) (_ : Finite T) (f : G' → T), ∀ φ ψ : G',
        f φ = f ψ → ∀ y ∈ connectedComponent (Quot.out i),
          (¬ IsExceptional y → (φ⁻¹ * ψ).1 y = y) ∧ (y ∈ (𝓡∂ 2).boundary S →
            (φ⁻¹ * ψ).1 y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) y) := fun i => by
      by_cases hi : IsExceptional (Quot.out i)
      · obtain ⟨T, hT, f, hf⟩ := exists_finite_circles (G := G') hi.isCompact
          (fun φ hφ => hG φ hφ.1) hGC
        exact ⟨T, hT, f, fun φ ψ h y hy =>
          ⟨fun he => (he (isClopen_isExceptional.connectedComponent_subset hi hy)).elim,
            hf φ ψ h y hy⟩⟩
      · obtain ⟨T, hT, f, hf⟩ := exists_finite_rigid (G := G') o hJ2 hJ hK (hb _) (hx _) hi
          (fun φ hφ => hG φ hφ.1) (fun φ hφ => hGC φ hφ _) (fun φ hφ => hGK φ hφ.1)
          fun φ hφ y hy => hGJ φ hφ.1 y
            (isClopen_isExceptional.compl.connectedComponent_subset hi hy)
        refine ⟨T, hT, f, fun φ ψ h y hy => ?_⟩
        have h1 : (φ⁻¹ * ψ).1 y = y := φ.1.symm_apply_eq.2 (hf φ ψ h y hy).symm
        exact ⟨fun _ => h1, fun hyb => h1.symm ▸ mem_connectedComponentIn hyb⟩
    choose T hT f hf using h
    refine relIndex_ne_zero_of_finite (fun φ i => f i φ) fun φ ψ h => ?_
    have hmem : ∀ x : S, x ∈ connectedComponent (Quot.out (x : ConnectedComponents S)) := fun x =>
      ConnectedComponents.coe_eq_coe'.1 (Quot.out_eq (x : ConnectedComponents S)).symm
    exact mem_isotopyGroup_of_isExceptional (o := o)
      (φ := { toEquiv := (φ⁻¹ * ψ).1
              contMDiff_toFun := (hG _ (φ⁻¹ * ψ).2.1).contMDiff
              contMDiff_invFun := (hG _ (φ⁻¹ * ψ)⁻¹.2.1).contMDiff }) (hGo _ (φ⁻¹ * ψ).2.1)
      (fun x => (hf _ φ ψ (congrFun h _) x (hmem x)).2)
      (fun x => (hf _ φ ψ (congrFun h _) x (hmem x)).1) hKe
  · exact relIndex_ne_zero_of_finite (fun φ => (hcont φ).connectedComponentsMap) fun φ ψ h =>
      ⟨mul_mem (inv_mem φ.2) ψ.2, fun x =>
        (congrArg (hcont φ⁻¹).connectedComponentsMap (congrFun h x)).symm.trans
          (congrArg _ (φ.1.symm_apply_apply x))⟩

end StatementNotions.OpenModuli
