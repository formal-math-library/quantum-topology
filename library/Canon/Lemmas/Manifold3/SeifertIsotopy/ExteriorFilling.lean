/-
Filling all tubes of a family but one.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedEnds

/-!
# Filling all tubes but one

A manifold less the cores of finitely many disjoint tubes maps onto the complement of one of
these cores on fundamental groups, and a homomorphism extends when it kills the meridians of the
other tubes.

## Main results

* `Manifold3.surjective_and_exists_monoidHom_of_tubes_ne`.
-/

open Set Topology FundamentalGroup NormalSurfaces.SeifertClass

universe u v

namespace Manifold3

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : SeifertFibration M} {r : ℕ}
  {V : Fin (r + 1) → S.FibredTube}

/-- **The tubes but one kill their meridians only.** -/
theorem surjective_and_exists_monoidHom_of_tubes_ne
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    {U : Set M} (hU : U = (⋃ l, (V l).core)ᶜ) [PathConnectedSpace U] {x₀ : U}
    (hA : ∀ k y, (V k).boundaryPoint y ∈ U)
    (t : ∀ k, Path (boundaryMap (V k) (hA k) (1, 1)) x₀) (i : Fin (r + 1))
    (hUA : U ⊆ (V i).coreᶜ) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hUA) x₀) ∧
      (∀ k, k ≠ i → FundamentalGroup.map (ContinuousMap.inclusion hUA) x₀
        (fundamentalGroupMulEquivOfPath (t k) (FundamentalGroup.map
          (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0))) = 1) ∧
      ∀ {H : Type v} [Group H] (θ : FundamentalGroup U x₀ →* H),
        (∀ k, k ≠ i → θ (fundamentalGroupMulEquivOfPath (t k) (FundamentalGroup.map
          (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0))) = 1) →
        ∃ φ : FundamentalGroup ↥(V i).coreᶜ (ContinuousMap.inclusion hUA x₀) →* H,
          ∀ y, φ (FundamentalGroup.map (ContinuousMap.inclusion hUA) x₀ y) = θ y := by
  classical
  have hcl : ∀ l, IsClosed (V l).core := fun l => (V l).isClosedEmbedding.isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)
  have hUo : IsOpen U := hU ▸ (isClosed_iUnion_of_finite hcl).isOpen_compl
  have hto : ∀ k, IsOpenEmbedding (V k).openTube := fun k =>
    (V k).isTube_openTube.isOpenEmbedding
  have hoff := openTube_mem_iff hV hU
  have hne : ∀ k, k ≠ i → ∀ a, (V k).openTube a ∈ (V i).coreᶜ := by
    rintro k hk a ⟨b, -, hb⟩
    exact disjoint_left.1 (hV hk) ⟨_, rfl⟩ ⟨b, hb⟩
  -- the subspace
  let W : Set ↥(V i).coreᶜ := Subtype.val ⁻¹' U
  let e : U ≃ₜ W :=
    { toFun := fun x => ⟨⟨x, hUA x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : PathConnectedSpace W := e.surjective.pathConnectedSpace e.continuous
  let φ : {k // k ≠ i} → ℂ × Circle → ↥(V i).coreᶜ := fun k a => ⟨_, hne k.1 k.2 a⟩
  have hφ : ∀ k, IsOpenEmbedding (φ k) := fun k => IsOpenEmbedding.of_comp _
    (hcl i).isOpen_compl.isOpenEmbedding_subtypeVal (hto k.1)
  have hoffW : ∀ k a, φ k a ∈ W ↔ a.1 ≠ 0 := fun k a => hoff k.1 a
  have hdisj : Pairwise fun k l => range (φ k) ∩ range (φ l) ⊆ W := by
    rintro k l hkl y ⟨⟨a, rfl⟩, b, hb⟩
    exact absurd ⟨_, congrArg Subtype.val hb⟩
      (disjoint_left.1 (hV fun h => hkl (Subtype.ext h)) ⟨_, rfl⟩)
  have hcov : W ∪ ⋃ k, range (φ k) = univ := eq_univ_of_forall fun y => by
    by_cases hy : (y : M) ∈ U
    · exact Or.inl hy
    · obtain ⟨k, a, ha, he⟩ := mem_iUnion.1 (not_not.1 fun h => hy (hU.symm.subset h))
      refine Or.inr (mem_iUnion.2 ⟨⟨k, ?_⟩, (0, a.2), Subtype.ext ?_⟩)
      · rintro rfl
        exact y.2 ⟨a, ha, he⟩
      · rw [← he]
        exact congrArg (V k).toFun (Prod.ext (Subtype.ext ((discMap_zero 0 1).trans ha.symm)) rfl)
  obtain ⟨hsurj, hext⟩ :=
    surjective_and_exists_monoidHom_of_solidTori (isOpen_induced hUo) hφ hoffW hdisj hcov (e x₀)
  let inc : C(W, ↥(V i).coreᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
  let eC : C(U, W) := e
  let eS : C(W, U) := e.symm
  have hje : ∀ y, FundamentalGroup.map (ContinuousMap.inclusion hUA) x₀ y =
      FundamentalGroup.map inc (e x₀) (FundamentalGroup.map eC x₀ y) := fun y =>
    map_comp_apply inc eC x₀ y
  have hinv : ∀ y, FundamentalGroup.map eC x₀ (FundamentalGroup.map eS (e x₀) y) = y := fun y => by
    refine (map_comp_apply eC eS (e x₀) y).symm.trans ?_
    show FundamentalGroup.map (ContinuousMap.id W) (e x₀) y = y
    exact map_id_apply _ _
  refine ⟨fun y => ?_, fun k hk => ?_, fun {H} _ θ h0 => ?_⟩
  · obtain ⟨w, hw⟩ := hsurj y
    exact ⟨FundamentalGroup.map eS (e x₀) w, (hje _).trans ((congrArg _ (hinv w)).trans hw)⟩
  · exact map_meridian_eq_one hV hU hA t hUA k fun z => hne k hk _
  · have hμ : ∀ k : {k // k ≠ i},
        RepresentsLoop (fundamentalGroupMulEquivOfPath (t k.1)
          (FundamentalGroup.map (boundaryMap (V k.1) (hA k.1)) _ (torusClass (1, 1) 1 0)))
          (meridianIn (hto k.1).continuous (hoff k.1)) := fun k =>
      (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_meridianIn (V k.1)
        (fun a ha => hU ▸ toFun_mem_compl_iUnion_core hV k.1 ha) _ (hoff k.1) (1, 1))
    let θW : FundamentalGroup W (e x₀) →* H := θ.comp (FundamentalGroup.map eS (e x₀))
    obtain ⟨φ', hφ'⟩ := hext θW (fun k => PathConnectedSpace.somePath _ _) fun k z => by
      obtain ⟨N, rfl⟩ := exists_eq_circleClass_zpow z
      refine (congrArg θW ((congrArg _ (map_zpow _ _ N)).trans (map_zpow _ _ N))).trans
        ((map_zpow θW _ N).trans ?_)
      refine (congrArg (· ^ N) ?_).trans (one_zpow N)
      have hloop : RepresentsLoop (FundamentalGroup.map eS (e x₀) _)
          (meridianIn (hto k.1).continuous (hoff k.1)) :=
        ((representsLoop_mulEquivOfPath_iff
          (PathConnectedSpace.somePath (meridianIn (hφ k).continuous (hoffW k) 1) (e x₀))).2
          ((representsLoop_circleClass (ContinuousMap.id Circle)).map _)).map eS
      obtain ⟨v, hv⟩ := isConj_iff.1 ((hμ k).isConj hloop)
      show θ _ = 1
      refine (congrArg θ hv.symm).trans ?_
      rw [map_mul, map_mul, map_inv, h0 k.1 k.2, mul_one, mul_inv_cancel]
    refine ⟨φ', fun y => ?_⟩
    rw [hje]
    refine (hφ' _).trans (congrArg θ ?_)
    refine (map_comp_apply eS eC x₀ y).symm.trans ?_
    show FundamentalGroup.map (ContinuousMap.id U) x₀ y = y
    exact map_id_apply _ _

end Manifold3
