/-
Markings adapted to a gluing on a surface with two boundary circles.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.StableMappingClass.SeparatingCurve.Amalgam
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction
import Canon.Lemmas.Surface.TypeCompact
import Canon.StableMappingClass.Stability

/-!
# Markings adapted to a gluing

If `S₁` is obtained from a surface `S` of type `(g, 1)` by gluing on a surface of type `(k, 2)`,
there are markings of the group of `S` at a point of the boundary and of `S₁` at a point of its
boundary such that loops of `S` are words in the first `g` handles, loops of the glued piece give
the last `k` and both boundary circles are relators up to inversion of the first.

## Main results

* `StableMappingClass.exists_adaptedMarkings`: the markings, with the action of a map that
  extends a map of `S` by the identity.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) X}
  {e : S → X} {g k : ℕ}

/-- **Adapted markings.**  The markings, and how a map of `X` that extends a map of `S` by the
identity acts in them. -/
theorem exists_adaptedMarkings (hS : IsOfType S g 1 0) (hX : IsOfType X (g + k) 1 0)
    (he : IsGluingOn o o' e k 2) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) (c' : C(Circle, X)) (hci' : Injective c')
    (hc' : range c' = (𝓡∂ 2).boundary X) :
    ∃ (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
      (μ' : FundamentalGroup X (c' 1) ≃* FreeGroup (Fin (g + k) ⊕ Fin (g + k))) (ε : ℤˣ),
      μ (circleClass c) = surfaceRelator g ^ (ε : ℤ) ∧
      μ' (circleClass c') = surfaceRelator (g + k) ∧
      ∀ (f : C(S, S)) (F : C(X, X)) (hf : f (c 1) = c 1) (hF : F (c' 1) = c' 1),
        (∀ p, F (e p) = e (f p)) → (∀ q ∉ range e, F q = q) →
        (∀ p, μ' (mapOfEq F hF (μ'.symm (firstHandles g k (μ p)))) =
          firstHandles g k (μ (mapOfEq f hf p))) ∧
        ∀ u, μ' (mapOfEq F hF (μ'.symm (lastHandles g k u))) = lastHandles g k u := by
  have hd := he.disjoint_range_boundary (hc ▸ isPreconnected_range c.continuous)
  obtain ⟨hcl, hes, -, heo, -, hBt⟩ := he
  have : CompactSpace S := hS.compactSpace
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  -- the two sides
  obtain ⟨U, φ, hU, hUsub, hlo, hhi, hmid⟩ := exists_bicollar_range hcl hes heo hd c hci hc
  have hbd : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hc ▸ mem_range_self z
  have hecB : ∀ z, e (c z) ∈ closure (range e)ᶜ := fun z =>
    ((range_inter_closure_compl hcl hes heo hd).ge (mem_image_of_mem e (hbd z))).2
  let A : Set X := range e
  let B : Set X := closure (range e)ᶜ
  have hcov : A ∪ B = univ := eq_univ_of_forall fun x =>
    (em (x ∈ A)).imp id fun h => subset_closure h
  have hout : ∀ z, c' z ∈ Aᶜ := fun z => fun h =>
    disjoint_left.1 hd h (hc' ▸ mem_range_self z)
  let eS : S ≃ₜ ↥A := hcl.isEmbedding.toHomeomorph
  let γA : C(Circle, ↥A) := (eS : C(S, ↥A)).comp c
  let γB : C(Circle, ↥B) := ⟨fun z => ⟨e (c z), hecB z⟩,
    (hes.continuous.comp c.continuous).subtype_mk _⟩
  let δ : C(Circle, ↥B) := ⟨fun z => ⟨c' z, subset_closure (hout z)⟩, c'.continuous.subtype_mk _⟩
  have hγBi : Injective γB := fun z w h => hci (hcl.injective (congrArg Subtype.val h))
  have hδi : Injective δ := fun z w h => hci' (congrArg Subtype.val h)
  have hpA : ∀ z, ¬ IsPlanarAt (γA z) := fun z =>
    (not_isPlanarAt_sides hcl hes heo hd (hbd z)).1
  have hpB : ∀ z, ¬ IsPlanarAt (γB z) := fun z =>
    (not_isPlanarAt_sides hcl hes heo hd (hbd z)).2 (hecB z)
  have hincl : IsOpenEmbedding (inclusion (subset_closure : Aᶜ ⊆ B)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    exact hcl.isClosed_range.isOpen_compl.preimage continuous_subtype_val
  have hpδ : ∀ z, ¬ IsPlanarAt (δ z) := fun z h => by
    have h' := (isPlanarAt_subtype_iff (x := (⟨c' z, hout z⟩ : ↥Aᶜ))
      hcl.isClosed_range.isOpen_compl).2
      ((isPlanarAt_iff_of_isOpenEmbedding hincl (x := ⟨c' z, hout z⟩)).1 h)
    exact not_isPlanarAt_of_isBoundaryPoint _ finrank_euclideanSpace_fin
      (hc' ▸ mem_range_self z : c' z ∈ (𝓡∂ 2).boundary X) h'
  have hdisj : Disjoint (range γB) (range δ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hout w ⟨c z, (congrArg Subtype.val hw).symm⟩
  have hAt : IsOfType ↥A g 1 0 := hS.of_homeomorph eS
  -- the bases of the sides
  obtain ⟨ψ, ε, y, hψ, hy, hψy⟩ := exists_mulEquiv_two_circles hBt γB δ hγBi hδi hpB hpδ hdisj
  obtain ⟨eA, heA⟩ := exists_mulEquiv_one_circle hAt γA (eS.injective.comp hci) hpA ε
  let mA : FundamentalGroup ↥A (γA 1) →* FundamentalGroup X (e (c 1)) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  let mB : FundamentalGroup ↥B (γB 1) →* FundamentalGroup X (e (c 1)) :=
    mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ rfl
  have hm : mA (circleClass γA) = mB (circleClass γB) :=
    (mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) (circleClass γA)).trans
      (mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) (circleClass γB)).symm
  let P : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) := FreeGroup.of (Sum.inr 0)
  have hPψ : P = ψ (circleClass γB) ^ (ε : ℤ) := by
    rw [hψ, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hRA : surfaceRelator g = eA (circleClass γA) ^ (ε : ℤ) := by
    rw [heA, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hx : (mB.comp ψ.symm.toMonoidHom) P = (mA.comp eA.symm.toMonoidHom) (surfaceRelator g) := by
    rw [hPψ, hRA]
    simp [hm]
  obtain ⟨E, hEA, hEB, -⟩ := exists_mulEquiv_free_of_amalgam (mA.comp eA.symm.toMonoidHom)
    (mB.comp ψ.symm.toMonoidHom) hx fun H _ f f' hff => by
      obtain ⟨Θ, ⟨h1, h2⟩, hu⟩ := FiniteOrderSimple.existsUnique_monoidHom_sides hU φ
        (A := A) (B := B) hcl.isClosed_range isClosed_closure
        (isConnected_iff_connectedSpace.2 hAt.connectedSpace)
        (isConnected_iff_connectedSpace.2 hBt.connectedSpace) hcov hUsub hlo hhi
        (γA := γA) (γB := γB) (b := e (c 1)) (fun z => (hmid z).symm) rfl rfl (fun z => rfl)
        (f.comp eA.toMonoidHom) (f'.comp ψ.toMonoidHom) (by
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, heA, hψ, map_zpow, hff])
      refine ⟨Θ, ⟨?_, ?_⟩, fun Θ' h' => hu Θ' ⟨?_, ?_⟩⟩
      · rw [← MonoidHom.comp_assoc, h1]; ext a; simp
      · rw [← MonoidHom.comp_assoc, h2]; ext a; simp
      · rw [← h'.1]; ext a; simp [mA]
      · rw [← h'.2]; ext a; simp [mB]
  have hfirst : ∀ p, E (mA p) = firstHandles g k (eA p) := fun p => by
    simpa using hEA (eA p)
  have hlast : ∀ u, E (mB (ψ.symm (FreeGroup.map Sum.inl u))) = lastHandles g k u := hEB
  -- once round the circle
  obtain ⟨q, hq⟩ : RepresentsLoop (ψ.symm P * y * (ψ.symm P)⁻¹) δ := hy.conj _
  have hy' : E (mB (ψ.symm P * y * (ψ.symm P)⁻¹)) = surfaceRelator (g + k) := by
    have hP : E (mB (ψ.symm P)) = firstHandles g k (surfaceRelator g) := by
      have h := congrArg E hx
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h
      rw [h, hfirst, eA.apply_symm_apply]
    rw [← ψ.symm_apply_apply y, hψy, show FreeGroup.of (Sum.inr 0) = P from rfl]
    simp only [map_mul, map_inv, hP, hlast]
    rw [
      show surfaceRelator (g + k) = firstHandles g k (surfaceRelator g) *
        lastHandles g k (surfaceRelator k) from FiniteOrderSimple.surfaceRelator_add g k]
    group
  let r : Path (e (c 1)) (c' 1) := q.map continuous_subtype_val
  have hbij : Bijective (mapOfEq (eS : C(S, ↥A)) (rfl : (eS : C(S, ↥A)) (c 1) = γA 1)) :=
    bijective_mapOfEq_of_homotopicRel _ (eS.symm : C(↥A, S)) rfl (eS.symm_apply_apply _)
      (by rw [show (eS.symm : C(↥A, S)).comp (eS : C(S, ↥A)) = ContinuousMap.id S from
        ContinuousMap.ext eS.symm_apply_apply]; exact .refl _)
      (by rw [show (eS : C(S, ↥A)).comp (eS.symm : C(↥A, S)) = ContinuousMap.id ↥A from
        ContinuousMap.ext eS.apply_symm_apply]; exact .refl _)
  let μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (MulEquiv.ofBijective _ hbij).trans eA
  let μ' : FundamentalGroup X (c' 1) ≃* FreeGroup (Fin (g + k) ⊕ Fin (g + k)) :=
    (fundamentalGroupMulEquivOfPath r).symm.trans E
  refine ⟨μ, μ', ε, ?_, ?_, fun f F hf hF hcomm hoff => ?_⟩
  · change eA (mapOfEq (eS : C(S, ↥A)) rfl (circleClass c)) = _
    rw [← heA]
    exact congrArg eA (mapOfEq_rfl_apply _ (circleClass c))
  · change E ((fundamentalGroupMulEquivOfPath r).symm (circleClass c')) = _
    rw [← hy']
    refine congrArg E ((MulEquiv.symm_apply_eq _).2 ?_)
    have h := mapOfEq_mulEquivOfPath ⟨Subtype.val, continuous_subtype_val⟩
      (rfl : _ = e (c 1)) (rfl : _ = c' 1) q (ψ.symm P * y * (ψ.symm P)⁻¹)
    rw [hq] at h
    refine Eq.trans ?_ h
    rw [mapOfEq_apply]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl)))
  -- the action
  have hfix : ∀ x ∈ B, F x = x := closure_minimal (fun x hx => hoff x hx)
    (isClosed_eq F.continuous continuous_id)
  have hFb : F (e (c 1)) = e (c 1) := hfix _ (hecB 1)
  have hμ' : ∀ w, μ' (mapOfEq F hF (μ'.symm w)) = E (mapOfEq F hFb (E.symm w)) := fun w => by
    change E ((fundamentalGroupMulEquivOfPath r).symm
      (mapOfEq F hF (fundamentalGroupMulEquivOfPath r (E.symm w)))) = _
    rw [mapOfEq_mulEquivOfPath_self F hFb hF r (fun t => hfix _ (q t).2),
      MulEquiv.symm_apply_apply]
  refine ⟨fun p => ?_, fun u => ?_⟩ <;> rw [hμ']
  · have hA : ∀ p, mA (mapOfEq (eS : C(S, ↥A)) rfl p) = mapOfEq ⟨e, hes.continuous⟩ rfl p :=
      fun p => DFunLike.congr_fun
        (mapOfEq_comp (eS : C(S, ↥A)) ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl rfl) p
    have hfirst' : ∀ p, E (mapOfEq ⟨e, hes.continuous⟩ rfl p) = firstHandles g k (μ p) :=
      fun p => by rw [← hA, hfirst]; rfl
    rw [← hfirst', E.symm_apply_apply, ← hfirst']
    refine congrArg E ?_
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      mapOfEq_comp ⟨e, hes.continuous⟩ F rfl hFb hFb,
      mapOfEq_comp f ⟨e, hes.continuous⟩ hf rfl (congrArg e hf)]
    refine DFunLike.congr_fun (mapOfEq_eq_of_homotopicRel ?_ _ _) p
    rw [show F.comp ⟨e, hes.continuous⟩ = (⟨e, hes.continuous⟩ : C(S, X)).comp f from
      ContinuousMap.ext hcomm]
    exact .refl _
  · rw [← hlast, E.symm_apply_apply]
    refine congrArg E ?_
    refine (DFunLike.congr_fun (mapOfEq_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) F
      (rfl : _ = e (c 1)) hFb hFb) (ψ.symm (FreeGroup.map Sum.inl u))).trans ?_
    refine DFunLike.congr_fun (mapOfEq_eq_of_homotopicRel ?_ _ _) _
    rw [show F.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) from
        ContinuousMap.ext fun x => hfix x x.2]
    exact .refl _

end StableMappingClass
