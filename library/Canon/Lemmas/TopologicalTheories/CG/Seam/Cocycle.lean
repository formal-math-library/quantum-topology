/-
Additive cocycles of degree one on a glued manifold.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.CocycleGluing
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cocycle

/-!
# Gluing additive cocycles

Two cocycles of degree one on the pieces of a glued manifold with the same values on all loops of
the common boundary are, up to the increases of functions on the points, the restrictions of one
cocycle of the glued manifold.  The common boundary may have several components.

## Main results

* `FarTopology.CG.exists_eq_on_open`: a cocycle read along a retraction of an open set.
* `FarTopology.CG.exists_glued_cocycle`: the glued cocycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open FarTopology.Rho (liftThrough apply_liftThrough)

noncomputable section

namespace FarTopology.CG

variable {G : Type} [AddCommGroup G]

/-- A cochain read along a map of an open set has vanishing coboundary there, if it is a
cocycle. -/
theorem exists_eq_on_open {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {U : Set X}
    (r : C(U, V)) {φ : singularCochain V G 1} (hφ : φ ∈ singularCocyclesB ℤ V G 1) :
    ∃ α : singularCochain X G 1, IsVanishingOn (singularCoboundary ℤ X G 1 α) U ∧
      ∀ e (h : ∀ t, toMap e t ∈ U), α e = φ (singularSimplexMap 1 r (restrictSimplex e h)) := by
  classical
  let α : singularCochain X G 1 := fun e =>
    if h : ∀ t, toMap e t ∈ U then φ (singularSimplexMap 1 r (restrictSimplex e h)) else 0
  refine ⟨α, fun τ hτ => ?_, fun e h => dif_pos h⟩
  have h0 := congrFun (mem_singularCocycles_iff.1 hφ) (singularSimplexMap 2 r
      (restrictSimplex τ hτ))
  rw [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h0
  rw [singularCoboundary_apply_eq_sum, ← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∀ t, toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) t ∈ U := fun t => by
    rw [δ_eq_reindex, reindex, toMap_ofMap]
    exact hτ _
  rw [show α _ = _ from dif_pos hi]
  refine congrArg (fun q => (-1 : ℤ) ^ (i : ℕ) • φ q) (ext_toMap fun t => ?_)
  simp only [δ_eq_reindex, reindex, toMap_singularSimplexMap, toMap_ofMap,
    ContinuousMap.comp_apply]
  exact congrArg r (Subtype.ext (by simp [toMap_restrictSimplex]))

/-- Adding the increase of a function on the points to a cocycle gives a cocycle. -/
theorem add_increase_mem_singularCocycles {X : Type} [TopologicalSpace X]
    {φ : singularCochain X G 1} (hφ : φ ∈ singularCocyclesB ℤ X G 1) (κ : X → G) :
    (fun e => φ e + (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0)))) ∈
      singularCocyclesB ℤ X G 1 := by
  let ψ : singularCochain X G 0 := fun σ => κ (toMap σ (stdSimplex.vertex 0))
  have h : (fun e => φ e + (κ (toMap e (stdSimplex.vertex 1)) -
      κ (toMap e (stdSimplex.vertex 0)))) = φ + singularCoboundary ℤ X G 0 ψ := funext fun e => by
    rw [Pi.add_apply, singularCoboundary_apply_eq_sum]
    simp [ψ, Fin.sum_univ_two, δ_eq_reindex, reindex, sub_eq_add_neg]
  rw [h]
  exact add_mem hφ (mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℤ X G 0 ψ))

variable {M V W X : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace X] [T2Space X] {iV : C(M, V)} {iW : C(M, W)}

/-- **The glued cocycle.**  No connectedness of the common boundary is needed. -/
theorem exists_glued_cocycle (S : Rho.Glued iV iW X) {aV : singularCochain V G 1}
    (hV : aV ∈ singularCocyclesB ℤ V G 1) {aW : singularCochain W G 1}
    (hW : aW ∈ singularCocyclesB ℤ W G 1)
    (hloop : ∀ (x : M) (γ : Path x x),
      aV (singularSimplexMap 1 iV (ofPath γ)) = aW (singularSimplexMap 1 iW (ofPath γ))) :
    ∃ a ∈ singularCocyclesB ℤ X G 1, ∃ (κV : V → G) (κW : W → G),
      (∀ e, a (singularSimplexMap 1 S.eA e) = aV e +
        (κV (toMap e (stdSimplex.vertex 1)) - κV (toMap e (stdSimplex.vertex 0)))) ∧
      ∀ e, a (singularSimplexMap 1 S.eB e) = aW e +
        (κW (toMap e (stdSimplex.vertex 1)) - κW (toMap e (stdSimplex.vertex 0))) := by
  classical
  -- make the cocycles agree exactly on the boundary
  obtain ⟨κ, hκ⟩ := exists_eq_add_sub_of_class_eq
    (φ := singularCocycleMap ℤ G 1 iV ⟨aV, hV⟩) (φ' := singularCocycleMap ℤ G 1 iW ⟨aW, hW⟩)
    (class_eq_of_forall_ofPath_eq hloop)
  have hiW : Injective iW := fun y y' h => S.seam.isEmbedding_mid.injective <| by
    rw [← S.eB_comp, ContinuousMap.comp_apply, ContinuousMap.comp_apply, h]
  set κ' : W → G := extend iW κ fun _ => 0 with hκ'
  set aW' : singularCochain W G 1 := fun e => aW e +
    (κ' (toMap e (stdSimplex.vertex 1)) - κ' (toMap e (stdSimplex.vertex 0))) with haW'
  have hW' : aW' ∈ singularCocyclesB ℤ W G 1 := add_increase_mem_singularCocycles hW κ'
  have hag : ∀ e, aV (singularSimplexMap 1 iV e) = aW' (singularSimplexMap 1 iW e) := fun e => by
    simp only [haW', toMap_singularSimplexMap, ContinuousMap.comp_apply, hκ',
      hiW.extend_apply]
    exact hκ e
  -- cochains on the two thickenings
  obtain ⟨α, hα, hαv⟩ := exists_eq_on_open S.retractA hV
  obtain ⟨β, hβ, hβv⟩ := exists_eq_on_open S.retractB hW'
  obtain ⟨a, ha, haA, haB⟩ := exists_cocycle_of_isOpen_union S.seam.isOpen_nhdA S.seam.isOpen_nhdB
    S.seam.nhdA_union_nhdB hα hβ fun e he => by
      obtain ⟨e', h1, h2⟩ := S.exists_seam_lift (toMap e) (fun t => (he t).1) fun t => (he t).2
      rw [Pi.sub_apply, hαv e fun t => (he t).1, hβv e fun t => (he t).2, sub_eq_zero]
      have h3 := hag (ofMap e')
      convert h3 using 2
      · exact ext_toMap fun t => by
          rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_ofMap]
          exact ((congrArg S.retractA (Subtype.ext (toMap_restrictSimplex _ _ t))).trans
            (h1 t).symm)
      · exact ext_toMap fun t => by
          rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_ofMap]
          exact ((congrArg S.retractB (Subtype.ext (toMap_restrictSimplex _ _ t))).trans
            (h2 t).symm)
  -- on a piece the retraction moves to the identity
  let inA : C(V, S.seam.nhdA) :=
    ⟨fun v => ⟨S.eA v, Or.inl (S.range_eA ▸ mem_range_self v)⟩, S.eA.continuous.subtype_mk _⟩
  let inB : C(W, S.seam.nhdB) :=
    ⟨fun v => ⟨S.eB v, Or.inl (S.range_eB ▸ mem_range_self v)⟩, S.eB.continuous.subtype_mk _⟩
  obtain ⟨κA, hκA⟩ := exists_eq_add_sub_of_class_eq
    (φ := singularCocycleMap ℤ G 1 (S.retractA.comp inA) ⟨aV, hV⟩)
    (φ' := singularCocycleMap ℤ G 1 (ContinuousMap.id V) ⟨aV, hV⟩) (by
      rw [← singularCohomologyB.map_mk, ← singularCohomologyB.map_mk,
        singularCohomologyB.map_eq_of_homotopic ℤ G 1 ⟨S.homotopyA⟩])
  obtain ⟨κB, hκB⟩ := exists_eq_add_sub_of_class_eq
    (φ := singularCocycleMap ℤ G 1 (S.retractB.comp inB) ⟨aW', hW'⟩)
    (φ' := singularCocycleMap ℤ G 1 (ContinuousMap.id W) ⟨aW', hW'⟩) (by
      rw [← singularCohomologyB.map_mk, ← singularCohomologyB.map_mk,
        singularCohomologyB.map_eq_of_homotopic ℤ G 1 ⟨S.homotopyB⟩])
  refine ⟨a, ha, κA, fun w => κ' w + κB w, fun e => ?_, fun e => ?_⟩
  · have hmem : ∀ t, toMap (singularSimplexMap 1 S.eA e) t ∈ S.seam.nhdA := fun t => by
      rw [toMap_singularSimplexMap]
      exact Or.inl (S.range_eA ▸ mem_range_self _)
    rw [sub_eq_zero.1 (haA _ hmem), hαv _ hmem]
    refine Eq.trans ?_ (hκA e |>.trans ?_)
    · refine congrArg aV (ext_toMap fun t => ?_)
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      refine congrArg S.retractA (Subtype.ext ?_)
      rw [toMap_restrictSimplex, toMap_singularSimplexMap]
      rfl
    · rw [singularCocycleMap]
      rfl
  · have hmem : ∀ t, toMap (singularSimplexMap 1 S.eB e) t ∈ S.seam.nhdB := fun t => by
      rw [toMap_singularSimplexMap]
      exact Or.inl (S.range_eB ▸ mem_range_self _)
    rw [sub_eq_zero.1 (haB _ hmem), hβv _ hmem]
    refine Eq.trans ?_ ((hκB e).trans ?_)
    · refine congrArg aW' (ext_toMap fun t => ?_)
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      refine congrArg S.retractB (Subtype.ext ?_)
      rw [toMap_restrictSimplex, toMap_singularSimplexMap]
      rfl
    · show aW (singularSimplexMap 1 (ContinuousMap.id W) e) +
          (κ' (toMap (singularSimplexMap 1 (ContinuousMap.id W) e) _) -
            κ' (toMap (singularSimplexMap 1 (ContinuousMap.id W) e) _)) + _ = _
      rw [show singularSimplexMap 1 (ContinuousMap.id W) e = e from
        ext_toMap fun t => by rw [toMap_singularSimplexMap]; rfl]
      rw [add_assoc]
      exact congrArg (aW e + ·) (add_sub_add_comm _ _ _ _).symm

end FarTopology.CG
