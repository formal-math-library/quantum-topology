import Canon.Other.Proofs.Manifold.RelativeCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# Absolute first cohomology

Relative to the empty set a class of degree one is the same as a homomorphism on first homology,
and relative to at most one point it is determined by that homomorphism.
A chain is closed up to a cycle along paths from base points of the path components.
-/

noncomputable section

namespace Canon.RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- The base point of the path component of a point. -/
def basePoint (x : X) : X := (Quotient.mk (pathSetoid X) x).out

/-- A chain of paths from the base points of the components to the points of a chain. -/
def fromBase : singularChains X 0 →+ singularChains X 1 :=
  evalChain fun σ ↦ SingularSimplex.toChain
    (pathSimplex
      ((Quotient.mk_out (s := pathSetoid X) (σ (stdSimplex.vertex 0))).somePath : C(_, X)))

/-- A chain, closed up along paths from the base points, as a cycle. -/
def closeUp : singularChains X 1 →+ singularCycles X 0 :=
  (AddMonoidHom.id _ - fromBase.comp (singularBoundary X 0)).codRestrict (singularCycles X 0)
    fun c ↦ by
      let base : singularChains X 0 →+ singularChains X 0 := evalChain fun σ ↦
        SingularSimplex.toChain
          (ContinuousMap.const _ (basePoint (σ (stdSimplex.vertex 0))) : SingularSimplex X 0)
      have hbd : ∀ d, singularBoundary X 0 (fromBase d) = d - base d := fun d ↦
        DFunLike.congr_fun (singularChains_addHom_ext
          (f := (singularBoundary X 0).comp fromBase) (g := AddMonoidHom.id _ - base) fun σ ↦ by
            simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
              fromBase, base, evalChain_toChain, singularBoundary_pathSimplex]
            congr 2
            · exact ContinuousMap.ext fun t ↦ (Path.target _).trans
                (congrArg σ (Subsingleton.elim _ t))
            · exact ContinuousMap.ext fun _ ↦ Path.source _) d
      have hbase : ∀ c, base (singularBoundary X 0 c) = 0 := fun c ↦
        DFunLike.congr_fun (singularChains_addHom_ext
          (f := base.comp (singularBoundary X 0)) (g := 0) fun σ ↦ by
            have : PathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
              isPathConnected_iff_pathConnectedSpace.1
                ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩)
            have e : ∀ a b, basePoint (σ a) = basePoint (σ b) := fun a b ↦
              congrArg Quotient.out (Quotient.sound
                (s := pathSetoid X) ((PathConnectedSpace.joined a b).map σ.continuous))
            rw [AddMonoidHom.comp_apply, singularBoundary_toChain, Fin.sum_univ_two]
            simp only [map_add, map_zsmul, base, evalChain_toChain, SingularSimplex.face,
              ContinuousMap.comp_apply, AddMonoidHom.zero_apply]
            rw [e _ (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0))]
            simp) c
      show singularBoundary X 0 _ = 0
      simp [hbd, hbase]

lemma closeUp_cycle (z : singularCycles X 0) : closeUp z.1 = z :=
  Subtype.ext (by simp [closeUp, show singularBoundary X 0 z.1 = 0 from z.2])

/-- Relative to the empty set every homomorphism on first homology is the value of exactly one
class. -/
theorem bijective_toHomologyHom_empty :
    Function.Bijective (toHomologyHom : RelativeCohomologyOne X A ∅ → _) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := mk_surjective c
    have hz : ∀ z : singularCycles X 0, evalChain f.1 z.1 = 0 := fun z ↦
      (toHomologyHom_cycleClass f z).symm.trans (DFunLike.congr_fun hc _)
    refine (QuotientAddGroup.eq_zero_iff f).2 (AddSubgroup.mem_addSubgroupOf.2
      ⟨fun σ ↦ evalChain f.1 (fromBase σ.toChain), fun σ hσ ↦
        absurd (hσ (Set.mem_range_self (stdSimplex.vertex 0))) id, funext fun σ ↦ ?_⟩)
    have hg : ∀ d, evalChain (fun σ ↦ evalChain f.1 (fromBase σ.toChain)) d =
        evalChain f.1 (fromBase d) := fun d ↦
      DFunLike.congr_fun (singularChains_addHom_ext
        (g := (evalChain f.1).comp fromBase) fun σ ↦ by simp) d
    have h0 := hz (closeUp σ.toChain)
    simp only [closeUp, AddMonoidHom.codRestrict_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, AddMonoidHom.comp_apply, map_sub, evalChain_toChain,
      sub_eq_zero] at h0
    rw [h0, ← evalChain_toChain (singularCoboundary X A 0 _) σ,
      evalChain_singularCoboundary, hg]
  · let F : SingularSimplex X 1 → A := fun σ ↦ h (cycleClass X 0 (closeUp σ.toChain))
    have hF : ∀ d, evalChain F d = h (cycleClass X 0 (closeUp d)) := fun d ↦
      DFunLike.congr_fun (singularChains_addHom_ext
        (g := (h.comp (cycleClass X 0)).comp closeUp) fun σ ↦ by simp [F]) d
    refine ⟨mk ⟨F, fun σ hσ ↦ absurd (hσ (Set.mem_range_self (stdSimplex.vertex 0))) id,
      funext fun τ ↦ ?_⟩, AddMonoidHom.ext fun x ↦ ?_⟩
    · show singularCoboundary X A 1 F τ = 0
      rw [← evalChain_toChain (singularCoboundary X A 1 F) τ, evalChain_singularCoboundary, hF,
        closeUp_cycle ⟨_, singularBoundary_boundary _⟩, (cycleClass_eq_zero_iff _).2 ⟨_, rfl⟩,
        map_zero]
    · obtain ⟨z, rfl⟩ := cycleClass_surjective x
      rw [toHomologyHom_cycleClass, hF, closeUp_cycle]

/-- Relative to at most one point a class is determined by its values on first homology. -/
theorem injective_toHomologyHom_of_subsingleton {s : Set X} (hs : s.Subsingleton) :
    Function.Injective (toHomologyHom : RelativeCohomologyOne X A s → _) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  rcases hs.eq_empty_or_singleton with rfl | ⟨b, rfl⟩
  · exact bijective_toHomologyHom_empty.1 (hc.trans (map_zero _).symm)
  obtain ⟨f, rfl⟩ := mk_surjective c
  have h0 : map (ContinuousMap.id X) (Set.mapsTo_empty (ContinuousMap.id X) {b}) (mk f) = 0 :=
    bijective_toHomologyHom_empty.1 (AddMonoidHom.ext fun a ↦ by
      rw [toHomologyHom_map, singularHomologyMap_id, hc, map_zero])
  rw [map_mk, mk_eq_zero] at h0
  obtain ⟨g, -, hg⟩ := h0
  have hconst : ∀ a : A, singularCoboundary X A 0 (fun _ ↦ a) = 0 := fun a ↦
    funext fun σ ↦ by simp [singularCoboundary, Fin.sum_univ_two]
  refine mk_eq_zero.2 ⟨g - fun _ ↦ g (ContinuousMap.const _ b),
    mem_relativeCochains.2 fun σ hσ ↦ ?_, ?_⟩
  · rw [show σ = ContinuousMap.const _ b from ContinuousMap.ext fun t ↦ hσ ⟨t, rfl⟩]
    exact sub_self _
  · rw [map_sub, hconst, sub_zero]
    exact hg

end Canon.RelativeCohomologyOne

end
