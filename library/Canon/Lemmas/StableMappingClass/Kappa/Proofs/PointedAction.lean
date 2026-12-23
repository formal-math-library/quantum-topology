/-
Mapping classes of a closed surface with a marked point acting on loops at the point.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredIsotopy
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.ClosedAction
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.MapOfEqConj
import Canon.StableMappingClass.Forget

/-!
# The action at the marked point

The mapping classes of a closed surface that keep a point act on the fundamental group at that
point, faithfully in genus at least two.  Up to conjugation it is the action of the class that
forgets the point.

## Main definitions

* `StableMappingClass.pointedAction`: the action, read in a marking.

## Main results

* `StableMappingClass.injective_pointedAction`: it is faithful.
* `StableMappingClass.closedAction_forgetMarked`: forgetting the point.
* `StableMappingClass.mulEquivOfPath_mapOfEq`: transport along a fixed path.
-/

open scoped Manifold ContDiff
open FundamentalGroup (mapOfEq fundamentalGroupMulEquivOfPath)
open Surface (apply_eq_of_mem_diffeoGroup_singleton)

noncomputable section

namespace StableMappingClass

/-- Along a path that a map fixes pointwise, transport commutes with the induced map. -/
theorem mulEquivOfPath_mapOfEq {X : Type*} [TopologicalSpace X] (F : C(X, X)) {x y : X}
    (δ : Path x y) (hx : F x = x) (hy : F y = y) (hδ : ∀ t, F (δ t) = δ t)
    (a : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath δ (mapOfEq F hx a) =
      mapOfEq F hy (fundamentalGroupMulEquivOfPath δ a) := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_trans, FundamentalGroup.toPath]
  refine congrArg _ (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | rfl | exact (hδ _).symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X} {x : X}

variable (o x) in
/-- The action of a diffeomorphism fixing the point on the loops there. -/
def diffeoPointAction :
    Surface.diffeoGroup o ({x} : Set X) →* MulAut (FundamentalGroup X x) :=
  MonoidHom.mk'
    (fun f => MulEquiv.ofBijective
      (mapOfEq ((f : X ≃ₜ X) : C(X, X)) (apply_eq_of_mem_diffeoGroup_singleton f.2)) <| by
        have h : ∀ f : Surface.diffeoGroup o ({x} : Set X), ∀ a,
            mapOfEq (((f⁻¹ : Surface.diffeoGroup o ({x} : Set X)) : X ≃ₜ X) : C(X, X))
              (apply_eq_of_mem_diffeoGroup_singleton (f⁻¹).2)
              (mapOfEq ((f : X ≃ₜ X) : C(X, X))
                (apply_eq_of_mem_diffeoGroup_singleton f.2) a) = a := by
          intro f a
          refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp _ _
            (apply_eq_of_mem_diffeoGroup_singleton f.2)
            (apply_eq_of_mem_diffeoGroup_singleton (f⁻¹).2) (by
              change (f : X ≃ₜ X).symm ((f : X ≃ₜ X) x) = x
              simp)) a).trans ?_
          simp only [show (((f⁻¹ : Surface.diffeoGroup o ({x} : Set X)) : X ≃ₜ X) : C(X, X)).comp
            ((f : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X from
              ContinuousMap.ext (f : X ≃ₜ X).symm_apply_apply]
          exact Surface.MapOfEq.mapOfEq_id a
        refine Function.bijective_iff_has_inverse.2 ⟨_, h f, fun a => ?_⟩
        simpa using h f⁻¹ a)
    fun f f' => MulEquiv.ext fun a =>
      (DFunLike.congr_fun (FundamentalGroup.mapOfEq_comp ((f' : X ≃ₜ X) : C(X, X))
        ((f : X ≃ₜ X) : C(X, X)) (apply_eq_of_mem_diffeoGroup_singleton f'.2)
        (apply_eq_of_mem_diffeoGroup_singleton f.2)
        (apply_eq_of_mem_diffeoGroup_singleton (f * f').2)) a).symm

/-- Diffeomorphisms isotopic to the identity fixing the point act trivially. -/
theorem smoothIsotopicToOne_le_ker_diffeoPointAction :
    Surface.smoothIsotopicToOne o ({x} : Set X) ≤ (diffeoPointAction o x).ker := by
  intro f hf
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  refine MulEquiv.ext fun a => ?_
  refine (DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_of_homotopicRel
    (k := ((1 : X ≃ₜ X) : C(X, X))) ⟨⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
    (apply_eq_of_mem_diffeoGroup_singleton f.2) rfl) a).trans (Surface.MapOfEq.mapOfEq_id a)
  · exact hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro z
    simp [h0]
  · intro z
    simp [h1]
  · intro t z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (apply_eq_of_mem_diffeoGroup_singleton (hF t)).trans
      (apply_eq_of_mem_diffeoGroup_singleton f.2).symm

variable {G : Type*} [Group G]

/-- The action of the mapping classes keeping a point on the loops there, read in a marking. -/
def pointedAction (μ : FundamentalGroup X x ≃* G) :
    Surface.Mod o ({x} : Set X) →* MulAut G :=
  (MulAut.congr μ).toMonoidHom.comp
    (QuotientGroup.lift _ (diffeoPointAction o x) smoothIsotopicToOne_le_ker_diffeoPointAction)

/-- The action of the class of a diffeomorphism. -/
theorem pointedAction_mk_apply (μ : FundamentalGroup X x ≃* G)
    (f : Surface.diffeoGroup o ({x} : Set X)) (a : FundamentalGroup X x) :
    pointedAction μ (QuotientGroup.mk f) (μ a) =
      μ (mapOfEq ((f : X ≃ₜ X) : C(X, X)) (apply_eq_of_mem_diffeoGroup_singleton f.2) a) := by
  change μ (diffeoPointAction o x f (μ.symm (μ a))) = _
  rw [μ.symm_apply_apply]
  rfl

variable {g : ℕ}

/-- **The action at the marked point is faithful in genus at least two.** -/
theorem injective_pointedAction (hX : Surface.IsOfType X g 0 0) (hg : 2 ≤ g)
    (μ : FundamentalGroup X x ≃* G) :
    Function.Injective (pointedAction (o := o) μ) := by
  refine (injective_iff_map_eq_one _).2 fun y hy => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
  refine (QuotientGroup.eq_one_iff f).2 (smoothIsotopicThrough_singleton_of_mapOfEq_eq ⟨o, hX⟩ hg
    ⟨f, diffeoGroup_le_empty o _ f.2⟩ (apply_eq_of_mem_diffeoGroup_singleton f.2)
    fun a => μ.injective ?_)
  rw [← pointedAction_mk_apply μ f, hy, MulAut.one_apply]

/-- Forgetting the point gives the action up to conjugation. -/
theorem closedAction_forgetMarked [PathConnectedSpace X]
    (μ : FundamentalGroup X x ≃* Surface.surfaceGroup g) (y : Surface.Mod o ({x} : Set X)) :
    closedAction μ (forgetMarked o ({x} : Set X) y) = QuotientGroup.mk (pointedAction μ y) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective y
  exact closedAction_mk_eq_of_fixed μ ⟨f, diffeoGroup_le_empty o _ f.2⟩
    (apply_eq_of_mem_diffeoGroup_singleton f.2) _ fun a => pointedAction_mk_apply μ f a

end StableMappingClass
