import Canon.Topology.Category.CompactlyGenerated.SmashWH.Quillen
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting against the generating maps of based k-spaces

Lifting against a map `f₊` is lifting the underlying map against `f`.
-/

universe u

open CategoryTheory MonoidalCategory Topology unitInterval

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

namespace KTopStar

variable {K L : Type u} [TopologicalSpace K] [TopologicalSpace L] [CompactSpace K] [T2Space K]
  [CompactSpace L] [T2Space L] {A B : TObj.{u}}

/-- A based map out of `K₊` restricts to a map out of the compact space `K`. -/
noncomputable def restrictPoint (g : addBasepoint K ⟶ A) : C(K, A.obj.right) :=
  ⟨fun k => toContinuousMap g (KTop.toK (Sum.inl k)), by
    have h : Continuous fun k : KTop.KTest (CompHaus.of K) =>
        (KTop.toK (T := K ⊕ PUnit.{u + 1}) (Sum.inl k)) :=
      KTop.continuous_toK_comp (A := GeneratedByTopCat.of (KTop.KTest (CompHaus.of K))) _
        continuous_inl
    exact (toContinuousMap g).continuous.comp h⟩

/-- A map out of `K` extends to a based map out of `K₊`. -/
noncomputable def extendPoint (g : C(K, A.obj.right)) : addBasepoint K ⟶ A :=
  ObjectProperty.homMk (bmk (fun x => Sum.elim g (fun _ => base A.obj) (KTop.fromK x))
    ((g.continuous.sumElim continuous_const).comp WithGeneratedByTopology.continuous_equiv) rfl)

theorem restrictPoint_extendPoint (g : C(K, A.obj.right)) : restrictPoint (extendPoint g) = g :=
  ContinuousMap.ext fun _ => rfl

theorem addBasepoint_hom_ext {f g : addBasepoint K ⟶ A} (h : restrictPoint f = restrictPoint g) :
    f = g := by
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  refine KTop.hom_ext' fun x => ?_
  obtain ⟨p, rfl⟩ : ∃ p : K ⊕ PUnit.{u + 1}, KTop.toK p = x := ⟨KTop.fromK x, rfl⟩
  cases p with
  | inl k => exact ContinuousMap.congr_fun h k
  | inr t => exact (ap_base f.hom).trans (ap_base g.hom).symm

theorem hom_ext_toContinuousMap {f g : A ⟶ B} (h : toContinuousMap f = toContinuousMap g) :
    f = g :=
  ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (KTop.hom_ext' (ContinuousMap.congr_fun h)))

/-- Lifting a based map against `f₊` is lifting its underlying map against `f`. -/
theorem hasLiftingProperty_addBasepointMap_iff (f : C(K, L)) (p : A ⟶ B) :
    HasLiftingProperty (addBasepointMap f) p ↔
      ∀ (g : C(K, A.obj.right)) (H : C(L, B.obj.right)),
        (∀ k, H (f k) = toContinuousMap p (g k)) →
          ∃ G : C(L, A.obj.right), (∀ k, G (f k) = g k) ∧ (toContinuousMap p).comp G = H := by
  constructor
  · intro hp g H h
    have sq : CommSq (extendPoint g) (addBasepointMap f) p (extendPoint H) :=
      ⟨addBasepoint_hom_ext (ContinuousMap.ext fun k => (h k).symm)⟩
    refine ⟨restrictPoint sq.lift, fun k => ?_, ?_⟩
    · exact ContinuousMap.congr_fun (congrArg restrictPoint sq.fac_left) k
    · exact congrArg restrictPoint sq.fac_right
  · intro hp
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨G, hG, hGp⟩ := hp (restrictPoint t) (restrictPoint b) fun k =>
      (ContinuousMap.congr_fun (congrArg restrictPoint sq.w) k).symm
    exact ⟨⟨⟨extendPoint G, addBasepoint_hom_ext (ContinuousMap.ext hG),
      addBasepoint_hom_ext hGp⟩⟩⟩

end KTopStar
