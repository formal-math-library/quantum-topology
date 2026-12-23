import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SupportedImmersion
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle
import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionColocalization
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Objects supported on closed subsets, for formal operations

In any formalism of the operations on smooth varieties, an object supported on a smooth closed
subvariety is the direct image of one on the subvariety, every object has a universal object over
it supported away from a given open, and morphisms out of an extension by zero from an open are
morphisms on the open.

## Main results

* `SatakeTheory.exists_iso_push_of_vanishesOn`
* `SatakeTheory.exists_supportedPart`
* `SatakeTheory.bijective_pull_map_of_iso_bang`
* `SatakeTheory.bijective_map_of_comp_iso`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- A point in the image of a closed immersion comes from a point of its source. -/
theorem exists_point_lift [IsAlgClosed k] {C X : SmoothVariety k} (i : C ⟶ X)
    [IsClosedImmersion (toSchemeHom i)] (x : point ⟶ X)
    (hx : pointImage x ∈ Set.range (toSchemeHom i)) : ∃ x' : point ⟶ C, x' ≫ i = x := by
  obtain ⟨c, hc⟩ := hx
  have hxc : IsClosed ({pointImage x} : Set X.obj.left) := by
    have h : Set.range (toSchemeHom x) = {pointImage x} := Set.range_eq_singleton_iff.2 fun p => by
      rw [Subsingleton.elim p default]
    exact h ▸ (toSchemeHom x).isClosedEmbedding.isClosed_range
  have hcc : IsClosed ({c} : Set C.obj.left) := by
    have h : ({c} : Set C.obj.left) = toSchemeHom i ⁻¹' {pointImage x} := by
      ext p
      exact ⟨fun hp => (congrArg (toSchemeHom i) hp).trans hc,
        fun hp => (toSchemeHom i).isClosedEmbedding.injective ((Set.mem_singleton_iff.1 hp).trans hc.symm)⟩
    exact h ▸ hxc.preimage (toSchemeHom i).continuous
  let x' : point ⟶ C := ObjectProperty.homMk (Over.homMk (pointOfClosedPoint C.obj.hom c hcc)
    (pointOfClosedPoint_comp C.obj.hom c hcc))
  refine ⟨x', ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)⟩
  refine ext_of_apply_closedPoint_eq X.obj.hom (Over.w (x' ≫ i).hom) (Over.w x.hom) ?_
  refine (congrArg (toSchemeHom i) (pointOfClosedPoint_apply C.obj.hom c hcc _)).trans ?_
  exact hc.trans (congrArg (toSchemeHom x) (Subsingleton.elim _ _))

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X Y C : SmoothVariety k}

/-- **An object supported on a smooth closed subvariety comes from it.** -/
theorem exists_iso_push_of_vanishesOn [IsAlgClosed k] (i : C ⟶ X)
    [IsClosedImmersion (toSchemeHom i)] {U : X.obj.left.Opens}
    (hU : ∀ p, p ∈ U ↔ p ∉ Set.range (toSchemeHom i)) {M : H X} (hM : O.vanishesOn X U M) :
    ∃ N : H C, Nonempty (M ≅ (O.push i).obj N) := by
  have := (O.pushFullyFaithful_of_isClosedImmersion i).full
  have := (O.pushFullyFaithful_of_isClosedImmersion i).faithful
  obtain ⟨K, a, b, hT⟩ := distinguished_cocone_triangle ((O.starAdj i).unit.app M)
  have hη : IsIso ((O.star i).map ((O.starAdj i).unit.app M)) := by
    have : IsIso ((O.star i).map ((O.starAdj i).unit.app M) ≫
        (O.starAdj i).counit.app ((O.star i).obj M)) := by
      rw [(O.starAdj i).left_triangle_components M]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((O.starAdj i).counit.app ((O.star i).obj M))
  have hstar : IsZero ((O.star i).obj K) :=
    Triangle.isZero₃_of_isIso₁ _ ((O.star i).map_distinguished _ hT) hη
  have hpush : O.vanishesOn X U ((O.push i).obj ((O.star i).obj M)) :=
    O.vanishesOn_push i <| O.vanishesOn_mono (X := C) (U := ⊥) (U' := toSchemeHom i ⁻¹ᵁ U)
      (fun p hp => ((hU (toSchemeHom i p)).1 hp ⟨p, rfl⟩).elim) (O.vanishesOn_bot _)
  have hK : O.vanishesOn X U K :=
    Triangle.isZero₃_of_isIso₁ _ ((O.pull (openInclusion X U)).map_distinguished _ hT)
      ⟨0, hM.eq_of_src _ _, hpush.eq_of_src _ _⟩
  have hK0 : IsZero K := O.isZero_of_point K fun x => by
    by_cases hx : pointImage x ∈ U
    · exact O.isZero_star_of_vanishesOn hK x fun p => Subsingleton.elim default p ▸ hx
    obtain ⟨x', rfl⟩ := exists_point_lift i x (not_not.1 fun h => hx ((hU _).2 h))
    exact ((O.star x').map_isZero hstar).of_iso ((O.starComp x' i).some.app K).symm
  have : IsIso ((O.starAdj i).unit.app M) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hK0
  exact ⟨_, ⟨asIso ((O.starAdj i).unit.app M)⟩⟩

/-- The universal object supported away from an open over a given object, with its triangle. -/
theorem exists_supportedPart (U : X.obj.left.Opens) (M : H X) :
    ∃ (G : H X) (ε : G ⟶ M), O.vanishesOn X U G ∧
      (∀ K, O.vanishesOn X U K → Function.Bijective fun a : K ⟶ G => a ≫ ε) ∧
      ∃ h, Triangle.mk ε ((O.openAdj (openInclusion X U)).unit.app M) h ∈ distTriang (H X) := by
  have := O.isIso_openAdj_counit (openInclusion X U)
  obtain ⟨Γ, τ, h⟩ := (O.openAdj (openInclusion X U)).exists_colocalisation
  exact ⟨Γ.obj M, τ.app M, (h M).1, (h M).2.2, (h M).2.1⟩

/-- Morphisms out of an extension by zero from an open are morphisms on the open. -/
theorem bijective_pull_map_of_iso_bang (j : X ⟶ Y) [IsOpenImmersion (toSchemeHom j)] {A : H X}
    {K : H Y} (e : K ≅ (O.bang j).obj A) (M : H Y) :
    Function.Bijective fun g : K ⟶ M => (O.pull j).map g := by
  have := O.isIso_openAdj_counit j
  let e' : O.bang j ⋙ O.pull j ≅ 𝟭 _ :=
    (((O.bangAdj j).comp (O.openAdj j)).ofNatIsoRight
      (asIso (O.openAdj j).counit)).leftAdjointUniq Adjunction.id
  have : (O.bang j).Full ∧ (O.bang j).Faithful :=
    ⟨((O.bangAdj j).fullyFaithfulLOfCompIsoId e').full,
      ((O.bangAdj j).fullyFaithfulLOfCompIsoId e').faithful⟩
  obtain ⟨_, _⟩ := this
  have : IsIso ((O.bangAdj j).unit.app A) := inferInstance
  have h : (fun g : K ⟶ M => (O.pull j).map g) = fun g =>
      (O.pull j).map e.hom ≫ inv ((O.bangAdj j).unit.app A) ≫
        (O.bangAdj j).homEquiv A M (e.inv ≫ g) := by
    funext g
    rw [Adjunction.homEquiv_unit]
    simp [← Functor.map_comp]
  rw [h]
  have := ((asIso ((O.pull j).map e.hom ≫ inv ((O.bangAdj j).unit.app A))).symm.homFromEquiv
    (Z := (O.pull j).obj M)).bijective.comp
    ((e.homFromEquiv (Z := M)).trans ((O.bangAdj j).homEquiv A M)).bijective
  convert this using 1
  funext g
  simp [Iso.homFromEquiv]

omit [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)] in
/-- A functor is bijective on morphisms between values of a functor whose composite with it is
fully faithful. -/
theorem bijective_map_of_comp_iso {A B D : Type*} [Category A] [Category B] [Category D]
    {S : A ⥤ B} {F : B ⥤ D} {I : A ⥤ D} (e : S ⋙ F ≅ I) (hI : I.FullyFaithful)
    (hS : S.FullyFaithful) {P Q : A} {P' Q' : B} (eP : P' ≅ S.obj P) (eQ : Q' ≅ S.obj Q) :
    Function.Bijective fun g : P' ⟶ Q' => F.map g := by
  have hSF : (S ⋙ F).FullyFaithful := hI.ofIso e.symm
  have h : (fun g : P' ⟶ Q' => F.map g) = fun g =>
      F.map eP.hom ≫ (S ⋙ F).map (hS.preimage (eP.inv ≫ g ≫ eQ.hom)) ≫ F.map eQ.inv := by
    funext g
    simp [← Functor.map_comp]
  rw [h]
  exact ((F.mapIso eP).symm.homCongr (F.mapIso eQ).symm).bijective.comp
    ((hSF.homEquiv.bijective).comp
      ((hS.homEquiv.symm).bijective.comp (eP.homCongr eQ).bijective))

end SatakeTheory

end
