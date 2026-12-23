import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction

/-!
# Fibre products of charts

The dg points of the de Rham prestack of a prestack in groupoids with a map from a point `a` are
the chart of `a`.  The fibre product of the charts of two points is the chart of their coproduct,
and along a map of points the charts are a base change of the de Rham prestacks of the affine
schemes.  All this is strict, as elements of functors lift uniquely from the first vertex.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.isPullback_slicePoints`: charts of coproducts;
* `SatakeTheory.CoarseFunctor.Vanishing.isPullback_sliceScheme`: change of base.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemePointOfDgPoint
  isPullback_schemePointOfDgPoint schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Vanishing

section Discrete

variable {P X Y S : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- Vertices of a fibre product are pairs of vertices. -/
theorem existsUnique_vertex (sq : IsPullback a b f g) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (h : f.app _ x = g.app _ y) : ∃! z : P _⦋0⦌, a.app _ z = x ∧ b.app _ z = y := by
  have w : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm y ≫ g :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h])
  refine ⟨SSet.yonedaEquiv (sq.lift _ _ w), ⟨?_, ?_⟩, fun z hz => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  · refine SSet.yonedaEquiv.symm.injective (sq.hom_ext ?_ ?_) <;>
      rw [Equiv.symm_apply_apply] <;> refine SSet.yonedaEquiv.injective ?_
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, sq.lift_fst, Equiv.apply_symm_apply, hz.1]
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, sq.lift_snd, Equiv.apply_symm_apply, hz.2]

/-- A square is a fibre product if its vertical maps have unique lifts from the first vertex and it
is one on vertices. -/
theorem isPullback_of_vertices (w : a ≫ f = b ≫ g) (hb : IsDiscreteLeftFibration b)
    (hf : IsDiscreteLeftFibration f)
    (h : ∀ (x : X _⦋0⦌) (y : Y _⦋0⦌), f.app _ x = g.app _ y →
      ∃! z : P _⦋0⦌, a.app _ z = x ∧ b.app _ z = y) : IsPullback a b f g := by
  let l : P ⟶ pullback g f := pullback.lift b a w.symm
  have h₁ (z : P _⦋0⦌) : (pullback.fst g f).app _ (l.app _ z) = b.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst b a w.symm) _) z
  have h₂ (z : P _⦋0⦌) : (pullback.snd g f).app _ (l.app _ z) = a.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd b a w.symm) _) z
  have hl : IsIso l := by
    refine hb.isIso_of_bijective (hf.pullback_fst g) l (pullback.lift_fst _ _ _)
      ⟨fun z z' e => ?_, fun t => ?_⟩
    · refine (h (a.app _ z') (b.app _ z')
        (ConcreteCategory.congr_hom (NatTrans.congr_app w _) z')).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · rw [← h₂, ← h₂, e]
      · rw [← h₁, ← h₁, e]
    · have ht := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := g) (g := f)) _) t
      obtain ⟨z, ⟨hz₁, hz₂⟩, -⟩ := h _ _ ht.symm
      exact ⟨z, (existsUnique_vertex (IsPullback.of_hasPullback g f) _ _ ht).unique
        ⟨(h₁ z).trans hz₂, (h₂ z).trans hz₁⟩ ⟨rfl, rfl⟩⟩
  exact (IsPullback.of_iso_pullback ⟨w.symm⟩ (asIso l) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)).flip

end Discrete

section Coproduct

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) {a b c : X.obj} {m : a ⟶ c}
  {n : b ⟶ c}

/-- **The fibre product of two charts is the chart of a coproduct.** -/
theorem isPullback_slicePoints
    (h : ∀ {y : X.obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    IsPullback (sliceMap X n).left (sliceMap X m).left (slicePoints X b) (slicePoints X a) := by
  have hm := Over.w (sliceMap X m)
  have hn := Over.w (sliceMap X n)
  refine isPullback_of_vertices (hn.trans hm.symm) ?_ (isDiscreteLeftFibration_nerveElements _ _)
    fun x y hxy => ?_
  · exact .of_comp (isDiscreteLeftFibration_nerveElements _ _)
      (hm ▸ isDiscreteLeftFibration_nerveElements _ _)
  · obtain ⟨σ, g, rfl⟩ := exists_elementsOverMk (classicalPoints X) x
    obtain ⟨σ', f, rfl⟩ := exists_elementsOverMk (classicalPoints X) y
    obtain rfl : σ = σ' := (fst_elementsOverMk _ σ g).symm.trans
      (hxy.trans (fst_elementsOverMk _ σ' f))
    obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := h f.down g.down
    refine ⟨elementsOverMk _ _ σ (ULift.up t), ⟨?_, ?_⟩, fun z hz => ?_⟩
    · exact (elementsOverMap_mk _ _ σ _).trans
        (congrArg (elementsOverMk _ _ σ) (ULift.ext _ _ ht₂))
    · exact (elementsOverMap_mk _ _ σ _).trans
        (congrArg (elementsOverMk _ _ σ) (ULift.ext _ _ ht₁))
    · obtain ⟨τ, t', rfl⟩ := exists_elementsOverMk (classicalPoints X) z
      obtain ⟨h₁, h₂⟩ := hz
      rw [sliceMap, elementsOverMap_mk] at h₁ h₂
      obtain rfl : τ = σ := (fst_elementsOverMk _ τ _).symm.trans
        ((congrArg ((nerveElements (classicalPoints X) (X.mapsFrom b)).hom.app _) h₁).trans
          (fst_elementsOverMk _ σ g))
      refine congrArg (elementsOverMk _ _ τ) (ULift.ext _ _ (ht _ ⟨?_, ?_⟩))
      · exact congrArg ULift.down (elementsOverMk_injective _ h₂)
      · exact congrArg ULift.down (elementsOverMk_injective _ h₁)

end Coproduct

section BaseChange

variable {k : Type u} [Field k] (X : ClassicalPrestack k) {a c : X.obj} (m : a ⟶ c)
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a)) ⟶ Y)
  (e' : (algSpec (CommRingCat.of k)).obj (op (X.p.obj c)) ⟶ Y') [IsIso e] [IsIso e'] (f : Y' ⟶ Y)

/-- A map out of the target of a map of points is one out of its source with a point of the scheme
over it. -/
theorem existsUnique_sliceToScheme
    (hf : e' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map m).op ≫ e)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj Y').Elements) (y : (X.mapsFrom a).Elements)
    (hxy : (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)).obj x =
      (sliceToScheme X e).obj y) :
    ∃! z : (X.mapsFrom c).Elements, (sliceToScheme X e').obj z = x ∧
      (NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) uliftFunctor.{u + 1})).obj z =
        y := by
  have hinj {A S : CommAlgCat.{u} k} {Z : Over (Spec (CommRingCat.of k))}
      {i : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Z} [IsIso i] {g g' : A ⟶ S}
      (h : (algSpec (CommRingCat.of k)).map g.op ≫ i =
        (algSpec (CommRingCat.of k)).map g'.op ≫ i) : g = g' :=
    congrArg Quiver.Hom.unop
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ((cancel_mono i).1 h))
  obtain ⟨S, φ⟩ := x
  obtain ⟨b, ⟨h⟩⟩ := y
  obtain rfl : S = X.p.obj b := congrArg Sigma.fst hxy
  let φ' : (algSpec (CommRingCat.of k)).obj (op (X.p.obj b)) ⟶ Y' := φ
  have hφ : φ' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map h).op ≫ e :=
    eq_of_heq (Sigma.mk.inj hxy).2
  obtain ⟨ψ, hψ⟩ := ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective
    (op (X.p.obj b)) (op (X.p.obj c))).2 (φ' ≫ inv e')
  have hψ' : (algSpec (CommRingCat.of k)).map ψ ≫ e' = φ' := by
    rw [hψ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hm : X.p.map m ≫ ψ.unop = X.p.map h := hinj (i := e) (by
    rw [op_comp, Functor.map_comp, Category.assoc, ← hf, Quiver.Hom.op_unop, reassoc_of% hψ', hφ])
  obtain ⟨χ, ⟨hχ₁, hχ₂⟩, hχ⟩ := existsUnique_factor X (b := c) m (c := b) h ψ.unop hm
  refine ⟨⟨b, ⟨χ⟩⟩, ⟨Sigma.ext rfl (heq_of_eq ?_), Sigma.ext rfl (heq_of_eq ?_)⟩, ?_⟩
  · change (algSpec _).map (X.p.map χ).op ≫ e' = φ'
    rw [hχ₁, Quiver.Hom.op_unop, hψ']
  · exact ULift.ext _ _ hχ₂
  · rintro ⟨b', ⟨χ'⟩⟩ ⟨h₁, h₂⟩
    obtain rfl : b' = b := congrArg Sigma.fst h₂
    have e₁ : (algSpec (CommRingCat.of k)).map (X.p.map χ').op ≫ e' = φ' :=
      eq_of_heq (Sigma.mk.inj h₁).2
    refine Sigma.ext rfl (heq_of_eq (ULift.ext _ _ (hχ _ ⟨hinj (i := e') ?_, ?_⟩)))
    · rw [e₁, Quiver.Hom.op_unop, hψ']
    · exact congrArg ULift.down (eq_of_heq (Sigma.mk.inj h₂).2)

/-- The maps out of the target of a map of points are a base change of those out of its source. -/
theorem isPullback_sliceToScheme
    (hf : e' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map m).op ≫ e) :
    IsPullback (nerveMap (sliceToScheme X e') :
        (nerve (X.mapsFrom c).Elements : SSet.{u + 1}) ⟶ (schemePointsPrestack Y').points)
      (nerveMap (NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) _)))
      (pointsMap (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)))
      (nerveMap (sliceToScheme X e)) := by
  refine isPullback_of_vertices ?_ (.of_comp (isDiscreteLeftFibration_nerveMap_π _)
    (isDiscreteLeftFibration_nerveMap_π (X.mapsFrom c)))
    (.of_comp (ReducedPoints.isDiscreteLeftFibration_elements_small _)
      (ReducedPoints.isDiscreteLeftFibration_elements_small
        ((Scheme.schemePoints (CommRingCat.of k)).obj Y')))
    fun x y hxy => ?_
  · exact congrArg nerveMap (Frame.mapElements_comp_sliceToScheme m e e' f hf).symm
  · change ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj Y').Elements 0 at x
    change ComposableArrows (X.mapsFrom a).Elements 0 at y
    have h₀ := congrArg (fun z : ComposableArrows
      ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements 0 => z.obj 0) hxy
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := existsUnique_sliceToScheme X m e e' f hf (x.obj 0) (y.obj 0) h₀
    refine ⟨ComposableArrows.mk₀ z, ⟨ComposableArrows.ext₀ hz₁, ComposableArrows.ext₀ hz₂⟩,
      fun w hw => ?_⟩
    change ComposableArrows (X.mapsFrom c).Elements 0 at w
    refine ComposableArrows.ext₀ (hz _ ⟨?_, ?_⟩)
    · exact congrArg (fun z : ComposableArrows
        ((Scheme.schemePoints (CommRingCat.of k)).obj Y').Elements 0 => z.obj 0) hw.1
    · exact congrArg (fun z : ComposableArrows (X.mapsFrom a).Elements 0 => z.obj 0) hw.2

/-- **Along a map of points the charts are a base change of de Rham prestacks.** -/
theorem isPullback_sliceScheme
    (hf : e' ≫ f = (algSpec (CommRingCat.of k)).map (X.p.map m).op ≫ e) :
    IsPullback (sliceScheme X e') (sliceMap X m).left
      (Prestack.dgPointsMap (schemeDeRhamPrestackMap f)) (sliceScheme X e) := by
  have h₁ : IsPullback (pullback.snd (classicalPoints X)
        (nerveMap (CategoryOfElements.π (X.mapsFrom c)))) (sliceMap X m).left
      (nerveMap (NatTrans.mapElements (Functor.whiskerRight (coyoneda.map m.op) _)))
      (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π (X.mapsFrom a)))) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst _ _)
      (v₂₂ := nerveMap (CategoryOfElements.π (X.mapsFrom a))) (h₃₁ := classicalPoints X) ?_ ?_
      (IsPullback.of_hasPullback _ _).flip
    · rw [show (sliceMap X m).left ≫ pullback.fst (classicalPoints X) (nerveMap
        (CategoryOfElements.π (X.mapsFrom a))) = _ from elementsOverMap_fst _ _]
      exact (IsPullback.of_hasPullback _ _).flip
    · exact (elementsOverMap_snd _ _).symm
  have h₂ : IsPullback (sliceScheme X e' ≫ schemePointOfDgPoint Y') (sliceMap X m).left
      (pointsMap (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)))
      (sliceScheme X e ≫ schemePointOfDgPoint Y) := by
    rw [sliceScheme_point, sliceScheme_point]
    exact h₁.paste_horiz (isPullback_sliceToScheme X m e e' f hf)
  have h₃ : IsPullback (schemePointOfDgPoint Y')
      (Prestack.dgPointsMap (schemeDeRhamPrestackMap f))
      (pointsMap (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)))
      (schemePointOfDgPoint Y) := by
    refine IsPullback.of_bot ?_ ?_ (isPullback_schemePointOfDgPoint Y)
    · rw [Prestack.dgPointsMap_algebra]
      exact isPullback_schemePointOfDgPoint Y'
    · ext d x
      rfl
  exact IsPullback.of_right h₂ (sliceMap_sliceScheme X e m e' f hf).symm h₃

end BaseChange

end SatakeTheory.CoarseFunctor.Vanishing

end
