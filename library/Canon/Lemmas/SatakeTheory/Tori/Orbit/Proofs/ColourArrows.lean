import Canon.Lemmas.InfinityCat.HomotopyIndexArrows
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport

/-!
# Arrows to an object given by its colours and a part

In a coCartesian fibration with colours let the colours and the value along an arrow identify a
fibre with a product.  On homotopy categories an object of this fibre is then given by its colours
and its value, and so is an arrow to it from anywhere.

## Main results

* `SatakeTheory.existsUnique_homLift_of_colours`: arrows.
* `SatakeTheory.exists_of_colours`: objects.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  LanglandsTheory
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'} {A R : SSet.{w}}
  {q : A ⟶ nerve O} {r : R ⟶ nerve O'} {c : A ⟶ R} (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hc : c ≫ r = q ≫ nerveMap Φ)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (c.app _ e)) {x y : O} {p : x ⟶ y}
  (h : ∃ F : (fibre q (nerveEquiv.symm x) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm y),
    IsAssociatedFunctor q (nerve.edgeMk p) F ∧
      InfinityCat.IsEquivalence (lift (colourMap hc _) F))

omit hq hr h in
/-- The colours of an arrow of a fibre. -/
theorem map_fibre_map [Quasicategory A] [InnerFibration q] {s : (nerve O) _⦋0⦌}
    {k l : ((truncation 2).obj (fibre q s : SSet.{w})).HomotopyCategory} (g : k ⟶ l) :
    (mapHo c).map ((mapHo (fibre q s).ι).map g) =
      (mapHo (fibre r _).ι).map ((mapHo (colourMap hc s)).map g) := by
  have := quasicategory_fibre q s
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective k
  obtain ⟨l, rfl⟩ := HomotopyCategory.mk_surjective l
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
  rfl

include hq hr h

/-- Arrows of a fibre that is given by its colours and a value are given by their colours and their
composite with the arrow to the value. -/
theorem existsUnique_fibre_map_of_colours
    {k l : ((truncation 2).obj (fibre q (nerveEquiv.symm x) : SSet.{w})).HomotopyCategory}
    {v : ((truncation 2).obj A).HomotopyCategory}
    {a : (mapHo (fibre q (nerveEquiv.symm x)).ι).obj l ⟶ v}
    (ha : (indexFunctor q).IsStronglyCocartesian p a)
    {γ : (mapHo c).obj ((mapHo (fibre q (nerveEquiv.symm x)).ι).obj k) ⟶
      (mapHo c).obj ((mapHo (fibre q (nerveEquiv.symm x)).ι).obj l)}
    (hγ : (indexFunctor r).IsHomLift (𝟙 (Φ.obj x)) γ)
    {b : (mapHo (fibre q (nerveEquiv.symm x)).ι).obj k ⟶ v}
    (hb : (indexFunctor q).IsHomLift p b) :
    ∃! g : k ⟶ l, (mapHo c).map ((mapHo (fibre q (nerveEquiv.symm x)).ι).map g) = γ ∧
      (mapHo (fibre q (nerveEquiv.symm x)).ι).map g ≫ a = b := by
  have := hq.1
  have := hr.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration r
  obtain ⟨F, hF, hE⟩ := h
  obtain ⟨b', hb'⟩ := hF.exists_forall_map_iff (t := p) rfl ha hb
  obtain ⟨γ', hγ', hγ''⟩ := existsUnique_fibre_map (p := r)
    (k := (mapHo (colourMap hc (nerveEquiv.symm x))).obj k)
    (l := (mapHo (colourMap hc (nerveEquiv.symm x))).obj l) γ hγ
  let E := (mapHo (colourMap hc (nerveEquiv.symm x))).prod' (mapHo F)
  have hE : E.IsEquivalence := isEquivalence_prod'_mapHo hE
  obtain ⟨g, hg⟩ := E.map_surjective (X := k) (Y := l) (γ', b')
  refine ⟨g, ⟨(map_fibre_map hc g).trans
    ((congrArg (mapHo _).map (congrArg Prod.fst hg)).trans hγ'), (hb' g).2 (congrArg Prod.snd hg)⟩,
    fun g' ⟨h₁, h₂⟩ => E.map_injective ?_⟩
  exact (Prod.ext (hγ'' _ ((map_fibre_map hc g').symm.trans h₁)) ((hb' g').1 h₂)).trans hg.symm

include hcc

/-- **Arrows to an object that is given by its colours and a part** are given by their colours and
this part. -/
theorem existsUnique_homLift_of_colours {w z v : ((truncation 2).obj A).HomotopyCategory}
    {a : w ⟶ v} (ha : (indexFunctor q).IsStronglyCocartesian p a) {o : O} (f : o ⟶ x)
    {γ : (mapHo c).obj z ⟶ (mapHo c).obj w} (hγ : (indexFunctor r).IsHomLift (Φ.map f) γ)
    {b : z ⟶ v} (hb : (indexFunctor q).IsHomLift (f ≫ p) b) :
    ∃! g : z ⟶ w, (indexFunctor q).IsHomLift f g ∧ (mapHo c).map g = γ ∧ g ≫ a = b := by
  have := hq.1
  have := hr.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration r
  obtain rfl := IsHomLift.domain_eq (indexFunctor q) (f ≫ p) b
  have hw : (indexFunctor q).obj w = x := IsHomLift.domain_eq (indexFunctor q) p a
  obtain ⟨l, rfl⟩ := exists_fibre_object (s := nerveEquiv.symm x) hw
  obtain ⟨z', φ, hφ, hcφ⟩ : ∃ (z' : ((truncation 2).obj A).HomotopyCategory) (φ : z ⟶ z'),
      (indexFunctor q).IsStronglyCocartesian f φ ∧
        (indexFunctor r).IsStronglyCocartesian (Φ.map f) ((mapHo c).map φ) := by
    obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
    obtain ⟨z', e, he, hec⟩ := hq.exists_edge z f
    refine ⟨_, _, hec.isStronglyCocartesian_homMk f he,
      (hcc _ hec).isStronglyCocartesian_homMk (e := e.map c) (Φ.map f) ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋1⦌)) e.edge).trans
      ((congrArg ((nerveMap Φ).app _) he).trans (nerveMap_app_mk₁ Φ f))
  have hz' : (indexFunctor q).obj z' = x := IsHomLift.codomain_eq (indexFunctor q) f φ
  obtain ⟨k, rfl⟩ := exists_fibre_object (s := nerveEquiv.symm x) hz'
  let γ' := Functor.IsStronglyCocartesian.map (indexFunctor r) (Φ.map f) ((mapHo c).map φ)
    (g := 𝟙 (Φ.obj x)) (Category.comp_id _).symm γ
  let b' := Functor.IsStronglyCocartesian.map (indexFunctor q) f φ (g := p) rfl b
  have hγ' : (mapHo c).map φ ≫ γ' = γ := Functor.IsStronglyCocartesian.fac _ _ _ _ _
  have hb' : φ ≫ b' = b := Functor.IsStronglyCocartesian.fac _ _ _ _ _
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg⟩ := existsUnique_fibre_map_of_colours hq hr hc h (k := k) ha (γ := γ')
    inferInstance (b := b') inferInstance
  refine ⟨φ ≫ (mapHo (fibre q (nerveEquiv.symm x)).ι).map g, ⟨?_, ?_, ?_⟩,
    fun g' ⟨h₁, h₂, h₃⟩ => ?_⟩
  · have : (indexFunctor q).IsHomLift (𝟙 x) ((mapHo (fibre q (nerveEquiv.symm x)).ι).map g) :=
      ((fibreToFiber q (nerveEquiv.symm x)).map g).2
    exact Category.comp_id f ▸ inferInstance
  · rw [Functor.map_comp, hg₁, hγ']
  · rw [Category.assoc, hg₂, hb']
  · let g'' := Functor.IsStronglyCocartesian.map (indexFunctor q) f φ (g := 𝟙 x)
      (Category.comp_id f).symm g'
    have hg'' : φ ≫ g'' = g' := Functor.IsStronglyCocartesian.fac _ _ _ _ _
    have hi : (indexFunctor q).IsHomLift (𝟙 x) g'' := inferInstance
    obtain ⟨u, hu, -⟩ := existsUnique_fibre_map (p := q) (s := nerveEquiv.symm x) g'' hi
    have hcu : (indexFunctor r).IsHomLift (𝟙 (Φ.obj x)) ((mapHo c).map g'') := by
      rw [← hu]
      exact (congrArg ((indexFunctor r).IsHomLift (𝟙 (Φ.obj x))) (map_fibre_map hc u)).mpr
        ((fibreToFiber r _).map ((mapHo (colourMap hc (nerveEquiv.symm x))).map u)).2
    rw [← hg'', ← hu, hg u ⟨?_, ?_⟩]
    · rw [hu]
      refine Functor.IsStronglyCocartesian.ext (indexFunctor r) (Φ.map f) ((mapHo c).map φ)
        (𝟙 (Φ.obj x)) ?_
      rw [← Functor.map_comp, hg'', h₂, hγ']
    · rw [hu]
      refine Functor.IsStronglyCocartesian.ext (indexFunctor q) f φ p ?_
      rw [reassoc_of% hg'', h₃, hb']

omit hr hcc

/-- Objects with given colours and a given part exist. -/
theorem exists_of_colours {v : hoFunctor.obj A} (hv : (indexFunctor q).obj v = y)
    {C : hoFunctor.obj R} (hC : (indexFunctor r).obj C = Φ.obj x) :
    ∃ (w : hoFunctor.obj A) (a : w ⟶ v) (γ : (hoFunctor.map c).toFunctor.obj w ≅ C),
      (indexFunctor q).IsStronglyCocartesian p a ∧
        (indexFunctor r).IsHomLift (𝟙 (Φ.obj x)) γ.hom := by
  have := hq.1
  have := quasicategory_of_innerFibration q
  obtain ⟨F, hF, hE⟩ := h
  obtain ⟨l, rfl⟩ := exists_fibre_object (s := nerveEquiv.symm y) hv
  obtain ⟨m, rfl⟩ := exists_fibre_object (s := (nerveMap Φ).app _ (nerveEquiv.symm x)) hC
  let E := (mapHo (colourMap hc (nerveEquiv.symm x))).prod' (mapHo F)
  have hE : E.IsEquivalence := isEquivalence_prod'_mapHo hE
  obtain ⟨τ, hτ⟩ := hF.exists_toValue (t := p) rfl
  let k := E.objPreimage (m, l)
  let e : E.obj k ≅ (m, l) := E.objObjPreimageIso (m, l)
  let α : (mapHo (colourMap hc (nerveEquiv.symm x))).obj k ≅ m :=
    (CategoryTheory.Prod.fst _ _).mapIso e
  let β : (mapHo F).obj k ≅ l := (CategoryTheory.Prod.snd _ _).mapIso e
  have h₁ := hτ k
  have h₂ : (indexFunctor q).IsHomLift (𝟙 y) ((mapHo (fibre q (nerveEquiv.symm y)).ι).map β.hom) :=
    ((fibreToFiber q (nerveEquiv.symm y)).map β.hom).2
  have h₃ : (indexFunctor q).IsStronglyCocartesian (p ≫ 𝟙 y)
      (τ.app k ≫ (mapHo (fibre q (nerveEquiv.symm y)).ι).map β.hom) :=
    @Functor.IsStronglyCocartesian.comp _ _ _ _ (indexFunctor q) _ _ _ _ _ _ p (𝟙 y) _ _ h₁
      inferInstance
  exact ⟨(mapHo (fibre q (nerveEquiv.symm x)).ι).obj k,
    τ.app k ≫ (mapHo (fibre q (nerveEquiv.symm y)).ι).map β.hom,
    (mapHo (fibre r _).ι).mapIso α, Category.comp_id p ▸ h₃, ((fibreToFiber r _).map α.hom).2⟩

end SatakeTheory
