/-
Models of based data normalised at the neutral element.
-/
import Canon.Lemmas.CategoryTheory.MonoidalLineatorIso
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartTransport
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyBasedExists

/-!
# Normalised models

A frame of `C` onto the trivial component whose comparison with itself gives the associator is
isomorphic to the unit frame, so every model of based data can be replaced by one that has the
unit frame and its comparison at the neutral element.

* `TensorCat.GradedExtension.CentralStructure.exists_iso_unitFrame`: such a frame is the unit one.
* `TensorCat.ModuleGluingData.ModelIn.exists_normalised`: normalised models exist.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat Published5

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : GradedExtension C G}

namespace GradedExtension.CentralStructure

variable {κ : E.CentralStructure}

/-- A bimodule functor isomorphic to a frame is a frame. -/
theorem IsFrame.of_iso {M : SemisimpleModuleCat k C} {q q' : M.revBimod ⟶ E.toBimod}
    (hq : κ.IsFrame q) (e : q ≅ q') : κ.IsFrame q' := fun m b => by
  rw [rightLineator_eq_of_iso e m b, leftLineator_eq_of_iso e b m, hq m b]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  simp only [Category.assoc]
  exact congrArg (fun t => _ ≫ leftLineator q b m ≫ t) (κ.move_naturality_right b _).symm

/-- A square with two isomorphisms, read backwards. -/
private theorem inv_square {A : Type*} [Category A] {X X' Y Y' : A} (a : X ≅ X') (b : Y ≅ Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : f ≫ b.hom = a.hom ≫ g) : g ≫ b.inv = a.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

variable [IsSemisimple C.carrier] (κ)

/-- A frame of `C` onto the trivial component whose comparison with itself gives the associator is
isomorphic to the unit frame, compatibly with the comparisons. -/
theorem exists_iso_unitFrame (a : (self C).revBimod ⟶ E.toBimod) [(intoTotal a).Full]
    [(intoTotal a).Faithful] (hf : κ.IsFrame a)
    (ha : ∀ x, E.grading.component 1 x ↔ (intoTotal a).essImage x)
    (K : Comparison (swapComposite (selfComposite (self C))) a a a)
    (h : Comparison.assocIso K K K K = swapAssocIso (selfAssocIso C)) :
    ∃ e : a ≅ κ.unitFrame, K.transport e e e = κ.unitComparison := by
  let Q : C.carrier ⥤ E.total.carrier := intoTotal a
  let K' : ∀ x y : C.carrier, Q.obj (y ⊗ x) ≅ Q.obj x ⊗ Q.obj y := fun x y => K.iso x y
  let κ' : ∀ x y : C.carrier, Q.obj (x ⊗ y) ≅ Q.obj x ⊗ Q.obj y := fun x y =>
    Q.mapIso (β_ y x).symm ≪≫ K' x y
  have hκ' : ∀ x y, (κ' x y).hom = Q.map (β_ y x).inv ≫ (K' x y).hom := fun _ _ => rfl
  have nL : ∀ {x x' : C.carrier} (f : x ⟶ x') (y : C.carrier),
      Q.map (y ◁ f) ≫ (K' x' y).hom = (K' x y).hom ≫ Q.map f ▷ Q.obj y :=
    fun f y => K.naturality_left f y
  have nR : ∀ (x : C.carrier) {y y' : C.carrier} (f : y ⟶ y'),
      Q.map (f ▷ x) ≫ (K' x y').hom = (K' x y).hom ≫ Q.obj x ◁ Q.map f :=
    fun x {_ _} f => K.naturality_right x f
  have natL : ∀ {x x' : C.carrier} (f : x ⟶ x') (y : C.carrier),
      Q.map (f ▷ y) ≫ (κ' x' y).hom = (κ' x y).hom ≫ Q.map f ▷ Q.obj y := fun f y => by
    rw [hκ', hκ', ← Functor.map_comp_assoc, BraidedCategory.braiding_inv_naturality_left,
      Functor.map_comp_assoc, nL, Category.assoc]
  have natR : ∀ (x : C.carrier) {y y' : C.carrier} (f : y ⟶ y'),
      Q.map (x ◁ f) ≫ (κ' x y').hom = (κ' x y).hom ≫ Q.obj x ◁ Q.map f := fun x {_ _} f => by
    rw [hκ', hκ', ← Functor.map_comp_assoc, BraidedCategory.braiding_inv_naturality_right,
      Functor.map_comp_assoc, nR, Category.assoc]
  have hα : ∀ u v x : C.carrier,
      Q.map (α_ x v u).inv ≫ (K' u (x ⊗ v)).hom ≫ Q.obj u ◁ (K' v x).hom =
        (K' (v ⊗ u) x).hom ≫ (K' u v).hom ▷ Q.obj x ≫ (α_ _ _ _).hom := fun u v x => by
    have hm := Comparison.map_assocMap K K K K u v x
    rw [show Comparison.assocMap K K K K u v x = ((α_ x v u).symm :) from
      congrArg (fun α => α.iso u v x) h] at hm
    exact hm
  have assoc : ∀ u v x : C.carrier,
      Q.map (α_ u v x).hom ≫ (κ' u (v ⊗ x)).hom ≫ Q.obj u ◁ (κ' v x).hom =
        (κ' (u ⊗ v) x).hom ≫ (κ' u v).hom ▷ Q.obj x ≫ (α_ _ _ _).hom := fun u v x => by
    have hC : (α_ u v x).hom ≫ (β_ (v ⊗ x) u).inv ≫ (β_ x v).inv ▷ u =
        (β_ x (u ⊗ v)).inv ≫ x ◁ (β_ v u).inv ≫ (α_ x v u).inv := by
      have e : (β_ x (v ⊗ u)).hom ≫ (β_ v u).hom ▷ x ≫ (α_ u v x).hom =
          (α_ x v u).inv ≫ (β_ (x ⊗ v) u).hom ≫ u ◁ (β_ x v).hom := by
        simpa [BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
          using BraidedCategory.yang_baxter x v u
      rw [← cancel_epi (x ◁ (β_ v u).hom ≫ (β_ x (u ⊗ v)).hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
      rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% e]
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
        hom_inv_whiskerRight, Category.comp_id]
    rw [hκ', hκ', hκ', hκ']
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← reassoc_of% nR, ← reassoc_of% nL, ← hα, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    simp only [Category.assoc, hC]
    simp only [Functor.map_comp, Category.assoc]
  let l : ∀ c y : C.carrier, Q.obj (c ⊗ y) ≅ E.incl.obj c ⊗ Q.obj y := fun c y =>
    let y' : (self C).revBimod.carrier := y
    let i := asIso (leftLineator a c y')
    i
  have lnatR : ∀ (c : C.carrier) {y y' : C.carrier} (f : y ⟶ y'),
      Q.map (c ◁ f) ≫ (l c y').hom = (l c y).hom ≫ E.incl.obj c ◁ Q.map f :=
    fun c {_ _} f => leftLineator_naturality a c f
  have lleft : ∀ d u v : C.carrier,
      Q.map (α_ d u v).hom ≫ (l d (u ⊗ v)).hom ≫ E.incl.obj d ◁ (κ' u v).hom =
        (κ' (d ⊗ u) v).hom ≫ (l d u).hom ▷ Q.obj v ≫ (α_ _ _ _).hom := fun d u v => by
    have hK : Q.map (((α_ v d u).inv ≫ (β_ v d).hom ▷ u) ≫ (α_ d v u).hom) ≫
        (l d (v ⊗ u)).hom ≫ E.incl.obj d ◁ (K' u v).hom =
      (K' (d ⊗ u) v).hom ≫ (l d u).hom ▷ Q.obj v ≫ (α_ _ _ _).hom := K.left d u v
    rw [hκ', hκ', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    erw [← reassoc_of% lnatR]
    rw [← hK, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp [BraidedCategory.braiding_tensor_right_inv]
  obtain ⟨x₁, ⟨e₁⟩⟩ := (ha (𝟙_ E.total.carrier)).1
    (by
      have := E.grading.isClosedUnderIsomorphisms (1 : G)
      exact (E.grading.component 1).prop_of_iso (Functor.Monoidal.εIso E.incl).symm
        (E.ι.obj (𝟙_ C.carrier)).property)
  let x : C.carrier := x₁
  let j : 𝟙_ E.total.carrier ≅ Q.obj (𝟙_ C.carrier) :=
    e₁.symm ≪≫ Q.mapIso (λ_ x).symm ≪≫ κ' (𝟙_ _) x ≪≫ whiskerLeftIso _ e₁ ≪≫ ρ_ _
  obtain ⟨θ, hθ, hl⟩ := Functor.exists_iso_of_lineator E.incl Q κ' natL natR assoc l
    (fun f y => Functor.OplaxLeftLinear.δₗ_naturality_left a.toFunctor f y) lnatR
    (fun c c' y => Functor.OplaxLeftLinear.δₗ_associativity a.toFunctor c c' y) lleft j
  have hL : ∀ c y : C.carrier,
      (l c y).hom ≫ E.incl.obj c ◁ θ.hom.app y = θ.hom.app (c ⊗ y) ≫ δ E.incl c y := fun c y => by
    rw [← hθ c y, hl, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hu : ∀ c y : C.carrier, leftLineator κ.unitFrame c y = δ E.incl c y := fun c y => by
    change E.incl.map (𝟙 (c ⊗ y)) ≫ leftLineator E.unitMap c y = _
    erw [leftLineator_unitMap, CategoryTheory.Functor.map_id, Category.id_comp]
  have hR : ∀ (y c : C.carrier), rightLineator a y c ≫ θ.hom.app y ▷ E.incl.obj c =
      θ.hom.app (c ⊗ y) ≫ rightLineator κ.unitFrame y c := fun y c => by
    rw [hf y c, κ.isFrame_unitFrame y c]
    change ((l c y).hom ≫ (κ.move c (Q.obj y)).hom) ≫ θ.hom.app y ▷ E.incl.obj c = _
    rw [Category.assoc, ← κ.move_naturality_right]
    erw [reassoc_of% hL c y, hu]
    rfl
  let e : a ≅ κ.unitFrame :=
    { hom := ⟨θ.hom, fun c y => (hL c y).trans (congrArg _ (hu c y).symm), hR⟩
      inv := ⟨θ.inv,
        fun (c : C.carrier) (y : C.carrier) => (congrArg (· ≫ _) (hu c y)).trans
          (inv_square (θ.app (c ⊗ y)) (whiskerLeftIso (E.incl.obj c) (θ.app y)) (hL c y)),
        fun (y : C.carrier) (c : C.carrier) =>
          inv_square (θ.app (c ⊗ y)) (whiskerRightIso (θ.app y) (E.incl.obj c)) (hR y c)⟩
      hom_inv_id := BimoduleFunctor.hom_ext θ.hom_inv_id
      inv_hom_id := BimoduleFunctor.hom_ext θ.inv_hom_id }
  have key : ∀ u v : C.carrier,
      θ.inv.app (v ⊗ u) ≫ (K' u v).hom ≫ (θ.hom.app u ⊗ₘ θ.hom.app v) =
        E.incl.map (β_ v u).hom ≫ δ E.incl u v := fun u v => by
    have h' := hθ u v
    rw [hκ', Category.assoc] at h'
    rw [← cancel_mono (μ E.incl u v)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
    rw [← cancel_epi (θ.hom.app (v ⊗ u)), Iso.hom_inv_id_app_assoc, ← θ.hom.naturality, ← h',
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact ⟨e, Comparison.ext' key⟩

/-- The same for a module category equal to `C`. -/
theorem exists_iso_heq_unitFrame {M : SemisimpleModuleCat k C} (hM : M = self C)
    {c : FinBimodCat.Composite M.revBimod M.revBimod M.revBimod}
    (hc : HEq c (swapComposite (selfComposite (self C)))) (a : M.revBimod ⟶ E.toBimod)
    [(intoTotal a).Full] [(intoTotal a).Faithful] (hf : κ.IsFrame a)
    (ha : ∀ x, E.grading.component 1 x ↔ (intoTotal a).essImage x) (K : Comparison c a a a)
    (h : HEq (Comparison.assocIso K K K K) (swapAssocIso (selfAssocIso C))) :
    ∃ (a' : M.revBimod ⟶ E.toBimod) (e : a ≅ a'),
      HEq a' κ.unitFrame ∧ HEq (K.transport e e e) κ.unitComparison := by
  subst hM
  obtain rfl := eq_of_heq hc
  obtain ⟨e, he⟩ := κ.exists_iso_unitFrame a hf ha K (eq_of_heq h)
  exact ⟨κ.unitFrame, e, HEq.rfl, heq_of_eq he⟩

end GradedExtension.CentralStructure

namespace ModuleGluingData

open GradedExtension

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] {κ : E.CentralStructure}

/-- Based data of the Picard 2-group give data that are constant in degree one. -/
theorem eq_of_isPicardBased {D : (picardTwoGroup k C).NerveData (SingleObj G)}
    (hD : D.IsPicardBased (SingleObj.star G)) :
    (ofNerveData D).module 1 = self C ∧
      HEq ((ofNerveData D).product (one_mul 1)) (swapComposite (selfComposite (self C))) ∧
      HEq ((ofNerveData D).assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1))
        (swapAssocIso (selfAssocIso C)) := by
  have h : (ofNerveData D).module 1 = self C := congrArg Subtype.val hD.obj_id
  have hc := @swapComposite_heq k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ h h h hD.comp_id
  exact ⟨h, hc, @swapAssocIso_heq k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ h h h h h h hD.comp_id hD.comp_id hD.comp_id hD.comp_id hD.assoc_id⟩

/-- A model of based data can be normalised at the neutral element. -/
theorem ModelIn.exists_normalised {D : (picardTwoGroup k C).NerveData (SingleObj G)}
    (hD : D.IsPicardBased (SingleObj.star G)) (m : (ofNerveData D).ModelIn κ) :
    ∃ m' : (ofNerveData D).ModelIn κ,
      HEq (m'.comp 1) κ.unitFrame ∧ HEq (m'.comparison (one_mul 1)) κ.unitComparison := by
  classical
  obtain ⟨hM, hc, ha⟩ := eq_of_isPicardBased hD
  have := m.comp_full 1
  have := m.comp_faithful 1
  obtain ⟨a', e, ha', he⟩ := κ.exists_iso_heq_unitFrame hM hc (m.comp 1) (m.isFrame 1)
    (m.comp_essImage 1) (m.comparison (one_mul 1))
    ((heq_of_eq (BimodClass.AssocIso.ext' fun u v x => m.assocMap_eq _ _ _ _ u v x)).trans ha)
  let W : ∀ g, Σ a, (m.comp g ≅ a) := fun g =>
    if h : g = 1 then h.symm ▸ ⟨a', e⟩ else ⟨m.comp g, Iso.refl _⟩
  have hW : W 1 = ⟨a', e⟩ := dif_pos rfl
  have hfull : ∀ g, (intoTotal (W g).1).Full := fun g =>
    haveI := m.comp_full g
    Functor.Full.of_iso (intoTotalIso (W g).2)
  have hfaith : ∀ g, (intoTotal (W g).1).Faithful := fun g =>
    haveI := m.comp_faithful g
    Functor.Faithful.of_iso (intoTotalIso (W g).2)
  refine ⟨{ comp := fun g => (W g).1
            comp_full := hfull
            comp_faithful := hfaith
            comp_essImage := fun g x => by
              rw [m.comp_essImage g x, Functor.essImage_eq_of_natIso (intoTotalIso (W g).2)]
            isFrame := fun g => (m.isFrame g).of_iso (W g).2
            comparison := fun p => (m.comparison p).transport (W _).2 (W _).2 (W _).2
            assocMap_eq := fun {g h l gh hl f} p q p' q' u v x => by
              have := m.comp_full f
              have := m.comp_faithful f
              have := hfull f
              have := hfaith f
              refine Eq.trans ?_ (m.assocMap_eq p q p' q' u v x)
              exact congrArg (fun A => (BimodClass.AssocIso.iso A u v x).hom)
                (Comparison.assocIso_transport (m.comparison p) (m.comparison p') (m.comparison q)
                  (m.comparison q') (W g).2 (W h).2 (W l).2 (W gh).2 (W hl).2 (W f).2) }, ?_⟩
  change HEq (W 1).1 _ ∧
    HEq ((m.comparison (one_mul 1)).transport (W 1).2 (W 1).2 (W 1).2) _
  exact hW ▸ ⟨ha', he⟩

end ModuleGluingData

end TensorCat

end
