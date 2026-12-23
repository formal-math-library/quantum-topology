import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.EvaluatedMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.OutputEvaluation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.UniversalMaps

/-!
# Values of arrows over an operator with a universal value

Let all inputs of an operator between placed objects go to its only output, and let a section over
the operator have a universal value there.  If a prestack sees the maps out of this value, then the
arrows over the operator from the source of the section are the arrows between their values on the
prestack.

## Main results

* `SatakeTheory.Placed.existsUnique_map_of_isStronglyCocartesian`: arrows through a universal arrow.
* `SatakeTheory.existsUnique_evaluation_map`: **the arrows are those between the values.**
-/

noncomputable section

universe w v' v u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- An equation of arrows between isomorphic pairs of objects. -/
theorem eq_comp_iff_of_comp_eq {C : Type*} [Category* C] {x x' y y' m : C} {p : x ⟶ m} {q : m ⟶ y}
    {α : x ≅ x'} {γ : y ≅ y'} {w : x' ⟶ y'} (h : p ≫ q ≫ γ.hom = α.hom ≫ w) {g : x ⟶ y} :
    w = α.inv ≫ g ≫ γ.hom ↔ p ≫ q = g := by
  rw [Iso.eq_inv_comp, ← h, ← Category.assoc, cancel_mono]

section Placed

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {𝒳 𝒜 ℰ : Type*} [Category* 𝒳]
  [Category* 𝒜] [Category* ℰ] {D : J ⥤ O} {P : 𝒳 ⥤ O} {c₀ c₁ : J} {g₀ : c₀ ⟶ c₁} {S : 𝒜 ⥤ 𝒳}
  {Φ : Placed D P ⥤ ℰ}

/-- Arrows of placed objects over an arrow with a universal lift are those after this lift. -/
theorem Placed.existsUnique_map_of_isStronglyCocartesian
    (h₁ : ∀ x, P.obj (S.obj x) = D.obj c₁)
    (h₂ : ∀ {x y} (f : x ⟶ y), P.IsHomLift (𝟙 (D.obj c₁)) (S.map f)) {x : 𝒳}
    {hx : P.obj x = D.obj c₀} {v y : 𝒜} {φ : x ⟶ S.obj v}
    (hφ : P.IsStronglyCocartesian (D.map g₀) φ)
    (hS : ∀ ψ : S.obj v ⟶ S.obj y, P.IsHomLift (𝟙 (D.obj c₁)) ψ → ∃ χ, S.map χ = ψ)
    {hy : P.obj (S.obj y) = D.obj c₁} {g : Φ.obj ⟨c₀, x, hx⟩ ⟶ Φ.obj ⟨c₁, S.obj y, hy⟩}
    (key : ∃! ψ : v ⟶ y, Φ.map (⟨g₀, φ, hφ.toIsHomLift⟩ :
      (⟨c₀, x, hx⟩ : Placed D P) ⟶ (Placed.atPlace c₁ S h₁ h₂).obj v) ≫
        Φ.map ((Placed.atPlace c₁ S h₁ h₂).map ψ) = g) :
    ∃! φ' : x ⟶ S.obj y, ∃ h, Φ.map (⟨g₀, φ', h⟩ : (⟨c₀, x, hx⟩ : Placed D P) ⟶
      ⟨c₁, S.obj y, hy⟩) = g := by
  let ε : (⟨c₀, x, hx⟩ : Placed D P) ⟶ (Placed.atPlace c₁ S h₁ h₂).obj v :=
    ⟨g₀, φ, hφ.toIsHomLift⟩
  have h (ψ : v ⟶ y) : P.IsHomLift (D.map g₀) (φ ≫ S.map ψ) := by
    have := (ε ≫ (Placed.atPlace c₁ S h₁ h₂).map ψ).isHomLift
    rwa [show (ε ≫ (Placed.atPlace c₁ S h₁ h₂).map ψ).place = g₀ from Category.comp_id _] at this
  have h' (ψ : v ⟶ y) : Φ.map ε ≫ Φ.map ((Placed.atPlace c₁ S h₁ h₂).map ψ) =
      Φ.map (⟨g₀, φ ≫ S.map ψ, h ψ⟩ : (⟨c₀, x, hx⟩ : Placed D P) ⟶ ⟨c₁, S.obj y, hy⟩) :=
    (Φ.map_comp _ _).symm.trans (congrArg Φ.map (Placed.Hom.ext (Category.comp_id _) rfl))
  obtain ⟨ψ, hψ, hψ'⟩ := key
  refine ⟨φ ≫ S.map ψ, ⟨h ψ, (h' ψ).symm.trans hψ⟩, ?_⟩
  rintro χ ⟨hχ, hQ⟩
  obtain ⟨χ', ⟨hχ', rfl⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P (D.map g₀) φ
    (𝟙 _) (D.map g₀) (Category.comp_id _).symm χ
  obtain ⟨ψ', rfl⟩ := hS χ' hχ'
  rw [hψ' ψ' ((h' ψ').trans hQ)]

end Placed

/-- **Maps to one position** that leave out no position agree, also between isomorphic objects. -/
theorem isHomLift_comp_of_ne_none {E : Type v'} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
    {x x' y y' : E} {a : x' ⟶ x} {f : x ⟶ y} {b : y ⟶ y'} [IsIso a] [IsIso b]
    {R R' S S' : FinPtd.{w}} {φ : R ⟶ S} (hf : P.IsHomLift φ f) (hφ : ∀ i, φ i ≠ none)
    {ψ : R' ⟶ S'} (hψ : ∀ i, ψ i ≠ none) (hx : P.obj x' = R') (hy : P.obj y' = S')
    (hS : S'.card = 1) : P.IsHomLift ψ (a ≫ f ≫ b) := by
  have hi {x y : E} (c : x ⟶ y) [IsIso c] (i) : P.map c i ≠ none := fun h => by
    have h' : (P.map c ≫ P.map (inv c)) i = some i := by
      rw [← P.map_comp, IsIso.hom_inv_id, P.map_id]
      rfl
    exact Option.some_ne_none i (h'.symm.trans (congrArg (Option.bind · (P.map (inv c))) h))
  have hc {x y z : E} {c : x ⟶ y} {d : y ⟶ z} (hc : ∀ i, P.map c i ≠ none)
      (hd : ∀ i, P.map d i ≠ none) (i) : P.map (c ≫ d) i ≠ none := fun h => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hc i)
    rw [P.map_comp] at h
    exact hd j ((congrArg (Option.bind · (P.map d)) hj).symm.trans h)
  have h : ∀ i, P.map f i ≠ none := by
    subst_hom_lift P φ f
    exact hφ
  subst hx hy
  suffices P.map (a ≫ f ≫ b) = ψ from this ▸ IsHomLift.map P _
  funext i
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hc (hi a) (hc h (hi b)) i)
  obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (hψ i)
  exact hj.trans ((congrArg some (Fin.ext (by omega))).trans hj'.symm)

section Universal

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {J O : Type (u + 1)} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Z : ClassicalPrestack k}
  {P : PlacedPoints D (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (Prestack.dgPoints.algebra Z.deRham)}
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} (V : P.Evaluation hq)
  {c₀ c₁ : J} {g₀ : c₀ ⟶ c₁} {τ : ComposableArrows O 1} (hτ : τ = ComposableArrows.mk₁ g₀ ⋙ D)
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) τ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) τ s)
  {r : Fin (π.obj (τ.obj 1)).card} (hr : ∀ i, i = r)
  (hall : ∀ i, positionMap π (τ.map (homOfLE (Fin.zero_le 1))) i = some r)
  (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
  {t : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory}
  {r' : Fin ((D ⋙ π).obj c₁).card}
  (ht : Prestack.dgPointsMap (deRhamMap t) ≫ (fibreSpaceIso hlift hfac hc hW _).hom ≫
      pullback.snd _ _ = lift (𝟙 _) (SSet.const (nerveEquiv.symm
        (⟨c₀, c₁, g₀, r'⟩ : Operation (D ⋙ π)))) ≫ P.points)
  {y : (outputSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) r : SSet.{u + 1}) _⦋0⦌}
  (hb : ∀ {N : (Prestack.QCoh (partFibre hlift hfac (endPart (π := π) r)).deRham :
      SSet.{u + 1}) _⦋0⦌} (_ : N.1 = (sectionsPullback (moduleFamilyProj k)
        (fibreSpaceIso hlift hfac hc hW _).hom (fibreSpaceIso_hom_base hlift hfac hc hW _)).app
          _ y.1) {m : (Prestack.QCoh (partFibre hlift hfac (startPart (π := π) r)).deRham :
      SSet.{u + 1}) _⦋0⦌} (θ : Edge (startTuple hlift hfac hc hW hs r) m.1),
    IsCoCartesianEdge (Prestack.qcohProj _) θ.edge → (Prestack.qcohProj _).app _ θ.edge =
      ComposableArrows.mk₁ ((SubOperation.toFinPtd τ).map (pushHom r)) →
    Function.Bijective ((hoPullback t).map : (hoObj m ⟶ (hoPullback (operationTransport q hlift
      hfac ((SubOperation.toOperation τ).map (pushHom r)))).obj (hoObj N)) → _))

include hτ hall hu ht hb

/-- **Values of arrows through a universal value** are all arrows between the values. -/
theorem existsUnique_evaluation_output
    (h₁ : ∀ y, (indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).obj
        ((outputObjects _ _ (moduleFamilyProj k) hr).obj y) = D.obj c₁)
    (h₂ : ∀ {y y'} (f : y ⟶ y'), (indexFunctor (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (moduleFamilyProj k))).IsHomLift (𝟙 (D.obj c₁))
          ((outputObjects _ _ (moduleFamilyProj k) hr).map f))
    {z : (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) _⦋0⦌}
    (e : Edge z ((ofOutputSections _ _ (moduleFamilyProj k) hr).app _ (outputValue r hs)))
    (he : e.edge = ⟨τ, s, hs⟩)
    (hz : (indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).obj (HomotopyCategory.mk z) =
        D.obj c₀)
    (ε : (⟨c₀, HomotopyCategory.mk z, hz⟩ : PlacedPoints.PlacedSections D _ _ _) ⟶
      (Placed.atPlace c₁ (outputObjects _ _ (moduleFamilyProj k) hr) h₁ h₂).obj
        (HomotopyCategory.mk (outputValue r hs)))
    (hε : ε.place = g₀) (hε' : ε.hom = HomotopyCategory.homMk e.toTruncated)
    {g : V.functor.obj ⟨c₀, HomotopyCategory.mk z, hz⟩ ⟶ V.functor.obj
      ((Placed.atPlace c₁ (outputObjects _ _ (moduleFamilyProj k) hr) h₁ h₂).obj
        (HomotopyCategory.mk y))}
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift (π.map (D.map g₀)) g) :
    ∃! ψ : (HomotopyCategory.mk (outputValue r hs) : ((truncation 2).obj (outputSections
        (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k) r :
          SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk y,
      V.functor.map ε ≫ V.functor.map
        ((Placed.atPlace c₁ (outputObjects _ _ (moduleFamilyProj k) hr) h₁ h₂).map ψ) = g := by
  have hI := (hq.1.isCoCartesianFibration_familiesProj (g := partSpace.base
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (endPart (π := π) r) ▷ NFin.{u + 1})).1
  have : Quasicategory (outputSections (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) r) := quasicategory_fibre _ _
  obtain ⟨T, hT⟩ := exists_partTransport_transport hlift hfac hc hW (pushHom (π := π) r)
  have hd' : (Prestack.dgPointsMap (deRhamMap t) ≫ (fibreSpaceIso hlift hfac hc hW _).hom) ≫
      partSpace.base _ (pullback.snd a (toAnimated k)) _ = Prestack.dgPoints.algebra Z.deRham :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibreSpaceIso_hom_base hlift hfac hc hW _)).trans (Prestack.dgPointsMap_algebra _))
  obtain ⟨α, γ, h⟩ := exists_outputIsos V hs hr (leftFibrations_dgLift hW) hτ hall T hd'
    ((Category.assoc _ _ _).trans ht) h₁ h₂ e he hz ε hε hε'
  obtain ⟨N, hN⟩ : ∃ N : (Prestack.QCoh (partFibre hlift hfac (endPart (π := π) r)).deRham :
      SSet.{u + 1}) _⦋0⦌, N.1 = (sectionsPullback (moduleFamilyProj k)
        (fibreSpaceIso hlift hfac hc hW _).hom (fibreSpaceIso_hom_base hlift hfac hc hW _)).app
          _ y.1 :=
    ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 ((pointedSetAt_sectionsPullback _ _ _).trans
      ((vertex_mem_fibre_iff _ _ _).1 y.2))⟩, rfl⟩
  have key := existsUnique_pulled_valueHom hlift hfac hc hW hs hu T hT t hN (hb hN) rfl hd'
    (g := α.inv ≫ g ≫ γ.hom.app (HomotopyCategory.mk y)) ?_
  · exact (existsUnique_congr fun ψ => eq_comp_iff_of_comp_eq (γ := γ.app _)
      ((h ψ).trans (congrArg (α.hom ≫ ·) (Functor.map_comp _ _ _).symm))).1 key
  · have hφ (i) : (SubOperation.toFinPtd τ).map (pushHom (π := π) r) i ≠ none := fun h =>
      Option.some_ne_none (0 : Fin 1) ((map_pushHom_apply r i).symm.trans
        (congrArg (Option.bind · (eqToHom (congrArg FinPtd.of.{u + 1}
          (PartValues.card_leaves_position (π := π) (σ := τ) 1 r)) : _ ⟶ FinPtd.of.{u + 1} 1)) h))
    have hγ : IsIso (γ.hom.app (HomotopyCategory.mk y)) := (γ.app _).isIso_hom
    refine @isHomLift_comp_of_ne_none _ _ _ _ _ _ _ _ _ _ _ hγ _ _ _ _ _ hg (fun i => ?_) _ hφ ?_ ?_
      (PartValues.card_leaves_position 1 r)
    · subst hτ
      exact fun h => Option.some_ne_none r ((hall i).symm.trans h)
    · have := T.isHomLift_valueHom hs
      exact (Functor.congr_obj (sectionsFunctor_index _ _ _) _).trans (IsHomLift.domain_eq _
        ((SubOperation.toFinPtd τ).map (pushHom (π := π) r)) (T.valueHom hs))
    · refine (Functor.congr_obj (sectionsFunctor_index _ _ _) _).trans
        ((Functor.congr_obj (sectionsFunctor_index _ _ _) _).trans ?_)
      exact (congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 y.2)).trans
        (congrArg FinPtd.of (PartValues.card_leaves_position 1 r).symm)

/-- **Values of arrows over an operator with a universal value.** -/
theorem existsUnique_evaluation_map
    [InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))]
    {z : (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) _⦋0⦌}
    (e : Edge z ((ofOutputSections _ _ (moduleFamilyProj k) hr).app _ (outputValue r hs)))
    (he : e.edge = ⟨τ, s, hs⟩)
    (hz : (indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).obj (HomotopyCategory.mk z) =
        D.obj c₀)
    (hφ : (indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).IsStronglyCocartesian (D.map g₀)
        (HomotopyCategory.homMk e.toTruncated))
    (hy : (indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).obj
        (HomotopyCategory.mk ((ofOutputSections _ _ (moduleFamilyProj k) hr).app _ y)) = D.obj c₁)
    {g : V.functor.obj ⟨c₀, HomotopyCategory.mk z, hz⟩ ⟶ V.functor.obj
      ⟨c₁, HomotopyCategory.mk ((ofOutputSections _ _ (moduleFamilyProj k) hr).app _ y), hy⟩}
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift (π.map (D.map g₀)) g) :
    ∃! φ : (HomotopyCategory.mk z : PlacedPoints.FamilyHo _ _ _) ⟶
        HomotopyCategory.mk ((ofOutputSections _ _ (moduleFamilyProj k) hr).app _ y),
      ∃ h, V.functor.map ⟨g₀, φ, h⟩ = g := by
  subst hτ
  have h₂ {x y} (f : x ⟶ y) := isHomLift_outputObjects_map (ω := pullback.fst a (toAnimated k) ≫ ω)
    (β := pullback.snd a (toAnimated k)) (p := moduleFamilyProj k)
      (τ := ComposableArrows.mk₁ g₀ ⋙ D) hr f
  have h₁ (x) := index_obj_outputObjects (ω := pullback.fst a (toAnimated k) ≫ ω)
    (β := pullback.snd a (toAnimated k)) (p := moduleFamilyProj k)
      (τ := ComposableArrows.mk₁ g₀ ⋙ D) hr x
  let ε : (⟨c₀, HomotopyCategory.mk z, hz⟩ : PlacedPoints.PlacedSections D _ _ _) ⟶
      (Placed.atPlace c₁ (outputObjects _ _ (moduleFamilyProj k) hr) h₁ h₂).obj
        (HomotopyCategory.mk (outputValue r hs)) :=
    ⟨g₀, HomotopyCategory.homMk e.toTruncated, hφ.toIsHomLift⟩
  have key := existsUnique_evaluation_output hlift hfac hc hW V rfl hs hr hall hu ht hb h₁ h₂
    e he hz ε rfl rfl hg
  have hI := (hq.1.isCoCartesianFibration_familiesProj (g := partSpace.base
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (endPart (π := π) r) ▷ NFin.{u + 1})).1
  have : Quasicategory (outputSections (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) r) := quasicategory_fibre _ _
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact Placed.existsUnique_map_of_isStronglyCocartesian (Φ := V.functor) (g₀ := g₀)
    (S := outputObjects (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) hr) (v := HomotopyCategory.mk (outputValue r hs))
    (φ := HomotopyCategory.homMk e.toTruncated) (y := HomotopyCategory.mk y) (hx := hz) (hy := hy)
    (g := g) h₁ h₂ hφ (fun ψ hψ => (existsUnique_ofOutputSections_map hr hq.1 hψ).exists) key

end Universal

end SatakeTheory
