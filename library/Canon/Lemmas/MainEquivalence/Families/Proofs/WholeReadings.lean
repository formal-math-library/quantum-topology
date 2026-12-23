import Canon.Lemmas.MainEquivalence.Families.ArrowActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.BaseChangedEdges
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ReadingSquares

/-!
# Readings of all positions

Some positions of operators are read at the points of a prestack.  If these are all positions of the
source and of the target of an arrow of operators, then an arrow of a family over it is read as an
arrow of tuples with all these positions.

## Main results

* `SatakeTheory.MainEquivalence.mk_eq_allPositions`: embeddings of all positions.
* `SatakeTheory.MainEquivalence.selectedReading_of_surjective`: readings of all positions.
* `SatakeTheory.MainEquivalence.exists_isCoCartesianEdge_homMk`: cocartesian arrows.
* `SatakeTheory.MainEquivalence.exists_readPositions_map`: the readings of arrows.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Positions

variable {D : Type w} [Category.{0} D]

/-- **An embedding of all positions** is the identity. -/
theorem mk_eq_allPositions {Φ F : D ⥤ FinPtd.{w}} (ι : PositionEmbedding Φ F (𝟭 FinPtd.{w}))
    (h : ∀ X, Function.Surjective (ι.toFun X)) :
    (⟨Φ, ι⟩ : (Φ : D ⥤ FinPtd.{w}) × PositionEmbedding Φ F (𝟭 FinPtd.{w})) =
      ⟨F, allPositions F⟩ := by
  have hid {n : ℕ} {i : Fin n → Fin n} (hi : StrictMono i) (hs : Function.Surjective i) : i = id :=
    (hi.range_inj strictMono_id).1 (hs.range_eq.trans Set.range_id.symm)
  have hc (X : D) : Φ.obj X = F.obj X := ULift.ext _ _ (by
    have := Fintype.card_of_bijective ⟨(ι.strictMono X).injective, h X⟩
    simpa using this)
  have key {m m' n n' : FinPtd.{w}} (e : m = m') (e' : n = n') (g : m ⟶ n) (g' : m' ⟶ n')
      {i : Fin m.card → Fin m'.card} {i' : Fin n.card → Fin n'.card} (hi : StrictMono i)
      (hs : Function.Surjective i) (hi' : StrictMono i') (hs' : Function.Surjective i')
      (H : ∀ p b, g' p = some (i' b) ↔ ∃ a, i a = p ∧ g a = some b) : g ≍ g' := by
    subst e e'
    obtain rfl := hid hi hs
    obtain rfl := hid hi' hs'
    refine heq_of_eq (funext fun p => Option.ext fun b => ?_)
    exact ⟨fun hb => (H p b).2 ⟨p, rfl, hb⟩, fun hb => by
      obtain ⟨a, rfl, ha⟩ := (H p b).1 hb
      exact ha⟩
  obtain rfl : Φ = F := CategoryTheory.Functor.hext hc fun X Y f => key (hc X) (hc Y) _ _
    (ι.strictMono X) (h X) (ι.strictMono Y) (h Y) (ι.map_eq_some f)
  obtain ⟨t, ht, hm⟩ := ι
  obtain rfl : t = fun _ a => a := funext fun X => hid (ht X) (h X)
  rfl

variable {O : Type w} [Category.{0} O] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}} {Φ : D ⥤ FinPtd.{w}}
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B}

/-- **Readings of all positions.** -/
theorem selectedReading_of_surjective (ι : PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w}))
    (h : ∀ X, Function.Surjective (ι.toFun X)) (p : E ⟶ B ⊗ NFin.{w})
    (a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W) (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π))
    (hβ : a ≫ β = snd _ _ ≫ b) : selectedReading ι p a hω hβ = familyReading p a hω hβ :=
  congrArg (fun s : (Φ : D ⥤ FinPtd.{w}) × PositionEmbedding Φ (Ψ ⋙ π) (𝟭 FinPtd.{w}) =>
    selectedReading s.2 p a hω hβ) (mk_eq_allPositions ι h)

end Positions

/-- **Cocartesian arrows are classes of coCartesian edges.** -/
theorem exists_isCoCartesianEdge_homMk {S : Type w} [Category.{0} S] {𝒳 : SSet.{w}}
    {α : 𝒳 ⟶ nerve S} (hα : IsCoCartesianFibration α) {s t : S} {g : s ⟶ t}
    {x y : ((truncation 2).obj 𝒳).HomotopyCategory} {f : x ⟶ y}
    (hf : (indexFunctor α).IsStronglyCocartesian g f) :
    ∃ (c d : 𝒳 _⦋0⦌) (e : Edge c d), IsCoCartesianEdge α e.edge ∧ x = HomotopyCategory.mk c ∧
      y = HomotopyCategory.mk d ∧ f ≍ HomotopyCategory.homMk e.toTruncated := by
  have := hα.1
  have : Quasicategory 𝒳 := quasicategory_of_innerFibration α
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact ⟨x, y, e, SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hα e g, rfl, rfl,
    HEq.rfl⟩

variable {k : Type u} [Field k] [CharZero k] {O D D' : Type (u + 1)} [Category.{0} O]
  [Category.{0} D] [Category.{0} D'] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {𝒳 : SSet.{u + 1}} {q : 𝒳 ⟶ nerve O}
  {j : 𝒳 ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = q) {Y : Prestack k} {κ : D ⥤ O}
  {a : nerve (Operation (κ ⋙ π)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along κ π))
  (hβ : a ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y) (T : D' ⥤ D) {Φ : D' ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ ((T ⋙ κ) ⋙ π) (𝟭 FinPtd.{u + 1}))
  (hω' : (nerveMap (KeptOperation.toWhole ι ⋙ Operation.along T (κ ⋙ π)) ▷ _ ≫ a) ≫ ω =
    fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along (T ⋙ κ) π))
  (hβ' : (nerveMap (KeptOperation.toWhole ι ⋙ Operation.along T (κ ⋙ π)) ▷ _ ≫ a) ≫ β =
    snd _ _ ≫ Prestack.dgPoints.algebra Y) (hq : IsCoCartesianFibration q)

/-- **Arrows between operators all of whose positions are read.** -/
theorem exists_readPositions_map {x y : BaseChange (T ⋙ κ) (indexFunctor q)} (f : x ⟶ y)
    (hx : Function.Surjective (ι.toFun x.base)) (hy : Function.Surjective (ι.toFun y.base))
    {c d : 𝒳 _⦋0⦌} (e : Edge c d) (hc : x.total = HomotopyCategory.mk c)
    (hd : y.total = HomotopyCategory.mk d) (hf : f.total ≍ HomotopyCategory.homMk e.toTruncated) :
    ∃ (A B : (pullback (nerveMap κ) (correspondenceFamily.proj ω β (moduleFamilyProj k)) :
        SSet.{u + 1}) _⦋0⦌) (E : Edge A B),
      (pullback.fst (nerveMap κ) (correspondenceFamily.proj ω β _)).app _ E.edge =
        ComposableArrows.mk₁ (T.map f.base) ∧
      (pullback.snd (nerveMap κ) (correspondenceFamily.proj ω β _)).app _ E.edge =
        j.app _ e.edge ∧
      (readPositions hj ι hω' hβ' hq).obj x =
        HomotopyCategory.mk ((familyReading (moduleFamilyProj k) a hω hβ).app _ A) ∧
      (readPositions hj ι hω' hβ' hq).obj y =
        HomotopyCategory.mk ((familyReading (moduleFamilyProj k) a hω hβ).app _ B) ∧
      (readPositions hj ι hω' hβ' hq).map f ≍ HomotopyCategory.homMk
        (E.map (familyReading (moduleFamilyProj k) a hω hβ)).toTruncated := by
  let K : Ends.{u + 1} ⥤ D' := Ends.arrow f.base
  let L : pullback (nerveMap ((K ⋙ T) ⋙ κ)) (correspondenceFamily.proj ω β (moduleFamilyProj k)) ⟶
      pullback (nerveMap κ) (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap (K ⋙ T)) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  let R₀ := overOperators hj ((K ⋙ T) ⋙ κ) ≫ L
  let a₁ := nerveMap (Operation.along T (κ ⋙ π)) ▷ _ ≫ a
  let a₂ := nerveMap (Operation.along (K ⋙ T) (κ ⋙ π)) ▷ _ ≫ a
  have hω₁ : a₁ ≫ ω = fst _ _ ≫ nerveMap (Operation.along (T ⋙ κ) π) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  have hβ₁ : a₁ ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  have hω₂ : a₂ ≫ ω = fst _ _ ≫ nerveMap (Operation.along ((K ⋙ T) ⋙ κ) π) := by
    rw [Category.assoc, hω, whiskerRight_fst_assoc]
    rfl
  have hβ₂ : a₂ ≫ β = snd _ _ ≫ Prestack.dgPoints.algebra Y := by
    rw [Category.assoc, hβ, whiskerRight_snd_assoc]
  have hs (i : Ends.{u + 1}) : Function.Surjective ((ι.along K).toFun i) := by
    obtain ⟨i⟩ := i
    match i with
    | 0 => exact hx
    | 1 => exact hy
  have h₁ := selectedReading_square (p := moduleFamilyProj k) ι hω₁ hβ₁ K hω₂ hβ₂ (𝟙 _)
    (Category.id_comp _) (by
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a)
        (comp_whiskerRight (nerveMap (Operation.along K ((T ⋙ κ) ⋙ π))) _ _).symm))
  have h₂ := familyReading_square (p := moduleFamilyProj k) hω hβ (K ⋙ T) hω₂ hβ₂ (𝟙 _)
    (Category.id_comp _) (by
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp])
  have h₃ := selectedReading_eq_partialReading ι (moduleFamilyProj k) hω₁ hβ₁
  have h₄ := selectedReading_of_surjective (ι.along K) hs (moduleFamilyProj k) a₂ hω₂ hβ₂
  have key : moveBase (κ := T ⋙ κ) (κ' := (K ⋙ T) ⋙ κ) (indexFunctor q) K rfl ⋙
      readPositions hj ι hω' hβ' hq = (baseChangeHo ((K ⋙ T) ⋙ κ) hq ⋙ mapHo R₀) ⋙
        mapHo (familyReading (moduleFamilyProj k) a hω hβ) := by
    refine moveBase_reading hq rfl ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (overOperators_along hj _ K)).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
    have h₅ := (congrArg (_ ≫ ·) h₃.symm).trans
      (h₁.trans ((congrArg (· ≫ _) h₄).trans h₂.symm))
    exact congrArg (overOperators hj ((K ⋙ T) ⋙ κ) ≫ ·) h₅
  let x' : BaseChange ((K ⋙ T) ⋙ κ) (indexFunctor q) := ⟨⟨0⟩, x.total, x.obj_total⟩
  let y' : BaseChange ((K ⋙ T) ⋙ κ) (indexFunctor q) := ⟨⟨1⟩, y.total, y.obj_total⟩
  let f' : x' ⟶ y' := ⟨Ends.isInitial.{u + 1}.to ⟨1⟩, f.total, f.isHomLift⟩
  obtain ⟨A, B, E, hE₁, hE₂, hA, hB, hE⟩ := exists_baseChangeHo_map hq f' e hc hd hf
  have hR₁ : R₀ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (K ⋙ T) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))))
  have hR₂ : R₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ j :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))
  let G := mapHo R₀ ⋙ mapHo (familyReading (moduleFamilyProj k) a hω hβ)
  have hG {a b a' b'} (_ : a = a') (_ : b = b') {s : a ⟶ b} {t : a' ⟶ b'} (_ : s ≍ t) :
      G.map s ≍ G.map t := by
    subst_vars
    exact HEq.rfl
  refine ⟨_, _, E.map R₀, ?_, ?_, (Functor.congr_obj key x').trans (congrArg G.obj hA),
    (Functor.congr_obj key y').trans (congrArg G.obj hB),
      (Functor.hcongr_hom key f').trans (hG hA hB hE)⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hR₁ (op ⦋1⦌)) E.edge).trans
      ((congrArg ((nerveMap (K ⋙ T)).app (op ⦋1⦌)) hE₁).trans (CategoryTheory.nerveMap_app_mk₁ _ _))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hR₂ (op ⦋1⦌)) E.edge).trans
      (congrArg (j.app (op ⦋1⦌)) hE₂)

end SatakeTheory.MainEquivalence

end
