import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.MainEquivalence.Hecke.MatchedRestrictions
import Canon.Lemmas.MainEquivalence.StandardChains.UnitMaps

/-!
# Chains with two bundles

Sections of two bundles, of which the first one moved by a point of a group goes to the second one
under a modification, are sections of every chain that restricts the modification and differ there
by the same point.  A chain with two bundles that differ by the value of a cocharacter at the
product of equations of the labels is an image of a standard chain.

## Main results

* `MainEquivalence.exists_isMove_of_matches`: sections of a chain from a modification.
* `MainEquivalence.exists_chainHom_of_isMove`: the map from a standard chain.
-/

noncomputable section

universe u v

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (aroundAll cocharacterPoint_comp)
open LanglandsTheory.ChainMoves
open LanglandsTheory.LoopFamilies (exists_chainHom_of_cutMoves)
open LanglandsTheory.Hecke (topNode le_topNode lift_startNode lift_endNode)
open LanglandsStatement.ChainPoint (startNode endNode)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory SatakeTheory.MainEquivalence
open scoped MonObj

namespace MainEquivalence

section Torsors

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y U W E : Over S} {P Q : SchemeTorsor G Y}
  {T : SchemeTorsor G W} {j : U ⟶ Y} {β : P.pullback j ≅ Q.pullback j} {f : W ⟶ Y}
  {u : MapOver f T P} {v : MapOver f T Q} {b : W ⟶ U} {hb : b ≫ j = f}

/-- Sections that go to points of two torsors, of which the first one moved by a point of the group
goes to the second one, differ by this point. -/
theorem lift_act_eq_of_matches (hm : Matches β u v b hb) {w : E ⟶ (P.pullback j).tot} {a : E ⟶ G}
    {t : E ⟶ Q.tot} (h : (lift w a ≫ (P.pullback j).act) ≫ β.hom.hom ≫ Q.pullbackFst j = t)
    {p : W ⟶ E} (hp : p ≫ w ≫ (P.pullback j).proj = b) {σ τ : W ⟶ T.tot} (hσ : σ ≫ T.proj = 𝟙 _)
    (hτ : τ ≫ T.proj = 𝟙 _) (hσ' : σ ≫ u.hom = p ≫ w ≫ P.pullbackFst j)
    (hτ' : τ ≫ v.hom = p ≫ t) : lift σ (p ≫ a) ≫ T.act = τ := by
  let r := (MapOver.ofPullback P j).lift u b hb
  have hr : r.hom ≫ P.pullbackFst j = u.hom := MapOver.lift_hom_fst _ _ _ _
  have h₁ : σ ≫ r.hom = p ≫ w := by
    refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
    · rw [Category.assoc, hr, hσ', Category.assoc]
    · rw [Category.assoc, r.isPullback.w, ← Category.assoc, hσ, Category.id_comp, Category.assoc,
        hp]
  have h₂ : v.hom = r.hom ≫ β.hom.hom ≫ Q.pullbackFst j := by
    rw [← hm]
    rfl
  refine v.isPullback.hom_ext ?_ ?_
  · have h₃ : lift σ (p ≫ a) ≫ T.act ≫ r.hom = p ≫ lift w a ≫ (P.pullback j).act := by
      rw [r.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h₁, comp_lift_assoc]
    rw [hτ', ← h, h₂, ← Category.assoc p, ← h₃]
    simp only [Category.assoc]
  · rw [Category.assoc, T.act_proj, lift_fst_assoc, hσ, hτ]

end Torsors

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {B : ChainPoint.{u, v} X G}
  {n₀ n₁ n : ChainNode B.operation} (hn₀ : n₀ ≤ n) (hn₁ : n₁ ≤ n)
  {Y U D E : Over (Spec (CommRingCat.of k))} {P Q : SchemeTorsor G Y} {j : U ⟶ Y}
  {β : P.pullback j ≅ Q.pullback j} {f₀ : Disc B n₀ ⟶ Y} {f₁ : Disc B n₁ ⟶ Y} {f : Disc B n ⟶ Y}
  (u₀ : MapOver f₀ (B.torsor n₀) P) (v₁ : MapOver f₁ (B.torsor n₁) Q) {u : MapOver f (B.torsor n) P}
  {v : MapOver f (B.torsor n) Q} (hu : (B.restrict hn₀).hom ≫ u₀.hom = u.hom)
  (hv : (B.restrict hn₁).hom ≫ v₁.hom = v.hom) {b : Disc B n ⟶ U} {hb : b ≫ j = f}
  (hm : Matches β u v b hb) {i : D ⟶ Y} {e : E ⟶ D} {s : D ⟶ P.tot} (hs : s ≫ P.proj = i)
  {t : D ⟶ Q.tot} (ht : t ≫ Q.proj = i) {w : E ⟶ (P.pullback j).tot}
  (hw : w ≫ P.pullbackFst j = e ≫ s) {a : E ⟶ G}
  (ha : (lift w a ≫ (P.pullback j).act) ≫ β.hom.hom ≫ Q.pullbackFst j = e ≫ t)
  {p₀ : Disc B n₀ ⟶ D} (hp₀ : p₀ ≫ i = f₀) {p₁ : Disc B n₁ ⟶ D} (hp₁ : p₁ ≫ i = f₁)
  {p : Disc B n ⟶ E} (hp : p ≫ w ≫ (P.pullback j).proj = b) (h₀ : discMap hn₀ ≫ p₀ = p ≫ e)
  (h₁ : discMap hn₁ ≫ p₁ = p ≫ e)

include u₀ v₁ hu hv hm hs ht hw ha hp₀ hp₁ hp h₀ h₁ in
/-- **Sections of two bundles whose modification is a point of the group** are sections of a chain
that differ by this point. -/
theorem exists_isMove_of_matches :
    ∃ (s₀ : Disc B n₀ ⟶ (B.torsor n₀).tot) (hs₀ : s₀ ≫ (B.torsor n₀).proj = 𝟙 _)
      (s₁ : Disc B n₁ ⟶ (B.torsor n₁).tot) (hs₁ : s₁ ≫ (B.torsor n₁).proj = 𝟙 _),
      IsMove hn₀ hn₁ hs₀ hs₁ (p ≫ a) := by
  let σ₀ := u₀.isPullback.lift (p₀ ≫ s) (𝟙 _) (by rw [Category.assoc, hs, hp₀, Category.id_comp])
  let σ₁ := v₁.isPullback.lift (p₁ ≫ t) (𝟙 _) (by rw [Category.assoc, ht, hp₁, Category.id_comp])
  have hσ₀ : σ₀ ≫ (B.torsor n₀).proj = 𝟙 _ := u₀.isPullback.lift_snd _ _ _
  have hσ₁ : σ₁ ≫ (B.torsor n₁).proj = 𝟙 _ := v₁.isPullback.lift_snd _ _ _
  refine ⟨σ₀, hσ₀, σ₁, hσ₁, lift_act_eq_of_matches hm ha hp (sectionAt_proj _ _ _)
    (sectionAt_proj _ _ _) ?_ ?_⟩
  · rw [← hu, ← Category.assoc, sectionAt_restrict, Category.assoc, u₀.isPullback.lift_fst, hw,
      ← Category.assoc, h₀, Category.assoc]
  · rw [← hv, ← Category.assoc, sectionAt_restrict, Category.assoc, v₁.isPullback.lift_fst,
      ← Category.assoc, h₁, Category.assoc]

end Sections

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {ρ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x} (z : LabelFunctions hx)
  {e : Fin ρ.src.index.card → Label ρ → ℤ} (he : ∀ a j, e a j ≠ 0 → Reaches ρ a j)
  (he' : ∀ i, setMultiplicity e (heckeInputs ρ) i = 1)
  {B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hB : (colour B.operation).isHecke = true)
  (h₀₁ : ∀ c : ChainNode B.operation, aroundAll c ∅ = aroundAll (startNode hB) ∅ ∨
    aroundAll c ∅ = aroundAll (endNode hB) ∅)
  {o : ρ ⟶ B.operation} (ho : inputsBelow o = heckeInputs ρ)
  (ho' : Function.Surjective (labelMap o)) {g : R ⟶ B.algebra}
  (hp : ∀ i, B.points i = testHom g ≫ x (labelMap o i))

include he' h₀₁ ho ho' in
/-- **A chain with two bundles is an image of a standard chain** if these differ by the value of a
cocharacter at the product of functions for the labels. -/
theorem exists_chainHom_of_isMove
    {s₀ : Disc B (aroundAll (startNode hB) ∅) ⟶ (B.torsor (aroundAll (startNode hB) ∅)).tot}
    {hs₀ : s₀ ≫ (B.torsor (aroundAll (startNode hB) ∅)).proj = 𝟙 _}
    {s₁ : Disc B (aroundAll (endNode hB) ∅) ⟶ (B.torsor (aroundAll (endNode hB) ∅)).tot}
    {hs₁ : s₁ ≫ (B.torsor (aroundAll (endNode hB) ∅)).proj = 𝟙 _}
    {u : (NodeFunctions B.points (topNode hB))ˣ}
    (hu : (functionsFunctor.map (nodeLift o g hp (topNode hB))).hom
      (∏ i, z.fn i ((topNode hB).lift o)) = u)
    (h : IsMove (le_topNode hB (startNode hB) ∅) (le_topNode hB (endNode hB) ∅) hs₀ hs₁
      (cocharacterPoint T κ u)) :
    ∃ m : ChainPoint.Hom ((z.units e he).chain T κ) B, m.operation = o ∧ m.map = g := by
  let N := (topNode hB).lift o
  have hi (i) : IsUnit (z.fn i N) := z.isUnit_fn i N fun _ => by
    obtain ⟨j, rfl⟩ := ho' i
    exact ⟨j, Set.mem_univ j, rfl⟩
  let w : (NodeFunctions x N)ˣ := ∏ i, unitOrOne (z.fn i N)
  have hw : mapUnit (nodeLift o g hp (topNode hB)) w = u := Units.ext (Eq.trans
    (congrArg (functionsFunctor.map (nodeLift o g hp (topNode hB))).hom
      ((Units.coe_prod _ _).trans (Finset.prod_congr rfl fun i _ => val_unitOrOne (hi i)))) hu)
  have key : ∀ n (hn : n ≤ topNode hB), n = aroundAll (startNode hB) ∅ ∨
      n = aroundAll (endNode hB) ∅ →
      ∃ (sA : nodeScheme x (n.lift o) ⟶ (((z.units e he).chain T κ).torsor (n.lift o)).tot)
        (hsA : sA ≫ (((z.units e he).chain T κ).torsor (n.lift o)).proj = 𝟙 _)
        (sB : Disc B n ⟶ (B.torsor n).tot) (hsB : sB ≫ (B.torsor n).proj = 𝟙 _)
        (b : nodeScheme x N ⟶ hopfGroup k H),
        IsMove (C := (z.units e he).chain T κ) (ChainNode.lift_monotone o
            (le_topNode hB (startNode hB) ∅)) (ChainNode.lift_monotone o hn)
              (lift_fst (𝟙 (nodeScheme x _)) (1 : _ ⟶ hopfGroup k H)) hsA b ∧
          IsMove (le_topNode hB (startNode hB) ∅) hn hs₀ hsB
            (functionsTestHom X (nodeLift o g hp (topNode hB)) ≫ b) := by
    rintro n hn (rfl | rfl)
    · exact ⟨unitAt _, lift_fst _ _, s₀, hs₀, 1, isMove_one _ _,
        (MonObj.comp_one (M := hopfGroup k H) (functionsTestHom X (nodeLift o g hp
          (topNode hB)))).symm ▸ isMove_one _ hs₀⟩
    · refine ⟨unitAt _, lift_fst _ _, s₁, hs₁, cocharacterPoint T κ w,
        isMove_units z e he _ _ (Finset.prod_congr rfl fun i _ => ?_), ?_⟩
      · have h₀ : ((aroundAll (startNode hB) ∅).lift o).inputs = ∅ :=
          congrArg ChainNode.inputs (lift_startNode ho ho' hB)
        have h₁ : ((aroundAll (endNode hB) ∅).lift o).inputs = heckeInputs ρ :=
          congrArg ChainNode.inputs (lift_endNode ho ho' hB)
        rw [h₀, h₁, he', setMultiplicity, finsum_mem_empty, sub_zero, zpow_one]
      · rw [cocharacterPoint_comp, hw]
        exact h
  obtain ⟨m, hm, hm', -⟩ := exists_chainHom_of_cutMoves (A := (z.units e he).chain T κ) (h' := hB)
    (o := o) (g := g) (hp := hp) (c₀ := startNode hB) fun c => key _ (le_topNode hB c ∅) (h₀₁ c)
  exact ⟨m, hm', hm⟩

end MainEquivalence

end
