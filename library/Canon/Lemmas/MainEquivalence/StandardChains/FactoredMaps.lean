import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainCuts
import Canon.Lemmas.MainEquivalence.StandardChains.MiddleBundles

/-!
# Maps of chains from maps to the outer part

Let a chain over a field have small poles, and let another chain be glued by the values of the same
cocharacter.  A map of chains to the outer part of the first one, which has its ends alone, comes
from a map to the chain itself: the bundles between the ends are fixed by the ends.

## Main results

* `MainEquivalence.exists_chainHom_comp_eq`
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral PositiveGradedBialgebra FactorisationOperation
open LanglandsTheory (aroundAll cocharacterPoint_comp)
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.LoopFamilies
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory (LabelFunctions NodeFunctions mapUnit)
open scoped MonObj

namespace MainEquivalence

/-- Moves between equal sections. -/
theorem _root_.LanglandsTheory.ChainMoves.IsMove.congr {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {C : ChainPoint.{u, v} X G} {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
    {s s' : Disc C n ⟶ (C.torsor n).tot} {hs : s ≫ (C.torsor n).proj = 𝟙 _}
    {hs' : s' ≫ (C.torsor n).proj = 𝟙 _} {t t' : Disc C m ⟶ (C.torsor m).tot}
    {ht : t ≫ (C.torsor m).proj = 𝟙 _} {ht' : t' ≫ (C.torsor m).proj = 𝟙 _} {b : Disc C N ⟶ G}
    (h : IsMove hn hm hs ht b) (e : s = s') (e' : t = t') : IsMove hn hm hs' ht' b := by
  subst e e'
  exact h

/-- Images of sections read on smaller discs. -/
theorem imageSection_sectionAt {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] {A B : ChainPoint.{u, v} X G} (f : ChainPoint.Hom A B) {n N : ChainNode A.operation}
    {m : ChainNode B.operation} (h : n ≤ N) (hN : N ≤ m.lift f.operation)
    {s : Disc A n ⟶ (A.torsor n).tot} {hs : s ≫ (A.torsor n).proj = 𝟙 _} :
    imageSection f hN (sectionAt h s hs) (sectionAt_proj h s hs) =
      imageSection f (h.trans hN) s hs := by
  refine eq_imageSection f (imageSection_proj f) ?_
  have e := imageSection_hom f (h := hN) (hs := sectionAt_proj h s hs)
  rw [← A.restrict_trans h hN, ← Category.assoc (f.torsor m).hom, ← Category.assoc, e,
    Category.assoc, sectionAt_restrict, ← Category.assoc]
  exact congrArg (· ≫ s) (ChainPoint.functionsTestHom_comp _ _ _
    (((Category.id_comp _).trans (imageHom_map f hN)).trans (imageHom_map f _).symm))

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {κ : Λ →+ ℤ} {B : ChainPoint.{u, v} X (hopfGroup k H)} [IsArtinianRing B.algebra]
  (hB : (colour B.operation).isHecke = true)
  (hP : ∀ a ∈ heckeInputs B.operation, ∃ (C : ChainPoint.{u, v} X (hopfGroup k H))
    (m : ChainPoint.Hom B C), IsIso m.map ∧ inputsBelow m.operation = {a} ∧
      (colour C.operation).isHecke = true ∧ HasSmallPoles T κ C)
  (z : LabelFunctions B.disjoint) {j : Fin B.operation.src.index.card → Label B.operation}
  (hj : ∀ a ∈ heckeInputs B.operation, ∀ i, Reaches B.operation a i → i = j a)
  (hz : ∀ i (n : ChainNode B.operation), n.support = {i} → n.punctured = ∅ →
    graphsFunctionsIdeal (n.disc B.points) = Ideal.span {z.fn i n})
  {u : Label B.operation → (NodeFunctions B.points (topNode hB))ˣ}
  (hu : ∀ i, z.fn i (topNode hB) = u i)
  (hS : ∀ c : ChainNode B.operation,
    ∃ s : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot,
      s ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)

variable {A B' : ChainPoint.{u, v} X (hopfGroup k H)} {o : A.operation ⟶ B.operation}
  {g : A.algebra ⟶ B.algebra} (hp : ∀ i, B.points i = testHom g ≫ A.points (labelMap o i))
  (q : ChainPoint.Hom B B') [IsIso q.map] (t : ChainPoint.Hom A B')
  (hto : t.operation = o ≫ q.operation) (htm : t.map = g ≫ q.map)
  (hq : inputsBelow q.operation = heckeInputs B.operation)
  (hq' : Function.Surjective (labelMap q.operation)) (hB' : (colour B'.operation).isHecke = true)
  {c₀ : ChainNode B.operation} (hc₀ : c₀.inputs = ∅)
  {w : Fin B.operation.src.index.card → (NodeFunctions A.points ((topNode hB).lift o))ˣ}
  {s₀ : Disc A ((aroundAll c₀ ∅).lift o) ⟶ (A.torsor ((aroundAll c₀ ∅).lift o)).tot}
  {hs₀ : s₀ ≫ (A.torsor ((aroundAll c₀ ∅).lift o)).proj = 𝟙 _}
  (hA : ∀ c : ChainNode B.operation,
    ∃ (s : Disc A ((aroundAll c ∅).lift o) ⟶ (A.torsor ((aroundAll c ∅).lift o)).tot)
      (hs : s ≫ (A.torsor ((aroundAll c ∅).lift o)).proj = 𝟙 _),
      IsMove (ChainNode.lift_monotone o (le_topNode hB c₀ ∅))
        (ChainNode.lift_monotone o (le_topNode hB c ∅)) hs₀ hs
          (cocharacterPoint T κ (∏ᶠ a ∈ c.inputs, w a)))
  (hw : ∀ a ∈ heckeInputs B.operation,
    mapUnit (ChainPoint.liftDiscHom o g hp (topNode hB)) (w a) = u (j a))

include hH hP hj hz hu hS hto htm hq hq' hB' hc₀ hA hw in
/-- **Maps from a standard chain to the outer part of a chain with small poles** come from maps of
chains. -/
theorem exists_chainHom_comp_eq :
    ∃ f : ChainPoint.Hom A B, f.operation = o ∧ f.map = g ∧ ChainPoint.Hom.comp f q = t := by
  let n₀ : ChainNode B'.operation := aroundAll (topNode hB') ∅
  let n₁ : ChainNode B'.operation :=
    { support := Set.univ
      punctured := ∅
      inputs := heckeInputs B'.operation
      isHecke := hB'
      punctured_subset := Set.empty_subset _
      inputs_subset := subset_rfl
      mem_of_precedes := fun _ _ h _ => (mem_heckeInputs_of_precedes h).1 }
  let c₁ : ChainNode B.operation :=
    { support := Set.univ
      punctured := ∅
      inputs := heckeInputs B.operation
      isHecke := hB
      punctured_subset := Set.empty_subset _
      inputs_subset := subset_rfl
      mem_of_precedes := fun _ _ h _ => (mem_heckeInputs_of_precedes h).1 }
  have l₀ : n₀.lift q.operation = aroundAll c₀ ∅ := lift_eq_aroundAll hq hq' rfl rfl
    (hc₀ ▸ Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h)
  have l₁ : n₁.lift q.operation = aroundAll c₁ ∅ := lift_eq_aroundAll hq hq' rfl rfl
    (Eq.trans (Set.Subset.antisymm (fun _ => mem_inputsBelow)
      fun b ⟨hb, d, _, h, h'⟩ => ⟨hb, d, mem_heckeInputs_pre hb h h', h, h'⟩) hq)
  have lN : (topNode hB').lift q.operation = topNode hB := lift_topNode hq hq' hB' hB
  have k₀ : (aroundAll c₀ ∅).lift o ≤ n₀.lift t.operation := by
    rw [hto, ← l₀]
    exact (ChainNode.lift_comp_le o q.operation n₀).2
  have k₁ : (aroundAll c₁ ∅).lift o ≤ n₁.lift t.operation := by
    rw [hto, ← l₁]
    exact (ChainNode.lift_comp_le o q.operation n₁).2
  have kN : (topNode hB).lift o ≤ (topNode hB').lift t.operation := by
    rw [hto, ← lN]
    exact (ChainNode.lift_comp_le o q.operation _).2
  have hi (S : Set (Fin B.operation.src.index.card)) (hS : S ⊆ heckeInputs B.operation) :
      topMap hB hp ≫ cocharacterPoint T κ (∏ᶠ a ∈ S, w a) =
        cocharacterPoint T κ (∏ᶠ a ∈ S, u (j a)) := by
    refine (cocharacterPoint_comp κ _ (functionsFunctor.map _)).trans (congrArg _ ?_)
    refine (MonoidHom.map_finprod_mem w (mapUnit (ChainPoint.liftDiscHom o g hp (topNode hB)))
      (Set.toFinite S)).trans (finprod_mem_congr rfl fun a ha => hw a (hS ha))
  obtain ⟨s₁, hs₁, h₁⟩ := hA c₁
  obtain ⟨σ₀, hσ₀, e₀⟩ := exists_imageSection_eq q l₀ (imageSection t k₀ s₀ hs₀)
    (imageSection_proj t)
  obtain ⟨σ₁, hσ₁, e₁⟩ := exists_imageSection_eq q l₁ (imageSection t k₁ s₁ hs₁)
    (imageSection_proj t)
  have hb : IsMove (le_topNode hB c₀ ∅) (le_topNode hB c₁ ∅) hσ₀ hσ₁
      (cocharacterPoint T κ (∏ᶠ a ∈ heckeInputs B.operation, u (j a))) := by
    obtain ⟨b, hb, -⟩ := existsUnique_isMove (le_topNode hB c₀ ∅) (le_topNode hB c₁ ∅) hσ₀ hσ₁
    have h := isMove_image (hm₀ := le_topNode hB' n₀ ∅) (hm₁ := le_topNode hB' n₁ ∅) q l₀.ge l₁.ge
      lN.ge hb
    have h' := isMove_image (hm₀ := le_topNode hB' n₀ ∅) (hm₁ := le_topNode hB' n₁ ∅) t k₀ k₁ kN h₁
    have e := (h.congr e₀ e₁).unique h'
    have := isIso_imageMap q lN
    suffices h : b = cocharacterPoint T κ (∏ᶠ a ∈ heckeInputs B.operation, u (j a)) from h ▸ hb
    rw [← cancel_epi (imageMap q lN.ge), e, ← hi _ subset_rfl, ← Category.assoc]
    refine congrArg (· ≫ _) (ChainPoint.functionsTestHom_comp _ _ _ ?_).symm
    exact (congrArg (g ≫ ·) (imageHom_map q lN.ge)).trans (htm.symm.trans (imageHom_map t kN).symm)
  obtain ⟨f, hf, hfo, hfs⟩ := exists_chainHom_of_cutMoves (A := A) (B := B) (h' := hB) (hp := hp)
    (c₀ := c₀) (hsA₀ := hs₀) (hsB₀ := hσ₀) fun c => by
      obtain ⟨s, hs, h⟩ := hA c
      obtain ⟨σ, hσ, h'⟩ := exists_isMove_cocharacterPoint hH hB hP z hj hz hu hS hc₀ rfl hb c
      exact ⟨s, hs, σ, hσ, _, h, (hi _ c.inputs_subset).symm ▸ h'⟩
  refine ⟨f, hfo, hf, ?_⟩
  have h : (aroundAll c₀ ∅).lift o ≤ (aroundAll c₀ ∅).lift f.operation := by rw [hfo]
  have h₀ : σ₀ = imageSection f h s₀ hs₀ := eq_imageSection f hσ₀ <|
    (hfs c₀ s₀ hs₀ σ₀ hσ₀ 1 (isMove_one _ _) (by
      rw [MonObj.comp_one]
      exact isMove_one _ _)).trans
      (congrArg (· ≫ s₀)
        (ChainPoint.functionsTestHom_congr (hf.symm.trans (imageHom_map f h).symm)))
  have hn : n₀.lift t.operation ≤ n₀.lift (ChainPoint.Hom.comp f q).operation := by
    rw [hto, ← hfo]
    exact le_rfl
  refine chainHom_eq_of_imageSection ((congrArg (· ≫ q.operation) hfo).trans hto.symm)
    ((congrArg (· ≫ q.map) hf).trans htm.symm) hB' (c := topNode hB') rfl hn
    (s := sectionAt k₀ s₀ hs₀) (hs := sectionAt_proj _ _ _) ?_
  rw [imageSection_sectionAt, imageSection_sectionAt, ← e₀]
  refine (imageSection_comp f q (h := h) l₀.ge (k₀.trans hn)).symm.trans ?_
  congr 1
  exact h₀.symm

end MainEquivalence

end
