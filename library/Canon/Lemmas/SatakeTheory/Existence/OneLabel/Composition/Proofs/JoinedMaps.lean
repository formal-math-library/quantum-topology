import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainCuts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.FaceLoops

/-!
# Maps of chains over the join of steps from moves

Sections of the bundles at the places between steps whose moves from a section off the points
correspond give a map of chains.  Points over the punctured disc whose loops are arcs are points
over the disc.

## Main results

* `SatakeTheory.JoinedChain.exists_hom_of_moves`: the map.
* `SatakeTheory.exists_discMap_eq`: arcs as points over the disc.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.Hecke LanglandsTheory.LoopFamilies
open LanglandsSpectral hiding IsMove
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (joinReading)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory

/-- Initial parts of a finite order are given by places. -/
theorem exists_place {n : ℕ} {s : Set (Fin (n + 1))} (hs : ∀ a b, a < b → b ∈ s → a ∈ s) :
    ∃ i : Fin (n + 2), {b : Fin (n + 1) | b.castSucc < i} = s := by
  by_cases h : ∃ b, b ∉ s
  · obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (n + 1))) {b | b ∉ s} h
    refine ⟨m.castSucc, Set.ext fun b => ?_⟩
    rw [Set.mem_ofPred_eq, Fin.castSucc_lt_castSucc_iff]
    refine ⟨fun hb => by_contra fun h' => hmin b h' hb, fun hb => ?_⟩
    obtain hlt | rfl | hlt := lt_trichotomy b m
    · exact hlt
    · exact absurd hb hm
    · exact absurd (hs _ _ hlt hb) hm
  · push Not at h
    exact ⟨Fin.last _, Set.ext fun b => iff_of_true (Fin.castSucc_lt_last b) (h b)⟩

/-- All places between steps are those nodes. -/
theorem exists_placeNode {n : ℕ} (m : ChainNode (joinedSteps.{w} n)) :
    ∃ i, aroundAll m ∅ = placeNode i := by
  obtain ⟨i, hi⟩ := exists_place (s := m.inputs) fun a b h => m.mem_of_precedes a b
    ⟨0, rfl, rfl, h⟩
  exact ⟨i, ChainNode.ext rfl rfl hi.symm⟩

section Arcs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type}
  (P : ChartedChain.{u, 0, w} X H I)

/-- Loops as points over the punctured disc. -/
theorem injective_pointMap_laurent :
    Function.Injective (pointMap (H := H) P.laurent.toAlgHom) := fun b b' h =>
  (testPointsEquiv P.laurent).injective
    ((pointMap_toAlgHom P.laurent b).symm.trans (h.trans (pointMap_toAlgHom P.laurent b')))

/-- Arcs are the points over the disc. -/
theorem exists_discMap_eq (c : ChainNode P.chain.operation)
    {b : Disc P.chain (topNode P.isHecke) ⟶ hopfGroup k H}
    (hb : pointMap P.laurent.toAlgHom b ∈ (ArcGroup.toLoopGroup k H P.chain.algebra).range) :
    ∃ a : Disc P.chain (aroundAll c ∅) ⟶ hopfGroup k H,
      discMap (le_topNode P.isHecke c ∅) ≫ a = b := by
  obtain ⟨d, hd⟩ := hb
  let a : testScheme (functionsFunctor.obj (wholeDisc P.chain)) ⟶ hopfGroup k H :=
    (testPointsEquiv P.series).symm d
  have ha : pointMap P.series.toAlgHom a = d :=
    (pointMap_toAlgHom P.series a).trans ((testPointsEquiv P.series).apply_symm_apply d)
  have h : P.laurent.toAlgHom.comp (functionsFunctor.map (wholePuncture P.chain)).hom =
      (LaurentSeries.ofPowerSeriesAlgHom k P.chain.algebra).comp P.series.toAlgHom :=
    AlgHom.ext P.laurent_puncture
  have h' : pointMap P.laurent.toAlgHom (testHom (functionsFunctor.map (wholePuncture P.chain)) ≫ a)
      = ArcGroup.toLoopGroup k H P.chain.algebra d := by
    rw [pointMap_comp_testHom, ← ha]
    exact congrArg (fun ψ : _ →ₐ[k] (P.chain.algebra : Type u)⸨X⸩ => pointMap ψ a) h
  exact ⟨a, injective_pointMap_laurent P (h'.trans hd)⟩

end Arcs

section Morphisms

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {h' : (FactorisationOperation.colour B.operation).isHecke = true}
  {o : A.operation ⟶ B.operation} {g : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom g ≫ A.points (FactorisationOperation.labelMap o i)}

open CartesianMonoidalCategory in
/-- **A morphism from corresponding moves to the cuts** from sections where all labels are
punctured, taking these sections to one another. -/
theorem exists_chainHom_of_topMoves
    {tA : Disc A ((topNode h').lift o) ⟶ (A.torsor ((topNode h').lift o)).tot}
    {htA : tA ≫ (A.torsor ((topNode h').lift o)).proj = 𝟙 _}
    {tB : Disc B (topNode h') ⟶ (B.torsor (topNode h')).tot}
    {htB : tB ≫ (B.torsor (topNode h')).proj = 𝟙 _}
    (h : ∀ c, ∃ (sA : Disc A ((aroundAll c ∅).lift o) ⟶ (A.torsor ((aroundAll c ∅).lift o)).tot)
      (hsA : sA ≫ (A.torsor ((aroundAll c ∅).lift o)).proj = 𝟙 _)
      (sB : Disc B (aroundAll c ∅) ⟶ (B.torsor (aroundAll c ∅)).tot)
      (hsB : sB ≫ (B.torsor (aroundAll c ∅)).proj = 𝟙 _)
      (b : Disc A ((topNode h').lift o) ⟶ hopfGroup k H),
      IsMove (le_refl _) (ChainNode.lift_monotone o (le_topNode h' c ∅)) htA hsA b ∧
        IsMove (le_refl _) (le_topNode h' c ∅) htB hsB (topMap h' hp ≫ b)) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ ∃ e : f.operation = o,
      tB ≫ (f.torsor (topNode h')).hom ≫
          (A.restrict (congrArg (ChainNode.lift · (topNode h')) e.symm).le).hom =
        topMap h' hp ≫ tA := by
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section (f := topMap h' hp) tB htB (topMap h' hp ≫ tA)
    (by rw [Category.assoc, htA, Category.comp_id])
  choose sA hsA sB hsB b hA hB using h
  have hm : ∀ c, ∃ m : SchemeTorsor.MapOver (cutMap hp c) (B.torsor (aroundAll c ∅))
      (A.torsor ((aroundAll c ∅).lift o)), sB c ≫ m.hom = cutMap hp c ≫ sA c := fun c =>
    exists_mapOver_of_section (sB c) (hsB c) _
      (by rw [Category.assoc, hsA c, Category.comp_id])
  choose m hm using hm
  obtain ⟨f, ho, hg, htop⟩ := exists_chainHom_of_cuts h' o g hp θ m fun c => by
    have hA' := hA c
    have hB' := hB c
    rw [IsMove, sectionAt_self] at hA' hB'
    have hθ' : sectionAt (le_topNode h' c ∅) (sB c) (hsB c) ≫ θ.hom =
        topMap h' hp ≫ sectionAt (ChainNode.lift_monotone o (le_topNode h' c ∅)) (sA c)
          (hsA c) := by
      rw [← hB', ← hA', Category.assoc, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hθ,
        comp_lift_assoc]
    exact (UnitLocus.restrict_comm_of_sections (le_topNode h' c ∅) (sectionAt_proj _ _ _) (hm c)
      hθ' (sectionAt_restrict _ _ _) (sectionAt_restrict _ _ _)).symm
  exact ⟨f, hg, ho, by rw [htop, hθ]⟩

end Morphisms

section Joined

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}
  {A B : JoinedChain.{u, u + 1} X (hopfGroup k H) n}

/-- The node where all labels are punctured. -/
abbrev joinedTop (n : ℕ) : ChainNode (joinedSteps.{w} n) := topNode rfl

/-- **A map of chains from corresponding moves to the places between steps.** -/
theorem JoinedChain.exists_hom_of_moves
    {d : (joinedTop n).disc A.points ⟶ (joinedTop n).disc B.points}
    (hp : ∀ i, B.points i = testHom d.map ≫ A.points i)
    {tA : Disc A.toChain (joinedTop n) ⟶ (A.toChain.torsor (joinedTop n)).tot}
    {htA : tA ≫ (A.toChain.torsor (joinedTop n)).proj = 𝟙 _}
    {tB : Disc B.toChain (joinedTop n) ⟶ (B.toChain.torsor (joinedTop n)).tot}
    {htB : tB ≫ (B.toChain.torsor (joinedTop n)).proj = 𝟙 _}
    (h : ∀ i, ∃ (sA : Disc A.toChain (placeNode i) ⟶ (A.toChain.torsor (placeNode i)).tot)
      (hsA : sA ≫ (A.toChain.torsor (placeNode i)).proj = 𝟙 _)
      (sB : Disc B.toChain (placeNode i) ⟶ (B.toChain.torsor (placeNode i)).tot)
      (hsB : sB ≫ (B.toChain.torsor (placeNode i)).proj = 𝟙 _)
      (b : Disc A.toChain (joinedTop n) ⟶ hopfGroup k H),
      IsMove (C := A.toChain) (le_refl _) (le_topNode rfl (placeNode i) ∅) htA hsA b ∧
        IsMove (C := B.toChain) (le_refl _) (le_topNode rfl (placeNode i) ∅) htB hsB
          (functionsTestHom X d ≫ b)) :
    ∃ f : A.toPoint ⟶ B.toPoint, ChainPoint.Hom.map f.1 = d.map ∧
      imageSection f.1 (JoinedChain.le_lift f _) tA htA = tB := by
  let o : A.toChain.operation ⟶ B.toChain.operation := 𝟙 (joinedSteps.{u + 1} n)
  have hp' : ∀ i, B.toChain.points i =
      testHom d.map ≫ A.toChain.points (FactorisationOperation.labelMap o i) := fun i =>
    (hp i).trans (congrArg (fun j => testHom d.map ≫ A.points j)
      (Subsingleton.elim (α := Fin 1) _ _))
  have hl (m : ChainNode (joinedSteps.{u + 1} n)) : m ≤ m.lift o := (ChainNode.lift_id m).ge
  have key : ∀ (N : ChainNode (joinedSteps.{u + 1} n)) (hN : N ≤ joinedTop n),
      (∃ i, N = placeNode i) →
      ∃ (sA : Disc A.toChain (N.lift o) ⟶ (A.toChain.torsor (N.lift o)).tot)
        (hsA : sA ≫ (A.toChain.torsor (N.lift o)).proj = 𝟙 _)
        (sB : Disc B.toChain N ⟶ (B.toChain.torsor N).tot)
        (hsB : sB ≫ (B.toChain.torsor N).proj = 𝟙 _)
        (b : Disc A.toChain ((joinedTop n).lift o) ⟶ hopfGroup k H),
        IsMove (C := A.toChain) (le_refl _) (ChainNode.lift_monotone o hN)
            (sectionAt_proj (hl (joinedTop n)) tA htA) hsA b ∧
          IsMove (C := B.toChain) (le_refl _) hN htB hsB
            (topMap (A := A.toChain) (B := B.toChain) rfl hp' ≫ b) := by
    rintro N hN ⟨i, rfl⟩
    obtain ⟨sA, hsA, sB, hsB, b, hA, hB⟩ := h i
    refine ⟨_, sectionAt_proj (C := A.toChain) (hl (placeNode i)) sA hsA, sB, hsB,
      discMap (C := A.toChain) (hl (joinedTop n)) ≫ b, ?_, ?_⟩
    · exact isMove_read hA (hl (joinedTop n)) (sectionAt_trans _ _ _ _) rfl
    · have e : topMap (A := A.toChain) (B := B.toChain) rfl hp' ≫ discMap (C := A.toChain)
          (hl (joinedTop n)) = functionsTestHom X d :=
        ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)
      exact (congrArg (IsMove (C := B.toChain) (le_refl _) hN htB hsB)
        ((congrArg (· ≫ b) e.symm).trans (Category.assoc _ _ _))).mp hB
  obtain ⟨f, hf, ho, hs⟩ := exists_chainHom_of_topMoves (A := A.toChain) (B := B.toChain)
    (h' := rfl) (o := o) (hp := hp') (tA := sectionAt (hl (joinedTop n)) tA htA)
    (htA := sectionAt_proj (hl (joinedTop n)) tA htA) (htB := htB) fun c =>
      key _ (le_topNode rfl c ∅) (exists_placeNode c)
  refine ⟨⟨f, IsHomLift.of_fac' _ _ _ rfl rfl
    (ho.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩, hf, ?_⟩
  refine (eq_imageSection f htB ?_).symm
  have h₁ := congrArg (· ≫ (A.toChain.restrict (hl (joinedTop n))).hom) hs
  refine Eq.trans ?_ (h₁.trans ?_)
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (tB ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((f.torsor (joinedTop n)).hom ≫ ·) (A.toChain.restrict_trans _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (topMap (A := A.toChain) (B := B.toChain) rfl
      hp' ≫ ·) (sectionAt_restrict (C := A.toChain) _ tA htA)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ tA) ?_)
    exact ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans
      (hf.symm.trans (imageHom_map f _).symm))

end Joined

end SatakeTheory
