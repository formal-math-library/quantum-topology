import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass
import Canon.Lemmas.SatakeTheory.PointFibre.Classification

/-!
# Points over an open of the curve are classified by their labels and classes

Two points of the Grassmannian of one point over an affine open with a coordinate, with sections of
their second bundles on the discs, have a map of chains with trivialisations over a map of algebras
as soon as their points on the curve and in the affine Grassmannian correspond, and only one.

## Main definitions and results

* `SatakeTheory.OpenWindow.IsFramed`: maps of chains with trivialisations.
* `SatakeTheory.OpenWindow.existsUnique_isFramed`: they are maps of labels and classes.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves InfinityCat
open LanglandsStatement.FactorisationOperation SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : RootedGrassmannianPoint k H X 0}

variable (A B) in
/-- A map of chains over the identity of the operation that keeps the trivialisations. -/
structure IsFramed (f : ChainPoint.Hom A.point.chain B.point.chain) : Prop where
  operation_eq : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)
  frame_eq (h : firstNode A ≤ (firstNode B).lift f.operation) :
    B.frame ≫ (ChainPoint.pushTorsor f h).hom =
      functionsTestHom X (ChainPoint.pushDiscHom f h.1) ≫ A.frame

/-- **A map of chains that keeps the trivialisations is fixed by its map of algebras.** -/
theorem IsFramed.eq_of_map {f f' : ChainPoint.Hom A.point.chain B.point.chain}
    (hf : IsFramed A B f) (hf' : IsFramed A B f') (h : f.map = f'.map) : f = f' := by
  have e := A.operation_eq.trans B.operation_eq.symm
  have e₀ : (firstNode B).lift (eqToHom e) = firstNode A :=
    lift_eqToHom (fun _ h => (ChainPoint.startNode h).around Set.univ) e A.isHecke B.isHecke
  have key {g : ChainPoint.Hom A.point.chain B.point.chain} (hg : IsFramed A B g)
      (hn : firstNode A ≤ (firstNode B).lift g.operation) :
      LoopFamilies.imageSection g hn A.frame A.frame_proj = B.frame := by
    refine (LoopFamilies.eq_imageSection g (n := firstNode A) (m := firstNode B) (h := hn)
      (s := A.frame) (hs := A.frame_proj) B.frame_proj ?_).symm
    refine (hg.frame_eq hn).trans ?_
    have h' : functionsTestHom X (ChainPoint.pushDiscHom g hn.1) = LoopFamilies.imageMap g hn :=
      ChainPoint.functionsTestHom_congr (LoopFamilies.imageHom_map g hn).symm
    exact congrArg (· ≫ A.frame) h'
  have hn : (firstNode B).lift f'.operation = firstNode A := by rw [hf'.operation_eq, e₀]
  have hn' : firstNode A ≤ (firstNode B).lift f.operation := by rw [hf.operation_eq, e₀]
  exact LoopFamilies.chainHom_eq_of_imageSection (hf.operation_eq.trans hf'.operation_eq.symm) h
    B.isHecke (c := ChainPoint.startNode B.isHecke) hn hn'
    ((key hf hn').trans (key hf' hn.ge).symm)

omit [IsAlgClosed k] in
/-- Maps of points keep the trivialisations. -/
theorem isFramed_chain (φ : A ⟶ B) : IsFramed A B φ.hom.chain :=
  ⟨φ.operation_eq, fun _ => φ.frame_eq⟩

variable [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hA : IsLabelIn V A) (hB : IsLabelIn V B)

/-- **Chains with trivialisations over an open are classified by their labels and classes**, where
the second bundles have sections. -/
theorem existsUnique_isFramed
    {sA : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (hsA : sA ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
    {sB : Disc B.point.chain (lastNode B) ⟶ (B.point.chain.torsor (lastNode B)).tot}
    (hsB : sB ≫ (B.point.chain.torsor (lastNode B)).proj = 𝟙 _)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hc : (torsorGrassmannian (hopfGroup k H)).map g (openClass hV hs hA) = openClass hV hs hB) :
    ∃! f, IsFramed A B f ∧ f.map = g := by
  have e := A.operation_eq.trans B.operation_eq.symm
  let o : A.point.chain.operation ⟶ B.point.chain.operation := eqToHom e
  have e₀ : (firstNode B).lift o = firstNode A :=
    lift_eqToHom (fun _ h => (ChainPoint.startNode h).around Set.univ) e A.isHecke B.isHecke
  have e₁ : (lastNode B).lift o = lastNode A :=
    lift_eqToHom (fun _ h => (ChainPoint.endNode h).around Set.univ) e A.isHecke B.isHecke
  have eN : (offNode B).lift o = offNode A :=
    lift_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) e A.isHecke B.isHecke
  let don : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ :=
    ChainNode.discHom A.point.chain.disjoint e₁.ge ≫ ChainPoint.liftDiscHom o g hp (lastNode B)
  let doff : (offNode A).disc A.point.chain.points ⟶ (offNode B).disc B.point.chain.points :=
    ChainNode.discHom A.point.chain.disjoint eN.ge ≫ ChainPoint.liftDiscHom o g hp (offNode B)
  have hdon : don.map = g := Category.id_comp _
  have hdoff : doff.map = g := Category.id_comp _
  obtain ⟨bA, hbA, -⟩ := existsUnique_isMove (firstNode_le_offNode A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hsA
  obtain ⟨bB, hbB, -⟩ := existsUnique_isMove (firstNode_le_offNode B)
    ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) B.frame_proj hsB
  -- both classes as sections of the trivial torsor over `B`
  have hoff : openOff hV hs hB ≫ functionsTestHom X doff =
      puncturedDiscOverMap g ≫ openOff hV hs hA := by
    have h := openOff_naturality hV hs hA hB don doff (hdoff.trans hdon.symm)
    rwa [hdon] at h
  have hcA : (torsorGrassmannian (hopfGroup k H)).map g (openClass hV hs hA) =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k B.point.chain.algebra)
        (openOff hV hs hB ≫ functionsTestHom X doff ≫ bA⁻¹)).toClass := by
    rw [torsorGrassmannian_map_apply, openClass,
      toClass_eq_ofSection (modification A) sA hsA bA⁻¹ (modification_triv_eq hbA),
      TrivialisedTorsor.pullback_toClass_ofSection, TrivialisedTorsor.pullback_toClass_ofSection,
      ← Category.assoc (puncturedDiscOverMap g), ← hoff, Category.assoc]
  have hcB : openClass hV hs hB =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k B.point.chain.algebra)
        (openOff hV hs hB ≫ bB⁻¹)).toClass := by
    rw [openClass, toClass_eq_ofSection (modification B) sB hsB bB⁻¹ (modification_triv_eq hbB),
      TrivialisedTorsor.pullback_toClass_ofSection]
  obtain ⟨c, hc'⟩ :=
    TrivialisedTorsor.toClass_ofSection_eq_iff.1 ((hcA.symm.trans hc).trans hcB)
  let a : Disc B.point.chain (lastNode B) ⟶ hopfGroup k H := inv (openOn hV hs hB) ≫ c
  have ha : openOff hV hs hB ≫ discMap ((ChainPoint.endNode B.isHecke).around_le_offPoints
      Set.univ) ≫ a = puncturedDiscInclusion k B.point.chain.algebra ≫ c := by
    rw [← Category.assoc, openOff_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  have hb : functionsTestHom X doff ≫ bA =
      bB * (discMap ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) ≫ a) := by
    rw [← ha, ← MonObj.comp_mul] at hc'
    have h := (cancel_epi (openOff hV hs hB)).1 hc'
    rw [← inv_inj, mul_inv_rev, ← GrpObj.comp_inv, ← h]
    group
  obtain ⟨f, hfm, hfo, hf⟩ := LoopFamilies.exists_chainHom_of_moves hp
    (UnitLocus.startNode_or_endNode_le B) (UnitLocus.offPoints_le_of_le B) e₀ e₁ eN
    (ChainNode.discHom A.point.chain.disjoint e₀.ge ≫
      ChainPoint.liftDiscHom o g hp (firstNode B))
    (Category.id_comp _) doff hdoff hbA
    (hb ▸ hbB.act_right a : IsMove (firstNode_le_offNode B)
      ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) B.frame_proj
      (act_proj_eq_id _ hsB a) (functionsTestHom X doff ≫ bA))
  refine ⟨f, ⟨⟨hfo, fun h => (hf h).trans ?_⟩, hfm⟩,
    fun f' hf' => hf'.1.eq_of_map ⟨hfo, fun h => (hf h).trans ?_⟩ (hf'.2.trans hfm.symm)⟩
  all_goals exact congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_congr
    ((Category.id_comp _).trans hfm.symm))

end SatakeTheory.OpenWindow

end
