import Canon.Lemmas.LanglandsTheory.LoopFamilies.Frames
import Canon.Lemmas.LanglandsTheory.UnitLocus.Nodes
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass

/-!
# Points at a rational point are classified by the affine Grassmannian

Two points of the Grassmannian of one point at a rational point, with sections of their second
bundles on the discs, have a map of chains with trivialisations over a map of algebras as soon as
the first goes to the second in the affine Grassmannian.  With the naturality of the class this
says that, where the bundles have sections, the chains with trivialisations are classified by the
affine Grassmannian.

## Main results

* `SatakeTheory.PointFibre.exists_chainHom_of_pointClass_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves InfinityCat
open LanglandsStatement.FactorisationOperation
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A family of nodes, one over each operation with a Hecke output, is its lift along an equality
of operations. -/
theorem lift_eqToHom (N : ∀ (σ : FactorisationOperation.{u + 1}),
      (colour σ).isHecke = true → ChainNode σ)
    {ρ ρ' : FactorisationOperation.{u + 1}} (e : ρ = ρ')
    (h : (colour ρ).isHecke = true) (h' : (colour ρ').isHecke = true) :
    (N ρ' h').lift (eqToHom e) = N ρ h := by
  subst e
  exact ChainNode.lift_id _

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H]

/-- **Chains with trivialisations at a rational point are classified by their classes**, where the
second bundles have sections. -/
theorem exists_chainHom_of_pointClass_eq {A B : RootedGrassmannianPoint k H X 0}
    {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
    (ht : IsUniformizerAt (ratPoint x) t)
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    (hB : ∀ i, B.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x)
    {sA : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (hsA : sA ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
    {sB : Disc B.point.chain (lastNode B) ⟶ (B.point.chain.torsor (lastNode B)).tot}
    (hsB : sB ≫ (B.point.chain.torsor (lastNode B)).proj = 𝟙 _)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hc : (torsorGrassmannian (hopfGroup k H)).map g (pointClass A ht hA) = pointClass B ht hB) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain, f.map = g ∧
      f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧
      ∀ h : firstNode A ≤ (firstNode B).lift f.operation,
        B.frame ≫ (ChainPoint.pushTorsor f h).hom =
          functionsTestHom X (ChainPoint.pushDiscHom f h.1) ≫ A.frame := by
  have e := A.operation_eq.trans B.operation_eq.symm
  let o : A.point.chain.operation ⟶ B.point.chain.operation := eqToHom e
  have hg : CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra) ≫ g =
      CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra) :=
    CommAlgCat.hom_ext (AlgHom.ext fun c => g.hom.commutes c)
  have hp : ∀ i, B.point.chain.points i =
      testHom g ≫ A.point.chain.points (labelMap o i) := fun i => by
    rw [hA, hB, ← Category.assoc, ← PuncturedDiscData.testHom_comp, hg]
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
  let := uniquePoint A hA
  let := uniquePoint B hB
  have hoff : chartOff B ht hB ≫ functionsTestHom X doff =
      puncturedDiscOverMap g ≫ chartOff A ht hA := by
    have h := puncturedChart_naturality (D := A.point.chain.discOn Set.univ)
      (E := B.point.chain.discOn Set.univ) ht rfl (discOn_punctured _) rfl (discOn_punctured _)
      don doff (hdoff.trans hdon.symm)
    rw [hdon] at h
    exact h
  have hcA : (torsorGrassmannian (hopfGroup k H)).map g (pointClass A ht hA) =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k B.point.chain.algebra)
        (chartOff B ht hB ≫ functionsTestHom X doff ≫ bA⁻¹)).toClass := by
    rw [torsorGrassmannian_map_apply, pointClass,
      toClass_eq_ofSection (modification A) sA hsA bA⁻¹ (modification_triv_eq hbA),
      TrivialisedTorsor.pullback_toClass_ofSection, TrivialisedTorsor.pullback_toClass_ofSection,
      ← Category.assoc (puncturedDiscOverMap g), ← hoff, Category.assoc]
  have hcB : pointClass B ht hB =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k B.point.chain.algebra)
        (chartOff B ht hB ≫ bB⁻¹)).toClass := by
    rw [pointClass,
      toClass_eq_ofSection (modification B) sB hsB bB⁻¹ (modification_triv_eq hbB),
      TrivialisedTorsor.pullback_toClass_ofSection]
  obtain ⟨c, hc'⟩ := TrivialisedTorsor.toClass_ofSection_eq_iff.1 ((hcA.symm.trans hc).trans hcB)
  let a : Disc B.point.chain (lastNode B) ⟶ hopfGroup k H := inv (chartOn B ht hB) ≫ c
  have ha : chartOff B ht hB ≫ discMap ((ChainPoint.endNode B.isHecke).around_le_offPoints
      Set.univ) ≫ a = puncturedDiscInclusion k B.point.chain.algebra ≫ c := by
    rw [← Category.assoc, chartOff_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  have hb : functionsTestHom X doff ≫ bA =
      bB * (discMap ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) ≫ a) := by
    rw [← ha, ← MonObj.comp_mul] at hc'
    have h := (cancel_epi (chartOff B ht hB)).1 hc'
    rw [← inv_inj, mul_inv_rev, ← GrpObj.comp_inv, ← h]
    group
  obtain ⟨f, hfm, hfo, hf⟩ := LoopFamilies.exists_chainHom_of_moves hp
    (UnitLocus.startNode_or_endNode_le B) (UnitLocus.offPoints_le_of_le B) e₀ e₁ eN
    (ChainNode.discHom A.point.chain.disjoint e₀.ge ≫ ChainPoint.liftDiscHom o g hp (firstNode B))
    (Category.id_comp _) doff hdoff hbA
    (hb ▸ hbB.act_right a : IsMove (firstNode_le_offNode B)
      ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) B.frame_proj
      (act_proj_eq_id _ hsB a) (functionsTestHom X doff ≫ bA))
  refine ⟨f, hfm, hfo, fun h => (hf h).trans ?_⟩
  exact congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_congr
    ((Category.id_comp _).trans hfm.symm))

end SatakeTheory.PointFibre

end
