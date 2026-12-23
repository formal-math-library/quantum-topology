import Canon.Lemmas.LanglandsTheory.LoopFamilies.Frames
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SamePosition

/-!
# Points of one position for a commutative group

For a commutative group a morphism of chains between two points of the Grassmannian may be changed
by the translation with an arc so that it keeps the trivialisations.  So two points of one position
are isomorphic.

## Main results

* `SatakeTheory.Tori.exists_hom_of_hasPositionShape`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands InfinityCat LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves
open LanglandsStatement.FactorisationOperation (labelMap)
open scoped MonObj

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Two sections of a torsor differ by a point of the group. -/
theorem exists_act_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor G Y) {s t : Y ⟶ Q.tot}
    (hs : s ≫ Q.proj = 𝟙 _) (ht : t ≫ Q.proj = 𝟙 _) : ∃ g : Y ⟶ G, lift s g ≫ Q.act = t := by
  let d := Q.isPullback.lift t s (ht.trans hs.symm)
  refine ⟨d ≫ snd _ _, ?_⟩
  rw [show lift s (d ≫ snd _ _) = d from CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans (Q.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)]
  exact Q.isPullback.lift_fst _ _ _

variable [IsCommMonObj (hopfGroup k H)] {A B : RootedGrassmannianPoint k H X 0}

/-- **For a commutative group a morphism of chains can be made to keep the trivialisations.** -/
theorem exists_framed_chainHom (f : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    {s : Disc A.point.chain ((ChainPoint.endNode A.isHecke).around Set.univ) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
    (hs : s ≫ (A.point.chain.torsor _).proj = 𝟙 _) :
    ∃ φ : ChainPoint.Hom A.point.chain B.point.chain,
      φ.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧ φ.map = f.map ∧
      B.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift A.isHecke B.isHecke A.not_precedes φ.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame := by
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom
    (A.operation_eq.trans B.operation_eq.symm) ho A.isHecke B.isHecke
  let d₀ := UnitLocus.nodeDiscHom f e₀.ge
  let d := UnitLocus.nodeDiscHom f e₂.ge
  let T := ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
    (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation)
  have h₀ := A.startNode_le_offNode
  have h₁ := (ChainPoint.endNode A.isHecke).around_le_offPoints
    (Set.univ : Set (FactorisationOperation.Label A.point.chain.operation))
  have h₀' := B.startNode_le_offNode
  have h₁' := (ChainPoint.endNode B.isHecke).around_le_offPoints
    (Set.univ : Set (FactorisationOperation.Label B.point.chain.operation))
  obtain ⟨b, hb, -⟩ := existsUnique_isMove h₀ h₁ A.frame_proj hs
  let r := T.isPullback.lift (functionsTestHom X d₀ ≫ A.frame) (𝟙 _) (by
    rw [Category.assoc, A.frame_proj, Category.comp_id, Category.id_comp]
    exact ChainPoint.functionsTestHom_congr rfl)
  have hr : r ≫ (B.point.chain.torsor _).proj = 𝟙 _ := T.isPullback.lift_snd _ _ _
  obtain ⟨t, ht, hm⟩ := LoopFamilies.exists_isMove_push f e₀ e₁ e₂ d₀ (Category.id_comp f.map) d
    (Category.id_comp f.map) (hsB := hr) (h₀ := h₀') (h₁ := h₁') e₀.ge
    (T.isPullback.lift_fst _ _ _) hb
  obtain ⟨g, hg⟩ := exists_act_eq _ hr B.frame_proj
  have hm' := (hm.act_left g).act_right g
  rw [discMap_start, show discMap h₁' = functionsTestHom X B.offHom from rfl,
    inv_mul_cancel_comm] at hm'
  obtain ⟨φ, hφ, hφo, hframe⟩ := LoopFamilies.exists_chainHom_of_moves f.points_eq
    (UnitLocus.startNode_or_endNode_le B) (UnitLocus.offPoints_le_of_le B) e₀ e₁ e₂
    d₀ (Category.id_comp f.map) d (Category.id_comp f.map) hb (isMove_of_eq hg hm' B.frame_proj)
  exact ⟨φ, hφo.trans ho, hφ, (hframe _).trans (congrArg (· ≫ A.frame)
    (ChainPoint.functionsTestHom_congr ((Category.id_comp f.map).trans hφ.symm)))⟩

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **For a commutative group points of one position are isomorphic**, over any map of local
algebras with square units that takes the label point to the label point. -/
theorem exists_hom_of_hasPositionShape (hH : HopfAlgebra.IsReductive k H)
    {A B : RootedGrassmannianPoint k H X 0} [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : HasPositionShape A P l) (hB : HasPositionShape B P l) :
    ∃ f : A ⟶ B, f.hom.chain.map = g := by
  obtain ⟨f, ho, hg⟩ := exists_chainHom_of_hasPositionShape P l g hp hA hB
  obtain ⟨s, hs, -⟩ := hA
  obtain ⟨φ, hφo, hφ, hframe⟩ := exists_framed_chainHom f ho hs
  obtain ⟨m, rfl⟩ := exists_rootedHom_of_chainHom φ hsq fun h => exists_runPushMap hH φ h
  exact ⟨⟨m, hφo, hframe⟩, hφ.trans hg⟩

end SatakeTheory.Tori

end
