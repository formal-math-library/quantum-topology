import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.LanglandsTheory.ChainMoves.Position
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Grassmannian.GluedFamily
import Canon.Lemmas.LanglandsTheory.Grassmannian.Roots
import Canon.Lemmas.SatakeTheory.PointFibre.KPoints

/-!
# Every rational point of the affine Grassmannian is one of the fibre at a rational point

Trivial bundles glued off the point by a loop, trivialised by the unit section, are a rational
point of the fibre of the Grassmannian with roots whose point of the affine Grassmannian is the
class of the loop; a torsor on the disc has a section, so every class is that of a loop.  With
`nonempty_iso_iff_pointClass_eq` the isomorphism classes of rational points of the fibre are the
rational points of the affine Grassmannian.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6 and Theorem 1.4.2.

## Main results

* `SatakeTheory.PointFibre.exists_pointClass_eq`: every rational point of the affine Grassmannian
  is that of a rational point of the fibre.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement InfinityCat LanglandsStatement.FactorisationOperation
open LanglandsTheory (exists_torsor_section)
open LanglandsTheory.ChainMoves (Disc IsMove existsUnique_isMove)
open LanglandsTheory.Grassmannian (gluedChain familyTuple startAround endAround offLabel)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.FinitePresentation k H]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Every rational point of the affine Grassmannian is the class of a loop. -/
theorem exists_loopTorsorClass_eq
    (c : (torsorGrassmannian (hopfGroup k H)).obj (CommAlgCat.of k k)) :
    ∃ g : LoopGroup k H k, loopTorsorClass k H (CommAlgCat.of k k) g = c := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨s, hs⟩ := exists_torsor_section (H := H) (AlgEquiv.refl : k⟦X⟧ ≃ₐ[k] k⟦X⟧) a.torsor
  let j := puncturedDiscInclusion k (CommAlgCat.of k k)
  let d := a.torsor.isPullback.lift a.triv (j ≫ s)
    (a.triv_proj.trans (((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) hs).trans (Category.comp_id _))).symm))
  let b : puncturedDiscOver k (CommAlgCat.of k k) ⟶ hopfGroup k H := d ≫ snd _ _
  have hb : lift (j ≫ s) b ≫ a.torsor.act = a.triv := by
    rw [show lift (j ≫ s) b = d from CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (a.torsor.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)]
    exact a.torsor.isPullback.lift_fst _ _ _
  let g : LoopGroup k H k := HopfAlgebra.Points.ofAlgHom k H (algHomEquivSpec.symm b)
  refine ⟨g⁻¹, ?_⟩
  rw [toClass_eq_ofSection a s hs b hb, loopTorsorClass, inv_inv]
  exact congrArg (fun z => (TrivialisedTorsor.ofSection _ z).toClass)
    (algHomEquivSpec.apply_symm_apply b)

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
  (ht : IsUniformizerAt (ratPoint x) t)

include ht in
/-- A chain of one step at `x` over a copy of the field, with sections at the start and at the
end, is a point of the fibre with the class of the move between them. -/
theorem exists_fibrePoint_of_move (hH : HopfAlgebra.IsReductive k H)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hC : C.operation = identity (FactorisationColour.whole 0 true))
    (hCh : (colour C.operation).isHecke = true) [IsLocalRing C.algebra]
    (e : C.algebra ≅ CommAlgCat.of k k)
    (hx : ∀ i, C.points i = testHom (CommAlgCat.ofHom (Algebra.ofId k C.algebra)) ≫ x)
    [U : Unique {q // q ∈ (C.discOn Set.univ).points}]
    (hU : pointTuple (C.discOn Set.univ) default =
      constantPoint (ratPoint x) C.algebra)
    (hP : (C.discOn Set.univ).punctured = ∅)
    {h₀ : (ChainPoint.startNode hCh).around Set.univ ≤ (ChainPoint.endNode hCh).offPoints Set.univ}
    {F : Disc C ((ChainPoint.startNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.startNode hCh).around Set.univ)).tot}
    {hF : F ≫ (C.torsor _).proj = 𝟙 _}
    {s : Disc C ((ChainPoint.endNode hCh).around Set.univ) ⟶
      (C.torsor ((ChainPoint.endNode hCh).around Set.univ)).tot}
    {hs : s ≫ (C.torsor _).proj = 𝟙 _}
    {b : Disc C ((ChainPoint.endNode hCh).offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove h₀ ((ChainPoint.endNode hCh).around_le_offPoints Set.univ) hF hs b) :
    ∃ (a : (grassmannianGerbeAt (H := H) x).obj)
      (e' : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k),
      (torsorGrassmannian (hopfGroup k H)).map e'.hom (pointClass a.obj.obj ht a.property) =
        (torsorGrassmannian (hopfGroup k H)).map e.hom (loopTorsorClass k H C.algebra
          (LanglandsTheory.ChainMoves.pointMap
            (puncturedFunctionsEquiv (D := C.discOn Set.univ) ht hU hP).toAlgHom b)) := by
  obtain ⟨R, rfl⟩ := LanglandsTheory.Grassmannian.exists_rootedChainPoint hH C hC
  let A : RootedGrassmannianPoint k H X 0 := ⟨R, hC, F, hF⟩
  refine ⟨⟨⟨A, LanglandsTheory.Grassmannian.hasBaseChanges_point hH A⟩, hx⟩, e, ?_⟩
  obtain rfl : U = uniquePoint (A := A) hx := Subsingleton.elim _ _
  exact congrArg ((torsorGrassmannian (hopfGroup k H)).map e.hom)
    (pointClass_eq_loopTorsorClass (A := A) ht hx hb)

include ht in
/-- **Every rational point of the affine Grassmannian is that of a rational point of the fibre**
at a rational point, for a connected reductive group. -/
theorem exists_pointClass_eq (hH : HopfAlgebra.IsReductive k H)
    (c : (torsorGrassmannian (hopfGroup k H)).obj (CommAlgCat.of k k)) :
    ∃ (a : (grassmannianGerbeAt (H := H) x).obj)
      (e : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k),
      (torsorGrassmannian (hopfGroup k H)).map e.hom (pointClass a.obj.obj ht a.property) = c := by
  obtain ⟨g, rfl⟩ := exists_loopTorsorClass_eq c
  let y := constantPoint (ratPoint x) (CommAlgCat.of k k)
  let D := LanglandsTheory.Grassmannian.pointDisc k y
  let : Unique {q // q ∈ D.points} :=
    { default := ⟨y, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩⟩
      uniq := fun ⟨q, hq⟩ => Subtype.ext (by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        rfl) }
  have hP : D.punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ hq =>
      let ⟨_, hi, _⟩ := (ChainNode.mem_pointsAt _).1 hq
      hi.elim
  let ψ := puncturedFunctionsEquiv (D := D) ht rfl hP
  let b : testScheme (PuncturedDiscData.functionsFunctor.obj (offLabel.disc (familyTuple y))) ⟶
      hopfGroup k H := (LanglandsTheory.testPointsEquiv (H := H) ψ).symm g
  have : IsLocalRing (gluedChain (H := H) (x := y) b).algebra := inferInstanceAs (IsLocalRing k)
  obtain ⟨a, e, he⟩ := exists_fibrePoint_of_move ht hH (gluedChain (H := H) (x := y) b) rfl rfl
    (Iso.refl _) (fun _ => (testHom_ofId_comp _ x).symm) (U := ‹Unique {q // q ∈ D.points}›) rfl hP
    (LanglandsTheory.Grassmannian.isMove_gluedChain b)
  refine ⟨a, e, he.trans ((ConcreteCategory.congr_hom
    ((torsorGrassmannian (hopfGroup k H)).map_id (CommAlgCat.of k k)) _).trans ?_)⟩
  exact congrArg (loopTorsorClass k H (CommAlgCat.of k k))
    ((LanglandsTheory.ChainMoves.pointMap_toAlgHom ψ b).trans (MulEquiv.apply_symm_apply _ g))

end SatakeTheory.PointFibre

end
