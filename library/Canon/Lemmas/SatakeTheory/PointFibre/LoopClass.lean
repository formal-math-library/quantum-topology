import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# The point of the affine Grassmannian is the class of the move

When the second bundle of a point of the Grassmannian at a rational point has a section on the
disc, the point of the affine Grassmannian is the class of the loop of the move from the
trivialisation to that section, over any algebra.

## Main results

* `SatakeTheory.PointFibre.pointClass_eq_loopTorsorClass`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.PointFibre

/-- A trivialised torsor with a section on the base is the trivial one with the point that moves
the section to the trivialisation. -/
theorem toClass_eq_ofSection {B : Scheme.{u}} {G U Y : Over B} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {j : U ⟶ Y} (a : TrivialisedTorsor G j)
    (s : Y ⟶ a.torsor.tot) (hs : s ≫ a.torsor.proj = 𝟙 Y) (c : U ⟶ G)
    (ht : lift (j ≫ s) c ≫ a.torsor.act = a.triv) :
    a.toClass = (TrivialisedTorsor.ofSection j c).toClass := by
  let q : Y ⊗ G ⟶ a.torsor.tot := lift (fst Y G ≫ s) (snd Y G) ≫ a.torsor.act
  have hq : IsPullback q (fst Y G) a.torsor.proj (𝟙 Y) :=
    hs ▸ (isPullback_map_fst s G).paste_horiz a.torsor.isPullback
  rw [← a.toClass.pullback_id (by simp)]
  refine (TrivialisedTorsor.toClass_eq_pullback (a := a)
    (b := TrivialisedTorsor.ofSection j c) (by simp) q hq ?_ ?_).symm
  · have h : lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ q =
        lift (fst (Y ⊗ G) G ≫ q) (snd (Y ⊗ G) G) ≫ a.torsor.act := by
      simp only [q, comp_lift_assoc, lift_fst_assoc, lift_snd]
      rw [a.torsor.action.act_mul]
      simp
    exact h
  · have h : lift j c ≫ q = 𝟙 U ≫ a.triv := by
      simp only [q, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp]
      exact ht
    exact h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The loop of a point over functions identified with Laurent series, as a map of schemes. -/
theorem loopSection_pointMap {R A : CommAlgCat.{u} k}
    (ψ : (A : Type u) →ₐ[k] (R : Type u)⸨X⸩) (c : testScheme A ⟶ hopfGroup k H) :
    loopSection k H R (ChainMoves.pointMap ψ c) = algHomEquivSpec ψ ≫ c := by
  obtain ⟨c, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := H) (T := A)).surjective c
  refine Eq.trans (congrArg algHomEquivSpec ?_) (algHomEquivSpec_comp ψ c.ofConv)
  show (WithConv.toConv (ψ.comp ((Spec.mapMulEquiv (R := k) (S := H) (T := A)).symm
    (Spec.mapMulEquiv (R := k) (S := H) (T := A) c)).ofConv)).ofConv = ψ.comp c.ofConv
  rw [MulEquiv.symm_apply_apply]

variable [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- The trivialisation moved off the point is the section moved back by the move. -/
theorem modification_triv_eq [IsProper X.hom] {A : RootedGrassmannianPoint k H X 0}
    {s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    {hs : s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _}
    {b : Disc A.point.chain (offNode A) ⟶ hopfGroup k H}
    (h : IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b) :
    lift (discMap ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫ s) b⁻¹ ≫
        (A.point.chain.torsor (lastNode A)).act = (modification A).triv := by
  have h' : lift (sectionAt ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) s hs)
      b⁻¹ ≫ (A.point.chain.torsor (offNode A)).act = offFrame A := h.symm
  show _ = offFrame A ≫ _
  rw [← h', Category.assoc, SchemeTorsor.MapOver.act_hom, comp_lift_assoc, lift_snd,
    lift_fst_assoc, sectionAt_restrict]

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H]

/-- **The point of the affine Grassmannian is the class of the loop of the move** from the
trivialisation to a section of the second bundle. -/
theorem pointClass_eq_loopTorsorClass {A : RootedGrassmannianPoint k H X 0}
    {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
    (ht : IsUniformizerAt (ratPoint x) t)
    (hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
    {s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    {hs : s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _}
    {b : Disc A.point.chain (offNode A) ⟶ hopfGroup k H}
    (h : IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj hs b) :
    pointClass A ht hA = loopTorsorClass k H A.point.chain.algebra
      (ChainMoves.pointMap (@puncturedFunctionsEquiv _ _ _ _ _ (A.point.chain.discOn Set.univ)
        (uniquePoint A hA) _ _ ht rfl (discOn_punctured _)).toAlgHom b) := by
  let := uniquePoint A hA
  let ψ := puncturedFunctionsEquiv (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)
  have hloop : loopSection k H A.point.chain.algebra (ChainMoves.pointMap ψ.toAlgHom b)⁻¹ =
      chartOff A ht hA ≫ b⁻¹ := by
    rw [← map_inv]
    exact loopSection_pointMap _ _
  rw [pointClass, toClass_eq_ofSection (modification A) s hs b⁻¹ (modification_triv_eq h),
    TrivialisedTorsor.pullback_toClass_ofSection, loopTorsorClass]
  exact congrArg (fun c => (TrivialisedTorsor.ofSection _ c).toClass) hloop.symm

end SatakeTheory.PointFibre

end
