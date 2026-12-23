import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedBundles
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.DegreeZero
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.ConnectionOfTransport
import Canon.Lemmas.MainEquivalence.CurveClasses.Degrees
import Canon.Lemmas.MainEquivalence.DeepBundles.RationalReductions
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalDegrees
import Canon.Lemmas.MainEquivalence.Reducible.CharacterDegree
import Canon.MainEquivalence.LocalSystemType

/-!
# Types of local systems and characters of the group

A character of a group gives a line with a connection on each local system. The degree of this line
is zero, so the type of a local system is zero on the characters of the group. For a torus the type
is zero.

## Main results

* `SatakeTheory.MainEquivalence.IsDegree.hasBorelDegree`: degrees of a bundle on a curve are those of
  its reductions to a Borel subgroup.
* `SatakeTheory.MainEquivalence.HasType.apply_eq_zero`: characters of the group.
* `SatakeTheory.MainEquivalence.HasType.eq_zero`: tori.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
  LanglandsSpectral LanglandsStatement MonoidalCategory Opposite SatakeTheory.Tori TensorProduct
open _root_.MainEquivalence (HasBorelDegree groupLikeHom groupLikeHom_single
  hasFibreDegree_of_mapOver nonempty_characterLine_iso_of_coact)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace SatakeTheory.MainEquivalence

section Degree

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : BorelTorus k H Λ} {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))} {d : Λ →+ ℤ}

/-- **A degree of a bundle** is that of a reduction to a Borel subgroup. -/
theorem IsDegree.hasBorelDegree (hH : IsReductive k H) (hD : IsCellDatumOf P D b)
    (h : IsDegree b T d) : HasBorelDegree P ⟨.of k k, T⟩ d := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨s, β, hβ, hs⟩ := (isDegree_iff (restriction C ⟨_, T⟩)).1 h
  exact CellDatum.hasBorelDegree_of_degreePart hH hD.torus_eq hD.positiveRoots_eq
    (isFunctionField_ofOverlap C) hH (φ := .id k H) (fun _ ↦ rfl) (Ideal.map_id _).ge
    ⟨_, _, rfl, ⟨s, β, β.point, hβ, fun x ↦ ⟨rfl, hs x⟩⟩, ⟨.id _⟩⟩

end Degree

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {g : GroupLike k Hd}

variable (A g) in
/-- The line of a character on a local system has degree zero. -/
theorem hasFibreDegree_characterTorsor : HasFibreDegree
    (characterTorsor (groupLikeHom g) A.toBunPoint.torsor).characterLine 0 := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨c, -⟩ := exists_inducedConnection (π := groupLikeHom g) (Q := A.toBunPoint.torsor)
    (P := characterTorsor (groupLikeHom g) A.toBunPoint.torsor)
    ⟨toInducedAlong _ _, toInducedAlong_proj _ _, act_toInducedAlong _ _⟩ A.connection
  obtain ⟨C, -⟩ := SchemeTorsor.exists_isTransportConnection_transport c
  exact hasFibreDegree_zero_of_connection (SchemeTorsor.isInvertible_characterLine _) C

variable [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k Hd (Module.Dual ℤ Λ)}
  {J : Type u} {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
  (hGd : IsReductive k Hd) (hC : IsCellDatumOf P C b) {x : Λ} (hx : HasType b A x)

include hGd hC hx

/-- **The type of a local system** is zero on the characters of the group. -/
theorem HasType.apply_eq_zero {l : Module.Dual ℤ Λ}
    (hl : P.torus g = AddMonoidAlgebra.single l 1) : l x = 0 := by
  obtain ⟨T, m, hT⟩ := hx
  let W := (FDComod.character k (1 : ℤ)).restrict (groupLikeHom g).toCoalgHom
  have hW₁ : Module.finrank k W = 1 := Module.finrank_self k
  have hW (w : W) : W.coact w = w ⊗ₜ[k] (g : Hd) :=
    congrArg (w ⊗ₜ[k] ·) ((groupLikeHom_single g 1).trans (congrArg _ (zpow_one g)))
  obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact A.toBunPoint.torsor hW₁ hW
  obtain ⟨j⟩ := nonempty_characterLine_iso_of_coact T hW₁ hW
  exact HasFibreDegree.eq (SchemeTorsor.isInvertible_characterLine _) (IsLocalRing.closedPoint k)
    (((hT.hasBorelDegree hGd hC).hasFibreDegree hGd hW₁ hW hl).of_iso j.symm)
    ((hasFibreDegree_of_mapOver m.torsor
      ((hasFibreDegree_characterTorsor A g).of_iso i)).of_iso j.symm)

/-- **Local systems of a torus** have type zero. -/
theorem HasType.eq_zero (hP : Function.Injective P.torus) : x = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun l ↦ ?_
  let e := BialgEquiv.ofBijective P.torus ⟨hP, P.torus_surjective⟩
  have hg : IsGroupLikeElem k (e.symm (AddMonoidAlgebra.single l 1)) :=
    (AddMonoidAlgebra.isGroupLikeElem_single_one l).map e.symm
  exact hx.apply_eq_zero hGd hC (g := ⟨_, hg⟩) (e.apply_symm_apply _)

end SatakeTheory.MainEquivalence

end
