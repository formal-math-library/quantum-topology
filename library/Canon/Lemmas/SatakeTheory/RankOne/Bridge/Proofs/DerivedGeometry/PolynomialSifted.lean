import Canon.Bridge.Proofs.InfinityCat.EquivalenceExtension.SliceTransport
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductDiagrams
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.PolynomialSums

/-!
# The polynomial algebras over an animated algebra form a sifted diagram

In the nerve of the polynomial algebras two objects have their sum as colimit, and the Yoneda
functor to animated algebras takes these sums to colimits, so the polynomial algebras over an
animated algebra have colimits of two objects as well.  They are not empty, as the space of an
animated algebra at `k[]` is contractible, so they are sifted.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.15 (proof).

## Main results

* `DerivedGeometry.isSifted_comma_polynomial`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet InfinityCat
open InfinityCat.DiscreteDiagram (sset discreteNerveIso)
open InfinityCat.FunctorNerve (smallNerve)
open InfinityCat.KanExtensions (commaProj)
open CategoryTheory.CartesianMonoidalCategory (fst snd lift toUnit)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The sum of two polynomial algebras is their coproduct. -/
theorem existsUnique_sum_desc (a b c : PolynomialAlgebraCat k) (f : a ⟶ c) (g : b ⟶ c) :
    ∃! h : a.sum b ⟶ c, a.inl b ≫ h = f ∧ a.inr b ≫ h = g := by
  obtain ⟨h, hh⟩ := (bijective_restrict c.Ring a b).2 (f, g)
  exact ⟨h, ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩, fun h' ⟨hf, hg⟩ =>
    (bijective_restrict c.Ring a b).1 ((Prod.ext hf hg).trans hh.symm)⟩

/-- Two polynomial algebras have their sum as colimit in the nerve. -/
theorem exists_isColimitCocone_sum (d : sset (ULift.{u + 1} Bool) ⟶
    smallNerve.{u} (PolynomialAlgebraCat k)) :
    ∃ (a b : PolynomialAlgebraCat k)
      (h : sset (ULift.{u + 1} Bool) ⊗ Δ[1] ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
      (h₁ : ι₁ ≫ h = SSet.const (nerveEquiv.symm (AsSmall.up.obj (a.sum b)))),
      ι₀ ≫ h = d ∧ InfinityCat.IsColimitCocone h (nerveEquiv.symm (AsSmall.up.obj (a.sum b))) ∧
        (MapEdge.component h rfl h₁ ⟨false⟩).edge = (nerve.edgeMk (AsSmall.up.map (a.inl b))).edge ∧
        (MapEdge.component h rfl h₁ ⟨true⟩).edge =
          (nerve.edgeMk (AsSmall.up.map (a.inr b))).edge := by
  let v (t : Bool) : PolynomialAlgebraCat k :=
    AsSmall.down.obj (nerveEquiv (d.app (op ⦋0⦌) ⟨t⟩))
  let P : Discrete (ULift.{u + 1} Bool) ⥤ AsSmall.{u + 1} (PolynomialAlgebraCat k) :=
    Discrete.functor fun t => AsSmall.up.obj (v t.down)
  let leg : ∀ t : ULift.{u + 1} Bool,
      P.obj ⟨t⟩ ⟶ AsSmall.up.obj ((v false).sum (v true)) := fun t =>
    match t with
    | ⟨false⟩ => AsSmall.up.map ((v false).inl (v true))
    | ⟨true⟩ => AsSmall.up.map ((v false).inr (v true))
  let c : Cocone P := ⟨_, Discrete.natTrans fun j => leg j.as⟩
  have hc : IsColimit c := IsColimit.ofExistsUnique fun s => by
    obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := existsUnique_sum_desc (v false) (v true) (AsSmall.down.obj s.pt)
      (AsSmall.down.map (s.ι.app ⟨⟨false⟩⟩)) (AsSmall.down.map (s.ι.app ⟨⟨true⟩⟩))
    refine ⟨AsSmall.up.map h, ?_, fun g hg => ?_⟩
    · rintro ⟨⟨_ | _⟩⟩
      · exact ULift.ext _ _ h₁
      · exact ULift.ext _ _ h₂
    · exact ULift.ext _ _ (hu g.down ⟨congrArg ULift.down (hg ⟨⟨false⟩⟩),
        congrArg ULift.down (hg ⟨⟨true⟩⟩)⟩)
  let h := (discreteNerveIso (ULift.{u + 1} Bool)).hom ▷ Δ[1] ≫ nerveCocone c
  have h₁ : ι₁ ≫ h = SSet.const (nerveEquiv.symm c.pt) := by
    rw [ι₁_comp_assoc, ι₁_nerveCocone]
    exact comp_const _ _
  refine ⟨v false, v true, h, h₁, ?_, (isColimitCocone_whiskerRight_iff _ _ _
    (ι₁_nerveCocone c)).2 ((isColimitCocone_nerveCocone_iff c).2 ⟨hc⟩), ?_, ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveCocone]
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_)
    refine Eq.trans ?_ (NatTrans.naturality_apply d (n.unop.const ⦋0⦌ 0).op t).symm
    refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
    · rfl
    · refine heq_of_eq ((P.map_id _).trans (Eq.symm ?_))
      exact (congrArg
        (d.app (op ⦋0⦌) t : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) 0).map
        (Subsingleton.elim _ (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
  · exact ComposableArrows.ext₁ rfl rfl (by rfl)
  · exact ComposableArrows.ext₁ rfl rfl (by rfl)

variable (k) [Algebra ℚ k]

/-- Every animated algebra receives a map from `k[]`. -/
theorem nonempty_comma_polynomial (F : (animatedAlgebras k) _⦋0⦌) :
    Nonempty ((InfinityCat.KanExtensions.comma (polynomialYoneda k ≫ toAnimated k) F :
      SSet.{u + 1}) _⦋0⦌) := by
  have : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  let a : PolynomialAlgebraCat k := ⟨0⟩
  obtain ⟨η, -, hu⟩ := exists_universal_evalAt a
  obtain ⟨φ, -, ψ, -, -⟩ := hu F
  -- the space at `k[]` has a point
  obtain ⟨p, -, -⟩ := ((InfinityCat.vertex_mem_fullSubcomplex_iff
    (P := {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)}) _).1 F.2).1
  have hF := congrArg (fun x => (x.obj ⟨⟨0⟩⟩).obj)
    (evalAt_app_eq_homOfVertex_app ((animatedAlgebras.ι k).app _ F) (opVertex a)).symm
  obtain ⟨e⟩ : Nonempty (SSet.Edge SSet.kanComplexNerve.point.{u}
      ((animatedValueAt k a).app _ F)) :=
    ⟨SSet.Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (C := InfinityCat.Kan.{u})
        (show (SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : InfinityCat.Kan.{u}) ⟶
            ((animatedValueAt k a).app _ F).obj ⟨⟨0⟩⟩ from
          ObjectProperty.homMk (toUnit _ ≫ p ≫ eqToHom hF))))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)⟩
  obtain ⟨g, -⟩ := mapSpace.edge_bijective.2 e
  let f := mapSpace.edge (g ≫ ψ)
  exact ⟨⟨(overVertex.ofEdge f, nerveEquiv.symm (AsSmall.up.obj a)), overVertex.forget_ofEdge f⟩⟩

/-- **The polynomial algebras over an animated algebra are sifted.** -/
theorem isSifted_comma_polynomial [Quasicategory (animatedAlgebras k)]
    (F : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsSifted (InfinityCat.KanExtensions.comma (polynomialYoneda k ≫ toAnimated k) F) :=
      by
  let f := polynomialYoneda k ≫ toAnimated k
  have := ((isRightFibration_overVertex_forget F).of_isPullback
    (baseChange.isPullback f (overVertex.forget F)).flip).innerFibration
  have : Quasicategory (InfinityCat.KanExtensions.comma f F) :=
    quasicategory_of_innerFibration (commaProj f F)
  refine isSifted_of_hasColimitsOfShape_pair (nonempty_comma_polynomial k F)
    (hasColimitsOfShape_comma f F (fun d => ?_)
      (preservesColimitsOfShape_of_exists f fun d => ?_))
  · obtain ⟨a, b, h, -, hd, hh, -, -⟩ := exists_isColimitCocone_sum d
    exact ⟨h, _, hd, hh⟩
  · obtain ⟨a, b, h, h₁, hd, hh, hl, hr⟩ := exists_isColimitCocone_sum d
    exact ⟨h, _, hd, hh, isColimitCocone_comp_toAnimated_sum a b h₁ hl hr⟩

end SatakeTheory.RankOne.DerivedGeometry

end
