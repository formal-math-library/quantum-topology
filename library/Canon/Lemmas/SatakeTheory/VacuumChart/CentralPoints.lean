import Canon.ClassicalLanglands.BorelTorus
import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.VacuumChart.CentralAutomorphism

/-!
# Central points of the group act on all bundles

A central point of the group with values in the ground field acts on every bundle by an
automorphism, and these are natural: they form an element of the centre of the stack of bundles.

## Main definitions

* `SatakeTheory.CoarseFunctor.ActsByPoint`: natural automorphisms of all bundles by a central point;
* `SatakeTheory.CoarseFunctor.ActsOnRootsByPoint`: natural automorphisms of all square roots of a line
  on the stack of bundles by a central point and a sign;
* `SatakeTheory.CoarseFunctor.centralAutomorphisms`: all of these for central points of a torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_actsByPoint`: they exist;
* `LanglandsStatement.exists_baseCenter_squareRootGerbe`: elements of the centre that act trivially
  on a line act on its gerbe of roots.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open ClassicalLanglands
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {f : R →ₐ[k] R'}

/-- Maps of families commute with the automorphisms by a central point. -/
theorem Hom.comp_centralAut (h : Hom f T T') {z : H →ₐ[k] R} {z' : H →ₐ[k] R'}
    (hz : ∀ a, z.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
      z.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))
    (hz' : ∀ a, z'.toLinearMap.rTensor H (Coalgebra.comul (R := k) a) =
      z'.toLinearMap.rTensor H (TensorProduct.comm k H H (Coalgebra.comul a)))
    (hzz' : ∀ a, f (z a) = z' a) :
    (h.comp (T.centralAut hz)).Agrees ((T'.centralAut hz').comp h) := by
  refine ⟨AlgHom.ext fun _ ↦ rfl, AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_,
    AlgHom.ext fun a ↦ ?_⟩
  · exact h.hom₀.apply_centralAut (central_comp hz _) (fun a ↦ by simp [hzz'])
      (central_comp hz' _) a
  · exact h.hom₁.apply_centralAut (central_comp hz _) (fun a ↦ by simp [hzz'])
      (central_comp hz' _) a
  · exact h.homOverlap.apply_centralAut (central_comp hz _) (fun a ↦ by simp [hzz'])
      (central_comp hz' _) a

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- A point of the torus as a point of the group. -/
abbrev torusElement {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : BorelTorus k H Λ) (ζ : Multiplicative Λ →* k) : H →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k Λ ζ).comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (D : TwoChartCover X.hom) {z : H →ₐ[k] k} (hz : IsCentralPoint z)

/-- The natural automorphism of all bundles by a central point. -/
def ActsByPoint (β : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).baseCenter) : Prop :=
  ∀ (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (B : Restriction D b),
    (B.hom B (β.1.app b)).Agrees
      (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra)))

/-- A natural automorphism of all square roots of a line on the stack of bundles acts by a central
point on the bundles and by a sign on the roots. -/
def ActsOnRootsByPoint {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (s : ℤˣ)
    (β : (squareRootGerbe L).baseCenter) : Prop :=
  ∃ β₀ : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).baseCenter, ActsByPoint D hz β₀ ∧
    ∀ Q : SquareRootPoint L, SquareRootPoint.Hom.point (β.1.app Q) = β₀.1.app Q.point ∧
      ∀ x, SquareRootPoint.Hom.root (β.1.app Q) x = s • x

/-- The automorphisms of all square roots of a line by signs and by the central points of the torus
where the roots are one. -/
def centralAutomorphisms {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : BorelTorus k H Λ) (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) :
    Set (squareRootGerbe L).baseCenter :=
  {β | ∃ (ζ : Multiplicative Λ →* k) (hz : IsCentralPoint (torusElement P ζ)) (s : ℤˣ),
    (∀ α ∈ P.positiveRoots, ζ (.ofAdd α) = 1) ∧ ActsOnRootsByPoint D hz s β}

variable {D} in
/-- Maps of bundles with agreeing restrictions are equal. -/
theorem Presentation.Restriction.eq_of_agrees
    {a b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (A : Restriction D a)
    (B : Restriction D b) {m m' : a ⟶ b} (h : (A.hom B m).Agrees (A.hom B m')) : m = m' := by
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := m'
  obtain rfl : f = f' := CommAlgCat.hom_ext h.1
  exact A.eq_of_hom_eq B (TwoChartTorsor.Hom.ext h.2.1 h.2.2.1 h.2.2.2)

variable {D} in
/-- Maps of bundles commute with automorphisms by a central point. -/
theorem comp_eq_comp_of_agrees {a b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {A : Restriction D a} {B : Restriction D b} {φ : a ⟶ a} {ψ : b ⟶ b}
    (hφ : (A.hom A φ).Agrees (A.family.centralAut (central_comp hz (Algebra.ofId k a.algebra))))
    (hψ : (B.hom B ψ).Agrees (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))))
    (m : a ⟶ b) : φ ≫ m = m ≫ ψ := by
  refine A.eq_of_agrees B ?_
  rw [A.hom_comp A, A.hom_comp B]
  exact (hφ.comp_left _).trans (((A.hom B m).comp_centralAut _ _ fun a ↦
    m.map.hom.commutes _).trans (hψ.comp_right _).symm)

/-- **A central point acts on all bundles.** -/
theorem exists_actsByPoint : ∃ β, ActsByPoint D hz β := by
  have h1 (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (B : Restriction D b) :
      ∃ t, B.hom B ⟨𝟙 b.algebra, t⟩ =
        B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra)) :=
    B.exists_hom_eq B _
  choose t ht using h1
  let φ (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (B : Restriction D b) : b ⟶ b :=
    ⟨𝟙 b.algebra, t b B⟩
  have h2 (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (B : Restriction D b) :
      (B.hom B (φ b B)).Agrees
        (B.family.centralAut (central_comp hz (Algebra.ofId k b.algebra))) :=
    ht b B ▸ Hom.agrees_rfl _
  refine ⟨⟨⟨fun b ↦ φ b (restriction D b), fun a b m ↦ ?_⟩, fun a ↦ rfl⟩, fun b B ↦ ?_⟩
  · exact (comp_eq_comp_of_agrees hz (h2 a _) (h2 b _) m).symm
  · have h3 : φ b (restriction D b) = φ b B :=
      (Category.comp_id _).symm.trans
        ((comp_eq_comp_of_agrees hz (h2 b _) (h2 b B) (𝟙 b)).trans (Category.id_comp _))
    change (B.hom B (φ b (restriction D b))).Agrees _
    exact h3 ▸ h2 b B

end SatakeTheory.CoarseFunctor

/-- **Elements of the centre that act trivially on a line act on its gerbe of roots**, with any
sign. -/
theorem LanglandsStatement.exists_baseCenter_squareRootGerbe {k : Type u} [CommRing k]
    {X : ClassicalPrestack k} (L : StackLine X) (β : X.baseCenter)
    (h : ∀ a (x : L.module a), L.map (β.1.app a) x = x) (s : ℤˣ) :
    ∃ β' : (squareRootGerbe L).baseCenter, ∀ Q : SquareRootPoint L,
      SquareRootPoint.Hom.point (β'.1.app Q) = β.1.app Q.point ∧
        ∀ x, SquareRootPoint.Hom.root (β'.1.app Q) x = s • x := by
  let φ (Q : SquareRootPoint L) : Q ⟶ Q := SquareRootPoint.Hom.mk (β.1.app Q.point)
    (DistribSMul.toAddMonoidHom Q.root s) (fun r x ↦ by
      rw [β.2 Q.point]
      exact smul_comm s r x)
    ((congrArg _ (MulAction.surjective s).range_eq).trans Submodule.span_univ) fun x y ↦ by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h]
  exact ⟨⟨⟨φ, fun P Q m ↦ SquareRootPoint.Hom.ext (β.1.naturality _) (AddMonoidHom.ext fun x ↦
    (map_zsmul m.root _ x).symm)⟩, fun Q ↦ β.2 Q.point⟩, fun Q ↦ ⟨rfl, fun x ↦ rfl⟩⟩
