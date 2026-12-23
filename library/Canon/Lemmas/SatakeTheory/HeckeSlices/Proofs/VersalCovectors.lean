import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DiscSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ReachedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TuplePoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalPoints
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ConstantCovectors

/-!
# Versal bundles with their point of the curve

A versal bundle with a root, together with its point of the curve, is a chart of the product of the
stack of bundles with a root and the curve.  These charts reach all points over algebraically closed
fields.

## Main results

* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal.hasInfinitesimalLifting`: versal bundles with their
  point lift along thickenings.
* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal.isFormallySmooth_tupleFunctor`: the map from the
  spectrum.
* `SatakeTheory.HeckeSlices.exists_hom_of_isAlgClosed`: they reach all points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory HopfAlgebra
  ClassicalLanglands LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open LanglandsTheory.RanTuples (Labels)
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Points that lie in an open set after a thickening do so. -/
theorem top_le_preimage_of_thickening {A B : CommAlgCat.{u} k} {p : B ⟶ A} (hp : IsThickening p)
    {V : X.left.Opens} {y : specOver B ⟶ X} (h : ⊤ ≤ (algHomEquivSpec p.hom ≫ y).left ⁻¹ᵁ V) :
    ⊤ ≤ y.left ⁻¹ᵁ V := by
  intro q _
  obtain ⟨q₀, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap p.hom.toRingHom) := by
    rw [range_comap_of_surjective _ _ hp.1]
    exact fun a ha => q.2.mem_of_pow_mem 2 (by
      rw [pow_two, hp.2 a a ha ha]
      exact q.asIdeal.zero_mem)
  exact h (trivial : q₀ ∈ (⊤ : (specOver A).left.Opens))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The product of the stack of bundles with a root and the curve has fibre products. -/
theorem hasFibreProducts_tuples [Algebra.FiniteType k H] :
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasFibreProducts :=
  have : Subsingleton (Labels.{u} 0) := inferInstanceAs (Subsingleton (ULift (Fin 1)))
  (MainEquivalence.isProduct_comp_evalLabel ⟨0⟩ (isProduct_prod _ _)).hasFibreProducts
    (hasFibreProducts_squareRootGerbe_bunStack L) (hasFibreProducts_schemePoints X)

variable {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {N : ℕ} {c : FramedPoint hV hs (squareRootGerbeProj L)}

/-- Maps from a versal point lift along thickenings with the point of the curve. -/
theorem FramedPoint.IsVersal.exists_lift [Algebra.Smooth k H] (hc : c.IsVersal N)
    {e e₀ : (squareRootGerbe L).obj} {x : specOver (BunPoint.algebra e.point) ⟶ X}
    {x₀ : specOver (BunPoint.algebra e₀.point) ⟶ X} (q : e ⟶ e₀)
    (hq : IsThickening (BunPoint.Hom.map q.point))
    (hqx : algHomEquivSpec (BunPoint.Hom.map q.point).hom ≫ x = x₀) (g : c.point ⟶ e₀)
    (hg : algHomEquivSpec (BunPoint.Hom.map g.point).hom ≫ c.position = x₀) :
    ∃ g' : c.point ⟶ e, g' ≫ q = g ∧
      algHomEquivSpec (BunPoint.Hom.map g'.point).hom ≫ c.position = x := by
  have hx₀ : ⊤ ≤ x₀.left ⁻¹ᵁ V := hg ▸ top_le_preimage_comp c.le_preimage _
  have hx : ⊤ ≤ x.left ⁻¹ᵁ V := top_le_preimage_of_thickening hq (hqx ▸ hx₀)
  let τ₀ : DiscFrame hV hs hx₀ (BunPoint.torsor e₀.point) :=
    .ofMap g.point.torsor hx₀ _ (c.frame.comp_proj hx₀ hg)
  obtain ⟨τ, hτ, hτ'⟩ := exists_disc_section_lift (p := BunPoint.Hom.map q.point)
    (d := seriesDisc hV hs hx) (s := τ₀.hom ≫ q.point.torsor.hom) hq.1 hq.2
    ((Category.assoc _ _ _).trans ((congrArg (τ₀.hom ≫ ·) q.point.torsor.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) τ₀.hom_proj).trans
        (seriesDisc_comp hV hs hx hx₀ _ hqx)))))
  let T₀ : FramedPoint hV hs (squareRootGerbeProj L) := ⟨e₀, x₀, hx₀, τ₀⟩
  let T : FramedPoint hV hs (squareRootGerbeProj L) := ⟨e, x, hx, ⟨τ, hτ⟩⟩
  obtain ⟨g', hg'⟩ := hc (t := T) (t₀ := T₀) ⟨q, hqx, congrArg (jetι N _ ≫ ·) hτ'.symm⟩ hq.1 hq.2
    ⟨g, hg, congrArg (jetι N _ ≫ ·) (IsPullback.lift_fst _ _ _ _)⟩
  exact ⟨g'.hom, hg', g'.position_comp⟩

/-- **Versal bundles with their point of the curve** lift along thickenings. -/
theorem FramedPoint.IsVersal.hasInfinitesimalLifting [Algebra.Smooth k H] (hc : c.IsVersal N) :
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting
      (tuplePoint c.point c.position) := by
  intro t t₀ p hp hp' f
  obtain ⟨e, x, rfl⟩ := exists_eq_tuplePoint t
  obtain ⟨e₀, x₀, rfl⟩ := exists_eq_tuplePoint t₀
  obtain ⟨g, hg, hgx⟩ := hc.exists_lift p.fst ⟨hp, hp'⟩ (tupleHom_position p) f.fst
    (tupleHom_position f)
  exact ⟨tupleHom g hgx, tupleHom_ext hg⟩

/-- **The spectrum of a versal bundle** is formally smooth over the stack of bundles with a root and
a point of the curve. -/
theorem FramedPoint.IsVersal.isFormallySmooth_tupleFunctor [Algebra.Smooth k H]
    (hc : c.IsVersal N) : IsFormallySmooth (tupleFunctor c.point c.position) :=
  isFormallySmooth_pointPrestack hc.hasInfinitesimalLifting

/-- **Versal bundles reach all points** over algebraically closed fields. -/
theorem exists_hom_of_isAlgClosed [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k (A := H)) (N : ℕ)
    {x : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj}
    (hx : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x))
    (hx' : letI := hx.toField
      IsAlgClosed (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj x)) :
    ∃ (V : X.left.Opens) (s : Γ(X.left, V)) (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
      (c : FramedPoint hV hs (squareRootGerbeProj L)), c.IsVersal N ∧
        Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)) ∧
          Nonempty (tuplePoint c.point c.position ⟶ x) := by
  obtain ⟨e, q, rfl⟩ := exists_eq_tuplePoint x
  let A := BunPoint.algebra ((squareRootGerbeProj L).obj e)
  let : Field A := IsField.toField hx
  have : IsAlgClosed A := hx'
  obtain ⟨V, s, hV, hs, c, w, m, n, hc, -, hc', hm, ⟨p, -⟩, hw⟩ := exists_isVersal hG N e q ⊥
  have := p.nontrivial
  obtain ⟨r, hr⟩ := exists_comp_eq_id_of_smooth (K := A) rfl
    (BunPoint.Hom.map ((squareRootGerbeProj L).map m)) hm
  obtain ⟨l, hl, hl'⟩ := (squareRootGerbe L).exists_factor m (𝟙 e) r
    (((squareRootGerbe L).p.map_id e).trans hr.symm)
  refine ⟨V, s, hV, hs, c, hc, hc', ⟨tupleHom (n ≫ l) ?_⟩⟩
  refine (comp_position n l c.position).trans ((congrArg (algHomEquivSpec l.point.map.hom ≫ ·)
    hw.symm).trans ((comp_position m l q).symm.trans ?_))
  rw [hl']
  exact (congrArg (· ≫ q) algHomEquivSpec_id).trans (Category.id_comp _)

end SatakeTheory.HeckeSlices

end
