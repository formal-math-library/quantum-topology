import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartSections
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.SmoothCharts

/-!
# Open parts of a smooth affine scheme see the homology of a crystal

The values of a crystal on a smooth affine scheme at smooth charts have no homology in a degree if
those of its restrictions to the members of an open affine cover have none.  For the restriction of
a crystal on a prestack to a smooth point it suffices to restrict to localisations of the point.

## Main results

* `SatakeTheory.CoarseFunctor.chartsVanish_of_cover`: open affine covers;
* `SatakeTheory.CoarseFunctor.chartsVanish_pointRestriction_of_away`: localisations of a point.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (ofFunctorMap pointSpec)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Open parts that cover a smooth affine scheme see the homology of a crystal.** -/
theorem chartsVanish_of_cover {A : CommAlgCat.{u} k} [Algebra.Smooth k A] {J : Type*}
    {B : J → CommAlgCat.{u} k} [∀ j, Algebra.Smooth k (B j)] (f : ∀ j, A ⟶ B j)
    (hf : ∀ j, IsOpenImmersion ((algSpec (CommRingCat.of k)).map (f j).op).left)
    (hcov : ∀ x, ∃ j, x ∈ Set.range ((algSpec (CommRingCat.of k)).map (f j).op).left)
    {F : (QCoh (schemePrestack (specOver A)).deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : ∀ j, ChartsVanish (X := specOver (B j))
      ((underlyingPullback (specDeRhamMap (f j))).app _ F) n) :
    ChartsVanish (X := specOver A) F n := by
  let S := Scheme.schemePoints (CommRingCat.of k)
  let E := algSpec (CommRingCat.of k)
  let ψ : CommRingCat.of k ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap k A)
  let X : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver A, HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map ψ)), inferInstanceAs (QuasiCompact (Spec.map ψ))⟩
  let c (j : J) : ReductionPoint (specOver (B j)) :=
    ⟨⟨B j, inferInstanceAs (Algebra.FiniteType k (B j))⟩,
      (S.obj (specOver (B j))).map ((CommAlgCat.toReduction k).app (B j)) (𝟙 _)⟩
  have hc (j : J) : IsIso (c j).2.left := by
    have : IsReduced (B j) := Algebra.Smooth.isReduced_of_field k
    let π := (CommAlgCat.toReduction k).app (B j)
    have : IsIso π := (ConcreteCategory.isIso_iff_bijective π).2
      ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical (B j)))).2
        (Ideal.mk_ker.trans (nilradical_eq_zero (B j))), Ideal.Quotient.mk_surjective⟩
    have : IsIso (E.map π.op).left := inferInstanceAs (IsIso ((Over.forget _).map (E.map π.op)))
    change IsIso ((E.map π.op).left ≫ 𝟙 _)
    infer_instance
  let p (j : J) : ReductionPoint X.obj := (ReductionPoint.map (E.map (f j).op)).obj (c j)
  refine (chartsVanish_iff_of_cover X (p := p) (fun j => inferInstanceAs (Algebra.Smooth k (B j)))
    (fun j => ?_) (fun x => ?_) F n).2 fun j => ?_
  · have := hf j
    have := hc j
    exact inferInstanceAs (IsOpenImmersion ((c j).2.left ≫ (E.map (f j).op).left))
  · obtain ⟨j, y, rfl⟩ := hcov x
    have := hc j
    refine ⟨j, (inv (c j).2.left) y, ?_⟩
    change ((c j).2.left ≫ (E.map (f j).op).left) ((inv (c j).2.left) y) = _
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
  · have e := valueTuple_pullback_deRhamMap (ofFunctorMap (S.map (E.map (f j).op))) F
      ((ofReductionPoint _).obj (c j))
    have e' := Functor.congr_obj (map_ofReductionPoint (E.map (f j).op)) (c j)
    have := hc j
    rw [← Functor.comp_obj, e', Functor.comp_obj, ← e]
    exact h j (c j) (inferInstanceAs (Algebra.Smooth k (B j))) inferInstance

/-- Restrictions to localisations that cover a smooth point see the homology of a crystal there. -/
theorem chartsVanish_pointRestriction_of_away {V : ClassicalPrestack k} {b : V.obj}
    [Algebra.Smooth k (V.p.obj b)] {s : Set (V.p.obj b)} (hs : Ideal.span s = ⊤)
    {N : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : ∀ g ∈ s, ∃ (c : V.obj) (m : b ⟶ c)
      (e : CommAlgCat.of k (Localization.Away g) ≅ V.p.obj c),
      V.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom ∧
        ChartsVanish (X := pointSpec c) ((pointRestriction V c).app _ N) n) :
    ChartsVanish (X := pointSpec b) ((pointRestriction V b).app _ N) n := by
  choose c m e he h using h
  let E := algSpec (CommRingCat.of k)
  let ℓ (g : s) := CommAlgCat.ofHom (IsScalarTower.toAlgHom k (V.p.obj b) (Localization.Away g.1))
  have hm (g : s) : (E.map (V.p.map (m g g.2)).op).left =
      (E.map (e g g.2).hom.op).left ≫ (E.map (ℓ g).op).left := by
    rw [he, op_comp, Functor.map_comp, Over.comp_left]
  have hi (g : s) : IsIso (E.map (e g g.2).hom.op).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (E.map (e g g.2).hom.op)))
  have hℓ (g : s) : IsOpenImmersion (E.map (ℓ g).op).left :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (V.p.obj b) (Localization.Away g.1)))))
  have (g : s) : Algebra.Smooth k (V.p.obj (c g g.2)) := by
    have : Algebra.Smooth (V.p.obj b) (Localization.Away g.1) := inferInstance
    have : Algebra.Smooth k (Localization.Away g.1) := .comp k (V.p.obj b) _
    exact .of_equiv (CommAlgCat.algEquivOfIso (e g g.2))
  refine chartsVanish_of_cover (fun g : s => V.p.map (m g g.2)) (fun g => ?_) (fun x => ?_)
    fun g => ?_
  · rw [hm]
    infer_instance
  · obtain ⟨g, hg, hx⟩ : ∃ g ∈ s, g ∉ PrimeSpectrum.asIdeal x := by
      by_contra! hx
      exact x.isPrime.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hx))
    obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (V.p.obj b) (Localization.Away g))) := by
      rwa [PrimeSpectrum.localization_away_comap_range _ g]
    have := hi ⟨g, hg⟩
    obtain ⟨z, hz⟩ := (E.map (e g hg).hom.op).left.surjective y
    refine ⟨⟨g, hg⟩, z, ?_⟩
    rw [hm ⟨g, hg⟩]
    exact (congrArg (E.map (ℓ ⟨g, hg⟩).op).left hz).trans hy
  · obtain ⟨i⟩ := Frame.nonempty_iso_pointRestriction (m g g.2) N
    exact (chartsVanish_iff_of_iso (X := pointSpec (c g g.2)) i n).2 (h g g.2)

end SatakeTheory.CoarseFunctor

end
