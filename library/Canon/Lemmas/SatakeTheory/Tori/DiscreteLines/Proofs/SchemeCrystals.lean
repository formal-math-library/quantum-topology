import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartsToPoints
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.CrystalAgreement
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SheafMaps

/-!
# Morphisms of crystals on a scheme are determined at a rational point

On a smooth integral scheme over an algebraically closed field of characteristic zero, morphisms
from a connective crystal to the structure crystal are equal as soon as they agree at one rational
point.

## Main results

* `SatakeTheory.Tori.eq_of_agreeAt`: the statement.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {c w : ReductionPoint X}

/-- A point over a reduced algebra in the image of an open chart receives an arrow from the
chart. -/
theorem nonempty_hom_of_range_subset [IsOpenImmersion c.2.left] [IsReduced w.1.obj]
    (h : Set.range w.2.left ⊆ Set.range c.2.left) : Nonempty (c ⟶ w) := by
  obtain ⟨g, hg, -⟩ := Scheme.existsUnique_algSpec_lift c.2 w.2 h
  let π := CommAlgCat.toReduction k
  have : IsIso (π.app w.1.obj) := (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical w.1.obj))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero w.1.obj)), Ideal.Quotient.mk_surjective⟩
  let l : c.1.obj ⟶ w.1.obj := π.app c.1.obj ≫ g ≫ inv (π.app w.1.obj)
  have hl : (CommAlgCat.nilradicalReduction k).map l = g := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ConcreteCategory.congr_hom (show l ≫ π.app w.1.obj = π.app c.1.obj ≫ g by simp [l]) a
  refine ⟨CategoryOfElements.homMk c w (ObjectProperty.homMk l) ?_⟩
  change ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
    ((CommAlgCat.nilradicalReduction k).map l) c.2 = w.2
  rw [hl]
  exact hg

/-- A point has an image exactly if its algebra is not zero. -/
theorem nonempty_range_iff : (Set.range c.2.left).Nonempty ↔ Nontrivial c.1.obj := by
  refine Set.range_nonempty_iff_nonempty.trans ⟨fun ⟨q⟩ => ?_, fun _ => ?_⟩
  · have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) := (show PrimeSpectrum _ from q).nontrivial
    exact (Ideal.Quotient.mk (nilradical c.1.obj)).domain_nontrivial
  · have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) := Ideal.Quotient.nontrivial_iff.2 fun h =>
      not_isNilpotent_one (mem_nilradical.1 (h.ge Submodule.mem_top))
    exact inferInstanceAs (Nonempty (PrimeSpectrum (c.1.obj ⧸ nilradical c.1.obj)))

/-- The algebra of a reduced open chart of an integral scheme is a domain. -/
theorem isDomain_of_isOpenImmersion [IsIntegral X.left] [IsOpenImmersion c.2.left]
    [IsReduced c.1.obj] [Nontrivial c.1.obj] : IsDomain c.1.obj := by
  have hπ : Function.Injective (Ideal.Quotient.mk (nilradical c.1.obj)) :=
    (RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker.trans (nilradical_eq_zero c.1.obj))
  have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) := hπ.nontrivial
  let f : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ X.left := c.2.left
  have : IsOpenImmersion f := ‹IsOpenImmersion c.2.left›
  have : IsDomain (c.1.obj ⧸ nilradical c.1.obj) :=
    (affine_isIntegral_iff (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj))).1
      (isIntegral_of_isOpenImmersion f)
  exact hπ.isDomain _

variable [CharZero k] [IsAlgClosed k] {N : qcohHo.obj (op (schemePrestack X).deRham)}
  (hN : connectiveHo (schemePrestack X).deRham N) {f g : N ⟶ unitSheaf (schemePrestack X).deRham}

include hN

/-- **On a smooth integral scheme agreement at one open chart gives agreement at the others.** -/
theorem agreeAt_of_chart [Smooth X.hom] [IsIntegral X.left] {c' : ReductionPoint X}
    [IsOpenImmersion c.2.left] [IsOpenImmersion c'.2.left] [Nontrivial c.1.obj] [IsDomain c'.1.obj]
    (h : AgreeAt ((ofReductionPoint X).obj c) f g) : AgreeAt ((ofReductionPoint X).obj c') f g := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter c.2.left.isOpenEmbedding.isOpen_range
    c'.2.left.isOpenEmbedding.isOpen_range (nonempty_range_iff.2 inferInstance) (nonempty_range_iff.2 inferInstance)
  obtain ⟨V, hV, hxV, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, c.2.left.isOpenEmbedding.isOpen_range.inter c'.2.left.isOpenEmbedding.isOpen_range⟩) hx
  obtain ⟨v, hs, ho, hv⟩ := exists_smooth_chart_range_eq hV
  have : IsReduced v.1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨φ⟩ := nonempty_hom_of_range_subset (c := c) (w := v)
    (hv.trans_subset (hsub.trans Set.inter_subset_left))
  obtain ⟨φ'⟩ := nonempty_hom_of_range_subset (c := c') (w := v)
    (hv.trans_subset (hsub.trans Set.inter_subset_right))
  have : Nontrivial v.1.obj := nonempty_range_iff.1 ⟨x, hv.ge hxV⟩
  have : Algebra.FiniteType k v.1.obj := v.1.property
  obtain ⟨e⟩ : Nonempty (v.1.obj →ₐ[k] k) := by
    by_contra he
    exact one_ne_zero (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) (S := v.1.obj) k
      (c := 1) fun φ => (he ⟨φ⟩).elim).eq_zero
  let e' : ((ofReductionPoint X).obj v).alg ⟶ CommAlgCat.of k k := CommAlgCat.ofHom e
  have : Algebra.FiniteType k c'.1.obj := c'.1.property
  have : IsNoetherianRing ((ofReductionPoint X).obj c').alg :=
    Algebra.FiniteType.isNoetherianRing k c'.1.obj
  have : IsDomain ((ofReductionPoint X).obj c').alg := ‹IsDomain c'.1.obj›
  exact agreeAt_of_rational hN ((ofReductionPoint X).map φ' ≫ toPushforward _ e')
    Function.bijective_id ((h.of_hom ((ofReductionPoint X).map φ)).of_hom (toPushforward _ e'))

/-- **Morphisms from a connective crystal to the structure crystal** on a smooth integral scheme are
equal as soon as they agree at one rational point. -/
theorem eq_of_agreeAt [Smooth X.hom] [IsSeparated X.hom] [IsIntegral X.left]
    {z : CrystalPoint (schemePrestack X)} (hz : Function.Bijective (algebraMap k z.alg))
    (h : AgreeAt z f g) : f = g := by
  obtain ⟨z, rfl⟩ := exists_ofReductionPoint_eq z
    (Algebra.FiniteType.of_surjective (Algebra.ofId k z.alg) hz.2)
  let e : k ≃+* z.1.obj := RingEquiv.ofBijective (algebraMap k z.1.obj) hz
  have : IsDomain z.1.obj := e.symm.toMulEquiv.isDomain k
  -- the point lies in a chart
  obtain ⟨x, hx⟩ := nonempty_range_iff (c := z).2 inferInstance
  obtain ⟨c, hs, ho, hxc⟩ := exists_smooth_chart x
  have : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  have : Nontrivial c.1.obj := nonempty_range_iff.1 ⟨x, hxc⟩
  have : IsDomain c.1.obj := isDomain_of_isOpenImmersion
  have hz₁ : Subsingleton (PrimeSpectrum (z.1.obj ⧸ nilradical z.1.obj)) :=
    (PrimeSpectrum.comap_injective_of_surjective
      ((Ideal.Quotient.mk (nilradical z.1.obj)).comp (algebraMap k z.1.obj))
      (Ideal.Quotient.mk_surjective.comp hz.2)).subsingleton
  have hzc : Set.range z.2.left ⊆ Set.range c.2.left := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := hx
    obtain rfl : q = q' := hz₁.elim q q'
    exact hxc
  obtain ⟨φ⟩ := nonempty_hom_of_range_subset hzc
  have : Algebra.FiniteType k c.1.obj := c.1.property
  have : IsNoetherianRing ((ofReductionPoint X).obj c).alg :=
    Algebra.FiniteType.isNoetherianRing k c.1.obj
  have : IsDomain ((ofReductionPoint X).obj c).alg := ‹IsDomain c.1.obj›
  have hc : AgreeAt ((ofReductionPoint X).obj c) f g :=
    agreeAt_of_rational hN ((ofReductionPoint X).map φ) hz h
  -- so the morphisms agree at all charts, and at all points
  have hall : ∀ w : ReductionPoint X, AgreeAt ((ofReductionPoint X).obj w) f g := fun w => by
    refine agreeAt_of_localisations hN fun p => ?_
    obtain ⟨r, v, d, ψ, hr, hloc, hd, ⟨χ⟩⟩ := exists_localisation_chart
      (P := fun d => AgreeAt ((ofReductionPoint X).obj d) f g) (fun y => by
        obtain ⟨d, hs, ho, hy⟩ := exists_smooth_chart y
        have : IsReduced d.1.obj := Algebra.Smooth.isReduced_of_field k
        have : Nontrivial d.1.obj := nonempty_range_iff.1 ⟨y, hy⟩
        have : IsDomain d.1.obj := isDomain_of_isOpenImmersion
        exact ⟨d, hs.formallySmooth, ho, hy, agreeAt_of_chart hN hc⟩) w p
    exact ⟨r, (ofReductionPoint X).obj v, (ofReductionPoint X).map ψ, hr, hloc,
      hd.of_hom ((ofReductionPoint X).map χ)⟩
  have hp : ∀ w : ReductionPoint X, (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm w) =
      dgPoint ((ofReductionPoint X).obj w) := fun w =>
    congrArg ((toDgPoints _).app _) (ComposableArrows.ext₀ rfl)
  refine qcohHom_ext (finiteTypePoints X)
    (isEquivalence_restrict_ofReductionPoint X (isEquivalence_toAnimated k)) (M := N.as.as)
    (N := structureSheaf (schemePrestack X).deRham) (fun b a n hn => hN _ a n hn) (fun b => ?_)
    fun b R hb => ?_
  · obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective b
    rw [hp, valueTuple_eq_pointValue (algebra_dgPoint _), pointValue_structureSheaf,
      moduleOf_moduleObject]
    exact fun _ n hn => homologyVanishes_unit_resolvedObj w.1.obj hn
  · obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective b
    have key : ∀ y (hb : (dgPoints.algebra (schemePrestack X).deRham).app _ y = algebraVertex R),
        y = dgPoint ((ofReductionPoint X).obj w) →
          (valueFunctor hb).map f = (valueFunctor hb).map g := by
      rintro _ hb rfl
      obtain rfl : R = resolvedObj k w.1.obj :=
        congrArg algebraOf (hb.symm.trans (algebra_dgPoint ((ofReductionPoint X).obj w)))
      exact hall w
    exact key _ hb (hp w)

end SatakeTheory.Tori

end
