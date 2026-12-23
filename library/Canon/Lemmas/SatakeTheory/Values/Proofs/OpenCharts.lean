import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartsToPoints
import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.SatakeTheory.Values.DomainAway
import Canon.Lemmas.SatakeTheory.Values.Proofs.QuasiFiniteArrow

/-!
# Bounds on crystals of a smooth scheme are seen at open charts

On a smooth scheme over an algebraically closed field a bound on the homology of a crystal by the
dimension, at the affine opens that are integral, holds at every smooth affine variety with
finitely many rational points over each rational point of the scheme.  Where a crystal has no
homology at the affine opens it has none at any point.  Both hold over each open part.

## Main results

* `SatakeTheory.exists_domain_chart`: charts of a smooth scheme with smooth domains;
* `SatakeTheory.homologyVanishes_of_openCharts`: the bound.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The reduction of a localisation of reduced algebras is an open immersion, onto the points where
the element does not vanish. -/
theorem isOpenImmersion_reduction_away {B L : CommAlgCat.{u} k} (ι : B ⟶ L) [IsReduced B]
    [IsReduced L] (g : B) (hloc : letI := ι.hom.toRingHom.toAlgebra; IsLocalization.Away g L) :
    let j := ((algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map ι).op).left
    IsOpenImmersion j ∧ ∀ q : PrimeSpectrum (B ⧸ nilradical B),
      Ideal.Quotient.mk (nilradical B) g ∉ q.asIdeal → q ∈ Set.range j := by
  let _ := ι.hom.toRingHom.toAlgebra
  let π := CommAlgCat.toReduction k
  have hπ : ∀ (A : CommAlgCat.{u} k) [IsReduced A], IsIso (π.app A) := fun A _ =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical A))).2
        (Ideal.mk_ker.trans (nilradical_eq_zero A)), Ideal.Quotient.mk_surjective⟩
  have := hπ B
  have := hπ L
  have h : π.app B ≫ (CommAlgCat.nilradicalReduction k).map ι = ι ≫ π.app L :=
    (π.naturality ι).symm
  refine ⟨?_, fun q hq => ?_⟩
  · have hi : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) [IsIso f],
        IsIso ((algSpec (CommRingCat.of k)).map f.op).left := fun f _ =>
      inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map f.op)))
    rw [← IsIso.eq_inv_comp] at h
    rw [h, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left]
    have : IsOpenImmersion ((algSpec (CommRingCat.of k)).map ι.op).left :=
      IsOpenImmersion.of_isLocalization (R := B) (S := L) g
    have := hi (inv (π.app B))
    have := hi (π.app L)
    infer_instance
  · obtain ⟨r, hr⟩ : PrimeSpectrum.comap (π.app B).hom.toRingHom q ∈
        Set.range (PrimeSpectrum.comap (algebraMap B L)) := by
      rw [PrimeSpectrum.localization_away_comap_range L g]
      exact hq
    refine ⟨PrimeSpectrum.comap (inv (π.app L)).hom.toRingHom r,
      PrimeSpectrum.comap_injective_of_surjective (π.app B).hom.toRingHom
        Ideal.Quotient.mk_surjective (Eq.trans ?_ hr)⟩
    have h' : π.app B ≫ (CommAlgCat.nilradicalReduction k).map ι ≫ inv (π.app L) = ι := by
      rw [reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
    exact congrArg (fun f : B ⟶ L => PrimeSpectrum.comap f.hom.toRingHom r) h'

/-- The map to a localisation is an epimorphism of algebras. -/
theorem epi_of_isLocalization_away {A L : CommAlgCat.{u} k} (f : A ⟶ L) (g : A)
    (h : letI := f.hom.toRingHom.toAlgebra; IsLocalization.Away g L) : Epi f :=
  let _ := f.hom.toRingHom.toAlgebra
  ⟨fun _ _ huv => CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers g)
      (RingHom.ext fun x => ConcreteCategory.congr_hom huv x)))⟩

/-- **A smooth scheme is covered by charts with smooth domains.** -/
theorem exists_domain_chart [Smooth X.hom] (x : X.left) :
    ∃ c : ReductionPoint X, Algebra.Smooth k c.1.obj ∧ IsDomain c.1.obj ∧
      IsOpenImmersion c.2.left ∧ x ∈ Set.range c.2.left := by
  obtain ⟨c, hs, ho, q, rfl⟩ := exists_smooth_chart x
  let B : CommAlgCat.{u} k := c.1.obj
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let p : PrimeSpectrum B := PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical B)) q
  have := isRegularLocalRing_of_smooth k p
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p.asIdeal)
  obtain ⟨g, hg, hdom⟩ := exists_isDomain_away p.asIdeal
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away g)
  let ι : B ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away g))
  have : Algebra.Smooth B (Localization.Away g) := .of_isLocalization_Away g
  have hL : Algebra.Smooth k L := .comp k B (Localization.Away g)
  have : IsReduced B := Algebra.Smooth.isReduced_of_field k
  have : IsReduced L := Algebra.Smooth.isReduced_of_field k
  obtain ⟨h₁, h₂⟩ := isOpenImmersion_reduction_away ι g
    ((show (IsScalarTower.toAlgHom k B (Localization.Away g)).toRingHom.toAlgebra =
      (inferInstance : Algebra B (Localization.Away g)) from
        Algebra.algebra_ext _ _ fun _ => rfl) ▸
      (inferInstance : IsLocalization.Away g (Localization.Away g)))
  refine ⟨⟨⟨L, inferInstanceAs (Algebra.FiniteType k L)⟩,
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
      ((CommAlgCat.nilradicalReduction k).map ι) c.2⟩, hL, hdom, ?_, ?_⟩
  · change IsOpenImmersion (((algSpec (CommRingCat.of k)).map
      ((CommAlgCat.nilradicalReduction k).map ι).op).left ≫ c.2.left)
    infer_instance
  · obtain ⟨r, hr⟩ := h₂ q hg
    exact ⟨r, congrArg c.2.left hr⟩

/-- **Points of an open part are near each prime under charts of that part** with smooth
domains. -/
theorem exists_localisation_domain_chart [Smooth X.hom] {U : X.left.Opens} {z : ReductionPoint X}
    (hz : Set.range z.2.left ⊆ U) (p : PrimeSpectrum z.1.obj) :
    ∃ (g : z.1.obj) (w c : ReductionPoint X) (f : z ⟶ w), g ∉ p.asIdeal ∧
      (letI := f.1.hom.hom.toRingHom.toAlgebra; IsLocalization.Away g w.1.obj) ∧
      Algebra.Smooth k c.1.obj ∧ IsDomain c.1.obj ∧ IsOpenImmersion c.2.left ∧
      Set.range c.2.left ⊆ U ∧ Nonempty (c ⟶ w) := by
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.hom)
  let j : V ⟶ X := Over.homMk U.ι
  have : Smooth V.hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
  obtain ⟨z, rfl⟩ : ∃ z', (ReductionPoint.map j).obj z' = z := by
    have hz' : Set.range z.2.left ⊆ Set.range U.ι := hz.trans_eq U.range_ι.symm
    refine ⟨⟨z.1, Over.homMk (IsOpenImmersion.lift U.ι z.2.left hz') ?_⟩,
      Sigma.ext rfl (heq_of_eq (Over.OverMorphism.ext ?_))⟩
    · exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w z.2)
    · exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, w, c, f, hg, hloc, ⟨hs, hd, ho⟩, ⟨φ⟩⟩ := exists_localisation_chart (X := V)
    (P := fun c => Algebra.Smooth k c.1.obj ∧ IsDomain c.1.obj ∧ IsOpenImmersion c.2.left)
    (fun x => let ⟨c, hs, hd, ho, hx⟩ := exists_domain_chart x
      ⟨c, hs.formallySmooth, ho, hx, hs, hd, ho⟩) z p
  refine ⟨g, (ReductionPoint.map j).obj w, (ReductionPoint.map j).obj c,
    (ReductionPoint.map j).map f, hg, hloc, hs, hd, ?_, ?_, ⟨(ReductionPoint.map j).map φ⟩⟩
  · exact inferInstanceAs (IsOpenImmersion (c.2.left ≫ U.ι))
  · rintro _ ⟨q, rfl⟩
    exact (c.2.left q).2

variable [CharZero k]

/-- The image of a point of finite type is that of the point in the reduction. -/
theorem range_ofReductionPoint (z : ReductionPoint X) :
    Set.range ((ofReductionPoint X).obj z).pt.2.left = Set.range z.2.left := by
  let i := ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app z.1.obj).op).left
  have : IsIso i := inferInstanceAs (IsIso ((Over.forget _).map
    ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app z.1.obj).op)))
  change Set.range (i ≫ z.2.left) = _
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 (Surjective.surj (f := i)), Set.image_univ]

variable [Smooth X.hom] {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
  {U : X.left.Opens} {z : CrystalPoint (schemePrestack X)} (hz : Set.range z.pt.2.left ⊆ U)

include hz

/-- **A crystal without homology at the charts of an open part has none at its points.** -/
theorem homologyVanishes_of_openCharts_vanish [Algebra.FiniteType k z.alg]
    (hF : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsDomain c.1.obj →
      IsOpenImmersion c.2.left → Set.range c.2.left ⊆ U → ∀ n : ℤ, ∀ i,
        ((valueTuple (schemePrestack X).deRham F (dgPoint ((ofReductionPoint X).obj c))).obj
          i).toDGModule.HomologyVanishes n) (n : ℤ) :
    ∀ i, ((valueTuple (schemePrestack X).deRham F (dgPoint z)).obj
      i).toDGModule.HomologyVanishes n := by
  obtain ⟨z, rfl⟩ := exists_ofReductionPoint_eq z inferInstance
  refine homologyVanishes_of_localisations fun p => ?_
  obtain ⟨g, w, c, f, hg, hloc, hs, hd, ho, hc, ⟨φ⟩⟩ :=
    exists_localisation_domain_chart ((range_ofReductionPoint z).ge.trans hz) p
  exact ⟨g, (ofReductionPoint X).obj w, (ofReductionPoint X).map f, hg, hloc,
    forall_homologyVanishes_of_edge F ((nerve.edgeMk ((ofReductionPoint X).map φ)).map
      (toDgPoints (schemePrestack X))) (hF c hs hd ho hc) n⟩

/-- **Bounds by the dimension at open charts hold at all quasi-finite smooth points.** -/
theorem homologyVanishes_of_openCharts [IsAlgClosed k] {s : ℤ}
    (hF : ∀ (c : ReductionPoint X) (a : ℕ), Algebra.Smooth k c.1.obj → IsDomain c.1.obj →
      IsOpenImmersion c.2.left → Set.range c.2.left ⊆ U → ringKrullDim c.1.obj = a →
        ∀ n : ℤ, s - a < n → ∀ i,
        ((valueTuple (schemePrestack X).deRham F (dgPoint ((ofReductionPoint X).obj c))).obj
          i).toDGModule.HomologyVanishes n)
    [Algebra.Smooth k z.alg] [IsDomain z.alg]
    (hfin : HasFiniteRationalFibres (schemePrestack X) z.pt) {b : ℕ}
    (hb : ringKrullDim z.alg = b) {n : ℤ} (hn : s - b < n) :
    ∀ i, ((valueTuple (schemePrestack X).deRham F (dgPoint z)).obj
      i).toDGModule.HomologyVanishes n := by
  obtain ⟨z, rfl⟩ := exists_ofReductionPoint_eq z inferInstance
  refine homologyVanishes_of_localisations fun p => ?_
  obtain ⟨g, w, c, f, hg, hloc, hs, hd, ho, hc, ⟨φ⟩⟩ :=
    exists_localisation_domain_chart ((range_ofReductionPoint z).ge.trans hz) p
  refine ⟨g, (ofReductionPoint X).obj w, (ofReductionPoint X).map f, hg, hloc, ?_⟩
  let A : CommAlgCat.{u} k := z.1.obj
  let L : CommAlgCat.{u} k := w.1.obj
  let _ : Algebra A L := f.1.hom.hom.toRingHom.toAlgebra
  have : IsLocalization.Away g L := hloc
  have : IsScalarTower k A L := .of_algebraMap_eq fun x => (f.1.hom.hom.commutes x).symm
  have hA : Algebra.Smooth k A := ‹_›
  have hA' : IsDomain A := ‹_›
  have : Algebra.Smooth A L := .of_isLocalization_Away g
  have hL : Algebra.Smooth k L := .comp k A L
  have hg0 : g ≠ 0 := fun h => hg (h ▸ zero_mem _)
  let e := (IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) L).toRingEquiv
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)
  have hL' : IsDomain L := e.symm.toMulEquiv.isDomain _
  have hLb : ringKrullDim L = b :=
    (ringKrullDim_eq_of_ringEquiv e).symm.trans ((ringKrullDim_away (k := k) A hg0).trans hb)
  have : Epi ((ofReductionPoint X).map f).alg := epi_of_isLocalization_away _ g hloc
  have hws : Algebra.Smooth k ((ofReductionPoint X).obj w).alg := hL
  have hwd : IsDomain ((ofReductionPoint X).obj w).alg := hL'
  have hcs : Algebra.Smooth k ((ofReductionPoint X).obj c).alg := hs
  have hcd : IsDomain ((ofReductionPoint X).obj c).alg := hd
  obtain ⟨a, ha⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := c.1.obj)
  exact homologyVanishes_of_finite_rationalFibres ((ofReductionPoint X).map φ)
    (finite_rationalFibre ((ofReductionPoint X).map f) ((ofReductionPoint X).map φ) hfin)
    ha hLb (hF c a hs hd ho hc ha) hn

end SatakeTheory

end
