import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.CoconnectiveTarget

/-!
# Crystals on a curve without maps to coconnective ones

A crystal on a curve without maps to the crystals with coconnective values is connective at the
points of finite type: locally there is an étale coordinate, where a test object exists, and its
pushforward to the curve has coconnective values.

## Main results

* `SatakeTheory.HeckeUnit.isConnectiveAt_of_leftOrthogonal`
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open LanglandsSpectral (constantsMap)

noncomputable section

namespace SatakeTheory.HeckeUnit

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **The spectrum of a smooth algebra onto an open is a chart**, with the point of the spectrum
as crystal point. -/
theorem exists_chart_of_iso {W : X.left.Opens} {O : CommAlgCat.{u} k}
    (i : (algSpec (CommRingCat.of k)).obj (op O) ⟶ openOver W) [IsIso i] [Algebra.Smooth k O]
    {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsConnectiveAt ((underlyingPullback (openDeRham W)).app _ F)
      (reductionPoint (G := (Scheme.schemePoints (CommRingCat.of k)).obj (openOver W)) i)) :
    ∃ c : ReductionPoint X, Algebra.FormallySmooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      Set.range c.2.left = W ∧ IsConnectiveAt F ((ofReductionPoint X).obj c) := by
  have : IsReduced O := Algebra.Smooth.isReduced_of_field k
  let π := (CommAlgCat.toReduction k).app O
  have hπ : Function.Bijective π.hom :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical O))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero O)), Ideal.Quotient.mk_surjective⟩
  have : IsIso π := (ConcreteCategory.isIso_iff_bijective π).2 hπ
  let S := (Scheme.schemePoints (CommRingCat.of k)).obj X
  refine ⟨⟨⟨O, inferInstanceAs (Algebra.FiniteType k O)⟩, S.map π (i ≫ openι W)⟩,
    inferInstanceAs (Algebra.FormallySmooth k O), ?_, ?_, ?_⟩
  · change IsOpenImmersion (((algSpec (CommRingCat.of k)).map π.op).left ≫ i.left ≫ W.ι)
    have : IsIso ((algSpec (CommRingCat.of k)).map π.op).left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map π.op)))
    have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
    infer_instance
  · change Set.range (((algSpec (CommRingCat.of k)).map π.op).left ≫ i.left ≫ W.ι) = _
    have : IsIso ((algSpec (CommRingCat.of k)).map π.op).left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map π.op)))
    have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
    rw [← Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Surjective.surj (f := ((algSpec (CommRingCat.of k)).map π.op).left ≫
        i.left)), Set.image_univ, Scheme.Opens.range_ι]
  · let α := (Scheme.schemePoints (CommRingCat.of k)).map (openι W)
    have hα := NatTrans.naturality_apply α (π ≫ (resolvedReductionIso k).inv.app O) i
    have hc : (mapPoints (ClassicalPrestack.ofFunctorMap α)).obj (reductionPoint i) =
        (ofReductionPoint X).obj ⟨⟨O, inferInstanceAs (Algebra.FiniteType k O)⟩,
          S.map π (i ≫ openι W)⟩ :=
      congrArg (fun x => (⟨O, Functor.elementsMk S ((resolvedReduction k).obj O) x, rfl⟩ :
        CrystalPoint (schemePrestack X))) (hα.trans (Functor.map_comp_apply S _ _ _))
    rw [← hc]
    intro a n hn
    revert a
    exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      (valueTuple_pullback_deRhamMap (ClassicalPrestack.ofFunctorMap α) F (reductionPoint i))).mp
        fun a => h a n hn

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [IsIntegral X.left]
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
  (h : ∀ C : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌,
    HasCoconnectiveValues C → Subsingleton (hoObj F ⟶ hoObj C))

include hT h in
/-- Near each point there is a chart where the crystal is connective. -/
theorem exists_chart_isConnectiveAt (x : X.left) :
    ∃ c : ReductionPoint X, Algebra.FormallySmooth k c.1.obj ∧ IsOpenImmersion c.2.left ∧
      x ∈ Set.range c.2.left ∧ IsConnectiveAt F ((ofReductionPoint X).obj c) := by
  obtain ⟨W, hW, hx, g, hg, hge⟩ := LanglandsSpectral.exists_etaleCoordinate x
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : IsIntegral (openOver W).left := inferInstanceAs (IsIntegral W)
  have : IsAffine (openOver W).left := hW
  have : QuasiCompact (openOver W).hom := inferInstance
  have : SmoothOfRelativeDimension 1 (openOver W).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ X.hom))
  obtain ⟨R, adj, _, _, hR⟩ := exists_openDeRham_pushforward hT hW
  obtain ⟨O, i, hi, G, hG, hF⟩ := exists_coconnective_target hT hW hg hge
    ((sheafPullback (openDeRham W)).obj (hoObj F))
  have hsub : Subsingleton ((sheafPullback (openDeRham W)).obj (hoObj F) ⟶ G) := by
    exact @Equiv.subsingleton _ _ (adj.homEquiv (hoObj F) G) (h _ (hG.pushforward adj (hR G)))
  have : Algebra.Smooth k O := by
    have := SmoothOfRelativeDimension.smooth (n := 1) (openOver W).hom
    have hs : Smooth ((algSpec (CommRingCat.of k)).obj (op O)).hom := by
      rw [← Over.w i]
      have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
      infer_instance
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hs)
  obtain ⟨c, hs, hc, hrange, hconn⟩ := exists_chart_of_iso i (hF hsub)
  exact ⟨c, hs, hc, hrange.ge hx, hconn⟩

include hT h in
/-- **A crystal on a curve without maps to the crystals with coconnective values is connective at
points of finite type.** -/
theorem isConnectiveAt_of_leftOrthogonal (z : ReductionPoint X) :
    IsConnectiveAt F ((ofReductionPoint X).obj z) := by
  refine isConnectiveAt_of_localisations fun p => ?_
  obtain ⟨g, w, c, f, hg, hloc, hc, ⟨φ⟩⟩ :=
    exists_localisation_chart (exists_chart_isConnectiveAt hT h) z p
  exact ⟨g, (ofReductionPoint X).obj w, (ofReductionPoint X).map f, hg, hloc, fun a n hn =>
    connective_valueTuple_of_edge F (isCoCartesianFibration_moduleFamilyProj k)
      ((nerve.edgeMk ((ofReductionPoint X).map φ)).map (toDgPoints _)) hc a n hn⟩

end SatakeTheory.HeckeUnit
