import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartTarget
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ConnectiveLocal
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.ChartArrows

/-!
# Crystals with coconnective values

Crystals on a scheme without homology in positive degrees at field points, and without homology in
degree zero at those that are not constant, are kept by pushforward from an affine open.  On an open
of a curve with étale coordinate there are enough of them to test connectivity at the chart.

## Main results

* `SatakeTheory.HeckeUnit.HasCoconnectiveValues.pushforward`: pushforward;
* `SatakeTheory.HeckeUnit.exists_coconnective_target`: the test objects.
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open LanglandsSpectral (constantsMap)

noncomputable section

namespace SatakeTheory.HeckeUnit

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- A crystal on a scheme has no homology in positive degrees at field points, and none in degree
zero at those that are not constant. -/
def HasCoconnectiveValues (C : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prop :=
  ∀ w : CrystalPoint (schemePrestack X), IsField w.alg → ∀ n : ℤ,
    (0 < n ∨ 0 ≤ n ∧ ∀ x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k k),
      w.pt.2 ≠ ((Scheme.schemePoints (CommRingCat.of k)).obj X).map
        (CommAlgCat.ofHom (Algebra.ofId k w.pt.1)) x) →
    ∀ a, ((valueTuple (schemePrestack X).deRham C (dgPoint w)).obj a).toDGModule.HomologyVanishes n

/-- Coconnective values pass along isomorphisms. -/
theorem HasCoconnectiveValues.of_iso
    {C D : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj C ≅ hoObj D)
    (hD : HasCoconnectiveValues D) : HasCoconnectiveValues C := fun w hw n hn =>
  (forall_homologyVanishes_iff_of_iso (algebra_dgPoint w)
    ((SSet.hoFunctor.map (pointValue (algebra_dgPoint w))).toFunctor.mapIso e) n).2 (hD w hw n hn)

omit [CharZero k] in
/-- Homology vanishes in equal tuples. -/
private theorem homologyVanishes_of_eq {T T' : SemifreeTuple k} {n : ℤ} (h : T = T')
    (hT : ∀ a, (T.obj a).toDGModule.HomologyVanishes n) :
    ∀ a, (T'.obj a).toDGModule.HomologyVanishes n :=
  h ▸ hT

/-- The values of the pullback of a crystal, in the homotopy category. -/
private theorem valueTuple_sheafPullback {Y Z : ClassicalPrestack k}
    {Φ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {f : Y.deRham ⟶ Z.deRham}
    (hf : f = ClassicalPrestack.deRhamMap Φ) (C : qcohHo.obj (op Z.deRham)) (w : CrystalPoint Y) :
    valueTuple Y.deRham ((sheafPullback f).obj C).as.as (dgPoint w) =
      valueTuple Z.deRham C.as.as (dgPoint ((mapPoints Φ).obj w)) := by
  subst hf
  exact valueTuple_pullback_deRhamMap Φ C.as.as w

/-- **Pushforward from an open keeps coconnective values** when it has none outside the open. -/
theorem HasCoconnectiveValues.pushforward {W : X.left.Opens}
    {R : qcohHo.obj (op (schemePrestack (openOver W)).deRham) ⥤
      qcohHo.obj (op (schemePrestack X).deRham)} (adj : sheafPullback (openDeRham W) ⊣ R) [R.Full]
    [R.Faithful] {G : qcohHo.obj (op (schemePrestack (openOver W)).deRham)}
    (hR : ∀ w : CrystalPoint (schemePrestack X), IsField w.alg →
      w.pt.2 ∉ (Scheme.pointsIn X W).obj w.pt.1 → ∀ (n : ℤ) a,
        ((valueTuple (schemePrestack X).deRham (R.obj G).as.as (dgPoint w)).obj
          a).toDGModule.HomologyVanishes n)
    (hG : HasCoconnectiveValues G.as.as) : HasCoconnectiveValues (R.obj G).as.as := by
  intro w hw n hn
  by_cases hmem : w.pt.2 ∈ (Scheme.pointsIn X W).obj w.pt.1
  swap
  · exact hR w hw hmem n
  obtain ⟨L, ⟨P, x⟩, hp⟩ := w
  obtain ⟨y, rfl⟩ := (mem_pointsIn_iff_exists W (a := P) x).1 hmem
  let w' : CrystalPoint (schemePrestack (openOver W)) := ⟨L, Functor.elementsMk _ P y, hp⟩
  let α := (Scheme.schemePoints (CommRingCat.of k)).map (openι W)
  have h := hG w' hw n (hn.imp_right fun h => ⟨h.1, fun x' hx' => h.2 (α.app _ x') ?_⟩)
  · have hnat := NatTrans.naturality_apply α (CommAlgCat.ofHom (Algebra.ofId k P)) x'
    exact (congrArg (α.app P) hx').trans hnat
  let e : (sheafPullback (openDeRham W)).obj (R.obj G) ≅ G := asIso (adj.counit.app G)
  have he := (forall_homologyVanishes_iff_of_iso (algebra_dgPoint w')
    ((SSet.hoFunctor.map (pointValue (algebra_dgPoint w'))).toFunctor.mapIso e) n).2 h
  exact homologyVanishes_of_eq (valueTuple_sheafPullback (Y := schemePrestack (openOver W))
    (Z := schemePrestack X) (Φ := ClassicalPrestack.ofFunctorMap α) rfl (R.obj G) w') he

variable [IsAlgClosed k]

/-- **A crystal on an affine open with étale coordinate maps to one with coconnective values, and
is connective if there is only one such map.** -/
theorem exists_coconnective_target (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : X.left.Opens} [IsIntegral (openOver W).left] [QuasiCompact (openOver W).hom]
    [SmoothOfRelativeDimension 1 (openOver W).hom] (hW : IsAffineOpen W)
    {g : MvPolynomial (Fin 1) k →+* Γ(X.left, W)} (hg : g.comp MvPolynomial.C = constantsMap W)
    (hge : g.Etale) (F : qcohHo.obj (op (schemePrestack (openOver W)).deRham)) :
    ∃ (O : CommAlgCat.{u} k) (i : (algSpec (CommRingCat.of k)).obj (op O) ⟶ openOver W)
      (_ : IsIso i) (G : qcohHo.obj (op (schemePrestack (openOver W)).deRham)),
      HasCoconnectiveValues G.as.as ∧ (Subsingleton (F ⟶ G) → IsConnectiveAt F.as.as
        (reductionPoint (G := (Scheme.schemePoints (CommRingCat.of k)).obj (openOver W)) i)) := by
  obtain ⟨O, i, t, hi, ht⟩ := exists_algSpec_iso_of_etale hW hg hge
  obtain ⟨α, hα⟩ := exists_coordinate_eq (bijective_schemePoints_map i) t
  obtain ⟨q, τ, -, hq, hτ⟩ := exists_lineToDeRham (k := k)
  obtain ⟨z, hz, hzc⟩ := exists_isStronglyInitial_chart hT (bijective_schemePoints_map i) α
    (hα.symm ▸ ht) hq hτ
  obtain ⟨G, hG, hF⟩ := exists_coconnective_target_of_chart τ hq hτ _ hz hzc F
  have hcharts := fun (c : ReductionPoint (openOver W)) (hs : Algebra.Smooth k c.1.obj)
    (hc : IsOpenImmersion c.2.left) a (n : ℤ) (hn : 0 ≤ n) =>
      homologyVanishes_chart i (fun a => hG a n hn) hs hc a
  refine ⟨O, i, hi, G, fun w hw n hn => ?_, hF⟩
  rcases hn with hn | ⟨hn, hw'⟩
  · exact homologyVanishes_of_coconnective_charts hcharts w hw hn
  · exact homologyVanishes_of_coconnective_charts_of_not_constant hcharts w hw hw' hn

end SatakeTheory.HeckeUnit
