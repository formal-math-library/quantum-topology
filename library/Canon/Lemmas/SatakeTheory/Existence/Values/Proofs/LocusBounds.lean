import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow
import Canon.Lemmas.SatakeTheory.Values.Proofs.LiftedCharts
import Canon.Lemmas.SatakeTheory.Values.Proofs.Supports
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts
import Canon.Lemmas.SatakeTheory.Values.RationalPoints

/-!
# Bounds of supported crystals on covers of their support

Let a morphism of prestacks in groupoids cover a closed locus, smooth locally.  A crystal that
vanishes off the locus has homology bounded at smooth charts as soon as its pullback has, and
conversely if rational points with one image are isomorphic.  Smaller supports are seen there too.

## Main results

* `SatakeTheory.HasChartBound.pullback`: bounds pass to pullbacks.
* `SatakeTheory.hasChartBound_of_pullback`, `SatakeTheory.isSupportedIn_of_pullback`: bounds and
  supports of supported crystals are seen on covers.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory) {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}

/-- **Bounds at charts pass to pullbacks** along maps that are injective on rational points. -/
theorem HasChartBound.pullback [IsAlgClosed k]
    (hΦ : ∀ b b' : E.obj, Nonempty (E.p.obj b ≅ CommAlgCat.of k k) →
      Nonempty (Φ.obj b ≅ Φ.obj b') → Nonempty (b ≅ b'))
    (h : HasChartBound P s F) :
    HasChartBound E s ((ClassicalPrestack.dmodPullback Φ).app _ F) := fun d _ hz n hn =>
  valueVanishes_pullback Φ (fun _ => hasFiniteRationalFibres_obj Φ hΦ)
    (fun z hz => h d z hz n hn) hz

/-- Supports depend on rational points only, and can be enlarged. -/
theorem isSupportedIn_mono [IsAlgClosed k] {Z Z' : Set P.obj}
    (hZ : ∀ b ∈ Z, Nonempty (P.p.obj b ≅ CommAlgCat.of k k) → b ∈ Z') (h : IsSupportedIn P F Z) :
    IsSupportedIn P F Z' := fun d y hy hav =>
  h d y hy fun b hb hb' => hav b (hZ b hb hb') hb'

variable {S O : Set P.obj}

/-- Crystals with zero values over a set have no homology there. -/
theorem homologyVanishes_of_mem_zeroCrystals (hF : F ∈ zeroCrystals P O)
    {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} (hy : ClassicalPrestack.classicalPointAt y ∈ O)
    (n : ℤ) : ∀ i, ((valueTuple P.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  simp only [zeroCrystals, Set.mem_ofPred_eq] at hF
  have hy' : y ∈ dgPointsIn (Y := P.deRham) (Kashiwara.deRhamSet P O) := hy
  exact homologyVanishes_of_mem_zeroSections hF hy' n

/-- The point under the dg point of a point. -/
theorem classicalPointAt_dgPoint (z : CrystalPoint P) :
    ClassicalPrestack.classicalPointAt (dgPoint z) = z.pt :=
  congrArg nerveEquiv (classicalPoints_dgPoint z)

variable (hcut : CutOut P S O) (hΦ : CoversLocus Φ S) (hF : F ∈ zeroCrystals P O)

include hcut hΦ hF

/-- Points over domains of finite type see no values of a supported crystal, or lift to the cover
after an extension. -/
theorem homologyVanishes_or_exists_lift {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a) :
    (∀ (w : CrystalPoint P) (φ : a ⟶ w.pt), IsField w.alg → Function.Injective (P.p.map φ).hom →
      ∀ n i, ((valueTuple P.deRham F (dgPoint w)).obj i).toDGModule.HomologyVanishes n) ∨
    ∃ (c : E.obj) (n : a ⟶ Φ.obj c), IsDomain (E.p.obj c) ∧ Algebra.FiniteType k (E.p.obj c) ∧
      HasFiniteRationalFibres E c ∧ ringKrullDim (E.p.obj c) = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map n).hom := by
  by_cases ha : a ∈ S
  · obtain ⟨b, m, hm, q, hq⟩ := hΦ.exists_smooth a ha inferInstance ⊥
    exact Or.inr (exists_quasiFinite_lift Φ hdom hft hfin m
      (.of_finitePresentation hm.finitePresentation) (congrArg PrimeSpectrum.asIdeal hq))
  obtain ⟨t, ht⟩ := hcut a inferInstance
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ t, x ≠ 0 := by
    by_contra! h0
    exact ha ((ht a (𝟙 a) inferInstance).1.2 fun x hx => by rw [h0 x hx, map_zero])
  refine Or.inl fun w φ hw hφ n => homologyVanishes_of_mem_zeroCrystals hF ?_ n
  rw [classicalPointAt_dgPoint]
  let _ : Field w.alg := hw.toField
  have hw' : IsField (P.p.obj w.pt) := (CommAlgCat.algEquivOfIso (eqToIso w.p_pt ≪≫
    resolvedReductionOfReduced (k := k) w.alg)).toMulEquiv.isField hw
  have := hw'.isDomain
  obtain ⟨y, hy⟩ := hw'.mul_inv_cancel ((map_ne_zero_iff _ hφ).2 hx0)
  exact (ht w.pt φ inferInstance).2.2 (Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨x, hx, rfl⟩) (.of_mul_eq_one y hy))

/-- **Bounds of supported crystals are seen on covers of the locus.** -/
theorem hasChartBound_of_pullback [IsAlgClosed k]
    (h : HasChartBound E s ((ClassicalPrestack.dmodPullback Φ).app _ F)) : HasChartBound P s F :=
  fun _ _ hz _ hn => valueVanishes_of_lifts F s (fun _ hdom hft hfin =>
    (homologyVanishes_or_exists_lift Φ hcut hΦ hF hdom hft hfin).imp_right
      fun ⟨c, n, h₁, h₂, h₃, h₄, h₅⟩ => ⟨E, Φ, c, n, h₁, h₂, h₃, h₄, h₅, h⟩) hz hn

/-- **Supports of supported crystals are seen on covers of the locus.** -/
theorem isSupportedIn_of_pullback [IsAlgClosed k] {Z : Set P.obj}
    (h : IsSupportedIn E ((ClassicalPrestack.dmodPullback Φ).app _ F) (Φ.obj ⁻¹' Z)) :
    IsSupportedIn P F Z :=
  isSupportedIn_of_lifts F fun _ hdom hft hfin hZ =>
    (homologyVanishes_or_exists_lift Φ hcut hΦ hF hdom hft hfin).imp_right
      fun ⟨c, n, h₁, h₂, h₃, _, h₅⟩ => ⟨E, Φ, _, c, n, h₁, h₂, h₃, fun b hb ⟨e⟩ =>
        ⟨fun ψ => (hZ (Φ.obj b) hb ⟨eqToIso (Φ.w_obj b) ≪≫ e⟩).false (n ≫ Φ.map ψ)⟩, h₅, h⟩

end SatakeTheory

end
