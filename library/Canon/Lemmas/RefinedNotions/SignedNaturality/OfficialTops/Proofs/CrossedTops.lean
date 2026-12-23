/-
Top generators over the integers of two families that cross once apart from lenses.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.CrossedWindings
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.SignedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ExchangedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SingleTops
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.LensPoints
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.SubordinateClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTop

/-!
# Top generators over the integers of two families that cross once

Let two families of circles be in subordinate position with one meridian.  From the point with the
upper corners in all lenses run discs to the point with one other corner, in the two lenses of one
band.  Their signs cancel, for the absolute signs and for all others with a hat top.  So a system of
orientations with a top generator over the integers has the absolute signs, up to signs of the
points.

## Main results

* `RefinedNotions.SignedNaturality.even_degree_of_isOnceCrossed`: the windings round the circles that
  have a band.
* `RefinedNotions.SignedNaturality.exists_isHatTop_of_hasSubordinatePosition`: the absolute signs.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Bruschlinsky FurtherTheory.FloerNaturality
open FurtherProofs.ContactClass
open FurtherProofs.FloerNaturality hiding zeroPart
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {m : Fin D.k} {i j : Fin N}
  {hij : i ≠ j} [Fact (1 ≤ (3 : ℝ≥0∞))] {J : D.PathOn}

/-- **The windings are even** round the circles that have a band, when the families have hat tops
for the absolute signs and for the twisted ones. -/
theorem even_degree_of_isOnceCrossed (hk : D.k = 1) (hadm : (D.pair i j hij).IsAdmissible)
    {n : ℕ} {σ : Equiv.Perm (Fin D.d)} {l : Fin D.d} {em : Fin n → Fin D.d}
    {H : Fin n → ℝ × ℝ → D.Surface} (hH : IsOnceCrossed (D.pair i j hij) σ l em H)
    (ht : HasIntegralTop (D.pair i j hij) m) (hJ : Δ.IsRegularPath 3 i j hij J)
    {W : C(D.Surface, Circle)}
    (hs : ((absoluteRule _ _).twist (classTwist W {D.curve i})).HasHatTop m i j J) (k : Fin n) :
    Even (degree ⟨D.curve i (em k), (D.isCurveFamily_curve i).continuous _⟩ (cls W)) := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have := (D.pair i j hij).finite_generator
  by_contra hW
  rw [Int.not_even_iff_odd] at hW
  obtain ⟨T, hT, hq, hq', hd, hcl, hch, hflip, θ, h0, huniq⟩ := hH.exists_lensTable hk
  have hne : ∀ c ∉ range Sum.inl, ∀ j, T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hq']
  have hidx := fun {x y : D.Generator i j} {φ μ n} => index_eq_lowerCount (D := D.pair i j hij)
    (x := x) (y := y) (φ := φ) (μ := μ) (n := n) Sum.inl_injective hq hne hk hch m
  have htor : ∀ x, x ∈ torsionGenerators D m i j := fun x φ μ n hμ hn => by
    simpa using hidx hμ hn
  -- a generic path
  obtain ⟨R, ⟨hR, hodd⟩, hcyc⟩ := (((Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hij).and_of_compactSpace (holdsForGenericPath_oddLenses_of_flat
      Sum.inl_injective hq hne hk subset_rfl (fun x y φ f _ h0 p hp => by
        obtain ⟨m', rfl⟩ := hp
        exact h0 m') hch hd hcl (Δ.pairData i j hij))).and_of_compactSpace
          (holdsForGenericPath_count_eq_zero Sum.inl_injective hq hne hk hch hd hcl
            (Δ.pairData i j hij) m)).exists_path
  have hS : IsDiscSetting (D.pair i j hij) .hat (torsionGenerators D m i j) :=
    ⟨isClassClosed_torsionGenerators m hij, FlavourLevels.hasDomainAntichain_of_isAdmissible hadm _,
      fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)⟩
  have hcount : ∀ (χ : ClassCharacter D.Surface D.d) (x : D.Generator i j),
      (((absoluteRule _ _).twist χ).discs m R θ x : ZMod 2) =
        DiscLevels.count (D.curve i) (D.curve j) (D.w m) R θ x 0 := fun χ x =>
    (intCast_discs hk χ hR (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) (mem_univ θ)
      (mem_univ x)).trans (MinusTriangle.levelCount_zero (D.pair i j hij).w m R θ x)
  -- the upper corners are a cycle for all signs with a hat top
  have key : ∀ χ : ClassCharacter D.Surface D.d, ((absoluteRule _ _).twist χ).HasHatTop m i j R →
      ∀ y : D.Generator i j, ((absoluteRule _ _).twist χ).discs m R θ y = 0 := by
    rintro χ ⟨s, hone, M, e, hM, hs⟩ y
    have hlow : ∀ x : D.Generator i j, M θ - M x = lowerCount T Sum.inl x.1 := fun x => by
      obtain ⟨φ, μ, n, hμ, hn⟩ := hone θ x (htor θ) (htor x)
      rw [hM θ x (htor θ) (htor x) φ μ n hμ hn, hidx hμ hn, h0]
      simp
    have e := DFunLike.congr_fun (hs.of_even (x := ⟨θ, htor θ⟩)
      (SignRule.shiftsDegree_differential hM hij)
      ((isLawful_twist_absoluteRule χ m).differential_differential hk hR hS) (fun x hx => by
        have := hlow x
        have : lowerCount T Sum.inl x.1.1 ≠ 0 := fun h => hx (Subtype.ext (huniq _ h))
        show M x.1 < M θ
        omega) fun x => by
          rw [SignRule.differential, matrixMap_single_apply, one_mul]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
            ((hcount χ x).trans (hcyc θ h0 x 0))).isFreeTop.map_eq_zero ⟨y, htor y⟩
    rwa [SignRule.differential, matrixMap_single_apply, one_mul] at e
  have e₁ := key 1 (by
    rw [SignRule.twist_one]
    exact ht.hasHatTop_of_isRegularPath hk hS hR)
  have e₂ := key _ (hs.of_isRegularPath hk hS hJ hR)
  rw [SignRule.twist_one] at e₁
  -- the point with one other corner
  obtain ⟨y, hy⟩ := (hflip θ k).2 (Multiset.count_pos.1 (by
    have := (hch θ).2 k
    have := Finset.sum_eq_zero_iff.1 h0 k (Finset.mem_univ _)
    omega))
  have hspread : ∀ s, T.spread (Pi.single (k, s) 1) =
      (bandLenses (H k) s).indicator (1 : D.Surface → ℤ) := fun s => by
    rw [← (hT (k, s)).1]
    ext p
    by_cases hp : ∃ c, p ∈ T.region c
    · obtain ⟨c, hc⟩ := hp
      rw [T.spread_apply _ hc, Pi.single_apply]
      split_ifs with h
      · exact (indicator_of_mem (h ▸ hc) (1 : D.Surface → ℤ)).symm
      · exact (indicator_of_notMem (fun h' => h (T.region_eq hc h')) _).symm
    · rw [RegionTable.spread, dif_neg hp, indicator_of_notMem fun h => hp ⟨_, h⟩]
  refine not_four_dvd_sub_of_lenses (D := D.pair i j hij) (σ := absoluteRule _ _)
    (χ := classTwist W {D.curve i}) (m := m) (J := R) (θ := θ) (y := y)
    (f := fun s => (bandLenses (H k) s).indicator 1) (isUnit_absoluteRule_disc hR)
    (disc_classTwist_eq_iff (D := D.pair i j hij) (isLensFamily_of_isOnceCrossed hH) (hH.core k) hk
      (circleSum_single_mem_windingSpan hH k) (mem_singleton _) (upper_notMem (D.pair i j hij)) hW)
    (fun t => ?_) (fun s => ?_) ⟨0, (congrArg₂ _ (e₁ y) (e₂ y))⟩
  · obtain ⟨⟨k', s⟩, h₁, h₂⟩ := FloerTheory.NegativeDefinite.exists_isDomain_lens Sum.inl_injective hq
      hne hk hch (Δ.pairData i j hij) hR.path t
    obtain rfl := FloerTheory.NegativeDefinite.eq_of_isFlip Sum.inl_injective h₁ hy
    exact ⟨s, by convert h₂; exact (hspread s).symm⟩
  · convert hodd θ y k s hy using 1
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtype
      (q := fun t : Degeneration.Disc (D.curve i) (D.curve j) R θ y =>
        FloerAnalysis.IsDomain (range ∘ D.curve i) (range ∘ D.curve j) t.1.1
          ((bandLenses (H k) s).indicator 1)) fun {t} ht =>
            (ht _ ((D.pair i j hij).w_notMem m) 0).2 ?_).trans
              (Equiv.subtypeEquivRight fun t => ?_))
    · rw [← hspread]
      exact (T.spread_eq_zero _ (mem_range_self m)
        (mem_connectedComponentIn ((D.pair i j hij).w_notMem m))).symm
    · rw [← hspread]
      convert Iff.rfl

/-- **Top generators over the integers are hat tops** for the absolute signs, up to signs of the
points, when the families are in subordinate position with one meridian. -/
theorem exists_isHatTop_of_hasSubordinatePosition (hk : D.k = 1)
    (hadm : (D.pair i j hij).IsAdmissible)
    (hs : HasSubordinatePosition (D.curve i) (D.curve j) (D.w m) 1)
    {o : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (hθ : IsIntegralTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Δ.marked o J θ) :
    ∃ q, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) o 1 (torsionGenerators D m i j) q ∧
        (absoluteRule _ _).IsHatTop m J (zeroPart m q θ) := by
  have hJ : Δ.IsRegularPath 3 i j hij J := FurtherProofs.OpenBook.isRegularPath_of_isTransverse Δ
    (by norm_num) ENNReal.ofNat_ne_top hij hθ.1.1.1 hθ.1.2
  obtain ⟨W, ε, h⟩ := exists_hasAbsoluteSigns (D := D.pair i j hij) (A := Δ.pairData i j hij) hk o
    (ha := isSmoothFamily_curve D i) (hb := isSmoothFamily_curve D j)
    (G := torsionGenerators D m i j) fun x hx y hy => ⟨(hθ.2.1 x y hx hy).choose⟩
  have htop := isHatTop_zeroPart hk hij hadm h hθ
  obtain ⟨x⟩ : Nonempty (torsionGenerators D m i j) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    obtain ⟨-, _, _, -, ht⟩ := htop
    exact one_ne_zero (ht.isFreeTop.eq_zero_of_smul_mem_range (1 : ℤ) ⟨0, Subsingleton.elim _ _⟩)
  obtain ⟨n, σ, l, em, H, hH⟩ := exists_isOnceCrossed (B := D.pair i j hij) hk m hs
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1).2 x.2)
  refine exists_isHatTop_zeroPart_of_even hk hij hadm h (fun L hL => ?_) hθ
  obtain ⟨p, hp, rfl⟩ := exists_circleSum_eq_of_mem_inf hH hL
  rw [FloerTheory.AbsoluteGrading.circleSum, LinearMap.sum_apply]
  refine Finset.even_sum _ fun r _ => ?_
  rcases eq_or_ne r l with rfl | hr
  · simp [hp]
  · obtain ⟨k, rfl⟩ := (hH.exists_iff r).2 hr
    exact (even_degree_of_isOnceCrossed hk hadm hH (holds_of_hasSubordinatePosition
      isKeptByHandles_hasIntegralTop isKeptByChanges_hasIntegralTop hk hadm m hs) hJ
      ⟨_, htop⟩ k).mul_left _

end RefinedNotions.SignedNaturality
