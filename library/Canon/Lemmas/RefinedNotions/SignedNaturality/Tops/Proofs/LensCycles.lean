/-
The signs of the discs in the lenses of bands cancel.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.LensPolygons
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.NicePolygons
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence

/-!
# Cycles of lenses

Let the upper circles be graphs over lower ones in bands, so that the discs of index one that avoid
the basepoint are in lenses.  Coordinate systems of orientations give the two lenses of a band
opposite signs.  So near the complex structure a point that is a cycle modulo two is a cycle.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_finsum_diskSign_eq_zero`: the signs cancel.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy FloerAnalysis.Degeneration FarFloer.Signs
open FloerTheory FloerTheory.TwistedInfinity
open LensTable (IsBandChoice)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

/-- **The signs of the discs in lenses cancel** near the complex structure, where they cancel modulo
two. -/
theorem exists_nhds_finsum_diskSign_eq_zero (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) {l : ι → Fin D.d}
    {G : ι → ℝ × ℝ → D.Surface}
    (hl : IsLensFamily (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) G)
    (hlow : ∀ i, range (D.lower (l i)) = range fun u => G i (u, 0))
    (hup : ∀ i, range (D.upper (l i)) = range fun u => G i (u, lensHeight u))
    (hreg : ∀ c, T.region c = bandLenses (G c.1) c.2) (A : AnalyticData D) {o : TamedSystem D}
    (ho : IsCoordinateSystem o) (θ : D.Generator) (m : Fin D.k) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J ∈ V, A.IsPath J →
        (∀ y (t : Disc D.lower D.upper J θ y),
          IsUnit (o.diskSign (x := θ) (y := y) J t.1.1 t.2.1)) →
        ∀ y, D.hatDifferential J (Finsupp.single θ 1) y = 0 →
          ∑ᶠ t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0,
            o.diskSign (x := θ) (y := y) J t.1.1.1 t.1.2.1 = 0 := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) J} := fun P h => isTamedPath_of_isPath h
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram hinj he hne
  obtain ⟨V, hV, hVJ⟩ := NegativeDefinite.exists_lensDiscs hinj he hne hk hchoice A θ m
  have := D.finite_generator
  obtain ⟨W, hW, hWJ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (eventually_all.2
    fun y : D.Generator => eventually_all.2 fun c : ι × Bool =>
      FarFloer.Sutured.eventually_diskSign_eq_polygonSign (P := toBasedDiagram D) (toBasedData A)
        hnice θ y (T.spread (Pi.single c 1)))
  refine ⟨V ∩ W, inter_mem hV hW, fun J hJ hJp hunit y heven => ?_⟩
  obtain ⟨c, hcinj, hc⟩ := hVJ J hJ.1 hJp y
  have : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) := .of_injective _ hcinj
  have := Fintype.ofFinite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)
  have hF0 : ∀ (c : ι × Bool) i, T.spread (Pi.single c 1) (D.w i) = 0 := fun c i =>
    T.spread_eq_zero _ (mem_range_self i) (mem_connectedComponentIn (D.w_notMem i))
  -- the signs of the discs are those of the lenses
  have hsign : ∀ t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0,
      o.diskSign (x := θ) (y := y) J t.1.1.1 t.1.2.1 =
        FarFloer.Sutured.polygonSign (toBasedData A) (restrictPaths o ht) θ y
          (T.spread (Pi.single (c t) 1)) := fun t => by
    refine (diskSign_eq_of_sign_eq (o := o) (o' := restrictPaths o ht) (ht hJp) hJp
      (fun _ _ _ _ => rfl) _).symm.trans (hWJ ⟨hJ.2, hJp⟩ y _ t.1.1.1 ?_
        (hc t).2 t.1.2.1 t.1.2.2 _)
    exact FarFloer.Based.isHatClass_of_isDomain (D := toBasedDiagram D) (hc t).2
      t.1.1.2 (hF0 _) (hc t).2
  refine (finsum_eq_sum_of_fintype _).trans (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (NegativeDefinite.sum_lensSigns_eq_zero ?_ (fun t => (c t).2) hcinj _
      (fun t => hunit y t.1) 1 fun a b ha hb => ?_))
  · simp
  · rw [← ZMod.natCast_eq_zero_iff_even, ← Nat.card_eq_fintype_card]
    exact (DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (D.w_notMem m) le_rfl inferInstance).symm.trans
        ((MinusTriangle.levelCount_zero D.w m J θ y).symm.trans heven)
  -- the two lenses of the band
  set i := (c a).1
  have ha' : c a = (i, true) := Prod.ext rfl ha
  have hb' : c b = (i, false) :=
    Prod.ext (NegativeDefinite.eq_of_isFlip hinj (hc _).1 (hc _).1) hb
  have hval : ∀ (s : Bool) (q : D.Surface), T.spread (Pi.single (i, s) 1) q = 0 ∨
      T.spread (Pi.single (i, s) 1) q = 1 ∧ q ∈ T.region (i, s) := fun s q => by
    by_cases hq : ∃ r, q ∈ T.region r
    · obtain ⟨r, hr⟩ := hq
      rw [T.spread_apply _ hr]
      rcases eq_or_ne r (i, s) with rfl | hne
      · exact Or.inr ⟨Pi.single_eq_same .., hr⟩
      · exact Or.inl (Pi.single_eq_of_ne hne _)
    · exact Or.inl (dif_neg hq)
  have hφ : ∀ s, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper)
      (bif s then a.1.1.1 else b.1.1.1) (T.spread (Pi.single (i, s) 1)) := by
    rintro (_ | _)
    exacts [hb' ▸ (hc b).2, ha' ▸ (hc a).2]
  have hμ : ∀ s, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
      (bif s then a.1.1.1 else b.1.1.1) 1 := by
    rintro (_ | _)
    exacts [b.1.1.2, a.1.1.2]
  have hθy : θ ≠ y := fun h => by
    have := (hc a).1 (e (i, true))
    simp [h, i, hinj.eq_iff] at this
  have key := polygonSign_lenses A ho hl (hlow i) (hup i) hθy hφ hμ (fun s =>
    FarFloer.Based.Cells.isEmptyPolygon_of_index_one (D := toBasedDiagram D) hnice (hφ s) (hF0 _)
      (fun q _ => (hval s q).elim (fun h => h.ge) fun h => h.1.symm ▸ zero_le_one)
      (D.maslovIndex_eq_measures _ _ (hμ s) (hφ s)) rfl)
    (fun s q _ h => hreg (i, s) ▸ ((hval s q).resolve_left h).2) ht
  rw [hsign b, hb', key, ← ha', ← hsign a, mul_neg, neg_neg, Int.isUnit_mul_self (hunit y a.1)]

end RefinedNotions.SignedNaturality
