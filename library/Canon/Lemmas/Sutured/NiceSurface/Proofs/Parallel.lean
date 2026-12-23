/-
Parallel closed curves of a decomposing surface in `R(γ)`.
-/
import Canon.Lemmas.Sutured.NiceSurface.Proofs.Ends

/-!
# Parallel curves in `R(γ)`

Two boundary curves of a decomposing surface in a component of `R(γ)` are parallel if they bound an
annulus into which the positive normal of the surface points along exactly one of them.  This says
that an embedded annulus joins the two curves with their orientations.

## Main results

* `Sutured.NiceSurface.areParallel_iff`: two boundary curves of a decomposing surface are parallel
  exactly when an embedded annulus joins them with their orientations.
-/

open Set Function Filter Topology Manifold.BoundaryStatement
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.NiceSurface

open TraceClass GoodSurface Checks.CurveSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two simple closed curves with the same range differ by a homeomorphism of the circle. -/
theorem exists_homeomorph_of_range_eq {X : Type*} [TopologicalSpace X] {f g : Circle → X}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (h : range f = range g) :
    ∃ ψ : Circle ≃ₜ Circle, ∀ z, f z = g (ψ z) := by
  refine ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr h)).trans hg.toHomeomorph.symm, fun z => ?_⟩
  exact (congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f z, h ▸ mem_range_self z⟩)).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ) {v : M} {b b' : Circle → S.Surface}
  {e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v)}

/-- **The side on which an annulus leaves a boundary curve**: it is unique, and it is the positive
side exactly when the annulus preserves orientation, if it runs in the direction of the curve. -/
theorem exists_pointsInto_iff [cs : ChartedSpace E2 ((𝓡∂ 3).boundary M)]
    [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M)]
    {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary M)} (hcs : ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (he : IsEmbedding e) {ψ : Circle ≃ₜ Circle} (h0 : ∀ z, (e (z, 0) : M) = S.tube (b (ψ z), 0)) :
    ∃ ε : ℤˣ, (∀ σ, PointsInto S.tube (range fun z => S.tube (b z, 0))
        (range fun p => (e p : M)) σ ↔ σ = ε) ∧ (Circle.degree (ψ : C(Circle, Circle)) = 1 →
      (Surface.PreservesOrientationAt oB (annulusPoint e) (Complex.I / 2) ↔ ε = 1)) := by
  have hc := isTube S
  have hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v := fun z => by
    rw [← ψ.apply_symm_apply z, ← h0]
    exact (e _).2
  obtain ⟨u, hu, hub⟩ := exists_sideBand S hv hb hbV
  have h0' : ∀ z, e (z, 0) = u (ψ z, 0) := fun z => Subtype.ext (by rw [h0, hub, squeeze_zero])
  obtain ⟨η, K, ε, hη, hK, hε⟩ := exists_endBand hu he h0'
  refine ⟨ε, ?_, fun hψ => preservesOrientationAt_iff S hcs hoB hb hu hub he h0' hψ hη hK hε⟩
  have hopen : IsOpen (e '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}) := by
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_inter_boundary (M := M)
      ⟨fun p => (e p : M), continuous_subtype_val.comp e.continuous⟩
      (IsEmbedding.subtypeVal.comp he) (range_subset_iff.2 fun p =>
        surfaceR_subset_boundary (connectedComponentIn_subset _ _ (e p).2))
    convert hU.preimage (continuous_subtype_val (p := (· ∈ connectedComponentIn γ.surfaceR v)))
      using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hUe.superset ⟨p, hp, rfl⟩).1
    · intro hy
      obtain ⟨p, hp, hpy⟩ := hUe.subset ⟨hy, surfaceR_subset_boundary
        (connectedComponentIn_subset _ _ y.2)⟩
      exact ⟨p, hp, Subtype.ext hpy⟩
  have hin : PointsInto S.tube (range fun z => S.tube (b z, 0)) (range fun p => (e p : M)) ε := by
    obtain ⟨a, ha, hA⟩ := exists_forall_mem_range hu he hopen h0' hη hK hε
    rintro x ⟨z, hz⟩
    obtain rfl : b z = x := congrArg Prod.fst (hc.isOpenEmbedding.injective hz)
    refine ⟨squeeze a, squeeze_pos ha, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ := exists_squeeze_eq ⟨by linarith [ht.1], ht.2.trans (squeeze_mem a).2⟩
    have hs : 0 < s := strictMono_squeeze.lt_iff_lt.1 (squeeze_zero.trans_lt ht.1)
    have hε2 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
    have hε1 : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    obtain ⟨p, hp⟩ := hA (z, ((ε : ℤ) : ℝ) * s) (by
      show 0 < ((ε : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * s)
      rwa [← mul_assoc, hε2, one_mul]) (by
      show |((ε : ℤ) : ℝ) * s| < a
      rw [abs_mul, hε1, one_mul, abs_of_pos hs]
      exact strictMono_squeeze.lt_iff_lt.1 ht.2)
    exact ⟨p, by simp only [hp, hub, squeeze_units_mul]⟩
  have hout : ¬PointsInto S.tube (range fun z => S.tube (b z, 0)) (range fun p => (e p : M))
      (-ε) := by
    intro h
    obtain ⟨δ, hδ, h1⟩ := h (b 1) ⟨1, rfl⟩
    have hlim : Tendsto squeeze (𝓝 0) (𝓝 0) := by
      simpa [squeeze_zero] using isOpenEmbedding_squeeze.continuous.tendsto 0
    obtain ⟨s, ⟨hs, hsδ⟩, hs0⟩ := ((eventually_notMem_range hu he h0' hη hK hε 1).and
      ((hlim.eventually_lt_const hδ).filter_mono nhdsWithin_le_nhds)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    obtain ⟨p, hp⟩ := h1 (squeeze s) ⟨squeeze_pos hs0, hsδ⟩
    refine hs ⟨p, Subtype.ext (hp.trans ?_)⟩
    have hn : -((ε : ℤ) : ℝ) = (((-ε : ℤˣ) : ℤ) : ℝ) := by simp
    rw [hub, hn, squeeze_units_mul]
  intro σ
  constructor
  · intro h
    by_contra hne
    obtain rfl : σ = -ε := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp_all
    exact hout h
  · rintro rfl
    exact hin

/-- The inversion of the circle changes the degree. -/
theorem degree_inv_trans (ψ : Circle ≃ₜ Circle) :
    Circle.degree (((Homeomorph.inv Circle).trans ψ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
      -Circle.degree (ψ : C(Circle, Circle)) := by
  have h : (((Homeomorph.inv Circle).trans ψ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
      (ψ : C(Circle, Circle)).comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ := by
    ext z
    simp
  rw [h, Circle.degree_comp, Circle.degree_zpow, mul_neg_one]

/-- An annulus whose ends run in the directions of two closed curves can be moved so that its ends
are these curves. -/
theorem exists_annulus_of_degree {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : C(Circle × unitInterval, X)} (he : IsEmbedding e) {l l' : Circle → X}
    {ψ ψ' : Circle ≃ₜ Circle} (h0 : ∀ z, e (z, 0) = l (ψ z)) (h1 : ∀ z, e (z, 1) = l' (ψ' z))
    (hψ : Circle.degree (ψ : C(Circle, Circle)) = 1)
    (hψ' : Circle.degree (ψ' : C(Circle, Circle)) = 1) :
    ∃ e' : C(Circle × unitInterval, X), IsEmbedding e' ∧ (∀ z, e' (z, 0) = l z) ∧
      ∀ z, e' (z, 1) = l' z := by
  have hψs : Circle.degree (ψ.symm : C(Circle, Circle)) = 1 := by
    have h := Circle.degree_comp (ψ : C(Circle, Circle)) (ψ.symm : C(Circle, Circle))
    have hid : (ψ : C(Circle, Circle)).comp (ψ.symm : C(Circle, Circle)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun z => ψ.apply_symm_apply z
    rw [hid, hψ, Circle.degree_id, one_mul] at h
    exact h.symm
  have hd : Circle.degree ((ψ.symm.trans ψ' : Circle ≃ₜ Circle) : C(Circle, Circle)) = 1 := by
    have h := Circle.degree_comp (ψ' : C(Circle, Circle)) (ψ.symm : C(Circle, Circle))
    rw [hψ', hψs, one_mul] at h
    exact h
  obtain ⟨G, hG, hGb, hG0, hG1⟩ := Circle.exists_isotopy_id _ hd
  let e' : C(Circle × unitInterval, X) :=
    ⟨fun p => e (ψ'.symm (G p.2 p.1), p.2), e.continuous.comp ((ψ'.symm.continuous.comp
      (hG.comp continuous_swap)).prodMk continuous_snd)⟩
  refine ⟨e', (e'.continuous.isClosedEmbedding fun p p' h => ?_).isEmbedding, fun z => ?_,
    fun z => ?_⟩
  · have h2 : (ψ'.symm (G p.2 p.1), p.2) = (ψ'.symm (G p'.2 p'.1), p'.2) := he.injective h
    have h3 : p.2 = p'.2 := (Prod.ext_iff.1 h2).2
    have h4 := ψ'.symm.injective (Prod.ext_iff.1 h2).1
    simp only [h3] at h4
    exact Prod.ext ((hGb _).injective h4) h3
  · show e (ψ'.symm (G 0 z), 0) = l z
    rw [hG0, h0]
    simp
  · show e (ψ'.symm (G 1 z), 1) = l' z
    rw [hG1, h1, ψ'.apply_symm_apply]

/-- **Parallel curves.**  Two boundary curves of a decomposing surface in a component of `R(γ)` are
parallel exactly when an embedded annulus joins them with their orientations. -/
theorem areParallel_iff (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hb' : IsBoundaryLoop o S.tube b') {l l' : C(Circle, connectedComponentIn γ.surfaceR v)}
    (hl : ∀ z, (l z : M) = S.tube (b z, 0)) (hl' : ∀ z, (l' z : M) = S.tube (b' z, 0)) :
    S.AreParallel (connectedComponentIn γ.surfaceR v) (range fun z => (l z : M))
        (range fun z => (l' z : M)) ↔
      ∃ e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v), IsEmbedding e ∧
        (∀ z, e (z, 0) = l z) ∧ ∀ z, e (z, 1) = l' z := by
  let cs : ChartedSpace E2 ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  have hC : (range fun z => (l z : M)) = range fun z => S.tube (b z, 0) :=
    congrArg range (funext hl)
  have hC' : (range fun z => (l' z : M)) = range fun z => S.tube (b' z, 0) :=
    congrArg range (funext hl')
  have hlE : IsEmbedding l := (l.continuous.isClosedEmbedding fun z w h => hb.injective
    (congrArg Prod.fst ((isTube S).isOpenEmbedding.injective
      ((hl z).symm.trans ((congrArg Subtype.val h).trans (hl w)))))).isEmbedding
  have hlE' : IsEmbedding l' := (l'.continuous.isClosedEmbedding fun z w h => hb'.injective
    (congrArg Prod.fst ((isTube S).isOpenEmbedding.injective
      ((hl' z).symm.trans ((congrArg Subtype.val h).trans (hl' w)))))).isEmbedding
  constructor
  · rintro ⟨e₀, he₀, heV, h0, h1, hpar⟩
    have key : ∀ e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v), IsEmbedding e →
        ∀ ψ ψ' : Circle ≃ₜ Circle, (∀ z, e (z, 0) = l (ψ z)) → (∀ z, e (z, 1) = l' (ψ' z)) →
          (range fun p => (e p : M)) = range e₀ → Circle.degree (ψ : C(Circle, Circle)) = 1 →
            ∃ e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v), IsEmbedding e ∧
              (∀ z, e (z, 0) = l z) ∧ ∀ z, e (z, 1) = l' z := by
      intro e he ψ ψ' h0 h1 hr hψ
      refine (Circle.degree_homeomorph ψ').elim (exists_annulus_of_degree he h0 h1 hψ) fun h' => ?_
      exfalso
      obtain ⟨ε, hε, hεo⟩ := exists_pointsInto_iff S hcs hoB hv hb he (ψ := ψ)
        fun z => by rw [h0, hl]
      obtain ⟨ε', hε', hεo'⟩ := exists_pointsInto_iff S hcs hoB hv hb'
        (e := e.comp (halfTurn : C(Circle × unitInterval, Circle × unitInterval)))
        (he.comp halfTurn.isEmbedding) (ψ := (Homeomorph.inv Circle).trans ψ') fun z => by
          show (e (z⁻¹, unitInterval.symm 0) : M) = S.tube (b' (ψ' z⁻¹), 0)
          rw [unitInterval.symm_zero, h1, hl']
      have h3 := hεo' (by rw [degree_inv_trans, h', neg_neg])
      rw [preservesOrientationAt_halfTurn_iff, hεo hψ] at h3
      have hr' : (range fun p => (e.comp (halfTurn : C(Circle × unitInterval,
          Circle × unitInterval)) p : M)) = range e₀ :=
        (halfTurn.surjective.range_comp fun p => (e p : M)).trans hr
      rw [hr] at hε
      rw [hr'] at hε'
      rw [hC, hC', AreCoorientedInParallel, hε, hε, hε', hε'] at hpar
      rcases hpar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert h3 <;> decide
    let e : C(Circle × unitInterval, connectedComponentIn γ.surfaceR v) :=
      ⟨fun p => ⟨e₀ p, heV (mem_range_self p)⟩, e₀.continuous.subtype_mk _⟩
    have he : IsEmbedding e := .of_comp e.continuous continuous_subtype_val he₀
    have hend : ∀ (k : unitInterval) (m : C(Circle, connectedComponentIn γ.surfaceR v)),
        e₀ '' {p | p.2 = k} = (range fun z => (m z : M)) → (range fun z => e (z, k)) = range m := by
      intro k m hm
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := hm.subset ⟨(z, k), rfl, rfl⟩
        exact ⟨w, Subtype.ext hw⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨⟨z, k'⟩, hk, hz⟩ := hm.superset ⟨w, rfl⟩
        obtain rfl : k' = k := hk
        exact ⟨z, Subtype.ext hz⟩
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_of_range_eq
      (he.comp (isEmbedding_prodMkLeft (0 : unitInterval))) hlE (hend 0 l h0)
    obtain ⟨ψ', hψ'⟩ := exists_homeomorph_of_range_eq
      (he.comp (isEmbedding_prodMkLeft (1 : unitInterval))) hlE' (hend 1 l' h1)
    rcases Circle.degree_homeomorph ψ with hd | hd
    · exact key e he ψ ψ' hψ hψ' rfl hd
    · let f : Circle × unitInterval ≃ₜ Circle × unitInterval :=
        (Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)
      exact key (e.comp (f : C(Circle × unitInterval, Circle × unitInterval)))
        (he.comp f.isEmbedding) ((Homeomorph.inv Circle).trans ψ)
        ((Homeomorph.inv Circle).trans ψ') (fun z => hψ z⁻¹) (fun z => hψ' z⁻¹)
        (f.surjective.range_comp fun p => (e p : M)) (by rw [degree_inv_trans, hd, neg_neg])
  · rintro ⟨e, he, h0, h1⟩
    refine ⟨⟨fun p => (e p : M), continuous_subtype_val.comp e.continuous⟩,
      IsEmbedding.subtypeVal.comp he, range_subset_iff.2 fun p => (e p).2, ?_, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨⟨z, k⟩, hk, rfl⟩
        obtain rfl : k = 0 := hk
        exact ⟨z, congrArg Subtype.val (h0 z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), rfl, congrArg Subtype.val (h0 z)⟩
    · ext y
      constructor
      · rintro ⟨⟨z, k⟩, hk, rfl⟩
        obtain rfl : k = 1 := hk
        exact ⟨z, congrArg Subtype.val (h1 z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 1), rfl, congrArg Subtype.val (h1 z)⟩
    · obtain ⟨ε, hε, hεo⟩ := exists_pointsInto_iff S hcs hoB hv hb he (ψ := .refl _)
        fun z => by rw [h0, hl]; rfl
      obtain ⟨ε', hε', hεo'⟩ := exists_pointsInto_iff S hcs hoB hv hb'
        (e := e.comp (swapEnds : C(Circle × unitInterval, Circle × unitInterval)))
        (he.comp swapEnds.isEmbedding) (ψ := .refl _) fun z => by
          show (e (z, unitInterval.symm 0) : M) = S.tube (b' z, 0)
          rw [unitInterval.symm_zero, h1, hl']
      have h3 := hεo' Circle.degree_id
      rw [preservesOrientationAt_swapEnds_iff he, hεo Circle.degree_id] at h3
      have hr' : (range fun p => (e.comp (swapEnds : C(Circle × unitInterval,
          Circle × unitInterval)) p : M)) = range fun p => (e p : M) :=
        swapEnds.surjective.range_comp fun p => (e p : M)
      rw [hr'] at hε'
      show AreCoorientedInParallel _ _ _ (range fun p => (e p : M))
      rw [hC, hC', AreCoorientedInParallel, hε, hε, hε', hε']
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> revert h3 <;> decide

end Sutured.NiceSurface
