import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.IntegralPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.CrossingChange
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT

/-!
# The first Ohtsuki coefficient under the surgery presented with a knot

The link of a pair presentation, framed by its signs, takes the values of the unified invariants
of the homology sphere and of the surgery with coefficient `1` on the knot, so a switch of a
crossing moves the change of the coefficient of `q - 1` under this surgery as it moves the
coefficients read from a projection of the link.

## Main results

* `Canon.IsPairPresentation.coeff_one_sub_switch`
* `Canon.IsPairPresentation.coeff_one_sub_switch_self`
-/

noncomputable section

open Finset

namespace Canon

/-- A framed link takes the values of the unified invariant of a manifold it presents. -/
theorem SpatialFramedLink.isWRTValue_iff_eval {F : SpatialFramedLink}
    {M : ClosedOrientedManifold 3} {J : HabiroRing ℤ}
    (hM : ClosedOrientedManifold.InterpolatesAtRootsOfUnity J M.IsWRTInvariant)
      (hF : M.IsPresentedBy F) (r : ℕ) (z : ℂˣ)
    (hr : 1 ≤ r) (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ) :
    F.IsWRTValue r z x ↔ x = HabiroRing.eval ((z : ℂ) ^ 4) h J := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  have hval : D.wrtValue r z = HabiroRing.eval ((z : ℂ) ^ 4) h J := by
    refine (hM r hr z hz _).1 ⟨⟨hr, hz⟩, F, hF, ?_⟩
    split_ifs with h₁
    · rw [LinkDiagram.wrtValue, if_pos h₁]
    · exact ⟨D, hD, rfl⟩
  rw [hD.isWRTValue_iff, hval]

namespace IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ}

/-- The signs of a pair presentation with `1` at the knot's component. -/
theorem isUnit_update_one (h : IsPairPresentation M K L k₀ f) (i : Fin L.numComponents) :
    IsUnit (Function.update f k₀ 1 i) := by
  rcases eq_or_ne i k₀ with rfl | hi
  · rw [Function.update_self]; exact isUnit_one
  · rw [Function.update_of_ne hi]; exact h.unit i hi

variable {N : OrientedHomologySphere} {Jm Jn : HabiroRing ℤ}

/-- The link of a pair presentation framed by its signs, with `1` at the knot's component, takes
the values of the unified invariant of the surgery on the knot, and the other components those of
the homology sphere. -/
theorem exists_framings (h : IsPairPresentation M K L k₀ f)
    (hN : L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation)
    (hm : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jm
      M.toClosedOrientedManifold.IsWRTInvariant)
    (hn : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jn
      N.toClosedOrientedManifold.IsWRTInvariant) :
    ∃ (g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hg : ∀ i, IsFraming (L.curve i) (g i))
      (gₖ : Fin (L.sublink (univ.erase k₀)).numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hgₖ : ∀ i, IsFraming ((L.sublink (univ.erase k₀)).curve i) (gₖ i)),
      (∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = Function.update f k₀ 1 i) ∧
      (∀ i, (⟨L.sublink (univ.erase k₀), gₖ, hgₖ⟩ : SpatialFramedLink).framingNumber i =
        Function.update f k₀ 1 ((univ.erase k₀).orderEmbOfFin rfl i)) ∧
      (∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
        ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
          (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z w ↔
            w = HabiroRing.eval ((z : ℂ) ^ 4) hz Jn) ∧
      ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
        ∀ (hz : IsOfFinOrder ((z : ℂ) ^ 4)) (w : ℂ),
          (⟨L.sublink (univ.erase k₀), gₖ, hgₖ⟩ : SpatialFramedLink).IsWRTValue r z w ↔
            w = HabiroRing.eval ((z : ℂ) ^ 4) hz Jm := by
  obtain ⟨g, hg, hgn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L
    (Function.update f k₀ 1)
  obtain ⟨gₖ, hgₖ, hgn'⟩ := SpatialFramedLink.exists_framingNumber_eq_apply
    (L.sublink (L.otherComponents k₀)) fun a => f ((L.otherComponents k₀).orderEmbOfFin rfl a)
  refine ⟨g, hg, gₖ, hgₖ, hgn, fun a => (hgn' a).trans (Eq.symm ?_),
    fun r z hr hz => SpatialFramedLink.isWRTValue_iff_eval hn
      (Link.IsIntegralSurgery.isPresentedBy hN hg hgn) r z hr hz,
    fun r z hr hz => SpatialFramedLink.isWRTValue_iff_eval hm
      (Link.IsIntegralSurgery.isPresentedBy h.isIntegralSurgery hgₖ hgn') r z hr hz⟩
  exact Function.update_of_ne
    (ne_of_mem_erase ((L.otherComponents k₀).orderEmbOfFin_mem rfl a)) _ _

variable {M₂ N₂ : OrientedHomologySphere} {K₂ : Set M₂.carrier} {L₂ : Link}
  {Jm₂ Jn₂ : HabiroRing ℤ} {D : LinkDiagram} {x : Fin D.numCrossings}

/-- A switch of a crossing of a component other than the knot's with itself moves the change of
the coefficient of `q - 1` by six times the square of the passages of its loop. -/
theorem coeff_one_sub_switch (h : IsPairPresentation M K L k₀ f)
    (hN : L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation)
    (hm : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jm
      M.toClosedOrientedManifold.IsWRTInvariant)
    (hn : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jn
      N.toClosedOrientedManifold.IsWRTInvariant)
    (he : L₂.numComponents = L.numComponents)
    (h₂ : IsPairPresentation M₂ K₂ L₂ (Fin.cast he.symm k₀) (f ∘ Fin.cast he))
    (hN₂ : L₂.IsIntegralSurgery (Function.update (f ∘ Fin.cast he) (Fin.cast he.symm k₀) 1)
      N₂.orientation)
    (hm₂ : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jm₂
      M₂.toClosedOrientedManifold.IsWRTInvariant)
    (hn₂ : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jn₂
      N₂.toClosedOrientedManifold.IsWRTInvariant)
    (V : D.Visits L) (V₂ : (D.switchCrossing x).Visits L₂)
    {κ : D.Component ≃ Fin L.numComponents} (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    {κ₂ : (D.switchCrossing x).Component ≃ Fin L₂.numComponents}
    (hκ₂ : ∀ v, κ₂ ((D.switchCrossing x).componentAt v) = (V₂.strand v).1)
    (hstr : ∀ y, ((V₂.strand y).1 : ℕ) = (V.strand (LinkDiagram.switchVisit x y)).1)
    (hx : (V.strand (x, false)).1 = (V.strand (x, true)).1)
    (hxk : (V.strand (x, true)).1 ≠ k₀) {n : ℕ} (hloop : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < Function.minimalPeriod D.nextVisit (x, true)) :
    (PowerSeries.coeff 1 (HabiroRing.taylorOne Jn) -
          PowerSeries.coeff 1 (HabiroRing.taylorOne Jm)) -
        (PowerSeries.coeff 1 (HabiroRing.taylorOne Jn₂) -
          PowerSeries.coeff 1 (HabiroRing.taylorOne Jm₂)) =
      6 * D.sign x * f (V.strand (x, true)).1 * D.knotLevel (κ.symm k₀) (x, true) n ^ 2 := by
  obtain ⟨g, hg, gₖ, hgₖ, hu, huₖ, hJn, hJm⟩ := h.exists_framings hN hm hn
  obtain ⟨g', hg', gₖ', hgₖ', hu', huₖ', hJn', hJm'⟩ := h₂.exists_framings hN₂ hm₂ hn₂
  have hcast : ∀ i, Function.update (f ∘ Fin.cast he) (Fin.cast he.symm k₀) 1 i =
      Function.update f k₀ 1 (Fin.cast he i) := fun i => by
    rw [Function.update_apply, Function.update_apply, Function.comp_apply]
    exact if_congr ⟨fun e => by simp [e], fun e => by simp [← e]⟩ rfl rfl
  let u : Fin L.numComponents → ℤˣ := fun i => (h.isUnit_update_one i).unit
  have huu : ∀ i, (u i : ℤ) = Function.update f k₀ 1 i :=
    fun i => (h.isUnit_update_one i).unit_spec
  refine (V.coeff_one_sub_switchCrossing κ hκ V₂ κ₂ hκ₂ he hstr hx k₀ (u := u)
    (Units.ext ((huu k₀).trans (Function.update_self ..)))
    (fun i => (hu i).trans (huu i).symm) (fun i => (huₖ i).trans (huu _).symm)
    (fun i => ((hu' i).trans (hcast i)).trans (huu _).symm)
    (fun i => ((huₖ' i).trans (hcast _)).trans (huu _).symm) h.linking h₂.linking
    hJn hJm hJn' hJm' hxk hloop hnN).trans ?_
  rw [huu, Function.update_of_ne hxk]

/-- For a knot alone a switch moves the change of the coefficient of `q - 1` by three times the
signs of the crossings between the two parts of the smoothed knot. -/
theorem coeff_one_sub_switch_self (h : IsPairPresentation M K L k₀ f)
    (hN : L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation)
    (hm : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jm
      M.toClosedOrientedManifold.IsWRTInvariant)
    (hn : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jn
      N.toClosedOrientedManifold.IsWRTInvariant)
    (he : L₂.numComponents = L.numComponents)
    (h₂ : IsPairPresentation M₂ K₂ L₂ (Fin.cast he.symm k₀) (f ∘ Fin.cast he))
    (hN₂ : L₂.IsIntegralSurgery (Function.update (f ∘ Fin.cast he) (Fin.cast he.symm k₀) 1)
      N₂.orientation)
    (hm₂ : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jm₂
      M₂.toClosedOrientedManifold.IsWRTInvariant)
    (hn₂ : ClosedOrientedManifold.InterpolatesAtRootsOfUnity Jn₂
      N₂.toClosedOrientedManifold.IsWRTInvariant)
    (V : D.Visits L) (V₂ : (D.switchCrossing x).Visits L₂)
    {κ : D.Component ≃ Fin L.numComponents} (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    {κ₂ : (D.switchCrossing x).Component ≃ Fin L₂.numComponents}
    (hκ₂ : ∀ v, κ₂ ((D.switchCrossing x).componentAt v) = (V₂.strand v).1)
    (hstr : ∀ y, ((V₂.strand y).1 : ℕ) = (V.strand (LinkDiagram.switchVisit x y)).1)
    (hone : L.numComponents = 1) :
    (PowerSeries.coeff 1 (HabiroRing.taylorOne Jn) -
          PowerSeries.coeff 1 (HabiroRing.taylorOne Jm)) -
        (PowerSeries.coeff 1 (HabiroRing.taylorOne Jn₂) -
          PowerSeries.coeff 1 (HabiroRing.taylorOne Jm₂)) =
      3 * D.sign x * SkeinState.pairWrithe (SkeinState.splitLabel D.visitPerm x D.stateComponent)
        (univ.erase x) D.upperVisit (some (D.componentAt (x, true))) none := by
  obtain ⟨g, hg, gₖ, hgₖ, hu, huₖ, hJn, hJm⟩ := h.exists_framings hN hm hn
  obtain ⟨g', hg', gₖ', hgₖ', hu', huₖ', hJn', hJm'⟩ := h₂.exists_framings hN₂ hm₂ hn₂
  have hcast : ∀ i, Function.update (f ∘ Fin.cast he) (Fin.cast he.symm k₀) 1 i =
      Function.update f k₀ 1 (Fin.cast he i) := fun i => by
    rw [Function.update_apply, Function.update_apply, Function.comp_apply]
    exact if_congr ⟨fun e => by simp [e], fun e => by simp [← e]⟩ rfl rfl
  let u : Fin L.numComponents → ℤˣ := fun i => (h.isUnit_update_one i).unit
  have huu : ∀ i, (u i : ℤ) = Function.update f k₀ 1 i :=
    fun i => (h.isUnit_update_one i).unit_spec
  exact V.coeff_one_sub_switchCrossing_of_numComponents_eq_one κ hκ V₂ κ₂ hκ₂ he hstr k₀
    (u := u)
    (Units.ext ((huu k₀).trans (Function.update_self ..)))
    (fun i => (hu i).trans (huu i).symm) (fun i => (huₖ i).trans (huu _).symm)
    (fun i => ((hu' i).trans (hcast i)).trans (huu _).symm)
    (fun i => ((huₖ' i).trans (hcast _)).trans (huu _).symm) h.linking h₂.linking
    hJn hJm hJn' hJm' hone

end IsPairPresentation

end Canon

end
