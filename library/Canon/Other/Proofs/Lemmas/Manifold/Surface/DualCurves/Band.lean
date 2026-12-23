import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Basic

/-!
# The ends of an edge along its band

A band retracts to its middle circle, so an end of the edge of a circle is a labelling of the whole
band.

## Main definitions

* `Canon.DualCurves.bandLabelling`: a function of the edge of a circle on its band.

## Main results

* `Canon.DualCurves.bandLabelling_segment`: its value along a segment across the band.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A path in a band between points of the middle circle is homotopic to one in the circle. -/
theorem IsAnnularBand.exists_homotopic_core {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) {a b : M}
    (ha : a ∈ e '' (univ ×ˢ {0})) (hb : b ∈ e '' (univ ×ˢ {0})) (ζ : Path a b)
    (hζ : ∀ t, ζ t ∈ range e) :
    ∃ ζ' : Path a b, (∀ t, ζ' t ∈ e '' (univ ×ˢ {0})) ∧ ζ.Homotopic ζ' := by
  obtain ⟨B, hB, hBe⟩ := he.exists_isOpenEmbedding_circle
  have hmem : ∀ t, ζ t ∈ range B := fun t => by
    obtain ⟨q, hq⟩ := hζ t
    exact ⟨(Circle.exp (2 * Real.pi * q.1), q.2), (hBe _ _).trans hq⟩
  let w : I → Circle × ℝ := fun t => hB.isEmbedding.toHomeomorph.symm ⟨ζ t, hmem t⟩
  have hw : Continuous w :=
    hB.isEmbedding.toHomeomorph.symm.continuous.comp (ζ.continuous.subtype_mk hmem)
  have hBw : ∀ t, B (w t) = ζ t := fun t =>
    congrArg Subtype.val (hB.isEmbedding.toHomeomorph.apply_symm_apply ⟨ζ t, hmem t⟩)
  have hz : ∀ t, ζ t ∈ e '' (univ ×ˢ {0}) → (w t).2 = 0 := by
    rintro t ⟨⟨x, s⟩, ⟨-, rfl : s = 0⟩, h⟩
    rw [hB.injective ((hBw t).trans (h.symm.trans (hBe x 0).symm))]
  have h0 : (w 0).2 = 0 := hz 0 (by rw [ζ.source]; exact ha)
  have h1 : (w 1).2 = 0 := hz 1 (by rw [ζ.target]; exact hb)
  let H : I × I → M := fun q => B ((w q.2).1, (1 - (q.1 : ℝ)) * (w q.2).2)
  have hH : Continuous H := hB.continuous.comp (by fun_prop)
  have hend : ∀ (u : I) (i : I), (w i).2 = 0 → H (u, i) = ζ i := fun u i hi => by
    show B _ = _
    rw [hi, mul_zero, ← hBw i, ← hi]
  let ζ' : Path a b := ⟨⟨fun t => H (1, t), hH.comp (by fun_prop)⟩,
    (hend 1 0 h0).trans ζ.source, (hend 1 1 h1).trans ζ.target⟩
  refine ⟨ζ', fun t => ?_, ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun t => by
      show B _ = _
      simp [hBw]
    map_one_left := fun t => rfl
    prop' := fun u i hi => by
      rcases hi with rfl | rfl
      exacts [hend u 0 h0, hend u 1 h1] }⟩⟩
  obtain ⟨x, hx⟩ := Circle.exp_surjective (w t).1
  refine ⟨(x / (2 * Real.pi), 0), ⟨trivial, rfl⟩, ?_⟩
  show e _ = B ((w t).1, (1 - ((1 : I) : ℝ)) * (w t).2)
  rw [← hBe, mul_div_cancel₀ _ Real.two_pi_pos.ne', hx]
  simp

namespace DualCurves

variable {V : Type*} {T : SimpleGraph V} {x₀ : M} [MulAction (FundamentalGroup M x₀) V]
  (C : DualCurves T x₀)

/-- The middle circle of a band. -/
def core (c : Fin C.card) : Set M := C.band c '' (univ ×ˢ {0})

theorem core_subset_bandCores (c : Fin C.card) : C.core c ⊆ bandCores C.band :=
  subset_iUnion (fun c => C.band c '' (univ ×ˢ {0})) c

theorem apply_zero_mem_core (c : Fin C.card) (x : ℝ) : C.band c (x, 0) ∈ C.core c :=
  ⟨(x, 0), ⟨trivial, rfl⟩, rfl⟩

theorem apply_zero_mem (c : Fin C.card) (x : ℝ) : C.band c (x, 0) ∈ bandCores C.band :=
  C.core_subset_bandCores c (C.apply_zero_mem_core c x)

theorem core_subset_range (c : Fin C.card) : C.core c ⊆ range (C.band c) :=
  image_subset_range _ _

theorem mem_core_of_mem {c : Fin C.card} {y : M} (hy : y ∈ range (C.band c))
    (hy' : y ∈ bandCores C.band) : y ∈ C.core c := by
  obtain ⟨d, hd⟩ := mem_iUnion.1 hy'
  obtain rfl : c = d := by
    by_contra h
    exact disjoint_left.1 (C.pairwise_disjoint h) hy (C.core_subset_range d hd)
  exact hd

theorem band_mem_iff (c : Fin C.card) (x s : ℝ) :
    C.band c (x, s) ∈ bandCores C.band ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ C.apply_zero_mem c x⟩
  obtain ⟨q, ⟨-, hq⟩, he⟩ := C.mem_core_of_mem (mem_range_self _) h
  exact (((C.isAnnularBand c).injective_mod _ _ he).1).symm.trans hq

theorem exists_core_path (c : Fin C.card) :
    ∀ y ∈ range (C.band c), ∃ z ∈ C.core c, ∃ η : Path y z, ∀ t, η t ∈ range (C.band c) := by
  rintro _ ⟨⟨x, s⟩, rfl⟩
  exact ⟨_, C.apply_zero_mem_core c x, (bandSegment (C.isAnnularBand c) x s).symm,
    fun t => bandSegment_mem (C.isAnnularBand c) x s _⟩

/-- A function of the edge of a circle, on its band. -/
def bandLabelling (c : Fin C.card) (f : V × V → V)
    (hf : ∀ (g : FundamentalGroup M x₀) e, f (g • e) = g • f e) :
    Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (range (C.band c)) :=
  ((C.edge.restrict (C.core_subset_bandCores c)).mapLabel f hf).extend (C.exists_core_path c)
    fun _ _ ha hb ζ hζ => (C.isAnnularBand c).exists_homotopic_core ha hb ζ hζ

theorem bandLabelling_segment (c : Fin C.card) (f : V × V → V)
    (hf : ∀ (g : FundamentalGroup M x₀) e, f (g • e) = g • f e) (x s : ℝ)
    (h : C.band c (x, s) ∈ range (C.band c)) (p : Quotient x₀ (C.band c (x, 0))) :
    (C.bandLabelling c f hf).toFun _ h
        (p.trans (.mk (bandSegment (C.isAnnularBand c) x s))) =
      f (C.edge.toFun _ (C.apply_zero_mem c x) p) := by
  refine (Labelling.extend_apply _ _ _ h (C.apply_zero_mem_core c x) _
    (bandSegment (C.isAnnularBand c) x s).symm
    fun t => bandSegment_mem (C.isAnnularBand c) x s _).trans ?_
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rfl

theorem exists_eq_trans_segment (c : Fin C.card) (x s : ℝ) (q : Quotient x₀ (C.band c (x, s))) :
    ∃ p : Quotient x₀ (C.band c (x, 0)),
      q = p.trans (.mk (bandSegment (C.isAnnularBand c) x s)) :=
  ⟨q.trans (.mk (bandSegment (C.isAnnularBand c) x s).symm), by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]⟩

end DualCurves

end Canon

end
