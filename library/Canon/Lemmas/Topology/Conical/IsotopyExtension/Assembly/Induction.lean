/-
Isotopy extension and controlled extensions, by induction on the rank of the links.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.ShortTime
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.AtLocus
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Induction
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Absolute
import Canon.Lemmas.Topology.Conical.IsotopyExtension.TimeSteps

/-!
# Isotopy extension

Over the points with links of rank less than `n + 1` isotopies extend for a short time near each
point, if they extend and controlled extensions exist over those with links of rank less than
`n`: off the cone-loci they do so by assumption, and on a cone-locus by the scaled blocks.  So
they extend; so short extension holds along the charts with links of rank `n`, and with it
controlled extension one rank up.

## Main results

* `Topology.LocallyExtendable.rankBelow_succ`.
* `Topology.isotopyExtensionIn_univ`: **isotopy extension** for conically smooth stratified
  spaces.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

variable {Y : ConicallySmoothStratifiedSpace}

/-- Short isotopies extend near every point of an open set over which isotopies extend. -/
theorem IsotopyExtensionIn.exists_short {O : Set Y.carrier} (hIE : IsotopyExtensionIn Y O)
    (hO : IsOpen O) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {y : Y.carrier} {W S : Set (E × Y.carrier)} (hK : IsCompact K) (hW : IsOpen W)
    (hS : IsOpen S) (hKy : ∀ e ∈ K, (e, y) ∈ W ∩ S) (hy : y ∈ O) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ N ∈ 𝓝 y, ∀ (H : PartialFamily (ℝ × E) Y) (C A : Set (E × Y.carrier)),
      H.StartsAtId → S ⊆ H.sourceAtZero → IsCompact C → C ⊆ U ×ˢ N → IsClosed A →
        H.FixedNear A → ∃ T ∈ Ioc (0 : ℝ) 1, ∃ Ψ, (H.scale T).Solves Ψ C W A := by
  have hW' : IsOpen (W ∩ univ ×ˢ O) := hW.inter (isOpen_univ.prod hO)
  obtain ⟨U, N, hU, hN, hKU, hyN, hUN⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := y)) (hW'.inter hS) (by
      rintro ⟨e, b⟩ ⟨he, hb⟩
      rw [show b = y from hb]
      exact ⟨⟨(hKy e he).1, trivial, hy⟩, (hKy e he).2⟩)
  refine ⟨U, hU, hKU, N, hN.mem_nhds (hyN rfl), fun H C A hH hSH hC hCUN hA hHA => ?_⟩
  obtain ⟨T, hT, Ψ, hΨ⟩ := hIE.exists_short_solution hW' inter_subset_right hH hC
    (fun z hz => ⟨(hUN (hCUN hz)).1, hSH (hUN (hCUN hz)).2⟩) hA hHA
  exact ⟨T, hT, Ψ, hΨ.mono subset_rfl inter_subset_left subset_rfl⟩

/-- Short isotopies extend one rank up. -/
theorem LocallyExtendable.rankBelow_succ {n : ℕ∞} (htop : n ≠ ⊤)
    (hIE : IsotopyExtensionIn Y (Y.rankBelow n))
    (hCE : ControlledExtensionIn Y (Y.rankBelow n)) :
    LocallyExtendable Y (Y.rankBelow (n + 1)) := by
  intro E _ _ _ K y W S hK hW hS hWO hKy
  rcases K.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · refine ⟨∅, isOpen_empty, subset_rfl, univ, univ_mem, fun H C A _ _ _ hCU _ _ =>
      ⟨1, ⟨one_pos, le_rfl⟩, PartialFamily.refl E Y, ?_⟩⟩
    rw [subset_empty_iff.1 (hCU.trans empty_prod.subset)]
    exact PartialFamily.solves_empty _ _ _
  by_cases hy : y ∈ Y.rankBelow n
  · exact hIE.exists_short (ConicallySmoothStratifiedSpace.isOpen_rankBelow n) hK hW hS hKy hy
  · obtain ⟨φ, hφ, hn, ⟨q, c⟩, rfl⟩ := (hWO (hKy e₀ he₀).1).2
    obtain rfl : φ.str.1 = n := le_antisymm ((ENat.lt_add_one_iff htop).1 hn) (not_lt.1 fun h =>
      hy (ConicallySmoothStratifiedSpace.range_map_subset_rankBelow hφ h (mem_range_self _)))
    have hoff : φ.map '' {x | x.2 ≠ OpenCone.apex} ⊆ Y.rankBelow φ.str.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ConicallySmoothStratifiedSpace.map_mem_rankBelow hφ hx
    obtain rfl : c = OpenCone.apex := not_not.1 fun hc => hy (hoff ⟨(q, c), hc, rfl⟩)
    exact BasicChart.exists_short_solution_at_locus hφ
      (fun C₀ O₀ hC hO hCO hOc hsub => hCE C₀ O₀ hC hO hCO hOc (hsub.trans hoff))
      (fun E _ _ _ H C W A hH hC hW hWO hA hHA htr => hIE E H C W A hH hC hW
        (hWO.trans (prod_mono_right hoff)) hA hHA htr) hK hW hS hKy

/-- Isotopies extend, and controlled extensions exist, over the points with links of rank less
than `n`. -/
theorem isotopyExtensionIn_and_controlledExtensionIn_rankBelow (n : ℕ) :
    IsotopyExtensionIn Y (Y.rankBelow n) ∧ ControlledExtensionIn Y (Y.rankBelow n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact ⟨ConicallySmoothStratifiedSpace.rankBelow_zero (Y := Y) ▸ isotopyExtensionIn_empty,
      controlledExtensionIn_rankBelow_zero⟩
  | succ n ih =>
    have htop := ENat.natCast_ne_top n
    rw [Nat.cast_succ]
    have h := (LocallyExtendable.rankBelow_succ htop ih.1 ih.2).isotopyExtensionIn
    exact ⟨h, controlledExtensionIn_rankBelow_succ htop ih.2 fun φ hφ hn => h.shortExtension _
      (ConicallySmoothStratifiedSpace.range_map_subset_rankBelow hφ
        (hn ▸ (ENat.lt_add_one_iff htop).2 le_rfl))⟩

/-- **Isotopy extension** in a conically smooth stratified space. -/
theorem isotopyExtensionIn_univ (Y : ConicallySmoothStratifiedSpace) :
    IsotopyExtensionIn Y univ := by
  refine LocallyExtendable.isotopyExtensionIn fun E _ _ _ K y W S hK hW hS _ hKy => ?_
  obtain ⟨φ, hφ, hy⟩ := Y.str.exists_mem_range_map y
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (Y.str.rank_lt_of_mem hφ))
  refine (isotopyExtensionIn_and_controlledExtensionIn_rankBelow (n + 1)).1.exists_short
    (ConicallySmoothStratifiedSpace.isOpen_rankBelow _) hK hW hS hKy
    (ConicallySmoothStratifiedSpace.range_map_subset_rankBelow hφ ?_ hy)
  rw [← hn, Nat.cast_lt]
  exact Nat.lt_succ_self n

end Topology
