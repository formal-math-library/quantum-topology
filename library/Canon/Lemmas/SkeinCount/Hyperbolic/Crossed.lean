/-
The curves about a hyperbolic crossing, as a family.
-/
import Canon.Lemmas.SkeinCount.Hyperbolic.Classes
import Canon.Lemmas.SkeinCount.Hyperbolic.Topology
import Canon.Lemmas.SkeinCount.Walls.Sections

/-!
# The family of a hyperbolic crossing

## Main definitions and results

* `SkeinsOnBranes.Hyperbolic.crossed`: pairs of discs and their smoothings as a family of curves.
* `SkeinsOnBranes.Hyperbolic.coherence_crossed`: its coherence.
* `SkeinsOnBranes.Hyperbolic.crossing`: the family in which a pair is smoothed from the time at
  which it meets, and `SkeinsOnBranes.Hyperbolic.unglued`: that without the smoothings.
-/

open Set Filter Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

open SkeinsOnBranes.Torus Wall

theorem range_eq_of_isomorphic {u v : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h : u.Isomorphic v) :
    range u.toFun = range v.toFun := by
  obtain ⟨e, -, he, -⟩ := h
  rw [show u.toFun = v.toFun ∘ e from funext fun p => (he p).symm]
  exact e.surjective.range_comp _

theorem nodes_smoothed_eq_empty_iff {g : Ici (0 : ℝ)} : (smoothed g).nodes = ∅ ↔ 0 < (g : ℝ) := by
  rcases (mem_Ici.1 g.2).eq_or_lt with h | h
  · rw [smoothed_of_eq h.symm, ← h]
    simp
  · rw [smoothed_of_pos h]
    simp [h]

/-- The height of the second disc of a pair. -/
theorem mem_range_branches {t s : ℝ} :
    ![-Complex.I, 0, ((-s : ℝ) : ℂ)] ∈ range (branches t).toFun ↔ s = t := by
  constructor
  · rintro ⟨p | p, h⟩
    · exact absurd (congrFun h 1) Complex.I_ne_zero
    · exact neg_injective (Complex.ofReal_injective (congrFun h 2)).symm
  · rintro rfl
    refine ⟨Sum.inr (point 0), ?_⟩
    show ![-Complex.I, -quarter (point 0), ((-s : ℝ) : ℂ)] = _
    rw [quarter_point (by simp), neg_zero]

theorem notMem_range_smoothing {r : ℝ} (hr : 0 < r) {s : ℝ} :
    ![-Complex.I, 0, ((-s : ℝ) : ℂ)] ∉ range (smoothing hr).toFun := by
  rintro ⟨p, h⟩
  have h0 : quarter p = -Complex.I := congrFun h 0
  have h1 : fold r (quarter p) = 0 := congrFun h 1
  rw [h0, fold_base hr] at h1
  simp at h1

theorem eq_of_range_smoothing {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : range (smoothing hr).toFun = range (smoothing hr').toFun) : r = r' := by
  obtain ⟨p, hp⟩ := h.subset ⟨point 0, rfl⟩
  have h0 : quarter p = quarter (point 0) := congrFun hp 0
  have h1 : fold r' (quarter p) = fold r (quarter (point 0)) := congrFun hp 1
  rw [h0, quarter_point (by simp)] at h1
  have h2 := fold_mul hr (z := 0) (by simp)
  have h3 := fold_mul hr' (z := 0) (by simp)
  rw [h1] at h3
  have h4 : ((4 - r ^ 2) * (4 + r' ^ 2) : ℂ) = (4 - r' ^ 2) * (4 + r ^ 2) := by
    linear_combination (4 + (r' : ℂ) ^ 2) * h2 - (4 + (r : ℂ) ^ 2) * h3
  have h5 : (4 - r ^ 2) * (4 + r' ^ 2) = (4 - r' ^ 2) * (4 + r ^ 2) := by exact_mod_cast h4
  exact (sq_eq_sq₀ hr.le hr'.le).1 (by linarith)

theorem not_isomorphic_branches_smoothed (t : ℝ) (g : Ici (0 : ℝ)) :
    ¬ (branches t).Isomorphic (smoothed g) := fun h => by
  have hg : 0 < (g : ℝ) := nodes_smoothed_eq_empty_iff.1 (h.nodes_eq_empty_iff.1 rfl)
  rw [smoothed_of_pos hg] at h
  exact notMem_range_smoothing _ (range_eq_of_isomorphic h ▸ mem_range_branches.2 rfl)

/-- No two of the curves are isomorphic. -/
theorem eq_of_isomorphic (c c' : ℝ ⊕ Ici (0 : ℝ)) (h : (curve c).Isomorphic (curve c')) :
    c = c' := by
  rcases c with t | g <;> rcases c' with t' | g'
  · exact congrArg Sum.inl
      (mem_range_branches.1 (range_eq_of_isomorphic h ▸ mem_range_branches.2 rfl))
  · exact absurd h (not_isomorphic_branches_smoothed t g')
  · exact absurd h.symm (not_isomorphic_branches_smoothed t' g)
  · refine congrArg Sum.inr (Subtype.ext ?_)
    have h' : (smoothed g).Isomorphic (smoothed g') := h
    have hn := h'.nodes_eq_empty_iff
    rw [nodes_smoothed_eq_empty_iff, nodes_smoothed_eq_empty_iff] at hn
    rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
    · exact hg.symm.trans ((mem_Ici.1 g'.2).eq_or_lt.resolve_right (hn.not.1 (hg ▸ lt_irrefl _)))
    · have hg' := hn.1 hg
      rw [smoothed_of_pos hg, smoothed_of_pos hg'] at h'
      have h1 := Real.exp_injective (eq_of_range_smoothing _ _ (range_eq_of_isomorphic h'))
      field_simp at h1
      linarith

/-- The pairs of discs and their smoothings, of which each parameter selects some. -/
@[reducible]
def crossed {P : Type} [TopologicalSpace P] [PathConnectedSpace P]
    (m : P → Set (ℝ ⊕ Ici (0 : ℝ))) : CurveFamily brane curveClass where
  Label := ℝ ⊕ Ici (0 : ℝ)
  curve := curve
  eq_of_isomorphic := eq_of_isomorphic
  hasCurveTopology := hasCurveTopology_curve
  Param := P
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli := m
  isCurveAt q := ⟨0, isCurveAt_curve q⟩
  isCurveAt_time _ q _ := isCurveAt_curve q

theorem isTransverse_branches (t : ℝ) : (branches t).IsTransverse brane.toBraneFamily 0 :=
  (isTransverse_disc isDisc_first 0).union (isTransverse_disc (isDisc_second t) 0)

/-- The only points of a pair of discs that can be identified are those in which they meet. -/
theorem eq_of_mem_nodes {t : ℝ} {u : Curve Flat.symplectic (range (brane.map 0))}
    {e : (branches t).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier}
    (he : ∀ p, u.toFun (e p) = (branches t).toFun p) {q : Sym2 u.carrier} (hq : q ∈ u.nodes) :
    t = 0 ∧ q = Sym2.map e node := by
  induction q with | _ a b
  obtain ⟨a, rfl⟩ : ∃ a', e a' = a := e.surjective a
  obtain ⟨b, rfl⟩ : ∃ b', e b' = b := e.surjective b
  obtain ⟨h1, -, h2, -⟩ := u.isNodeSet _ _ hq
  rw [he, he] at h1
  rcases branches_eq_iff.1 h1 with rfl | ⟨ht, h⟩
  · have h3 := u.mapsTo_elliptic _ hq
    rw [he] at h3
    exact absurd h3 ((isTransverse_branches t).2.2 a
      ⟨(BorderedRiemannSurface.apply_mem_interior_iff e a).1 (h2 rfl), notMem_empty _⟩).1
  · exact ⟨ht, by rw [← h]; rfl⟩

theorem isomorphic_normalisation {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (hu : u.nodes = ∅) :
    u.Isomorphic u.normalisation :=
  ⟨Diffeomorph.refl (𝓡∂ 2) u.carrier ∞, BorderedRiemannSurface.isBiholomorphism_refl,
    fun _ => rfl, by
      rw [hu]
      exact (congrArg _ Finset.coe_empty).trans ((image_empty _).trans Finset.coe_empty.symm)⟩

theorem isomorphic_normalisation_nodal : (branches 0).Isomorphic nodal.normalisation :=
  .refl (branches 0)

/-- A map whose normalisation is one of the curves is one of them too. -/
theorem exists_isomorphic {u : Curve Flat.symplectic (range (brane.map 0))} {c : ℝ ⊕ Ici (0 : ℝ)}
    (h : (curve c).Isomorphic u.toNodalMap.normalisation) : (curve c).Isomorphic u.toNodalMap ∨
      c = Sum.inl 0 ∧ (curve (half 0)).Isomorphic u.toNodalMap := by
  by_cases hu : u.nodes = ∅
  · exact .inl (h.trans (isomorphic_normalisation hu).symm)
  · rcases c with t | g
    · obtain ⟨e, he, heu, -⟩ := h
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hu
      obtain ⟨rfl, -⟩ := eq_of_mem_nodes heu hq
      refine .inr ⟨rfl, ?_⟩
      rw [show curve (half 0) = nodal from if_pos (max_self 0)]
      refine ⟨e, he, heu, ((congrArg (Sym2.map e '' ·) (Finset.coe_singleton node)).trans
        image_singleton).trans ?_⟩
      exact (Set.eq_singleton_iff_nonempty_unique_mem.2
        ⟨⟨q, hq⟩, fun q' hq' => (eq_of_mem_nodes heu hq').2⟩).symm
    · have hg : 0 < (g : ℝ) := nodes_smoothed_eq_empty_iff.1 (h.nodes_eq_empty_iff.2 rfl)
      have h' : (smoothed g).Isomorphic u.toNodalMap.normalisation := h
      rw [smoothed_of_pos hg] at h'
      refine absurd (Curve.nodes_eq_empty h' (fun p q hpq => quarter_injective (congrFun hpq 0))
        fun p hp => ?_) hu
      exact ((isTransverse_disc (isDisc_smoothing (Real.exp_pos (-1 / (g : ℝ)))) 0).2.2 p
        ⟨hp, notMem_empty _⟩).1

section Coherence

variable {P : Type} [TopologicalSpace P] [PathConnectedSpace P] {m : P → Set (ℝ ⊕ Ici (0 : ℝ))}

theorem map_point (q : ℝ ⊕ Ici (0 : ℝ)) : (crossed m).map ((crossed m).point q) = curve q :=
  (crossed m).map_point q

theorem nodes_curve_eq_empty_iff {q : ℝ ⊕ Ici (0 : ℝ)} : (curve q).nodes = ∅ ↔ q ≠ half 0 := by
  rcases q with t | g
  · exact iff_of_true rfl Sum.inl_ne_inr
  · refine nodes_smoothed_eq_empty_iff.trans ((mem_Ici.1 g.2).lt_iff_ne.trans (not_congr ?_))
    rw [half, Sum.inr.injEq, Subtype.ext_iff]
    show (0 : ℝ) = g ↔ (g : ℝ) = max 0 0
    rw [max_self, eq_comm]

/-- **Coherence**: the pair with a node is there if and only if the pair is. -/
theorem coherence_crossed (h : ∀ l, half 0 ∈ m l ↔ Sum.inl 0 ∈ m l) (l : P) (c : (crossed m).Point)
    (hc : ((crossed m).map c).IsCurveAt brane.toBraneFamily curveClass 0) :
    c ∈ (crossed m).point '' m l ↔ ∃ c' ∈ (crossed m).point '' m l,
      ((crossed m).map c').Isomorphic ((crossed m).map c).normalisation := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [map_point]
    by_cases hq0 : q = half 0
    · subst hq0
      refine ⟨(crossed m).point (Sum.inl 0), mem_image_of_mem _ ((h l).1 hq), ?_⟩
      rw [map_point, show curve (half 0) = nodal from if_pos (max_self 0)]
      exact isomorphic_normalisation_nodal
    · refine ⟨(crossed m).point q, mem_image_of_mem _ hq, ?_⟩
      rw [map_point]
      exact isomorphic_normalisation (nodes_curve_eq_empty_iff.2 hq0)
  · rintro ⟨_, ⟨q, hq, rfl⟩, hq'⟩
    obtain ⟨s, hs⟩ := (crossed m).isCurveAt_map c
    have key {q : ℝ ⊕ Ici (0 : ℝ)} (h : (curve q).Isomorphic ((crossed m).map c)) :
        (crossed m).point q = c :=
      ((crossed m).existsUnique_map _ s hs).unique (map_point (m := m) q ▸ h) (.refl _)
    obtain ⟨⟨u, hu⟩, -⟩ := hc
    rw [map_point, ← hu] at hq'
    rcases exists_isomorphic hq' with h1 | ⟨rfl, h1⟩
    · exact key (hu ▸ h1) ▸ mem_image_of_mem _ hq
    · exact key (hu ▸ h1) ▸ mem_image_of_mem _ ((h l).2 hq)

end Coherence

theorem isEmbedded_branches {t : ℝ} (ht : t ≠ 0) : (branches t).IsEmbedded :=
  ⟨rfl, fun _ _ h => (branches_eq_iff.1 h).resolve_right fun h' => ht h'.1,
    injective_mfderiv_branches t⟩

theorem isEmbedded_smoothing {r : ℝ} (hr : 0 < r) : (smoothing hr).IsEmbedded :=
  ⟨rfl, fun _ _ h => quarter_injective (congrFun h 0), injective_mfderiv_disc (isDisc_smoothing hr)⟩

/-- The curves other than the pair that meets and the pair with a node are embedded and
transverse. -/
theorem isEmbedded_curve {q : ℝ ⊕ Ici (0 : ℝ)} (h : q ≠ Sum.inl 0) (h' : (curve q).nodes = ∅) :
    (curve q).IsEmbedded ∧ (curve q).IsTransverse brane.toBraneFamily 0 := by
  rcases q with t | g
  · exact ⟨isEmbedded_branches fun ht => h (congrArg Sum.inl ht), isTransverse_branches t⟩
  · have hg : 0 < (g : ℝ) := nodes_smoothed_eq_empty_iff.1 h'
    rw [show curve (Sum.inr g) = _ from smoothed_of_pos hg]
    exact ⟨isEmbedded_smoothing _, isTransverse_disc (isDisc_smoothing (Real.exp_pos _)) 0⟩

/-- The scheme of a hyperbolic crossing: at each parameter the pair of discs, and for parameters
that are not negative also its smoothing. -/
abbrev crossing : CurveFamily brane curveClass :=
  crossed (Wall.moduli 1)

theorem section_inl (l : ℝ) : crossing.point '' range Sum.inl ∩ crossing.point '' moduli 1 l =
    {crossing.point (Sum.inl l)} :=
  Wall.section_inl crossing.point_injective l

theorem section_inr {l : ℝ} (hl : 0 ≤ l) :
    crossing.point '' range Sum.inr ∩ crossing.point '' moduli 1 l = {crossing.point (half l)} :=
  Wall.section_inr crossing.point_injective hl

theorem finite_moduli_crossing (l : ℝ) : (crossing.point '' moduli 1 l).Finite :=
  (finite_moduli l).image _

theorem isCoveringMap_crossing {g : unitInterval → ℝ} (hg : Continuous g) (h : ∀ t, g t ≠ 0) :
    IsCoveringMap fun q : {q : unitInterval × crossing.Point |
      q.2 ∈ crossing.point '' moduli 1 (g q.1)} => q.1.1 :=
  Wall.isCoveringMap crossing.isOpenEmbedding_point hg h

/-- The pairs of discs without their smoothings. -/
abbrev unglued : CurveFamily brane curveClass :=
  crossed fun l : ℝ => {q | q = Sum.inl l ∨ q = half 0 ∧ l = 0}

end SkeinsOnBranes.Hyperbolic
