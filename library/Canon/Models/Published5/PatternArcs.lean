/-
Boundary patterns as trivalent graphs.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Models.Published5.TrivialSide

/-!
# Boundary patterns as trivalent graphs

On a surface every embedded graph is tame.  Hence a boundary pattern can be described without planar
charts, by the arcs that leave its points.

## Main definition and result

* `Published5.HasValence P x n`: near `x` the set `P` consists of `n` arcs that leave `x`.
* `Published5.isBoundaryPattern_iff_hasValence`: on a surface the boundary patterns are the compact
  sets that have valence two or three at each of their points.
-/

open Set Topology MarkedSurface unitInterval

namespace Published5

variable {S : Type*} [TopologicalSpace S] {P : Set S}

/-- The local shape of a set at `p` depends only on the part of the set in an open
neighbourhood of `p`. -/
private theorem planarAt_of_inter_eq {K K' U : Set S} {p : S} {A : Set ℂ}
    (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

/-- The subset `P` has *valence* `n` at the point `x`: near `x` it consists of `n` arcs that leave
`x` and have no other common point. -/
def HasValence (P : Set S) (x : S) (n : ℕ) : Prop :=
  ∃ (γ : Fin n → I → S) (U : Set S), (∀ i, IsEmbedding (γ i) ∧ γ i 0 = x) ∧
    (∀ i j, i ≠ j → range (γ i) ∩ range (γ j) = {x}) ∧ IsOpen U ∧ x ∈ U ∧
      P ∩ U = (⋃ i, range (γ i)) ∩ U

/-- A star with `n` rays has valence `n` at its centre. -/
theorem hasValence_of_planarAt_star [T2Space S] {x : S} {D : Finset ℂ} (hD : ∀ u ∈ D, ‖u‖ = 1)
    (h : PlanarAt P x (MarkedSurface.star D)) : HasValence P x D.card := by
  obtain ⟨e, hx, hx0, he⟩ := h
  rw [image_inter_source_eq_iff] at he
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (hx0 ▸ e.map_source hx : (0 : ℂ) ∈ e.target))
  have hu0 : ∀ u : D, (u : ℂ) ≠ 0 := fun u h => by simpa [h] using hD u u.2
  have hmem : ∀ (u : D) (t : I), ((t * ε : ℝ) : ℂ) * u ∈ e.target := fun u t => hball (by
    rw [mem_closedBall_zero_iff, norm_mul, hD u u.2, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg t.2.1 hε.le)]
    exact mul_le_of_le_one_left hε.le t.2.2)
  have hnorm : ∀ (u : D) (t : I), ‖((t * ε : ℝ) : ℂ) * u‖ = t * ε := fun u t => by
    rw [norm_mul, hD u u.2, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg t.2.1 hε.le)]
  have heq : ∀ {u v : D} {s t : I},
      e.symm (((s * ε : ℝ) : ℂ) * u) = e.symm (((t * ε : ℝ) : ℂ) * v) →
        s = t ∧ ((s : ℝ) = 0 ∨ u = v) := fun {u v s t} h => by
    have h1 := e.symm.injOn (hmem u s) (hmem v t) h
    have h2 : (s : ℝ) = t := mul_right_cancel₀ hε.ne' (by rw [← hnorm u s, h1, hnorm])
    refine ⟨Subtype.ext h2, or_iff_not_imp_left.2 fun h0 => Subtype.ext ?_⟩
    rw [← h2] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_ne_zero h0 hε.ne')) h1
  have hzero : e.symm 0 = x := hx0 ▸ e.left_inv hx
  let γ : D → I → S := fun u t => e.symm (((t * ε : ℝ) : ℂ) * u)
  have hγ0 : ∀ u, γ u 0 = x := fun u => by simp [γ, hzero]
  have hγ : ∀ u, Continuous (γ u) := fun u =>
    e.continuousOn_symm.comp_continuous (by fun_prop) (hmem u)
  refine ⟨fun i => γ (D.equivFin.symm i), e.source ∩ e ⁻¹' Metric.ball 0 ε,
    fun i => ⟨((hγ _).isClosedEmbedding fun s t h => (heq h).1).isEmbedding, hγ0 _⟩,
    fun i j hij => Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, hγ0 _⟩, 0, hγ0 _⟩),
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hx, hx0 ▸ Metric.mem_ball_self hε⟩, ?_⟩
  · rintro _ ⟨⟨s, rfl⟩, t, hst⟩
    obtain ⟨rfl, h0 | h⟩ := heq hst
    · simp [γ, h0, hzero]
    · exact absurd (D.equivFin.symm.injective h).symm hij
  · ext y
    refine and_congr_left fun hyU => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨u, hu, t, ht, hyt⟩ := (he y hyU.1).1 hy
      have htε : t < ε := by
        have := mem_ball_zero_iff.1 hyU.2
        rwa [hyt, norm_mul, hD u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at this
      refine mem_iUnion.2 ⟨D.equivFin ⟨u, hu⟩,
        ⟨t / ε, div_nonneg ht hε.le, (div_le_one hε).2 htε.le⟩, ?_⟩
      simp only [γ, Equiv.symm_apply_apply, div_mul_cancel₀ t hε.ne', ← hyt]
      exact e.left_inv hyU.1
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      refine (he _ hyU.1).2 ?_
      rw [e.right_inv (hmem _ t)]
      exact ⟨_, (D.equivFin.symm i).2, t * ε, mul_nonneg t.2.1 hε.le, rfl⟩

section Surface

variable [T2Space S] (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {x : S}
include hS

/-- On a surface a set of valence `n` is a star with `n` rays in a planar chart. -/
theorem HasValence.exists_star {n : ℕ} (h : HasValence P x n) :
    ∃ D : Finset ℂ, D.card = n ∧ (∀ u ∈ D, ‖u‖ = 1) ∧ PlanarAt P x (MarkedSurface.star D) := by
  obtain ⟨γ, U, hγ, hd, hU, hxU, hPU⟩ := h
  obtain ⟨e, he⟩ := hS x
  obtain ⟨D, hDc, hDn, hD⟩ := exists_star_biUnion (ρ := fun i => range (γ i))
    ⟨e.transHomeomorph (Homeomorph.addRight (-e x)), he, by simp⟩ Finset.univ
    (fun i _ => Jordan.IsArc.of_path ⟨⟨γ i, (hγ i).1.continuous⟩, (hγ i).2, rfl⟩ (hγ i).1.injective)
    fun i _ j _ hij => (hd i j hij).le
  refine ⟨D, hDc.trans (Finset.card_fin n), hDn, planarAt_of_inter_eq hD hU hxU ?_⟩
  simpa using hPU.symm

/-- On a surface a set of valence two is a line in a planar chart. -/
theorem HasValence.planarAt_line (h : HasValence P x 2) : PlanarAt P x {z | z.im = 0} := by
  obtain ⟨γ, U, hγ, hd, hU, hxU, hPU⟩ := h
  obtain ⟨e, he⟩ := hS x
  have harc : ∀ i, Jordan.IsArc (range (γ i)) x (γ i 1) := fun i =>
    Jordan.IsArc.of_path ⟨⟨γ i, (hγ i).1.continuous⟩, (hγ i).2, rfl⟩ (hγ i).1.injective
  have h := (harc 0).symm.union (harc 1) (hd 0 1 (by decide))
  refine planarAt_of_inter_eq (planarAt_of_isArc_of_mem_source e h (Or.inl (harc 0).left_mem)
    (harc 0).ne (harc 1).ne he) hU hxU ?_
  rw [hPU]
  congr 1
  ext y
  simp [Fin.exists_fin_two]

/-- On a surface the points of valence two are those at which the set is a line. -/
theorem hasValence_two_iff : HasValence P x 2 ↔ PlanarAt P x {z | z.im = 0} := by
  refine ⟨fun h => h.planarAt_line hS, fun h => ?_⟩
  rw [line_eq_rays] at h
  have := hasValence_of_planarAt_star (D := {1, -1}) (by simp) h
  rwa [Finset.card_pair (by norm_num)] at this

/-- **Boundary patterns are the trivalent graphs.**  A subset of a surface is a boundary pattern if
and only if it is compact and has valence two or three at each of its points. -/
theorem isBoundaryPattern_iff_hasValence :
    IsBoundaryPattern P ↔ IsCompact P ∧ ∀ x ∈ P, HasValence P x 2 ∨ HasValence P x 3 :=
  and_congr_right fun _ => forall₂_congr fun _ _ => or_congr (hasValence_two_iff hS).symm
    ⟨fun ⟨_, hc, hn, h⟩ => hc ▸ hasValence_of_planarAt_star hn h, fun h => h.exists_star hS⟩

end Surface

end Published5
