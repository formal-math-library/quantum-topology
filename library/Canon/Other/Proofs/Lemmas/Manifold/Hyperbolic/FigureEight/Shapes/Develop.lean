import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.TileWeights
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Point
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Holonomy

/-!
# The developing maps of figure-eight structures of any shape

For every Riley pair the pairings extend to a representation of the figure-eight group, and the
tetrahedra, their weights twisted by the shifts, fit together along the faces to a map of
hyperbolic space equivariant for it.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.developing_smul`
-/

noncomputable section

open Matrix Set Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

/-- The products of the deformed pairings round the cycles of edges are one. -/
theorem cycleRelator_pairing {P : Parameters} (hP : P.IsRiley) (c : Fin 2) :
    cycleRelator (P.pairing) c = 1 := by
  fin_cases c
  · simp [cycleRelator, cycleElt, crossing, pairing]
  · have h := hP.riley_relation
    rw [← mul_inv_eq_one] at h
    simp only [_root_.mul_inv_rev, inv_inv] at h
    simp [cycleRelator, cycleElt, crossing, pairing]
    rw [← h]
    group

/-- The isometries of the deformed pairings. -/
def pairingIsometry (P : Parameters) (f : Fin 4) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (P.pairing f)

/-- The pairings extend to a representation of the figure-eight group. -/
theorem exists_representation {P : Parameters} (hP : P.IsRiley) :
    ∃ ρ : figureEightGroup →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
      ∀ f, ρ (groupPairing f) = P.pairingIsometry f := by
  refine exists_hom_groupPairing ?_ fun c => ?_
  · simp [pairingIsometry, pairing]
  · change cycleRelator (toIsometryEquiv ∘ P.pairing) c = 1
    rw [cycleRelator, ← map_cycleElt, Function.comp_apply, ← map_mul]
    exact (congrArg toIsometryEquiv (cycleRelator_pairing hP c)).trans (map_one _)

/-- The point of a deformed tetrahedron given by twisted weights. -/
def cellPoint (P : Parameters) (i : Fin 2) (u : Fin 4 → ℝ) : UpperHalfSpace3 :=
  formPoint (nullSum (P.cusp i) (weightTwist (P.shift i) u))

/-- The form of twisted weights is positive definite. -/
theorem nullSum_weight_pos {P : Parameters} (hP : P.IsRiley) (i : Fin 2) {u : Fin 4 → ℝ}
    (hu : IsWeight u) :
    0 < (nullSum (P.cusp i) u 1 1).re ∧ 0 < (nullSum (P.cusp i) u).det.re := by
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using hu.sum_eq_one
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ u l ≠ 0 := by
    by_contra h
    push Not at h
    exact hu.ne_one k
      ((Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun l _ hl => h l hl).symm.trans
        hu.sum_eq_one)
  exact nullSum_pos hu.nonneg ((hu.nonneg k).lt_of_ne' hk) ((hu.nonneg l).lt_of_ne' hl)
    (hP.cusp_independent i hlk.symm)

/-- Each pairing takes the deformed point of a point of its face to that of the glued point. -/
theorem cellPoint_pairing {P : Parameters} (hP : P.IsRiley) {f : Fin 4} {u : Fin 4 → ℝ}
    (hu : IsWeight u) (hf : u f = 0) :
    P.pairing f • P.cellPoint 0 u = P.cellPoint 1 (u ∘ (pairingEquiv f).symm) := by
  set σ := pairingEquiv f with hσ
  set w := weightTwist (P.shift 0) u with hw
  set u' := u ∘ σ.symm with hu'
  have hmem := hu.mem_stdSimplex
  have hwf : ∀ k, w k ≠ 0 → k ≠ f := fun k hk h => hk (by
    rw [hw, weightTwist_eq_zero_iff hmem, h, hf])
  have hw1 : IsWeight w := isWeight_weightTwist _ hu
  have hne : ∀ k, P.factor f k ≠ 0 := hP.factor_ne_zero f
  set L := fun k => P.logFactor f k with hL
  set z := fun k => Complex.normSq (P.factor f k) * w k with hz
  have hS : 0 < ∑ k, z k := by
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra h
      push Not at h
      simpa [h] using hw1.sum_eq_one
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Complex.normSq_nonneg _) (hw1.nonneg j))
      ⟨k, Finset.mem_univ k, mul_pos (Complex.normSq_pos.2 (hne k))
        ((hw1.nonneg k).lt_of_ne' hk)⟩
  have htwist : weightTwist (P.shift 1) u' ∘ σ = fun k => (∑ j, z j)⁻¹ * z k := by
    rw [← weightTwist_comp σ u', show u' ∘ σ = u by ext; simp [hu'],
      weightTwist_congr (d' := fun j l => P.shift 0 j l + (L j - L l)) fun j l hj hl => by
        rw [hσ, pairingEquiv_apply, pairingEquiv_apply, hP.shift_pairingPerm f j l
          (fun h => hj (h ▸ hf)) fun h => hl (h ▸ hf)]
        ring]
    funext k
    rw [weightTwist_add_sub L hmem k]
    simp only [hL, logFactor, Real.exp_log (Complex.normSq_pos.2 (hne _)), hz, hw]
    rw [inv_mul_eq_div]
  have himage : (P.pairing f : Matrix (Fin 2) (Fin 2) ℂ) * nullSum (P.cusp 0) w *
      (P.pairing f : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = nullSum (P.cusp 1 ∘ σ) z := by
    rw [← nullSum_mulVec, hz, ← nullSum_smul_vectors]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne (w k) 0 with hk | hk
    · simp [hk]
    · simp [hP.pairing_mulVec f k (hwf k hk), hσ, pairingEquiv_apply]
  obtain ⟨h11, hdet⟩ := nullSum_weight_pos hP 0 hw1
  have hu1 : IsWeight u' := ⟨fun k => hu.nonneg _, (Equiv.sum_comp σ.symm u).trans hu.sum_eq_one,
    fun k => hu.ne_one _⟩
  obtain ⟨h11', hdet'⟩ := nullSum_weight_pos hP 1 (isWeight_weightTwist (P.shift 1) hu1)
  rw [cellPoint, cellPoint, ← hw, ← formPoint_congr _ (isHermitian_nullSum _ _) h11 hdet, himage,
    ← formPoint_smul_form (isHermitian_nullSum _ _) h11' hdet' hS, ← nullSum_comp σ (P.cusp 1),
    ← nullSum_smul_weights, htwist]
  congr 2
  funext k
  simp only [mul_inv_cancel_left₀ hS.ne']

/-- The deformed representation: for a Riley pair the one that takes the pairings to
the deformed pairings; otherwise trivial. -/
def holonomy (P : Parameters) : figureEightGroup →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
  open scoped Classical in if h : P.IsRiley then (exists_representation h).choose else 1

/-- The representation takes the pairings to the deformed pairings. -/
theorem holonomy_groupPairing {P : Parameters} (hP : P.IsRiley) (f : Fin 4) :
    P.holonomy (groupPairing f) = P.pairingIsometry f := by
  rw [holonomy, dif_pos hP]
  exact (exists_representation hP).choose_spec f

/-- The point of a tile develops to the point of the moved deformed tetrahedron. -/
def tileImage (P : Parameters) (t : Tile) (x : UpperHalfSpace3) : UpperHalfSpace3 :=
  P.holonomy t.1 (P.cellPoint t.2 (weightsAt t.2 (t.1⁻¹ • x)))

/-- The deformed developing map. -/
def developing (P : Parameters) (x : UpperHalfSpace3) : UpperHalfSpace3 :=
  P.tileImage (exists_mem_tile x).choose x

variable {P : Parameters}

/-- All tiles at a point give it one image. -/
theorem developing_eq (hP : P.IsRiley) {t : Tile} {x : UpperHalfSpace3} (hx : x ∈ tile t) :
    P.developing x = P.tileImage t x := by
  refine tile_induction (F := fun t => P.tileImage t x) (fun γ f h0 h1 => ?_)
    (exists_mem_tile x).choose_spec hx
  obtain ⟨hf, hw⟩ := weights_of_mem_neighbour h0 h1
  simp only [tileImage, neighbour, hw, map_mul, map_inv, holonomy_groupPairing hP]
  rw [← cellPoint_pairing hP (weightsAt_of_mem h0).1 hf]
  change _ = P.holonomy γ ((P.pairingIsometry f).symm (P.pairingIsometry f _))
  rw [IsometryEquiv.symm_apply_apply]

/-- The image of a point given by weights in a tile. -/
theorem developing_smul_develop (hP : P.IsRiley) (γ : figureEightGroup) (i : Fin 2)
    {u : Fin 4 → ℝ} (hu : IsWeight u) :
    P.developing (γ • develop i u) = P.holonomy γ (P.cellPoint i u) := by
  rw [developing_eq hP (t := (γ, i)) ⟨u, hu, rfl⟩, tileImage, inv_smul_smul, weightsAt_develop i hu]

/-- The developing map is equivariant. -/
theorem developing_smul (hP : P.IsRiley) (γ : figureEightGroup) (x : UpperHalfSpace3) :
    P.developing (γ • x) = P.holonomy γ (P.developing x) := by
  obtain ⟨⟨δ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  rw [← mul_smul, developing_smul_develop hP _ i hu, developing_smul_develop hP _ i hu, map_mul]
  rfl


end Canon.UpperHalfSpace3.FigureEight.Parameters

end
