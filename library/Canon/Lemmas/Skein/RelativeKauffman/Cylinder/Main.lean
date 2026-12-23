/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Algebra
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureForm
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Matchings
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Motion
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.MotionMap
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport
import Canon.Lemmas.Skein.RelKauffman.Spanning
import Canon.Lemmas.LinkPoly.KauffmanOrder
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# The basis of the relative Kauffman skein module of the cylinder

The relative Kauffman skein module of the cylinder with `2n` framed points on its lateral
surface, divided by the relations removing a trivial component, is free with a basis of
`(2n - 1)!!` elements: the classes of one link of rectangles for every way of joining the framed
points in pairs.

* They span: for the standard framed points and the standard orientation this is
  `Skein.RelKauffmanCylinder.exists_span_std`; other framed points are reached by a motion of the
  framed points on the lateral surface (`Skein.RelKauffmanCylinder.exists_motion`,
  `Skein.RelKauffmanCylinder.exists_linearMap_of_motion`) and a renumbering, the other
  orientation by a reflection.
* They are linearly independent: the closure pairings
  (`Skein.RelKauffmanCylinder.exists_form`) give a square matrix of values of link diagrams whose
  determinant does not vanish (`Skein.RelKauffmanCylinder.det_zpow_mul_value_ne_zero`).

## Main results

* `Skein.RelKauffmanCylinder.exists_span`: the links of rectangles span.
* `Skein.RelKauffmanCylinder.nonempty_basis`: the module has a basis of `(2n - 1)!!` elements.
-/

open scoped Manifold ContDiff Topology

open Set Diagram LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ### The links of rectangles span -/

/-- A link of rectangles is a relative link. -/
theorem IsMatched.isRelLink {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3} {m : Equiv.Perm (Fin (2 * n))}
    {L : Set E3} (h : IsMatched ξ m L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L := by
  obtain ⟨a, ha, rfl, -⟩ := h
  refine ⟨0, n, fun i => i.elim0, a, ha, ?_⟩
  ext p
  simp only [bandSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact Or.inr hp
  · rintro (⟨i, -⟩ | hp)
    · exact i.elim0
    · exact hp

/-- The conjugate of a matching is a matching. -/
def Matching.conj {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) (m : Matching n) : Matching n :=
  ⟨σ * m.1 * σ⁻¹, by
    have h1 : σ * m.1 * σ⁻¹ * (σ * m.1 * σ⁻¹) = σ * (m.1 * m.1) * σ⁻¹ := by group
    rw [h1, m.2.1]
    group, fun i h => m.2.2 (σ⁻¹ i) (by
    have h2 : (σ * m.1 * σ⁻¹) i = σ (m.1 (σ⁻¹ i)) := rfl
    rw [h2] at h
    have h3 := congrArg (fun i => (σ⁻¹ : Equiv.Perm (Fin (2 * n))) i) h
    simpa using h3)⟩

/-- **Relative spanning for the standard orientation and all framed points**: from
`exists_span_std`, `exists_motion`, `exists_linearMap_of_motion` and `exists_linearEquiv_relabel`.
-/
theorem exists_span_euclidean {R : Type*} [CommRing R] (a x : Rˣ) (n : ℕ)
    (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    ∃ T : Matching n → Directed.RelLink 𝓘(ℝ, E3) cyl ξ, (∀ m, IsMatched ξ m.1 (T m).1) ∧
      Submodule.span R (range fun m => qmk (Manifold.Orientation.euclidean 3) ξ a x (T m)) = ⊤ := by
  obtain ⟨θ, w, σ, P, hθ, hP, hP0, hP1⟩ := exists_motion ξ hξ hside
  obtain ⟨T₀, hT₀, hspan₀⟩ := exists_span_std (R := R) a x hθ
  obtain ⟨f, hfs, hfm⟩ := exists_linearMap_of_motion (Manifold.Orientation.euclidean 3) a x hP
    hP0 hP1
  obtain ⟨e, he⟩ := exists_linearEquiv_relabel (Manifold.Orientation.euclidean 3) a x
    (stdPts θ w) σ
  -- the standard tangle of the conjugate matching, read with the renumbered points
  have hrel : ∀ m' : Matching n, IsMatched (fun i => stdPts θ w (σ i)) m'.1
      (T₀ (Matching.conj σ m')).1 :=
    fun m' => (isMatched_relabel (stdPts θ w) σ m'.1 _).2 (hT₀ (Matching.conj σ m'))
  choose T hT hfT using fun m' : Matching n =>
    hfm m'.1 ⟨(T₀ (Matching.conj σ m')).1, (hrel m').isRelLink⟩ (hrel m')
  refine ⟨T, hT, ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨y₁, rfl⟩ := hfs y
  obtain ⟨y₀, rfl⟩ := e.symm.surjective y₁
  have hy₀ : y₀ ∈ Submodule.span R (range fun m =>
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T₀ m)) := by
    rw [hspan₀]
    exact Submodule.mem_top
  induction hy₀ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    -- `m` is the conjugate of `m' = σ⁻¹ m σ`
    have hm : Matching.conj σ (Matching.conj σ⁻¹ m) = m := by
      apply Subtype.ext
      show σ * (σ⁻¹ * m.1 * σ⁻¹⁻¹) * σ⁻¹ = m.1
      group
    have hz : e.symm (qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T₀ m)) =
        qmk (Manifold.Orientation.euclidean 3) (fun i => stdPts θ w (σ i)) a x
          ⟨(T₀ (Matching.conj σ (Matching.conj σ⁻¹ m))).1,
            (hrel (Matching.conj σ⁻¹ m)).isRelLink⟩ := by
      rw [LinearEquiv.symm_apply_eq, he _ _ (T₀ (Matching.conj σ (Matching.conj σ⁻¹ m))).2, hm]
    rw [hz, hfT]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hz hz'
  | smul r z _ hz =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ r hz

/-- The reflection `(x, y, z) ↦ (x, -y, z)` is an involution. -/
theorem mirror_mirror (p : E3) :
    (!₂[(!₂[p 0, -p 1, p 2] : E3) 0, -(!₂[p 0, -p 1, p 2] : E3) 1, (!₂[p 0, -p 1, p 2] : E3) 2] :
      E3) = p := by
  ext i
  fin_cases i <;> simp

/-- **Relative spanning**, for either orientation: from `exists_span_euclidean` and
`exists_linearEquiv_mirror`. -/
theorem exists_span (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ)
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    ∃ T : Matching n → Directed.RelLink 𝓘(ℝ, E3) cyl ξ, (∀ m, IsMatched ξ m.1 (T m).1) ∧
      Submodule.span R (range fun m => qmk o ξ a x (T m)) = ⊤ := by
  rcases Manifold.Orientation.eq_or_eq_neg o (Manifold.Orientation.euclidean 3) with rfl | rfl
  · exact exists_span_euclidean a x n ξ hξ hside
  · obtain ⟨hξ', hside'⟩ := isFramedPoints_mirror ξ hξ hside
    obtain ⟨T', hT', hspan'⟩ := exists_span_euclidean (R := R) a x n _ hξ' hside'
    obtain ⟨f, hf⟩ := exists_linearEquiv_mirror (R := R) a x ξ hξ
    have himg : ∀ S : Set E3, (fun p : E3 => (!₂[p 0, -p 1, p 2] : E3)) ''
        ((fun p : E3 => (!₂[p 0, -p 1, p 2] : E3)) '' S) = S := by
      intro S
      rw [Set.image_image]
      have h1 : (fun p : E3 => (!₂[(!₂[p 0, -p 1, p 2] : E3) 0, -(!₂[p 0, -p 1, p 2] : E3) 1,
          (!₂[p 0, -p 1, p 2] : E3) 2] : E3)) = fun p => p := funext mirror_mirror
      rw [h1]
      exact Set.image_id' S
    have hm : ∀ m : Matching n, IsMatched ξ m.1
        ((fun p : E3 => (!₂[p 0, -p 1, p 2] : E3)) '' (T' m).1) := by
      intro m
      rw [← isMatched_mirror ξ m.1, himg]
      exact hT' m
    refine ⟨fun m => ⟨_, (hm m).isRelLink⟩, hm, ?_⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨y', rfl⟩ := f.symm.surjective y
    have hy' : y' ∈ Submodule.span R (range fun m =>
        qmk (Manifold.Orientation.euclidean 3) _ a x (T' m)) := by
      rw [hspan']
      exact Submodule.mem_top
    induction hy' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, rfl⟩ := hz
      have hz : f.symm (qmk (Manifold.Orientation.euclidean 3) _ a x (T' m)) =
          qmk (-Manifold.Orientation.euclidean 3) ξ a x ⟨_, (hm m).isRelLink⟩ := by
        rw [LinearEquiv.symm_apply_eq]
        exact (hf ⟨_, (hm m).isRelLink⟩ (T' m) (himg _).symm).symm
      rw [hz]
      exact Submodule.subset_span ⟨m, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add z z' _ _ hz hz' =>
      rw [map_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [map_smul]
      exact Submodule.smul_mem _ r hz

/-! ### The basis -/

/-- **The theorem**: the basis of the relative Kauffman skein module of the cylinder, with `cyl`
for the cylinder. -/
theorem nonempty_basis (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
      (LaurentPolynomial (LaurentPolynomial ℤ))
      (Directed.RelKauffmanSkeinModule o cyl ξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ
          (LaurentPolynomial (LaurentPolynomial ℤ)) a x)) := by
  classical
  obtain ⟨T, hT, hspan⟩ := exists_span o a x n ξ hξ hside
  choose φ hφ using fun m' : Matching n =>
    exists_form o a x n ξ hξ hside m' ⟨(T m').1, hT m'⟩
  choose P e hval hle hiff hpos using fun m' m : Matching n => hφ m' m (T m) (hT m)
  have hdet := det_zpow_mul_value_ne_zero a x ha hx n P e (fun i => (hiff i i).2 rfl)
    (fun i j hij => by
    have hlt : (P i j).numComponentsB < n :=
      lt_of_le_of_ne (hle i j) fun h => hij ((hiff i j).1 h).symm
    exact ⟨hpos i j (by omega), hlt⟩)
  have hb := nonempty_basis_of_det_ne_zero
    (fun m => qmk o ξ a x (T m)) hspan φ (by
      have hM : (Matrix.of fun i j => φ i (qmk o ξ a x (T j))) = Matrix.of fun i j =>
          ((a ^ e i j : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
              LaurentPolynomial (LaurentPolynomial ℤ)) *
            value (-1) a (x : LaurentPolynomial (LaurentPolynomial ℤ))
              (((a : LaurentPolynomial (LaurentPolynomial ℤ)) + ((a⁻¹ : _ˣ) : _)) *
                ((x⁻¹ : _ˣ) : LaurentPolynomial (LaurentPolynomial ℤ)) - 1) (P i j) := by
        funext i j
        exact hval i j
      rw [hM]
      exact hdet)
  obtain ⟨B⟩ := hb
  exact ⟨B.reindex (Fintype.equivFinOfCardEq (card_matchings n))⟩

end RelKauffmanCylinder

end Skein
