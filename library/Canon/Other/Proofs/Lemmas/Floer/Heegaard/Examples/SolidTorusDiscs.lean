import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.SegmentDisc
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Meridian discs of a solid torus at equal distances

Thin neighbourhoods of `n ≥ 1` meridian discs at equal distances leave `n` balls of a solid torus.
-/

noncomputable section

open Metric Set Function Topology

namespace Canon.Floer.Heegaard.Examples

/-- The point of the circle at the `k`-th of `n` equal divisions. -/
def divisionPoint (n k : ℕ) : Circle :=
  AddCircle.homeomorphCircle one_ne_zero (((k : ℝ) / n : ℝ) : UnitAddCircle)

/-- Two numbers give the same point of the circle exactly if they differ by an integer. -/
theorem circlePoint_eq_iff {s t : ℝ} :
    AddCircle.homeomorphCircle one_ne_zero (s : UnitAddCircle) =
      AddCircle.homeomorphCircle one_ne_zero (t : UnitAddCircle) ↔ ∃ m : ℤ, s - t = m := by
  rw [(AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

/-- The point at the distance `x` from the `i`-th of `n` divisions, in units of their distance. -/
def nearDivision (n i : ℕ) (x : ℝ) : Circle :=
  AddCircle.homeomorphCircle one_ne_zero ((((i : ℝ) + x) / n : ℝ) : UnitAddCircle)

theorem continuous_nearDivision (n i : ℕ) : Continuous (nearDivision n i) :=
  (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' _).comp (by fun_prop))

theorem nearDivision_zero (n i : ℕ) : nearDivision n i 0 = divisionPoint n i := by
  rw [nearDivision, divisionPoint, add_zero]

/-- Points less than one unit apart from two divisions agree only if the divisions do. -/
theorem nearDivision_inj {n : ℕ} {i j : Fin n} {x y : ℝ} (hxy : |x - y| < 1)
    (h : nearDivision n i x = nearDivision n j y) : i = j ∧ x = y := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  obtain ⟨m, hm⟩ := circlePoint_eq_iff.1 h
  rw [div_sub_div_same, div_eq_iff hn.ne'] at hm
  have hz : x - y = (((n : ℤ) * m - (i : ℕ) + (j : ℕ) : ℤ) : ℝ) := by push_cast; linarith
  have h0 : (n : ℤ) * m - (i : ℕ) + (j : ℕ) = 0 := by
    rw [hz, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hxy
    exact Int.abs_lt_one_iff.1 hxy
  have hm0 : m = 0 := by
    have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.isLt
    rcases lt_trichotomy m 0 with h' | h' | h'
    · nlinarith [Int.natCast_nonneg (i : ℕ)]
    · exact h'
    · nlinarith [Int.natCast_nonneg (j : ℕ)]
  subst hm0
  rw [h0, Int.cast_zero] at hz
  exact ⟨Fin.ext (by omega), sub_eq_zero.1 hz⟩

/-- Every point of the circle is within `3 / 4` units after or less than `1 / 4` before one of the
divisions. -/
theorem exists_nearDivision_eq {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ (i : Fin n) (x : ℝ), x ∈ Ioc (-1 / 4 : ℝ) (3 / 4) ∧ nearDivision n i x = z := by
  obtain ⟨q, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k : ℤ := ⌈t * n - 3 / 4⌉ with hk
  have hr : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hr' : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, t * n - k, ⟨?_, ?_⟩, circlePoint_eq_iff.2 ⟨-(k / n), ?_⟩⟩
  · linarith [Int.ceil_lt_add_one (t * n - 3 / 4)]
  · linarith [Int.le_ceil (t * n - 3 / 4)]
  · have hcast : (((k % (n : ℤ)).toNat : ℕ) : ℝ) = ((k % (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hr
    have hdiv : ((k % (n : ℤ) : ℤ) : ℝ) + n * ((k / n : ℤ) : ℝ) = k := by
      exact_mod_cast Int.emod_add_mul_ediv k n
    simp only [hcast]
    push_cast
    rw [div_sub' hn'.ne', div_eq_iff hn'.ne']
    linarith

/-- Meridian discs at the division points cut an embedded solid torus into balls. -/
theorem boundsDiscSystem_divisions {M : Type*} [TopologicalSpace M] {f : SolidTorus → M}
    (hf : IsEmbedding f) {F : Set M} (hF : F = f '' SolidTorus.boundary) {n : ℕ} (hn : 0 < n)
    (c : Fin n → Set M)
    (hc : ∀ i, c i = f '' (SolidTorus.boundaryMap '' {t | t.1 = divisionPoint n i})) :
    BoundsDiscSystem (range f) F c := by
  let φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e : Fin n → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → SolidTorus :=
    fun i w => (nearDivision n i ((w.2 : ℝ) / 4), ⟨φ w.1.1, mem_closedBall_zero_iff.2
      ((φ.norm_map _).trans_le (mem_closedBall_zero_iff.1 w.1.2))⟩)
  have hsmall : ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1,
      |(w.2 : ℝ) / 4| ≤ 1 / 4 := fun w => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_le.2 w.2.2]
  have hb : ∀ p : SolidTorus, p ∈ SolidTorus.boundary ↔ ‖(p.2 : ℂ)‖ = 1 := fun p =>
    ⟨fun ⟨t, ht⟩ => ht ▸ by simp [SolidTorus.boundaryMap, Circle.norm_coe],
      fun h => ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩⟩
  have hemb : ∀ i, IsEmbedding (e i) := fun i => by
    refine (Continuous.isClosedEmbedding
      (((continuous_nearDivision n i).comp (by fun_prop)).prodMk (by fun_prop))
      fun w w' h => ?_).isEmbedding
    have h2 := (nearDivision_inj (x := (w.2 : ℝ) / 4) (y := (w'.2 : ℝ) / 4) (i := i) (j := i)
      (by linarith [abs_sub (w.2 / 4 : ℝ) (w'.2 / 4), hsmall w, hsmall w'])
      (congrArg Prod.fst h)).2
    exact Prod.ext (Subtype.ext (φ.injective (congrArg (fun p : SolidTorus => (p.2 : ℂ)) h)))
      (Subtype.ext (by linarith))
  let P : Fin n → Set SolidTorus := fun k =>
    range fun p : Icc (1 / 4 : ℝ) (3 / 4) × ClosedDisc => (nearDivision n k p.1.1, p.2)
  have hPemb : ∀ k : Fin n, IsClosedEmbedding
      fun p : Icc (1 / 4 : ℝ) (3 / 4) × ClosedDisc => (nearDivision n k p.1.1, p.2) := fun k => by
    refine Continuous.isClosedEmbedding
      (((continuous_nearDivision n k).comp (by fun_prop)).prodMk continuous_snd) fun p q h => ?_
    have h2 := (nearDivision_inj (x := p.1.1) (y := q.1.1) (i := k) (j := k) (by
      rw [abs_lt]; constructor <;> linarith [p.1.2.1, p.1.2.2, q.1.2.1, q.1.2.2])
      (congrArg Prod.fst h)).2
    exact Prod.ext (Subtype.ext h2) (congrArg Prod.snd h :)
  have hmain : BoundsDiscSystem univ SolidTorus.boundary
      (fun i : Fin n => SolidTorus.boundaryMap '' {t | t.1 = divisionPoint n i}) := by
    refine boundsDiscSystem_of_pieces e (fun i => ⟨hemb i, subset_univ _, fun w => ?_, ?_⟩)
      (fun i j hij => ?_) P ?_ (fun k => (hPemb k).isClosed_range) (fun j k hjk => ?_) fun k => ?_
    · rw [hb]
      simp [e]
    · ext p
      constructor
      · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
        obtain ⟨⟨z, v⟩, h⟩ := (hb (e i w)).2 (by simpa [e] using hw)
        refine ⟨(z, v), ?_, h⟩
        show z = _
        rw [← nearDivision_zero, show z = _ from congrArg Prod.fst h]
        simp [e, ht]
      · rintro ⟨⟨z, v⟩, rfl : z = divisionPoint n i, rfl⟩
        refine ⟨(⟨φ.symm v, by simp [Circle.norm_coe]⟩, ⟨0, by norm_num⟩),
          ⟨by simp [Circle.norm_coe], rfl⟩, Prod.ext ?_ (Subtype.ext (φ.apply_symm_apply _))⟩
        simp [e, nearDivision_zero, SolidTorus.boundaryMap]
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, rfl⟩ ⟨w', h⟩
      exact hij (nearDivision_inj
        (by linarith [abs_sub (w.2 / 4 : ℝ) (w'.2 / 4), hsmall w, hsmall w'])
        (congrArg Prod.fst h).symm).1
    · ext ⟨z, v⟩
      simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, mem_image, mem_ofPred_eq, not_exists,
        not_and]
      obtain ⟨i, x, hx, rfl⟩ := exists_nearDivision_eq hn z
      constructor
      · intro hno
        refine ⟨i, (⟨x, le_of_not_gt fun hlt => hno i (⟨φ.symm v, ?_⟩, ⟨4 * x, ?_⟩) ?_ ?_,
          hx.2⟩, v), rfl⟩
        · exact mem_closedBall_zero_iff.2
            ((φ.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 v.2))
        · constructor <;> linarith [hx.1]
        · rw [abs_lt]; constructor <;> linarith [hx.1]
        · exact Prod.ext (by simp [e]) (Subtype.ext (φ.apply_symm_apply _))
      · rintro ⟨k, p, hp⟩ j w hw h
        have h' := congrArg Prod.fst (hp.trans h.symm)
        have hw' : |(w.2 : ℝ)| < 1 := hw
        have hlt : |p.1.1 - (w.2 : ℝ) / 4| < 1 := by
          rw [abs_lt] at hw' ⊢; constructor <;> linarith [p.1.2.1, p.1.2.2]
        linarith [(nearDivision_inj hlt h').2, p.1.2.1, (abs_lt.1 hw').2]
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, h⟩
      exact hjk (nearDivision_inj (by
        rw [abs_lt]; constructor <;> linarith [p.1.2.1, p.1.2.2, q.1.2.1, q.1.2.2])
        (congrArg Prod.fst h).symm).1
    · obtain ⟨ψ⟩ := nonempty_Icc_prod_closedDisc_homeomorph (a := (1 / 4 : ℝ)) (b := 3 / 4)
        (by norm_num)
      exact ⟨(hPemb k).isEmbedding.toHomeomorph.symm.trans ψ⟩
  have h := hmain.image (f := f) (hf.comp IsEmbedding.subtypeVal)
  rw [image_univ, inter_univ, ← hF] at h
  rwa [show c = _ from funext hc]

end Canon.Floer.Heegaard.Examples

end
