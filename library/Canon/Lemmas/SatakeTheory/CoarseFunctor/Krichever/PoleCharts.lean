/-
Two charts of a curve cut out by functions with one pole.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement

/-!
# Two charts of a curve cut out by functions with one pole

On a smooth projective connected curve a function regular away from a given point takes prescribed
values at finitely many other points.  So two functions without common zeros, each with a pole of
the same order at the given point and no other pole, vanish at two given disjoint finite sets of
other points, and the loci where they do not vanish, with the given point, are affine charts with
étale coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_value_eq`: prescribed values and one pole.
* `SatakeTheory.CoarseFunctor.exists_twoChartCover_pole`: the two charts.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField Polynomial ClassicalLanglands
  ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace SatakeTheory.CoarseFunctor

section Field

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsCurveField k K]

/-- **A function with a pole at one place and no other** takes prescribed values at finitely many
other places. -/
theorem exists_forall_value_eq {P : Place k K} {s : Finset (Place k K)} (hs : P ∉ s)
    (a : Place k K → k) :
    ∃ g : K, g ∉ P.ring ∧ (∀ Q ≠ P, g ∈ Q.ring) ∧
      ∀ Q ∈ s, 0 < ord Q (g - algebraMap k K (a Q)) := by
  obtain ⟨t, htP, ht⟩ := LanglandsSpectral.RankOne.exists_poleOnlyAt P
  have htr := IsAffineSet.transcendental_of_notMem htP
  have hts : ∀ Q ∈ s, t ∈ Q.ring := fun Q hQ => ht Q fun h => hs (h ▸ hQ)
  obtain ⟨g, hg, hg'⟩ := exists_strong_approximation_ord htr s hts (fun Q => algebraMap k K (a Q)) 1
  obtain ⟨p, hp, -, hps⟩ := exists_aeval_mul_mem htr s hts t 1
  have hgr : ∀ Q ≠ P, g ∈ Q.ring := fun Q hQ => by
    by_cases h : Q ∈ s
    · have h1 : g - algebraMap k K (a Q) ∈ Q.ring := (hg Q h).elim (fun h => h ▸ zero_mem _)
        fun h => mem_ring_of_ord_nonneg Q (by omega)
      simpa using add_mem h1 (Q.algebraMap_mem (a Q))
    · exact hg' Q (ht Q hQ) h
  by_cases hgP : g ∈ P.ring
  · have hneg := ord_neg_of_notMem P htP
    have ht0 : t ≠ 0 := fun h => htP (h ▸ zero_mem _)
    obtain ⟨h0, h1⟩ := ord_aeval_of_ord_neg P hneg hp
    have hP : g + aeval t p * t ∉ P.ring := fun h =>
      notMem_ring_of_ord_neg P (by
        rw [ord_mul P h0 ht0, h1]
        have : (p.natDegree : ℤ) * ord P t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
        omega) ((add_mem_cancel_left hgP).1 h)
    refine ⟨g + aeval t p * t, hP, fun Q hQ => add_mem (hgr Q hQ)
      (mul_mem (aeval_mem_ring Q (ht Q hQ) p) (ht Q hQ)), fun Q hQ => ?_⟩
    have h2 := (hps Q hQ).2 ht0
    have hne : g - algebraMap k K (a Q) + aeval t p * t ≠ 0 := fun h => hP (by
      rw [show g + aeval t p * t = algebraMap k K (a Q) by linear_combination h]
      exact P.algebraMap_mem _)
    rw [add_sub_right_comm]
    rcases hg Q hQ with h | h
    · rw [h, zero_add]
      omega
    · have := le_ord_add Q hne
      omega
  · refine ⟨g, hgP, hgr, fun Q hQ => ?_⟩
    have := (hg Q hQ).resolve_left fun h => hgP (sub_eq_zero.1 h ▸ P.algebraMap_mem _)
    omega

/-- **Two functions without common zeros** that have a pole of the same order at one place and no
other, and vanish at two disjoint finite sets of other places. -/
theorem exists_pole_zeros_disjoint {P : Place k K} {Z Z' : Finset (Place k K)} (hZ : P ∉ Z)
    (hZ' : P ∉ Z') (h : Disjoint Z Z') :
    ∃ (m : ℕ) (s₀ s₁ : K), 0 < m ∧ s₀ ≠ 0 ∧ s₁ ≠ 0 ∧ ord P s₀ = -m ∧ ord P s₁ = -m ∧
      (∀ Q ≠ P, 0 ≤ ord Q s₀ ∧ 0 ≤ ord Q s₁ ∧ (ord Q s₀ = 0 ∨ ord Q s₁ = 0)) ∧
      (∀ Q ∈ Z, 0 < ord Q s₀) ∧ ∀ Q ∈ Z', 0 < ord Q s₁ := by
  classical
  have hval {g : K} {Q : Place k K} (hg : 0 < ord Q (g - 1)) : ord Q g = 0 := by
    have h1 : g - 1 ≠ 0 := fun h => by simp [h] at hg
    have := (ord_add_eq_of_lt Q one_ne_zero h1 (by rwa [ord_one])).2
    rwa [add_sub_cancel, ord_one] at this
  obtain ⟨g₀, hP₀, hr₀, hv₀⟩ := exists_forall_value_eq (P := P) (s := Z ∪ Z')
    (by simp [hZ, hZ']) fun Q => if Q ∈ Z then (0 : k) else 1
  have hne₀ : g₀ ≠ 0 := fun h => hP₀ (h ▸ zero_mem _)
  have hfin := finite_setOf_ord_ne_zero (k := k) g₀
  let T : Finset (Place k K) := hfin.toFinset.erase P
  obtain ⟨g₁, hP₁, hr₁, hv₁⟩ := exists_forall_value_eq (P := P) (s := Z' ∪ T)
    (by simp [hZ', T]) fun Q => if Q ∈ Z' then (0 : k) else 1
  have hne₁ : g₁ ≠ 0 := fun h => hP₁ (h ▸ zero_mem _)
  have h₀ := ord_neg_of_notMem P hP₀
  have h₁ := ord_neg_of_notMem P hP₁
  obtain ⟨n₀, hn₀⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h₀.le)
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h₁.le)
  have hpos₀ : 0 < n₀ := by omega
  have hpos₁ : 0 < n₁ := by omega
  refine ⟨n₀ * n₁, g₀ ^ n₁, g₁ ^ n₀, Nat.mul_pos hpos₀ hpos₁, pow_ne_zero _ hne₀,
    pow_ne_zero _ hne₁, ?_, ?_, fun Q hQ => ?_, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · rw [ord_pow, neg_eq_iff_eq_neg.1 hn₀]
    push_cast
    ring
  · rw [ord_pow, neg_eq_iff_eq_neg.1 hn₁]
    push_cast
    ring
  · rw [ord_pow, ord_pow]
    have h₂ := (mem_ring_iff Q hne₀).1 (hr₀ Q hQ)
    have h₃ := (mem_ring_iff Q hne₁).1 (hr₁ Q hQ)
    refine ⟨by positivity, by positivity, or_iff_not_imp_left.2 fun h₄ => ?_⟩
    have h₅ : ord Q g₀ ≠ 0 := fun h => h₄ (by rw [h, mul_zero])
    have hQ' : Q ∉ Z' := fun h' => h₅ (hval (by
      have := hv₀ Q (Finset.mem_union_right _ h')
      rwa [if_neg (Finset.disjoint_right.1 h h'), map_one] at this))
    have := hv₁ Q (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hQ, hfin.mem_toFinset.2 h₅⟩))
    rw [if_neg hQ', map_one] at this
    rw [hval this, mul_zero]
  · have := hv₀ Q (Finset.mem_union_left _ hQ)
    rw [if_pos hQ, map_zero, sub_zero] at this
    rw [ord_pow]
    positivity
  · have := hv₁ Q (Finset.mem_union_left _ hQ)
    rw [if_pos hQ, map_zero, sub_zero] at this
    rw [ord_pow]
    positivity

end Field

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- **Two charts with étale coordinates that are the non-vanishing loci of functions with a pole of
one order at a common point** and no other pole. -/
theorem exists_twoChartCover_pole [AlgebraicGeometry.IsIntegral X] (x : closedPoints X) :
    letI := functionFieldAlgebra f
    ∃ (C : TwoChartCover f) (y₀ : Γ(X, C.U₀)) (y₁ : Γ(X, C.U₁)) (m : ℕ) (s₀ s₁ : X.functionField),
      (eval₂RingHom (constants f C.U₀) y₀).Etale ∧ (eval₂RingHom (constants f C.U₁) y₁).Etale ∧
        x.1 ∈ C.U₀ ∧ x.1 ∈ C.U₁ ∧ 0 < m ∧
          ord (toPlace f x) s₀ = -m ∧ ord (toPlace f x) s₁ = -m ∧
          ∀ p : closedPoints X, p ≠ x → 0 ≤ ord (toPlace f p) s₀ ∧ 0 ≤ ord (toPlace f p) s₁ ∧
            (p.1 ∈ C.U₀ ↔ ord (toPlace f p) s₀ = 0) ∧ (p.1 ∈ C.U₁ ↔ ord (toPlace f p) s₁ = 0) := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have hfin (W : X.Opens) [Nonempty W] : {y : closedPoints X | y.1 ∉ W}.Finite := by
    refine Set.Finite.subset ((finite_compl_of_nonempty f W ?_).preimage
      Subtype.val_injective.injOn) fun y hy => ⟨trivial, hy⟩
    exact ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩
  obtain ⟨U, hU, hne, hxU, y, hy⟩ := exists_isAffineOpen_etale f {x}
  obtain ⟨V, hV, hne', hxV, y', hy'⟩ := exists_isAffineOpen_etale f (insert x (hfin U).toFinset)
  replace hxU := hxU x (Finset.mem_singleton_self x)
  let Z (W : X.Opens) [Nonempty W] : Finset (Place k X.functionField) :=
    (hfin W).toFinset.image (toPlace f)
  have hZ (W : X.Opens) [Nonempty W] {p : closedPoints X} : toPlace f p ∈ Z W ↔ p.1 ∉ W := by
    rw [Finset.mem_image]
    refine ⟨fun ⟨q, hq, e⟩ => toPlace_injective f e ▸ (hfin W).mem_toFinset.1 hq,
      fun h => ⟨p, (hfin W).mem_toFinset.2 h, rfl⟩⟩
  obtain ⟨m, s₀, s₁, hm, hne₀, hne₁, h₀, h₁, hs, hs₀, hs₁⟩ := exists_pole_zeros_disjoint
    (P := toPlace f x) (Z := Z U) (Z' := Z V) (fun h => (hZ U).1 h hxU)
    (fun h => (hZ V).1 h (hxV x (Finset.mem_insert_self _ _)))
    (Finset.disjoint_left.2 fun Q hQ hQ' => by
      obtain ⟨p, rfl⟩ := toPlace_surjective f Q
      exact (hZ V).1 hQ' (hxV p (Finset.mem_insert_of_mem ((hfin U).mem_toFinset.2 ((hZ U).1 hQ)))))
  have hord (p : closedPoints X) : ord (toPlace f p) (s₁ * s₀⁻¹) =
      ord (toPlace f p) s₁ - ord (toPlace f p) s₀ := by
    rw [ord_mul _ hne₁ (inv_ne_zero hne₀), ord_inv, sub_eq_add_neg]
  have ht0 := mul_ne_zero hne₁ (inv_ne_zero hne₀)
  have htr : Transcendental k (s₁ * s₀⁻¹) := by
    obtain ⟨Q, hQ⟩ := exists_notMem_ring (k := k) (t := s₀⁻¹) fun h =>
      IsAffineSet.transcendental_of_notMem (x := toPlace f x) (f := s₀)
        (notMem_ring_of_ord_neg _ (by omega)) (inv_inv s₀ ▸ h.inv)
    obtain ⟨p, rfl⟩ := toPlace_surjective f Q
    have hp := ord_neg_of_notMem _ hQ
    rw [ord_inv] at hp
    have hpx : toPlace f p ≠ toPlace f x := fun h => by
      rw [h] at hp
      omega
    refine IsAffineSet.transcendental_of_notMem (x := toPlace f p)
      (notMem_ring_of_ord_neg _ ?_)
    have := hs _ hpx
    rw [hord]
    omega
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff f htr
  have hx₀ : x.1 ∈ C.U₀ := (hC₀ x).2 ((mem_ring_iff _ ht0).2 (by rw [hord]; omega))
  have hx₁ : x.1 ∈ C.U₁ := (hC₁ x).2 ((mem_ring_iff _ (inv_ne_zero ht0)).2 (by
    rw [ord_inv, hord]
    omega))
  have hiff (p : closedPoints X) (hp : p ≠ x) :
      (p.1 ∈ C.U₀ ↔ ord (toPlace f p) s₀ = 0) ∧ (p.1 ∈ C.U₁ ↔ ord (toPlace f p) s₁ = 0) := by
    have := hs _ fun h => hp (toPlace_injective f h)
    rw [hC₀, hC₁, mem_ring_iff _ ht0, mem_ring_iff _ (inv_ne_zero ht0), ord_inv, hord]
    omega
  have hle {C' W : X.Opens} [Nonempty W] (hx : x.1 ∈ W)
      (h : ∀ p : closedPoints X, p ≠ x → p.1 ∈ C' → p.1 ∈ W) : C' ≤ W := fun p hp => by
    rcases eq_genericPoint_or_isClosed f p with rfl | hcl
    · exact ((genericPoint_spec X).mem_open_set_iff W.2).2
        (by simpa using ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)
    · rcases eq_or_ne ⟨p, hcl⟩ x with rfl | hpx
      · exact hx
      · exact h _ hpx hp
  have hle₀ : C.U₀ ≤ U := hle hxU fun p hpx hp => by_contra fun hpU =>
    (hs₀ _ ((hZ U).2 hpU)).ne' ((hiff p hpx).1.1 hp)
  have hle₁ : C.U₁ ≤ V := hle (hxV x (Finset.mem_insert_self _ _)) fun p hpx hp =>
    by_contra fun hpV => (hs₁ _ ((hZ V).2 hpV)).ne' ((hiff p hpx).2.1 hp)
  exact ⟨C, _, _, m, s₀, s₁, etale_eval₂_map f hU C.isAffineOpen₀ hle₀ hy,
    etale_eval₂_map f hV C.isAffineOpen₁ hle₁ hy', hx₀, hx₁, hm, h₀, h₁, fun p hp =>
      ⟨(hs _ fun h => hp (toPlace_injective f h)).1, (hs _ fun h => hp (toPlace_injective f h)).2.1,
        hiff p hp⟩⟩

end SatakeTheory.CoarseFunctor
