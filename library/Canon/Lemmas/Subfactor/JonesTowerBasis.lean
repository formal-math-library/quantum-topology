import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Bases in a Jones tower

Let `T 0 ⊆ T 1 ⊆ …` with projections `e k` and trace `tr` satisfy the laws of the iterated basic
construction.

* Let `u` be a finite family in `T (k + 1)` with `∑ i, u i * F (star (u i) * x) = x` on
  `T (k + 1)`, where `F x` is the element of `T k` with the same traces against `T k` as `x`.
  Then `∑ i, u i * e (k + 1) * star (u i) = 1`, the sum `∑ i, u i * star (u i)` is the scalar
  `(tr (e 1))⁻¹`, and the family `u i * e (k + 1)` is again of this kind, one level up, after
  rescaling.
* Every element of `T (k + 2)` is a finite sum of products `x * e (k + 1) * y`, and a
  decomposition `1 = ∑ i, x i * e (k + 1) * y i` gives the dual basis
  `w = ∑ i, F (w * x i) * y i` of `T (k + 1)` over `T k`.
* If the first two levels are identified with an inclusion `N ⊆ M` with `N` a factor and `tr`
  with a trace of `M`, the Markov constant is the inverse of the index:
  `[M : N] = (tr (e 1))⁻¹` (`Subfactor.IsAlgebraicJonesTower.jonesIndex_eq`).
* If the levels are von Neumann algebras on one Hilbert space, a finite basis `b` of
  `L (k + 1)` over `L k`, for a conditional expectation that preserves `tr`, gives the basis
  `b j * (c • e (k + 1))` of `L (k + 2)` over `L (k + 1)`, for `c * c * tr (e 1) = 1`
  (`Subfactor.IsAlgebraicJonesTower.isQuasiBasis_mul_smul_e`).
-/

namespace Subfactor

namespace IsAlgebraicJonesTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The compression by `e (k + 1)` of an element `x` of `T (k + 1)` is given by the element of
`T k` that has the same traces against `T k` as `x`. -/
theorem e_mul_mul_e_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {x y : B} (hx : x ∈ T (k + 1))
    (hy : y ∈ T k) (hyx : ∀ z ∈ T k, tr (y * z) = tr (x * z)) :
    e (k + 1) * x * e (k + 1) = y * e (k + 1) := by
  obtain ⟨y', hy', hy'z, hye⟩ := h.e_mul_mul_e k x hx
  have : y' = y := h.eq_of_tr_mul_eq hy' hy fun z hz => by rw [hy'z z hz, hyx z hz]
  rw [hye, this]

/-- A basis of `T (k + 1)` over `T k` satisfies `∑ i, u i * e (k + 1) * star (u i) = 1`. -/
theorem sum_mul_e_mul_star_eq_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {ι : Type*} [Fintype ι]
    {u : ι → B} {F : B → B} (hu : ∀ i, u i ∈ T (k + 1)) (hF : ∀ x ∈ T (k + 1), F x ∈ T k)
    (hFtr : ∀ x ∈ T (k + 1), ∀ z ∈ T k, tr (F x * z) = tr (x * z))
    (hbasis : ∀ x ∈ T (k + 1), ∑ i, u i * F (star (u i) * x) = x) :
    ∑ i, u i * e (k + 1) * star (u i) = 1 := by
  have key : ∀ z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y},
      (∑ i, u i * e (k + 1) * star (u i)) * z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      rw [Finset.sum_mul]
      have h1 : ∀ i, u i * e (k + 1) * star (u i) * (x * e (k + 1) * y) =
          u i * F (star (u i) * x) * (e (k + 1) * y) := by
        intro i
        have hux : star (u i) * x ∈ T (k + 1) := mul_mem (star_mem (hu i)) hx
        have h2 := h.e_mul_mul_e_eq k hux (hF _ hux) (hFtr _ hux)
        calc u i * e (k + 1) * star (u i) * (x * e (k + 1) * y)
            = u i * (e (k + 1) * (star (u i) * x) * e (k + 1)) * y := by
              simp only [mul_assoc]
          _ = u i * F (star (u i) * x) * (e (k + 1) * y) := by
              rw [h2]
              simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, hbasis x hx, mul_assoc]
    | zero => rw [mul_zero]
    | add z w _ _ hz hw => rw [mul_add, hz, hw]
    | smul c z _ hz => rw [mul_smul_comm, hz]
  have h1 : (1 : B) ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
    rw [h.span_eq k]
    exact one_mem (T (k + 2))
  have := key 1 h1
  rwa [mul_one] at this

/-- For a basis `u` of `T (k + 1)` over `T k`, the sum `∑ i, u i * star (u i)` is the inverse of
the Markov constant: `tr (e 1) • ∑ i, u i * star (u i) = 1`. -/
theorem smul_sum_mul_star_eq_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {ι : Type*} [Fintype ι]
    {u : ι → B} {F : B → B} (hu : ∀ i, u i ∈ T (k + 1)) (hF : ∀ x ∈ T (k + 1), F x ∈ T k)
    (hFtr : ∀ x ∈ T (k + 1), ∀ z ∈ T k, tr (F x * z) = tr (x * z))
    (hbasis : ∀ x ∈ T (k + 1), ∑ i, u i * F (star (u i) * x) = x) :
    tr (e 1) • ∑ i, u i * star (u i) = 1 := by
  have hP := h.sum_mul_e_mul_star_eq_one k hu hF hFtr hbasis
  have hS : ∑ i, u i * star (u i) ∈ T (k + 1) :=
    sum_mem fun i _ => mul_mem (hu i) (star_mem (hu i))
  have hu2 : ∀ i, u i ∈ T (k + 2) := fun i => h.mono (k + 1) (hu i)
  refine h.eq_of_tr_mul_eq ((T (k + 1)).smul_mem hS _) (one_mem _) fun z hz => ?_
  have hz2 : z ∈ T (k + 2) := h.mono (k + 1) hz
  have h1 : ∀ i, tr (u i * e (k + 1) * star (u i) * z) = tr (e 1) * tr (u i * star (u i) * z) := by
    intro i
    have hw : star (u i) * z * u i ∈ T (k + 1) := mul_mem (mul_mem (star_mem (hu i)) hz) (hu i)
    calc tr (u i * e (k + 1) * star (u i) * z)
        = tr (u i * (e (k + 1) * star (u i) * z)) := by simp only [mul_assoc]
      _ = tr (e (k + 1) * star (u i) * z * u i) :=
          h.tr_mul_comm (k + 2) _ (hu2 i) _
            (mul_mem (mul_mem (h.e_mem k) (star_mem (hu2 i))) hz2)
      _ = tr (e (k + 1) * (star (u i) * z * u i)) := by simp only [mul_assoc]
      _ = tr (star (u i) * z * u i * e (k + 1)) :=
          h.tr_mul_comm (k + 2) _ (h.e_mem k) _ (h.mono (k + 1) hw)
      _ = tr (e 1) * tr (star (u i) * z * u i) := h.markov k _ hw
      _ = tr (e 1) * tr (star (u i) * (z * u i)) := by simp only [mul_assoc]
      _ = tr (e 1) * tr (z * u i * star (u i)) := by
          rw [h.tr_mul_comm (k + 1) _ (star_mem (hu i)) _ (mul_mem hz (hu i))]
      _ = tr (e 1) * tr (z * (u i * star (u i))) := by simp only [mul_assoc]
      _ = tr (e 1) * tr (u i * star (u i) * z) := by
          rw [h.tr_mul_comm (k + 1) _ hz _ (mul_mem (hu i) (star_mem (hu i)))]
  calc tr ((tr (e 1) • ∑ i, u i * star (u i)) * z)
      = tr (e 1) * ∑ i, tr (u i * star (u i) * z) := by
        rw [smul_mul_assoc, map_smul, Finset.sum_mul, map_sum, smul_eq_mul]
    _ = ∑ i, tr (u i * e (k + 1) * star (u i) * z) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (h1 i).symm
    _ = tr ((∑ i, u i * e (k + 1) * star (u i)) * z) := by
        rw [Finset.sum_mul, map_sum]
    _ = tr (1 * z) := by rw [hP]

/-- A map `G` whose value at `e (k + 1)` lies in `T (k + 1)` and has the same traces against
`T (k + 1)` as `e (k + 1)` sends `e (k + 1)` to the Markov constant. -/
theorem map_e_eq_smul_one (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {G : B → B}
    (hGe : G (e (k + 1)) ∈ T (k + 1))
    (hG : ∀ z ∈ T (k + 1), tr (G (e (k + 1)) * z) = tr (e (k + 1) * z)) :
    G (e (k + 1)) = tr (e 1) • (1 : B) :=
  h.eq_of_tr_mul_eq hGe ((T (k + 1)).smul_mem (one_mem _) _) fun z hz => by
    rw [hG z hz, h.tr_e_mul k hz]

/-- The rescaled family `u i * (c • e (k + 1))`, with `c * c * tr (e 1) = 1`, expands every
element of `T (k + 2)` with respect to a `T (k + 1)`-bimodule map `G` of `T (k + 2)` that sends
`e (k + 1)` to the Markov constant. -/
theorem sum_mul_smul_e_mul_map_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {ι : Type*} [Fintype ι]
    {u : ι → B} {F G : B → B} (hu : ∀ i, u i ∈ T (k + 1)) (hF : ∀ x ∈ T (k + 1), F x ∈ T k)
    (hFtr : ∀ x ∈ T (k + 1), ∀ z ∈ T k, tr (F x * z) = tr (x * z))
    (hbasis : ∀ x ∈ T (k + 1), ∑ i, u i * F (star (u i) * x) = x)
    {c : ℂ} (hcs : star c = c) (hc : c * c * tr (e 1) = 1)
    (hGadd : ∀ x ∈ T (k + 2), ∀ y ∈ T (k + 2), G (x + y) = G x + G y)
    (hGsmul : ∀ (a : ℂ), ∀ x ∈ T (k + 2), G (a • x) = a • G x)
    (hGmul : ∀ a ∈ T (k + 1), ∀ x ∈ T (k + 2), ∀ b ∈ T (k + 1), G (a * x * b) = a * G x * b)
    (hGe : G (e (k + 1)) = tr (e 1) • (1 : B)) {y : B} (hy : y ∈ T (k + 2)) :
    ∑ i, u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * y) = y := by
  have hem : e (k + 1) ∈ T (k + 2) := h.e_mem k
  have hv : ∀ i, star (u i * (c • e (k + 1))) ∈ T (k + 2) := fun i =>
    star_mem (mul_mem (h.mono (k + 1) (hu i)) ((T (k + 2)).smul_mem hem c))
  have hG0 : G 0 = 0 := by
    have := hGsmul 0 0 (zero_mem _)
    rwa [zero_smul, zero_smul] at this
  have hy' : y ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
    rw [h.span_eq k]
    exact hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, w, hw, rfl⟩ := hz
    have h1 : ∀ i, u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * (x * e (k + 1) * w)) =
        u i * F (star (u i) * x) * (e (k + 1) * w) := by
      intro i
      have hux : star (u i) * x ∈ T (k + 1) := mul_mem (star_mem (hu i)) hx
      have hFm : F (star (u i) * x) ∈ T k := hF _ hux
      have h2 := h.e_mul_mul_e_eq k hux hFm (hFtr _ hux)
      have h3 : star (u i * (c • e (k + 1))) * (x * e (k + 1) * w) =
          c • (F (star (u i) * x) * e (k + 1) * w) := by
        rw [star_mul, star_smul, hcs, h.star_e k, ← h2]
        simp only [smul_mul_assoc, mul_assoc]
      have h4 : F (star (u i) * x) * e (k + 1) * w ∈ T (k + 2) :=
        mul_mem (mul_mem (h.mono_le (by omega) hFm) hem) (h.mono (k + 1) hw)
      rw [h3, hGsmul c _ h4, hGmul _ (h.mono k hFm) _ hem _ hw, hGe]
      have h5 : e (k + 1) * F (star (u i) * x) = F (star (u i) * x) * e (k + 1) :=
        h.e_commute k hFm
      calc u i * (c • e (k + 1)) * c • (F (star (u i) * x) * tr (e 1) • (1 : B) * w)
          = (c * c * tr (e 1)) • (u i * (e (k + 1) * F (star (u i) * x)) * w) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, mul_one]
            congr 1
            ring
        _ = u i * F (star (u i) * x) * (e (k + 1) * w) := by
            rw [hc, one_smul, h5]
            simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, hbasis x hx, mul_assoc]
  | zero => simp [hG0]
  | add z w hz hw ihz ihw =>
    rw [h.span_eq k] at hz hw
    have h1 : ∀ i, u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * (z + w)) =
        u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * z) +
          u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * w) := by
      intro i
      rw [mul_add, hGadd _ (mul_mem (hv i) hz) _ (mul_mem (hv i) hw), mul_add]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ihz, ihw]
  | smul a z hz ihz =>
    rw [h.span_eq k] at hz
    have h1 : ∀ i, u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * (a • z)) =
        a • (u i * (c • e (k + 1)) * G (star (u i * (c • e (k + 1))) * z)) := by
      intro i
      have h0 : star (u i * (c • e (k + 1))) * (a • z) =
          a • (star (u i * (c • e (k + 1))) * z) := mul_smul_comm _ _ _
      rw [h0, hGsmul a _ (mul_mem (hv i) hz), mul_smul_comm]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, ihz]

/-- Every element of `T (k + 2)` is a finite sum of products `x * e (k + 1) * y` with `x`, `y`
in `T (k + 1)`. -/
theorem exists_sum_mul_e_mul_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {z : B}
    (hz : z ∈ T (k + 2)) :
    ∃ (m : ℕ) (x y : Fin m → B), (∀ i, x i ∈ T (k + 1)) ∧ (∀ i, y i ∈ T (k + 1)) ∧
      ∑ i, x i * e (k + 1) * y i = z := by
  have hz' : z ∈ Submodule.span ℂ
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
    rw [h.span_eq k]
    exact hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨1, fun _ => x, fun _ => y, fun _ => hx, fun _ => hy, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨m, x, y, hx, hy, rfl⟩ := hz
    obtain ⟨n, x', y', hx', hy', rfl⟩ := hw
    refine ⟨m + n, Fin.append x x', Fin.append y y', fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hx j
      · rw [Fin.append_right]
        exact hx' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact hy j
      · rw [Fin.append_right]
        exact hy' j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | smul c z _ hz =>
    obtain ⟨m, x, y, hx, hy, rfl⟩ := hz
    refine ⟨m, fun i => c • x i, y, fun i => (T (k + 1)).smul_mem (hx i) c, hy, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, smul_mul_assoc]

/-- Left multiplication by `e (k + 1)` is injective on `T (k + 1)`. -/
theorem eq_zero_of_e_mul (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {x : B} (hx : x ∈ T (k + 1))
    (h0 : e (k + 1) * x = 0) : x = 0 := by
  have h1 : star x * e (k + 1) = 0 := by
    rw [← h.star_e k, ← star_mul, h0, star_zero]
  exact star_eq_zero.mp (h.eq_zero_of_mul_e k (star_mem hx) h1)

/-- **The dual basis of a level over the level below.** If `1 = ∑ i, x i * e (k + 1) * y i` with
`x i`, `y i` in `T (k + 1)` and `F w` is the element of `T k` with the same traces against `T k`
as `w`, then every `w` in `T (k + 1)` is `∑ i, F (w * x i) * y i`: the level `T (k + 1)` is a
finitely generated projective left module over `T k`. -/
theorem sum_map_mul_mul_eq (h : IsAlgebraicJonesTower T e tr) (k : ℕ) {ι : Type*} [Fintype ι]
    {x y : ι → B} {F : B → B} (hx : ∀ i, x i ∈ T (k + 1)) (hy : ∀ i, y i ∈ T (k + 1))
    (hF : ∀ w ∈ T (k + 1), F w ∈ T k)
    (hFtr : ∀ w ∈ T (k + 1), ∀ z ∈ T k, tr (F w * z) = tr (w * z))
    (hxy : ∑ i, x i * e (k + 1) * y i = 1) {w : B} (hw : w ∈ T (k + 1)) :
    ∑ i, F (w * x i) * y i = w := by
  have hwx : ∀ i, w * x i ∈ T (k + 1) := fun i => mul_mem hw (hx i)
  have h1 : e (k + 1) * w = e (k + 1) * ∑ i, F (w * x i) * y i := by
    calc e (k + 1) * w = e (k + 1) * w * ∑ i, x i * e (k + 1) * y i := by rw [hxy, mul_one]
      _ = ∑ i, e (k + 1) * (w * x i) * e (k + 1) * y i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]
      _ = ∑ i, e (k + 1) * (F (w * x i) * y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h.e_mul_mul_e_eq k (hwx i) (hF _ (hwx i)) (hFtr _ (hwx i)),
            ← h.e_commute k (hF _ (hwx i)), mul_assoc]
      _ = e (k + 1) * ∑ i, F (w * x i) * y i := by rw [Finset.mul_sum]
  have h2 : w - ∑ i, F (w * x i) * y i ∈ T (k + 1) :=
    sub_mem hw (sum_mem fun i _ => mul_mem (h.mono k (hF _ (hwx i))) (hy i))
  have h3 : e (k + 1) * (w - ∑ i, F (w * x i) * y i) = 0 := by
    rw [mul_sub, h1, sub_self]
  exact (sub_eq_zero.mp (h.eq_zero_of_e_mul k h2 h3)).symm

end IsAlgebraicJonesTower

section Index

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **The Markov constant is the inverse of the index.** Let `T`, `e`, `tr` satisfy the laws of
the iterated basic construction, and let a star-isomorphism of `M` onto `T 1` carry the factor
`N ⊆ M` onto `T 0` and a trace of `M` to `tr`. Then `M` is a finitely generated projective module
over `N`, with a dual basis read off from a decomposition `1 = ∑ i, x i * e 1 * y i`, and
`[M : N] = (tr (e 1))⁻¹`; in particular the index is finite. -/
theorem IsAlgebraicJonesTower.jonesIndex_eq (ha : IsAlgebraicJonesTower T e tr)
    (hN : N.IsFactorB) (hNM : N ≤ M) {τM : (H →L[ℂ] H) → ℂ} (hτM : M.IsTrace τM)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    (hι0 : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N)
    (hιtr : ∀ x : M.toStarSubalgebra, tr (ι x) = τM x) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((tr (e 1)).re)⁻¹ := by
  obtain ⟨m, x, y, hx, hy, hxy⟩ := ha.exists_sum_mul_e_mul_eq 0 (one_mem (T 2))
  classical
  -- the expectation of `T 1` onto `T 0`
  let F : B → B := fun w =>
    if hw : w ∈ T 1 then Classical.choose (ha.e_mul_mul_e 0 w hw) else 0
  have hF : ∀ w ∈ T 1, F w ∈ T 0 := by
    intro w hw
    simp only [F, dif_pos hw]
    exact (Classical.choose_spec (ha.e_mul_mul_e 0 w hw)).1
  have hFtr : ∀ w ∈ T 1, ∀ z ∈ T 0, tr (F w * z) = tr (w * z) := by
    intro w hw z hz
    simp only [F, dif_pos hw]
    exact (Classical.choose_spec (ha.e_mul_mul_e 0 w hw)).2.1 z hz
  have hFadd : ∀ w ∈ T 1, ∀ w' ∈ T 1, F (w + w') = F w + F w' := by
    intro w hw w' hw'
    refine ha.eq_of_tr_mul_eq (hF _ (add_mem hw hw')) (add_mem (hF _ hw) (hF _ hw'))
      fun z hz => ?_
    rw [hFtr _ (add_mem hw hw') z hz, add_mul, add_mul, map_add, map_add, hFtr w hw z hz,
      hFtr w' hw' z hz]
  have hFmul : ∀ a ∈ T 0, ∀ w ∈ T 1, F (a * w) = a * F w := by
    intro a ha0 w hw
    have ha1 : a ∈ T 1 := ha.mono 0 ha0
    refine ha.eq_of_tr_mul_eq (hF _ (mul_mem ha1 hw)) (mul_mem ha0 (hF _ hw)) fun z hz => ?_
    rw [hFtr _ (mul_mem ha1 hw) z hz, mul_assoc a (F w) z,
      ha.tr_mul_comm 0 a ha0 _ (mul_mem (hF _ hw) hz), mul_assoc (F w) z a,
      hFtr w hw _ (mul_mem hz ha0), ← mul_assoc w z a,
      ha.tr_mul_comm 1 _ (mul_mem hw (ha.mono 0 hz)) a ha1, mul_assoc a w z]
  -- the identification of `M` with `T 1`, in both directions, extended by zero
  let φ : (H →L[ℂ] H) → B := fun w => if hw : w ∈ M then (ι ⟨w, hw⟩ : B) else 0
  let g : B → (H →L[ℂ] H) := fun t =>
    if ht : t ∈ T 1 then ((ι.symm ⟨t, ht⟩ : M.toStarSubalgebra) : H →L[ℂ] H) else 0
  have hφ : ∀ w (hw : w ∈ M), φ w = (ι ⟨w, hw⟩ : B) := fun w hw => by
    simp only [φ, dif_pos hw]
  have hg : ∀ t (ht : t ∈ T 1), g t = ((ι.symm ⟨t, ht⟩ : M.toStarSubalgebra) : H →L[ℂ] H) :=
    fun t ht => by simp only [g, dif_pos ht]
  have hφmem : ∀ w ∈ M, φ w ∈ T 1 := fun w hw => by
    rw [hφ w hw]
    exact (ι ⟨w, hw⟩).2
  have hφN : ∀ a ∈ N, φ a ∈ T 0 := fun a haN => by
    rw [hφ a (hNM haN)]
    exact (hι0 ⟨a, hNM haN⟩).2 haN
  have hφadd : ∀ w ∈ M, ∀ w' ∈ M, φ (w + w') = φ w + φ w' := fun w hw w' hw' => by
    rw [hφ _ (add_mem hw hw'), hφ w hw, hφ w' hw']
    exact congrArg Subtype.val (map_add ι ⟨w, hw⟩ ⟨w', hw'⟩)
  have hφmul : ∀ w ∈ M, ∀ w' ∈ M, φ (w * w') = φ w * φ w' := fun w hw w' hw' => by
    rw [hφ _ (mul_mem hw hw'), hφ w hw, hφ w' hw']
    exact congrArg Subtype.val (map_mul ι ⟨w, hw⟩ ⟨w', hw'⟩)
  have hgmem : ∀ t ∈ T 1, g t ∈ M := fun t ht => by
    rw [hg t ht]
    exact (ι.symm ⟨t, ht⟩).2
  have hgN : ∀ t ∈ T 0, g t ∈ N := fun t ht => by
    rw [hg t (ha.mono 0 ht)]
    refine (hι0 (ι.symm ⟨t, ha.mono 0 ht⟩)).1 ?_
    rw [ι.apply_symm_apply]
    exact ht
  have hgadd : ∀ t ∈ T 1, ∀ t' ∈ T 1, g (t + t') = g t + g t' := fun t ht t' ht' => by
    rw [hg _ (add_mem ht ht'), hg t ht, hg t' ht']
    exact congrArg Subtype.val (map_add ι.symm ⟨t, ht⟩ ⟨t', ht'⟩)
  have hgmul : ∀ t ∈ T 1, ∀ t' ∈ T 1, g (t * t') = g t * g t' := fun t ht t' ht' => by
    rw [hg _ (mul_mem ht ht'), hg t ht, hg t' ht']
    exact congrArg Subtype.val (map_mul ι.symm ⟨t, ht⟩ ⟨t', ht'⟩)
  have hgzero : g 0 = 0 := by
    rw [hg 0 (zero_mem _)]
    exact congrArg Subtype.val (map_zero ι.symm)
  have hgφ : ∀ w ∈ M, g (φ w) = w := fun w hw => by
    rw [hg _ (hφmem w hw)]
    have h1 : (⟨φ w, hφmem w hw⟩ : T 1) = ι ⟨w, hw⟩ := Subtype.ext (hφ w hw)
    rw [h1, ι.symm_apply_apply]
  have hφg : ∀ t ∈ T 1, φ (g t) = t := fun t ht => by
    rw [hφ _ (hgmem t ht)]
    have h1 : (⟨g t, hgmem t ht⟩ : M.toStarSubalgebra) = ι.symm ⟨t, ht⟩ := Subtype.ext (hg t ht)
    rw [h1, ι.apply_symm_apply]
  have hgsum : ∀ (s : Finset (Fin m)) (t : Fin m → B), (∀ i, t i ∈ T 1) →
      g (∑ i ∈ s, t i) = ∑ i ∈ s, g (t i) := by
    intro s t ht
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, hgzero]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has,
        hgadd _ (ht a) _ (sum_mem fun i _ => ht i), ih]
  have hgtr : ∀ t ∈ T 0, τM (g t) = tr t := fun t ht => by
    rw [hg t (ha.mono 0 ht), ← hιtr (ι.symm ⟨t, ha.mono 0 ht⟩), ι.apply_symm_apply]
  -- the dual basis
  have hwx : ∀ w ∈ M, ∀ i, φ w * x i ∈ T 1 := fun w hw i => mul_mem (hφmem w hw) (hx i)
  have hdual : VonNeumannAlgebra.IsDualBasis N M (fun i => g (y i))
      (fun i w => g (F (φ w * x i))) := by
    refine ⟨fun i => hgmem _ (hy i), fun i w hw => hgN _ (hF _ (hwx w hw i)),
      fun i w hw w' hw' => ?_, fun i a haN w hw => ?_, fun w hw => ?_⟩
    · change g (F (φ (w + w') * x i)) = g (F (φ w * x i)) + g (F (φ w' * x i))
      rw [hφadd w hw w' hw', add_mul, hFadd _ (hwx w hw i) _ (hwx w' hw' i),
        hgadd _ (ha.mono 0 (hF _ (hwx w hw i))) _ (ha.mono 0 (hF _ (hwx w' hw' i)))]
    · change g (F (φ (a * w) * x i)) = a * g (F (φ w * x i))
      rw [hφmul a (hNM haN) w hw, mul_assoc, hFmul _ (hφN a haN) _ (hwx w hw i),
        hgmul _ (ha.mono 0 (hφN a haN)) _ (ha.mono 0 (hF _ (hwx w hw i))), hgφ a (hNM haN)]
    · change ∑ i, g (F (φ w * x i)) * g (y i) = w
      have h1 : ∀ i, g (F (φ w * x i)) * g (y i) = g (F (φ w * x i) * y i) := fun i =>
        (hgmul _ (ha.mono 0 (hF _ (hwx w hw i))) _ (hy i)).symm
      rw [Finset.sum_congr rfl fun i _ => h1 i,
        ← hgsum Finset.univ _ fun i => mul_mem (ha.mono 0 (hF _ (hwx w hw i))) (hy i),
        ha.sum_map_mul_mul_eq 0 hx hy hF hFtr hxy (hφmem w hw), hgφ w hw]
  -- its rank
  obtain ⟨r, hr, hre⟩ := ha.exists_tau_pos
  have hsum : ∑ i, tr (y i * x i) = ((r⁻¹ : ℝ) : ℂ) := by
    have h2 := ha.tau_mul_sum_eq_one 0 Finset.univ x y (fun i _ => hx i) (fun i _ => hy i) hxy
    rw [hre] at h2
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right h2
  have hrank : ∀ τ', N.IsTrace τ' →
      ∑ i, τ' (g (F (φ (g (y i)) * x i))) = ((r⁻¹ : ℝ) : ℂ) := by
    intro τ' hτ'
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hyx : y i * x i ∈ T 1 := mul_mem (hy i) (hx i)
    have h2 : τ' (g (F (y i * x i))) = τM (g (F (y i * x i))) :=
      VonNeumannAlgebra.IsTrace.eq_of_isFactor hN (hτM.of_le hNM) hτ'
        (hgN _ (hF _ hyx))
    have h3 := hFtr _ hyx 1 (one_mem (T 0))
    rw [mul_one, mul_one] at h3
    rw [hφg _ (hy i), h2, hgtr _ (hF _ hyx), h3]
  have h4 := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hNM ⟨_, hτM.of_le hNM⟩ hdual r⁻¹ hrank
  rw [h4, hre, Complex.ofReal_re]

end Index

namespace IsAlgebraicJonesTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- A conditional expectation of a level of a Jones tower onto the level below that preserves
the trace of the tower has the same traces against the lower level as its argument. -/
theorem tr_map_mul_of_isConditionalExpectation {k : ℕ} {F : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hF : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F) {x z : H →L[ℂ] H}
    (hx : x ∈ L (k + 1)) (hz : z ∈ L k) : tr (F x * z) = tr (x * z) := by
  have hFtr : ∀ y ∈ L (k + 1), tr (F y) = tr y := fun y hy => hF.map_eq hy
  rw [← hF.isExpectation.map_mul_right hx hz,
    hFtr _ (mul_mem hx (hF.isExpectation.le hz))]

/-- **The basis of the next level.** In a Jones tower of von Neumann algebras on one Hilbert
space let `b` be a finite quasi-basis of `L (k + 1)` for a conditional expectation `EN` onto
`L k` that preserves the trace of the tower, let `c` be a real scalar with
`c * c * tr (e 1) = 1`, and let `F` be a conditional expectation of `L (k + 2)` onto `L (k + 1)`
that preserves the trace. Then the family `b j * (c • e (k + 1))` is a quasi-basis of
`L (k + 2)` for `F`, and `∑ j, (b j * (c • e (k + 1))) * star (b j * (c • e (k + 1)))` is the
scalar `c * c`. -/
theorem isQuasiBasis_mul_smul_e
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ)
    {EN : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hEN : IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) EN)
    (hq : IsQuasiBasis (L (k + 1)) EN b) {c : ℂ}
    (hcs : star c = c) (hc : c * c * tr (e 1) = 1) {F : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hF : IsConditionalExpectation (L (k + 1)) (L (k + 2)) (fun x => tr x) F) :
    IsQuasiBasis (L (k + 2)) F (fun j => b j * (c • e (k + 1))) ∧
      ∑ j, b j * (c • e (k + 1)) * star (b j * (c • e (k + 1))) =
        (c * c) • (1 : H →L[ℂ] H) := by
  have hFc : IsExpectation (L (k + 1)) (L (k + 2)) F := hF.isExpectation
  have hu : ∀ i, b i ∈ (L (k + 1)).toStarSubalgebra := hq.1
  have hENmem : ∀ x ∈ (L (k + 1)).toStarSubalgebra, EN x ∈ (L k).toStarSubalgebra :=
    fun x hx => hEN.isExpectation.map_mem hx
  have hENtr : ∀ x ∈ (L (k + 1)).toStarSubalgebra, ∀ z ∈ (L k).toStarSubalgebra,
      tr (EN x * z) = tr (x * z) :=
    fun x hx z hz => tr_map_mul_of_isConditionalExpectation hEN hx hz
  have hbasis : ∀ x ∈ (L (k + 1)).toStarSubalgebra, ∑ i, b i * EN (star (b i) * x) = x :=
    fun x hx => hq.2 x hx
  have he : e (k + 1) ∈ L (k + 2) := h.e_mem k
  have hmono : L (k + 1) ≤ L (k + 2) := h.mono (k + 1)
  have hFe : F (e (k + 1)) = tr (e 1) • (1 : H →L[ℂ] H) :=
    h.map_e_eq_smul_one k (hFc.map_mem he) fun z hz =>
      tr_map_mul_of_isConditionalExpectation (k := k + 1) hF he hz
  refine ⟨⟨fun j => mul_mem (hmono (hq.1 j)) ((L (k + 2)).toStarSubalgebra.smul_mem he c),
    fun y hy => h.sum_mul_smul_e_mul_map_eq k (F := EN) (G := F) hu hENmem hENtr hbasis hcs hc
      (fun x hx y hy => hFc.map_add hx hy) (fun a x hx => hFc.map_smul a hx)
      (fun a ha x hx d hd => hFc.map_mul_mul ha hx hd) hFe hy⟩, ?_⟩
  have h1 : ∀ j, b j * (c • e (k + 1)) * star (b j * (c • e (k + 1))) =
      (c * c) • (b j * e (k + 1) * star (b j)) := by
    intro j
    rw [star_mul, star_smul, hcs, h.star_e k]
    calc b j * c • e (k + 1) * (c • e (k + 1) * star (b j))
        = (c * c) • (b j * (e (k + 1) * e (k + 1)) * star (b j)) := by
          simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
      _ = (c * c) • (b j * e (k + 1) * star (b j)) := by rw [h.e_mul_self k]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.smul_sum,
    h.sum_mul_e_mul_star_eq_one k hu hENmem hENtr hbasis]

end IsAlgebraicJonesTower

end Subfactor
