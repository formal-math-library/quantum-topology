import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FusionRules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableClosure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableIdempotent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet

/-!
# Paths of forks among stable tangles

The bundles of a row are joined to a path of colours by forks, and back by merges. A path followed
by the merges of a path is a multiple of the idempotent of its last colour, not zero exactly when
the two paths are the same, and a path absorbs the idempotents of its bundles.

## Main definitions

* `Canon.StrandShift.forkPath`, `Canon.StrandShift.mergePath`
* `Canon.TL.stableHoms`: the stable tangles of the morphisms of given numbers of points.

## Main results

* `Canon.TL.exists_mergePath_mul_forkPath`
* `Canon.TL.sh_projection_mul_forkPath`
* `Canon.TL.stableOf_petalIdem_mul`
* `Canon.TL.exists_bunch_mul_forkPath`
-/

noncomputable section

open Finset

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The bundles of colours `b` joined by forks along the colours `p`. -/
def forkPath (q : Kˣ) (b p : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => forkPath q b p t * S.forkOf q (p t) (b t) (p (t + 1))

/-- The bundles of colours `b` joined by merges along the colours `p`. -/
def mergePath (q : Kˣ) (b p : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => S.mergeOf q (p t) (b t) (p (t + 1)) * mergePath q b p t

end Canon.StrandShift

namespace Canon.TL

open CategoryTheory
open PlanarMatching (petalSize)

variable {K : Type*} [Field K] {δ : K}

variable (δ) in
/-- The stable tangles of the morphisms from `n` to `m` points. -/
def stableHoms (n m : ℕ) : Submodule K (StableTangle δ) :=
  LinearMap.range (stableOf (δ := δ) (n := n) (m := m))

variable {n m p : ℕ} {x y : StableTangle δ}

theorem stableOf_mem (f : TLCat.of δ n ⟶ TLCat.of δ m) : stableOf f ∈ stableHoms δ n m :=
  ⟨f, rfl⟩

theorem mul_mem_stableHoms (hx : x ∈ stableHoms δ m p) (hy : y ∈ stableHoms δ n m) :
    x * y ∈ stableHoms δ n p := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨g ≫ f, (stableOf_mul g f).symm⟩

theorem pad_mem_stableHoms {k N M : ℕ} (hN : n + k = N) (hM : m + k = M)
    (hx : x ∈ stableHoms δ n m) : x ∈ stableHoms δ N M := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨padRight k hN hM f, stableOf_padRight hN hM f⟩

theorem sh_mem_stableHoms (i : ℕ) (hx : x ∈ stableHoms δ n m) :
    (stableStrands δ).sh i x ∈ stableHoms δ (i + n) (i + m) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨_, (sh_stableOf i f).symm⟩

theorem arcCup_mem_stableHoms : ∀ c : ℕ, (stableStrands δ).arcCup c ∈ stableHoms δ 0 (c + c)
  | 0 => ⟨𝟙 _, (stableOf_id 0).trans (StrandShift.arcCup_zero _).symm⟩
  | c + 1 => by
    rw [StrandShift.arcCup_succ]
    refine mul_mem_stableHoms (pad_mem_stableHoms (k := c) rfl (by omega)
      (sh_mem_stableHoms c (stableOf_mem (PlanarMatching.nestedCup 1 |> diagram δ))))
      (pad_mem_stableHoms (k := 0) rfl (by omega) (arcCup_mem_stableHoms c))

theorem arcCap_mem_stableHoms : ∀ c : ℕ, (stableStrands δ).arcCap c ∈ stableHoms δ (c + c) 0
  | 0 => ⟨𝟙 _, (stableOf_id 0).trans (StrandShift.arcCap_zero _).symm⟩
  | c + 1 => by
    rw [StrandShift.arcCap_succ]
    refine mul_mem_stableHoms (pad_mem_stableHoms (k := 0) (by omega) rfl (arcCap_mem_stableHoms c))
      (pad_mem_stableHoms (k := c) (by omega) rfl
        (sh_mem_stableHoms c (stableOf_mem (PlanarMatching.nestedCap 1 |> diagram δ))))

/-- The bundles of a row make up its points. -/
theorem sum_range_two_mul_eq_petalSize {b : ℕ → ℕ} : ∀ {g : ℕ} (a : Fin g → ℕ),
    (∀ j : Fin g, b (2 * (j : ℕ)) = a j ∧ b (2 * (j : ℕ) + 1) = a j) →
      ∑ s ∈ range (2 * g), b s = petalSize a
  | 0, _, _ => rfl
  | g + 1, a, hb => by
    rw [petalSize, ← sum_range_two_mul_eq_petalSize (fun j => a j.castSucc) fun j => hb j.castSucc,
      show 2 * (g + 1) = 2 * g + 1 + 1 from rfl, sum_range_succ, sum_range_succ,
      show b (2 * g + 1) = a (Fin.last g) from (hb (Fin.last g)).2,
      show b (2 * g) = a (Fin.last g) from (hb (Fin.last g)).1]

variable {q : Kˣ} (hδ : δ = -qInt q 2)
include hδ

theorem projection_mem_stableHoms (c : ℕ) :
    (stableStrands δ).projection q c ∈ stableHoms δ c c :=
  projection_stableStrands q hδ c ▸ stableOf_mem _

theorem projections_mem_stableHoms (a b : ℕ) :
    (stableStrands δ).projection q a * (stableStrands δ).sh a ((stableStrands δ).projection q b) ∈
      stableHoms δ (a + b) (a + b) :=
  mul_mem_stableHoms (pad_mem_stableHoms rfl rfl (projection_mem_stableHoms hδ a))
    (sh_mem_stableHoms a (projection_mem_stableHoms hδ b))

theorem fork_mem_stableHoms {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    (stableStrands δ).fork q x y z ∈ stableHoms δ c (a + b) := by
  rw [StrandShift.fork_eq q _ ha hb hc]
  exact mul_mem_stableHoms (mul_mem_stableHoms (projections_mem_stableHoms hδ a b)
      (pad_mem_stableHoms (k := z) (by omega) (by omega)
        (sh_mem_stableHoms x (arcCup_mem_stableHoms y))))
    (projection_mem_stableHoms hδ c)

theorem merge_mem_stableHoms {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    (stableStrands δ).merge q x y z ∈ stableHoms δ (a + b) c := by
  rw [StrandShift.merge_eq q _ ha hb hc]
  exact mul_mem_stableHoms (mul_mem_stableHoms (projection_mem_stableHoms hδ c)
    (pad_mem_stableHoms (k := z) (by omega) (by omega)
      (sh_mem_stableHoms x (arcCap_mem_stableHoms y)))) (projections_mem_stableHoms hδ a b)

omit hδ in
/-- The half differences of the colours at an admissible vertex. -/
theorem exists_vertex {k a b c : ℕ} (h : truncatedCG k a b c = 1) :
    ∃ x y z, x + y = a ∧ y + z = b ∧ x + z = c ∧ x + y + z ≤ k := by
  unfold truncatedCG at h
  split_ifs at h with h'
  exact ⟨(a + c - b) / 2, (a + b - c) / 2, (b + c - a) / 2, by omega, by omega, by omega, by omega⟩

theorem forkOf_mem_stableHoms {k a b c : ℕ} (h : truncatedCG k a b c = 1) :
    (stableStrands δ).forkOf q a b c ∈ stableHoms δ c (a + b) := by
  obtain ⟨x, y, z, ha, hb, hc, -⟩ := exists_vertex h
  rw [(stableStrands δ).forkOf_eq q ha hb hc]
  exact fork_mem_stableHoms hδ ha hb hc

theorem mergeOf_mem_stableHoms {k a b c : ℕ} (h : truncatedCG k a b c = 1) :
    (stableStrands δ).mergeOf q a b c ∈ stableHoms δ (a + b) c := by
  obtain ⟨x, y, z, ha, hb, hc, -⟩ := exists_vertex h
  rw [(stableStrands δ).mergeOf_eq q ha hb hc]
  exact merge_mem_stableHoms hδ ha hb hc

variable {k N : ℕ} {b p p' : ℕ → ℕ}

theorem forkPath_mem_stableHoms (hp0 : p 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) :
    (stableStrands δ).forkPath q b p N ∈ stableHoms δ (p N) (∑ t ∈ range N, b t) := by
  induction N with
  | zero =>
    rw [hp0]
    exact ⟨𝟙 _, stableOf_id 0⟩
  | succ N ih =>
    exact mul_mem_stableHoms
      (pad_mem_stableHoms (k := b N) rfl (sum_range_succ b N).symm
        (ih fun t ht => hp t (by omega))) (forkOf_mem_stableHoms hδ (hp N (by omega)))

theorem mergePath_mem_stableHoms (hp0 : p 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) :
    (stableStrands δ).mergePath q b p N ∈ stableHoms δ (∑ t ∈ range N, b t) (p N) := by
  induction N with
  | zero =>
    rw [hp0]
    exact ⟨𝟙 _, stableOf_id 0⟩
  | succ N ih =>
    exact mul_mem_stableHoms (mergeOf_mem_stableHoms hδ (hp N (by omega)))
      (pad_mem_stableHoms (k := b N) (sum_range_succ b N).symm rfl
        (ih fun t ht => hp t (by omega)))

variable (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
include hq

/-- A path of forks followed by a path of merges is a multiple of the last idempotent, not zero
exactly when the paths are the same. -/
theorem exists_mergePath_mul_forkPath (hp0 : p 0 = 0) (hp0' : p' 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1)
    (hp' : ∀ t < N, truncatedCG k (p' t) (b t) (p' (t + 1)) = 1) :
    ∃ c : K, (stableStrands δ).mergePath q b p' N * (stableStrands δ).forkPath q b p N =
        c • (stableStrands δ).projection q (p N) ∧
      (c ≠ 0 ↔ ∀ t ≤ N, p t = p' t) := by
  induction N with
  | zero =>
    refine ⟨1, by rw [hp0, StrandShift.projection_zero]; simp [StrandShift.mergePath,
      StrandShift.forkPath], iff_of_true one_ne_zero fun t ht => ?_⟩
    rw [Nat.le_zero.1 ht, hp0, hp0']
  | succ N ih =>
    obtain ⟨c, hc, hiff⟩ := ih (fun t ht => hp t (by omega)) fun t ht => hp' t (by omega)
    obtain ⟨x, y, z, ha, hb, hd, hk⟩ := exists_vertex (hp N (by omega))
    obtain ⟨x', y', z', ha', hb', hd', hk'⟩ := exists_vertex (hp' N (by omega))
    have hstep : (stableStrands δ).mergePath q b p' (N + 1) *
        (stableStrands δ).forkPath q b p (N + 1) = c • ((stableStrands δ).merge q x' y' z' *
          (stableStrands δ).fork q x y z) := by
      rw [StrandShift.mergePath, StrandShift.forkPath, StrandShift.forkOf_eq q _ ha hb hd,
        StrandShift.mergeOf_eq q _ ha' hb' hd', mul_assoc, ← mul_assoc _ _ (StrandShift.fork ..),
        hc, smul_mul_assoc, mul_smul_comm,
        (stableStrands δ).projection_mul_fork hδ hq ha (by omega)]
    by_cases hs : ∀ t ≤ N + 1, p t = p' t
    · have h1 := hs N (by omega)
      have h2 := hs (N + 1) le_rfl
      obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ y' = y ∧ z' = z := by omega
      refine ⟨c * ((-1) ^ y' * (qFactorial q x' * qFactorial q y' * qFactorial q z' *
          qFactorial q (x' + y' + z' + 1)) /
        (qFactorial q (x' + y') * qFactorial q (y' + z') * qFactorial q (x' + z' + 1))),
        ?_, iff_of_true ?_ hs⟩
      · rw [hstep, (stableStrands δ).merge_mul_fork hδ hq (by omega) (by omega) (by omega),
          smul_smul, hd]
      · have hf : ∀ {n}, n < k + 2 → qFactorial q n ≠ 0 := fun h =>
          RobertsDouble.qFactorial_ne_zero_of_lt q hq h
        exact mul_ne_zero (hiff.2 fun t ht => hs t (by omega)) (div_ne_zero
          (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega))) (hf (by omega))))
          (mul_ne_zero (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega))))
    refine ⟨0, ?_, iff_of_false (not_not.2 rfl) hs⟩
    rw [hstep, zero_smul]
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul]
    have hne : x + z ≠ x' + z' := fun e => hs fun t ht => by
      rcases Nat.lt_or_ge t (N + 1) with h | h
      · exact hiff.1 hc0 t (by omega)
      · obtain rfl : t = N + 1 := le_antisymm ht h
        omega
    have h1 := hiff.1 hc0 N le_rfl
    obtain ⟨f, hf⟩ := mul_mem_stableHoms (merge_mem_stableHoms hδ ha' hb' hd')
      (h1 ▸ fork_mem_stableHoms hδ ha hb hd)
    have hX : (stableStrands δ).merge q x' y' z' * (stableStrands δ).fork q x y z =
        (stableStrands δ).projection q (p' (N + 1)) * stableOf f *
          (stableStrands δ).projection q (p (N + 1)) := by
      rw [hf, StrandShift.merge_eq q _ ha' hb' hd', StrandShift.fork_eq q _ ha hb hd]
      simp only [mul_assoc]
      rw [(stableStrands δ).projection_mul_self hδ hq (by omega)]
      simp only [← mul_assoc]
      rw [(stableStrands δ).projection_mul_self hδ hq (by omega)]
    have hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0 := by
      intro j _ hj
      rw [show δ = -((q : K) + ((q⁻¹ : Kˣ) : K)) by
        rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ], chebyshevS_eval_neg_eq_qInt]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (hq (j + 1) (by omega) (by omega))
    rw [hX, projection_stableStrands q hδ, projection_stableStrands q hδ, stableOf_mul,
      stableOf_mul, jonesWenzl_comp_comp_eq_zero hu (by omega) (by omega) (by omega) f, map_zero,
      smul_zero]

/-- A path of forks absorbs the idempotents of its bundles. -/
theorem sh_projection_mul_forkPath (hp0 : p 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) {t : ℕ} (ht : t < N) :
    (stableStrands δ).sh (∑ s ∈ range t, b s) ((stableStrands δ).projection q (b t)) *
      (stableStrands δ).forkPath q b p N = (stableStrands δ).forkPath q b p N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [StrandShift.forkPath, ← mul_assoc]
    rcases Nat.lt_or_ge t N with h | h
    · rw [ih (fun s hs => hp s (by omega)) h]
    · obtain rfl : t = N := by omega
      obtain ⟨x, y, z, ha, hb, hc, hk⟩ := exists_vertex (hp t (by omega))
      obtain ⟨f, hf⟩ := forkPath_mem_stableHoms hδ hp0 fun s hs => hp s (Nat.lt_succ_of_lt hs)
      have hcomm : (stableStrands δ).sh (∑ s ∈ range t, b s)
          ((stableStrands δ).projection q (b t)) * (stableStrands δ).forkPath q b p t =
          (stableStrands δ).forkPath q b p t *
            (stableStrands δ).sh (p t) ((stableStrands δ).projection q (b t)) := by
        rw [← hf, projection_stableStrands q hδ, sh_stableOf, sh_stableOf,
          ← stableOf_padRight (k := b t) rfl rfl f, stableOf_mul, stableOf_mul]
        simp only [padRight_apply, castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]
      rw [hcomm, mul_assoc, StrandShift.forkOf_eq q _ ha hb hc,
        (stableStrands δ).sh_projection_mul_fork hδ hq ha hb (by omega)]

omit hδ hq in
/-- A path of forks begins with its first part. -/
theorem exists_forkPath_eq_mul {t : ℕ} (ht : t ≤ N) :
    ∃ R, (stableStrands δ).forkPath q b p N = (stableStrands δ).forkPath q b p t * R := by
  induction N, ht using Nat.le_induction with
  | base => exact ⟨1, (mul_one _).symm⟩
  | succ N _ ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨R * (stableStrands δ).forkOf q (p N) (b N) (p (N + 1)),
      by rw [StrandShift.forkPath, hR, mul_assoc]⟩

/-- A path of forks ends with the idempotent of its last colour. -/
theorem forkPath_mul_projection (hp0 : p 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) :
    (stableStrands δ).forkPath q b p N * (stableStrands δ).projection q (p N) =
      (stableStrands δ).forkPath q b p N := by
  cases N with
  | zero => rw [hp0, StrandShift.projection_zero, mul_one]
  | succ N =>
    obtain ⟨x, y, z, ha, hb, hc, hk⟩ := exists_vertex (hp N (by omega))
    rw [StrandShift.forkPath, StrandShift.forkOf_eq q _ ha hb hc, StrandShift.fork_eq q _ ha hb hc]
    simp only [mul_assoc]
    rw [(stableStrands δ).projection_mul_self hδ hq (by omega)]

/-- A path of forks comes through the idempotent of its colour in the bunch of its first
bundles. -/
theorem exists_bunch_mul_forkPath (hp0 : p 0 = 0)
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) {t : ℕ} (ht : t ≤ N) :
    ∃ (G : TLCat.of δ (∑ s ∈ range t, b s) ⟶ TLCat.of δ (p t))
      (e : TLCat.of δ (p t) ⟶ TLCat.of δ (∑ s ∈ range t, b s)),
      stableOf (G ≫ (jonesWenzl δ (p t)).asHom ≫ e) * (stableStrands δ).forkPath q b p N =
        (stableStrands δ).forkPath q b p N := by
  have hp' : ∀ s < t, truncatedCG k (p s) (b s) (p (s + 1)) = 1 := fun s hs => hp s (by omega)
  obtain ⟨M, hM⟩ := mergePath_mem_stableHoms hδ hp0 hp'
  obtain ⟨F, hF⟩ := forkPath_mem_stableHoms hδ hp0 hp'
  obtain ⟨c, hc, hiff⟩ := exists_mergePath_mul_forkPath hδ hq hp0 hp0 hp' hp'
  obtain ⟨R, hR⟩ := exists_forkPath_eq_mul (δ := δ) (q := q) (b := b) (p := p) ht
  refine ⟨c⁻¹ • M, F, ?_⟩
  rw [Linear.smul_comp, map_smul, ← stableOf_mul, ← stableOf_mul,
    ← projection_stableStrands q hδ, hM, hF, smul_mul_assoc, hR]
  simp only [mul_assoc]
  rw [← mul_assoc ((stableStrands δ).mergePath q b p t), hc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, smul_smul, inv_mul_cancel₀ (hiff.2 fun _ _ => rfl), one_smul]
  simp only [← mul_assoc]
  rw [forkPath_mul_projection hδ hq hp0 hp', forkPath_mul_projection hδ hq hp0 hp']

omit hq in
/-- The idempotent of a row fixes a stable tangle that the idempotents of its bundles fix. -/
theorem stableOf_petalIdem_mul : ∀ {g : ℕ} (a : Fin g → ℕ),
    (∀ j : Fin g, b (2 * (j : ℕ)) = a j ∧ b (2 * (j : ℕ) + 1) = a j) → ∀ x : StableTangle δ,
    (∀ t < 2 * g, (stableStrands δ).sh (∑ s ∈ range t, b s)
      ((stableStrands δ).projection q (b t)) * x = x) →
    stableOf (petalIdem δ a) * x = x
  | 0, a, _, x, _ => by
    have e : stableOf (petalIdem δ a) = stableOf (𝟙 (TLCat.of δ 0)) := rfl
    rw [e, stableOf_id, one_mul]
  | g + 1, a, hb, x, h => by
    have hb' : ∀ j : Fin g, b (2 * (j : ℕ)) = a j.castSucc ∧ b (2 * (j : ℕ) + 1) = a j.castSucc :=
      fun j => hb j.castSucc
    have e : stableOf (petalIdem δ a) = stableOf (tensorHom δ (tensorHom δ
        (petalIdem δ fun j => a j.castSucc) (jonesWenzl δ (a (Fin.last g))).asHom)
          (jonesWenzl δ (a (Fin.last g))).asHom) := rfl
    have hpair : ∀ {n m n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m)
        (f' : TLCat.of δ n' ⟶ TLCat.of δ m'),
        stableOf (tensorHom δ f f') = (stableStrands δ).sh m (stableOf f') * stableOf f :=
      fun {n m n' m'} f f' => by
        rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl f, stableOf_mul, padRight_apply,
          castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]
    have h₁ := h (2 * g + 1) (by omega)
    have h₂ := h (2 * g) (by omega)
    rw [sum_range_succ, sum_range_two_mul_eq_petalSize _ hb',
      show b (2 * g) = a (Fin.last g) from (hb (Fin.last g)).1] at h₁
    rw [sum_range_two_mul_eq_petalSize _ hb'] at h₂
    rw [show b (2 * g + 1) = a (Fin.last g) from (hb (Fin.last g)).2] at h₁
    rw [show b (2 * g) = a (Fin.last g) from (hb (Fin.last g)).1] at h₂
    rw [e, hpair, hpair, ← projection_stableStrands q hδ, mul_assoc, mul_assoc,
      stableOf_petalIdem_mul (fun j => a j.castSucc) hb' x fun t ht => h t (by omega), h₂, h₁]

section Closed

variable (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hδ0 : δ ≠ 0) {g : ℕ} {a : Fin g → ℕ}
  (hb : ∀ j : Fin g, b (2 * (j : ℕ)) = a j ∧ b (2 * (j : ℕ) + 1) = a j)
include hq hb

/-- The morphism of a closed path ends with the idempotent of its row. -/
theorem stableClose_forkPath_comp_petalIdem (hp0 : p 0 = 0)
    (hp : ∀ t < 2 * g, truncatedCG k (p t) (b t) (p (t + 1)) = 1) :
    stableClose hδ0 (petalSize a) ((stableStrands δ).forkPath q b p (2 * g)) ≫ petalIdem δ a =
      stableClose hδ0 (petalSize a) ((stableStrands δ).forkPath q b p (2 * g)) := by
  rw [← stableClose_stableOf_mul, stableOf_petalIdem_mul hδ a hb _ fun t ht =>
    sh_projection_mul_forkPath hδ hq hp0 hp ht]

/-- The reflected path of a closed path pairs with it alone. -/
theorem exists_closureTrace_forkPath (hp0' : p' 0 = 0)
    (hp' : ∀ t < 2 * g, truncatedCG k (p' t) (b t) (p' (t + 1)) = 1) (hlast' : p' (2 * g) = 0) :
    ∃ y : TLCat.of δ (petalSize a) ⟶ TLCat.of δ 0, ∀ p : ℕ → ℕ, p 0 = 0 →
      (∀ t < 2 * g, truncatedCG k (p t) (b t) (p (t + 1)) = 1) → p (2 * g) = 0 →
      (closureTrace (stableClose hδ0 (petalSize a)
          ((stableStrands δ).forkPath q b p (2 * g)) ≫ y) ≠ 0 ↔ ∀ t ≤ 2 * g, p t = p' t) := by
  obtain ⟨y, hy⟩ : (stableStrands δ).mergePath q b p' (2 * g) ∈ stableHoms δ (petalSize a) 0 := by
    have := mergePath_mem_stableHoms hδ hp0' hp'
    rwa [sum_range_two_mul_eq_petalSize a hb, hlast'] at this
  refine ⟨y, fun p hp0 hp hlast => ?_⟩
  obtain ⟨c, hc, hiff⟩ := exists_mergePath_mul_forkPath hδ hq hp0 hp0' hp hp'
  have h1 : stableClose hδ0 0 (1 : StableTangle δ) = 𝟙 _ := by
    rw [← stableOf_id 0, stableClose_stableOf]
  rw [← stableClose_stableOf_mul, hy, hc, hlast, StrandShift.projection_zero, map_smul, h1,
    map_smul, closureTrace_id, smul_eq_mul, pow_zero, mul_one, hiff]

end Closed

end Canon.TL

end
