/-
Group valued cocycles are determined by, and extend from, small simplices.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.SmallSimplices
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Cocycles and small simplices

A function on the pairs of nearby points of a standard simplex that multiplies on small triangles
is the restriction of exactly one function on all pairs that multiplies on all triangles: cut the
segment between two points into short pieces.  So a function on the simplices small for a cover
that multiplies on small triangles is the restriction of exactly one group valued cocycle.

## Main results

* `TopologicalFour.Twisted.exists_cocycle_of_small`: the extension.
* `TopologicalFour.Twisted.IsCocycle.eq_of_small`: cocycles agreeing on small simplices are equal.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision Set

universe u

noncomputable section

namespace TopologicalFour.Twisted

section Segment

variable {n : ℕ} {G : Type*} [Group G]

/-- The `i`-th of the points that cut the segment from `p` to `q` into `N` equal pieces. -/
def splitPoint (N i : ℕ) (p q : Splx n) : Splx n :=
  affine ![p, q] ⟨![1 - min 1 ((i : ℝ) / N), min 1 ((i : ℝ) / N)],
    fun j => by
      fin_cases j
      · simp
      · exact le_min zero_le_one (by positivity),
    by simp [Fin.sum_univ_two]⟩

theorem splitPoint_apply (N i : ℕ) (p q : Splx n) (l : Fin (n + 1)) :
    splitPoint N i p q l =
      (1 - min 1 ((i : ℝ) / N)) * p l + min 1 ((i : ℝ) / N) * q l := by
  rw [splitPoint, affine_apply, Fin.sum_univ_two]
  rfl

theorem splitPoint_zero (N : ℕ) (p q : Splx n) : splitPoint N 0 p q = p :=
  stdSimplex.ext (funext fun l => by rw [splitPoint_apply]; simp)

theorem splitPoint_end {N : ℕ} (hN : 0 < N) (p q : Splx n) : splitPoint N N p q = q :=
  stdSimplex.ext (funext fun l => by
    rw [splitPoint_apply, div_self (by exact_mod_cast hN.ne')]
    simp)

/-- Neighbouring points of division are at most a piece apart. -/
theorem dist_splitPoint_succ_le (N i : ℕ) (p q : Splx n) :
    dist (splitPoint N i p q) (splitPoint N (i + 1) p q) ≤ 1 / (N : ℝ) := by
  refine (dist_le_iff (by positivity)).2 fun l => ?_
  rw [splitPoint_apply, splitPoint_apply]
  have hmin : |min 1 ((i : ℝ) / N) - min 1 (((i + 1 : ℕ) : ℝ) / N)| ≤ 1 / (N : ℝ) := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm, Nat.cast_succ, add_div,
      add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hpq : |q l - p l| ≤ 1 := abs_sub_le_iff.2
    ⟨by linarith [stdSimplex.zero_le p l, stdSimplex.le_one q l],
      by linarith [stdSimplex.zero_le q l, stdSimplex.le_one p l]⟩
  calc |((_ : ℝ) - _)| =
      |min 1 ((i : ℝ) / N) - min 1 (((i + 1 : ℕ) : ℝ) / N)| * |q l - p l| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ 1 / (N : ℝ) * 1 := mul_le_mul hmin hpq (abs_nonneg _) (by positivity)
    _ = 1 / (N : ℝ) := mul_one _

/-- Segments with one end in common stay as near as their other ends. -/
theorem dist_splitPoint_right_le (N i : ℕ) (p q q' : Splx n) :
    dist (splitPoint N i p q) (splitPoint N i p q') ≤ dist q q' := by
  refine (dist_le_iff dist_nonneg).2 fun l => ?_
  rw [splitPoint_apply, splitPoint_apply, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (le_min zero_le_one (by positivity))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans
    ((dist_le_iff dist_nonneg).1 le_rfl l)

/-- The product of the first `i` labels of the segment from `p` to `q` cut into `N` pieces. -/
def segmentProd (L : Splx n → Splx n → G) (N : ℕ) (p q : Splx n) (i : ℕ) : G :=
  match i with
  | 0 => 1
  | i + 1 => segmentProd L N p q i * L (splitPoint N i p q) (splitPoint N (i + 1) p q)

/-- A function multiplicative on small triangles extends from nearby pairs to a function
multiplicative on all triangles. -/
theorem exists_mul_extension {L : Splx n → Splx n → G} {δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ p q r, dist p q ≤ δ → dist q r ≤ δ → dist p r ≤ δ → L p q * L q r = L p r) :
    ∃ E : Splx n → Splx n → G, (∀ p q r, E p q * E q r = E p r) ∧
      ∃ η, 0 < η ∧ ∀ p q, dist p q ≤ η → E p q = L p q := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 < 2 / δ).trans hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hη : 2 * (1 / (N : ℝ)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ hN0, mul_comm]
    exact ((div_lt_iff₀ hδ).1 hN).le
  set η : ℝ := 1 / (N : ℝ)
  have hη0 : 0 < η := by positivity
  set E : Splx n → Splx n → G := fun p q => segmentProd L N p q N with hE
  have hself : ∀ p, L p p = 1 := fun p =>
    mul_eq_left.1 (hL p p p (by simp [hδ.le]) (by simp [hδ.le]) (by simp [hδ.le]))
  have hmove : ∀ p q q', dist q q' ≤ η → E p q * L q q' = E p q' := by
    intro p q q' hq
    have key : ∀ i, segmentProd L N p q i * L (splitPoint N i p q) (splitPoint N i p q') =
        segmentProd L N p q' i := by
      intro i
      induction i with
      | zero => simp [segmentProd, splitPoint_zero, hself]
      | succ i ih =>
        set x := splitPoint N i p q
        set x' := splitPoint N (i + 1) p q
        set y := splitPoint N i p q'
        set y' := splitPoint N (i + 1) p q'
        have hx : dist x x' ≤ η := dist_splitPoint_succ_le N i p q
        have hy : dist y y' ≤ η := dist_splitPoint_succ_le N i p q'
        have hxy : dist x y ≤ η := (dist_splitPoint_right_le N i p q q').trans hq
        have hxy' : dist x' y' ≤ η := (dist_splitPoint_right_le N (i + 1) p q q').trans hq
        have hd : dist x y' ≤ δ := by linarith [dist_triangle x y y']
        rw [segmentProd, segmentProd, ← ih, mul_assoc, mul_assoc,
          hL x x' y' (by linarith) (by linarith) hd, hL x y y' (by linarith) (by linarith) hd]
    have h := key N
    rwa [splitPoint_end hNn, splitPoint_end hNn] at h
  have hEself : ∀ p, E p p = 1 := by
    intro p
    have hp : ∀ i, splitPoint N i p p = p := fun i =>
      stdSimplex.ext (funext fun l => by rw [splitPoint_apply]; ring)
    have : ∀ i, segmentProd L N p p i = 1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [segmentProd, ih, hp, hp, hself, one_mul]
    exact this N
  refine ⟨E, fun p q r => ?_, η, hη0, fun p q h => ?_⟩
  · have key : ∀ i, E p (splitPoint N i q r) = E p q * segmentProd L N q r i := by
      intro i
      induction i with
      | zero => rw [splitPoint_zero, segmentProd, mul_one]
      | succ i ih =>
        rw [← hmove p _ _ (dist_splitPoint_succ_le N i q r), ih, segmentProd, mul_assoc]
    have h := key N
    rw [splitPoint_end hNn] at h
    exact h.symm
  · rw [← hmove p p q h, hEself, one_mul]

/-- Functions multiplicative on all triangles that agree on nearby pairs are equal. -/
theorem mul_ext {E E' : Splx n → Splx n → G} (hE : ∀ p q r, E p q * E q r = E p r)
    (hE' : ∀ p q r, E' p q * E' q r = E' p r) {η : ℝ} (hη : 0 < η)
    (h : ∀ p q, dist p q ≤ η → E p q = E' p q) : E = E' := by
  funext p q
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have key : ∀ i, E p (splitPoint (N + 1) i p q) = E' p (splitPoint (N + 1) i p q) := by
    intro i
    induction i with
    | zero => rw [splitPoint_zero]; exact h p p (by simp [hη.le])
    | succ i ih =>
      rw [← hE p (splitPoint (N + 1) i p q), ← hE' p (splitPoint (N + 1) i p q), ih,
        h _ _ ((dist_splitPoint_succ_le _ _ _ _).trans (by exact_mod_cast hN.le))]
  have h' := key (N + 1)
  rwa [splitPoint_end (Nat.succ_pos N)] at h'

end Segment

variable {X : Type u} [TopologicalSpace X] {G : Type*} [Group G] {𝒰 : Set (Set X)} {n : ℕ}

/-- A function on edges that multiplies on a straight triangle multiplies its labels. -/
theorem label_mul_of_triangle {Z : Type*} [TopologicalSpace Z] (S : Straightening Z)
    {a₀ : Simplex X 1 → G} (F : C(Z, X)) (p q r : Z)
    (h : a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 (image S F ![p, q, r])) *
      a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 (image S F ![p, q, r])) =
      a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 (image S F ![p, q, r]))) :
    label S a₀ F p q * label S a₀ F q r = label S a₀ F p r := by
  rw [δ_image, δ_image, δ_image] at h
  have e₂ : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by
    funext i; fin_cases i <;> rfl
  have e₀ : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by
    funext i; fin_cases i <;> rfl
  have e₁ : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by
    funext i; fin_cases i <;> rfl
  rw [e₂, e₀, e₁] at h
  exact h

/-- The vertices of a standard edge. -/
theorem vertices_one : vertices 1 = ![stdSimplex.vertex 0, stdSimplex.vertex 1] := by
  funext i; fin_cases i <;> rfl

/-- The triangle with nearby vertices inside a simplex is small. -/
theorem exists_isSmall_affine (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) (σ : C(Splx (n + 1), X)) :
    ∃ δ, 0 < δ ∧ ∀ (k : ℕ) (w : Fin (k + 1) → Splx (n + 1)),
      (∀ i j, dist (w i) (w j) ≤ δ) → IsSmall 𝒰 (σ.comp (affine w)) := by
  obtain ⟨m, hm⟩ := exists_fine h𝒰 σ
  refine ⟨_, pow_pos ?_ m, fun k w hw => hm k w hw⟩
  unfold shrink
  positivity

/-- A function on edges that multiplies on small triangles extends, along every simplex, from
nearby pairs of points to all pairs, multiplicatively. -/
theorem exists_label_extension (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) {a₀ : Simplex X 1 → G}
    (ha : ∀ τ : Simplex X 2, IsSmall 𝒰 (SingularSimplex.toMap τ) →
      a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) =
        a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))
    (F : C(Splx (n + 1), X)) :
    ∃ E : Splx (n + 1) → Splx (n + 1) → G, (∀ p q r, E p q * E q r = E p r) ∧
      ∃ η, 0 < η ∧ ∀ p q, dist p q ≤ η → E p q = label (.stdSimplex _) a₀ F p q := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_isSmall_affine h𝒰 F
  refine exists_mul_extension hδ fun p q r hpq hqr hpr => label_mul_of_triangle _ F p q r (ha _ ?_)
  rw [toMap_image]
  refine hsmall 2 _ fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [hδ.le, hpq, hqr, hpr, dist_comm q p, dist_comm r q, dist_comm r p]

/-- A function on edges that multiplies on small triangles agrees on small edges with a
cocycle. -/
theorem exists_cocycle_of_small (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) (a₀ : Simplex X 1 → G)
    (ha : ∀ τ : Simplex X 2, IsSmall 𝒰 (SingularSimplex.toMap τ) →
      a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) =
        a₀ ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) :
    ∃ a : Simplex X 1 → G, IsCocycle a ∧
      ∀ e, IsSmall 𝒰 (SingularSimplex.toMap e) → a e = a₀ e := by
  choose E hE η hη hEa using fun {m : ℕ} (F : C(Splx (m + 1), X)) =>
    exists_label_extension h𝒰 ha F
  let a : Simplex X 1 → G := fun e =>
    E (m := 0) (SingularSimplex.toMap e) (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  have hside : ∀ (F : C(Splx 2, X)) (p q : Splx 2),
      a (image (.stdSimplex 2) F ![p, q]) = E (m := 1) F p q := by
    intro F p q
    set w : Fin 2 → Splx 2 := ![p, q] with hw
    set e := image (.stdSimplex 2) F w with he
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (affine w).continuous) _ (hη (m := 1) F)
    have h := mul_ext (hE (m := 0) (SingularSimplex.toMap e))
      (E' := fun s t => E (m := 1) F (affine w s) (affine w t)) (fun s t u => hE (m := 1) F _ _ _)
      (lt_min (hη (m := 0) (SingularSimplex.toMap e)) (half_pos hδ)) fun s t hst => by
        rw [hEa (m := 0) _ s t (hst.trans (min_le_left _ _)),
          hEa (m := 1) F _ _
            (hδ' ((hst.trans (min_le_right _ _)).trans_lt (half_lt_self hδ))).le,
          he, label_toMap_image]
        rfl
    show E (m := 0) (SingularSimplex.toMap e) _ _ = _
    rw [h]
    simp only [affine_vertex]
    rfl
  refine ⟨a, fun τ => ?_, fun e he => ?_⟩
  · rw [← image_vertices τ, δ_image, δ_image, δ_image]
    have e₂ : vertices 2 ∘ (2 : Fin 3).succAbove = ![vertices 2 0, vertices 2 1] := by
      funext i; fin_cases i <;> rfl
    have e₀ : vertices 2 ∘ (0 : Fin 3).succAbove = ![vertices 2 1, vertices 2 2] := by
      funext i; fin_cases i <;> rfl
    have e₁ : vertices 2 ∘ (1 : Fin 3).succAbove = ![vertices 2 0, vertices 2 2] := by
      funext i; fin_cases i <;> rfl
    rw [e₂, e₀, e₁, hside, hside, hside]
    exact hE (m := 1) _ _ _ _
  · have hmul : ∀ p q r, label (.stdSimplex 1) a₀ (SingularSimplex.toMap e) p q *
        label (.stdSimplex 1) a₀ (SingularSimplex.toMap e) q r =
        label (.stdSimplex 1) a₀ (SingularSimplex.toMap e) p r := fun p q r =>
      label_mul_of_triangle _ _ p q r (ha _ (by rw [toMap_image]; exact he.comp _))
    show E (m := 0) (SingularSimplex.toMap e) _ _ = _
    rw [mul_ext (hE (m := 0) (SingularSimplex.toMap e)) hmul (hη (m := 0) _) (hEa (m := 0) _),
      label, ← vertices_one, image_vertices]

/-- Cocycles that agree on small edges are equal. -/
theorem IsCocycle.eq_of_small (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) {a b : Simplex X 1 → G}
    (ha : IsCocycle a) (hb : IsCocycle b)
    (h : ∀ e, IsSmall 𝒰 (SingularSimplex.toMap e) → a e = b e) : a = b := by
  funext e
  obtain ⟨δ, hδ, hsmall⟩ := exists_isSmall_affine (n := 0) h𝒰 (SingularSimplex.toMap e)
  have h' : label (.stdSimplex 1) a (SingularSimplex.toMap e) =
      label (.stdSimplex 1) b (SingularSimplex.toMap e) := by
    refine mul_ext (label_mul _ ha _) (label_mul _ hb _) hδ fun p q hpq => h _ ?_
    rw [toMap_image]
    refine hsmall 1 _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dist_comm, hδ.le, hpq]
  have hv := congrFun (congrFun h' (stdSimplex.vertex 0)) (stdSimplex.vertex 1)
  rwa [label, label, ← vertices_one, image_vertices] at hv

end TopologicalFour.Twisted
