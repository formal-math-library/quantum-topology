/-
The state inside the cell: a system of curves over the diamond with rounded corners meets no wall.
-/
import Canon.Lemmas.Skein.Punctured.LineCrossings
import Canon.Lemmas.Skein.Punctured.Diamond

/-!
# The state inside the cell meets no wall

The diamond `|x| + |y| = 1/2` of the plane meets the walls `x ∈ ℤ`, `y ∈ ℤ` in its four corners
only.  If the corners are cut out and replaced by arcs which stay in the closed quadrants to the
sides of the corners, nothing of the walls is left: a system of lifted curves which covers the
image of such a set on the punctured torus has no wall parameter.

## Main results

* `Skein.Punctured.not_isWall_of_square_state`: the statement above.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-! ### The state inside the cell -/

/-- A point of the diamond with an integer coordinate is one of its four corners. -/
theorem eq_corner_of_mem_dia {z : ℝ × ℝ} (hz : z ∈ dia)
    (h : (∃ m : ℤ, z.1 = m) ∨ ∃ m : ℤ, z.2 = m) :
    z = (1 / 2, 0) ∨ z = (-1 / 2, 0) ∨ z = (0, 1 / 2) ∨ z = (0, -1 / 2) := by
  have hz' : |z.1| + |z.2| = 1 / 2 := hz
  have hint : ∀ (x : ℝ) (m : ℤ), x = m → |x| ≤ 1 / 2 → x = 0 := by
    intro x m hx hle
    have h1 : |(m : ℝ)| < 1 := by
      rw [← hx]
      linarith
    have h2 : |m| < 1 := by exact_mod_cast h1
    rw [hx, Int.abs_lt_one_iff.1 h2, Int.cast_zero]
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : z.1 = 0 := hint _ m hm (by linarith [abs_nonneg z.2])
    rw [h0, abs_zero, zero_add] at hz'
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hz' with h2 | h2
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h0 h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h0 (by rw [h2]; norm_num))))
  · have h0 : z.2 = 0 := hint _ m hm (by linarith [abs_nonneg z.1])
    rw [h0, abs_zero, add_zero] at hz'
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hz' with h1 | h1
    · exact Or.inl (Prod.ext h1 h0)
    · exact Or.inr (Or.inl (Prod.ext (by rw [h1]; norm_num) h0))

/-- The opposite corners of the diamond have the same images on the punctured torus. -/
theorem proj_neg_corner :
    proj ((-1 / 2 : ℝ), (0 : ℝ)) = proj ((1 / 2 : ℝ), (0 : ℝ)) ∧
      proj ((0 : ℝ), (-1 / 2 : ℝ)) = proj ((0 : ℝ), (1 / 2 : ℝ)) := by
  constructor
  · rw [proj_eq_proj_iff (notMem_lattice_of_fst (m := -1) (by norm_num) (by norm_num))
      (notMem_lattice_of_fst (m := 0) (by norm_num) (by norm_num))]
    exact Cover.mem_lattice_iff_exists.2 ⟨-1, 0, by norm_num, by norm_num⟩
  · rw [proj_eq_proj_iff (notMem_lattice_of_snd (m := -1) (by norm_num) (by norm_num))
      (notMem_lattice_of_snd (m := 0) (by norm_num) (by norm_num))]
    exact Cover.mem_lattice_iff_exists.2 ⟨0, -1, by norm_num, by norm_num⟩

/-- The state whose arcs lie in the corners of the inner diamond meets no wall. -/
theorem not_isWall_of_square_state {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    {G₁ G₂ E₁ E₂ : Set (ℝ × ℝ)} (hP : ((1 / 2 : ℝ), (0 : ℝ)) ∈ G₁)
    (hQ : ((0 : ℝ), (1 / 2 : ℝ)) ∈ G₂)
    (hE₁ : ∀ z ∈ E₁, z ∈ Metric.ball ((1 / 2 : ℝ), (0 : ℝ)) (1 / 8) ∧ z ≠ (1 / 2, 0) ∧
      ∃ a b : ℝ, z = (1 / 2, 0) + a • ((1 : ℝ), (-1 : ℝ)) + b • ((1 : ℝ), (1 : ℝ)) ∧
        (1 : ℝ) * (a * b) ≤ 0)
    (hE₂ : ∀ z ∈ E₂, z ∈ Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) (1 / 8) ∧ z ≠ (0, 1 / 2) ∧
      ∃ a b : ℝ, z = (0, 1 / 2) + a • ((1 : ℝ), (-1 : ℝ)) + b • ((1 : ℝ), (1 : ℝ)) ∧
        (-1 : ℝ) * (a * b) ≤ 0)
    (hp : pSet γ = (((proj '' dia \ proj '' G₁) ∪ proj '' E₁) \ proj '' G₂) ∪ proj '' E₂) :
    ∀ i s, ¬ IsWall (γ i) s := by
  intro i s hw
  obtain ⟨w, hloop⟩ := hγ.1 i
  have hoff : γ i s ∉ lattice := hloop.2.2.2.1 s
  have hmem : proj (γ i s) ∈ pSet γ := mem_iUnion.2 ⟨i, s, rfl⟩
  rw [hp] at hmem
  -- a point off the lattice over the same point of the torus has an integer coordinate
  have key : ∀ z : ℝ × ℝ, z ∉ lattice → proj z = proj (γ i s) →
      (∃ m : ℤ, z.1 = m) ∨ ∃ m : ℤ, z.2 = m := by
    intro z hz h
    obtain ⟨a, b, h1, h2⟩ := Cover.mem_lattice_iff_exists.1 ((proj_eq_proj_iff hz hoff).1 h)
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    rcases hw with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl ⟨a + m, by push_cast; linarith⟩
    · exact Or.inr ⟨b + m, by push_cast; linarith⟩
  -- the coordinates of the points of the two balls
  have hball : ∀ (z c : ℝ × ℝ), z ∈ Metric.ball c (1 / 8) →
      |z.1 - c.1| < 1 / 8 ∧ |z.2 - c.2| < 1 / 8 := by
    intro z c hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz
    exact hz
  rcases hmem with ⟨⟨⟨z, hz, hzp⟩, hG₁⟩ | ⟨z, hz, hzp⟩, hG₂⟩ | ⟨z, hz, hzp⟩
  · -- a point of the diamond: it is a corner, which was removed
    have hzoff : z ∉ lattice := by
      intro hzl
      obtain ⟨m, k, hm, hk⟩ := Cover.mem_lattice_iff_exists.1 hzl
      have hz' : |z.1| + |z.2| = 1 / 2 := hz
      rw [hm, hk] at hz'
      have h2 : (2 : ℝ) * ((|m| + |k| : ℤ) : ℝ) = 1 := by
        push_cast
        linarith
      have h3 : 2 * (|m| + |k|) = 1 := by exact_mod_cast h2
      omega
    rcases eq_corner_of_mem_dia hz (key z hzoff hzp) with h | h | h | h
    · exact hG₁ ⟨_, hP, by rw [← hzp, h]⟩
    · exact hG₁ ⟨_, hP, by rw [← hzp, h, proj_neg_corner.1]⟩
    · exact hG₂ ⟨_, hQ, by rw [← hzp, h]⟩
    · exact hG₂ ⟨_, hQ, by rw [← hzp, h, proj_neg_corner.2]⟩
  · -- a point of the arcs at the corner `(1/2, 0)`
    obtain ⟨hzb, hne, a, b, hab, hsign⟩ := hE₁ z hz
    obtain ⟨h1, h2⟩ := hball z _ hzb
    rw [abs_lt] at h1 h2
    simp only [sub_zero] at h2
    have hzoff : z ∉ lattice :=
      notMem_lattice_of_fst (m := 0) (by push_cast; linarith) (by push_cast; linarith)
    have hz1 : z.1 = 1 / 2 + a + b := by
      rw [hab]
      simp
    have hz2 : z.2 = b - a := by
      rw [hab]
      simp
      ring
    rcases key z hzoff hzp with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm] at h1
      have h3 : 0 < m := by
        have : (0 : ℝ) < m := by linarith
        exact_mod_cast this
      have h4 : m < 1 := by
        have : (m : ℝ) < 1 := by linarith
        exact_mod_cast this
      omega
    · rw [hm] at h2
      have h3 : -1 < m := by
        have : (-1 : ℝ) < m := by linarith
        exact_mod_cast this
      have h4 : m < 1 := by
        have : (m : ℝ) < 1 := by linarith
        exact_mod_cast this
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero] at hm
      have hba : b = a := by linarith
      have ha : a = 0 := by
        rw [hba] at hsign
        nlinarith [sq_nonneg a]
      exact hne (Prod.ext (by rw [hz1, hba, ha]; norm_num) (by rw [hz2, hba, ha]; norm_num))
  · -- a point of the arcs at the corner `(0, 1/2)`
    obtain ⟨hzb, hne, a, b, hab, hsign⟩ := hE₂ z hz
    obtain ⟨h1, h2⟩ := hball z _ hzb
    rw [abs_lt] at h1 h2
    simp only [sub_zero] at h1
    have hzoff : z ∉ lattice :=
      notMem_lattice_of_snd (m := 0) (by push_cast; linarith) (by push_cast; linarith)
    have hz1 : z.1 = a + b := by
      rw [hab]
      simp
    have hz2 : z.2 = 1 / 2 + b - a := by
      rw [hab]
      simp
      ring
    rcases key z hzoff hzp with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm] at h1
      have h3 : -1 < m := by
        have : (-1 : ℝ) < m := by linarith
        exact_mod_cast this
      have h4 : m < 1 := by
        have : (m : ℝ) < 1 := by linarith
        exact_mod_cast this
      have hm0 : m = 0 := by omega
      rw [hm0, Int.cast_zero] at hm
      have hba : b = -a := by linarith
      have ha : a = 0 := by
        rw [hba] at hsign
        nlinarith [sq_nonneg a]
      exact hne (Prod.ext (by rw [hz1, hba, ha]; norm_num) (by rw [hz2, hba, ha]; norm_num))
    · rw [hm] at h2
      have h3 : 0 < m := by
        have : (0 : ℝ) < m := by linarith
        exact_mod_cast this
      have h4 : m < 1 := by
        have : (m : ℝ) < 1 := by linarith
        exact_mod_cast this
      omega

end Skein.Punctured
