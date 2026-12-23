import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Tiles

/-!
# The action of Riley's group on the edges of the two tetrahedra

An element of Riley's group is determined up to sign by the images of two cusps of a tetrahedron.
Hence only `±1` fixes a point, and a point with four positive weights lies in the orbit of no
other point of the two tetrahedra.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The conjugate `(p - q) - q ω` of `p + q ω`, the inverse of a unit. -/
def conjugate (u : EisensteinInt) : EisensteinInt := ⟨u.re - u.im, -u.im⟩

/-- The determinant of two column vectors. -/
def colDet (v w : Fin 2 → EisensteinInt) : EisensteinInt := v 0 * w 1 - w 0 * v 1

/-- The only candidate for a matrix of determinant one taking the cusps `k, l` of the tetrahedron
`i` to the cusps `k', l'` of `j`, with factor `ε` at the first cusp. -/
def edgeMatrix (i : Fin 2) (k l : Fin 4) (j : Fin 2) (k' l' : Fin 4) (ε : EisensteinInt) :
    Matrix (Fin 2) (Fin 2) EisensteinInt :=
  let v := vertex i k
  let w := vertex i l
  let v' := vertex j k'
  let w' := vertex j l'
  let d := colDet v w
  let ε' := d * conjugate (colDet v' w') * conjugate ε
  conjugate d • (!![ε * v' 0, ε' * w' 0; ε * v' 1, ε' * w' 1] * !![w 1, -w 0; -v 1, v 0])

/-- Distinct cusps of a tetrahedron span: their determinant is a unit. -/
theorem norm_colDet_vertex : ∀ i k l, k ≠ l →
    conjugate (colDet (vertex i k) (vertex i l)) * colDet (vertex i k) (vertex i l) = 1 := by
  decide +kernel

/-- The units are inverse to their conjugates. -/
theorem conjugate_mul_units : ∀ u ∈ units, conjugate u * u = 1 := by
  decide +kernel

/-- Matrices of determinant one keep the determinant of two vectors. -/
theorem colDet_mulVec (g : SL(2, EisensteinInt)) (v w : Fin 2 → EisensteinInt) :
    colDet ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ v)
      ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ w) = colDet v w := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp [colDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - w 0 * v 1) * hdet

/-- Unit multiples of one vector have determinant zero. -/
theorem colDet_smul_self (a : EisensteinInt) (v : Fin 2 → EisensteinInt) :
    colDet (a • v) v = 0 := by
  simp [colDet]; ring

/-- A matrix taking two cusps to two cusps is the candidate. -/
theorem eq_edgeMatrix {g : SL(2, EisensteinInt)} {i j : Fin 2} {k l k' l' : Fin 4}
    (hkl : k ≠ l) (hkl' : k' ≠ l') {ε ε' : EisensteinInt} (hε : ε ∈ units)
    (h : (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k = ε • vertex j k')
    (h' : (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i l = ε' • vertex j l') :
    (g : Matrix (Fin 2) (Fin 2) EisensteinInt) = edgeMatrix i k l j k' l' ε := by
  have hd := norm_colDet_vertex i k l hkl
  have hd' := norm_colDet_vertex j k' l' hkl'
  have hu := conjugate_mul_units ε hε
  have key := colDet_mulVec g (vertex i k) (vertex i l)
  rw [h, h'] at key
  have hε' : ε' = colDet (vertex i k) (vertex i l) *
      conjugate (colDet (vertex j k') (vertex j l')) *
      conjugate ε := by
    rw [← key]
    simp [colDet] at hd' ⊢
    linear_combination -ε' * hu - ε' * ε * conjugate ε * hd'
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have f0 := congrFun h' 0
  have f1 := congrFun h' 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1 f0 f1
  simp only [edgeMatrix]
  rw [← hε']
  simp only [colDet] at hd ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp [← e0, ← e1, ← f0, ← f1]
  · linear_combination -(g 0 0) * hd
  · linear_combination -(g 0 1) * hd
  · linear_combination -(g 1 0) * hd
  · linear_combination -(g 1 1) * hd

/-- A candidate that fixes two cusps and lies in the group has factor `±1`. -/
theorem edgeMatrix_table_fixed : ∀ i k l, k ≠ l → ∀ ε ∈ units,
    code ((edgeMatrix i k l i k l ε).map residue) ∈ table →
      edgeMatrix i k l i k l ε = 1 ∨ edgeMatrix i k l i k l ε = -1 := by
  decide +kernel

/-- An element that keeps two cusps of a tetrahedron is `±1`. -/
theorem eq_one_or_neg_one_of_fixed_edge {g : SL(2, EisensteinInt)} (hg : g ∈ riley) {i : Fin 2}
    {k l : Fin 4} (hkl : k ≠ l)
    (hk : ∃ ε ∈ units, (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k = ε • vertex i k)
    (hl : ∃ ε ∈ units, (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i l = ε • vertex i l) :
    g = 1 ∨ g = -1 := by
  obtain ⟨ε, hε, he⟩ := hk
  obtain ⟨_, -, hf⟩ := hl
  have e := eq_edgeMatrix hkl hkl hε he hf
  have hc := (mem_riley_iff g).1 hg
  rw [residueMatrix, e] at hc
  rcases edgeMatrix_table_fixed i k l hkl ε hε hc with h | h
  · exact Or.inl (Subtype.ext (e.trans (h.trans Matrix.SpecialLinearGroup.coe_one.symm)))
  · exact Or.inr (Subtype.ext (e.trans (h.trans (by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]))))

/-- Products with conjugates of units are units. -/
theorem mul_conjugate_mem_units : ∀ u ∈ units, ∀ v ∈ units, v * conjugate u ∈ units := by
  decide +kernel

/-- An element of Riley's group is determined up to sign by the images of two cusps. -/
theorem eq_or_eq_neg_of_edge {g g' : SL(2, EisensteinInt)} (hg : g ∈ riley) (hg' : g' ∈ riley)
    {i j : Fin 2} {k l k' l' : Fin 4} (hkl : k ≠ l)
    (h₁ : ∃ ε ∈ units, (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k = ε • vertex j k')
    (h₂ : ∃ ε ∈ units, (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i l = ε • vertex j l')
    (h₁' : ∃ ε ∈ units, (g' : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k = ε • vertex j k')
    (h₂' : ∃ ε ∈ units,
      (g' : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i l = ε • vertex j l') :
    g' = g ∨ g' = -g := by
  have key : ∀ a b, (∃ ε ∈ units,
      (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i a = ε • vertex j b) →
      (∃ ε ∈ units, (g' : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i a = ε • vertex j b) →
      ∃ ε ∈ units, ((g⁻¹ * g' : SL(2, EisensteinInt)) : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ
        vertex i a = ε • vertex i a := by
    rintro a b ⟨ε, hε, he⟩ ⟨ε₂, hε₂, he₂⟩
    refine ⟨ε₂ * conjugate ε, mul_conjugate_mem_units ε hε ε₂ hε₂, ?_⟩
    have hb : vertex j b = conjugate ε •
        ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i a) := by
      rw [he, smul_smul, conjugate_mul_units ε hε, one_smul]
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, he₂, hb, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, smul_smul]
  rcases eq_one_or_neg_one_of_fixed_edge (mul_mem (inv_mem hg) hg') hkl (key k k' h₁ h₁')
      (key l l' h₂ h₂') with h | h
  · exact Or.inl (inv_mul_eq_one.1 h).symm
  · exact Or.inr (by rw [eq_mul_of_inv_mul_eq h, mul_neg, mul_one])

/-- Distinct cusps of a tetrahedron are not proportional. -/
theorem vertex_injective_units : ∀ i k l, ∀ ε ∈ units, vertex i k = ε • vertex i l → k = l := by
  decide +kernel

/-- No element permutes cusps of a tetrahedron cyclically. -/
theorem edgeMatrix_no_cycle : ∀ i k l m, k ≠ l → l ≠ m → ∀ ε ∈ units,
    code ((edgeMatrix i k l i l m ε).map residue) ∈ table →
      ¬(m = k ∨ colDet (edgeMatrix i k l i l m ε *ᵥ vertex i m) (vertex i k) = 0 ∨
        ∃ n, colDet (edgeMatrix i k l i l m ε *ᵥ vertex i m) (vertex i n) = 0 ∧
          colDet (edgeMatrix i k l i l m ε *ᵥ vertex i n) (vertex i k) = 0) := by
  decide +kernel

/-- No element other than `±1` fixes a point given by weights. -/
theorem eq_one_or_neg_one_of_smul_develop {g : SL(2, EisensteinInt)} (hg : g ∈ riley)
    {i : Fin 2} {u : Fin 4 → ℝ} (hu : IsWeight u) (h : toSL g • develop i u = develop i u) :
    g = 1 ∨ g = -1 := by
  choose! σ hσu ε hε hσ using weights_of_smul_develop_eq hu hu h
  have hsupp : ∀ k, u k ≠ 0 → u (σ k) ≠ 0 := fun k hk => by rwa [hσu k hk]
  have hinj : ∀ k l, u k ≠ 0 → u l ≠ 0 → σ k = σ l → k = l := by
    intro k l hk hl he
    by_contra hne
    have h1 := colDet_mulVec g (vertex i k) (vertex i l)
    rw [hσ k hk, hσ l hl, he] at h1
    have h0 : colDet (vertex i k) (vertex i l) = 0 := by
      rw [← h1]; simp [colDet]; ring
    have := norm_colDet_vertex i k l hne
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  by_cases hfix : ∀ k, u k ≠ 0 → σ k = k
  · obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra hall
      push Not at hall
      simpa [hall] using hu.sum_eq_one
    obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ u l ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu.ne_one k
        ((Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun l _ hl => hall l hl).symm.trans
          hu.sum_eq_one)
    refine eq_one_or_neg_one_of_fixed_edge (i := i) hg (Ne.symm hlk) ⟨ε k, hε k hk, ?_⟩ ⟨ε l,
        hε l hl, ?_⟩
    · rw [hσ k hk, hfix k hk]
    · rw [hσ l hl, hfix l hl]
  push Not at hfix
  obtain ⟨k, hk, hkl⟩ := hfix
  have hl := hsupp k hk
  have hlm : σ k ≠ σ (σ k) := fun e => hkl (hinj k (σ k) hk hl e).symm
  have e := eq_edgeMatrix (Ne.symm hkl) hlm (hε k hk) (hσ k hk) (hσ _ hl)
  have hc := (mem_riley_iff g).1 hg
  rw [residueMatrix, e] at hc
  refine absurd ?_ (edgeMatrix_no_cycle i k _ _ (Ne.symm hkl) hlm _ (hε k hk) hc)
  rw [← e]
  by_cases h2 : σ (σ k) = k
  · exact Or.inl h2
  have hm := hsupp _ hl
  have hzero : ∀ a, u a ≠ 0 →
      colDet ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i a) (vertex i (σ a)) = 0 :=
    fun a ha => by rw [hσ a ha, colDet_smul_self]
  by_cases h3 : σ (σ (σ k)) = k
  · exact Or.inr (Or.inl (by simpa [h3] using hzero _ hm))
  have hn := hsupp _ hm
  have h4 : σ (σ (σ (σ k))) = k := by
    have a1 : σ (σ (σ k)) ≠ σ k := fun e => h2 (hinj _ _ hm hk e)
    have a2 : σ (σ (σ k)) ≠ σ (σ k) := fun e => hlm (hinj _ _ hm hl e).symm
    have b1 : σ (σ (σ (σ k))) ≠ σ k := fun e => h3 (hinj _ _ hn hk e)
    have b2 : σ (σ (σ (σ k))) ≠ σ (σ k) := fun e => a1 (hinj _ _ hn hl e)
    have b3 : σ (σ (σ (σ k))) ≠ σ (σ (σ k)) := fun e => a2 (hinj _ _ hn hm e)
    have hfour : ∀ a b c d e : Fin 4, b ≠ a → c ≠ a → c ≠ b → d ≠ a → d ≠ b → d ≠ c →
        e ≠ b → e ≠ c → e ≠ d → e = a := by decide +kernel
    exact hfour k _ _ _ _ hkl h2 hlm.symm h3 a1 a2 b1 b2 b3
  exact Or.inr (Or.inr ⟨_, hzero _ hm, by simpa [h4] using hzero _ hn⟩)

/-- Riley's group fixes no point, except by `±1`. -/
theorem eq_one_or_neg_one_of_smul_eq {g : SL(2, EisensteinInt)} (hg : g ∈ riley)
    {p : UpperHalfSpace3} (h : toSL g • p = p) : g = 1 ∨ g = -1 := by
  obtain ⟨γ, hγ, i, u, hu, rfl⟩ := exists_mem_develop p
  rcases eq_one_or_neg_one_of_smul_develop (g := γ⁻¹ * g * γ)
      (mul_mem (mul_mem (inv_mem hγ) hg) hγ) hu (by
        rw [map_mul, map_mul, mul_smul, mul_smul, h, map_inv, inv_smul_smul]) with h1 | h1
  · exact Or.inl (by rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h1)
  · exact Or.inr (by
      have h2 := congrArg (fun x => γ * x * γ⁻¹) h1
      simpa [mul_assoc] using h2)

/-- Only the identity takes four cusps of a tetrahedron to cusps of one of the two. -/
theorem edgeMatrix_table_interior : ∀ i j k' l', k' ≠ l' → ∀ ε ∈ units,
    code ((edgeMatrix i 0 1 j k' l' ε).map residue) ∈ table →
      (∃ a, colDet (edgeMatrix i 0 1 j k' l' ε *ᵥ vertex i 2) (vertex j a) = 0) →
      (∃ a, colDet (edgeMatrix i 0 1 j k' l' ε *ᵥ vertex i 3) (vertex j a) = 0) →
      i = j ∧ k' = 0 ∧ l' = 1 := by
  decide +kernel

/-- A point with four positive weights is in the orbit of no other point of the two
tetrahedra. -/
theorem eq_of_smul_develop_of_pos {g : SL(2, EisensteinInt)} (hg : g ∈ riley) {i j : Fin 2}
    {u u' : Fin 4 → ℝ} (hu : IsWeight u) (hu' : IsWeight u') (hpos : ∀ k, u k ≠ 0)
    (h : toSL g • develop i u = develop j u') : i = j ∧ (g = 1 ∨ g = -1) ∧ u = u' := by
  choose σ hσu ε hε hσ using fun k => weights_of_smul_develop_eq hu hu' h k (hpos k)
  have hne : σ 0 ≠ σ 1 := by
    intro he
    have h1 := colDet_mulVec g (vertex i 0) (vertex i 1)
    rw [hσ, hσ, he] at h1
    have h0 : colDet (vertex i 0) (vertex i 1) = 0 := by
      rw [← h1]; simp [colDet]; ring
    have := norm_colDet_vertex i 0 1 (by decide)
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have e := eq_edgeMatrix (by decide : (0 : Fin 4) ≠ 1) hne (hε 0) (hσ 0) (hσ 1)
  have hc := (mem_riley_iff g).1 hg
  rw [residueMatrix, e] at hc
  obtain ⟨rfl, h0, h1⟩ := edgeMatrix_table_interior i j _ _ hne _ (hε 0) hc
    ⟨σ 2, by rw [← e, hσ, colDet_smul_self]⟩ ⟨σ 3, by rw [← e, hσ, colDet_smul_self]⟩
  have hone := eq_one_or_neg_one_of_fixed_edge hg (by decide : (0 : Fin 4) ≠ 1)
    ⟨ε 0, hε 0, by rw [hσ, h0]⟩ ⟨ε 1, hε 1, by rw [hσ, h1]⟩
  refine ⟨rfl, hone, funext fun k => ?_⟩
  have hk : σ k = k := by
    rcases hone with rfl | rfl
    · exact (vertex_injective_units i k (σ k) (ε k) (hε k) (by simpa using hσ k)).symm
    · have hneg : ∀ ε ∈ units, -ε ∈ units := by decide +kernel
      refine (vertex_injective_units i k (σ k) _ (hneg _ (hε k)) ?_).symm
      simpa [Matrix.neg_mulVec, neg_eq_iff_eq_neg] using hσ k
  rw [← hσu k, hk]

end Canon.UpperHalfSpace3.FigureEight
