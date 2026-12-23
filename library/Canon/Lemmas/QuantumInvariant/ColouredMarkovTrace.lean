/-
The Markov trace of an enhanced Yang–Baxter matrix, with a colour on each strand.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.QuantumInvariant.SlotWeight
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower

/-!
# The Markov trace with a colour on each strand

Let the basis `ι` of a space be coloured by `col`, and let `c` be an invertible matrix on the
tensor square that satisfies the Yang–Baxter equation and exchanges the colours of the two
factors, as the braiding of a sum of modules does.  Let `G` be a matrix that preserves the
colours, such that `c` commutes with `G ⊗ G` and the partial traces over the second factor of
`(1 ⊗ G) c` and `(1 ⊗ G) c⁻¹` are the identity.  For a colour `κ j` on each slot `j` of a
braid word, the trace of `G ^ ⊗n` times the operator of the word over the states whose colours
are `κ` takes the same value on two words whose braids, with the colours on their slots, are
related by labelled Markov moves (`QuantumInvariant.trace_colourProj_eq_of_lMarkovEquiv`).

The braid group acts on the tensor power by `QuantumInvariant.braidUnit`; the operator of a
braid carries the states of colours `κ` to the states whose colours are `κ` permuted by the
braid, which gives the invariance under conjugation, and in a state with a diagonal entry that
is not zero the two last slots of a stabilised braid have the same colour, so that the trace
over the last factor is computed by `QuantumInvariant.trace_powOp_mul_pair_mul_extend`.

## Main definitions

* `QuantumInvariant.colourProj col κ`: the projection onto the states with the colours `κ`.

## Main results

* `Braid.LMarkovEquiv.map`: the labels of labelled Markov equivalent braids may be changed by a
  map.
* `Braid.LMarkovEquiv.eq_of_invariant`: a quantity that the labelled Markov moves do not change
  is constant on the classes.
* `QuantumInvariant.braidUnit_mul_colourProj`: the operator of a braid permutes the colours.
* `QuantumInvariant.trace_colourProj_eq_of_lMarkovEquiv`: the coloured trace is a function of
  the labelled Markov class.
-/

open scoped Kronecker

namespace Braid

variable {ι κ : Type*}

/-- Changing the labels by a map keeps labelled Markov moves. -/
theorem LMarkovMove.map (φ : ι → κ) {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovMove x y) :
    LMarkovMove (⟨x.1, x.2.1, φ ∘ x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → κ))
      ⟨y.1, y.2.1, φ ∘ y.2.2⟩ := by
  have hsnoc : ∀ {m : ℕ} (L : Fin m → ι) (a : ι),
      φ ∘ Fin.snoc (α := fun _ => ι) L a = Fin.snoc (α := fun _ => κ) (φ ∘ L) (φ a) := by
    intro m L a
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp
    · simp
  have hstab : ∀ {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}, IsLabelledStabilisation x y →
      IsLabelledStabilisation (⟨x.1, x.2.1, φ ∘ x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → κ))
        ⟨y.1, y.2.1, φ ∘ y.2.2⟩ := by
    rintro x y ⟨i, hi, rfl | rfl⟩
    · exact ⟨i, hi, Or.inl (by simp only [hsnoc]; rfl)⟩
    · exact ⟨i, hi, Or.inr (by simp only [hsnoc]; rfl)⟩
  rcases h with ⟨α, rfl⟩ | h | h
  · exact Or.inl ⟨α, rfl⟩
  · exact Or.inr (Or.inl (hstab h))
  · exact Or.inr (Or.inr (hstab h))

/-- Changing the labels by a map keeps labelled Markov equivalence. -/
theorem LMarkovEquiv.map (φ : ι → κ) {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovEquiv x y) :
    LMarkovEquiv (⟨x.1, x.2.1, φ ∘ x.2.2⟩ : (n : ℕ) × BraidGroup n × (Fin n → κ))
      ⟨y.1, y.2.1, φ ∘ y.2.2⟩ := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (h.map φ)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A quantity attached to labelled braids that is unchanged by conjugation, with the labels
carried along, and by the two stabilisations, the new slot with the label of the last old one,
takes the same value on labelled Markov equivalent braids. -/
theorem LMarkovEquiv.eq_of_invariant {X : Sort*} (F : ∀ n, BraidGroup n → (Fin n → ι) → X)
    (hconj : ∀ (n : ℕ) (α γ : BraidGroup n) (lab : Fin n → ι),
      F n (α⁻¹ * γ * α) (lab ∘ BraidGroup.toPerm n α) = F n γ lab)
    (hpos : ∀ (n : ℕ) (γ : BraidGroup (n + 1)) (lab : Fin (n + 1) → ι),
      F (n + 2) (BraidGroup.inclSucc (n + 1) γ * BraidGroup.σ (n := n + 2) (Fin.last n))
        (Fin.snoc (α := fun _ => ι) lab (lab (Fin.last n))) = F (n + 1) γ lab)
    (hneg : ∀ (n : ℕ) (γ : BraidGroup (n + 1)) (lab : Fin (n + 1) → ι),
      F (n + 2) (BraidGroup.inclSucc (n + 1) γ * (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹)
        (Fin.snoc (α := fun _ => ι) lab (lab (Fin.last n))) = F (n + 1) γ lab)
    {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)} (h : LMarkovEquiv x y) :
    F x.1 x.2.1 x.2.2 = F y.1 y.2.1 y.2.2 := by
  have hstab : ∀ x y : (n : ℕ) × BraidGroup n × (Fin n → ι), IsLabelledStabilisation x y →
      F x.1 x.2.1 x.2.2 = F y.1 y.2.1 y.2.2 := by
    rintro ⟨n, γ, lab⟩ y ⟨i, hi, h⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hi; omega⟩
    have hi' : i = Fin.last m := Fin.ext (by simpa using hi)
    subst hi'
    rcases h with rfl | rfl
    · exact (hpos m γ lab).symm
    · exact (hneg m γ lab).symm
  induction h with
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · exact (hconj _ α _ _).symm
    · exact hstab _ _ h
    · exact (hstab _ _ h).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Braid

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W : Type*} [DecidableEq W] (col : ι → W)

section Proj

variable {n : ℕ}

/-- The projection of the tensor power onto the span of the states whose colours are `κ`: the
diagonal matrix with the entry `1` at the states `f` with `col (f j) = κ j` for all slots `j`. -/
def colourProj (κ : Fin n → W) : Matrix (Fin n → ι) (Fin n → ι) K :=
  Matrix.diagonal fun f => if col ∘ f = κ then 1 else 0

/-- A matrix that exchanges the colours, applied in the slots of the letter `i`, carries the
states with the colours `κ` exchanged in these two slots to the states with the colours `κ`. -/
theorem siteOp_mul_colourProj {X : Matrix (ι × ι) (ι × ι) K}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (i : Fin (n - 1))
    (κ : Fin n → W) :
    siteOp i X * colourProj col (κ ∘ Braid.BraidGroup.adjSwap n i) =
      colourProj col κ * siteOp i X := by
  ext f g
  rw [colourProj, colourProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : siteOp i X f g = 0
  · rw [h, zero_mul, mul_zero]
  · have h1 := col_comp_eq_of_siteOp_ne_zero col hX i f g h
    have h2 : col ∘ g = κ ∘ Braid.BraidGroup.adjSwap n i ↔ col ∘ f = κ := by
      rw [h1]
      constructor
      · intro h3
        funext j
        have h4 := congrFun h3 (Braid.BraidGroup.adjSwap n i j)
        simp only [Function.comp_apply] at h4
        have h5 : Braid.BraidGroup.adjSwap n i (Braid.BraidGroup.adjSwap n i j) = j :=
          Equiv.swap_apply_self _ _ j
        rw [h5] at h4
        exact h4
      · intro h3
        rw [← h3]
        rfl
    by_cases h3 : col ∘ f = κ
    · rw [if_pos h3, if_pos (h2.2 h3), mul_one, one_mul]
    · rw [if_neg h3, if_neg fun h4 => h3 (h2.1 h4), mul_zero, zero_mul]

end Proj

section Rep

variable {n : ℕ} (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

/-- **The operator of a braid permutes the colours.** If `c` exchanges the colours, the
operator of the braid `γ` carries the states whose colours are `κ` permuted by the permutation
of `γ` to the states with the colours `κ`. -/
theorem braidUnit_mul_colourProj
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (γ : Braid.BraidGroup n) (κ : Fin n → W) :
    (braidUnit c hc hybe n γ).val * colourProj col (κ ∘ Braid.BraidGroup.toPerm n γ) =
      colourProj col κ * (braidUnit c hc hybe n γ).val := by
  have hmem : γ ∈ Subgroup.closure
      (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → Braid.BraidGroup n)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hmem using Subgroup.closure_induction generalizing κ with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [braidUnit, Braid.BraidGroup.lift_σ, Braid.BraidGroup.toPerm_σ]
    exact siteOp_mul_colourProj col (col_eq_of_inv_ne_zero col hcol) i κ
  | one =>
    rw [map_one, map_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Units.val_mul, Matrix.mul_assoc]
    have h1 : κ ∘ ⇑(Braid.BraidGroup.toPerm n x * Braid.BraidGroup.toPerm n y) =
        (κ ∘ Braid.BraidGroup.toPerm n x) ∘ Braid.BraidGroup.toPerm n y := rfl
    rw [h1, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
  | inv x _ hx =>
    have h1 := hx (κ ∘ Braid.BraidGroup.toPerm n x⁻¹)
    have h2 : (κ ∘ Braid.BraidGroup.toPerm n x⁻¹) ∘ Braid.BraidGroup.toPerm n x = κ := by
      funext j
      simp
    rw [h2] at h1
    rw [map_inv]
    calc ((braidUnit c hc hybe n x)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val *
          colourProj col (κ ∘ Braid.BraidGroup.toPerm n x⁻¹)
        = ((braidUnit c hc hybe n x)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val *
            (colourProj col (κ ∘ Braid.BraidGroup.toPerm n x⁻¹) *
              (braidUnit c hc hybe n x).val) *
            ((braidUnit c hc hybe n x)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, Matrix.mul_one]
      _ = colourProj col κ *
            ((braidUnit c hc hybe n x)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val := by
          rw [← h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mul]

variable {G : Matrix ι ι K}

/-- The trace of the projection onto the states of given colours times the tensor power of `G`
times the operator of a braid is invariant under conjugation of the braid, with the colours
carried along the conjugating braid. -/
theorem trace_colourProj_mul_braidUnit_conj
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c) (α γ : Braid.BraidGroup n) (κ : Fin n → W) :
    (colourProj col (κ ∘ Braid.BraidGroup.toPerm n α) * (powOp G *
      ((braidUnit c hc hybe n (α⁻¹ * γ * α))⁻¹ :
        (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val)).trace =
    (colourProj col κ * (powOp G *
      ((braidUnit c hc hybe n γ)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val)).trace := by
  set U := braidUnit c hc hybe n with hU
  have hcomm : powOp G * ((U α)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val =
      ((U α)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val * powOp G := by
    have := (powOp_commute_braidUnit c hc hybe hG α⁻¹).eq
    rwa [map_inv] at this
  have hP := braidUnit_mul_colourProj col c hc hybe hcol α κ
  have e1 : ((U (α⁻¹ * γ * α))⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val =
      ((U α)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val *
        ((U γ)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val * (U α).val := by
    rw [map_mul, map_mul, map_inv, mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul,
      Units.val_mul, Matrix.mul_assoc]
  calc (colourProj col (κ ∘ Braid.BraidGroup.toPerm n α) * (powOp G *
          ((U (α⁻¹ * γ * α))⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val)).trace
      = ((U α).val * colourProj col (κ ∘ Braid.BraidGroup.toPerm n α) * (powOp G *
          (((U α)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val *
            ((U γ)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val))).trace := by
        rw [e1, Matrix.mul_assoc (U α).val, Matrix.trace_mul_comm (U α).val]
        simp only [Matrix.mul_assoc]
    _ = (colourProj col κ * (powOp G *
          ((U γ)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val)).trace := by
        rw [hP, ← Matrix.mul_assoc (powOp G), hcomm]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U α).val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mul]

end Rep

section Stab

variable {m : ℕ}

omit [DecidableEq W] in
/-- In a state with a diagonal entry that is not zero, for the operator of a braid on the first
factors followed by a matrix on the two last factors that exchanges the colours and by a matrix
on every factor that preserves them, the two last slots have the same colour. -/
theorem col_last_eq_of_powOp_mul_pair_mul_extend_ne_zero {G : Matrix ι ι K}
    (hGcol : ∀ a b, G a b ≠ 0 → col a = col b) {X : Matrix (ι × ι) (ι × ι) K}
    (hXcol : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (l : Fin m)
    (Y : Matrix (Fin m → ι) (Fin m → ι) K) (f : Fin (m + 1) → ι)
    (h : (powOp G * (pair l.castSucc (Fin.last m) X * extend Y) :
      Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) f f ≠ 0) :
    col (f (Fin.last m)) = col (f l.castSucc) := by
  rw [Matrix.mul_apply] at h
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : ∏ y, G (f y) (g y) ≠ 0 := left_ne_zero_of_mul hg
  have h2 := right_ne_zero_of_mul hg
  rw [Matrix.mul_apply] at h2
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have h3 := left_ne_zero_of_mul hk
  have h4 := right_ne_zero_of_mul hk
  rw [pair_apply] at h3
  rw [extend_apply] at h4
  split_ifs at h3 with h5
  · split_ifs at h4 with h7
    · have h6 := (hXcol _ _ h3).1
      have h8 : col (f l.castSucc) = col (g l.castSucc) :=
        hGcol _ _ (Finset.prod_ne_zero_iff.1 h1 _ (Finset.mem_univ _))
      simp only at h6
      rw [h8, h6, h7]
    · exact absurd rfl h4
  · exact absurd rfl h3

/-- **The trace of a stabilisation, with colours.** Let `X` exchange the colours and let the
partial trace over the second factor of `(1 ⊗ G) X` be the identity, where `G` preserves the
colours.  Then the trace over the states with the colours `κ` on the first slots and the colour
of the slot `l` on the last slot, of the tensor power of `G` times `X` on the slot `l` and the
last slot times an operator on the first slots, is the trace over the states with the colours
`κ` of the tensor power of `G` times that operator. -/
theorem trace_colourProj_mul_pair_mul_extend {G : Matrix ι ι K}
    (hGcol : ∀ a b, G a b ≠ 0 → col a = col b) {X : Matrix (ι × ι) (ι × ι) K}
    (hXcol : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hX : ∀ x y, ∑ u, ∑ v, G v u * X (x, u) (y, v) = (1 : Matrix ι ι K) x y) (l : Fin m)
    (κ : Fin m → W) (Y : Matrix (Fin m → ι) (Fin m → ι) K) :
    (colourProj col (Fin.snoc (α := fun _ => W) κ (κ l)) *
      (powOp G * (pair l.castSucc (Fin.last m) X * extend Y))).trace =
    (colourProj col κ * (powOp G * Y)).trace := by
  set Z := powOp G * (pair l.castSucc (Fin.last m) X * extend Y) with hZ
  -- the colour of the last slot is that of the slot `l` in every state that contributes
  have h1 : (colourProj col (Fin.snoc (α := fun _ => W) κ (κ l)) * Z).trace =
      (extend (colourProj col κ) * Z).trace := by
    rw [colourProj, colourProj, extend_diagonal]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]
    by_cases hf : Z f f = 0
    · rw [hf, mul_zero, mul_zero]
    · have hlast := col_last_eq_of_powOp_mul_pair_mul_extend_ne_zero col hGcol hXcol l Y f hf
      have hiff : col ∘ f = Fin.snoc (α := fun _ => W) κ (κ l) ↔ col ∘ Fin.init f = κ := by
        constructor
        · intro h
          funext j
          have h2 := congrFun h j.castSucc
          rw [Fin.snoc_castSucc] at h2
          exact h2
        · intro h
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · rw [Fin.snoc_last, Function.comp_apply, hlast]
            exact congrFun h l
          · rw [Fin.snoc_castSucc]
            exact congrFun h j
      by_cases h3 : col ∘ Fin.init f = κ
      · rw [if_pos h3, if_pos (hiff.2 h3)]
      · rw [if_neg h3, if_neg fun h4 => h3 (hiff.1 h4)]
  have hX' : ∀ x y, ∑ u, ∑ v, G v u * X (x, u) (y, v) = 1 * (1 : Matrix ι ι K) x y := by
    intro x y
    rw [hX, one_mul]
  rw [h1, hZ, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← extend_mul,
    trace_powOp_mul_pair_mul_extend G X 1 hX' l, one_mul, Matrix.trace_mul_comm (colourProj col κ),
    Matrix.mul_assoc]

end Stab

/-- **Markov trace with colours, linear algebra.** Let `c` be an invertible solution of the
Yang–Baxter equation that exchanges the colours of the two factors, and `G` a matrix that
preserves the colours, such that `c` commutes with `G ⊗ G` and the partial traces of `c` and of
`c⁻¹` twisted by `G` are the identity.  Then the trace of `G ^ ⊗n` times the operator of a braid
word, over the states whose colours are given on every slot, takes the same value on two words
whose braids, with the colours of their slots, are labelled Markov equivalent. -/
theorem trace_colourProj_eq_of_lMarkovEquiv (c : Matrix (ι × ι) (ι × ι) K) (G : Matrix ι ι K)
    (hc : IsUnit c.det)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
    (hcol : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hGcol : ∀ a b, G a b ≠ 0 → col a = col b) (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c)
    (hpos : ∀ x y, ∑ u, ∑ v, G v u * c (x, u) (y, v) = (1 : Matrix ι ι K) x y)
    (hneg : ∀ x y, ∑ u, ∑ v, G v u * c⁻¹ (x, u) (y, v) = (1 : Matrix ι ι K) x y)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (κ : Fin n → W) (κ' : Fin n' → W)
    (h : Braid.LMarkovEquiv
      (⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w), κ⟩ :
        (n : ℕ) × Braid.BraidGroup n × (Fin n → W))
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w'), κ'⟩) :
    (colourProj col κ * (powOp G * wordOp c w)).trace =
      (colourProj col κ' * (powOp G * wordOp c w')).trace := by
  have key := Braid.LMarkovEquiv.eq_of_invariant
    (fun m γ lab => (colourProj col lab * (powOp G *
      ((braidUnit c hc hybe m γ)⁻¹ : (Matrix (Fin m → ι) (Fin m → ι) K)ˣ).val)).trace)
    ?_ ?_ ?_ h
  · simp only [val_inv_braidUnit_mk] at key
    exact key
  · intro m α γ lab
    exact trace_colourProj_mul_braidUnit_conj col c hc hybe hcol hG α γ lab
  · intro m γ lab
    have hσ : ((braidUnit c hc hybe (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m)))⁻¹ :
        (Matrix (Fin (m + 2) → ι) (Fin (m + 2) → ι) K)ˣ).val =
        pair (Fin.last m).castSucc (Fin.last (m + 1)) c := by
      rw [braidUnit, Braid.BraidGroup.lift_σ]
      change siteOp _ c = _
      rw [siteOp_eq_pair]
      rfl
    rw [val_inv_braidUnit_stab, hσ]
    exact trace_colourProj_mul_pair_mul_extend col hGcol hcol hpos (Fin.last m) lab _
  · intro m γ lab
    have hσ : ((braidUnit c hc hybe (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹)⁻¹ :
        (Matrix (Fin (m + 2) → ι) (Fin (m + 2) → ι) K)ˣ).val =
        pair (Fin.last m).castSucc (Fin.last (m + 1)) c⁻¹ := by
      rw [map_inv, inv_inv, braidUnit, Braid.BraidGroup.lift_σ]
      change siteOp _ c⁻¹ = _
      rw [siteOp_eq_pair]
      rfl
    rw [val_inv_braidUnit_stab, hσ]
    exact trace_colourProj_mul_pair_mul_extend col hGcol (col_eq_of_inv_ne_zero col hcol) hneg
      (Fin.last m) lab _

end QuantumInvariant
