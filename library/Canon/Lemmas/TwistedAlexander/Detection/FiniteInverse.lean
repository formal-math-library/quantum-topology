/-
Finiteness of inverses of matrices over a group ring inside a filtered division ring.
-/
import Canon.Lemmas.TwistedAlexander.Detection.MonomialBlock
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Matrix.Mul

/-!
# Solutions with finite support

Let a group ring over the rationals lie in a division ring, and let a height function on the
group extend to a filtration of the division ring in which the elements at hand are limits of
group-ring elements.  Consider a linear system over the group ring with stages: for every finite
set a normal subgroup of finite index that separates it, and block matrices over the group ring of
an abelian quotient of that subgroup on which the height is defined.

* If the stages make the columns independent, so are they over the division ring.
* If the stages solve `J * W = P`, then `u ᵥ* P` has finite support for every row `u` over the
  division ring with `u ᵥ* J` in the group ring that is a limit for the height and for its
  negative: the two limits agree on every slab of fixed height, as both push down to the solution
  at a stage that separates the slab.

## Main results

* `TwistedAlexanderB.Detection.eq_zero_of_forall_sum_eq_zero`: independence of the columns.
* `TwistedAlexanderB.Detection.exists_eq_of_vecMul_eq`: a solution has finite support.
-/

noncomputable section

open MonoidAlgebra Matrix

namespace TwistedAlexanderB.Detection

variable {G : Type*} [Group G] {D : Type*} [DivisionRing D]
variable (ι : MonoidAlgebra ℚ G →+* D)

/-- A separated filtration of `D` that measures the height `φ` on the group ring up to constants. -/
structure IsHeightFiltration (φ : G → ℝ) (F : ℝ → AddSubgroup D) : Prop where
  antitone : Antitone F
  mul_mem : ∀ a, ∃ C, ∀ r, ∀ d ∈ F r, d * ι a ∈ F (r - C)
  le_of_mem : ∃ C, ∀ a r, ι a ∈ F r → ∀ g ∈ a.coeff.support, r - C ≤ φ g
  mem_of_support : ∀ a r, (∀ g ∈ a.coeff.support, ∃ b, ι b ∈ F r ∧ g ∈ b.coeff.support) → ι a ∈ F r
  separated : ∀ d, (∀ r, d ∈ F r) → d = 0

/-- Some normal subgroup of finite index inside `K₀` separates `S` and satisfies `P`, together
with an abelian quotient carrying the height and representatives of the cosets. -/
def HasStage (φ : G → ℝ) (K₀ : Subgroup G) (S : Finset G)
    (P : ∀ (K : Subgroup G) [K.Normal] [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] (H : Type)
      [CommGroup H] (_ : K →* H) (s : G ⧸ K → G), (∀ a, (s a : G ⧸ K) = a) → Prop) : Prop :=
  ∃ (K : Subgroup G) (_ : K.Normal) (_ : Fintype (G ⧸ K)) (_ : DecidableEq (G ⧸ K))
    (H : Type) (_ : CommGroup H) (f : K →* H) (ψ : H → ℝ) (s : G ⧸ K → G)
    (hs : ∀ a, (s a : G ⧸ K) = a),
    K ≤ K₀ ∧ s 1 = 1 ∧ (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ (∀ (k : K) g, φ (k * g) = ψ (f k) + φ g) ∧
      (∀ g ∈ S, ∀ g' ∈ S, (g : G ⧸ K) = g' → g = g') ∧ P K H f s hs

variable {l m n : Type*}

section Stage

variable {K : Subgroup G} [K.Normal] [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] {H : Type*}
  [CommGroup H] {f : K →* H} {s : G ⧸ K → G} {hs : ∀ a, (s a : G ⧸ K) = a}
  {φ : G → ℝ} {ψ : H → ℝ}

omit [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] in
/-- An element has the height of its image at a stage. -/
theorem height_eq (h1 : s 1 = 1) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g) (g : G) :
    φ g = ψ (f (shiftElt s hs 1 g)) + φ (s (g : G ⧸ K)) := by
  conv_lhs => rw [← coe_shiftElt_one_mul s hs h1 g]
  exact hφ _ _

/-- A term of the first row comes from a term with the same height. -/
theorem exists_of_coeff_firstRow_ne_zero (h1 : s 1 = 1)
    (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g) (u : n → MonoidAlgebra ℚ G) {i : n}
    {b : G ⧸ K} {h : H} (hne : (firstRow f s hs ℚ u (i, b)).coeff h ≠ 0) :
    ∃ g ∈ (u i).coeff.support, φ g = ψ h + φ (s b) := by
  classical
  rw [firstRow, coeff_blockRep] at hne
  obtain ⟨g, hg, hg'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp, one_mul] at hg'
  exact ⟨g, hg, by rw [height_eq (hs := hs) h1 hφ g, hg'.1.2, hg'.1.1]⟩

/-- A vector whose terms lie above `r` gives nothing in a fixed degree once `r` is large. -/
theorem exists_vecMul_coeff_eq_zero [Fintype n] (h1 : s 1 = 1)
    (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)
    (W : Matrix (n × (G ⧸ K)) l (MonoidAlgebra ℚ H)) (p : l) (h : H) :
    ∃ R, ∀ e : n → MonoidAlgebra ℚ G, ∀ r, R < r → (∀ j, ∀ g ∈ (e j).coeff.support, r ≤ φ g) →
      ((firstRow f s hs ℚ e ᵥ* W) p).coeff h = 0 := by
  classical
  let bd : n × (G ⧸ K) → ℝ := fun q => |φ (s q.2)| + ∑ h₂ ∈ (W q p).coeff.support, |ψ h₂|
  refine ⟨|ψ h| + ∑ q, bd q, fun e r hr he => ?_⟩
  rw [Matrix.vecMul, dotProduct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_contra hne
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ :=
    Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne))
  obtain ⟨g, hg, hgh⟩ := exists_of_coeff_firstRow_ne_zero (i := q.1) (b := q.2) h1 hφ e
    (Finsupp.mem_support_iff.1 hh₁)
  have h3 := he _ g hg
  have h4 : bd q ≤ ∑ q, bd q :=
    Finset.single_le_sum (f := bd) (fun i _ => add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.mem_univ q)
  have h5 : |ψ h₂| ≤ ∑ h₂ ∈ (W q p).coeff.support, |ψ h₂| :=
    Finset.single_le_sum (f := fun h₂ => |ψ h₂|) (fun _ _ => abs_nonneg _) hh₂
  have h6 := le_abs_self (φ (s q.2))
  have h7 := le_abs_self (ψ (h₁ * h₂))
  have h8 := neg_abs_le (ψ h₂)
  have := hadd h₁ h₂
  simp only [bd] at h4 hr
  linarith

/-- The same for multiplying a column of first-row entries from the left. -/
theorem exists_mulVec_coeff_eq_zero [Fintype m] (h1 : s 1 = 1)
    (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)
    (L : Matrix l m (MonoidAlgebra ℚ H)) (p : l) (b₀ : G ⧸ K) (h : H) :
    ∃ R, ∀ e : m → MonoidAlgebra ℚ G, ∀ r, R < r → (∀ j, ∀ g ∈ (e j).coeff.support, r ≤ φ g) →
      ((L *ᵥ fun q => firstRow f s hs ℚ e (q, b₀)) p).coeff h = 0 := by
  classical
  let bd : m → ℝ := fun q => |φ (s b₀)| + ∑ h₁ ∈ (L p q).coeff.support, |ψ h₁|
  refine ⟨|ψ h| + ∑ q, bd q, fun e r hr he => ?_⟩
  rw [Matrix.mulVec, dotProduct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_contra hne
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ :=
    Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 hne))
  obtain ⟨g, hg, hgh⟩ := exists_of_coeff_firstRow_ne_zero (i := q) (b := b₀) h1 hφ e
    (Finsupp.mem_support_iff.1 hh₂)
  have h3 := he _ g hg
  have h4 : bd q ≤ ∑ q, bd q :=
    Finset.single_le_sum (f := bd) (fun i _ => add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Finset.mem_univ q)
  have h5 : |ψ h₁| ≤ ∑ h₁ ∈ (L p q).coeff.support, |ψ h₁| :=
    Finset.single_le_sum (f := fun h₁ => |ψ h₁|) (fun _ _ => abs_nonneg _) hh₁
  have h6 := le_abs_self (φ (s b₀))
  have h7 := le_abs_self (ψ (h₁ * h₂))
  have h8 := neg_abs_le (ψ h₁)
  have := hadd h₁ h₂
  simp only [bd] at h4 hr
  linarith

variable {ι} {F : ℝ → AddSubgroup D} (hF : IsHeightFiltration ι φ F)

include hF in
/-- At a stage, the approximants of a solution tend to the solution of the stage. -/
theorem exists_coeff_firstRow_eq [Fintype m] [Fintype n] (h1 : s 1 = 1)
    (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)
    {J : Matrix m n (MonoidAlgebra ℚ G)} {P : Matrix m l (MonoidAlgebra ℚ G)}
    {W : Matrix (n × (G ⧸ K)) (l × (G ⧸ K)) (MonoidAlgebra ℚ H)}
    (hW : blockMat f s hs ℚ J * W = blockMat f s hs ℚ P) {u : m → D}
    {b : n → MonoidAlgebra ℚ G} (hu : ∀ j, ∑ i, u i * ι (J i j) = ι (b j))
    {a : ℝ → m → MonoidAlgebra ℚ G} (ha : ∀ r i, u i - ι (a r i) ∈ F r) (p : l × (G ⧸ K)) (h : H) :
    ∃ R, ∀ r, R < r → (firstRow f s hs ℚ (a r ᵥ* P) p).coeff h =
      ((firstRow f s hs ℚ b ᵥ* W) p).coeff h := by
  classical
  obtain ⟨R, hR⟩ := exists_vecMul_coeff_eq_zero (hs := hs) h1 hadd hφ W p h
  choose C hC using hF.mul_mem
  obtain ⟨C', hC'⟩ := hF.le_of_mem
  let B : ℝ := ∑ i, ∑ j, |C (J i j)|
  refine ⟨R + B + C', fun r hr => ?_⟩
  let e : n → MonoidAlgebra ℚ G := a r ᵥ* J - b
  have hmem : ∀ j, ι (e j) ∈ F (r - B) := fun j => by
    have he : ι (e j) = -∑ i, (u i - ι (a r i)) * ι (J i j) := by
      simp [e, Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, hu]
    rw [he]
    refine neg_mem (sum_mem fun i _ => hF.antitone ?_ (hC (J i j) r _ (ha r i)))
    have h1 := Finset.single_le_sum (f := fun j => |C (J i j)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j, |C (J i j)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (C (J i j))
    simp only [B] at *
    linarith
  have hz := hR e (r - B - C') (by linarith) fun j g hg => hC' _ _ (hmem j) g hg
  have key : firstRow f s hs ℚ (a r ᵥ* P) =
      firstRow f s hs ℚ b ᵥ* W + firstRow f s hs ℚ e ᵥ* W := by
    rw [← Matrix.add_vecMul, ← firstRow_add]
    simp only [e, add_sub_cancel]
    rw [firstRow_vecMul, firstRow_vecMul, Matrix.vecMul_vecMul, hW]
  rw [key, Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, hz, add_zero]

include hF in
/-- At a stage with independent columns, the approximants of a vector killed by the rows tend to
zero. -/
theorem exists_coeff_column_eq_zero [Fintype m] [Fintype n] [DecidableEq n] (h1 : s 1 = 1)
    (hadd : ∀ a b, ψ (a * b) = ψ a + ψ b) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)
    (hleft : ∀ k : K, ∃ C, ∀ r, ∀ d ∈ F r, ι (single (k : G) 1) * d ∈ F (r - C))
    {J : Matrix m n (MonoidAlgebra ℚ G)} {L : Matrix (n × (G ⧸ K)) (m × (G ⧸ K)) (MonoidAlgebra ℚ H)}
    (hL : L * blockMat f s hs ℚ J = 1) {v : n → D} (hv : ∀ i, ∑ j, ι (J i j) * v j = 0)
    {a : ℝ → G → n → MonoidAlgebra ℚ G}
    (ha : ∀ r g j, ι (single g 1) * v j - ι (a r g j) ∈ F r) (j : n) (b₀ : G ⧸ K) (h : H) :
    ∃ R, ∀ r, R < r → (blockRep f s hs ℚ (a r 1 j) 1 b₀).coeff h = 0 := by
  classical
  obtain ⟨R, hR⟩ := exists_mulVec_coeff_eq_zero (hs := hs) h1 hadd hφ L (j, 1) b₀ h
  choose C hC using hF.mul_mem
  choose C₁ hC₁ using hleft
  obtain ⟨C', hC'⟩ := hF.le_of_mem
  let Q : m × (G ⧸ K) → n → G → ℝ := fun p j g =>
    |C₁ (shiftElt s hs p.2 g)| + |C (single 1 ((J p.1 j).coeff g))|
  let B : ℝ := ∑ p, ∑ j, ∑ g ∈ (J p.1 j).coeff.support, Q p j g
  refine ⟨R + B + C', fun r hr => ?_⟩
  let e : m × (G ⧸ K) → MonoidAlgebra ℚ G := fun p => ∑ j, ∑ g ∈ (J p.1 j).coeff.support,
    single (shiftElt s hs p.2 g : G) ((J p.1 j).coeff g) * a r (s (p.2 * (g : G ⧸ K))) j
  have hsplit : ∀ (x : G) (q : ℚ) (y : D), ι (single x q) * y =
      ι (single x 1) * y * ι (single 1 q) := fun x q y => by
    have hc : ∀ z : D, Commute (ι (single 1 q)) z := fun z => by
      rw [show ι (single (1 : G) q) = (q : D) from
        eq_ratCast (ι.comp MonoidAlgebra.singleOneRingHom) q]
      exact Rat.cast_commute q z
    rw [← (hc (ι (single x 1) * y)).eq, ← mul_assoc, ← map_mul, single_mul_single, one_mul,
      mul_one]
  have hmem : ∀ p, ι (e p) ∈ F (r - B) := fun p => by
    have he : ι (e p) = -∑ j, ∑ g ∈ (J p.1 j).coeff.support,
        ι (single (shiftElt s hs p.2 g : G) 1) *
          (ι (single (s (p.2 * (g : G ⧸ K))) 1) * v j - ι (a r (s (p.2 * (g : G ⧸ K))) j)) *
            ι (single 1 ((J p.1 j).coeff g)) := by
      have h0 : ∑ j, ∑ g ∈ (J p.1 j).coeff.support, ι (single (s p.2 * g) ((J p.1 j).coeff g)) * v j
          = ι (single (s p.2) 1) * ∑ j, ι (J p.1 j) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
        congr 2
        conv_rhs => rw [← sum_coeff_single (J p.1 j), Finsupp.sum, Finset.mul_sum]
        simp [single_mul_single]
      rw [hv, mul_zero] at h0
      have hk : ∀ g, (shiftElt s hs p.2 g : G) * s (p.2 * (g : G ⧸ K)) = s p.2 * g := fun g => by
        simp [shiftElt]
      have hterm : ∀ j g, ι (single (shiftElt s hs p.2 g : G) ((J p.1 j).coeff g) *
          a r (s (p.2 * (g : G ⧸ K))) j) = ι (single (s p.2 * g) ((J p.1 j).coeff g)) * v j -
            ι (single (shiftElt s hs p.2 g : G) 1) *
              (ι (single (s (p.2 * (g : G ⧸ K))) 1) * v j - ι (a r (s (p.2 * (g : G ⧸ K))) j)) *
                ι (single 1 ((J p.1 j).coeff g)) := fun j g => by
        rw [mul_sub, sub_mul, ← mul_assoc (ι (single (shiftElt s hs p.2 g : G) 1)), ← map_mul,
          single_mul_single, one_mul, hk, ← hsplit, ← hsplit, map_mul, sub_sub_cancel]
      simp only [e, map_sum, hterm, Finset.sum_sub_distrib, h0, zero_sub]
    rw [he]
    refine neg_mem (sum_mem fun j _ => sum_mem fun g hg => hF.antitone ?_
      (hC _ _ _ (hC₁ (shiftElt s hs p.2 g) r _ (ha r _ j))))
    have e1 : Q p j g ≤ ∑ g ∈ (J p.1 j).coeff.support, Q p j g :=
      Finset.single_le_sum (f := fun g => Q p j g)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hg
    have e2 := Finset.single_le_sum (f := fun j => ∑ g ∈ (J p.1 j).coeff.support, Q p j g)
      (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ j)
    have e3 := Finset.single_le_sum (f := fun p => ∑ j, ∑ g ∈ (J p.1 j).coeff.support, Q p j g)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ p)
    have h3 := le_abs_self (C₁ (shiftElt s hs p.2 g))
    have h4 := le_abs_self (C (single 1 ((J p.1 j).coeff g)))
    simp only [B, Q] at *
    linarith
  have hz := hR e (r - B - C') (by linarith) fun p g hg => hC' _ _ (hmem p) g hg
  let c : n × (G ⧸ K) → MonoidAlgebra ℚ H := fun q => blockRep f s hs ℚ (a r (s q.2) q.1) 1 b₀
  have key : (fun p => firstRow f s hs ℚ e (p, b₀)) = blockMat f s hs ℚ J *ᵥ c := by
    funext p
    simp only [firstRow, e, map_sum, map_mul, Matrix.sum_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, blockMat_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs =>
      enter [2, t, 1]
      rw [← sum_coeff_single (J p.1 j), Finsupp.sum, map_sum, Matrix.sum_apply]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h1' : ((shiftElt s hs p.2 g : G) : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff _).2 (Subtype.prop _)
    have h2' : shiftElt s hs 1 (shiftElt s hs p.2 g : G) = shiftElt s hs p.2 g :=
      Subtype.ext <| by
        show s 1 * (shiftElt s hs p.2 g : G) * (s (1 * ((shiftElt s hs p.2 g : G) : G ⧸ K)))⁻¹ = _
        rw [h1', one_mul (1 : G ⧸ K), h1, inv_one, mul_one, one_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single (1 : G ⧸ K), Finset.sum_eq_single (p.2 * (g : G ⧸ K))]
    · simp [c, blockRep, monomialRep_apply, h1', h2']
    · intro t _ ht
      simp [blockRep, monomialRep_apply, Ne.symm ht]
    · simp
    · intro t _ ht
      simp [blockRep, monomialRep_apply, h1', Ne.symm ht]
    · simp
  rw [key, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at hz
  simpa [c, h1] using hz

/-- On a set that the stage separates, the first row is the vector itself. -/
theorem coeff_firstRow_of_separated (h1 : s 1 = 1) (hφ : ∀ (k : K) g, φ (k * g) = ψ (f k) + φ g)
    (u : n → MonoidAlgebra ℚ G) {i : n} {g₀ : G}
    (hsep : ∀ g ∈ (u i).coeff.support, φ g = φ g₀ → (g : G ⧸ K) = g₀ → g = g₀) :
    (firstRow f s hs ℚ u (i, (g₀ : G ⧸ K))).coeff (f (shiftElt s hs 1 g₀)) =
      (u i).coeff g₀ := by
  classical
  rw [firstRow, coeff_blockRep, Finset.sum_eq_single g₀]
  · simp
  · intro g hg hne
    refine if_neg fun ⟨hb, hh⟩ => hne ?_
    rw [one_mul] at hb
    refine hsep g hg ?_ hb
    rw [height_eq (hs := hs) h1 hφ g, height_eq (hs := hs) h1 hφ g₀, hh, hb]
  · intro hg
    simp [Finsupp.notMem_support_iff.1 hg]

end Stage

variable {ι}

/-- The coefficients of a limit: each is eventually constant, and their heights are bounded
below. -/
theorem exists_limit_coeff [Fintype n] {φ : G → ℝ} {F : ℝ → AddSubgroup D} (hF : IsHeightFiltration ι φ F)
    {u : n → D} {a : ℝ → n → MonoidAlgebra ℚ G} (ha : ∀ r i, u i - ι (a r i) ∈ F r) :
    ∃ (c : n → G → ℚ) (C L : ℝ), (∀ r i g, φ g < r - C → (a r i).coeff g = c i g) ∧
      ∀ i g, c i g ≠ 0 → L ≤ φ g := by
  classical
  obtain ⟨C, hC⟩ := hF.le_of_mem
  have key : ∀ r r' i g, φ g < r - C → φ g < r' - C →
      (a r i).coeff g = (a r' i).coeff g := by
    intro r r' i g h h'
    by_contra hne
    have hm : ι (a r i - a r' i) ∈ F (min r r') := by
      rw [map_sub, show ι (a r i) - ι (a r' i) = (u i - ι (a r' i)) - (u i - ι (a r i)) by abel]
      exact sub_mem (hF.antitone (min_le_right _ _) (ha r' i))
        (hF.antitone (min_le_left _ _) (ha r i))
    have h'' := hC _ _ hm g (Finsupp.mem_support_iff.2 (by simpa [sub_eq_zero] using hne))
    rcases min_choice r r' with e | e <;> rw [e] at h'' <;> linarith
  refine ⟨fun i g => (a (φ g + C + 1) i).coeff g, C,
    -|C| - ∑ i, ∑ g ∈ (a 0 i).coeff.support, |φ g|,
    fun r i g h => key _ _ _ _ h (by linarith), fun i g hg => ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hsum : 0 ≤ ∑ i, ∑ g ∈ (a 0 i).coeff.support, |φ g| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC0 := le_abs_self C
  have hmem : g ∈ (a 0 i).coeff.support := Finsupp.mem_support_iff.2 (by
    rw [key 0 (φ g + C + 1) i g (by linarith) (by linarith)]; exact hg)
  have h1 := Finset.single_le_sum (f := fun g => |φ g|) (fun _ _ => abs_nonneg _) hmem
  have h2 := Finset.single_le_sum (f := fun i => ∑ g ∈ (a 0 i).coeff.support, |φ g|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := neg_abs_le (φ g)
  have h4 := abs_nonneg C
  linarith

/-- **Independence of the columns.** A vector over the division ring killed by rows that at every
stage make the columns independent is zero, when its translates are limits of the group ring. -/
theorem eq_zero_of_forall_sum_eq_zero [Fintype n] [DecidableEq n] {φ : G → ℝ}
    {F : ℝ → AddSubgroup D} (hF : IsHeightFiltration ι φ F) (K₀ : Subgroup G)
    (hleft : ∀ k ∈ K₀, ∃ C, ∀ r, ∀ d ∈ F r, ι (single k 1) * d ∈ F (r - C))
    {κ : Type*} (rows : Matrix κ n (MonoidAlgebra ℚ G))
    (hstage : ∀ S, HasStage φ K₀ S fun K _ _ _ H _ f s hs =>
      ∃ (t : Finset κ) (L : Matrix (n × (G ⧸ K)) (↥t × (G ⧸ K)) (MonoidAlgebra ℚ H)),
        L * blockMat f s hs ℚ (rows.submatrix ((↑) : t → κ) id) = 1)
    {v : n → D} (hv : ∀ i, ∑ j, ι (rows i j) * v j = 0)
    (ha : ∀ r g j, ∃ a, ι (single g 1) * v j - ι a ∈ F r) : v = 0 := by
  classical
  choose a ha using ha
  have h1v : ∀ x : D, ι (single (1 : G) 1) * x = x := fun x => by
    rw [← MonoidAlgebra.one_def, map_one, one_mul]
  have ha1 : ∀ r i, v i - ι (a r 1 i) ∈ F r := fun r i => by simpa [h1v] using ha r 1 i
  obtain ⟨c, C, L, hc, -⟩ := exists_limit_coeff hF ha1
  have hzero : ∀ i g, c i g = 0 := by
    intro i g₀
    obtain ⟨K, _, _, _, H, _, f, ψ, s, hs, hK, h1, hadd, hφ, hsep, t, L', hL'⟩ :=
      hstage (insert g₀ (a (φ g₀ + C + 1) 1 i).coeff.support)
    obtain ⟨R, hR⟩ := exists_coeff_column_eq_zero hF h1 hadd hφ
      (fun k => hleft k (hK k.2)) hL' (fun ρ => hv ρ.1) ha i (g₀ : G ⧸ K)
      (f (shiftElt s hs 1 g₀))
    let r := max (R + 1) (φ g₀ + C + 1)
    have hr : φ g₀ + C + 1 ≤ r := le_max_right _ _
    have e := hR r (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have e' := coeff_firstRow_of_separated (hs := hs) h1 hφ (fun i => a r 1 i) (i := i) (g₀ := g₀)
      fun g hg hgt hgK => by
        refine hsep g (Finset.mem_insert_of_mem ?_) g₀ (Finset.mem_insert_self _ _) hgK
        rw [Finsupp.mem_support_iff, hc _ i g (by linarith)] at hg ⊢
        exact hg
    rw [← hc r i g₀ (by linarith)]
    exact e'.symm.trans e
  funext i
  refine hF.separated _ fun r => ?_
  have h2 : ι (a r 1 i) ∈ F r := hF.mem_of_support _ _ fun g hg => by
    let r' := max r (φ g + C + 1)
    refine ⟨a r 1 i - a r' 1 i, ?_, ?_⟩
    · rw [map_sub, show ι (a r 1 i) - ι (a r' 1 i) =
        (v i - ι (a r' 1 i)) - (v i - ι (a r 1 i)) by abel]
      exact sub_mem (hF.antitone (le_max_left _ _) (ha1 r' i)) (ha1 r i)
    · rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at *
      rwa [hc r' i g (by have := le_max_right r (φ g + C + 1); linarith), hzero, sub_zero]
  rw [show v i = (v i - ι (a r 1 i)) + ι (a r 1 i) by abel]
  exact add_mem (ha1 r i) h2

/-- **Finiteness.** For a row `u` over the division ring with `u ᵥ* J` in the group ring, the
product `u ᵥ* P` lies in the group ring, when `u` is a limit of group-ring elements for a height
and for its negative and every finite set is separated by a stage that solves `J * W = P`. -/
theorem exists_eq_of_vecMul_eq [Fintype l] [Fintype m] [Fintype n] {φ : G → ℝ}
    {F F' : ℝ → AddSubgroup D} (hF : IsHeightFiltration ι φ F) (hF' : IsHeightFiltration ι (-φ) F')
    {K₀ : Subgroup G} {J : Matrix m n (MonoidAlgebra ℚ G)} {P : Matrix m l (MonoidAlgebra ℚ G)}
    (hstage : ∀ S, HasStage φ K₀ S fun K _ _ _ H _ f s hs =>
      ∃ W : Matrix (n × (G ⧸ K)) (l × (G ⧸ K)) (MonoidAlgebra ℚ H),
        blockMat f s hs ℚ J * W = blockMat f s hs ℚ P)
    {u : m → D} {b : n → MonoidAlgebra ℚ G} (hu : ∀ j, ∑ i, u i * ι (J i j) = ι (b j))
    (ha : ∀ r i, ∃ a, u i - ι a ∈ F r) (ha' : ∀ r i, ∃ a, u i - ι a ∈ F' r) :
    ∃ c : l → MonoidAlgebra ℚ G, ∀ i, ∑ k, u k * ι (P k i) = ι (c i) := by
  classical
  choose a₀ ha₀ using ha
  choose a₀' ha₀' using ha'
  have hP : ∀ {φ : G → ℝ} {F : ℝ → AddSubgroup D}, IsHeightFiltration ι φ F →
      ∀ a : ℝ → m → MonoidAlgebra ℚ G, (∀ r i, u i - ι (a r i) ∈ F r) →
      ∃ B, ∀ r i, ∑ k, u k * ι (P k i) - ι ((a (r + B) ᵥ* P) i) ∈ F r := by
    intro φ F hF a ha
    choose C hC using hF.mul_mem
    refine ⟨∑ k, ∑ i, |C (P k i)|, fun r i => ?_⟩
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    refine sum_mem fun k _ => hF.antitone ?_ (hC _ _ _ (ha _ k))
    have h1 := Finset.single_le_sum (f := fun i => |C (P k i)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (f := fun k => ∑ i, |C (P k i)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 := le_abs_self (C (P k i))
    linarith
  obtain ⟨B, ha⟩ := hP hF a₀ ha₀
  obtain ⟨B', ha'⟩ := hP hF' a₀' ha₀'
  obtain ⟨a, haP⟩ : ∃ a : ℝ → l → MonoidAlgebra ℚ G, ∀ r, a r = a₀ (r + B) ᵥ* P := ⟨_, fun _ => rfl⟩
  obtain ⟨a', haP'⟩ : ∃ a : ℝ → l → MonoidAlgebra ℚ G, ∀ r, a r = a₀' (r + B') ᵥ* P := ⟨_, fun _ => rfl⟩
  simp only [← haP] at ha
  simp only [← haP'] at ha'
  obtain ⟨c, C, L, hc, hL⟩ := exists_limit_coeff hF ha
  obtain ⟨c', C', L', hc', hL'⟩ := exists_limit_coeff hF' ha'
  have heq : ∀ i g, c i g = c' i g := by
    intro i g₀
    obtain ⟨K, _, _, _, H, _, f, ψ, s, hs, -, h1, hadd, hφ, hsep, W, hW⟩ :=
      hstage (insert g₀ ((a (φ g₀ + C + 1) i).coeff.support ∪
        (a' (-φ g₀ + C' + 1) i).coeff.support))
    have hadd' : ∀ x y, (-ψ) (x * y) = (-ψ) x + (-ψ) y := fun x y => by
      simp only [Pi.neg_apply, hadd]; ring
    have hφ' : ∀ (k : K) g, (-φ) (k * g) = (-ψ) (f k) + (-φ) g := fun k g => by
      simp only [Pi.neg_apply, hφ]; ring
    obtain ⟨R, hR⟩ := exists_coeff_firstRow_eq hF h1 hadd hφ hW hu ha₀ (i, (g₀ : G ⧸ K))
      (f (shiftElt s hs 1 g₀))
    obtain ⟨R', hR'⟩ := exists_coeff_firstRow_eq hF' h1 hadd' hφ' hW hu ha₀' (i, (g₀ : G ⧸ K))
      (f (shiftElt s hs 1 g₀))
    let r := max (R - B + 1) (φ g₀ + C + 1)
    let r' := max (R' - B' + 1) (-φ g₀ + C' + 1)
    have hr : φ g₀ + C + 1 ≤ r := le_max_right _ _
    have hr' : -φ g₀ + C' + 1 ≤ r' := le_max_right _ _
    have e := (hR (r + B) (by linarith [le_max_left (R - B + 1) (φ g₀ + C + 1)])).trans
      (hR' (r' + B') (by linarith [le_max_left (R' - B' + 1) (-φ g₀ + C' + 1)])).symm
    rw [← haP, ← haP', coeff_firstRow_of_separated h1 hφ, coeff_firstRow_of_separated h1 hφ',
      hc r i g₀ (by linarith), hc' r' i g₀ (by simp only [Pi.neg_apply]; linarith)] at e
    · exact e
    · intro g hg hgt hgK
      simp only [Pi.neg_apply, neg_inj] at hgt
      refine hsep g (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)) g₀
        (Finset.mem_insert_self _ _) hgK
      rw [Finsupp.mem_support_iff, hc' _ i g (by simp only [Pi.neg_apply, hgt]; linarith)] at hg ⊢
      exact hg
    · intro g hg hgt hgK
      refine hsep g (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)) g₀
        (Finset.mem_insert_self _ _) hgK
      rw [Finsupp.mem_support_iff, hc _ i g (by linarith)] at hg ⊢
      exact hg
  have hfin : ∀ i, {g | c i g ≠ 0}.Finite := fun i => by
    refine (a (-L' + C + 1) i).coeff.support.finite_toSet.subset fun g hg => ?_
    have := hL' i g (heq i g ▸ hg)
    simp only [Pi.neg_apply] at this
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hc _ i g (by linarith)]
    exact hg
  refine ⟨fun i => MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (c i) (hfin i)),
    fun i => sub_eq_zero.1 (hF.separated _ fun r => ?_)⟩
  set x := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (c i) (hfin i))
  have h2 : ι (a r i - x) ∈ F r := hF.mem_of_support _ _ fun g hg => by
    let r' := max r (φ g + C + 1)
    refine ⟨a r i - a r' i, ?_, ?_⟩
    · rw [map_sub, show ι (a r i) - ι (a r' i) = (∑ k, u k * ι (P k i) - ι (a r' i)) -
        (∑ k, u k * ι (P k i) - ι (a r i)) by abel]
      exact sub_mem (hF.antitone (le_max_left _ _) (ha r' i)) (ha r i)
    · rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hg ⊢
      rwa [hc r' i g (by have := le_max_right r (φ g + C + 1); linarith)]
  rw [show ∑ k, u k * ι (P k i) - ι x = (∑ k, u k * ι (P k i) - ι (a r i)) + ι (a r i - x) by
    rw [map_sub]; abel]
  exact add_mem (ha r i) h2

end TwistedAlexanderB.Detection
