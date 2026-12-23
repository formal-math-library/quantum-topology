/-
The laws of signed counts for chains.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Laws

/-!
# Complexes and products of signed counts

Lawful signs of discs and triangles make the points of closed sets complexes: differentials square
to zero, products obey the Leibniz rule, and they are associative up to a homotopy and one sign.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsLawful.differential_differential`: complexes.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.differential_product`: the Leibniz rule.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.exists_homotopy`: associativity.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.exists_add_smul_mem_range`: products of cycles.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.FloerNaturality (IsDiscSetting IsProductSetting)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.SignRule

variable {N : ℕ} {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k}
  {i j l o : Fin N}

/-- Discs stay in closed sets. -/
theorem mem_iff_of_discs_ne_zero {hij : i ≠ j} {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) {P : D.PathOn} {x y : D.Generator i j}
    (h : σ.discs m P x y ≠ 0) : x ∈ S ↔ y ∈ S := by
  refine hS x y ?_
  by_contra he
  rw [not_nonempty_iff] at he
  exact h (finsum_eq_zero_of_forall_eq_zero fun t => he.elim t.1.1.1)

/-- Triangles have classes. -/
theorem nonempty_triClass_of_triangles_ne_zero {K : D.FamilyOn} {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (h : σ.triangles m K x y v ≠ 0) :
    Nonempty (D.TriClass x y v) := by
  by_contra he
  rw [not_nonempty_iff] at he
  exact h (finsum_eq_zero_of_forall_eq_zero fun t => he.elim t.1.1)

/-- A sum over a set that contains the support. -/
theorem finsum_coe_eq {G : Type*} {S : Set G} {f : G → ℤ} (h : ∀ y, f y ≠ 0 → y ∈ S) :
    ∑ᶠ y : S, f y = ∑ᶠ y, f y := by
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def, indicator_eq_self.2 h]

/-- The sign of a sum of parities. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  revert a b
  decide

/-- The sign change of a point. -/
theorem involution_single {S : Set (D.Generator i j)} (x : S) (r : ℤ) :
    σ.involution S (Finsupp.single x r) =
      Finsupp.single x (r * (-1) ^ (σ.parity _ _ x.1).val) := by
  rw [involution, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The powers of the sign change. -/
theorem involution_pow_single {S : Set (D.Generator i j)} (x : S) (r : ℤ) (n : ℕ) :
    (σ.involution S ^ n) (Finsupp.single x r) =
      Finsupp.single x (r * (-1) ^ (n * σ.parity _ _ x.1).val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, involution_single, Nat.cast_succ, add_mul, one_mul,
      neg_one_pow_val_add, mul_assoc]

namespace IsLawful

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {f f₁ f₂ f₃ : Flavour}
  (hσ : σ.IsLawful m)

include hσ

/-- **The differential squares to zero.** -/
theorem differential_differential (hk : D.k = 1) {hij : i ≠ j} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) {S : Set (D.Generator i j)}
    (hS : IsDiscSetting (D.pair i j hij) f S) (s : S →₀ ℤ) :
    σ.differential m P S (σ.differential m P S s) = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  | single x r =>
    refine Finsupp.ext fun z => ?_
    rw [differential, matrixMap_apply, Finsupp.zero_apply]
    simp only [matrixMap_single_apply, mul_assoc]
    rw [← mul_finsum, finsum_coe_eq (f := fun y => σ.discs m P x y * σ.discs m P y z) fun y hy =>
      (mem_iff_of_discs_ne_zero hS.closed (left_ne_zero_of_mul hy)).1 x.2,
      hσ.square hk hP hS x.2 z.2, mul_zero]

variable {J : Fin N → Fin N → D.PathOn} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
  {S₃ : Set (D.Generator i l)}

/-- **The Leibniz rule.** -/
theorem differential_product (H : IsProductSetting D m f₁ f₂ f₃ S₁ S₂ S₃)
    (h₁ : Δ.IsRegularPath 3 i j H.ne.1 (J i j)) (h₂ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (h₃ : Δ.IsRegularPath 3 i l H.ne.2.2 (J i l)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 J i j l K) (s : S₁ →₀ ℤ) (t : S₂ →₀ ℤ) :
    σ.differential m (J i l) S₃ (σ.product m K S₁ S₂ S₃ s t) =
      σ.product m K S₁ S₂ S₃ (σ.differential m (J i j) S₁ s) t +
        σ.product m K S₁ S₂ S₃ (σ.involution S₁ s) (σ.differential m (J j l) S₂ t) := by
  have : Finite (D.Generator i j) := (D.pair i j H.ne.1).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l H.ne.2.1).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l H.ne.2.2).finite_generator
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, hs, hs']
    abel
  | single x r =>
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' =>
    simp only [map_add, ht, ht']
    abel
  | single y q =>
    refine Finsupp.ext fun v => ?_
    have h := hσ.leibniz H h₁ h₂ h₃ hK x.2 y.2 v.2
    rw [← finsum_coe_eq (S := S₁) fun x' hx' =>
        (mem_iff_of_discs_ne_zero H.fst.closed (left_ne_zero_of_mul hx')).1 x.2,
      ← finsum_coe_eq (S := S₂) fun y' hy' =>
        (mem_iff_of_discs_ne_zero H.snd.closed (left_ne_zero_of_mul hy')).1 y.2,
      ← finsum_coe_eq (S := S₃) fun v' hv' =>
        (mem_iff_of_discs_ne_zero H.top.closed (right_ne_zero_of_mul hv')).2 v.2] at h
    have e₁ : σ.product m K S₁ S₂ S₃ (σ.differential m (J i j) S₁ (.single x r)) (.single y q) v =
        r * q * ∑ᶠ x' : S₁, σ.discs m (J i j) x.1 x'.1 * σ.triangles m K x'.1 y.1 v.1 := by
      rw [product, productMap_apply, mul_finsum]
      refine finsum_congr fun x' => ?_
      rw [matrixMap_single_apply, differential, matrixMap_single_apply]
      ring
    have e₂ : σ.product m K S₁ S₂ S₃ (σ.involution S₁ (.single x r))
        (σ.differential m (J j l) S₂ (.single y q)) v = r * q * ((-1) ^ (σ.parity _ _ x.1).val *
          ∑ᶠ y' : S₂, σ.discs m (J j l) y.1 y'.1 * σ.triangles m K x.1 y'.1 v.1) := by
      rw [involution_single, product, productMap_single, LinearMap.smul_apply, Finsupp.smul_apply,
        matrixMap_apply, smul_eq_mul, mul_finsum, mul_finsum, mul_finsum]
      refine finsum_congr fun y' => ?_
      rw [differential, matrixMap_single_apply]
      ring
    have e₃ : σ.differential m (J i l) S₃ (σ.product m K S₁ S₂ S₃ (.single x r) (.single y q)) v =
        r * q * ∑ᶠ v' : S₃, σ.triangles m K x.1 y.1 v'.1 * σ.discs m (J i l) v'.1 v.1 := by
      rw [differential, matrixMap_apply, mul_finsum]
      refine finsum_congr fun v' => ?_
      rw [product, productMap_single, LinearMap.smul_apply, Finsupp.smul_apply,
        matrixMap_single_apply, smul_eq_mul]
      ring
    rw [Finsupp.add_apply, e₁, e₂, e₃, ← h, mul_add]

/-- **Associativity** up to a homotopy and one sign. -/
theorem exists_homotopy (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l)
    (hjo : j ≠ o) (hio : i ≠ o) (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 l o hlo (J l o)) (h₄ : Δ.IsRegularPath 3 i l hil (J i l))
    (h₅ : Δ.IsRegularPath 3 j o hjo (J j o)) (h₆ : Δ.IsRegularPath 3 i o hio (J i o))
    {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : Δ.IsRegularFamily 3 J i j l K₁)
    (hK₂ : Δ.IsRegularFamily 3 J i l o K₂) (hK₃ : Δ.IsRegularFamily 3 J j l o K₃)
    (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) {S₃ : Set (D.Generator l o)} {T : Set (D.Generator i l)}
    {T' : Set (D.Generator j o)} {S : Set (D.Generator i o)}
    (hS₁ : IsClassClosed (D.pair i j hij) S₁) (hS₂ : IsClassClosed (D.pair j l hjl) S₂)
    (hS₃ : IsClassClosed (D.pair l o hlo) S₃) (hS : IsClassClosed (D.pair i o hio) S)
    (hT : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, ∀ p, Nonempty (D.TriClass x y p) →
      Nonempty (D.TriClass p z v) → p ∈ T)
    (hT' : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, ∀ q, Nonempty (D.TriClass y z q) →
      Nonempty (D.TriClass x q v) → q ∈ T')
    (hanti : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, HasRectangleAntichain x y z v) :
    ∃ (μ : ℤˣ) (h : (S₁ →₀ ℤ) →ₗ[ℤ] (S₂ →₀ ℤ) →ₗ[ℤ] (S₃ →₀ ℤ) →ₗ[ℤ] (S →₀ ℤ)), ∀ s t u,
      σ.product m K₂ T S₃ S (σ.product m K₁ S₁ S₂ T s t) u +
        μ • σ.product m K₄ S₁ T' S s
          (σ.product m K₃ S₂ S₃ T' t ((σ.involution S₃ ^ D.d) u)) +
        h (σ.differential m (J i j) S₁ s) t u +
        h (σ.involution S₁ s) (σ.differential m (J j l) S₂ t) u +
        (-1) ^ D.d • h (σ.involution S₁ s) (σ.involution S₂ t) (σ.differential m (J l o) S₃ u) +
        σ.differential m (J i o) S (h s t u) = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator l o) := (D.pair l o hlo).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D.Generator j o) := (D.pair j o hjo).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o hio).finite_generator
  obtain ⟨μ, r, hr⟩ := hσ.assoc hk hij hjl hlo hil hjo hio h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃ hK₄
  refine ⟨μ, tripleMap fun x y z v => r x.1 y.1 z.1 v.1, fun s t u => ?_⟩
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' =>
    rw [← add_zero 0]
    nth_rw 1 [← hs]
    rw [← hs']
    simp only [map_add, LinearMap.add_apply, smul_add]
    abel
  | single x a =>
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' =>
    rw [← add_zero 0]
    nth_rw 1 [← ht]
    rw [← ht']
    simp only [map_add, LinearMap.add_apply, smul_add]
    abel
  | single y b =>
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [← add_zero 0]
    nth_rw 1 [← hu]
    rw [← hu']
    simp only [map_add, smul_add]
    abel
  | single z c =>
    refine Finsupp.ext fun v => ?_
    have h := hr x y z v (hanti x x.2 y y.2 z z.2 v v.2)
    rw [← finsum_coe_eq (S := T) fun p hp => hT x x.2 y y.2 z z.2 v v.2 p
        (nonempty_triClass_of_triangles_ne_zero (left_ne_zero_of_mul hp))
        (nonempty_triClass_of_triangles_ne_zero (right_ne_zero_of_mul hp)),
      ← finsum_coe_eq (S := T') fun q hq => hT' x x.2 y y.2 z z.2 v v.2 q
        (nonempty_triClass_of_triangles_ne_zero (left_ne_zero_of_mul hq))
        (nonempty_triClass_of_triangles_ne_zero (right_ne_zero_of_mul hq)),
      ← finsum_coe_eq (S := S₁) fun x' hx' =>
        (mem_iff_of_discs_ne_zero hS₁ (left_ne_zero_of_mul hx')).1 x.2,
      ← finsum_coe_eq (S := S₂) fun y' hy' =>
        (mem_iff_of_discs_ne_zero hS₂ (left_ne_zero_of_mul hy')).1 y.2,
      ← finsum_coe_eq (S := S₃) fun z' hz' =>
        (mem_iff_of_discs_ne_zero hS₃ (left_ne_zero_of_mul hz')).1 z.2,
      ← finsum_coe_eq (S := S) fun v' hv' =>
        (mem_iff_of_discs_ne_zero hS (right_ne_zero_of_mul hv')).2 v.2] at h
    have e₁ : σ.product m K₂ T S₃ S (σ.product m K₁ S₁ S₂ T (.single x a) (.single y b))
        (.single z c) v = a * b * c *
          ∑ᶠ p : T, σ.triangles m K₁ x.1 y.1 p.1 * σ.triangles m K₂ p.1 z.1 v.1 := by
      rw [product, productMap_apply, mul_finsum]
      refine finsum_congr fun p => ?_
      rw [product, productMap_single, LinearMap.smul_apply, Finsupp.smul_apply,
        matrixMap_single_apply, matrixMap_single_apply, smul_eq_mul]
      ring
    have e₂ : ∀ u, σ.product m K₄ S₁ T' S (.single x a) (σ.product m K₃ S₂ S₃ T' (.single y b)
        (.single z u)) v = a * b * u *
          ∑ᶠ q : T', σ.triangles m K₃ y.1 z.1 q.1 * σ.triangles m K₄ x.1 q.1 v.1 := by
      intro u
      rw [product, productMap_single, LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_apply,
        smul_eq_mul, mul_finsum, mul_finsum]
      refine finsum_congr fun q => ?_
      rw [product, productMap_single, LinearMap.smul_apply, Finsupp.smul_apply,
        matrixMap_single_apply, smul_eq_mul]
      ring
    have e₃ : tripleMap (fun x y z v => r x.1 y.1 z.1 v.1) (σ.differential m (J i j) S₁
        (.single x a)) (.single y b) (.single z c) v =
          a * b * c * ∑ᶠ x' : S₁, σ.discs m (J i j) x.1 x'.1 * r x'.1 y.1 z.1 v.1 := by
      rw [tripleMap_apply, mul_finsum]
      refine finsum_congr fun x' => ?_
      rw [differential, matrixMap_single_apply, productMap_single, LinearMap.smul_apply,
        Finsupp.smul_apply, matrixMap_single_apply, smul_eq_mul]
      ring
    have e₄ : ∀ a', tripleMap (fun x y z v => r x.1 y.1 z.1 v.1) (.single x a')
        (σ.differential m (J j l) S₂ (.single y b)) (.single z c) v =
          a' * b * c * ∑ᶠ y' : S₂, σ.discs m (J j l) y.1 y'.1 * r x.1 y'.1 z.1 v.1 := by
      intro a'
      rw [tripleMap_single, LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply,
        productMap_apply, smul_eq_mul, mul_finsum, mul_finsum]
      refine finsum_congr fun y' => ?_
      rw [differential, matrixMap_single_apply, matrixMap_single_apply]
      ring
    have e₅ : ∀ a' b', tripleMap (fun x y z v => r x.1 y.1 z.1 v.1) (.single x a') (.single y b')
        (σ.differential m (J l o) S₃ (.single z c)) v =
          a' * b' * c * ∑ᶠ z' : S₃, σ.discs m (J l o) z.1 z'.1 * r x.1 y.1 z'.1 v.1 := by
      intro a' b'
      rw [tripleMap_single, LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply,
        productMap_single, LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_apply, smul_eq_mul,
        smul_eq_mul, mul_finsum, mul_finsum, mul_finsum]
      refine finsum_congr fun z' => ?_
      rw [differential, matrixMap_single_apply]
      ring
    have e₆ : σ.differential m (J i o) S (tripleMap (fun x y z v => r x.1 y.1 z.1 v.1)
        (.single x a) (.single y b) (.single z c)) v =
          a * b * c * ∑ᶠ v' : S, r x.1 y.1 z.1 v'.1 * σ.discs m (J i o) v'.1 v.1 := by
      rw [differential, matrixMap_apply, mul_finsum]
      refine finsum_congr fun v' => ?_
      rw [tripleMap_single, LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply,
        productMap_single, LinearMap.smul_apply, Finsupp.smul_apply, matrixMap_single_apply,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [involution_single, involution_single, involution_pow_single]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, e₁, e₂, e₃, e₄, e₅, e₆, Units.smul_def,
      smul_eq_mul, Finsupp.zero_apply]
    rw [neg_one_pow_val_add (_ + _), neg_one_pow_val_add, ZMod.val_natCast,
      ← neg_one_pow_eq_pow_mod_two] at h
    linear_combination a * b * c * h

/-- **Products of cycles are associative** up to boundaries and one sign. -/
theorem exists_add_smul_mem_range (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o) (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 l o hlo (J l o)) (h₄ : Δ.IsRegularPath 3 i l hil (J i l))
    (h₅ : Δ.IsRegularPath 3 j o hjo (J j o)) (h₆ : Δ.IsRegularPath 3 i o hio (J i o))
    {K₁ K₂ K₃ K₄ : D.FamilyOn} (hK₁ : Δ.IsRegularFamily 3 J i j l K₁)
    (hK₂ : Δ.IsRegularFamily 3 J i l o K₂) (hK₃ : Δ.IsRegularFamily 3 J j l o K₃)
    (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) {S₃ : Set (D.Generator l o)} {T : Set (D.Generator i l)}
    {T' : Set (D.Generator j o)} {S : Set (D.Generator i o)}
    (hS₁ : IsClassClosed (D.pair i j hij) S₁) (hS₂ : IsClassClosed (D.pair j l hjl) S₂)
    (hS₃ : IsClassClosed (D.pair l o hlo) S₃) (hS : IsClassClosed (D.pair i o hio) S)
    (hT : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, ∀ p, Nonempty (D.TriClass x y p) →
      Nonempty (D.TriClass p z v) → p ∈ T)
    (hT' : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, ∀ q, Nonempty (D.TriClass y z q) →
      Nonempty (D.TriClass x q v) → q ∈ T')
    (hanti : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, ∀ v ∈ S, HasRectangleAntichain x y z v) :
    ∃ μ : ℤˣ, ∀ s t u, σ.differential m (J i j) S₁ s = 0 → σ.differential m (J j l) S₂ t = 0 →
      σ.differential m (J l o) S₃ u = 0 →
        σ.product m K₂ T S₃ S (σ.product m K₁ S₁ S₂ T s t) u +
          μ • σ.product m K₄ S₁ T' S s
            (σ.product m K₃ S₂ S₃ T' t ((σ.involution S₃ ^ D.d) u)) ∈
          LinearMap.range (σ.differential m (J i o) S) := by
  obtain ⟨μ, h, hh⟩ := hσ.exists_homotopy hk hij hjl hlo hil hjo hio h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃
    hK₄ hS₁ hS₂ hS₃ hS hT hT' hanti
  refine ⟨μ, fun s t u hs ht hu => ⟨-h s t u, ?_⟩⟩
  have := hh s t u
  rw [hs, ht, hu] at this
  rw [map_neg, neg_eq_iff_add_eq_zero, ← this]
  simp
  abel

end IsLawful

end RefinedNotions.SignedNaturality.SignRule
