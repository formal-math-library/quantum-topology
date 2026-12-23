import Canon.Lemmas.QuantumGroup.Triangular.Induced
import Canon.Lemmas.QuantumGroup.Triangular.SerreCommute

/-!
# Relations of a quantised enveloping algebra in abstract form

For a datum `D` (characters `χ`, elements `α`, scalars `c`) and families `e f : I → A`,
`g : L → A` in a `k`-algebra `A`:

* `IsPreRep D e f g`: the relations other than the Serre relations hold;
* `SerreDatum`: a datum with Serre exponents `n i j` and the numeric identities under which the
  Serre elements commute with the opposite generators;
* `IsRep D e f g`: all relations hold.

The main results are `IsPreRep.serre_e_mul_f` and `IsPreRep.serre_f_mul_e`: in the presence of
the other relations, the Serre elements in the `e`s commute with every `f l`, and the Serre
elements in the `f`s commute with every `e l`.  The operators of an induced module form an
`IsPreRep` (`isPreRep_induced`).
-/

noncomputable section

namespace QuantumGroup.Triangular

variable {k I L : Type*} [CommRing k] [AddCommGroup L] {A : Type*} [Ring A] [Algebra k A]

/-- The families `e`, `f`, `g` satisfy the relations of a quantised enveloping algebra other
than the Serre relations. -/
structure IsPreRep (D : Datum k I L) (e f : I → A) (g : L → A) : Prop where
  g_zero : g 0 = 1
  g_add : ∀ μ ν, g (μ + ν) = g μ * g ν
  g_e : ∀ μ i, g μ * e i = D.χ i μ • (e i * g μ)
  g_f : ∀ μ i, g μ * f i = D.χ i (-μ) • (f i * g μ)
  e_f : ∀ i, e i * f i = f i * e i + D.c i • (g (D.α i) - g (-D.α i))
  e_f_ne : ∀ i j, i ≠ j → e i * f j = f j * e i

namespace IsPreRep

variable {D : Datum k I L} {e f : I → A} {g : L → A}

/-- The relations are symmetric under exchanging `e` with `f` and `g μ` with `g (-μ)`. -/
theorem swap (h : IsPreRep D e f g) : IsPreRep D f e fun μ => g (-μ) where
  g_zero := by simpa using h.g_zero
  g_add μ ν := by rw [neg_add, h.g_add]
  g_e μ i := by simpa using h.g_f (-μ) i
  g_f μ i := h.g_e (-μ) i
  e_f i := by
    rw [h.e_f i, neg_neg]
    module
  e_f_ne i j hij := (h.e_f_ne j i (Ne.symm hij)).symm

/-- The group-like elements commute with each other. -/
theorem g_comm (h : IsPreRep D e f g) (μ ν : L) : g μ * g ν = g ν * g μ := by
  rw [← h.g_add, ← h.g_add, add_comm]

/-- A group-like element commutes with a word in the `f`s up to the character of the word. -/
theorem g_mul_prod_f (h : IsPreRep D e f g) (μ : L) (w : List I) :
    g μ * (w.map f).prod = D.wt w (-μ) • ((w.map f).prod * g μ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h.g_f, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, Datum.wt_cons, mul_assoc]

end IsPreRep

/-- A datum together with Serre exponents `n i j`, subject to the numeric identities that make
the Serre elements commute with the opposite generators. -/
structure SerreDatum (k I L : Type*) [CommRing k] [AddCommGroup L] extends Datum k I L where
  /-- the exponent of the Serre relation for the pair `(i, j)` -/
  n : I → I → ℕ
  sum_eq_zero : ∀ i j, i ≠ j → ∑ s ∈ Finset.range (n i j),
    (χ j (α i) * χ i (α i) ^ s - χ j (-α i) * χ i (-α i) ^ s) = 0
  prod_eq_zero : ∀ i j, i ≠ j → ∏ s ∈ Finset.range (n i j),
    (1 - χ j (α i) * χ i (α i) ^ s * χ i (α j)) = 0
  prod_eq_zero' : ∀ i j, i ≠ j → ∏ s ∈ Finset.range (n i j),
    (1 - χ j (α i) * χ i (α i) ^ s * χ i (-α j)) = 0

/-- The Serre element of `x`, `z` for the pair `(i, j)`: the iterated twisted commutator of
`x` on `z` with twists `χ j (α i) * χ i (α i) ^ s`, `s < n i j`. -/
def SerreDatum.serre (D : SerreDatum k I L) (i j : I) (x z : A) : A :=
  twAd x (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) z

/-- The families `e`, `f`, `g` satisfy all relations of a quantised enveloping algebra. -/
structure IsRep (D : SerreDatum k I L) (e f : I → A) (g : L → A) : Prop
    extends IsPreRep D.toDatum e f g where
  serre_e : ∀ i j, i ≠ j → D.serre i j (e i) (e j) = 0
  serre_f : ∀ i j, i ≠ j → D.serre i j (f i) (f j) = 0

namespace IsPreRep

variable {D : SerreDatum k I L} {e f : I → A} {g : L → A}

/-- The Serre elements in the `e`s commute with every `f l`. -/
theorem serre_e_mul_f (h : IsPreRep D.toDatum e f g) {i j : I} (hij : i ≠ j) (l : I) :
    D.serre i j (e i) (e j) * f l = f l * D.serre i j (e i) (e j) := by
  classical
  by_cases hli : l = i
  · subst hli
    exact twAd_serreTwists_mul_same_comm (D.χ_mul_neg l (D.α l)) (h.g_e _ _) (h.g_e _ _)
      (h.g_e _ _) (h.g_e _ _) (h.e_f l) (h.e_f_ne j l (Ne.symm hij)) _ (D.sum_eq_zero l j hij)
  · by_cases hlj : l = j
    · subst hlj
      exact twAd_serreTwists_mul_other_comm (h.g_e _ _) (h.g_e _ _) (h.e_f_ne i l hij) (h.e_f l)
        _ (D.prod_eq_zero i l hij) (D.prod_eq_zero' i l hij)
    · exact twAd_mul_comm (h.e_f_ne i l (Ne.symm hli)) (h.e_f_ne j l (Ne.symm hlj)) _

/-- The Serre elements in the `f`s commute with every `e l`. -/
theorem serre_f_mul_e (h : IsPreRep D.toDatum e f g) {i j : I} (hij : i ≠ j) (l : I) :
    D.serre i j (f i) (f j) * e l = e l * D.serre i j (f i) (f j) := by
  have h' := h.swap
  classical
  by_cases hli : l = i
  · subst hli
    exact twAd_serreTwists_mul_same_comm (D.χ_mul_neg l (D.α l)) (h'.g_e _ _) (h'.g_e _ _)
      (h'.g_e _ _) (h'.g_e _ _) (h'.e_f l) (h'.e_f_ne j l (Ne.symm hij)) _
      (D.sum_eq_zero l j hij)
  · by_cases hlj : l = j
    · subst hlj
      exact twAd_serreTwists_mul_other_comm (h'.g_e _ _) (h'.g_e _ _) (h'.e_f_ne i l hij)
        (h'.e_f l) _ (D.prod_eq_zero i l hij) (D.prod_eq_zero' i l hij)
    · exact twAd_mul_comm (h'.e_f_ne i l (Ne.symm hli)) (h'.e_f_ne j l (Ne.symm hlj)) _

/-- A group-like element commutes with a Serre element in the `f`s up to a scalar. -/
theorem g_mul_serre_f (h : IsPreRep D.toDatum e f g) (μ : L) (i j : I) :
    g μ * D.serre i j (f i) (f j) =
      (D.χ j (-μ) * D.χ i (-μ) ^ D.n i j) • (D.serre i j (f i) (f j) * g μ) := by
  have := twAd_semiconj (h.g_f μ i) (h.g_f μ j)
    (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
  rwa [length_serreTwists] at this

end IsPreRep

section Map

variable {A' : Type*} [Ring A'] [Algebra k A'] (φ : A →ₐ[k] A') {e f : I → A} {g : L → A}

/-- Algebra maps preserve the relations other than the Serre relations. -/
theorem IsPreRep.map {D : Datum k I L} (h : IsPreRep D e f g) :
    IsPreRep D (fun i => φ (e i)) (fun i => φ (f i)) fun μ => φ (g μ) where
  g_zero := by rw [h.g_zero, map_one]
  g_add μ ν := by rw [h.g_add, map_mul]
  g_e μ i := by rw [← map_mul, h.g_e, map_smul, map_mul]
  g_f μ i := by rw [← map_mul, h.g_f, map_smul, map_mul]
  e_f i := by rw [← map_mul, h.e_f, map_add, map_mul, map_smul, map_sub]
  e_f_ne i j hij := by rw [← map_mul, h.e_f_ne i j hij, map_mul]

/-- Algebra maps preserve all relations. -/
theorem IsRep.map {D : SerreDatum k I L} (h : IsRep D e f g) :
    IsRep D (fun i => φ (e i)) (fun i => φ (f i)) fun μ => φ (g μ) where
  toIsPreRep := h.toIsPreRep.map φ
  serre_e i j hij := by
    have h0 : twAd (e i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (e j) = 0 :=
      h.serre_e i j hij
    have h1 := map_twAd φ (e i) (e j) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
    rw [h0, map_zero] at h1
    exact h1.symm
  serre_f i j hij := by
    have h0 : twAd (f i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (f j) = 0 :=
      h.serre_f i j hij
    have h1 := map_twAd φ (f i) (f j) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
    rw [h0, map_zero] at h1
    exact h1.symm

end Map

section Induced

variable (D : Datum k I L) {N : Type*} [AddCommGroup N] [Module k N] (B : D.BorelModule N)
  [DecidableEq I]

/-- The operators of an induced module satisfy all relations other than the Serre
relations. -/
theorem isPreRep_induced : IsPreRep D (eOp D B) (fOp k N) (gOp D B) where
  g_zero := gOp_zero D B
  g_add := gOp_add D B
  g_e := gOp_eOp D B
  g_f := gOp_fOp D B
  e_f i := by
    have h := eOp_fOp D B i i
    rwa [if_pos rfl] at h
  e_f_ne i j hij := by
    have h := eOp_fOp D B i j
    rwa [if_neg hij, add_zero] at h

end Induced

end QuantumGroup.Triangular

end
