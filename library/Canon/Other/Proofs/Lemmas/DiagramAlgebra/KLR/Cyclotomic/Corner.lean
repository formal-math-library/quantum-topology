import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Commutation

/-!
# Commutation in a corner of a cyclotomic quotient

For a set `S` of colours and a set `O` of colour lists that does not see letters of `S`, the sums
of the idempotents of the lists in `O` cut out corners that are stable under adding a strand of
a colour in `S`. A bilinear form on two such corners, balanced over the corner of one strand less,
extends to the mixed tensors, as words of strands of colours in `S` pass the idempotents. So the
commutation of strands of colours in `S` holds for the corners, and also modulo central elements.

## Main definitions

* `Canon.KLR.SizeAlgebra.cornerIdem`: the idempotent of a set of colour lists.
* `Canon.KLR.SizeAlgebra.pullTensor`: a form on the corners, as a map on the mixed tensors.

## Main statements

* `Canon.KLR.SizeAlgebra.pullTensor_eq_zero_of_ne`: two colours pass each other in the corners.
* `Canon.KLR.SizeAlgebra.pullTensor_eq_zero_of_relationMap_mem`: the relation for one colour.
-/

noncomputable section

namespace Canon.KLR

universe u v w

open scoped Classical
open Polynomial

variable {I : Type u} {D : CartanDatum I} {k : Type v}

/-- A set of colour lists that does not see the letters of `S`. -/
def IsBlindTo (S : Set I) (O : Set (List I)) : Prop :=
  ∀ c ∈ S, ∀ l₁ l₂, l₁ ++ c :: l₂ ∈ O ↔ l₁ ++ l₂ ∈ O

lemma IsBlindTo.append_iff {S : Set I} {O : Set (List I)} (hO : IsBlindTo S O) {c : I}
    (hc : c ∈ S) (l : List I) : l ++ [c] ∈ O ↔ l ∈ O := by
  simpa using hO c hc l []

/-- Interchanging a letter of `S` with its neighbour does not leave `O`. -/
lemma IsBlindTo.swapAt_iff {S : Set I} {O : Set (List I)} (hO : IsBlindTo S O) :
    ∀ {l : List I} {b : ℕ} {c : I}, c ∈ S → l[b]? = some c ∨ l[b + 1]? = some c →
      (swapAt l b ∈ O ↔ l ∈ O) := by
  intro l b c hc h
  rcases lt_or_ge (b + 1) l.length with hb | hb
  · have hl : l = l.take b ++ l[b] :: l[b + 1] :: l.drop (b + 2) := by
      rw [← List.drop_eq_getElem_cons hb, ← List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hb),
        List.take_append_drop]
    have hswap := swapAt_append (l.take b) (l.drop (b + 2)) l[b] l[b + 1]
    rw [← hl, List.length_take, min_eq_left (by omega)] at hswap
    rw [hswap]
    conv_rhs => rw [hl]
    rcases h with h | h
    · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h
      rw [h, hO c hc, ← List.singleton_append, ← List.append_assoc, hO c hc, List.append_assoc]
      rfl
    · rw [List.getElem?_eq_getElem hb, Option.some.injEq] at h
      rw [h, hO c hc]
      have e := hO c hc (l.take b ++ [l[b]]) (l.drop (b + 2))
      simp only [List.append_assoc, List.singleton_append] at e
      exact e.symm
  · have h0 : ∀ (m : List I) (q : ℕ), m.length ≤ q + 1 → swapAt m q = m := by
      intro m
      induction m with
      | nil => intro q _; cases q <;> rfl
      | cons x m ih =>
        intro q hq
        rcases q with _ | q
        · rcases m with _ | ⟨y, m⟩
          · rfl
          · simp at hq
        · simpa [swapAt] using ih q (by simpa using hq)
    rw [h0 l b hb]

namespace SizeAlgebra

section idem

variable [CommRing k] {P : KLRParameters D k} {n : ℕ} {O : Set (List I)}

variable (P n O) in
/-- The sum of the idempotents of the sequences in `O`. -/
def cornerIdem : SizeAlgebra P n := fun ν => ∑ s : Seq ν.1, if s.1 ∈ O then e P s else 0

lemma cornerIdem_mul_e (ν : SizeWeight I n) (s : Seq ν.1) :
    cornerIdem P n O ν * e P s = if s.1 ∈ O then e P s else 0 := by
  rw [cornerIdem, Finset.sum_mul, Finset.sum_eq_single s]
  · split_ifs <;> simp [e_mul_self]
  · intro t _ h
    split_ifs <;> simp [e_mul_of_ne P h]
  · simp

/-- The idempotent of a set of lists is idempotent. -/
lemma cornerIdem_mul_self : cornerIdem P n O * cornerIdem P n O = cornerIdem P n O :=
  ext_e fun ν s => by
    rw [Pi.mul_apply, mul_assoc, cornerIdem_mul_e, mul_ite, mul_zero, cornerIdem_mul_e]
    split_ifs <;> rfl

lemma commute_cornerIdem_X (b : ℕ) : Commute (cornerIdem P n O) (X P b) :=
  funext fun ν => by
    show cornerIdem P n O ν * x P ν.1 b = x P ν.1 b * cornerIdem P n O ν
    rw [cornerIdem, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [x_mul_e]

lemma commute_cornerIdem_colour (b : ℕ) (i : I) : Commute (cornerIdem P n O) (colour P b i) :=
  ext_e fun ν s => by
    show cornerIdem P n O ν * colour (n := n) P b i ν * e P s =
      colour (n := n) P b i ν * cornerIdem P n O ν * e P s
    rw [mul_assoc, mul_assoc, colour_mul_e, cornerIdem_mul_e, mul_ite, mul_ite, mul_zero, mul_zero,
      cornerIdem_mul_e, colour_mul_e]
    split_ifs <;> rfl

/-- A crossing of a strand with a colour in `S` preserves the idempotent. -/
lemma cornerIdem_mul_T_mul_colour {S : Set I} (hO : IsBlindTo S O) {c : I} (hc : c ∈ S) {b d : ℕ}
    (hd : d = b ∨ d = b + 1) :
    cornerIdem P n O * (T P b * colour P d c) = T P b * colour P d c * cornerIdem P n O :=
  ext_e fun ν s => by
    show cornerIdem P n O ν * (tau P ν.1 b * colour (n := n) P d c ν) * e P s =
      tau P ν.1 b * colour (n := n) P d c ν * cornerIdem P n O ν * e P s
    rw [mul_assoc, mul_assoc (tau P ν.1 b), colour_mul_e, mul_assoc (tau P ν.1 b * _),
      cornerIdem_mul_e, mul_ite, mul_ite, mul_ite, mul_zero, mul_zero, mul_zero,
      mul_assoc, colour_mul_e, tau_mul_e, ← mul_assoc, cornerIdem_mul_e]
    split_ifs with h1 h2 h3 h3 <;> try simp
    all_goals
      have h := hO.swapAt_iff hc (l := s.1) (b := b) (by rcases hd with rfl | rfl <;> simp [h1])
      simp [Seq.swap, h] at *
      try tauto
      try exact (tau_mul_e P b s).symm

variable [Fintype I]

/-- One more strand does not see the last colour. -/
lemma addStrand_cornerIdem :
    addStrand P n (cornerIdem P n O) = cornerIdem P (n + 1) {l | l.dropLast ∈ O} :=
  addStrand_eq_of_addColour fun ν p => by
    rw [cornerIdem, map_sum, ← sum_e P (ν := p.1.1.1), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [addColour_e, apply_ite (addColour P ν p), map_zero, addColour_e]
    have hm : ((s.1 ++ [p.1.2] : List I) : Multiset I) = Finsupp.toMultiset ν.1 := by
      rw [← Multiset.coe_add, s.2, Multiset.coe_singleton]; exact p.toMultiset_eq
    rw [show E (n := n + 1) P (s.1 ++ [p.1.2]) ν = e P ⟨_, hm⟩ from dif_pos hm, cornerIdem_mul_e]
    simp

/-- Under a last strand with a colour in `S` the idempotents agree. -/
lemma addStrand_cornerIdem_mul_colour {S : Set I} (hO : IsBlindTo S O) {c : I} (hc : c ∈ S) :
    addStrand P n (cornerIdem P n O) * colour P n c =
      cornerIdem P (n + 1) O * colour P n c := by
  rw [addStrand_cornerIdem]
  refine ext_e fun ν s => ?_
  rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, colour_mul_e]
  split_ifs with h
  · rw [cornerIdem_mul_e, cornerIdem_mul_e]
    have hl : s.1.length = n + 1 := s.length_eq.trans ν.2
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at h
    have hs : s.1.dropLast ++ [c] = s.1 := by
      conv_rhs => rw [← List.dropLast_append_getLast (l := s.1) (by rintro e; simp [e] at hl)]
      rw [List.getLast_eq_getElem]
      simp only [hl, Nat.add_sub_cancel, h]
    have hm := hO.append_iff hc s.1.dropLast
    rw [hs] at hm
    exact if_congr hm.symm rfl rfl
  · simp

/-- A reversed coset word of a strand with a colour in `S` preserves the idempotent. -/
lemma cornerIdem_mul_reflect_cycle {S : Set I} (hO : IsBlindTo S O) {c : I} (hc : c ∈ S)
    {d : ℕ} (hd : d ≤ n) :
    cornerIdem P (n + 1) O * (reflect P (n + 1) (cycle P n d) * colour P n c) =
      reflect P (n + 1) (cycle P n d) * colour P n c *
        addStrand P n (cornerIdem P n O) := by
  have hmain : cornerIdem P (n + 1) O * (reflect P (n + 1) (cycle P n d) * colour P n c) =
      reflect P (n + 1) (cycle P n d) * colour P n c * cornerIdem P (n + 1) O ∧
      reflect P (n + 1) (cycle P n d) * colour P n c =
        colour P (n - d) c * reflect P (n + 1) (cycle P n d) := by
    induction d with
    | zero =>
      simp only [cycle, reflect_one, one_mul, mul_one, Nat.sub_zero]
      exact ⟨(commute_cornerIdem_colour n c).eq, trivial⟩
    | succ d ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have ht : n - d = n - 1 - d + 1 := by omega
      have hsw : colour (n := n + 1) P (n - (d + 1)) c * T P (n - 1 - d) =
          T P (n - 1 - d) * colour P (n - d) c := by
        rw [T_mul_colour (by omega), ht, Equiv.swap_apply_right,
          show n - (d + 1) = n - 1 - d by omega]
      have hrw : reflect P (n + 1) (cycle P n (d + 1)) * colour P n c =
          T P (n - 1 - d) * colour P (n - d) c * reflect P (n + 1) (cycle P n d) := by
        rw [cycle, reflect_mul, reflect_T, mul_assoc, h2, ← mul_assoc]
      refine ⟨?_, by rw [hrw, ← hsw, cycle, reflect_mul, reflect_T, mul_assoc]⟩
      rw [hrw, ← mul_assoc, cornerIdem_mul_T_mul_colour hO hc (.inr ht), mul_assoc]
      conv_rhs => rw [mul_assoc]
      have hcc : colour (n := n + 1) P (n - d) c * reflect P (n + 1) (cycle P n d) =
          colour P (n - d) c * (reflect P (n + 1) (cycle P n d) * colour P n c) := by
        rw [h2, ← mul_assoc, colour_mul_self]
      rw [mul_assoc (T P (n - 1 - d)), mul_assoc (T P (n - 1 - d))]
      congr 1
      rw [← mul_assoc, ← (commute_cornerIdem_colour (n - d) c).eq, mul_assoc, hcc,
        ← mul_assoc (cornerIdem P (n + 1) O), (commute_cornerIdem_colour (n - d) c).eq,
        mul_assoc, h1, mul_assoc, ← mul_assoc (reflect P (n + 1) _), h2, mul_assoc,
        ← mul_assoc, colour_mul_self]
  rw [hmain.1, mul_assoc, ← (commute_cornerIdem_colour n c).eq, mul_assoc,
    ← addStrand_cornerIdem_mul_colour hO hc, (commute_addStrand_colour _ c).eq]

end idem

/-- Fixing the weight and the colours twice changes nothing. -/
lemma sandwich_sandwich [Field k] [Fintype I] {P : KLRParameters D k} {n : ℕ}
    (μ : SizeWeight I (n + 1)) (i j : I) (y : SizeAlgebra P (n + 2)) :
    sandwich P n μ i j (sandwich P n μ i j y) = sandwich P n μ i j y := by
  rw [sandwich_apply μ i j (sandwich P n μ i j y), sandwich_apply]
  simp only [← mul_assoc]
  rw [mul_assoc _ (colour P (n + 1) j) (colour P (n + 1) j), colour_mul_self,
    mul_assoc _ (colour P (n + 1) i) (addStrand P (n + 1) (weightIdem P (n + 1) μ)),
    ← (commute_addStrand_colour _ i).eq, ← mul_assoc, ← map_mul, weightIdem_mul_self,
    mul_assoc _ (colour P (n + 1) i) (colour P (n + 1) i), colour_mul_self]

section pull

variable [Field k] [Fintype I] {P : KLRParameters D k} {n : ℕ} {a : I → Polynomial k}
  {S : Set I} {O : Set (List I)} {V : Type w} [AddCommGroup V] [Module k V]

variable (P n a O) in
/-- The left factor of a term: a reversed coset word of colour `j` inside the corners. -/
def pullWord (j : I) (d p : ℕ) : CyclotomicAlgebra P (n + 1) a :=
  cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O *
    (reflect P (n + 1) (cycle P n d) * colour P n j * X P n ^ p) *
      addStrand P n (cornerIdem P n O))

variable (P n a O) in
/-- The part of colour `j` of a diagram, fed to a form on the corners. -/
def pull (h : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k] V) (j : I) :
    SizeAlgebra P (n + 1) →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k] V :=
  (∑ d : Fin (n + 1), (Polynomial.lsum fun p =>
      LinearMap.llcomp k _ _ _ (h (pullWord P n a O j d p)) ∘ₗ
        LinearMap.mul k (CyclotomicAlgebra P (n + 1) a) ∘ₗ
          (cyclotomicMk P (n + 1) a).toLinearMap ∘ₗ
            LinearMap.mulLeft k (addStrand P n (cornerIdem P n O)) ∘ₗ
              (addStrand P n).toLinearMap ∘ₗ reflect P n) ∘ₗ coeffAt P n d j) ∘ₗ
    (cosetEquiv P n).symm.toLinearMap ∘ₗ reflect P (n + 1)

/-- Every diagram is a combination of reversed coset words. -/
lemma reflect_coset_induction {motive : SizeAlgebra P (n + 1) → Prop} (zero : motive 0)
    (add : ∀ u w, motive u → motive w → motive (u + w))
    (word : ∀ (d : Fin (n + 1)) (l : I) (p : ℕ) (r : SizeAlgebra P n),
      motive (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r))
    (u : SizeAlgebra P (n + 1)) : motive u := by
  suffices h : ∀ y, motive (reflect P (n + 1) y) by simpa using h (reflect P (n + 1) u)
  intro y
  induction y using coset_induction with
  | zero => simpa using zero
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht
  | single d l p r =>
    rw [cosetMap_single, topColour_single, topHom_monomial, reflect_mul, reflect_mul, reflect_mul,
      reflect_colour, reflect_pow, reflect_X, ← addStrand_reflect]
    simpa only [mul_assoc] using word d l p (reflect P n r)

variable (h : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k] V) (j : I)

/-- The value on a reversed coset word. -/
lemma pull_word (d : Fin (n + 1)) (l : I) (p : ℕ) (r : SizeAlgebra P n)
    (v : CyclotomicAlgebra P (n + 1) a) :
    pull P n a O h j
        (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r) v =
      if l = j then h (pullWord P n a O j d p) (cyclotomicMk P (n + 1) a
        (addStrand P n (cornerIdem P n O) * addStrand P n r) * v) else 0 := by
  have hy : reflect P (n + 1)
      (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r) =
        cosetMap P n (Pi.single d (Pi.single l (monomial p (reflect P n r)))) := by
    rw [cosetMap_single, topColour_single, topHom_monomial, reflect_mul, reflect_mul, reflect_mul,
      reflect_reflect, reflect_colour, reflect_pow, reflect_X, addStrand_reflect]
    simp only [mul_assoc]
  have hc : (cosetEquiv P n).symm
      (cosetMap P n (Pi.single d (Pi.single l (monomial p (reflect P n r))))) =
        Pi.single d (Pi.single l (monomial p (reflect P n r))) :=
    (cosetEquiv P n).symm_apply_apply _
  simp only [pull, LinearMap.comp_apply, LinearEquiv.coe_coe, hy, hc, LinearMap.sum_apply, coeffAt,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single d]
  · rw [Pi.single_eq_same]
    rcases eq_or_ne l j with rfl | hl
    · rw [Pi.single_eq_same, if_pos rfl, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp)]
      simp
    · rw [Pi.single_eq_of_ne hl.symm, if_neg hl, map_zero, LinearMap.zero_apply]
  · intro e _ he
    rw [Pi.single_eq_of_ne he, Pi.zero_apply, map_zero, LinearMap.zero_apply]
  · simp

/-- Old diagrams on the right of the first factor move to the second. -/
lemma pull_mul_addStrand (u : SizeAlgebra P (n + 1)) (s : SizeAlgebra P n)
    (v : CyclotomicAlgebra P (n + 1) a) :
    pull P n a O h j (u * addStrand P n s) v =
      pull P n a O h j u (cyclotomicMk P (n + 1) a (addStrand P n s) * v) := by
  induction u using reflect_coset_induction with
  | zero => simp
  | add u w hu hw => simp only [add_mul, map_add, LinearMap.add_apply, hu, hw]
  | word d l p r =>
    rw [mul_assoc _ (addStrand P n r), ← map_mul, pull_word, pull_word]
    simp only [map_mul, mul_assoc]

/-- A word of colour `l` with a colour of the last strand behind it. -/
lemma word_mul_colour (d p : ℕ) (l i : I) (r : SizeAlgebra P n) :
    reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r *
        colour P n i =
      if l = i then
        reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p * addStrand P n r else 0 := by
  rw [mul_assoc _ (addStrand P n r), (commute_addStrand_colour r i).eq, ← mul_assoc,
    mul_assoc _ (X P n ^ p), ((commute_X_colour n n i).pow_left p).eq,
    ← mul_assoc _ (colour P n i), mul_assoc _ (colour P n l), colour_mul_colour]
  split_ifs <;> simp

variable (hO : IsBlindTo S O) {j} (hj : j ∈ S)
include hO hj

/-- A reversed coset word of colour in `S` passes the idempotents. -/
lemma cornerIdem_mul_word {d : ℕ} (hd : d ≤ n) (p : ℕ) :
    cornerIdem P (n + 1) O * (reflect P (n + 1) (cycle P n d) * colour P n j * X P n ^ p) =
      reflect P (n + 1) (cycle P n d) * colour P n j * X P n ^ p *
        addStrand P n (cornerIdem P n O) := by
  rw [← mul_assoc, cornerIdem_mul_reflect_cycle hO hj hd, mul_assoc,
    ((commute_addStrand_X _).pow_right p).eq, ← mul_assoc]

variable (hbal : ∀ (u : CyclotomicAlgebra P (n + 1) a) (b : SizeAlgebra P n)
  (v : CyclotomicAlgebra P (n + 1) a),
  h (u * cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O * b * cornerIdem P n O))) v =
    h u (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O * b * cornerIdem P n O)) * v))
include hbal

/-- On the corner of fewer strands the value is that of the form. -/
lemma pull_apply_corner (u : SizeAlgebra P (n + 1)) (v : CyclotomicAlgebra P (n + 1) a) :
    pull P n a O h j u (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v) =
      h (cyclotomicMk P (n + 1) a
          (cornerIdem P (n + 1) O * (u * colour P n j) * addStrand P n (cornerIdem P n O)))
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v) := by
  induction u using reflect_coset_induction with
  | zero => simp
  | add u w hu hw =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, hu, hw]
  | word d l p r =>
    have hd := Nat.lt_succ_iff.1 d.2
    rw [word_mul_colour, pull_word]
    split_ifs with hl
    · subst hl
      set ε := cornerIdem P n O with hε
      set g := reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p with hg
      have h1 : cornerIdem P (n + 1) O * (g * addStrand P n r) * addStrand P n ε =
          cornerIdem P (n + 1) O * g * addStrand P n ε * addStrand P n (ε * r * ε) := by
        have e1 : cornerIdem P (n + 1) O * g = g * addStrand P n ε :=
          cornerIdem_mul_word hO hj hd p
        simp only [← mul_assoc, e1, map_mul]
        rw [mul_assoc g (addStrand P n ε) (addStrand P n ε), ← map_mul, hε, cornerIdem_mul_self,
          ← hε, mul_assoc g (addStrand P n ε) (addStrand P n ε), ← map_mul, hε,
          cornerIdem_mul_self]
      have h2 : cyclotomicMk P (n + 1) a (addStrand P n ε * addStrand P n r) *
          (cyclotomicMk P (n + 1) a (addStrand P n ε) * v) =
          cyclotomicMk P (n + 1) a (addStrand P n (ε * r * ε)) *
            (cyclotomicMk P (n + 1) a (addStrand P n ε) * v) := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
          mul_assoc (ε * r) ε ε, hε, cornerIdem_mul_self]
      rw [h1, map_mul (cyclotomicMk P (n + 1) a) (cornerIdem P (n + 1) O * g * addStrand P n ε),
        hbal, h2, pullWord]
    · simp

variable {i : I} (hi : i ∈ S)

omit h hO hj hbal in
variable (P n a O) in
/-- The right factors with colour `i` of the last strand at the top and in the corner below. -/
def colourCorner (i : I) : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a :=
  LinearMap.mulLeft k (cyclotomicMk P (n + 1) a (colour P n i)) ∘ₗ
    LinearMap.mulRight k (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))

omit h hO hj hbal in
lemma colourCorner_apply (l : I) (v : CyclotomicAlgebra P (n + 1) a) :
    colourCorner P n a O l v = cyclotomicMk P (n + 1) a (colour P n l) *
      (v * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) := rfl

omit h hO hj hbal in
lemma colourCorner_addStrandQuot_mul (l : I) (b : CyclotomicAlgebra P n a)
    (v : CyclotomicAlgebra P (n + 1) a) :
    colourCorner P n a O l (addStrandQuot P n a b * v) =
      addStrandQuot P n a b * colourCorner P n a O l v := by
  rw [colourCorner_apply, colourCorner_apply, mul_assoc, ← mul_assoc,
    ← (commute_addStrandQuot_colour b l).eq, mul_assoc]

omit h hO hj hbal [Fintype I] in
/-- The reflection fixes the idempotent of a set of lists. -/
lemma reflect_cornerIdem (m : ℕ) : reflect P m (cornerIdem P m O) = cornerIdem P m O :=
  funext fun ν => by
    rw [reflect_apply, cornerIdem, map_sum, Finset.unop_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp

include hi in
omit h hj hbal in
/-- The right factors in the corner pass through the corner of one strand less. -/
lemma colourCorner_mem_span (v : CyclotomicAlgebra P (n + 1) a) :
    colourCorner P n a O i v ∈ Submodule.span k {x | ∃ r v', x =
      cyclotomicMk P (n + 1) a (addStrand P n r) *
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v')} := by
  obtain ⟨y, rfl⟩ := cyclotomicMk_surjective v
  suffices hy : ∀ u, colourCorner P n a O i (cyclotomicMk P (n + 1) a (reflect P (n + 1) u)) ∈
      Submodule.span k {x | ∃ r v', x = cyclotomicMk P (n + 1) a (addStrand P n r) *
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v')} by
    simpa using hy (reflect P (n + 1) y)
  intro u
  rw [colourCorner_apply, ← map_mul, ← map_mul,
    show colour P n i * (reflect P (n + 1) u * cornerIdem P (n + 1) O) =
      reflect P (n + 1) (cornerIdem P (n + 1) O * (u * colour P n i)) by
      rw [reflect_mul, reflect_mul, reflect_colour, reflect_cornerIdem, mul_assoc]]
  induction u using reflect_coset_induction with
  | zero => simp
  | add u w hu hw =>
    rw [add_mul, mul_add, map_add, map_add]
    exact add_mem hu hw
  | word d l p r =>
    rw [word_mul_colour]
    split_ifs with hl
    · subst hl
      refine Submodule.subset_span ⟨reflect P n r, cyclotomicMk P (n + 1) a
        (reflect P (n + 1) (reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p)), ?_⟩
      rw [← mul_assoc (cornerIdem P (n + 1) O),
        cornerIdem_mul_word hO hi (Nat.lt_succ_iff.1 d.2), reflect_mul, reflect_mul,
        ← addStrand_reflect, ← addStrand_reflect, reflect_cornerIdem, map_mul, map_mul]
    · simp

include hi

/-- The ideal does not count on right factors in the corner. -/
lemma pull_eq_zero_of_mem {x : SizeAlgebra P (n + 1)} (hx : x ∈ cyclotomicIdeal P (n + 1) a)
    (v : CyclotomicAlgebra P (n + 1) a) :
    pull P n a O h j x (colourCorner P n a O i v) = 0 := by
  have hv := colourCorner_mem_span (a := a) hO hi v
  generalize colourCorner P n a O i v = w at hv ⊢
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, v', rfl⟩ := hw
    rw [← pull_mul_addStrand, pull_apply_corner h hO hj hbal]
    have hmem : cornerIdem P (n + 1) O * (x * addStrand P n r * colour P n j) *
        addStrand P n (cornerIdem P n O) ∈ cyclotomicIdeal P (n + 1) a :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx)))
    rw [cyclotomicMk_eq_zero.2 hmem, map_zero, LinearMap.zero_apply]
  | zero => exact map_zero _
  | add s t _ _ hs ht => rw [map_add, hs, ht, add_zero]
  | smul c s _ hs => rw [map_smul, hs, smul_zero]

/-- The extension of the form to the quotient. -/
def pullQuot :
    CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k] V :=
  (LinearMap.ker (cyclotomicMk P (n + 1) a).toLinearMap).liftQ
      ((pull P n a O h j).compl₂ (colourCorner P n a O i))
      (fun _ hx => LinearMap.ext fun v =>
        pull_eq_zero_of_mem h hO hj hbal hi (cyclotomicMk_eq_zero.1 hx) v) ∘ₗ
    ((cyclotomicMk P (n + 1) a).toLinearMap.quotKerEquivOfSurjective
      cyclotomicMk_surjective).symm.toLinearMap

lemma pullQuot_mk (u : SizeAlgebra P (n + 1)) (v : CyclotomicAlgebra P (n + 1) a) :
    pullQuot h hO hj hbal hi (cyclotomicMk P (n + 1) a u) v =
      pull P n a O h j u (colourCorner P n a O i v) := by
  rw [pullQuot, LinearMap.comp_apply]
  have hq : ((cyclotomicMk P (n + 1) a).toLinearMap.quotKerEquivOfSurjective
      cyclotomicMk_surjective).symm (cyclotomicMk P (n + 1) a u) = Submodule.Quotient.mk u :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  exact LinearMap.congr_fun ((congrArg _ hq).trans (Submodule.liftQ_apply _ _ u)) v

/-- A balanced form on the corners, on the mixed tensors. -/
def pullTensor : MixedTensor P n a →ₗ[k] V :=
  BalancedTensor.lift (pullQuot h hO hj hbal hi) fun u b v => by
    obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
    obtain ⟨b, rfl⟩ := cyclotomicMk_surjective b
    show pullQuot h hO hj hbal hi
        (cyclotomicMk P (n + 1) a u * cyclotomicMk P (n + 1) a (addStrand P n b)) v =
      pullQuot h hO hj hbal hi (cyclotomicMk P (n + 1) a u)
        (addStrandQuot P n a (cyclotomicMk P n a b) * v)
    rw [← map_mul, pullQuot_mk, pullQuot_mk, pull_mul_addStrand, colourCorner_addStrandQuot_mul,
      addStrandQuot_mk]

/-- On tensors of the corner it is the form. -/
lemma pullTensor_tmul (u : SizeAlgebra P (n + 1)) (v : CyclotomicAlgebra P (n + 1) a) :
    pullTensor h hO hj hbal hi (mixedTmul P n a (cyclotomicMk P (n + 1) a u)
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v)) =
      h (cyclotomicMk P (n + 1) a
          (cornerIdem P (n + 1) O * (u * colour P n j) * addStrand P n (cornerIdem P n O)))
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) *
          colourCorner P n a O i v) := by
  rw [pullTensor, mixedTmul, BalancedTensor.lift_tmul, pullQuot_mk, ← addStrandQuot_mk,
    colourCorner_addStrandQuot_mul, addStrandQuot_mk, pull_apply_corner h hO hj hbal]

/-- The extension kills what the form kills on the right. -/
lemma pullQuot_mul_right {z : CyclotomicAlgebra P (n + 1) a} (hz : ∀ u v, h u (v * z) = 0)
    (hzc : Commute z (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)))
    (u v : CyclotomicAlgebra P (n + 1) a) : pullQuot h hO hj hbal hi u (v * z) = 0 := by
  obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
  rw [pullQuot_mk, colourCorner_apply, mul_assoc v, hzc.eq, ← mul_assoc v, ← mul_assoc]
  induction u using reflect_coset_induction with
  | zero => simp
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw, add_zero]
  | word d l p r =>
    rw [pull_word]
    split_ifs
    · rw [← mul_assoc, hz]
    · rfl

omit hO hj hbal hi in
variable (P n a) in
/-- Multiplication of the second factor on the right. -/
def mixedMulRight (z : CyclotomicAlgebra P (n + 1) a) :
    MixedTensor P n a →ₗ[k] MixedTensor P n a :=
  BalancedTensor.lift ((mixedTmul P n a).compl₂ (LinearMap.mulRight k z)) fun u b v => by
    show mixedTmul P n a (u * addStrandQuot P n a b) (v * z) =
      mixedTmul P n a u (addStrandQuot P n a b * v * z)
    rw [mixedTmul_mul, mul_assoc]

omit hO hj hbal hi in
lemma mixedMulRight_tmul (z u v : CyclotomicAlgebra P (n + 1) a) :
    mixedMulRight P n a z (mixedTmul P n a u v) = mixedTmul P n a u (v * z) := rfl

omit hO hj hbal hi in
/-- The diagram of a tensor multiplied on the right. -/
lemma mixedMap_mixedMulRight (z : CyclotomicAlgebra P (n + 1) a) (t : MixedTensor P n a) :
    mixedMap P n a (mixedMulRight P n a z t) =
      mixedMap P n a t * addStrandQuot P (n + 1) a z := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedMap P n a (mixedMulRight P n a z (mixedTmul P n a u v)) =
      mixedMap P n a (mixedTmul P n a u v) * _
    rw [mixedMulRight_tmul, mixedMap_tmul, mixedMap_tmul, map_mul, ← mul_assoc]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]

omit hO hj hbal hi in
/-- The counits of a tensor multiplied on the right. -/
lemma dottedCounit_mixedMulRight (i : I) (l : ℕ) (z : CyclotomicAlgebra P (n + 1) a)
    (t : MixedTensor P n a) :
    dottedCounit P n a i l (mixedMulRight P n a z t) = dottedCounit P n a i l t * z := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change dottedCounit P n a i l (mixedMulRight P n a z (mixedTmul P n a u v)) =
      dottedCounit P n a i l (mixedTmul P n a u v) * z
    rw [mixedMulRight_tmul, dottedCounit_tmul, dottedCounit_tmul, ← mul_assoc]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht]

omit hO hj hbal hi in
/-- Fixing weight and colours commutes with the multiplication on the right. -/
lemma mixedProj_mixedMulRight (μ : SizeWeight I (n + 1)) (i l : I)
    (z : CyclotomicAlgebra P (n + 1) a) (t : MixedTensor P n a) :
    mixedProj P n a μ i l (mixedMulRight P n a z t) =
      mixedMulRight P n a z (mixedProj P n a μ i l t) := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedProj P n a μ i l (mixedMulRight P n a z (mixedTmul P n a u v)) =
      mixedMulRight P n a z (mixedProj P n a μ i l (mixedTmul P n a u v))
    rw [mixedMulRight_tmul, mixedProj_tmul, mixedProj_tmul, mixedMulRight_tmul, mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The extension kills right multiples by what the form kills on the right. -/
lemma pullTensor_mixedMulRight {z : CyclotomicAlgebra P (n + 1) a}
    (hz : ∀ u v, h u (v * z) = 0)
    (hzc : Commute z (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))) (t : MixedTensor P n a) :
    pullTensor h hO hj hbal hi (mixedMulRight P n a z t) = 0 := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change pullTensor h hO hj hbal hi (mixedMulRight P n a z (mixedTmul P n a u v)) = 0
    rw [mixedMulRight_tmul, pullTensor, mixedTmul, BalancedTensor.lift_tmul,
      pullQuot_mul_right h hO hj hbal hi hz hzc]
  | add s t hs ht => simp only [map_add, hs, ht, add_zero]

omit hO hj hbal hi in
/-- Right multiples of diagrams of weight `μ` and fixed colours. -/
lemma sandwichQuot_mul_addStrandQuot (μ : SizeWeight I (n + 1)) (i l : I)
    (W : CyclotomicAlgebra P (n + 2) a) (z : CyclotomicAlgebra P (n + 1) a) :
    sandwichQuot P n a μ i l (W * addStrandQuot P (n + 1) a z) =
      sandwichQuot P n a μ i l W * addStrandQuot P (n + 1) a z := by
  simp only [sandwichQuot, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc, (commute_addStrandQuot_colour z l).eq]

/-- For two different colours a form on the corners, zero on the right multiples of `Z`, vanishes
on the tensors whose diagram is a right multiple of `Z`. -/
theorem pullTensor_eq_zero_of_ne {Z : Set (CyclotomicAlgebra P (n + 1) a)}
    (hZ : ∀ z ∈ Z, ∀ u v, h u (v * z) = 0)
    (hZc : ∀ z ∈ Z, Commute z (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)))
    (μ : SizeWeight I (n + 1)) (hij : i ≠ j)
    {t : MixedTensor P n a} (ht : mixedProj P n a μ i j t = t)
    (hmap : mixedMap P n a t ∈
      Submodule.span k {Y | ∃ W, ∃ z ∈ Z, Y = W * addStrandQuot P (n + 1) a z}) :
    pullTensor h hO hj hbal hi t = 0 := by
  have key : ∀ W ∈ Submodule.span k {Y | ∃ W, ∃ z ∈ Z, Y = W * addStrandQuot P (n + 1) a z},
      sandwichQuot P n a μ i j W ∈ Submodule.map (mixedMap P n a)
        (LinearMap.eqLocus (mixedProj P n a μ i j) LinearMap.id ⊓
          LinearMap.ker (pullTensor h hO hj hbal hi)) := by
    intro W hW
    induction hW using Submodule.span_induction with
    | mem W hW =>
      obtain ⟨W, z, hz, rfl⟩ := hW
      obtain ⟨t', ⟨ht', hmap'⟩, -⟩ := existsUnique_mixedMap_eq μ hij
        (Y := sandwichQuot P n a μ i j W) (by
          obtain ⟨y, rfl⟩ := cyclotomicMk_surjective W
          rw [sandwichQuot_mk, sandwichQuot_mk, sandwich_sandwich])
      refine ⟨mixedMulRight P n a z t', ⟨?_, pullTensor_mixedMulRight h hO hj hbal hi (hZ z hz)
          (hZc z hz) _⟩,
        by rw [mixedMap_mixedMulRight, hmap', sandwichQuot_mul_addStrandQuot]⟩
      show mixedProj P n a μ i j _ = _
      rw [mixedProj_mixedMulRight, ht']
      rfl
    | zero => simp
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul c s _ hs => rw [map_smul]; exact Submodule.smul_mem _ c hs
  obtain ⟨t', ⟨ht', hp⟩, hm⟩ := key _ hmap
  rw [← mixedMap_mixedProj, ht] at hm
  have hY : sandwichQuot P n a μ i j (mixedMap P n a t) = mixedMap P n a t := by
    rw [← mixedMap_mixedProj, ht]
  rw [(existsUnique_mixedMap_eq μ hij hY).unique ⟨ht, rfl⟩ ⟨ht', hm⟩]
  exact hp

omit hO hj hbal hi in
variable (P n a) in
/-- The diagram and the counits of a tensor and elements on dots, for one colour `i` around
strands of weight `μ`. -/
def relationMap (μ : SizeWeight I (n + 1)) (i : I) :
    MixedTensor P n a × (Fin (loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a) →ₗ[k]
      CyclotomicAlgebra P (n + 2) a ×
        (Fin (-loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a) :=
  (mixedMap P n a ∘ₗ LinearMap.fst k _ _ +
      (∑ l : Fin (loopDegree D a i μ.1).toNat, (LinearMap.mulRight k
          (cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i)) ∘ₗ
        (addStrandQuot P (n + 1) a).toLinearMap ∘ₗ LinearMap.proj l)) ∘ₗ
        LinearMap.snd k _ _).prod
    (LinearMap.pi fun l : Fin (-loopDegree D a i μ.1).toNat => dottedCounit P n a i l ∘ₗ LinearMap.fst k _ _)

omit hO hj hbal hi in
lemma relationMap_apply (μ : SizeWeight I (n + 1)) (i : I) (t : MixedTensor P n a)
    (c : Fin (loopDegree D a i μ.1).toNat → CyclotomicAlgebra P (n + 1) a) :
    relationMap P n a μ i (t, c) = (mixedMap P n a t + ∑ l, addStrandQuot P (n + 1) a (c l) *
        cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i),
      fun l : Fin (-loopDegree D a i μ.1).toNat => dottedCounit P n a i l t) := by
  refine Prod.ext ?_ rfl
  simp [relationMap, mul_assoc]

omit hO hj hbal hi in
lemma mul_mul_weightIdem (μ : SizeWeight I (n + 1)) (v z : CyclotomicAlgebra P (n + 1) a) :
    v * z * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) =
      v * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) * z := by
  rw [mul_assoc, ← (commute_cyclotomicMk_weightIdem μ z).eq, mul_assoc]

omit hO hj hbal hi in
/-- The dots of a colour on the last strand commute with the old diagrams. -/
lemma addStrandQuot_mul_dots (c z : CyclotomicAlgebra P (n + 1) a) (i : I) (l : ℕ) :
    addStrandQuot P (n + 1) a (c * z) *
        cyclotomicMk P (n + 2) a (X P (n + 1) ^ l * colour P (n + 1) i) =
      addStrandQuot P (n + 1) a c *
          cyclotomicMk P (n + 2) a (X P (n + 1) ^ l * colour P (n + 1) i) *
        addStrandQuot P (n + 1) a z := by
  rw [map_mul, mul_assoc, (commute_addStrandQuot_X_colour z l i).eq, mul_assoc]

omit hi in
/-- For one colour a form on the corners, zero on the right multiples of `Z`, vanishes on the
tensors, and the elements on dots are right multiples of `Z`, when the diagram and the counits
are. -/
theorem pullTensor_eq_zero_of_relationMap_mem {Z : Set (CyclotomicAlgebra P (n + 1) a)}
    (hZ : ∀ z ∈ Z, ∀ u v, h u (v * z) = 0)
    (hZc : ∀ z ∈ Z, Commute z (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)))
    (hmonic : (a j).Monic) (μ : SizeWeight I (n + 1))
    {t : MixedTensor P n a} (ht : mixedProj P n a μ j j t = t)
    {c : Fin (loopDegree D a j μ.1).toNat → CyclotomicAlgebra P (n + 1) a}
    (hc : ∀ l, c l * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = c l)
    (hmap : relationMap P n a μ j (t, c) ∈
      (Submodule.span k {Y | ∃ W, ∃ z ∈ Z, Y = W * addStrandQuot P (n + 1) a z}).prod
        (Submodule.pi Set.univ fun _ => Submodule.span k {x | ∃ v, ∃ z ∈ Z, x = v * z})) :
    pullTensor h hO hj hbal hj t = 0 ∧
      ∀ l, c l ∈ Submodule.span k {x | ∃ v, ∃ z ∈ Z, x = v * z} := by
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) with he
  set J := Submodule.span k {x | ∃ v, ∃ z ∈ Z, x = v * z} with hJ
  let G : Submodule k (MixedTensor P n a ×
      (Fin (loopDegree D a j μ.1).toNat → CyclotomicAlgebra P (n + 1) a)) :=
    (LinearMap.eqLocus (mixedProj P n a μ j j) LinearMap.id ⊓
      LinearMap.ker (pullTensor h hO hj hbal hj)).prod
      (Submodule.pi Set.univ fun _ => LinearMap.eqLocus (LinearMap.mulRight k e) LinearMap.id ⊓ J)
  have hgen : ∀ (W : CyclotomicAlgebra P (n + 2) a)
      (w : Fin (-loopDegree D a j μ.1).toNat → CyclotomicAlgebra P (n + 1) a), ∀ z ∈ Z,
      (sandwichQuot P n a μ j j (W * addStrandQuot P (n + 1) a z), fun l => w l * z * e) ∈
        G.map (relationMap P n a μ j) := by
    intro W w z hz
    obtain ⟨⟨t', c'⟩, ⟨ht', hc', hmap', hcounit⟩, -⟩ :=
      existsUnique_mixedMap_add_eq hmonic μ (Y := sandwichQuot P n a μ j j W) (by
          obtain ⟨y, rfl⟩ := cyclotomicMk_surjective W
          rw [sandwichQuot_mk, sandwichQuot_mk, sandwich_sandwich])
        (v := fun l => w l * e) (fun l => by rw [mul_assoc, cyclotomicMk_weightIdem_mul_self])
    refine ⟨(mixedMulRight P n a z t', fun l => c' l * z),
      ⟨⟨?_, pullTensor_mixedMulRight h hO hj hbal hj (hZ z hz) (hZc z hz) _⟩,
          fun l _ => ⟨?_, ?_⟩⟩, ?_⟩
    · show mixedProj P n a μ j j _ = _
      rw [mixedProj_mixedMulRight, ht']
      rfl
    · show c' l * z * e = c' l * z
      rw [mul_mul_weightIdem, hc']
    · exact Submodule.subset_span ⟨_, z, hz, rfl⟩
    · rw [relationMap_apply, mixedMap_mixedMulRight]
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp only [addStrandQuot_mul_dots, ← Finset.sum_mul, ← add_mul, hmap',
          sandwichQuot_mul_addStrandQuot]
      · show dottedCounit P n a j l (mixedMulRight P n a z t') = w l * z * e
        rw [dottedCounit_mixedMulRight, hcounit, mul_mul_weightIdem]
  obtain ⟨hW, hw⟩ := hmap
  rw [relationMap_apply] at hW hw
  set Y := mixedMap P n a t + ∑ l, addStrandQuot P (n + 1) a (c l) *
    cyclotomicMk P (n + 2) a (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) j) with hYdef
  have hY : sandwichQuot P n a μ j j Y = Y := by
    rw [hYdef, map_add, ← mixedMap_mixedProj, ht, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨r, hr⟩ := cyclotomicMk_surjective (c l)
    have hrt : sandwich P n μ j j
        (addStrand P (n + 1) r * (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) j)) =
        addStrand P (n + 1) (r * weightIdem P (n + 1) μ) *
          (X P (n + 1) ^ (l : ℕ) * colour P (n + 1) j) := by
      rw [sandwich_addStrand_mul, sandwich_apply, mul_assoc _ (colour P (n + 1) j) _,
        colour_mul_self, ← mul_assoc (colour P (n + 1) j),
        ← ((commute_X_colour (n + 1) (n + 1) j).pow_left l).eq, mul_assoc, colour_mul_self,
        ← mul_assoc, ← map_mul]
    rw [← hc l, ← hr, he, ← map_mul (cyclotomicMk P (n + 1) a), addStrandQuot_mk,
      ← map_mul (cyclotomicMk P (n + 2) a), sandwichQuot_mk, ← hrt,
      sandwich_sandwich]
  have h1 : (Y, (0 : Fin (-loopDegree D a j μ.1).toNat → CyclotomicAlgebra P (n + 1) a)) ∈
      G.map (relationMap P n a μ j) := by
    suffices h : ∀ W ∈ Submodule.span k {Y | ∃ W, ∃ z ∈ Z, Y = W * addStrandQuot P (n + 1) a z},
        (sandwichQuot P n a μ j j W, (0 : Fin (-loopDegree D a j μ.1).toNat →
          CyclotomicAlgebra P (n + 1) a)) ∈ G.map (relationMap P n a μ j) by
      simpa only [hY] using h Y hW
    intro W hW
    induction hW using Submodule.span_induction with
    | mem W hW =>
      obtain ⟨W, z, hz, rfl⟩ := hW
      simpa [Pi.zero_def] using hgen W 0 z hz
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx => simpa using Submodule.smul_mem _ r hx
  have h2 (l : Fin (-loopDegree D a j μ.1).toNat) :
      ((0 : CyclotomicAlgebra P (n + 2) a), Pi.single l (dottedCounit P n a j l t)) ∈
        G.map (relationMap P n a μ j) := by
    have hfix : dottedCounit P n a j l t * e = dottedCounit P n a j l t := by
      rw [← ht, ← mixedMulLeft_mixedProj, dottedCounit_mixedMulLeft,
        ← (commute_cyclotomicMk_weightIdem μ _).eq, ← mul_assoc, cyclotomicMk_weightIdem_mul_self]
    suffices h : ∀ x ∈ J, ((0 : CyclotomicAlgebra P (n + 2) a),
        (Pi.single l (x * e) : Fin (-loopDegree D a j μ.1).toNat → _)) ∈
          G.map (relationMap P n a μ j) by
      simpa only [hfix] using h _ (hw l (Set.mem_univ l))
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, z, hz, rfl⟩ := hx
      convert hgen 0 (Pi.single l v) z hz using 1
      refine Prod.ext (by simp) (funext fun m => ?_)
      rcases eq_or_ne m l with rfl | hm <;> simp [*]
    | zero => rw [zero_mul, Pi.single_zero]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [add_mul, Pi.single_add, ← add_zero (0 : CyclotomicAlgebra P (n + 2) a)]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_mul_assoc, Pi.single_smul, ← smul_zero r]
      exact Submodule.smul_mem _ r hx
  obtain ⟨⟨t', c'⟩, ⟨⟨ht', hp⟩, hc'⟩, hm⟩ :
      (Y, fun l : Fin (-loopDegree D a j μ.1).toNat => dottedCounit P n a j l t) ∈
        G.map (relationMap P n a μ j) := by
    convert add_mem h1 (sum_mem fun l (_ : l ∈ Finset.univ) => h2 l) using 1
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · rw [Prod.snd_add, Prod.snd_sum, zero_add, Finset.univ_sum_single]
  rw [relationMap_apply, Prod.mk.injEq] at hm
  have hu := (existsUnique_mixedMap_add_eq hmonic μ hY (v := fun l => dottedCounit P n a j l t)
    (fun l => by
      rw [← ht, ← mixedMulLeft_mixedProj, dottedCounit_mixedMulLeft,
        ← (commute_cyclotomicMk_weightIdem μ _).eq, ← mul_assoc,
        cyclotomicMk_weightIdem_mul_self])).unique
    (y₁ := (t, c)) (y₂ := (t', c')) ⟨ht, hc, rfl, fun l => rfl⟩
    ⟨ht', fun l => (hc' l (Set.mem_univ l)).1, hm.1, fun l => congrFun hm.2 l⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
  exact ⟨hp, fun l => (hc' l (Set.mem_univ l)).2⟩

omit hbal hi in
/-- The tensors of the corner span the tensors with their left factor in the corner. -/
lemma mixedTmul_mem_span_corner (u : SizeAlgebra P (n + 1)) (v : CyclotomicAlgebra P (n + 1) a) :
    mixedTmul P n a (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O * (u * colour P n j))) v ∈
      Submodule.span k {x | ∃ u' v', x = mixedTmul P n a
        (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O * (u' * colour P n j) *
          addStrand P n (cornerIdem P n O)))
        (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * v')} := by
  induction u using reflect_coset_induction generalizing v with
  | zero => simp
  | add u w hu hw =>
    simp only [add_mul, mul_add, map_add, LinearMap.add_apply]
    exact add_mem (hu v) (hw v)
  | word d l p r =>
    rw [word_mul_colour]
    split_ifs with hl
    · subst hl
      set g := reflect P (n + 1) (cycle P n d) * colour P n l * X P n ^ p with hg
      have hgl : g * colour P n l = g := by
        rw [hg, mul_assoc, ((commute_X_colour n n l).pow_left p).eq, ← mul_assoc,
          mul_assoc _ (colour P n l) (colour P n l), colour_mul_self]
      refine Submodule.subset_span ⟨g, cyclotomicMk P (n + 1) a (addStrand P n r) * v, ?_⟩
      have e1 : cornerIdem P (n + 1) O * g = g * addStrand P n (cornerIdem P n O) :=
        cornerIdem_mul_word hO hj (Nat.lt_succ_iff.1 d.2) p
      rw [hgl, ← mul_assoc, e1, mul_assoc g (addStrand P n (cornerIdem P n O))
          (addStrand P n (cornerIdem P n O)), ← map_mul (addStrand P n), cornerIdem_mul_self,
        map_mul (cyclotomicMk P (n + 1) a) (g * _), map_mul (cyclotomicMk P (n + 1) a) g,
        ← addStrandQuot_mk, ← addStrandQuot_mk, mixedTmul_mul, mixedTmul_mul, mixedTmul_mul]
      congr 1
      rw [← mul_assoc _ _ (_ * v), ← map_mul (addStrandQuot P n a),
        ← map_mul (cyclotomicMk P n a), cornerIdem_mul_self]
    · simp

end pull

end SizeAlgebra

end Canon.KLR

end
