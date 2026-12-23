import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Matrices of planar matchings from a pair of forms

A form `c` on the letters for the arcs with both ends at the top and a form `d` for those with both
ends at the bottom give every planar matching a matrix indexed by the colourings of its bottom and
of its top points: the product over the arcs, a through arc asking for equal letters. When `c` and
`d` straighten each other, stacking multiplies these matrices, each loop giving the contraction of
`c` with `d`.
-/

noncomputable section

namespace Canon.PlanarMatching

open Function Sum Finset Matrix

variable {n m k : ℕ} {R : Type*} [CommRing R] {L : Type*} [Fintype L] [DecidableEq L]
  (c d : L → L → R)

/-- The forms straighten each other: the two zigzags are the identity. -/
structure IsSnakePair : Prop where
  /-- The zigzag that starts at the top. -/
  top : ∀ x y, ∑ a, c x a * d a y = if x = y then 1 else 0
  /-- The zigzag that starts at the bottom. -/
  bottom : ∀ x y, ∑ a, d x a * c a y = if x = y then 1 else 0

/-- The value of a loop. -/
def loopValue : R := ∑ a, ∑ b, c a b * d a b

/-- The value of an arc whose first end comes first round the boundary. -/
def arcWeight (σ : Fin n ⊕ Fin m → L) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → R
  | .inl i, .inl j => d (σ (.inl i)) (σ (.inl j))
  | .inr i, .inr j => c (σ (.inr j)) (σ (.inr i))
  | .inl i, .inr j => if σ (.inl i) = σ (.inr j) then 1 else 0
  | .inr i, .inl j => if σ (.inr i) = σ (.inl j) then 1 else 0

/-- The factor of a point: the value of its arc at the end that comes first, and one at the
other. -/
def pointFactor (σ : Fin n ⊕ Fin m → L) (x y : Fin n ⊕ Fin m) : R :=
  if boundaryPosition x < boundaryPosition y then arcWeight c d σ x y else 1

/-- The matrix of a matching: at colourings of the bottom and of the top, the product of the
values of the arcs. -/
def weightMatrix (D : PlanarMatching n m) : Matrix (Fin n → L) (Fin m → L) R :=
  Matrix.of fun s t => ∏ x, pointFactor c d (Sum.elim s t) x (D.partner x)

omit [Fintype L] in
/-- The entries of the matrix of a matching. -/
theorem weightMatrix_apply (D : PlanarMatching n m) (s : Fin n → L) (t : Fin m → L) :
    weightMatrix c d D s t = ∏ x, pointFactor c d (Sum.elim s t) x (D.partner x) :=
  rfl

variable {c d}

/-- The pair with the roles of top and bottom exchanged also straightens. -/
theorem IsSnakePair.swap (h : IsSnakePair c d) : IsSnakePair d c :=
  ⟨h.bottom, h.top⟩

variable (c d)

omit [Fintype L] in
/-- Vertical strands give the identity matrix. -/
theorem weightMatrix_id (n : ℕ) :
    weightMatrix c d (PlanarMatching.id n) = (1 : Matrix (Fin n → L) (Fin n → L) R) := by
  ext s t
  rw [weightMatrix_apply, Fintype.prod_sum_type]
  have hl : ∀ i : Fin n, pointFactor c d (Sum.elim s t) (inl i)
      ((PlanarMatching.id n).partner (inl i)) = if s i = t i then 1 else 0 := fun i => by
    simp [pointFactor, arcWeight, show (i : ℕ) < n + (n - 1 - i) by omega]
    exact if_congr Iff.rfl rfl rfl
  have hr : ∀ i : Fin n, pointFactor c d (Sum.elim s t) (inr i)
      ((PlanarMatching.id n).partner (inr i)) = 1 := fun i => by
    simp [pointFactor, show ¬n + (n - 1 - (i : ℕ)) < i by omega]
  simp only [hl, hr, prod_const_one, mul_one, Matrix.one_apply, funext_iff]
  rw [Fintype.prod_boole]
  congr

omit [Fintype L] in
/-- Turning a matching upside down exchanges the forms and transposes the matrix. -/
theorem weightMatrix_reflect (D : PlanarMatching n m) :
    weightMatrix c d D.reflect = (weightMatrix d c D)ᵀ := by
  ext t s
  rw [Matrix.transpose_apply, weightMatrix_apply, weightMatrix_apply]
  let e : Fin n ⊕ Fin m ≃ Fin m ⊕ Fin n :=
    (D.partner_involutive.toPerm _).trans (Equiv.sumComm _ _)
  rw [← e.prod_comp]
  refine prod_congr rfl fun y _ => ?_
  have he : e y = (D.partner y).swap := rfl
  rw [he, reflect_partner, Sum.swap_swap, D.partner_partner]
  have hpos : ∀ z : Fin n ⊕ Fin m,
      boundaryPosition z.swap + boundaryPosition z + 1 = n + m := by
    rintro (i | i) <;> simp <;> omega
  have h₁ := hpos y
  have h₂ := hpos (D.partner y)
  simp only [pointFactor]
  by_cases h : boundaryPosition y < boundaryPosition (D.partner y)
  · rw [if_pos h, if_pos (by omega)]
    rcases y with i | i <;> rcases D.partner _ with j | j <;> simp [arcWeight, eq_comm] <;>
      exact if_congr Iff.rfl rfl rfl
  · rw [if_neg h, if_neg (by omega)]

/-- The colouring of the points of a line from letters at two neighbouring ones and at the
others. -/
def insertColours (i : Fin (n + 1)) (a b : L) (s : Fin n → L) : Fin (n + 2) → L :=
  fun z => Sum.elim ![a, b] s ((skipEquiv i).symm z)

omit [Fintype L] [DecidableEq L] in
/-- The letters of a colouring from a pair and the rest. -/
@[simp] theorem insertColours_skip (i : Fin (n + 1)) (a b : L) (s : Fin n → L)
    (z : Fin 2 ⊕ Fin n) : insertColours i a b s (skipEquiv i z) = Sum.elim ![a, b] s z := by
  simp [insertColours]

omit [Fintype L] [DecidableEq L] in
/-- A colouring is made of its letters at two neighbouring points and the others. -/
theorem insertColours_self (i : Fin (n + 1)) (t : Fin (n + 2) → L) :
    insertColours i (t (skipEquiv i (inl 0))) (t (skipEquiv i (inl 1)))
      (fun j => t (skipEquiv i (inr j))) = t := by
  funext z
  obtain ⟨z, rfl⟩ := (skipEquiv i).surjective z
  rw [insertColours_skip]
  rcases z with a | j
  · fin_cases a <;> rfl
  · rfl

omit [DecidableEq L] in
/-- A sum over colourings by the letters at two neighbouring points and the others. -/
theorem sum_insertColours {M : Type*} [AddCommMonoid M] (i : Fin (n + 1))
    (F : (Fin (n + 2) → L) → M) :
    ∑ t, F t = ∑ a, ∑ b, ∑ r, F (insertColours i a b r) := by
  classical
  let e : (L × L) × (Fin n → L) ≃ (Fin (n + 2) → L) :=
    ((finTwoArrowEquiv L).symm.prodCongr (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((skipEquiv i).arrowCongr (Equiv.refl L)))
  have he : ∀ a b r, e ((a, b), r) = insertColours i a b r := fun a b r => by
    funext z
    simp [e, insertColours, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [he]

omit [Fintype L] [DecidableEq L] in
/-- The list of a colouring from its letters at two neighbouring points and the others. -/
theorem ofFn_insertColours (i : Fin (n + 1)) (a b : L) (r : Fin n → L) :
    List.ofFn (insertColours i a b r) =
      (List.ofFn r).take i ++ a :: b :: (List.ofFn r).drop i := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  obtain ⟨z, hz⟩ := (skipEquiv i).surjective ⟨j, (List.length_ofFn ▸ h₁ :)⟩
  rw [← hz, insertColours_skip]
  have hj : (skipEquiv i z : ℕ) = j := congrArg Fin.val hz
  rw [List.getElem_append]
  rcases z with z | z
  · rw [skipEquiv_inl] at hj
    fin_cases z <;> simp_all <;> grind
  · rw [skipEquiv_inr] at hj
    split_ifs at hj <;> simp [List.getElem_cons] <;> grind

/-- The places of the old boundary points after inserting a cap. -/
theorem boundaryPosition_insertCapEquiv_inr (i : Fin (n + 1)) (v : Fin n ⊕ Fin m) :
    boundaryPosition (insertCapEquiv i (inr v)) =
      if boundaryPosition v < i then boundaryPosition v else boundaryPosition v + 2 := by
  rcases v with j | j
  · exact skipEquiv_inr i j
  · change n + 2 + (m - 1 - (j : ℕ)) =
      if n + (m - 1 - (j : ℕ)) < i then _ else n + (m - 1 - (j : ℕ)) + 2
    rw [if_neg (by omega)]
    omega

omit [Fintype L] in
/-- An arc of the old matching keeps its value after inserting a cap. -/
theorem pointFactor_insertCapEquiv (i : Fin (n + 1)) (s : Fin (n + 2) → L) (t : Fin m → L)
    (u v : Fin n ⊕ Fin m) :
    pointFactor c d (Sum.elim s t) (insertCapEquiv i (inr u)) (insertCapEquiv i (inr v)) =
      pointFactor c d (Sum.elim (fun a => s (skipEquiv i (inr a))) t) u v := by
  simp only [pointFactor, boundaryPosition_insertCapEquiv_inr]
  refine if_congr (by split_ifs <;> omega) ?_ rfl
  rcases u with a | a <;> rcases v with b | b <;> rfl

omit [Fintype L] in
/-- The matrix of a matching with an inserted cap. -/
theorem weightMatrix_insertCap (i : Fin (n + 1)) (D : PlanarMatching n m) (s : Fin (n + 2) → L)
    (t : Fin m → L) :
    weightMatrix c d (insertCap i D) s t =
      d (s (skipEquiv i (inl 0))) (s (skipEquiv i (inl 1))) *
        weightMatrix c d D (fun a => s (skipEquiv i (inr a))) t := by
  rw [weightMatrix_apply, weightMatrix_apply, ← (insertCapEquiv i).prod_comp,
    Fintype.prod_sum_type, Fin.prod_univ_two]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun v _ => ?_)
  · have h : ∀ a : Fin 2, insertCapEquiv (m := m) i (inl a) = inl (skipEquiv i (inl a)) :=
      fun _ => rfl
    simp [h, pointFactor, arcWeight, insertCap_partner_inl,
      show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]
  · rw [insertCap_partner, Sum.map_inr, pointFactor_insertCapEquiv]

/-- A cap below a matching is the product with the matrix of the cap. -/
theorem weightMatrix_capAt_mul (i : Fin (n + 1)) (D : PlanarMatching n m) :
    weightMatrix c d (capAt i) * weightMatrix c d D = weightMatrix c d (insertCap i D) := by
  ext s t
  rw [Matrix.mul_apply, weightMatrix_insertCap]
  simp only [capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- A cup below a matching contracts two neighbouring bottom points with the form of the top. -/
theorem weightMatrix_cupAt_mul_apply (i : Fin (n + 1)) (D : PlanarMatching (n + 2) m)
    (s : Fin n → L) (t : Fin m → L) :
    (weightMatrix c d (cupAt i) * weightMatrix c d D) s t =
      ∑ a, ∑ b, c a b * weightMatrix c d D (insertColours i a b s) t := by
  rw [Matrix.mul_apply, sum_insertColours i]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [cupAt, weightMatrix_reflect, Matrix.transpose_apply, capAt,
    weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply, insertColours_skip, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [sum_ite_eq' univ s, if_pos (mem_univ _)]

/-- The arcs of a matching capped below at two neighbouring bottom points that no arc joins:
`p` and `q` are the other ends, and the new matching joins these. -/
theorem exists_arcs_cupAt_comp (i : Fin (n + 1)) (D : PlanarMatching (n + 2) m)
    (hi : D.partner (inl (skipEquiv i (inl 0))) ≠ inl (skipEquiv i (inl 1))) :
    loopCount (cupAt i) D = 0 ∧
    ∃ p q : Fin n ⊕ Fin m, p ≠ q ∧
      D.partner (inl (skipEquiv i (inl 0))) = insertCapEquiv i (inr p) ∧
      D.partner (inl (skipEquiv i (inl 1))) = insertCapEquiv i (inr q) ∧
      ((cupAt i).comp D).partner p = q ∧
      ∀ x, x ≠ p → x ≠ q →
        D.partner (insertCapEquiv i (inr x)) =
          insertCapEquiv i (inr (((cupAt i).comp D).partner x)) := by
  have hne : ∀ s : Fin 2,
      ∃ x, D.partner (inl (skipEquiv i (inl s))) = insertCapEquiv i (inr x) := by
    intro s
    obtain ⟨z, hz⟩ := (insertCapEquiv (m := m) i).surjective (D.partner (inl (skipEquiv i (inl s))))
    rcases z with t | x
    · exfalso
      have h := D.partner_ne (inl (skipEquiv i (inl s)))
      rw [← hz] at h
      fin_cases s <;> fin_cases t
      · exact h rfl
      · exact hi hz.symm
      · refine hi ?_
        have := congrArg D.partner hz
        rw [partner_partner] at this
        exact this
      · exact h rfl
    · exact ⟨x, hz.symm⟩
  obtain ⟨p, hp⟩ := hne 0
  obtain ⟨q, hq⟩ := hne 1
  have hpq : p ≠ q := fun e => by
    have := congrArg D.partner (hp.trans ((congrArg (fun x => insertCapEquiv i (inr x)) e).trans
      hq.symm))
    rw [partner_partner, partner_partner] at this
    simp at this
  have mid : ∀ s : Fin 2, (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl s))))
      (inr (inl (skipEquiv i (inl s.rev)))) := fun s => by
    have h := stackSetoid_rel_lower (cupAt i) D (inr (skipEquiv i (inl s)))
    rwa [cupAt_partner_inr] at h
  have out : ∀ v : Fin n ⊕ Fin m,
      (stackSetoid (cupAt i) D).r (outer v) (inr (insertCapEquiv i (inr v))) := by
    rintro (a | a)
    · have h := stackSetoid_rel_lower (cupAt i) D (inl a)
      rw [cupAt_partner_inl] at h
      exact h
    · exact .refl _
  have upp := stackSetoid_rel_upper (cupAt i) D
  have h₀ : (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl 0)))) (outer p) :=
    .trans _ _ _ (hp ▸ upp _) (.symm _ _ (out p))
  have h₁ : (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl 1)))) (outer q) :=
    .trans _ _ _ (hq ▸ upp _) (.symm _ _ (out q))
  refine ⟨loopCount_eq_zero fun a => ?_, p, q, hpq, hp, hq,
    (stackPartner_eq_iff _ _).2 ⟨hpq.symm,
      .trans _ _ _ (.symm _ _ h₀) (.trans _ _ _ (mid 0) h₁)⟩, fun x hxp hxq => ?_⟩
  · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective a
    rcases z with s | x
    · fin_cases s
      exacts [⟨p, h₀⟩, ⟨q, h₁⟩]
    · exact ⟨inl x, .symm _ _ (out (inl x))⟩
  · obtain ⟨z, hz⟩ := (insertCapEquiv (m := m) i).surjective
      (D.partner (insertCapEquiv i (inr x)))
    rcases z with s | y
    · have := congrArg D.partner hz
      rw [partner_partner] at this
      fin_cases s
      · exact absurd (inr_injective ((insertCapEquiv i).injective (hp.symm.trans this))) hxp.symm
      · exact absurd (inr_injective ((insertCapEquiv i).injective (hq.symm.trans this))) hxq.symm
    · have hxy : x ≠ y := fun e => D.partner_ne (insertCapEquiv i (inr x)) (by rw [← hz, e])
      have hxy' : ((cupAt i).comp D).partner x = y := (stackPartner_eq_iff _ _).2 ⟨hxy.symm,
        .trans _ _ _ (out x) (.trans _ _ _ (hz ▸ upp _) (.symm _ _ (out y)))⟩
      rw [← hz, hxy']

/-- Two points split off a product. -/
theorem prod_eq_pair_mul {α : Type*} [Fintype α] [DecidableEq α] {p q : α} (h : p ≠ q)
    (f : α → R) : ∏ x, f x = f p * f q * ∏ x ∈ ({p, q} : Finset α)ᶜ, f x := by
  rw [← prod_mul_prod_compl ({p, q} : Finset α) f, prod_pair h]

variable {c d}

/-- A cup below a matching gives the stack, with one loop value if the arc closes up. -/
theorem weightMatrix_cupAt_mul (h : IsSnakePair c d) (i : Fin (n + 1))
    (D : PlanarMatching (n + 2) m) :
    weightMatrix c d (cupAt i) * weightMatrix c d D =
      loopValue c d ^ loopCount (cupAt i) D • weightMatrix c d ((cupAt i).comp D) := by
  ext s t
  rw [weightMatrix_cupAt_mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : D.partner (inl (skipEquiv i (inl 0))) = inl (skipEquiv i (inl 1))
  · obtain ⟨D', rfl⟩ := D.exists_eq_insertCap i (by
      rwa [show i.castSucc = skipEquiv i (inl 0) from Fin.ext (by simp),
        show i.succ = skipEquiv i (inl 1) from Fin.ext (by simp)])
    obtain ⟨hc, hl⟩ := cupAt_comp_capAt_self (n := n) i
    obtain ⟨hc', hl'⟩ := capAt_comp i D'
    have hloop := loopCount_assoc (cupAt i) (capAt i) D'
    rw [hc, hl, hl', hc', loopCount_id_left] at hloop
    have hcomp : (cupAt i).comp (insertCap i D') = D' := by
      rw [← hc', ← comp_assoc, hc, id_comp]
    rw [hcomp, show loopCount (cupAt i) (insertCap i D') = 1 by omega, pow_one, loopValue]
    simp only [weightMatrix_insertCap, insertColours_skip, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, sum_mul, mul_assoc]
  · obtain ⟨hl, p, q, hpq, hp, hq, hpq', hrest⟩ := exists_arcs_cupAt_comp i D hi
    set E := (cupAt i).comp D
    have hqp : E.partner q = p := by rw [← hpq', partner_partner]
    have hp' : D.partner (insertCapEquiv i (inr p)) = inl (skipEquiv i (inl 0)) := by
      rw [← hp, partner_partner]
    have hq' : D.partner (insertCapEquiv i (inr q)) = inl (skipEquiv i (inl 1)) := by
      rw [← hq, partner_partner]
    let σ : L → L → Fin (n + 2) ⊕ Fin m → L := fun a b => Sum.elim (insertColours i a b s) t
    let φ : L → L → Fin (n + 2) ⊕ Fin m → Fin (n + 2) ⊕ Fin m → R :=
      fun a b => pointFactor c d (σ a b)
    let ψ := pointFactor c d (Sum.elim s t)
    let P := ∏ x ∈ ({p, q} : Finset (Fin n ⊕ Fin m))ᶜ, ψ x (E.partner x)
    have hkeep : ∀ a b u v, φ a b (insertCapEquiv i (inr u)) (insertCapEquiv i (inr v)) =
        ψ u v := fun a b u v => by
      simp only [φ, σ, ψ, pointFactor_insertCapEquiv, insertColours_skip, Sum.elim_inr]
    have hD : ∀ a b, weightMatrix c d D (insertColours i a b s) t =
        φ a b (inl (skipEquiv i (inl 0))) (insertCapEquiv i (inr p)) *
          φ a b (inl (skipEquiv i (inl 1))) (insertCapEquiv i (inr q)) *
        (φ a b (insertCapEquiv i (inr p)) (inl (skipEquiv i (inl 0))) *
          φ a b (insertCapEquiv i (inr q)) (inl (skipEquiv i (inl 1))) * P) := fun a b => by
      rw [weightMatrix_apply, ← (insertCapEquiv i).prod_comp, Fintype.prod_sum_type,
        Fin.prod_univ_two]
      refine congrArg₂ (· * ·) ?_ ((prod_eq_pair_mul hpq _).trans ?_)
      · rw [show insertCapEquiv (m := m) i (inl 0) = inl (skipEquiv i (inl 0)) from rfl,
          show insertCapEquiv (m := m) i (inl 1) = inl (skipEquiv i (inl 1)) from rfl, hp, hq]
      · rw [hp', hq']
        refine congrArg₂ (· * ·) rfl (prod_congr rfl fun x hx => ?_)
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx
        rw [hrest x hx.1 hx.2]
        exact hkeep a b x _
    have hE : weightMatrix c d E s t = ψ p q * ψ q p * P := by
      rw [weightMatrix_apply, prod_eq_pair_mul hpq, hpq', hqp]
    rw [hl, hE, pow_zero, one_mul]
    suffices key : ∑ a, ∑ b, c a b *
        (φ a b (inl (skipEquiv i (inl 0))) (insertCapEquiv i (inr p)) *
          φ a b (inl (skipEquiv i (inl 1))) (insertCapEquiv i (inr q)) *
        (φ a b (insertCapEquiv i (inr p)) (inl (skipEquiv i (inl 0))) *
          φ a b (insertCapEquiv i (inr q)) (inl (skipEquiv i (inl 1))))) = ψ p q * ψ q p by
      simp only [hD, ← key, sum_mul, mul_assoc]
    have n₁ := D.noncrossing (inl (skipEquiv i (inl 0))) (inl (skipEquiv i (inl 1)))
    have n₂ := D.noncrossing (inl (skipEquiv i (inl 1))) (inl (skipEquiv i (inl 0)))
    have n₃ := D.noncrossing (inl (skipEquiv i (inl 0))) (insertCapEquiv i (inr q))
    have n₄ := D.noncrossing (insertCapEquiv i (inr q)) (inl (skipEquiv i (inl 0)))
    have n₅ := D.noncrossing (insertCapEquiv i (inr p)) (inl (skipEquiv i (inl 1)))
    have n₆ := D.noncrossing (inl (skipEquiv i (inl 1))) (insertCapEquiv i (inr p))
    have n₇ := D.noncrossing (insertCapEquiv i (inr p)) (insertCapEquiv i (inr q))
    have n₈ := D.noncrossing (insertCapEquiv i (inr q)) (insertCapEquiv i (inr p))
    simp only [hp, hq, hp', hq'] at n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
    have hpos : ∀ a : Fin 2,
        boundaryPosition (inl (skipEquiv i (inl a)) : Fin (n + 2) ⊕ Fin m) = i + a := fun _ => rfl
    simp only [hpos, boundaryPosition_insertCapEquiv_inr, Fin.val_zero, Fin.val_one, add_zero]
      at n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
    have hne : boundaryPosition p ≠ boundaryPosition q := fun e =>
      hpq (boundaryPosition_injective e)
    simp only [φ, ψ, σ, pointFactor, hpos, boundaryPosition_insertCapEquiv_inr, Fin.val_zero,
      Fin.val_one, add_zero]
    have hA : ¬boundaryPosition p < i →
        ¬boundaryPosition q < i ∧ boundaryPosition q < boundaryPosition p := fun hP => by
      by_cases hQ : boundaryPosition q < i
      · simp only [if_neg hP, if_pos hQ] at n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
        omega
      · simp only [if_neg hP, if_neg hQ] at n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
        omega
    have hB : boundaryPosition p < i → boundaryPosition q < i →
        boundaryPosition q < boundaryPosition p := fun hP hQ => by
      simp only [if_pos hP, if_pos hQ] at n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
      omega
    clear hp hq hp' hq' hpq' hqp hrest hkeep hD hE hl hi hpos n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈
    have hlift : ∀ v : Fin n ⊕ Fin m, insertCapEquiv i (inr v) =
        Sum.elim (fun a => inl (skipEquiv i (inr a))) inr v := by rintro (a | a) <;> rfl
    have hin : ∀ x y,
        ∑ a, ∑ b, c a b * (d x a * d y b) = d y x ∧ ∑ a, ∑ b, c a b * (d a x * d b y) = d y x ∧
        ∑ a, ∑ b, c a b * (d x a * d b y) = d x y := fun x y => by
      refine ⟨?_, ?_, ?_⟩
      · rw [sum_comm]
        calc ∑ b, ∑ a, c a b * (d x a * d y b) = ∑ b, (∑ a, d x a * c a b) * d y b :=
              sum_congr rfl fun b _ => by rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
          _ = d y x := by simp [h.bottom]
      · calc ∑ a, ∑ b, c a b * (d a x * d b y) = ∑ a, (∑ b, c a b * d b y) * d a x :=
              sum_congr rfl fun a _ => by rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
          _ = d y x := by simp [h.top]
      · calc ∑ a, ∑ b, c a b * (d x a * d b y) = ∑ a, (∑ b, c a b * d b y) * d x a :=
              sum_congr rfl fun a _ => by rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
          _ = d x y := by simp [h.top]
    simp only [hlift]
    rcases p with u | u <;> rcases q with v | v <;>
      simp only [boundaryPosition_inl, boundaryPosition_inr] at hA hB hne ⊢
    · by_cases hu : (u : ℕ) < i <;> by_cases hv : (v : ℕ) < i
      · have hvu := hB hu hv
        simp [hu, hv, hvu, hvu.not_gt, arcWeight, show ¬(i : ℕ) < u by omega,
          show ¬(i : ℕ) + 1 < v by omega, show (v : ℕ) < i + 1 by omega, hin]
      · simp [hu, hv, arcWeight, show ¬(i : ℕ) < u by omega, show ¬(v : ℕ) + 2 < i + 1 by omega,
          show (u : ℕ) < v by omega, show ¬(v : ℕ) < u by omega,
          show (i : ℕ) + 1 < v + 2 by omega]
        rw [← (hin (s u) (s v)).2.2]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      · exact absurd hv (hA hu).1
      · have hvu := (hA hu).2
        simp [hu, hv, hvu, hvu.not_gt, arcWeight, show (i : ℕ) < u + 2 by omega,
          show ¬(u : ℕ) + 2 < i by omega, show (i : ℕ) + 1 < v + 2 by omega,
          show ¬(v : ℕ) + 2 < i + 1 by omega, hin]
    · by_cases hu : (u : ℕ) < i
      · simp [hu, arcWeight, show ¬(i : ℕ) < u by omega,
          show ¬n + (m - 1 - (v : ℕ)) < i by omega, show ¬n + (m - 1 - (v : ℕ)) < u by omega,
          show ¬n + (m - 1 - (v : ℕ)) + 2 < i + 1 by omega,
          show (i : ℕ) + 1 < n + (m - 1 - (v : ℕ)) + 2 by omega,
          show (u : ℕ) < n + (m - 1 - (v : ℕ)) by omega]
        exact (sum_congr rfl fun a _ => mul_comm _ _).trans
          ((h.bottom _ _).trans (if_congr Iff.rfl rfl rfl))
      · have := (hA hu).2
        omega
    · have hv : ¬(v : ℕ) < i := (hA (by omega)).1
      simp [hv, arcWeight, show ¬n + (m - 1 - (u : ℕ)) < i by omega,
        show (i : ℕ) < n + (m - 1 - (u : ℕ)) + 2 by omega,
        show ¬n + (m - 1 - (u : ℕ)) + 2 < i by omega,
        show (i : ℕ) + 1 < v + 2 by omega, show ¬(v : ℕ) + 2 < i + 1 by omega,
        show (v : ℕ) < n + (m - 1 - (u : ℕ)) by omega,
        show ¬n + (m - 1 - (u : ℕ)) < v by omega]
      exact (h.top _ _).trans (if_congr eq_comm rfl rfl)
    · have hvu := (hA (by omega)).2
      simp [arcWeight, show ¬n + (m - 1 - (u : ℕ)) < i by omega,
        show ¬n + (m - 1 - (v : ℕ)) < i by omega,
        show (i : ℕ) < n + (m - 1 - (u : ℕ)) + 2 by omega,
        show ¬n + (m - 1 - (u : ℕ)) + 2 < i by omega,
        show (i : ℕ) + 1 < n + (m - 1 - (v : ℕ)) + 2 by omega,
        show ¬n + (m - 1 - (v : ℕ)) + 2 < i + 1 by omega, hvu, hvu.not_gt]

/-- Stacking multiplies the matrices, each loop giving the loop value. -/
theorem weightMatrix_comp (h : IsSnakePair c d) (D : PlanarMatching n m)
    (E : PlanarMatching m k) :
    weightMatrix c d D * weightMatrix c d E =
      loopValue c d ^ loopCount D E • weightMatrix c d (D.comp E) := by
  induction hN : n + m using Nat.strong_induction_on generalizing n m with
  | _ N ih =>
    by_cases ht : ∃ a b : Fin m, D.partner (inr a) = inr b
    · obtain ⟨a, b, hab⟩ := ht
      obtain ⟨i₀, i₁, hi, hD⟩ :=
        D.reflect.exists_adjacent_of_partner_eq_inl (a := a) (b := b) (by simp [hab])
      obtain ⟨m, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
      obtain ⟨D', hD'⟩ := D.reflect.exists_eq_insertCap ⟨i₀, by omega⟩ (by
        rw [show (⟨i₀, _⟩ : Fin (m + 1)).castSucc = i₀ from Fin.ext rfl,
          show (⟨i₀, _⟩ : Fin (m + 1)).succ = i₁ from Fin.ext hi.symm, hD])
      obtain ⟨hc, hl⟩ := capAt_comp ⟨i₀, by omega⟩ D'
      have hDe : D = D'.reflect.comp (cupAt ⟨i₀, by omega⟩) := by
        rw [← reflect_reflect D, hD', ← hc, reflect_comp]
        rfl
      have hl0 : loopCount D'.reflect (cupAt ⟨i₀, by omega⟩) = 0 := by
        rw [cupAt, loopCount_reflect, hl]
      have hW : weightMatrix c d D =
          weightMatrix c d D'.reflect * weightMatrix c d (cupAt ⟨i₀, by omega⟩) := by
        rw [← reflect_reflect D, hD', cupAt, weightMatrix_reflect, weightMatrix_reflect,
          weightMatrix_reflect, ← Matrix.transpose_mul, weightMatrix_capAt_mul]
      rw [hW, Matrix.mul_assoc, weightMatrix_cupAt_mul h, Matrix.mul_smul,
        ih (n + m) (by omega) D'.reflect _ rfl, smul_smul, ← pow_add]
      have hloop := loopCount_assoc D'.reflect (cupAt ⟨i₀, by omega⟩) E
      rw [hl0, ← hDe] at hloop
      rw [← comp_assoc, ← hDe]
      congr 2
      omega
    · by_cases hb : ∃ a b : Fin n, D.partner (inl a) = inl b
      · obtain ⟨a, b, hab⟩ := hb
        obtain ⟨i₀, i₁, hi, hD⟩ := D.exists_adjacent_of_partner_eq_inl hab
        obtain ⟨n, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
        obtain ⟨D', rfl⟩ := D.exists_eq_insertCap ⟨i₀, by omega⟩ (by
          rw [show (⟨i₀, _⟩ : Fin (n + 1)).castSucc = i₀ from Fin.ext rfl,
            show (⟨i₀, _⟩ : Fin (n + 1)).succ = i₁ from Fin.ext hi.symm, hD])
        obtain ⟨hc, hl⟩ := capAt_comp ⟨(i₀ : ℕ), by omega⟩ D'
        obtain ⟨hc', hl'⟩ := capAt_comp ⟨(i₀ : ℕ), by omega⟩ (D'.comp E)
        have hloop := loopCount_assoc (capAt ⟨(i₀ : ℕ), by omega⟩) D' E
        rw [hl, hc, hl', add_zero, zero_add] at hloop
        rw [← weightMatrix_capAt_mul, Matrix.mul_assoc, ih (n + m) (by omega) D' E rfl,
          Matrix.mul_smul, weightMatrix_capAt_mul, hloop, ← hc, comp_assoc, hc']
      · have hnm : n = m := by
          rcases lt_trichotomy n m with hlt | heq | hgt
          · obtain ⟨a, b, -, hab⟩ := D.reflect.exists_adjacent_of_lt hlt
            exact absurd ⟨a, b, by simpa using congrArg Sum.swap hab⟩ ht
          · exact heq
          · obtain ⟨a, b, -, hab⟩ := D.exists_adjacent_of_lt hgt
            exact absurd ⟨a, b, hab⟩ hb
        subst hnm
        obtain rfl : D = PlanarMatching.id n := by
          by_contra hne
          obtain ⟨a, b, -, hab⟩ := D.exists_adjacent_of_ne_id hne
          exact hb ⟨a, b, hab⟩
        rw [weightMatrix_id, Matrix.one_mul, loopCount_id_left, id_comp, pow_zero, one_smul]

omit [Fintype L] in
/-- A colouring with weight has the same total at the bottom and at the top, for a labelling in
which both forms only pair opposite letters. -/
theorem weightMatrix_eq_zero {A : Type*} [AddCommGroup A] (f : L → A)
    (hc : ∀ a b, f a + f b ≠ 0 → c a b = 0) (hd : ∀ a b, f a + f b ≠ 0 → d a b = 0)
    (D : PlanarMatching n m) {s : Fin n → L} {t : Fin m → L}
    (h : ∑ i, f (s i) ≠ ∑ j, f (t j)) : weightMatrix c d D s t = 0 := by
  classical
  by_contra h0
  let g : Fin n ⊕ Fin m → A := Sum.elim (fun i => f (s i)) fun j => -f (t j)
  have key : ∀ x, boundaryPosition x < boundaryPosition (D.partner x) →
      g x + g (D.partner x) = 0 := by
    intro x hx
    by_contra hg
    refine h0 (prod_eq_zero (mem_univ x) ?_)
    rw [pointFactor, if_pos hx]
    revert hg
    rcases x with i | i <;> rcases D.partner _ with j | j <;> intro hg
    · exact hd _ _ hg
    · exact if_neg fun e => hg (by simp only [Sum.elim_inl, Sum.elim_inr] at e; simp [g, e])
    · exact if_neg fun e => hg (by simp only [Sum.elim_inl, Sum.elim_inr] at e; simp [g, e])
    · exact hc _ _ fun e => hg (by
        simp only [g, Sum.elim_inr] at e ⊢
        rw [← neg_add_rev, e, neg_zero])
  refine h (sub_eq_zero.1 ?_)
  have hsum : ∑ x, g x = 0 := by
    refine sum_involution (fun x _ => D.partner x) (fun x _ => ?_) (fun x _ _ => D.partner_ne x)
      (fun _ _ => mem_univ _) fun x _ => D.partner_partner x
    rcases lt_or_gt_of_ne (fun e => D.partner_ne x (boundaryPosition_injective e).symm) with
      hx | hx
    · exact key x hx
    · rw [add_comm]
      simpa using key (D.partner x) (by rwa [D.partner_partner])
  simpa [g, Fintype.sum_sum_type, sub_eq_add_neg] using hsum

omit [Fintype L] in
/-- The matrix of a juxtaposition is the Kronecker product of the matrices. -/
theorem weightMatrix_tensor {n' m' : ℕ} (D : PlanarMatching n m) (E : PlanarMatching n' m')
    (s : Fin n → L) (s' : Fin n' → L) (t : Fin m → L) (t' : Fin m' → L) :
    weightMatrix c d (D.tensor E) (Fin.append s s') (Fin.append t t') =
      weightMatrix c d D s t * weightMatrix c d E s' t' := by
  rw [weightMatrix_apply, weightMatrix_apply, weightMatrix_apply,
    ← (tensorEquiv n m n' m').prod_comp, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (prod_congr rfl fun x _ => ?_) (prod_congr rfl fun x _ => ?_) <;>
    rw [tensor_partner] <;>
    simp only [Sum.map_inl, Sum.map_inr]
  · generalize D.partner x = y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [pointFactor, arcWeight, tensorEquiv] <;>
      first | rfl | exact if_congr (by omega) rfl rfl
  · generalize E.partner x = y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [pointFactor, arcWeight, tensorEquiv] <;>
      first | rfl | exact if_congr (by omega) rfl rfl

end Canon.PlanarMatching
