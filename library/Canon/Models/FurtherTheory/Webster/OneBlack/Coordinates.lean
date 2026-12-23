/-
The coefficient functions on the bimodules of crossed red strands with one black strand, and the
two actions.
-/
import Canon.Lemmas.FloerLinks.Webster.BraidingSplit
import Canon.Models.FurtherTheory.Webster.OneBlack.Coefficient

/-!
# Coefficient functions and actions

On `B_w` with one black strand the coefficient of the diagrams from `q` at the bottom to `p` at
the top with `n` units is `coefficient`. It is zero from the weights on the left of `p` on. The
crossings of the black strand with a red one shift it.

## Main definitions

* `FurtherTheory.Webster.coefficient`: the coefficient functions.
* `FurtherTheory.Webster.IsDiagram`: an element is the class of a diagram with given places and
  units.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open KLR.BraidingBimoduleSanity (exponent exponent_append)
open KLR.StendhalTriple (onePos onePos_step pos_onePos onePos_injective)
open KLR.TensorProductAlgebra (lamSum lamSum_succ)
open StendhalAlgebra (Gen genTop genBottom idemAt dotAt upAt downAt)

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I} {i : I}

/-- A generating diagram as an element of `T^λ`. -/
abbrev genClass (g : Gen lam ν) : TensorProductAlgebra Q lam ν :=
  TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))

open Classical in
/-- A generating diagram at the top is put over a stack that ends where it begins. -/
theorem genClass_smul_stackClass (g : Gen lam ν) (a b : StendhalTriple lam ν)
    (D : List (Piece lam ν)) :
    genClass Q g • stackClass w Q (a, D, b) =
      if b = genBottom g then
        stackClass w Q (a, (genPieces lam g).map Sum.inl ++ D, genTop g) else 0 := by
  refine (FloerLinks.Webster.gen_smul_braidingClass Q g _).trans ?_
  rw [rawGen, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

open Classical in
/-- A generating diagram at the bottom is put under a stack that begins where it ends. -/
theorem op_genClass_smul_stackClass (g : Gen (lam ∘ ⇑w⁻¹) ν) (a b : StendhalTriple lam ν)
    (D : List (Piece lam ν)) :
    MulOpposite.op (genClass Q g) • stackClass w Q (a, D, b) =
      if a = (genTop g).relabel lam then
        stackClass w Q ((genBottom g).relabel lam, D ++ (genPieces lam g).map Sum.inl, b)
      else 0 := by
  refine (FloerLinks.Webster.op_gen_smul_braidingClass Q g _).trans ?_
  rw [rawGenBottom, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero]

variable {Q} in
/-- Linear maps on `B_w` that agree on the stacks are equal. -/
theorem braidingBimodule_hom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : BraidingBimodule Q lam w ν →ₗ[k] M}
    (h : ∀ a D b, IsStack D a b → IsReducedFor w D →
      f (stackClass w Q (a, D, b)) = g (stackClass w Q (a, D, b))) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := FloerLinks.Webster.braidingClass_surjective Q x
  induction y using WStendhalModule.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul x c =>
    obtain ⟨D, h1, h2, h3⟩ := FloerLinks.Webster.exists_of_eq_toSpan (k := k) x
    rw [map_smul, map_smul, map_smul, h3]
    exact congrArg (c • ·) (h _ D _ h1 h2)

/-- An element of `T^λ` at the top, as a linear map. -/
def topMul (a : TensorProductAlgebra Q lam ν) :
    BraidingBimodule Q lam w ν →ₗ[k] BraidingBimodule Q lam w ν where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' r x := BraidingBimodule.top_smul_comm r a x

section Coefficient

variable (lam w i) in
/-- The coefficient of the diagrams from `q` at the bottom to `p` at the top with `n` units, zero
where these diagrams vanish. -/
def coefficient (p q n : ℕ) : BraidingBimodule Q lam w ({i} : Multiset I) →ₗ[k] k :=
  if h : p ≤ l ∧ q ≤ l ∧ n < lamSum lam i p then
    (exists_coefficient Q lam w h.1 h.2.1 h.2.2).choose
  else 0

/-- Its value on a stack. -/
theorem coefficient_stackClass {a b : StendhalTriple lam ({i} : Multiset I)}
    {D : List (Piece lam ({i} : Multiset I))} (h1 : IsStack D a b) (h2 : IsReducedFor w D)
    (p q n : ℕ) :
    coefficient Q lam w i p q n (stackClass w Q (a, D, b)) =
      if b.pos = p ∧ a.pos = q ∧ exponent i 1 D = n ∧ n < lamSum lam i p then 1 else 0 := by
  unfold coefficient
  split_ifs with h h3 h3
  · exact ((exists_coefficient Q lam w h.1 h.2.1 h.2.2).choose_spec a D b h1 h2).trans
      (if_pos ⟨h3.1, h3.2.1, h3.2.2.1⟩)
  · exact ((exists_coefficient Q lam w h.1 h.2.1 h.2.2).choose_spec a D b h1 h2).trans
      (if_neg fun h4 => h3 ⟨h4.1, h4.2.1, h4.2.2, h.2.2⟩)
  · exact absurd ⟨h3.1 ▸ b.pos_le, h3.2.1 ▸ a.pos_le, h3.2.2.2⟩ h
  · rfl

variable {Q}

/-- An element of `B_w` is the class of a diagram in which the black strand goes from the place
`q` at the bottom to the place `p` at the top, with `n` units. -/
def IsDiagram (p q n : ℕ) (x : BraidingBimodule Q lam w ({i} : Multiset I)) : Prop :=
  ∃ D, IsStack D (onePos lam i q) (onePos lam i p) ∧ IsReducedFor w D ∧ exponent i 1 D = n ∧
    stackClass w Q (onePos lam i q, D, onePos lam i p) = x

/-- The coefficients of a diagram. -/
theorem IsDiagram.coefficient_eq {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) (hp : p ≤ l) (hq : q ≤ l) (p' q' n' : ℕ) :
    coefficient Q lam w i p' q' n' x =
      if p = p' ∧ q = q' ∧ n = n' ∧ n' < lamSum lam i p' then 1 else 0 := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  rw [coefficient_stackClass Q h1 h2, pos_onePos hp, pos_onePos hq]

/-- A diagram below the required units has no coefficient. -/
theorem coefficient_eq_zero_of_lt {p q n : ℕ} (h : n < crossedWeight lam w i p q)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) : coefficient Q lam w i p q n x = 0 := by
  refine LinearMap.congr_fun (braidingBimodule_hom_ext (g := 0) fun a D b h1 h2 => ?_) x
  rw [coefficient_stackClass Q h1 h2, if_neg, LinearMap.zero_apply]
  rintro ⟨rfl, rfl, rfl, -⟩
  exact absurd (crossedWeight_le_exponent h1 h2) (by omega)

/-- From the weights on the left on there is no coefficient. -/
theorem coefficient_eq_zero_of_le {p q n : ℕ} (h : lamSum lam i p ≤ n)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) : coefficient Q lam w i p q n x = 0 := by
  refine LinearMap.congr_fun (f := coefficient Q lam w i p q n) (g := 0) (dif_neg ?_) x
  exact fun h' => absurd h'.2.2 (by omega)

variable (Q) in
/-- The crossing to the left as a generating diagram. -/
theorem mk_upAt {r : ℕ} (hr : r < l) : TensorProductAlgebra.mk Q lam (upAt Q lam i r) =
    genClass Q (Sum3.in₂ (Sum3.in₁ ⟨(⟨r, hr⟩, onePos lam i (r + 1), onePos lam i r),
      onePos_step hr⟩) : Gen lam ({i} : Multiset I)) :=
  congrArg _ (dif_pos hr)

variable (Q) in
/-- The crossing to the right as a generating diagram. -/
theorem mk_downAt {r : ℕ} (hr : r < l) : TensorProductAlgebra.mk Q lam (downAt Q lam i r) =
    genClass Q (Sum3.in₂ (Sum3.in₂ ⟨(⟨r, hr⟩, onePos lam i (r + 1), onePos lam i r),
      onePos_step hr⟩) : Gen lam ({i} : Multiset I)) :=
  congrArg _ (dif_pos hr)

variable (i) in
/-- The piece in which the black strand crosses the red strand `r` to the left. -/
def leftPiece {r : ℕ} (hr : r < l) : Piece lam ({i} : Multiset I) :=
  Sum.inl (StendhalDiagram.left ⟨r, hr⟩ (onePos lam i (r + 1)) (onePos lam i r))

variable (i) in
/-- The piece in which the black strand crosses the red strand `r` to the right. -/
def rightPiece {r : ℕ} (hr : r < l) : Piece lam ({i} : Multiset I) :=
  Sum.inl (StendhalDiagram.right ⟨r, hr⟩ (onePos lam i (r + 1)) (onePos lam i r))

variable (lam i) in
/-- The piece with a dot on the black strand in the place `r`. -/
def dotPiece (r : ℕ) : Piece lam ({i} : Multiset I) :=
  Sum.inl (StendhalDiagram.dot ⟨0, by simp⟩ (onePos lam i r))

section Stacks

variable (Q) (a : StendhalTriple lam ({i} : Multiset I)) (D : List (Piece lam ({i} : Multiset I)))

/-- A crossing to the left over a stack. -/
theorem upAt_smul_stackClass {r : ℕ} (hr : r < l) :
    TensorProductAlgebra.mk Q lam (upAt Q lam i r) • stackClass w Q (a, D, onePos lam i (r + 1)) =
      stackClass w Q (a, leftPiece i hr :: D, onePos lam i r) := by
  rw [mk_upAt Q hr]
  exact (genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

/-- A crossing to the right over a stack. -/
theorem downAt_smul_stackClass {r : ℕ} (hr : r < l) :
    TensorProductAlgebra.mk Q lam (downAt Q lam i r) • stackClass w Q (a, D, onePos lam i r) =
      stackClass w Q (a, rightPiece i hr :: D, onePos lam i (r + 1)) := by
  rw [mk_downAt Q hr]
  exact (genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

/-- A dot over a stack. -/
theorem dotAt_smul_stackClass (r : ℕ) :
    TensorProductAlgebra.mk Q lam (dotAt Q lam i r) • stackClass w Q (a, D, onePos lam i r) =
      stackClass w Q (a, dotPiece lam i r :: D, onePos lam i r) :=
  (genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

/-- A crossing to the left under a stack. -/
theorem op_upAt_smul_stackClass {r : ℕ} (hr : r < l) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) (upAt Q (lam ∘ ⇑w⁻¹) i r)) •
        stackClass w Q (onePos lam i r, D, a) =
      stackClass w Q (onePos lam i (r + 1), D ++ [leftPiece i hr], a) := by
  rw [mk_upAt Q hr]
  exact (op_genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

/-- A crossing to the right under a stack. -/
theorem op_downAt_smul_stackClass {r : ℕ} (hr : r < l) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) (downAt Q (lam ∘ ⇑w⁻¹) i r)) •
        stackClass w Q (onePos lam i (r + 1), D, a) =
      stackClass w Q (onePos lam i r, D ++ [rightPiece i hr], a) := by
  rw [mk_downAt Q hr]
  exact (op_genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

/-- A dot under a stack. -/
theorem op_dotAt_smul_stackClass (r : ℕ) :
    MulOpposite.op (TensorProductAlgebra.mk Q (lam ∘ ⇑w⁻¹) (dotAt Q (lam ∘ ⇑w⁻¹) i r)) •
        stackClass w Q (onePos lam i r, D, a) =
      stackClass w Q (onePos lam i r, D ++ [dotPiece lam i r], a) :=
  (op_genClass_smul_stackClass Q _ _ _ _).trans (if_pos rfl)

end Stacks

/-- The place of a triple. -/
theorem eq_onePos_iff {m : ℕ} (hm : m ≤ l) (b : StendhalTriple lam ({i} : Multiset I)) :
    b = onePos lam i m ↔ b.pos = m :=
  ⟨fun h => h ▸ pos_onePos hm, fun h => b.eq_onePos.trans (congrArg _ h)⟩

variable (Q) in
/-- The coefficients of a generating diagram over a stack. -/
theorem coefficient_genClass_smul (g : Gen lam ({i} : Multiset I))
    {a b : StendhalTriple lam ({i} : Multiset I)} {D : List (Piece lam ({i} : Multiset I))}
    (h1 : IsStack D a b) (h2 : IsReducedFor w D) (p q n : ℕ) :
    coefficient Q lam w i p q n (genClass Q g • stackClass w Q (a, D, b)) =
      if b.pos = (genBottom g).pos ∧ (genTop g).pos = p ∧ a.pos = q ∧
        exponent i 1 ((genPieces lam g).map Sum.inl) + exponent i 1 D = n ∧
          n < lamSum lam i p then 1 else 0 := by
  classical
  rw [genClass_smul_stackClass]
  have e : b = genBottom g ↔ b.pos = (genBottom g).pos :=
    ⟨congrArg _, fun h => b.eq_onePos.trans ((congrArg _ h).trans (genBottom g).eq_onePos.symm)⟩
  by_cases hb : b = genBottom g
  · subst hb
    rw [if_pos rfl, coefficient_stackClass Q ((isStack_genPieces lam g).append h1)
      (h2.black_append _), exponent_append, redPerm_map_inl, one_mul]
    exact if_congr (by simp) rfl rfl
  · rw [if_neg hb, map_zero, if_neg fun h => hb (e.2 h.1)]

variable (Q) in
/-- A linear combination of coefficients that is right on stacks is the coefficient under a
generating diagram. -/
theorem coefficient_genClass_smul_eq (g : Gen lam ({i} : Multiset I)) (p q n : ℕ)
    (f : BraidingBimodule Q lam w ({i} : Multiset I) →ₗ[k] k)
    (h : ∀ a D b, IsStack D a b → IsReducedFor w D → f (stackClass w Q (a, D, b)) =
      if b.pos = (genBottom g).pos ∧ (genTop g).pos = p ∧ a.pos = q ∧
        exponent i 1 ((genPieces lam g).map Sum.inl) + exponent i 1 D = n ∧
          n < lamSum lam i p then 1 else 0)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) :
    coefficient Q lam w i p q n (genClass Q g • x) = f x :=
  LinearMap.congr_fun (f := (coefficient Q lam w i p q n).comp (topMul Q _)) (g := f)
    (braidingBimodule_hom_ext fun a D b h1 h2 =>
      (coefficient_genClass_smul Q g h1 h2 p q n).trans (h a D b h1 h2).symm) x

/-- Coefficients under an idempotent. -/
theorem coefficient_idem {r : ℕ} (hr : r ≤ l) (p q n : ℕ)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) :
    coefficient Q lam w i p q n (TensorProductAlgebra.idem Q lam (onePos lam i r) • x) =
      if p = r then coefficient Q lam w i p q n x else 0 := by
  refine (coefficient_genClass_smul_eq Q (Sum3.in₀ (onePos lam i r) : Gen lam ({i} : Multiset I))
    p q n (if p = r then coefficient Q lam w i p q n else 0) (fun a D b h1 h2 => ?_) x).trans
      (by split_ifs <;> rfl)
  change _ = if b.pos = (onePos lam i r).pos ∧ (onePos lam i r).pos = p ∧ a.pos = q ∧
    0 + exponent i 1 D = n ∧ n < lamSum lam i p then 1 else 0
  rw [pos_onePos hr, zero_add]
  split_ifs with h3 h4 h4
  · rw [coefficient_stackClass Q h1 h2, if_pos ⟨h4.1.trans h4.2.1, h4.2.2⟩]
  · rw [coefficient_stackClass Q h1 h2, if_neg fun h => h4 ⟨h.1.trans h3, h3.symm, h.2⟩]
  · exact absurd h4.2.1.symm h3
  · rfl

/-- Coefficients under a crossing to the left. -/
theorem coefficient_upAt {r : ℕ} (hr : r < l) (p q n : ℕ)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) :
    coefficient Q lam w i p q n (TensorProductAlgebra.mk Q lam (upAt Q lam i r) • x) =
      if p = r ∧ n < lamSum lam i r then coefficient Q lam w i (r + 1) q n x else 0 := by
  rw [mk_upAt Q hr]
  refine (coefficient_genClass_smul_eq Q _ p q n
    (if p = r ∧ n < lamSum lam i r then coefficient Q lam w i (r + 1) q n else 0)
    (fun a D b h1 h2 => ?_) x).trans (by split_ifs <;> rfl)
  change _ = if b.pos = (onePos lam i (r + 1)).pos ∧ (onePos lam i r).pos = p ∧ a.pos = q ∧
    0 + 0 + exponent i 1 D = n ∧ n < lamSum lam i p then 1 else 0
  rw [pos_onePos hr, pos_onePos hr.le, zero_add, zero_add]
  have hmono := TensorProductAlgebra.lamSum_mono lam i (show r ≤ r + 1 by omega)
  split_ifs with h3 h4 h4
  · rw [coefficient_stackClass Q h1 h2, if_pos ⟨h4.1, h4.2.2.1, h4.2.2.2.1, by omega⟩]
  · rw [coefficient_stackClass Q h1 h2,
      if_neg fun h => h4 ⟨h.1, h3.1.symm, h.2.1, h.2.2.1, h3.1 ▸ h3.2⟩]
  · exact absurd ⟨h4.2.1.symm, h4.2.1 ▸ h4.2.2.2.2⟩ h3
  · rfl

/-- Coefficients under a crossing to the right. -/
theorem coefficient_downAt {r : ℕ} (hr : r < l) (p q n : ℕ)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) :
    coefficient Q lam w i p q n (TensorProductAlgebra.mk Q lam (downAt Q lam i r) • x) =
      if p = r + 1 ∧ lam ⟨r, hr⟩ i ≤ n then
        coefficient Q lam w i r q (n - lam ⟨r, hr⟩ i) x else 0 := by
  rw [mk_downAt Q hr]
  refine (coefficient_genClass_smul_eq Q _ p q n
    (if p = r + 1 ∧ lam ⟨r, hr⟩ i ≤ n then
      coefficient Q lam w i r q (n - lam ⟨r, hr⟩ i) else 0)
    (fun a D b h1 h2 => ?_) x).trans (by split_ifs <;> rfl)
  change _ = if b.pos = (onePos lam i r).pos ∧ (onePos lam i (r + 1)).pos = p ∧ a.pos = q ∧
    lam ⟨r, hr⟩ i + 0 + exponent i 1 D = n ∧ n < lamSum lam i p then 1 else 0
  rw [pos_onePos hr, pos_onePos hr.le, add_zero]
  have hs := lamSum_succ lam i hr
  split_ifs with h3 h4 h4
  · have h5 := h4.2.2.2.2
    rw [h3.1] at h5
    rw [coefficient_stackClass Q h1 h2, if_pos ⟨h4.1, h4.2.2.1, by omega, by omega⟩]
  · rw [coefficient_stackClass Q h1 h2, if_neg fun h =>
      h4 ⟨h.1, h3.1.symm, h.2.1, by omega, by rw [h3.1]; omega⟩]
  · exact absurd ⟨h4.2.1.symm, by omega⟩ h3
  · rfl

section Diagram

variable {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)} (h : IsDiagram p q n x)
include h

/-- An idempotent over a diagram. -/
theorem IsDiagram.idem_smul (hp : p ≤ l) {r : ℕ} (hr : r ≤ l) :
    TensorProductAlgebra.idem Q lam (onePos lam i r) • x = if r = p then x else 0 := by
  classical
  obtain ⟨D, -, -, -, rfl⟩ := h
  refine (genClass_smul_stackClass Q (Sum3.in₀ (onePos lam i r)) _ _ D).trans ?_
  by_cases e : r = p
  · subst e
    exact (if_pos rfl).trans (if_pos rfl).symm
  · rw [if_neg e]
    exact if_neg fun h => e ((eq_onePos_iff hr _).1 h ▸ pos_onePos hp)

/-- An idempotent under a diagram. -/
theorem IsDiagram.op_idem_smul (hq : q ≤ l) {r : ℕ} (hr : r ≤ l) :
    MulOpposite.op (TensorProductAlgebra.idem Q (lam ∘ ⇑w⁻¹) (onePos (lam ∘ ⇑w⁻¹) i r)) • x =
      if r = q then x else 0 := by
  classical
  obtain ⟨D, -, -, -, rfl⟩ := h
  refine (op_genClass_smul_stackClass Q (Sum3.in₀ (onePos (lam ∘ ⇑w⁻¹) i r)) _ _ D).trans ?_
  by_cases e : r = q
  · subst e
    refine (if_pos rfl).trans (Eq.trans ?_ (if_pos rfl).symm)
    exact congrArg (fun E => stackClass w Q (onePos lam i r, E, onePos lam i p)) (List.append_nil D)
  · rw [if_neg e]
    exact if_neg fun h => e ((eq_onePos_iff (lam := lam) hr _).1 h ▸ pos_onePos hq)

/-- A dot elsewhere over a diagram. -/
theorem IsDiagram.dotAt_smul_eq_zero (hp : p ≤ l) {r : ℕ} (hr : r ≤ l) (hrp : r ≠ p) :
    TensorProductAlgebra.mk Q lam (dotAt Q lam i r) • x = 0 := by
  rw [← StendhalAlgebra.dotAt_mul_idemAt, map_mul, BraidingBimodule.top_mul_smul]
  exact (congrArg _ ((h.idem_smul hp hr).trans (if_neg hrp))).trans (smul_zero _)

/-- A crossing elsewhere over a diagram. -/
theorem IsDiagram.upAt_smul_eq_zero (hp : p ≤ l) {r : ℕ} (hr : r < l) (hrp : r + 1 ≠ p) :
    TensorProductAlgebra.mk Q lam (upAt Q lam i r) • x = 0 := by
  rw [← StendhalAlgebra.upAt_mul_idemAt, map_mul, BraidingBimodule.top_mul_smul]
  exact (congrArg _ ((h.idem_smul hp hr).trans (if_neg hrp))).trans (smul_zero _)

/-- A crossing elsewhere over a diagram. -/
theorem IsDiagram.downAt_smul_eq_zero (hp : p ≤ l) {r : ℕ} (hr : r < l) (hrp : r ≠ p) :
    TensorProductAlgebra.mk Q lam (downAt Q lam i r) • x = 0 := by
  rw [← StendhalAlgebra.downAt_mul_idemAt, map_mul, BraidingBimodule.top_mul_smul]
  exact (congrArg _ ((h.idem_smul hp hr.le).trans (if_neg hrp))).trans (smul_zero _)

end Diagram

/-- A crossing to the left over a diagram keeps the units. -/
theorem IsDiagram.upAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram (p + 1) q n x) (hp : p < l) :
    IsDiagram p q n (TensorProductAlgebra.mk Q lam (upAt Q lam i p) • x) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  exact ⟨leftPiece i hp :: D, ⟨onePos_step hp, rfl, h1⟩, h2.black_append [_],
    (zero_add _).trans rfl, (upAt_smul_stackClass Q _ D hp).symm⟩

/-- A crossing to the right over a diagram adds the weight of the red strand. -/
theorem IsDiagram.downAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) (hp : p < l) :
    IsDiagram (p + 1) q (lam ⟨p, hp⟩ i + n)
      (TensorProductAlgebra.mk Q lam (downAt Q lam i p) • x) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  exact ⟨rightPiece i hp :: D, ⟨onePos_step hp, rfl, h1⟩, h2.black_append [_], rfl,
    (downAt_smul_stackClass Q _ D hp).symm⟩

/-- A dot over a diagram adds a unit. -/
theorem IsDiagram.dotAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (h : IsDiagram p q n x) :
    IsDiagram p q (1 + n) (TensorProductAlgebra.mk Q lam (dotAt Q lam i p) • x) := by
  obtain ⟨D, h1, h2, rfl, rfl⟩ := h
  exact ⟨dotPiece lam i p :: D, ⟨trivial, rfl, h1⟩, h2.black_append [_], rfl,
    (dotAt_smul_stackClass Q _ D p).symm⟩

/-- A double crossing over a diagram gives dots. -/
theorem upAt_smul_downAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (hp : p < l) (h : IsDiagram p q n x) :
    TensorProductAlgebra.mk Q lam (upAt Q lam i p) •
        TensorProductAlgebra.mk Q lam (downAt Q lam i p) • x =
      TensorProductAlgebra.mk Q lam (dotAt Q lam i p ^ lam ⟨p, hp⟩ i) • x := by
  rw [← BraidingBimodule.top_mul_smul, ← map_mul, StendhalAlgebra.upAt_mul_downAt _ _ _ hp, map_mul,
    BraidingBimodule.top_mul_smul]
  exact congrArg _ ((h.idem_smul hp.le hp.le).trans (if_pos rfl))

/-- A double crossing over a diagram gives dots. -/
theorem downAt_smul_upAt_smul {p q n : ℕ} {x : BraidingBimodule Q lam w ({i} : Multiset I)}
    (hp : p < l) (h : IsDiagram (p + 1) q n x) :
    TensorProductAlgebra.mk Q lam (downAt Q lam i p) •
        TensorProductAlgebra.mk Q lam (upAt Q lam i p) • x =
      TensorProductAlgebra.mk Q lam (dotAt Q lam i (p + 1) ^ lam ⟨p, hp⟩ i) • x := by
  rw [← BraidingBimodule.top_mul_smul, ← map_mul, StendhalAlgebra.downAt_mul_upAt _ _ _ hp, map_mul,
    BraidingBimodule.top_mul_smul]
  exact congrArg _ ((h.idem_smul hp hp).trans (if_pos rfl))

variable (Q) in
/-- The generating diagrams with one black strand. -/
theorem genClass_cases (g : Gen lam ({i} : Multiset I)) :
    (∃ r ≤ l, genClass Q g = TensorProductAlgebra.idem Q lam (onePos lam i r)) ∨
    (∃ r ≤ l, genClass Q g = TensorProductAlgebra.mk Q lam (dotAt Q lam i r)) ∨
    (∃ r < l, genClass Q g = TensorProductAlgebra.mk Q lam (upAt Q lam i r)) ∨
    ∃ r < l, genClass Q g = TensorProductAlgebra.mk Q lam (downAt Q lam i r) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨r, s, t⟩, h⟩ | ⟨⟨r, s, t⟩, h⟩
  · exact Or.inl ⟨s.pos, s.pos_le, congrArg (TensorProductAlgebra.idem Q lam) s.eq_onePos⟩
  · refine Or.inr (Or.inl ⟨s.pos, s.pos_le, ?_⟩)
    rw [dotAt, ← s.eq_onePos, StendhalAlgebra.strand_eq i ⟨0, by simp⟩ a]
    rfl
  · exact absurd a.isLt (by simp)
  all_goals
    change s.Step r t at h
    obtain rfl : s = onePos lam i (r + 1) := s.eq_onePos.trans (congrArg _ h.pos_eq.1)
    obtain rfl : t = onePos lam i r := t.eq_onePos.trans (congrArg _ h.pos_eq.2)
  · exact Or.inr (Or.inr (Or.inl ⟨r, r.isLt, (mk_upAt Q r.isLt).symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, r.isLt, (mk_downAt Q r.isLt).symm⟩))

end Coefficient

end FurtherTheory.Webster

end
