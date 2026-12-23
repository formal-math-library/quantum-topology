import Canon.Lemmas.SSet.Cochain
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Descent of cochains along a surjective map of simplicial sets

A cocycle of the base of a surjective map `q : Y ⟶ Y'` whose pullback to `Y` is a coboundary need
not be one.  It is one if the fibre powers `Y ×_{Y'} Y ×_{Y'} ⋯`, relative to the sequences with two
equal neighbours, have no cohomology below its degree (`SSet.exists_coboundary_eq_of_pull`).  All
cochains may be taken relative to a subcomplex of the base.

The cochains of the fibre powers form a double complex: besides the coboundary there is the
alternating sum over the omissions of one entry (`SSet.fibrePower.diff`), and the latter is exact.

## Main definitions and results

* `SSet.IsAcyclicBelow`: the relative cohomology vanishes below a degree.
* `SSet.fibrePower`, `SSet.fibrePower.fatDiagonal`: the fibre powers and the sequences with two
  equal neighbours or over the given subcomplex.
* `SSet.exists_coboundary_eq_of_pull`: descent.
-/

universe u

open CategoryTheory Simplicial Opposite

/-! ### Omitting an entry of a sequence -/

/-- Omitting either of two equal neighbours gives the same sequence. -/
theorem Fin.apply_succAbove_eq {α : Type*} {s : ℕ} {y : Fin (s + 2) → α} {a : Fin (s + 1)}
    (h : y a.castSucc = y a.succ) (j : Fin (s + 1)) :
    y (a.castSucc.succAbove j) = y (a.succ.succAbove j) := by
  obtain rfl | hj := eq_or_ne j a
  · rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, h]
  obtain hj | hj := lt_or_gt_of_ne hj
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa),
      Fin.succAbove_of_castSucc_lt _ _ (by simpa using hj.le)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using hj.le),
      Fin.succAbove_of_le_castSucc _ _ (by simpa using hj)]

/-- Two neighbours stay neighbours when another entry is omitted. -/
theorem Fin.exists_succAbove_castSucc_eq {s : ℕ} {i : Fin (s + 2)} {a : Fin (s + 1)}
    (h : i ≠ a.castSucc) (h' : i ≠ a.succ) :
    ∃ b : Fin s, i.succAbove b.castSucc = a.castSucc ∧ i.succAbove b.succ = a.succ := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h h'
  have hi := i.2
  have ha := a.2
  obtain hl | hl := lt_or_gt_of_ne h
  · refine ⟨⟨a - 1, by omega⟩, ?_, ?_⟩ <;>
    · simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega
  · refine ⟨⟨a, by omega⟩, ?_, ?_⟩ <;>
    · simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega

namespace SSet

variable {M : Type u} [AddCommGroup M]

/-- The coboundary of a sum. -/
theorem coboundary_add {X : SSet.{u}} {t : ℕ} (f g : X _⦋t⦌ → M) :
    coboundary (f + g) = coboundary f + coboundary g := (coboundaryHom X t).map_add f g

/-- The coboundary of a difference. -/
theorem coboundary_sub {X : SSet.{u}} {t : ℕ} (f g : X _⦋t⦌ → M) :
    coboundary (f - g) = coboundary f - coboundary g := (coboundaryHom X t).map_sub f g

/-! ### Relative cohomology -/

/-- A cochain is a coboundary relative to the subcomplex `Z` if it is the coboundary of a cochain
that vanishes on `Z`; in degree zero, if it is zero. -/
def IsRelCoboundary {X : SSet.{u}} (Z : X.Subcomplex) {t : ℕ} (f : X _⦋t⦌ → M) : Prop :=
  match t, f with
  | 0, f => f = 0
  | _ + 1, f => ∃ g, (∀ x ∈ Z.obj _, g x = 0) ∧ coboundary g = f

variable (M) in
/-- The cohomology relative to `Z` vanishes below the degree `r`: the cocycles of these degrees that
vanish on `Z` are relative coboundaries. -/
def IsAcyclicBelow {X : SSet.{u}} (Z : X.Subcomplex) (r : ℕ) : Prop :=
  ∀ ⦃t : ℕ⦄, t < r → ∀ f : X _⦋t⦌ → M, (∀ x ∈ Z.obj _, f x = 0) → coboundary f = 0 →
    IsRelCoboundary Z f

/-- Vanishing below a degree implies vanishing below the smaller ones. -/
theorem IsAcyclicBelow.mono {X : SSet.{u}} {Z : X.Subcomplex} {r r' : ℕ}
    (h : IsAcyclicBelow M Z r') (hr : r ≤ r') : IsAcyclicBelow M Z r :=
  fun _ ht => h (ht.trans_le hr)

/-- The vanishing of relative cohomology passes to retracts of pairs. -/
theorem IsAcyclicBelow.of_retract {X Y : SSet.{u}} {Z : X.Subcomplex} {W : Y.Subcomplex} {r : ℕ}
    (h : IsAcyclicBelow M W r) (φ : X ⟶ Y) (ψ : Y ⟶ X) (hφψ : φ ≫ ψ = 𝟙 X)
    (hφ : ∀ k, ∀ x ∈ Z.obj k, φ.app k x ∈ W.obj k) (hψ : ∀ k, ∀ y ∈ W.obj k, ψ.app k y ∈ Z.obj k) :
    IsAcyclicBelow M Z r := by
  intro t ht f hf hd
  have h' := h ht (pullCochain ψ f) (fun y hy => hf _ (hψ _ y hy))
    (by rw [coboundary_pullCochain, hd]; rfl)
  have e : pullCochain φ (pullCochain ψ f) = f := by rw [← pullCochain_comp, hφψ, pullCochain_id]
  cases t with
  | zero => exact e.symm.trans (congrArg (pullCochain φ) h')
  | succ t =>
    obtain ⟨g, hg, hd'⟩ := h'
    exact ⟨pullCochain φ g, fun x hx => hg _ (hφ _ x hx), by
      rw [coboundary_pullCochain, hd', e]⟩

/-- The coboundary of a cochain that vanishes on a subcomplex vanishes there. -/
theorem coboundary_eq_zero_of_mem {X : SSet.{u}} {Z : X.Subcomplex} {t : ℕ} {f : X _⦋t⦌ → M}
    (hf : ∀ x ∈ Z.obj _, f x = 0) (x : X _⦋t + 1⦌) (hx : x ∈ Z.obj _) : coboundary f x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rw [show f (X.δ j x) = 0 from hf _ (Z.map (SimplexCategory.δ j).op hx), smul_zero]

/-! ### The fibre powers -/

/-- The simplicial set of the finite sequences of points in one fibre of a map of sets. -/
def sequenceSpace {S T : Type u} (π : S → T) : SSet.{u} where
  obj k := {y : Fin (k.unop.len + 1) → S // ∀ i, π (y i) = π (y 0)}
  map θ := TypeCat.ofHom fun y => ⟨fun i => y.1 (θ.unop.toOrderHom i), fun i => by
    rw [y.2, y.2 (θ.unop.toOrderHom 0)]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Y Y' : SSet.{u}}

/-- The fibre power of a map of simplicial sets: the sequences of `s + 1` simplices that lie over
one simplex of the base. -/
def fibrePower (q : Y ⟶ Y') (s : ℕ) : SSet.{u} where
  obj k := {y : Fin (s + 1) → Y.obj k // ∀ i, q.app k (y i) = q.app k (y 0)}
  map θ := TypeCat.ofHom fun y => ⟨fun i => Y.map θ (y.1 i), fun i => by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, y.2]⟩
  map_id k := by
    ext y
    simp
  map_comp θ θ' := by
    ext y
    simp

variable {q : Y ⟶ Y'}

namespace fibrePower

/-- The entry of index `i`. -/
def eval {s : ℕ} (i : Fin (s + 1)) : fibrePower q s ⟶ Y where
  app _ := TypeCat.ofHom fun y => y.1 i
  naturality _ _ _ := rfl

/-- The entries lie over one simplex of the base. -/
@[reassoc]
theorem eval_comp {s : ℕ} (i : Fin (s + 1)) :
    (eval i : fibrePower q s ⟶ Y) ≫ q = eval 0 ≫ q :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun y => y.2 i)

/-- The sequence without the entry of index `i`. -/
def erase {s : ℕ} {k : SimplexCategoryᵒᵖ} (i : Fin (s + 2)) (y : (fibrePower q (s + 1)).obj k) :
    (fibrePower q s).obj k :=
  ⟨fun j => y.1 (i.succAbove j), fun j => by rw [y.2, y.2 (i.succAbove 0)]⟩

/-- The sequence with one more entry in front. -/
def cons {s : ℕ} {k : SimplexCategoryᵒᵖ} (x : Y.obj k) (y : (fibrePower q s).obj k)
    (h : q.app k x = q.app k (y.1 0)) : (fibrePower q (s + 1)).obj k :=
  ⟨Fin.cons x y.1, fun i => by
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rfl
    · rw [Fin.cons_succ, Fin.cons_zero, h, y.2]⟩

/-- Omitting the new entry gives the sequence back. -/
theorem erase_zero_cons {s : ℕ} {k : SimplexCategoryᵒᵖ} (x : Y.obj k) (y : (fibrePower q s).obj k)
    (h : q.app k x = q.app k (y.1 0)) : erase 0 (cons x y h) = y :=
  Subtype.ext (funext fun j => by
    change (Fin.cons x y.1 : Fin (s + 2) → Y.obj k) (Fin.succAbove 0 j) = _
    rw [Fin.succAbove_zero, Fin.cons_succ])

/-- Omitting an old entry commutes with the new entry. -/
theorem erase_succ_cons {s : ℕ} {k : SimplexCategoryᵒᵖ} (x : Y.obj k)
    (y : (fibrePower q (s + 1)).obj k) (h : q.app k x = q.app k (y.1 0)) (i : Fin (s + 2)) :
    erase i.succ (cons x y h) = cons x (erase i y) (h.trans (y.2 _).symm) :=
  Subtype.ext (funext fun j => by
    change (Fin.cons x y.1 : Fin (s + 3) → Y.obj k) (i.succ.succAbove j) =
      (Fin.cons x fun j => y.1 (i.succAbove j) : Fin (s + 2) → Y.obj k) j
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ j
    · rw [Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
    · rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ])

/-- Omitting the first entry, as a map of simplicial sets. -/
def tail {s : ℕ} : fibrePower q (s + 1) ⟶ fibrePower q s where
  app _ := TypeCat.ofHom (erase 0)
  naturality _ _ _ := rfl

/-- Without the first entry the second is the first. -/
@[reassoc]
theorem tail_eval {s : ℕ} : (tail : fibrePower q (s + 1) ⟶ _) ≫ eval 0 = eval 1 := rfl

/-- A new entry in front, for a family of sequences. -/
def consHom {W : SSet.{u}} {s : ℕ} (x : W ⟶ Y) (f : W ⟶ fibrePower q s)
    (h : x ≫ q = f ≫ eval 0 ≫ q) : W ⟶ fibrePower q (s + 1) where
  app k := TypeCat.ofHom fun w => cons (x.app k w) (f.app k w)
    (congrArg (fun φ : W ⟶ Y' => φ.app k w) h)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => Subtype.ext (funext fun i => ?_)
    change (Fin.cons (x.app k' (W.map θ w)) (f.app k' (W.map θ w)).1 : Fin (s + 2) → Y.obj k') i =
      Y.map θ ((Fin.cons (x.app k w) (f.app k w).1 : Fin (s + 2) → Y.obj k) i)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl

/-! ### The alternating sum over the omissions -/

/-- The alternating sum of a cochain over the sequences with one entry omitted. -/
def diff {s t : ℕ} (f : (fibrePower q s) _⦋t⦌ → M) : (fibrePower q (s + 1)) _⦋t⦌ → M :=
  fun y => ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • f (erase i y)

/-- The alternating sum over the omissions squares to zero: it is the coboundary of the simplicial
set of the sequences in one fibre. -/
theorem diff_diff {s t : ℕ} (f : (fibrePower q s) _⦋t⦌ → M) : diff (diff f) = 0 :=
  coboundary_coboundary (X := sequenceSpace (q.app (op ⦋t⦌))) (n := s) f

/-- The alternating sum of a difference. -/
theorem diff_sub {s t : ℕ} (f g : (fibrePower q s) _⦋t⦌ → M) : diff (f - g) = diff f - diff g :=
  coboundary_sub (X := sequenceSpace (q.app (op ⦋t⦌))) (t := s) f g

/-- The alternating sum commutes with the coboundary. -/
theorem coboundary_diff {s t : ℕ} (f : (fibrePower q s) _⦋t⦌ → M) :
    coboundary (diff f) = diff (coboundary f) := by
  funext y
  simp only [coboundary, diff, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The sequences with two equal neighbours and those over a subcomplex of the base. -/
def fatDiagonal (Z : Y'.Subcomplex) (s : ℕ) : (fibrePower q s).Subcomplex where
  obj k := {y | (∃ i : Fin s, y.1 i.castSucc = y.1 i.succ) ∨ q.app k (y.1 0) ∈ Z.obj k}
  map {k k'} θ y hy := hy.imp (fun ⟨i, hi⟩ => ⟨i, congrArg (Y.map θ) hi⟩) fun h => by
    change q.app k' (Y.map θ (y.1 0)) ∈ Z.obj k'
    rw [NatTrans.naturality_apply]
    exact Z.map θ h

variable {Z : Y'.Subcomplex}

/-- The alternating sum of a cochain that vanishes on the fat diagonal vanishes there. -/
theorem diff_eq_zero_of_mem {s t : ℕ} {f : (fibrePower q s) _⦋t⦌ → M}
    (hf : ∀ y ∈ (fatDiagonal Z s).obj _, f y = 0) (y : (fibrePower q (s + 1)) _⦋t⦌)
    (hy : y ∈ (fatDiagonal Z (s + 1)).obj _) : diff f y = 0 := by
  obtain ⟨a, ha⟩ | hy := hy
  · have e : erase a.castSucc y = erase a.succ y :=
      Subtype.ext (funext fun j => Fin.apply_succAbove_eq ha j)
    rw [diff, Fintype.sum_eq_add a.castSucc a.succ (by simp [Fin.ext_iff]) fun i hi => ?_, e]
    · simp [pow_succ]
    · obtain ⟨b, hb, hb'⟩ := Fin.exists_succAbove_castSucc_eq hi.1 hi.2
      rw [hf _ (.inl ⟨b, ?_⟩), smul_zero]
      change y.1 _ = y.1 _
      rw [hb, hb', ha]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [hf _ (.inr ?_), smul_zero]
    change q.app _ (y.1 _) ∈ _
    rwa [y.2]

/-- **The alternating sums are exact**: if the alternating sum of a cochain on the sequences of two
or more entries vanishes, then it is the alternating sum of its values on the sequences extended by
a chosen point of the fibre. -/
theorem exists_diff_eq (hq : ∀ k, Function.Surjective (q.app k)) {s t : ℕ}
    {f : (fibrePower q (s + 1)) _⦋t⦌ → M} (hf : ∀ y ∈ (fatDiagonal Z (s + 1)).obj _, f y = 0)
    (hd : diff f = 0) :
    ∃ g : (fibrePower q s) _⦋t⦌ → M, (∀ y ∈ (fatDiagonal Z s).obj _, g y = 0) ∧ diff g = f := by
  choose c hc using hq (op ⦋t⦌)
  refine ⟨fun y => f (cons (c (q.app _ (y.1 0))) y (hc _)), fun y hy => hf _ ?_,
    funext fun y => ?_⟩
  · obtain ⟨i, hi⟩ | hy := hy
    · exact .inl ⟨i.succ, hi⟩
    · exact .inr ((hc _).symm ▸ hy)
  · have h := congrFun hd (cons (c (q.app _ (y.1 0))) y (hc _))
    rw [diff, Fin.sum_univ_succ, erase_zero_cons, Fin.val_zero, pow_zero, one_smul] at h
    simp only [erase_succ_cons, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib, Pi.zero_apply] at h
    refine Eq.trans ?_ (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)).symm
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • f z)
      (Subtype.ext (congrArg (fun x => (Fin.cons (c x) (erase i y).1 : Fin (s + 2) → Y _⦋t⦌))
        (y.2 _)))

/-- If the alternating sum of a cochain on the sequences of one entry vanishes, then it comes from
the base. -/
theorem exists_pullCochain_eq (hq : ∀ k, Function.Surjective (q.app k)) {t : ℕ}
    {f : (fibrePower q 0) _⦋t⦌ → M} (hf : ∀ y ∈ (fatDiagonal Z 0).obj _, f y = 0)
    (hd : diff f = 0) :
    ∃ g : Y' _⦋t⦌ → M, (∀ z ∈ Z.obj _, g z = 0) ∧ pullCochain (eval 0 ≫ q) g = f := by
  choose c hc using hq (op ⦋t⦌)
  refine ⟨fun z => f ⟨fun _ => c z, fun _ => rfl⟩, fun z hz => hf _ (.inr ((hc _).symm ▸ hz)),
    funext fun y => ?_⟩
  have h := congrFun hd (cons (c (q.app _ (y.1 0))) y (hc _))
  have h₁ : erase 1 (cons (c (q.app _ (y.1 0))) y (hc _)) =
      ⟨fun _ => c (q.app _ (y.1 0)), fun _ => rfl⟩ :=
    Subtype.ext (funext fun j => by fin_cases j; rfl)
  rw [diff, Fin.sum_univ_two, erase_zero_cons, h₁, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_one_smul] at h
  exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h)).symm

/-- The sequences of one entry are the simplices of the total space. -/
theorem isAcyclicBelow_fatDiagonal_zero {r : ℕ} (h : IsAcyclicBelow M (Z.preimage q) r) :
    IsAcyclicBelow M (fatDiagonal (q := q) Z 0) r :=
  h.of_retract (eval 0)
    { app := fun _ => TypeCat.ofHom fun y => ⟨fun _ => y, fun _ => rfl⟩
      naturality := fun _ _ _ => rfl }
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun y =>
      Subtype.ext (funext fun i => by fin_cases i; rfl)))
    (fun _ _ hy => hy.resolve_left fun ⟨i, _⟩ => i.elim0) fun _ _ hy => .inr hy

end fibrePower

open fibrePower

/-- **Descent.**  Let `q` be a surjective map, `Z` a subcomplex of its base and `c` a cocycle of the
base whose pullback is the coboundary of a cochain that vanishes over `Z`.  If the fibre powers of
two or more factors have no cohomology below the degree of `c`, relative to the sequences with two
equal neighbours and to those over `Z`, then `c` is the coboundary of a cochain that vanishes on
`Z`. -/
theorem exists_coboundary_eq_of_pull (hq : ∀ k, Function.Surjective (q.app k)) {Z : Y'.Subcomplex}
    {m : ℕ} (hD : ∀ s, IsAcyclicBelow M (fatDiagonal (q := q) Z (s + 1)) (m + 1))
    {c : Y' _⦋m + 1⦌ → M} {e : Y _⦋m⦌ → M} (he : ∀ y, q.app _ y ∈ Z.obj _ → e y = 0)
    (hc : coboundary e = pullCochain q c) :
    ∃ b : Y' _⦋m⦌ → M, (∀ z ∈ Z.obj _, b z = 0) ∧ coboundary b = c := by
  have key (t : ℕ) : t < m + 1 → ∀ (s : ℕ) (z : (fibrePower q (s + 1)) _⦋t⦌ → M),
      (∀ y ∈ (fatDiagonal Z (s + 1)).obj _, z y = 0) → coboundary z = 0 → diff z = 0 →
      ∃ y : (fibrePower q s) _⦋t⦌ → M, (∀ x ∈ (fatDiagonal Z s).obj _, y x = 0) ∧
        coboundary y = 0 ∧ diff y = z := by
    induction t with
    | zero =>
      intro ht s z hz hd _
      exact ⟨0, fun _ _ => rfl, coboundary_zero,
        (coboundary_zero (X := sequenceSpace (q.app (op ⦋0⦌))) (n := s)).trans
          (show z = 0 from hD s ht z hz hd).symm⟩
    | succ t ih =>
      intro ht s z hz hd hd'
      obtain ⟨w, hw, rfl⟩ := hD s ht z hz hd
      obtain ⟨y', hy', hy, hwy⟩ := ih (by omega) (s + 1) (diff w) (diff_eq_zero_of_mem hw)
        (by rw [coboundary_diff, hd']) (diff_diff w)
      obtain ⟨v, hv, hvw⟩ := exists_diff_eq hq (f := w - y') (fun x hx => by
        rw [Pi.sub_apply, hw x hx, hy' x hx, sub_zero]) (by rw [diff_sub, hwy, sub_self])
      refine ⟨coboundary v, fun x hx => coboundary_eq_zero_of_mem hv x hx,
        coboundary_coboundary v, ?_⟩
      rw [← coboundary_diff, hvw, coboundary_sub, hy, sub_zero]
  have he' (y : (fibrePower q 0) _⦋m⦌) (hy : y ∈ (fatDiagonal Z 0).obj _) :
      pullCochain (eval 0) e y = 0 := he _ (hy.resolve_left fun ⟨i, _⟩ => i.elim0)
  have hp : diff (pullCochain (eval 0 ≫ q) c) = 0 := funext fun y => by
    have h : q.app _ (y.1 1) = q.app _ (y.1 0) := y.2 1
    rw [diff, Fin.sum_univ_two]
    change (-1 : ℤ) ^ 0 • c (q.app _ (y.1 1)) + (-1 : ℤ) ^ 1 • c (q.app _ (y.1 0)) = 0
    rw [h, pow_zero, one_smul, pow_one, neg_one_smul, add_neg_cancel]
  obtain ⟨y, hy, hy', hye⟩ := key m (by omega) 0 (diff (pullCochain (eval 0) e))
    (diff_eq_zero_of_mem he') (by rw [coboundary_diff, coboundary_pullCochain, hc,
      ← pullCochain_comp, hp]) (diff_diff _)
  obtain ⟨b, hb, hbe⟩ := exists_pullCochain_eq hq (f := pullCochain (eval 0) e - y)
    (fun x hx => by rw [Pi.sub_apply, he' x hx, hy x hx, sub_zero])
    (by rw [diff_sub, hye, sub_self])
  refine ⟨b, hb, funext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := hq _ z
  have h := congrFun (coboundary_pullCochain ((eval 0 : fibrePower q 0 ⟶ Y) ≫ q) b)
    ⟨fun _ => x, fun _ => rfl⟩
  rw [hbe, coboundary_sub, hy', sub_zero, coboundary_pullCochain, hc] at h
  exact h.symm

end SSet
