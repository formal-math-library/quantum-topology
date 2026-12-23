/-
Orientations of the cells of open–closed surfaces by frames of velocities.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.Supplements.CellularChains.Motions

/-!
# Frames of the cells of open–closed surfaces

The special points of the discs and annuli of a cell move, and their velocities, modulo those that
come from automorphisms of the components, are the tangent space of the cell.  Coordinates on the
velocities of every component orient the cell, and this file shows how the orientation changes with
the order of the components and with the first special point of a disc.

## Main definitions

* `Supplements.itemForms`: coordinates on the velocities of the special points of a component.
* `Supplements.formDet`: the determinant of linear forms on vectors.

## Main results

* `Supplements.formDet_exchange`, `Supplements.formDet_turn`: the signs of an exchange and of a
  turn.
* `Supplements.formDet_eq`: the sign of a change of frames.
* `Supplements.nonempty_basis`, `Supplements.formDet_ne_zero`: the coordinates of all components
  are coordinates on the tangent space of the cell.
-/

open Module ChainFactorization CellItem

noncomputable section

namespace Supplements

/-- Coordinates on the velocities of the points `a`, modulo the subspace `S`. -/
def slotForms {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) (a : Fin n → ℕ) : List (Dual ℝ (ℕ → ℝ)) :=
  List.ofFn fun i => (finBasis ℝ ((Fin n → ℝ) ⧸ S)).coord i ∘ₗ S.mkQ ∘ₗ LinearMap.funLeft ℝ ℝ a

section SlotForms

variable {n : ℕ} {S : Submodule ℝ (Fin n → ℝ)} {a : Fin n → ℕ}

theorem forall_slotForms {v : ℕ → ℝ} :
    (∀ f ∈ slotForms S a, f v = 0) ↔ v ∈ S.comap (LinearMap.funLeft ℝ ℝ a) := by
  rw [slotForms, List.forall_mem_ofFn_iff, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
  exact (finBasis ℝ ((Fin n → ℝ) ⧸ S)).forall_coord_eq_zero_iff

theorem slotForms_comp (f : ℕ → ℕ) :
    slotForms S (f ∘ a) = (slotForms S a).map (· ∘ₗ LinearMap.funLeft ℝ ℝ f) := by
  rw [slotForms, slotForms, List.map_ofFn]
  rfl

theorem slotForms_cast {m : ℕ} (h : m = n) (S : ∀ n, Submodule ℝ (Fin n → ℝ)) :
    slotForms (S m) (fun k => a (k.cast h)) = slotForms (S n) a := by
  subst h
  rfl

theorem apply_eq_of_mem_slotForms {f : Dual ℝ (ℕ → ℝ)} (hf : f ∈ slotForms S a) {v w : ℕ → ℝ}
    (h : ∀ k, v (a k) = w (a k)) : f v = f w := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
  have : LinearMap.funLeft ℝ ℝ a v = LinearMap.funLeft ℝ ℝ a w := funext h
  simp [this]

/-- The coordinates on the velocities of distinct points take all values. -/
theorem exists_map_slotForms (ha : Function.Injective a) (w : ℕ → ℝ) {c : List ℝ}
    (hc : c.length = (slotForms S a).length) :
    ∃ v : ℕ → ℝ, (∀ i, i ∉ Set.range a → v i = w i) ∧ (slotForms S a).map (fun f => f v) = c := by
  rw [slotForms, List.length_ofFn] at hc
  let b := finBasis ℝ ((Fin n → ℝ) ⧸ S)
  obtain ⟨u, hu⟩ := S.mkQ_surjective (b.equivFun.symm fun i => c.get (i.cast hc.symm))
  refine ⟨Function.extend a u w, fun i hi => Function.extend_apply' _ _ _ hi, ?_⟩
  have h : LinearMap.funLeft ℝ ℝ a (Function.extend a u w) = u := funext (ha.extend_apply u w)
  rw [slotForms, List.map_ofFn]
  refine List.ext_get (by simp [hc]) fun i h1 h2 => ?_
  rw [List.get_ofFn, Function.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h, hu]
  exact congrFun (b.equivFun.apply_symm_apply _) _

end SlotForms

variable {L : Type*} {W CI OI OO : Type}

/-- Coordinates on the velocities of the special points of a disc or annulus, modulo its
automorphisms. -/
def itemForms : CellItem L W CI OI OO → List (Dual ℝ (ℕ → ℝ))
  | disc w => slotForms (discVelocities w.length) fun k => (w.get k).1
  | annulus _ w => slotForms (Submodule.span ℝ {fun _ => 1}) fun k => (w.get k).1
  | freeDisc _ | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => []

theorem forall_itemForms_disc {w : List (ℕ × Option L)} {v : ℕ → ℝ} :
    (∀ f ∈ itemForms (disc w : CellItem L W CI OI OO), f v = 0) ↔
      v ∈ (discVelocities w.length).comap (LinearMap.funLeft ℝ ℝ fun k => (w.get k).1) :=
  forall_slotForms

theorem forall_itemForms_annulus {c : W} {w : List (ℕ × Option L)} {v : ℕ → ℝ} :
    (∀ f ∈ itemForms (annulus c w : CellItem L W CI OI OO), f v = 0) ↔
      v ∈ (Submodule.span ℝ {fun _ : Fin w.length => (1 : ℝ)}).comap
        (LinearMap.funLeft ℝ ℝ fun k => (w.get k).1) :=
  forall_slotForms

theorem length_itemForms {x : CellItem L W CI OI OO} (hx : ∀ c, x ≠ annulus c []) :
    ((itemForms x).length : ℤ) = x.cellDim := by
  cases x with
  | disc w => simp [itemForms, slotForms, cellDim, finrank_quotient_discVelocities]
  | annulus c w =>
    have hw : w ≠ [] := fun h => hx c (h ▸ rfl)
    have hpos : 0 < w.length := List.length_pos_iff.2 hw
    have h := (Submodule.span ℝ {fun _ : Fin w.length => (1 : ℝ)}).finrank_quotient_add_finrank
    rw [finrank_span_singleton fun h => one_ne_zero (congrFun h ⟨0, hpos⟩), finrank_fin_fun] at h
    simp only [itemForms, slotForms, cellDim, List.length_ofFn]
    omega
  | _ => rfl

theorem itemForms_mapSlots (f : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    itemForms (x.mapSlots f) = (itemForms x).map (· ∘ₗ LinearMap.funLeft ℝ ℝ f) := by
  have key (w : List (ℕ × Option L)) (S : ∀ n, Submodule ℝ (Fin n → ℝ)) :
      (slotForms (S _) fun k => ((w.map (Prod.map f id)).get k).1) =
        (slotForms (S _) fun k => (w.get k).1).map (· ∘ₗ LinearMap.funLeft ℝ ℝ f) := by
    rw [← slotForms_comp, ← slotForms_cast (w.length_map (f := Prod.map f id)) S]
    simp
  cases x with
  | disc w => exact key w discVelocities
  | annulus c w => exact key w fun n => Submodule.span ℝ {fun _ => 1}
  | _ => rfl

theorem apply_eq_of_mem_itemForms {x : CellItem L W CI OI OO} {f : Dual ℝ (ℕ → ℝ)}
    (hf : f ∈ itemForms x) {v w : ℕ → ℝ} (h : ∀ i ∈ x.word.map Prod.fst, v i = w i) :
    f v = f w := by
  cases x with
  | disc u => exact apply_eq_of_mem_slotForms hf fun k => h _ (List.mem_map_of_mem (u.get_mem k))
  | annulus c u =>
    exact apply_eq_of_mem_slotForms hf fun k => h _ (List.mem_map_of_mem (u.get_mem k))
  | _ => cases hf

theorem exists_map_itemForms {x : CellItem L W CI OI OO} (hx : (x.word.map Prod.fst).Nodup)
    (w : ℕ → ℝ) {c : List ℝ} (hc : c.length = (itemForms x).length) :
    ∃ v : ℕ → ℝ, (∀ i ∉ x.word.map Prod.fst, v i = w i) ∧ (itemForms x).map (fun f => f v) = c := by
  have key {u : List (ℕ × Option L)} (hu : (u.map Prod.fst).Nodup)
      {S : Submodule ℝ (Fin u.length → ℝ)}
      (hc : c.length = (slotForms S fun k => (u.get k).1).length) :
      ∃ v : ℕ → ℝ, (∀ i ∉ u.map Prod.fst, v i = w i) ∧
        (slotForms S fun k => (u.get k).1).map (fun f => f v) = c := by
    have ha : Function.Injective fun k => (u.get k).1 := fun i j hij => by
      have h := hu.injective_get (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp))
        (by simpa using hij)
      simpa [Fin.ext_iff] using h
    obtain ⟨v, hv, h⟩ := exists_map_slotForms ha w hc
    refine ⟨v, fun i hi => hv i ?_, h⟩
    rintro ⟨k, rfl⟩
    exact hi (List.mem_map_of_mem (u.get_mem k))
  cases x with
  | disc u => exact key hx hc
  | annulus _ u => exact key hx hc
  | _ => exact ⟨w, fun _ _ => rfl, (List.length_eq_zero_iff.1 hc).symm⟩

section Determinants

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The determinant of linear forms on vectors; `0` if their numbers differ. -/
def formDet (R : List (Dual ℝ M)) {m : ℕ} (v : Fin m → M) : ℝ :=
  if h : m = R.length then (Matrix.of fun i j => R.get (i.cast h) (v j)).det else 0

theorem formDet_swap (A B : List (Dual ℝ M)) (f g : Dual ℝ M) {m : ℕ} (v : Fin m → M) :
    formDet (A ++ f :: g :: B) v = -formDet (A ++ g :: f :: B) v := by
  have hl : (A ++ g :: f :: B).length = (A ++ f :: g :: B).length := by simp
  unfold formDet
  split_ifs with h h' h'
  · have h0 : A.length < m := by simp [h]
    have h1 : A.length + 1 < m := by simp [h]
    have hσ : (⟨A.length, h0⟩ : Fin m) ≠ ⟨A.length + 1, h1⟩ := by simp
    have key := Matrix.det_permute (Equiv.swap (⟨A.length, h0⟩ : Fin m) ⟨A.length + 1, h1⟩)
      (Matrix.of fun i j => (A ++ g :: f :: B).get (i.cast h') (v j))
    rw [Equiv.Perm.sign_swap hσ] at key
    rw [← neg_one_mul]
    convert key using 2
    · ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
      congr 1
      by_cases hi : i = ⟨A.length, h0⟩
      · subst hi
        simp
      by_cases hi' : i = ⟨A.length + 1, h1⟩
      · subst hi'
        simp [List.getElem_append_right]
      rw [Equiv.swap_apply_of_ne_of_ne hi hi']
      simp only [List.get_eq_getElem, Fin.val_cast]
      rcases lt_or_ge (i : ℕ) A.length with hlt | hge
      · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = A.length + (k + 2) := by
          refine ⟨i - A.length - 2, ?_⟩
          simp only [Fin.ext_iff] at hi hi'
          omega
        simp [hk, List.getElem_append_right]
    · simp
  · exact absurd (h.trans hl.symm) h'
  · exact absurd (h'.trans hl) h
  · simp

theorem formDet_exchange (A X Y B : List (Dual ℝ M)) {m : ℕ} (v : Fin m → M) :
    formDet (A ++ (X ++ (Y ++ B))) v =
      (-1) ^ (X.length * Y.length) * formDet (A ++ (Y ++ (X ++ B))) v := by
  have move (A B : List (Dual ℝ M)) (f : Dual ℝ M) :
      formDet (A ++ f :: (Y ++ B)) v = (-1) ^ Y.length * formDet (A ++ (Y ++ f :: B)) v := by
    induction Y generalizing A with
    | nil => simp
    | cons g Y ih =>
      have := ih (A ++ [g])
      simp only [List.append_assoc, List.singleton_append] at this
      rw [List.cons_append, formDet_swap, this, List.cons_append, List.length_cons, pow_succ]
      ring
  induction X generalizing A with
  | nil => simp
  | cons f X ih =>
    have := ih (A ++ [f])
    simp only [List.append_assoc, List.singleton_append] at this
    rw [List.cons_append, this, move, List.cons_append, List.length_cons, add_mul, one_mul, pow_add,
      mul_assoc]

/-- A change of frames, modulo the common kernel of the forms. -/
theorem formDet_eq (R : List (Dual ℝ M)) {S : Submodule ℝ M} (hS : ∀ v ∈ S, ∀ f ∈ R, f v = 0)
    {m : ℕ} (b : Basis (Fin m) ℝ (M ⧸ S)) {v : Fin m → M}
    (hv : ∀ j, Submodule.Quotient.mk (v j) = b j) (v' : Fin m → M) :
    formDet R v' = b.det (fun j => Submodule.Quotient.mk (v' j)) * formDet R v := by
  unfold formDet
  split_ifs with h
  · rw [Basis.det_apply, mul_comm, ← Matrix.det_mul]
    congr 1
    ext i j
    let f : (M ⧸ S) →ₗ[ℝ] ℝ := S.liftQ (R.get (i.cast h)) fun v hv => hS v hv _ (R.get_mem _)
    have hf (w : M) : R.get (i.cast h) w = f (Submodule.Quotient.mk w) := rfl
    simp only [Matrix.of_apply, Matrix.mul_apply, Basis.toMatrix_apply, hf, hv]
    conv_lhs => rw [← b.sum_repr (Submodule.Quotient.mk (v' j)), map_sum]
    simp [mul_comm]
  · simp

/-- A change of some of the forms. -/
theorem formDet_ofFn (A B : List (Dual ℝ M)) {p : ℕ} (T : Matrix (Fin p) (Fin p) ℝ)
    (g : Fin p → Dual ℝ M) {m : ℕ} (v : Fin m → M) :
    formDet (A ++ (List.ofFn (fun i => ∑ k, T i k • g k) ++ B)) v =
      T.det * formDet (A ++ (List.ofFn g ++ B)) v := by
  have key (g : Fin p → Dual ℝ M) (h : m = A.length + (p + B.length)) :
      formDet (A ++ (List.ofFn g ++ B)) v =
        (Matrix.of fun i j => Sum.elim A.get (Sum.elim g B.get) i
          (v ((((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans
            (finCongr h.symm) j))).det := by
    rw [formDet, dif_pos (by simpa using h), ← Matrix.det_submatrix_equiv_self
      ((((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr h.symm))]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    congr 1
    rcases i with i | i | i
    · simp
    · simp
    · simp
  by_cases h : m = A.length + (p + B.length)
  · rw [key _ h, key _ h]
    have hT : (Matrix.fromBlocks (1 : Matrix (Fin A.length) (Fin A.length) ℝ) 0 0
        (Matrix.fromBlocks T 0 0 (1 : Matrix (Fin B.length) (Fin B.length) ℝ))).det = T.det := by
      simp
    rw [← hT, ← Matrix.det_mul]
    congr 1
    ext i j
    rcases i with i | i | i <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · rw [formDet, formDet, dif_neg (by simpa using h), dif_neg (by simpa using h), mul_zero]

end Determinants

/-- A turn of a disc. -/
theorem formDet_turn (A B : List (Dual ℝ (ℕ → ℝ))) (h : ℕ × Option L) (t : List (ℕ × Option L))
    {m : ℕ} (v : Fin m → ℕ → ℝ) :
    formDet (A ++ (itemForms (disc (t ++ [h]) : CellItem L W CI OI OO) ++ B)) v =
      rotationSign (h :: t) *
        formDet (A ++ (itemForms (disc (h :: t) : CellItem L W CI OI OO) ++ B)) v := by
  let T := (discVelocities (t.length + 1)).mapQ _ (turnVelocities _) (discVelocities_le_comap _)
  let b := finBasis ℝ ((Fin (t.length + 1) → ℝ) ⧸ discVelocities (t.length + 1))
  let a (k : Fin (t.length + 1)) : ℕ := ((h :: t).get k).1
  have h1 : itemForms (disc (t ++ [h]) : CellItem L W CI OI OO) =
      slotForms (discVelocities (t.length + 1)) (a ∘ finRotate _) := by
    rw [itemForms, ← slotForms_cast (by simp : (t ++ [h]).length = t.length + 1)]
    congr 1
    ext ⟨k, hk⟩
    rw [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq] at hk
    obtain hk | rfl := hk
    · simp [a, Fin.cast, finRotate_of_lt hk, List.getElem_append_left hk]
    · simp [a, Fin.cast, finRotate_last', -finRotate_apply]
  have h2 : slotForms (discVelocities (t.length + 1)) (a ∘ finRotate _) =
      List.ofFn fun i => ∑ k, LinearMap.toMatrix b b T i k •
        (b.coord k ∘ₗ (discVelocities _).mkQ ∘ₗ LinearMap.funLeft ℝ ℝ a) := by
    rw [slotForms]
    congr 1
    ext i v
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b T
      ((discVelocities _).mkQ (LinearMap.funLeft ℝ ℝ a v))) i
    rw [LinearMap.sum_apply]
    exact h.symm
  rw [h1, h2, formDet_ofFn, LinearMap.det_toMatrix, det_mapQ_turnVelocities, rotationSign,
    Int.cast_negOnePow_natCast]
  rfl

variable {l : List (CellItem L W CI OI OO)} (hl : ((l.flatMap word).map Prod.fst).Nodup)
include hl

/-- The coordinates on the velocities of distinct points of all components take all values. -/
theorem exists_map_flatMap_itemForms {c : List ℝ} (hc : c.length = (l.flatMap itemForms).length) :
    ∃ v : ℕ → ℝ, (l.flatMap itemForms).map (fun f => f v) = c := by
  induction l generalizing c with
  | nil => exact ⟨0, (List.length_eq_zero_iff.1 hc).symm⟩
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at hl
    rw [List.flatMap_cons, List.length_append] at hc
    obtain ⟨w, hw⟩ := ih hl.2.1 (c := c.drop (itemForms x).length) (by simp [hc])
    obtain ⟨v, hv, h⟩ := exists_map_itemForms hl.1 w (c := c.take (itemForms x).length)
      (by simp [hc])
    have hvw : (l.flatMap itemForms).map (fun f => f v) = c.drop (itemForms x).length := by
      rw [← hw]
      refine List.map_congr_left fun f hf => ?_
      obtain ⟨y, hy, hf⟩ := List.mem_flatMap.1 hf
      refine apply_eq_of_mem_itemForms hf fun i hi => hv i fun hi' => hl.2.2 i hi' i ?_ rfl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact List.mem_map_of_mem (List.mem_flatMap_of_mem hy hp)
    exact ⟨v, by rw [List.flatMap_cons, List.map_append, h, hvw, List.take_append_drop]⟩

variable {S : Submodule ℝ (ℕ → ℝ)} (hS : ∀ v, v ∈ S ↔ ∀ x ∈ l, ∀ f ∈ itemForms x, f v = 0)
include hS

theorem exists_linearEquiv_itemForms :
    ∃ e : ((ℕ → ℝ) ⧸ S) ≃ₗ[ℝ] (Fin (l.flatMap itemForms).length → ℝ),
      ∀ v i, e (Submodule.Quotient.mk v) i = (l.flatMap itemForms).get i v := by
  let f : (ℕ → ℝ) →ₗ[ℝ] (Fin (l.flatMap itemForms).length → ℝ) :=
    LinearMap.pi (l.flatMap itemForms).get
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨v, hv⟩ := exists_map_flatMap_itemForms hl (c := List.ofFn c) (by simp)
    have h := congrArg (List.map fun g : Dual ℝ (ℕ → ℝ) => g v)
      (List.ofFn_get (l.flatMap itemForms))
    rw [List.map_ofFn, hv] at h
    exact ⟨v, List.ofFn_injective h⟩
  have hk : S = LinearMap.ker f := by
    ext v
    rw [hS, LinearMap.mem_ker, funext_iff]
    refine Iff.trans ?_ (List.forall_mem_iff_get (p := fun f : Dual ℝ (ℕ → ℝ) => f v = 0))
    simp only [List.mem_flatMap]
    grind
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf), fun _ _ => rfl⟩

/-- The forms are coordinates on the velocities modulo automorphisms. -/
theorem nonempty_basis :
    Nonempty (Basis (Fin (l.flatMap itemForms).length) ℝ ((ℕ → ℝ) ⧸ S)) :=
  ⟨.ofEquivFun (exists_linearEquiv_itemForms hl hS).choose⟩

theorem formDet_ne_zero {m : ℕ} (b : Basis (Fin m) ℝ ((ℕ → ℝ) ⧸ S)) {v : Fin m → ℕ → ℝ}
    (hv : ∀ j, Submodule.Quotient.mk (v j) = b j) : formDet (l.flatMap itemForms) v ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_itemForms hl hS
  have hm : m = (l.flatMap itemForms).length := by
    simpa using Fintype.card_congr (b.indexEquiv (.ofEquivFun e))
  subst hm
  rw [formDet, dif_pos rfl]
  convert ((Pi.basisFun ℝ _).isUnit_det (b.map e)).ne_zero
  rw [Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, ← hv, he]

end Supplements
