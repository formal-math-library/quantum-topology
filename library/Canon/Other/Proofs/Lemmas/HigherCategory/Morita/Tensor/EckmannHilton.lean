import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.Tuples

/-!
# Units and the Eckmann–Hilton argument

A map factoring through a degenerate box is a unit of the tensor products. By a square of four
maps two of which are units, the tensor products in two directions agree and are commutative; by
three maps in a row they are associative.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace EnMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {A A' : SSet.{u}}

/-- A unit map factors, up to equivalence, through the value at the degenerate box. -/
def IsUnitMap (g : A ⟶ C.underlying) : Prop :=
  ∃ Φ : A ⟶ C.diagram.obj (op (MultiSimplex.zero n)),
    AreEquivalentMaps (Φ ≫ C.diagram.map (toZero (MultiSimplex.one n)).op) g

/-- Maps into a degenerate box are equivalent. -/
theorem areEquivalentMaps_of_degenerate {k : MultiSimplex n} {i : Fin n} (hk : (k i).len = 0)
    (Φ Ψ : A ⟶ C.diagram.obj (op k)) : AreEquivalentMaps Φ Ψ :=
  areEquivalentMaps_of_cells fun c ↦ absurd (c i).2 (by omega)

variable (C A) in
/-- There is a unit map. -/
theorem exists_isUnitMap [NeZero n] : ∃ g : A ⟶ C.underlying, IsUnitMap g := by
  obtain ⟨Φ, -⟩ := exists_lift_cells (C := C) (A := A) (k := MultiSimplex.zero n)
    fun c ↦ (c 0).elim0
  exact ⟨_, Φ, .refl _⟩

namespace IsUnitMap

variable {g g' : A ⟶ C.underlying}

/-- Unit maps are equivalent. -/
theorem unique [NeZero n] (h : IsUnitMap g) (h' : IsUnitMap g') : AreEquivalentMaps g g' :=
  let ⟨Φ, hΦ⟩ := h
  let ⟨Ψ, hΨ⟩ := h'
  hΦ.symm.trans (((areEquivalentMaps_of_degenerate (i := 0) rfl Φ Ψ).postcomp _).trans hΨ)

/-- Unit maps stay units after a map into the source. -/
theorem precomp (h : IsUnitMap g) (p : A' ⟶ A) : IsUnitMap (p ≫ g) :=
  let ⟨Φ, hΦ⟩ := h
  ⟨p ≫ Φ, by simpa using hΦ.precomp p⟩

/-- A map through a degenerate box is a unit. -/
theorem of_degenerate {k : MultiSimplex n} {i : Fin n} (hk : (k i).len = 0)
    (Φ : A ⟶ C.diagram.obj (op k)) (h : MultiSimplex.one n ⟶ k)
    (hg : AreEquivalentMaps (Φ ≫ C.diagram.map h.op) g) : IsUnitMap g := by
  obtain ⟨Ψ, -⟩ := exists_lift_cells (C := C) (A := A) (k := MultiSimplex.zero n)
    fun c ↦ (c i).elim0
  have e : h ≫ toZero k = toZero (MultiSimplex.one n) :=
    funext fun l ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨Ψ, AreEquivalentMaps.trans ?_ hg⟩
  rw [← e, op_comp, C.diagram.map_comp, ← Category.assoc]
  exact (areEquivalentMaps_of_degenerate hk _ Φ).postcomp _

end IsUnitMap

namespace IsBinaryTensor

variable {i j : Fin n} {x y z u g g' : A ⟶ C.underlying}

theorem exists_tensor (i : Fin n) (x y : A ⟶ C.underlying) : ∃ g, C.IsBinaryTensor i x y g :=
  IsTensor.exists_tensor _ _

theorem congr {x' y'} (h : C.IsBinaryTensor i x y g) (hx : AreEquivalentMaps x x')
    (hy : AreEquivalentMaps y y') (hg : AreEquivalentMaps g g') :
    C.IsBinaryTensor i x' y' g' :=
  IsTensor.congr h (fun c _ ↦ by split_ifs <;> assumption) hg

theorem precomp (h : C.IsBinaryTensor i x y g) (p : A' ⟶ A) :
    C.IsBinaryTensor i (p ≫ x) (p ≫ y) (p ≫ g) :=
  (IsTensor.precomp h p).congr (fun _ _ ↦ .of_eq (apply_ite (p ≫ ·) _ x y)) (.refl _)

theorem unique (h : C.IsBinaryTensor i x y g) (h' : C.IsBinaryTensor i x y g') :
    AreEquivalentMaps g g' :=
  IsTensor.unique h h'

/-- The box of two cells mapped onto the cell, the cell `r` going onto it. -/
private def squeeze (i : Fin n) (r : ℕ) : box (twoIn i) ⟶ MultiSimplex.one n :=
  boxMap (b := fun _ ↦ 1) (fun l x ↦ if l = i then min 1 (x - r) else min 1 x)
    (fun l x y h ↦ by dsimp only; split_ifs <;> omega) fun l ↦ by split_ifs <;> omega

/-- Tensoring with a unit changes nothing. -/
private theorem unit_aux (hu : IsUnitMap u) (x : A ⟶ C.underlying) {r : ℕ} (hr : r ≤ 1) :
    C.IsBinaryTensor i (if r = 0 then x else u) (if r = 0 then u else x) x := by
  have : NeZero n := ⟨fun h ↦ (h ▸ i).elim0⟩
  refine ⟨x ≫ C.diagram.map (squeeze i r).op, fun c ↦ ?_, ?_⟩
  · rw [Category.assoc, ← C.diagram.map_comp, ← op_comp]
    have hi : (c i : ℕ) < 2 := (c i).2.trans_eq (by simp [twoIn])
    by_cases hc : (c i : ℕ) = r
    · have e : cellMap c ≫ squeeze i r = 𝟙 (MultiSimplex.one n) := box_hom_ext fun l y ↦ by
        have hy : (y : ℕ) < 2 := y.2
        show (if l = i then min 1 (((cellMap c l).toOrderHom y : ℕ) - r) else
          min 1 ((cellMap c l).toOrderHom y : ℕ)) = (y : ℕ)
        rw [cellMap_apply]
        by_cases e : l = i
        · subst e; simp only [if_true]; omega
        · have : (c l : ℕ) < 1 := (c l).2.trans_eq (by simp [twoIn, e])
          simp only [if_neg e]; omega
      rw [e, op_id, C.diagram.map_id, Category.comp_id]
      refine .of_eq ?_
      simp only [hc]
      split_ifs <;> rfl
    · let d : ℕ := if (c i : ℕ) < r then 0 else 1
      let b : Fin n → ℕ := fun l ↦ if l = i then 0 else 1
      let ι : box b ⟶ MultiSimplex.one n := boxMap (b := fun _ ↦ 1)
        (fun l x ↦ if l = i then d else min 1 x)
        (fun l x y h ↦ by dsimp only; split_ifs <;> omega) fun l ↦ by
          simp only [d]; split_ifs <;> omega
      let η : MultiSimplex.one n ⟶ box b := boxMap (a := fun _ ↦ 1)
        (fun l x ↦ if l = i then 0 else min 1 x)
        (fun l x y h ↦ by dsimp only; split_ifs <;> omega) fun l ↦ by
          simp only [b]; split_ifs <;> omega
      have e : cellMap c ≫ squeeze i r = η ≫ ι := box_hom_ext fun l y ↦ by
        have hy : (y : ℕ) < 2 := y.2
        show (if l = i then min 1 (((cellMap c l).toOrderHom y : ℕ) - r) else
          min 1 ((cellMap c l).toOrderHom y : ℕ)) =
          if l = i then d else min 1 (if l = i then 0 else min 1 (y : ℕ))
        rw [cellMap_apply]
        by_cases e : l = i
        · subst e; simp only [if_true, d]; split_ifs <;> omega
        · have : (c l : ℕ) < 1 := (c l).2.trans_eq (by simp [twoIn, e])
          simp only [if_neg e]; omega
      rw [e, op_comp, C.diagram.map_comp, ← Category.assoc]
      have key := (IsUnitMap.of_degenerate (k := box b) (i := i) (by simp [b]) _ η
        (.refl ((x ≫ C.diagram.map ι.op) ≫ C.diagram.map η.op))).unique hu
      refine key.trans (.of_eq ?_)
      obtain hr | hr : r = 0 ∨ r = 1 := by omega
      · simp [hr] at hc ⊢; simp [hc]
      · simp [hr] at hc ⊢; simp [show (c i : ℕ) = 0 by omega]
  · rw [Category.assoc, ← C.diagram.map_comp, ← op_comp]
    have e : endsMap (box (twoIn i)) ≫ squeeze i r = 𝟙 (MultiSimplex.one n) :=
      box_hom_ext fun l y ↦ by
        have hy : (y : ℕ) < 2 := y.2
        show (if l = i then min 1 (((endsMap (box (twoIn i)) l).toOrderHom y : ℕ) - r) else
          min 1 ((endsMap (box (twoIn i)) l).toOrderHom y : ℕ)) = (y : ℕ)
        rw [endsMap_apply]
        obtain hy | hy : (y : ℕ) = 0 ∨ (y : ℕ) = 1 := by omega
        all_goals by_cases e : l = i
        all_goals simp [e, hy]
        all_goals omega
    rw [e, op_id, C.diagram.map_id, Category.comp_id]
    exact .refl _

/-- A unit on the right. -/
theorem right_unit (hu : IsUnitMap u) (x : A ⟶ C.underlying) : C.IsBinaryTensor i x u x := by
  simpa using unit_aux (i := i) hu x (r := 0) zero_le_one

/-- A unit on the left. -/
theorem left_unit (hu : IsUnitMap u) (x : A ⟶ C.underlying) : C.IsBinaryTensor i u x x := by
  simpa using unit_aux (i := i) hu x (r := 1) le_rfl

/-- The tensor product of a square, cut in the direction `i`. -/
theorem of_square (hij : i ≠ j) (F : ℕ → ℕ → (A ⟶ C.underlying)) {g g₀ g₁ : A ⟶ C.underlying}
    (h : C.IsTensor (Function.update (twoIn i) j 2) (fun c ↦ F (c i) (c j)) g)
    (h₀ : C.IsBinaryTensor j (F 0 0) (F 0 1) g₀) (h₁ : C.IsBinaryTensor j (F 1 0) (F 1 1) g₁) :
    C.IsBinaryTensor i g₀ g₁ g := by
  have e : Function.update (Function.update (twoIn i) j 2) i 1 = twoIn j := funext fun l ↦ by
    by_cases e : l = i
    · subst e; simp [twoIn, hij]
    · simp [twoIn, Function.update, e]
  refine h.cut i (p := 1) (q := 1) (by simp [twoIn, hij]) ?_ ?_
  all_goals rw [e]
  · refine IsTensor.congr h₀ (fun c hc ↦ .of_eq ?_) (.refl _)
    have hi : c i < 1 := by simpa [twoIn, hij] using hc i
    have hj : c j < 2 := by simpa [twoIn] using hc j
    obtain e | e : c j = 0 ∨ c j = 1 := by omega
    all_goals simp [e, show c i = 0 by omega]
  · refine IsTensor.congr h₁ (fun c hc ↦ .of_eq ?_) (.refl _)
    have hi : c i < 1 := by simpa [twoIn, hij] using hc i
    have hj : c j < 2 := by simpa [twoIn] using hc j
    obtain e | e : c j = 0 ∨ c j = 1 := by omega
    all_goals simp [e, hij.symm, show c i = 0 by omega]

/-- The tensor product of a square, cut in either direction. -/
theorem interchange (hij : i ≠ j) (a b c d : A ⟶ C.underlying) {ab cd ac bd g : A ⟶ C.underlying}
    (hab : C.IsBinaryTensor j a b ab) (hcd : C.IsBinaryTensor j c d cd)
    (hac : C.IsBinaryTensor i a c ac) (hbd : C.IsBinaryTensor i b d bd)
    (hg : C.IsBinaryTensor i ab cd g) : C.IsBinaryTensor j ac bd g := by
  let F : ℕ → ℕ → (A ⟶ C.underlying) :=
    fun q r ↦ if q = 0 then (if r = 0 then a else b) else (if r = 0 then c else d)
  obtain ⟨t, ht⟩ := IsTensor.exists_tensor (C := C) (Function.update (twoIn i) j 2)
    fun c ↦ F (c i) (c j)
  have e : Function.update (twoIn i) j 2 = Function.update (twoIn j) i 2 :=
    Function.update_comm hij ..
  have h₁ : C.IsBinaryTensor i ab cd t := of_square hij F ht hab hcd
  have h₂ : C.IsBinaryTensor j ac bd t :=
    of_square hij.symm (fun r q ↦ F q r) (e ▸ ht) hac hbd
  exact h₂.congr (.refl _) (.refl _) (h₁.unique hg)

/-- The tensor products in two directions agree. -/
theorem change_direction (h : C.IsBinaryTensor i x y g) (j : Fin n) :
    C.IsBinaryTensor j x y g := by
  by_cases hij : i = j
  · exact hij ▸ h
  have : NeZero n := ⟨fun e ↦ (e ▸ i).elim0⟩
  obtain ⟨u, hu⟩ := exists_isUnitMap C A
  exact interchange hij x u u y (right_unit hu x) (left_unit hu y) (right_unit hu x)
    (left_unit hu y) h

/-- With two directions the tensor product is commutative. -/
theorem comm (h : C.IsBinaryTensor i x y g) (hij : i ≠ j) : C.IsBinaryTensor j y x g := by
  have : NeZero n := ⟨fun e ↦ (e ▸ i).elim0⟩
  obtain ⟨u, hu⟩ := exists_isUnitMap C A
  exact interchange hij u x y u (left_unit hu x) (right_unit hu y) (left_unit hu y)
    (right_unit hu x) h

/-- The tensor product is associative. -/
theorem assoc {g₀ g₁} (h₀ : C.IsBinaryTensor i x y g₀) (h : C.IsBinaryTensor i g₀ z g)
    (h₁ : C.IsBinaryTensor i y z g₁) : C.IsBinaryTensor i x g₁ g := by
  let f : (Fin n → ℕ) → (A ⟶ C.underlying) :=
    fun c ↦ if c i = 0 then x else if c i = 1 then y else z
  obtain ⟨t, ht⟩ := IsTensor.exists_tensor (C := C) (Function.update (fun _ ↦ 1) i 3) f
  have single : ∀ (p : ℕ) (v : A ⟶ C.underlying), (∀ c : Fin n → ℕ, c i = p → f c = v) →
      C.IsTensor (fun _ ↦ 1) (fun c ↦ f (Function.update c i (p + c i))) v := by
    intro p v hv
    obtain ⟨w, hw⟩ := IsTensor.exists_tensor (C := C) (fun _ ↦ 1)
      (fun c ↦ f (Function.update c i (p + c i)))
    exact hw.congr (fun _ _ ↦ .refl _) (hw.one.trans (.of_eq (hv _ (by simp))))
  have hright : C.IsBinaryTensor i g₀ z t := by
    refine ht.cut i (p := 2) (q := 1) (by simp) ?_ ?_
    · rw [Function.update_idem]
      refine IsTensor.congr h₀ (fun c hc ↦ .of_eq ?_) (.refl _)
      have : c i < 2 := by simpa [twoIn] using hc i
      obtain e | e : c i = 0 ∨ c i = 1 := by omega
      all_goals simp [f, e]
    · rw [Function.update_idem, show Function.update (fun _ : Fin n ↦ 1) i 1 = fun _ ↦ 1 by simp]
      exact single 2 z fun c hc ↦ by simp [f, hc]
  have hleft : C.IsBinaryTensor i x g₁ t := by
    refine ht.cut i (p := 1) (q := 2) (by simp) ?_ ?_
    · rw [Function.update_idem, show Function.update (fun _ : Fin n ↦ 1) i 1 = fun _ ↦ 1 by simp]
      exact (single 0 x fun c hc ↦ by simp [f, hc]).congr (fun c _ ↦ .of_eq (by simp)) (.refl _)
    · rw [Function.update_idem]
      refine IsTensor.congr h₁ (fun c hc ↦ .of_eq ?_) (.refl _)
      have : c i < 2 := by simpa [twoIn] using hc i
      obtain e | e : c i = 0 ∨ c i = 1 := by omega
      all_goals simp [f, e]
  exact hleft.congr (.refl _) (.refl _) (hright.unique h)

end IsBinaryTensor

end EnMonoidalQuasicategory

end Canon
