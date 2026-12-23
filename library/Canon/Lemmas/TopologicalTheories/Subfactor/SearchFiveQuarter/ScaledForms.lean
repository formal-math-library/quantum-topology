/-
The norm filters on forms divided by their common divisor.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SearchFilters

/-!
# The norm test on forms without a common divisor

Elimination without fractions multiplies the form that the norm test starts from by the product of
the pivots, and the pivots of later eliminations are squared at each step. A common divisor of
all numbers of a form changes no test, so it is divided out after each step of the elimination.
The filters of the search are the same, and the kernel evaluates them on far smaller numbers.

## Main definitions

* `FarTopology.Subf.scaleForm`, `FarTopology.Subf.formGcd`, `FarTopology.Subf.primitiveForm`.
* `FarTopology.Subf.reducePrimitive`: the elimination, primitive after each step.
* `FarTopology.Subf.reducedSearchFilters`: the filters of the search on primitive forms.

## Main results

* `FarTopology.Subf.reducedSearchFilters_eq`: they are the filters of the search.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- All numbers of a form times `g`. -/
def scaleForm (g : ℕ) (M : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  M.map fun h => (g * h.1, h.2.map (g * ·))

/-- The greatest common divisor of the factor and of all numbers of a form. -/
def formGcd (x : ℕ × List (ℕ × List ℕ)) : ℕ :=
  x.2.foldr (fun h t => Nat.gcd h.1 (h.2.foldr Nat.gcd t)) x.1

/-- A form with its common divisor divided out. -/
def primitiveForm (x : ℕ × List (ℕ × List ℕ)) : ℕ × List (ℕ × List ℕ) :=
  (x.1 / formGcd x, x.2.map fun h => (h.1 / formGcd x, h.2.map (· / formGcd x)))

/-- The elimination of the first `e` variables, the common divisor divided out at each step. -/
noncomputable def reducePrimitive : ℕ → ℕ × List (ℕ × List ℕ) → ℕ × List (ℕ × List ℕ)
  | e + 1, (c, (a, r) :: M) => reducePrimitive e (primitiveForm (c * a, combineForm a 1 r M))
  | _, x => x

/-- The reduced form of a truncation without a common divisor. -/
noncomputable def primitiveReduced (p q : ℕ) (T : List (List (List ℕ))) : ℕ × List (ℕ × List ℕ) :=
  primitiveForm (reducePrimitive ((classLabels T).length - topSize T) (q,
    withRows q (scalarForm p (classLabels T).length)
      ((otherLabels T).map fun b => (classLabels T).map fun a => pieceEntry T a b)))

/-- The test of the norm on primitive forms. -/
noncomputable def primitiveNorm (p q : ℕ) (T : List (List (List ℕ))) (rows : List (List ℕ)) :
    Bool :=
  isPosDef (withRows (primitiveReduced p q T).1 (primitiveReduced p q T).2 rows)

/-- The filters of the search with the norm tested on primitive forms. -/
noncomputable def reducedSearchFilters (p q : ℕ) : StateFilters where
  paired s u := assocFilters.paired s u &&
    (primitiveNorm p q (s.map LevelUnits.leftRows) (u.map Prod.fst) &&
      primitiveNorm p q (s.map LevelUnits.rightRows) (u.map Prod.snd))
  orbitLeft s u := assocFilters.orbitLeft s u &&
    primitiveNorm p q (s.map LevelUnits.leftRows) (u.flatMap unitRows)
  orbitRight s u := assocFilters.orbitRight s u &&
    primitiveNorm p q (s.map LevelUnits.rightRows) (u.flatMap unitRows)
  whole s := (searchFilters p q).whole s

/-- A scaled list of numbers. -/
theorem scaleRow_eq_map (a : ℕ) : ∀ s : List ℕ, scaleRow a s = s.map (a * ·)
  | [] => rfl
  | x :: s => by
    show Nat.mul a x :: scaleRow a s = _
    rw [scaleRow_eq_map a s, Nat.mul_eq, List.map_cons]

/-- A combination of scaled lists is scaled. -/
theorem combineRow_scaled (g a c : ℕ) : ∀ s r : List ℕ,
    combineRow a (g * c) (s.map (g * ·)) r = (combineRow a c s r).map (g * ·)
  | [], r => by
    show scaleRow (g * c) r = (scaleRow c r).map (g * ·)
    rw [scaleRow_eq_map, scaleRow_eq_map, List.map_map]
    exact List.map_congr_left fun x _ => mul_assoc g c x
  | x :: s, [] => by
    show scaleRow a ((x :: s).map (g * ·)) = (scaleRow a (x :: s)).map (g * ·)
    rw [scaleRow_eq_map, scaleRow_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => mul_left_comm a g x
  | x :: s, y :: r => by
    show Nat.add (Nat.mul a (g * x)) (Nat.mul (g * c) y) :: combineRow a (g * c) _ r =
      g * Nat.add (Nat.mul a x) (Nat.mul c y) :: (combineRow a c s r).map (g * ·)
    rw [combineRow_scaled g a c s r]
    simp only [Nat.mul_eq, Nat.add_eq]
    ring_nf

/-- A combination in which lists and coefficients are scaled. -/
theorem combineRow_pivot (g a c : ℕ) : ∀ s r : List ℕ,
    combineRow (g * a) (g * c) (s.map (g * ·)) (r.map (g * ·)) =
      (combineRow a c s r).map (g * g * ·)
  | [], r => by
    show scaleRow (g * c) (r.map (g * ·)) = (scaleRow c r).map (g * g * ·)
    rw [scaleRow_eq_map, scaleRow_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; ring
  | x :: s, [] => by
    show scaleRow (g * a) ((x :: s).map (g * ·)) = (scaleRow a (x :: s)).map (g * g * ·)
    rw [scaleRow_eq_map, scaleRow_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp_apply]; ring
  | x :: s, y :: r => by
    show Nat.add (Nat.mul (g * a) (g * x)) (Nat.mul (g * c) (g * y)) ::
        combineRow (g * a) (g * c) _ _ =
      g * g * Nat.add (Nat.mul a x) (Nat.mul c y) :: (combineRow a c s r).map (g * g * ·)
    rw [combineRow_pivot g a c s r]
    simp only [Nat.mul_eq, Nat.add_eq]
    ring_nf

/-- The recursion of the elimination past the end of the linear form. -/
theorem combineForm_cons_nil (a c : ℕ) (h : ℕ × List ℕ) (M : List (ℕ × List ℕ)) :
    combineForm a c [] (h :: M) = (Nat.mul a h.1, scaleRow a h.2) :: combineForm a c [] M :=
  rfl

/-- The recursion of the elimination. -/
theorem combineForm_cons_cons (a c x : ℕ) (r : List ℕ) (h : ℕ × List ℕ)
    (M : List (ℕ × List ℕ)) :
    combineForm a c (x :: r) (h :: M) = (Nat.sub (Nat.mul a h.1) (Nat.mul c (Nat.mul x x)),
      combineRow a (Nat.mul c x) h.2 r) :: combineForm a c r M :=
  rfl

/-- A step of the elimination by a scaled linear form on a scaled form. -/
theorem combineForm_scaled (g c : ℕ) : ∀ (r : List ℕ) (M : List (ℕ × List ℕ)),
    combineForm 1 (g * c) r (scaleForm g M) = scaleForm g (combineForm 1 c r M)
  | _, [] => rfl
  | [], h :: M => by
    have ih := combineForm_scaled g c [] M
    simp only [scaleForm, List.map_cons, combineForm_cons_nil] at ih ⊢
    rw [ih]
    simp [scaleRow_eq_map, Function.comp_def]
  | x :: r, h :: M => by
    have ih := combineForm_scaled g c r M
    simp only [scaleForm, List.map_cons, combineForm_cons_cons] at ih ⊢
    rw [ih, show Nat.mul (g * c) x = g * (c * x) from mul_assoc g c x, combineRow_scaled]
    simp [Nat.mul_sub, mul_assoc]

/-- A pivot of a scaled form. -/
theorem combineForm_pivot (g a : ℕ) : ∀ (r : List ℕ) (M : List (ℕ × List ℕ)),
    combineForm (g * a) 1 (r.map (g * ·)) (scaleForm g M) =
      scaleForm (g * g) (combineForm a 1 r M)
  | _, [] => rfl
  | [], h :: M => by
    have ih := combineForm_pivot g a [] M
    simp only [scaleForm, List.map_cons, List.map_nil, combineForm_cons_nil] at ih ⊢
    rw [ih]
    simp only [scaleRow_eq_map, List.map_map, Nat.mul_eq, Function.comp_def, mul_mul_mul_comm]
  | x :: r, h :: M => by
    have ih := combineForm_pivot g a r M
    simp only [scaleForm, List.map_cons, combineForm_cons_cons] at ih ⊢
    rw [ih, show Nat.mul 1 (g * x) = g * x from Nat.one_mul _, combineRow_pivot]
    simp only [Nat.mul_eq, one_mul, Nat.sub_eq, Nat.mul_sub, mul_mul_mul_comm]

/-- Scaling changes no pivot test. -/
theorem hasPositivePivots_scaleForm : ∀ (fuel g : ℕ) (M : List (ℕ × List ℕ)), 0 < g →
    hasPositivePivots fuel (scaleForm g M) = hasPositivePivots fuel M
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | fuel + 1, g, h :: M, hg => by
    show (Nat.ble 1 (g * h.1) && hasPositivePivots fuel
        (combineForm (g * h.1) 1 (h.2.map (g * ·)) (scaleForm g M))) =
      (Nat.ble 1 h.1 && hasPositivePivots fuel (combineForm h.1 1 h.2 M))
    rw [combineForm_pivot, hasPositivePivots_scaleForm fuel (g * g) _ (Nat.mul_pos hg hg)]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Nat.ble_eq]
    exact ⟨fun h1 => Nat.pos_of_mul_pos_left h1, fun h1 => Nat.mul_pos hg h1⟩

/-- Rows subtracted from a scaled form. -/
theorem withRows_scaled (g c : ℕ) (M : List (ℕ × List ℕ)) : ∀ rows : List (List ℕ),
    withRows (g * c) (scaleForm g M) rows = scaleForm g (withRows c M rows)
  | [] => rfl
  | r :: rows => by
    show combineForm 1 (g * c) r (withRows (g * c) (scaleForm g M) rows) = _
    rw [withRows_scaled g c M rows, combineForm_scaled]
    rfl

/-- The common divisor divides the factor and all numbers of the form. -/
theorem formGcd_dvd (c : ℕ) : ∀ M : List (ℕ × List ℕ), formGcd (c, M) ∣ c ∧
    ∀ h ∈ M, formGcd (c, M) ∣ h.1 ∧ ∀ x ∈ h.2, formGcd (c, M) ∣ x
  | [] => ⟨dvd_rfl, fun h hh => absurd hh List.not_mem_nil⟩
  | h :: M => by
    have hfold : ∀ (l : List ℕ) (t : ℕ), l.foldr Nat.gcd t ∣ t ∧
        ∀ x ∈ l, l.foldr Nat.gcd t ∣ x := fun l t => by
      induction l with
      | nil => exact ⟨dvd_rfl, fun x hx => absurd hx List.not_mem_nil⟩
      | cons a l ih =>
        refine ⟨(Nat.gcd_dvd_right _ _).trans ih.1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.gcd_dvd_left _ _
        · exact (Nat.gcd_dvd_right _ _).trans (ih.2 x hx)
    obtain ⟨hc, hM⟩ := formGcd_dvd c M
    have he : formGcd (c, h :: M) = Nat.gcd h.1 (h.2.foldr Nat.gcd (formGcd (c, M))) := rfl
    have ht : formGcd (c, h :: M) ∣ formGcd (c, M) :=
      he ▸ (Nat.gcd_dvd_right _ _).trans (hfold _ _).1
    refine ⟨ht.trans hc, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨he ▸ Nat.gcd_dvd_left _ _,
        fun x hx => he ▸ (Nat.gcd_dvd_right _ _).trans ((hfold _ _).2 x hx)⟩
    · exact ⟨ht.trans (hM k hk).1, fun x hx => ht.trans ((hM k hk).2 x hx)⟩

/-- A form is its primitive form times the common divisor. -/
theorem scaleForm_primitiveForm (x : ℕ × List (ℕ × List ℕ)) :
    formGcd x * (primitiveForm x).1 = x.1 ∧ scaleForm (formGcd x) (primitiveForm x).2 = x.2 := by
  obtain ⟨c, M⟩ := x
  obtain ⟨hc, hM⟩ := formGcd_dvd c M
  refine ⟨Nat.mul_div_cancel' hc, ?_⟩
  show scaleForm _ (M.map _) = M
  rw [scaleForm, List.map_map]
  refine (List.map_congr_left fun h hh => ?_).trans (List.map_id _)
  refine Prod.ext (Nat.mul_div_cancel' (hM h hh).1) ?_
  show (h.2.map _).map _ = h.2
  rw [List.map_map]
  exact (List.map_congr_left fun z hz => Nat.mul_div_cancel' ((hM h hh).2 z hz)).trans
    (List.map_id _)

/-- Scaling twice. -/
theorem scaleForm_scaleForm (g h : ℕ) (M : List (ℕ × List ℕ)) :
    scaleForm g (scaleForm h M) = scaleForm (g * h) M := by
  simp [scaleForm, Function.comp_def, mul_assoc]

/-- A form is a positive multiple of its primitive form. -/
theorem exists_pos_scale_primitiveForm (x : ℕ × List (ℕ × List ℕ)) :
    ∃ h, 0 < h ∧ x = (h * (primitiveForm x).1, scaleForm h (primitiveForm x).2) := by
  obtain ⟨c, M⟩ := x
  obtain ⟨h1, h2⟩ := scaleForm_primitiveForm (c, M)
  rcases Nat.eq_zero_or_pos (formGcd (c, M)) with hg | hg
  · obtain ⟨hc, hM⟩ := formGcd_dvd c M
    rw [hg] at hc hM
    refine ⟨1, one_pos, Prod.ext (by simp [primitiveForm, zero_dvd_iff.1 hc]) ?_⟩
    simp only [primitiveForm, hg, scaleForm, List.map_map]
    refine ((List.map_congr_left fun h hh => ?_).trans (List.map_id _)).symm
    refine Prod.ext (by simp [zero_dvd_iff.1 (hM h hh).1]) ?_
    simp only [Function.comp_apply, List.map_map]
    exact (List.map_congr_left fun z hz => by
      simp [zero_dvd_iff.1 ((hM h hh).2 z hz)]).trans (List.map_id _)
  · exact ⟨_, hg, Prod.ext h1.symm h2.symm⟩

/-- The elimination of a multiple is a multiple of the primitive elimination. -/
theorem exists_reduce_scaled : ∀ (e g : ℕ) (x : ℕ × List (ℕ × List ℕ)), 0 < g →
    ∃ h, 0 < h ∧ reduce e (g * x.1, scaleForm g x.2) =
      (h * (reducePrimitive e x).1, scaleForm h (reducePrimitive e x).2)
  | 0, g, x, hg => ⟨g, hg, rfl⟩
  | _ + 1, g, (_, []), hg => ⟨g, hg, rfl⟩
  | e + 1, g, (c, (a, r) :: M), hg => by
    obtain ⟨b, hb, he⟩ := exists_pos_scale_primitiveForm (c * a, combineForm a 1 r M)
    obtain ⟨h, hh, hr⟩ := exists_reduce_scaled e (g * g * b)
      (primitiveForm (c * a, combineForm a 1 r M)) (by positivity)
    refine ⟨h, hh, ?_⟩
    show reduce e (g * c * (g * a), combineForm (g * a) 1 (r.map (g * ·)) (scaleForm g M)) = _
    rw [combineForm_pivot, reducePrimitive, ← hr]
    generalize primitiveForm (c * a, combineForm a 1 r M) = y at he ⊢
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    dsimp only at h1 h2
    rw [h2, scaleForm_scaleForm, mul_assoc (g * g), ← h1, mul_mul_mul_comm]

/-- The reduced form is a positive multiple of the primitive one. -/
theorem exists_reducedForm_eq (p q : ℕ) (T : List (List (List ℕ))) :
    ∃ h, 0 < h ∧ reducedForm p q T =
      (h * (primitiveReduced p q T).1, scaleForm h (primitiveReduced p q T).2) := by
  let x : ℕ × List (ℕ × List ℕ) := (q, withRows q (scalarForm p (classLabels T).length)
    ((otherLabels T).map fun b => (classLabels T).map fun a => pieceEntry T a b))
  let e := (classLabels T).length - topSize T
  obtain ⟨h, hh, hr⟩ := exists_reduce_scaled e 1 x one_pos
  have hx : (1 * x.1, scaleForm 1 x.2) = x := by simp [scaleForm]
  rw [hx] at hr
  obtain ⟨b, hb, he⟩ := exists_pos_scale_primitiveForm (reducePrimitive e x)
  refine ⟨h * b, Nat.mul_pos hh hb, ?_⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  change reduce e x = (h * b * (primitiveForm (reducePrimitive e x)).1,
    scaleForm (h * b) (primitiveForm (reducePrimitive e x)).2)
  dsimp only at h1 h2
  rw [hr, mul_assoc, ← h1, ← scaleForm_scaleForm, ← h2]

/-- The test on the primitive form is the test. -/
theorem primitiveNorm_eq (p q : ℕ) (T : List (List (List ℕ))) (rows : List (List ℕ)) :
    primitiveNorm p q T rows = withinNorm p q T rows := by
  obtain ⟨h, hh, he⟩ := exists_reducedForm_eq p q T
  rw [withinNorm, he, withRows_scaled, primitiveNorm, isPosDef, isPosDef,
    hasPositivePivots_scaleForm _ _ _ hh, scaleForm, List.length_map]

/-- **The filters on primitive forms are the filters of the search.** -/
theorem reducedSearchFilters_eq (p q : ℕ) : reducedSearchFilters p q = searchFilters p q := by
  simp [reducedSearchFilters, searchFilters, StateFilters.inter, normFilters, primitiveNorm_eq]

end FarTopology.Subf
