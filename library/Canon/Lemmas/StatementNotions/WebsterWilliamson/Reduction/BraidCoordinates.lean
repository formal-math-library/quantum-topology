import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Coordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Matrices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.StatementNotions.WebsterWilliamson.OpenCell

/-!
# The linear stack of a closed braid

The quotient stack of a closed braid maps to an open part of a linear stack: the coordinates are the
entries below the diagonal, the diagonal entries and the determinants of the blocks. The fibres are
affine spaces.

## Main definitions

* `WebsterWilliamson.coordinateExponent`: the characters of the coordinates.
* `WebsterWilliamson.coordinateValue`: the coordinates of the matrices.
* `WebsterWilliamson.braidLinearStack`: the open part of the linear stack.
* `WebsterWilliamson.braidStackToLinearStack`: the map to it.

## Main results

* `WebsterWilliamson.isAffineBundle_braidStackToLinearStack`: its fibres are affine spaces.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson.Edge StatementNotions.WebsterWilliamson.Reduction

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The exponents of the character by which the torus acts on a coordinate. -/
def coordinateExponent : Coordinate w → Fin (w.length + 1) × Fin n → ℤ
  | .inr a => Pi.single (a.castSucc, snd a) 1 - Pi.single (a.succ, fst a) 1
  | .inl b =>
    let q := (finProdFinEquiv.symm b).2
    Fin.cases (Pi.single (0, q) 1 - Pi.single (Fin.last _, q) 1)
      (fun a ↦ if q = snd a then Pi.single (a.castSucc, fst a) 1 + Pi.single (a.castSucc, snd a) 1 -
          Pi.single (a.succ, fst a) 1 - Pi.single (a.succ, snd a) 1
        else Pi.single (a.castSucc, q) 1 - Pi.single (a.succ, q) 1) (finProdFinEquiv.symm b).1

theorem coordinateCharacter_eq_sum (K : Type) [CommRing K] (j : Coordinate w) :
    coordinateCharacter K j =
      ∑ l, MvPolynomial.C (coordinateExponent j l : K) * MvPolynomial.X l := by
  have h (l : Fin (w.length + 1) × Fin n) : (MvPolynomial.X l : Poly K w) =
      ∑ l', MvPolynomial.C ((Pi.single l 1 : Fin (w.length + 1) × Fin n → ℤ) l' : K) *
        MvPolynomial.X l' := by
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun l' _ h ↦ by simp [h]]
    simp
  have hadd (χ χ' : Fin (w.length + 1) × Fin n → ℤ) :
      ∑ l, MvPolynomial.C ((χ + χ') l : K) * (MvPolynomial.X l : Poly K w) =
        ∑ l, MvPolynomial.C (χ l : K) * MvPolynomial.X l +
          ∑ l, MvPolynomial.C (χ' l : K) * MvPolynomial.X l := by
    simp [add_mul, Finset.sum_add_distrib]
  have hsub (χ χ' : Fin (w.length + 1) × Fin n → ℤ) :
      ∑ l, MvPolynomial.C ((χ - χ') l : K) * (MvPolynomial.X l : Poly K w) =
        ∑ l, MvPolynomial.C (χ l : K) * MvPolynomial.X l -
          ∑ l, MvPolynomial.C (χ' l : K) * MvPolynomial.X l := by
    simp [sub_mul, Finset.sum_sub_distrib]
  obtain b | a := j
  · obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp only [coordinateCharacter, coordinateExponent, Equiv.symm_apply_apply]
    cases r using Fin.cases with
    | zero => simp only [Fin.cases_zero, hsub, ← h]
    | succ a =>
      simp only [Fin.cases_succ]
      split_ifs <;> simp only [hadd, hsub, ← h]
  · simp only [coordinateCharacter, coordinateExponent, hsub, ← h]
    rfl

theorem levelBlocks_castSucc (a : Fin w.length) :
    levelBlocks w a.castSucc = letterBlocks (w.get a).1 :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin n → Fin n) a

variable (w) in
theorem levelBlocks_last : levelBlocks w (Fin.last _) = id :=
  Fin.lastCases_last (motive := fun _ ↦ Fin n → Fin n)

section Value

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The coordinates of the matrices of a closed braid: the entries below the diagonal, the diagonal
entries and the determinants of the blocks. -/
def coordinateValue (x : LevelMatrices w A) : Coordinate w → A
  | .inr a => (x a.castSucc).1.1 (snd a) (fst a)
  | .inl b =>
    let q := (finProdFinEquiv.symm b).2
    Fin.cases ((x (Fin.last _))⁻¹.1.1 q q) (fun a ↦ letterFactor (w.get a).1 (x a.castSucc).1.1 q)
      (finProdFinEquiv.symm b).1

theorem coordinateValue_zero (x : LevelMatrices w A) (q : Fin n) :
    coordinateValue x (.inl (finProdFinEquiv (0, q))) = (x (Fin.last _))⁻¹.1.1 q q := by
  simp [coordinateValue]

theorem coordinateValue_succ (x : LevelMatrices w A) (a : Fin w.length) (q : Fin n) :
    coordinateValue x (.inl (finProdFinEquiv (a.succ, q))) =
      letterFactor (w.get a).1 (x a.castSucc).1.1 q := by
  simp [coordinateValue]

variable (w A) in
/-- The matrices of the letters, and the matrix that closes the braid. -/
abbrev LetterMatrices : Type _ :=
  (∀ a : Fin w.length, blockSubgroup (letterBlocks (w.get a).1) A) × blockSubgroup (n := n) id A

/-- The matrices of a closed braid are those of the letters and the one that closes the braid. -/
def levelMatricesEquiv : LevelMatrices w A ≃ LetterMatrices w A where
  toFun x := (fun a ↦ ⟨(x a.castSucc).1, levelBlocks_castSucc a ▸ (x a.castSucc).2⟩,
    ⟨(x (Fin.last _)).1, levelBlocks_last w ▸ (x (Fin.last _)).2⟩)
  invFun g a := ⟨Fin.lastCases (motive := fun _ ↦ GL (Fin n) A) g.2.1 (fun a ↦ (g.1 a).1) a, by
    induction a using Fin.lastCases with
    | last => rw [Fin.lastCases_last, levelBlocks_last]; exact g.2.2
    | cast a => rw [Fin.lastCases_castSucc, levelBlocks_castSucc]; exact (g.1 a).2⟩
  left_inv x := funext fun a ↦ Subtype.ext <| by
    induction a using Fin.lastCases with
    | last => exact Fin.lastCases_last (motive := fun _ ↦ GL (Fin n) A)
    | cast a => exact Fin.lastCases_castSucc (motive := fun _ ↦ GL (Fin n) A) _
  right_inv g := Prod.ext
    (funext fun _ ↦ Subtype.ext (Fin.lastCases_castSucc (motive := fun _ ↦ GL (Fin n) A) _))
    (Subtype.ext (Fin.lastCases_last (motive := fun _ ↦ GL (Fin n) A)))

theorem coordinateValue_eq_iff {x : LevelMatrices w A} {y : Coordinate w → A} :
    coordinateValue x = y ↔ (∀ a : Fin w.length,
      (∀ q, letterFactor (w.get a).1 ((levelMatricesEquiv x).1 a).1.1 q =
        y (.inl (finProdFinEquiv (a.succ, q)))) ∧
        ((levelMatricesEquiv x).1 a).1.1 (snd a) (fst a) = y (.inr a)) ∧
      ∀ q, (levelMatricesEquiv x).2⁻¹.1.1 q q = y (.inl (finProdFinEquiv (0, q))) := by
  constructor
  · rintro rfl
    exact ⟨fun a ↦ ⟨fun q ↦ (coordinateValue_succ x a q).symm, rfl⟩,
      fun q ↦ (coordinateValue_zero x q).symm⟩
  · rintro ⟨h₁, h₂⟩
    funext j
    obtain b | a := j
    · obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
      cases r using Fin.cases with
      | zero => exact (coordinateValue_zero x q).trans (h₂ q)
      | succ a => exact (coordinateValue_succ x a q).trans ((h₁ a).1 q)
    · exact (h₁ a).2

theorem isUnit_letterFactor {i : Fin (n - 1)} (g : blockSubgroup (letterBlocks i) A) {p : Fin n}
    (h : p ≠ Soergel.lo n i) : IsUnit (letterFactor i g.1.1 p) := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 g.1.isUnit
  rw [det_eq_prod_letterFactor i fun p q h ↦ g.2 p q (ne_of_gt h)] at this
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (by simpa using h)) this

theorem span_coordinateValue (x : LevelMatrices w A) (b : Index w) :
    Ideal.span (coordinateValue x '' locus b) = ⊤ := by
  have hb := Ideal.subset_span (s := coordinateValue x '' locus b)
    ⟨.inl b, by simp, rfl⟩
  obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  cases r using Fin.cases with
  | zero =>
    rw [coordinateValue_zero] at hb
    exact Ideal.eq_top_of_isUnit_mem _ hb (isUnit_apply_self (levelMatricesEquiv x).2⁻¹ q)
  | succ a =>
    rw [coordinateValue_succ] at hb
    by_cases hq : q = fst a
    · subst hq
      have ha := Ideal.subset_span
        (s := coordinateValue x '' locus (finProdFinEquiv (a.succ, fst a)))
        ⟨.inr a, by simp [special], rfl⟩
      refine Ideal.eq_top_of_isUnit_mem _ ?_
        (isUnit_letterFactor ((levelMatricesEquiv x).1 a) (lo_lt_hi (w.get a).1).ne')
      have hlo : letterFactor _ _ (fst a) = _ := letterFactor_lo (w.get a).1 (x a.castSucc).1.1
      rw [hlo] at hb
      rw [letterFactor_hi]
      exact sub_mem (Ideal.mul_mem_right _ _ hb) (Ideal.mul_mem_left _ _ ha)
    · exact Ideal.eq_top_of_isUnit_mem _ hb (isUnit_letterFactor ((levelMatricesEquiv x).1 a) hq)

theorem torusCharacter_coordinateExponent (t : Fin (w.length + 1) × Fin n → Aˣ) :
    (∀ q, torusCharacter (coordinateExponent (w := w)) A (.inl (finProdFinEquiv (0, q))) t =
      t (0, q) * (t (Fin.last _, q))⁻¹) ∧ ∀ a : Fin w.length,
      torusCharacter (coordinateExponent (w := w)) A (.inr a) t =
        t (a.castSucc, snd a) * (t (a.succ, fst a))⁻¹ ∧
      ∀ q, torusCharacter (coordinateExponent (w := w)) A (.inl (finProdFinEquiv (a.succ, q))) t =
        if q = snd a then t (a.castSucc, fst a) * t (a.castSucc, snd a) * (t (a.succ, fst a))⁻¹ *
          (t (a.succ, snd a))⁻¹ else t (a.castSucc, q) * (t (a.succ, q))⁻¹ := by
  have h (l : Fin (w.length + 1) × Fin n) : ∏ l', t l' ^ (Pi.single l 1 : _ → ℤ) l' = t l := by
    rw [Finset.prod_eq_single_of_mem l (Finset.mem_univ l) fun l' _ h ↦ by simp [h]]
    simp
  simp only [torusCharacter_apply, coordinateExponent, Equiv.symm_apply_apply, Fin.cases_zero,
    Fin.cases_succ, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h]
  refine ⟨fun q ↦ trivial, fun a ↦ ⟨trivial, fun q ↦ ?_⟩⟩
  split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, zpow_add, zpow_sub, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, h]

theorem coordinateValue_smul (t : Fin (w.length + 1) × Fin n → Aˣ) (x : LevelMatrices w A)
    (j : Coordinate w) : coordinateValue ((levelAction w A).smul t x) j =
      torusCharacter coordinateExponent A j t * coordinateValue x j := by
  obtain ⟨h₁, h₂⟩ := torusCharacter_coordinateExponent t
  have h (a : Fin w.length) (p q : Fin n) : ((levelAction w A).smul t x a.castSucc).1.1 p q =
      t (a.castSucc, p) * (x a.castSucc).1.1 p q * ((t (a.succ, q))⁻¹ : Aˣ) :=
    (blockSubgroup.diagonal_mul_mul_apply ..).trans (by rw [Fin.coeSucc_eq_succ])
  obtain b | a := j
  · obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
    cases r using Fin.cases with
    | zero =>
      have h : ((levelAction w A).smul t x (Fin.last _))⁻¹ =
          blockSubgroup.diagonal _ (fun q ↦ t (0, q)) * (x (Fin.last _))⁻¹ *
            (blockSubgroup.diagonal _ fun q ↦ t (Fin.last _, q))⁻¹ := by
        change (blockSubgroup.diagonal _ _ * _ * (blockSubgroup.diagonal _ _)⁻¹)⁻¹ = _
        rw [Fin.last_add_one]
        group
      rw [coordinateValue_zero, coordinateValue_zero, h₁, h, blockSubgroup.diagonal_mul_mul_apply]
      exact mul_right_comm _ _ _
    | succ a =>
      rw [coordinateValue_succ, coordinateValue_succ, (h₂ a).2]
      by_cases hq : q = snd a
      · rw [if_pos hq, hq]
        refine (letterFactor_hi _ _).trans ?_
        rw [h, h, h, h]
        refine Eq.trans ?_ (congrArg (_ * ·) (letterFactor_hi _ _).symm)
        simp only [Units.val_mul, fst, snd]
        ring
      · rw [if_neg hq, letterFactor_of_ne _ _ hq, letterFactor_of_ne _ _ hq, h]
        exact mul_right_comm _ _ _
  · rw [(h₂ a).1]
    exact (h a _ _).trans (mul_right_comm _ _ _)

theorem coordinateValue_map (f : A →+* B) (x : LevelMatrices w A) (j : Coordinate w) :
    coordinateValue (fun a ↦ blockSubgroup.map _ f (x a)) j = f (coordinateValue x j) := by
  obtain b | a := j
  · obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
    cases r using Fin.cases with
    | zero =>
      rw [coordinateValue_zero, coordinateValue_zero, ← map_inv]
      rfl
    | succ a =>
      rw [coordinateValue_succ, coordinateValue_succ, map_letterFactor]
      rfl
  · rfl

/-- The coefficients that show that the given values are coordinates: they satisfy the conditions on
the loci. -/
structure Splitting (y : Coordinate w → A) where
  /-- The diagonal entries of the matrix that closes the braid, inverted. -/
  closing (q : Fin n) : Aˣ
  closing_eq (q : Fin n) : (closing q : A) = y (.inl (finProdFinEquiv (0, q)))
  isUnit (a : Fin w.length) (q : Fin n) (hq : q ≠ fst a) :
    IsUnit (y (.inl (finProdFinEquiv (a.succ, q))))
  /-- The coefficients of the entries on the diagonal. -/
  onDiagonal (a : Fin w.length) : A
  /-- The coefficients of the entries below the diagonal. -/
  belowDiagonal (a : Fin w.length) : A
  add_eq_one (a : Fin w.length) : onDiagonal a * y (.inl (finProdFinEquiv (a.succ, fst a))) +
    belowDiagonal a * y (.inr a) = 1

/-- Values that satisfy the conditions on the loci are coordinates. -/
theorem nonempty_splitting {y : Coordinate w → A}
    (hy : ∀ b : Index w, Ideal.span (y '' locus b) = ⊤) : Nonempty (Splitting y) := by
  have hs (a a' : Fin w.length) (q : Fin n) :
      special a' = finProdFinEquiv (a.succ, q) ↔ a' = a ∧ fst a' = q := by
    rw [special, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.succ_inj]
  have h (b : Index w) (hb : ∀ a, special a ≠ b) : IsUnit (y (.inl b)) := by
    have := hy b
    rw [locus, Finset.filter_false_of_mem fun a _ ↦ hb a, Finset.map_empty, insert_empty_eq,
      Finset.coe_singleton, Set.image_singleton] at this
    exact Ideal.span_singleton_eq_top.1 this
  have h' (a : Fin w.length) : ∃ u v, u * y (.inl (special a)) + v * y (.inr a) = 1 := by
    have := hy (special a)
    have hl : locus (special a) = {.inl (special a), .inr a} := by
      ext (b | a')
      · simp
      · rw [inr_mem_locus, special.eq_1 a, hs]
        simp +contextual
    rw [hl, Finset.coe_pair, Set.image_pair, Ideal.eq_top_iff_one, Ideal.mem_span_pair] at this
    exact this
  choose u v huv using h'
  have h₀ (q : Fin n) : IsUnit (y (.inl (finProdFinEquiv (0, q)))) := h _ fun a ha ↦
    Fin.succ_ne_zero a congr(($(finProdFinEquiv.injective ha)).1)
  have h₁ (a : Fin w.length) (q : Fin n) (hq : q ≠ fst a) :
      IsUnit (y (.inl (finProdFinEquiv (a.succ, q)))) := h _ fun a' ha' ↦ by
    obtain ⟨rfl, rfl⟩ := (hs a a' q).1 ha'
    exact hq rfl
  exact ⟨⟨fun q ↦ (h₀ q).unit, fun q ↦ (h₀ q).unit_spec, h₁, u, v, huv⟩⟩

namespace Splitting

variable {y : Coordinate w → A} (σ : Splitting y)

/-- The image under a map of rings. -/
def map (f : A →+* B) : Splitting (f ∘ y) where
  closing q := Units.map f.toMonoidHom (σ.closing q)
  closing_eq q := congrArg f (σ.closing_eq q)
  isUnit a q hq := (σ.isUnit a q hq).map f
  onDiagonal a := f (σ.onDiagonal a)
  belowDiagonal a := f (σ.belowDiagonal a)
  add_eq_one a := (by simp : _ = f _).trans ((congrArg f (σ.add_eq_one a)).trans (map_one f))

/-- The matrices of the crossings and the closing one with the given coordinates. -/
def parts (s : Fin w.length → A) : LetterMatrices w A :=
  (fun a ↦ letterElement (σ.add_eq_one a) (σ.isUnit a) (s a),
    (blockSubgroup.diagonal _ σ.closing)⁻¹)

/-- The matrices with the given coordinates. -/
def matrices (s : Fin w.length → A) : LevelMatrices w A :=
  levelMatricesEquiv.symm (σ.parts s)

theorem map_matrices (f : A →+* B) (s : Fin w.length → A) :
    (fun a ↦ blockSubgroup.map _ f (σ.matrices s a)) = (σ.map f).matrices (f ∘ s) := by
  have h := levelMatricesEquiv.apply_symm_apply (σ.parts s)
  refine levelMatricesEquiv.eq_symm_apply.2 (Prod.ext (funext fun a ↦ ?_) ?_)
  · exact congr(blockSubgroup.map _ f ($(h).1 a)).trans
      (map_letterElement f (σ.add_eq_one a) (σ.isUnit a) _)
  · refine congr(blockSubgroup.map _ f $(h).2).trans ((map_inv _ _).trans ?_)
    rw [blockSubgroup.map_diagonal]
    rfl

theorem coordinateValue_matrices (s : Fin w.length → A) : coordinateValue (σ.matrices s) = y := by
  rw [coordinateValue_eq_iff, matrices, Equiv.apply_symm_apply]
  refine ⟨fun a ↦ ⟨fun q ↦ ?_, ?_⟩, fun q ↦ ?_⟩
  · exact congrFun (letterFactor_letterMatrix (fun q ↦ y (.inl (finProdFinEquiv (a.succ, q)))) _
      (σ.add_eq_one a)) q
  · exact letterMatrix_hi_lo (fun q ↦ y (.inl (finProdFinEquiv (a.succ, q)))) _
  · rw [parts, inv_inv, ← σ.closing_eq]
    exact diagonal_apply_eq _ q

theorem existsUnique_matrices {x : LevelMatrices w A} (hx : coordinateValue x = y) :
    ∃! s, σ.matrices s = x := by
  obtain ⟨h₁, h₂⟩ := coordinateValue_eq_iff.1 hx
  choose s hs huniq using fun a ↦
    existsUnique_letterElement (σ.add_eq_one a) (σ.isUnit a) (funext (h₁ a).1) (h₁ a).2
  refine ⟨s, levelMatricesEquiv.symm_apply_eq.2 (Prod.ext (funext hs) (inv_eq_iff_eq_inv.2 ?_)),
    fun s' hs' ↦ funext fun a ↦ huniq a _ congr(($(levelMatricesEquiv.symm_apply_eq.1 hs')).1 a)⟩
  exact diagonal_eq_of_forall fun q ↦ (σ.closing_eq q).trans (h₂ q).symm

end Splitting

end Value

variable (w) (k : Type) [CommRing k]

/-- The linear stack of a closed braid, without the loci. -/
def braidLinearStack : QuotientStack k :=
  linearStack (coordinateExponent (w := w)) (Set.range locus) k

/-- The map to the linear stack. -/
def braidStackToLinearStack : Map (braidStack w k) (braidLinearStack w k) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := (⟨coordinateValue x, by
    rintro _ ⟨b, rfl⟩
    exact span_coordinateValue x b⟩ : openPoints (Set.range locus) A)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := Subtype.ext (funext fun j ↦ coordinateValue_map f.toRingHom x j)
  onPoints_smul t x := Subtype.ext (funext (coordinateValue_smul t x))

/-- The fibres are affine spaces, with one coordinate for every crossing. -/
theorem isAffineBundle_braidStackToLinearStack :
    (braidStackToLinearStack w k).IsAffineBundle (Fin w.length) := fun A _ _ y ↦ by
  let y' : openPoints (Set.range locus) A := y
  obtain ⟨σ⟩ := nonempty_splitting fun b ↦ y'.2 (locus b) ⟨b, rfl⟩
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := braidStackToLinearStack w k) (y := y)
    (x := fun f v ↦ (σ.map f.toRingHom).matrices v) (fun _ _ _ ↦ Function.bijective_id)
    (fun g f v ↦ (σ.map f.toRingHom).map_matrices g.toRingHom v)
    (fun f v ↦ Subtype.ext ((σ.map f.toRingHom).coordinateValue_matrices v))
    fun f x' hx' ↦ (σ.map f.toRingHom).existsUnique_matrices congr(($hx').1)⟩

end WebsterWilliamson
