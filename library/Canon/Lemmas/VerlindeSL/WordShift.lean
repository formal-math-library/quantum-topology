import Canon.Lemmas.Hecke.Seminormal.LagPolyShift
import Canon.Lemmas.Hecke.Seminormal.TableauShift
import Canon.Lemmas.KazhdanWenzl.WordPathColumn
import Canon.Lemmas.VerlindeSL.PathIdemJucysMurphy

/-!
# The determinant shift of the path idempotents on words

For a map of comodules `g : W_m ⟶ W_m'` between comodules of words of `O_q(SL_n)`, the map
`g ⊗ 1 : W_(m+1) ⟶ W_(m'+1)` intertwines the actions of the multiplicative Jucys–Murphy elements
of the last strands, because these are the double braidings with the vector comodule, up to
scalars that depend on the lengths. When the lengths differ by `n`, the additive Jucys–Murphy
elements `L` of `m + 1` strands and `L'` of `n + m + 1` strands satisfy
`L' (g ⊗ 1) = (g ⊗ 1) (1 + q ^ 2 L)`: the contents of the cells are shifted by one column.

Consequently, if the idempotent of a standard tableau `C` with `n` cells factors as `r ≫ i`
through the words of length `0`, the idempotent of a tableau `S'` that begins with `C` and
continues like a tableau `S` moved one column to the right
(`HeckeAlgebraB.ContentRep.IsColumnShift`) is `(r ⊗ 1) ≫ p_S ≫ (i ⊗ 1)`. For the column tableau
`C`, whose idempotent is the determinant functional followed by the determinant vector, the
idempotent of `S'` is negligible when that of `S` is, and is a retraction onto the unit comodule
when that of `S` is.

* `VerlindeSL.wordWhiskerHom`: `g ⊗ 1` for a map of comodules between comodules of words.
* `VerlindeSL.heckeEnd_pathJm_comp_wordWhiskerHom`, `heckeEnd_aeval_pathJm_comp_wordWhiskerHom`:
  the intertwining relation for lengths that differ by `n`, and its form for polynomials.
* `VerlindeSL.wordShiftIn`, `VerlindeSL.wordShiftOut`: the maps `i ⊗ 1` and `r ⊗ 1` on words of
  all lengths.
* `VerlindeSL.pathIdem_eq_of_isColumnShift`: the idempotent of the shifted tableau.
* `VerlindeSL.isNegligible_pathIdem_of_isColumnShift`,
  `VerlindeSL.exists_unit_retract_pathIdem_of_isColumnShift`: the two consequences for the
  column tableau.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial CategoryTheory
  MonoidalCategory QuantumGroup

namespace CategoryTheory

variable {k : Type*} [CommRing k] {D : Type*} [Category D] [Preadditive D] [Linear k D]

/-- If `a ≫ g = g ≫ σ(b)` for endomorphisms `a` of `A` and `b` of `B`, a morphism `g : A ⟶ B`
and a polynomial `σ`, then `P(a) ≫ g = g ≫ P(σ(b))` for every polynomial `P`. -/
theorem aeval_comp_eq_comp_aeval_comp {A B : D} (a : End A) (b : End B) (g : A ⟶ B) (σ : k[X])
    (h : a ≫ g = g ≫ aeval b σ) (P : k[X]) : aeval a P ≫ g = g ≫ aeval b (P.comp σ) := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, C_comp, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      End.one_def, End.one_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]
  | add P Q hP hQ =>
    rw [map_add, add_comp, map_add, Preadditive.add_comp, Preadditive.comp_add, hP, hQ]
  | monomial j r ih =>
    have e1 : (C r * X ^ (j + 1) : k[X]) = C r * X ^ j * X := by rw [pow_succ, mul_assoc]
    have e2 : aeval a (C r * X ^ j * X) = a ≫ aeval a (C r * X ^ j) := by
      rw [map_mul (aeval a) (C r * X ^ j) X, aeval_X, End.mul_def]
    have e3 : aeval b ((C r * X ^ j * X).comp σ) =
        aeval b σ ≫ aeval b ((C r * X ^ j).comp σ) := by
      rw [mul_comp, X_comp, map_mul (aeval b), End.mul_def]
    rw [e1, e2, e3, Category.assoc, ih, ← Category.assoc, h, Category.assoc]

/-- From `u (J' ≫ G) = v (G ≫ J)` with `J = a (1 + (t - 1) L)`, `J' = b (1 + (t - 1) L')` and
`u b t = v a`: `L' ≫ G = G + t (G ≫ L)`. -/
theorem comp_eq_add_smul_comp_of_smul_comp_eq {K : Type*} [Field K] {E : Type*} [Category E]
    [Preadditive E] [Linear K E] {A B : E} (G : B ⟶ A) (L J : A ⟶ A) (L' J' : B ⟶ B)
    (u v a b t : K) (hJ : J = a • (𝟙 A + (t - 1) • L)) (hJ' : J' = b • (𝟙 B + (t - 1) • L'))
    (h : u • (J' ≫ G) = v • (G ≫ J)) (hs : u * b * t = v * a) (hv : u * b * (t - 1) ≠ 0) :
    L' ≫ G = G + t • (G ≫ L) := by
  subst hJ hJ'
  simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Category.comp_id, smul_smul] at h
  rw [← hs] at h
  refine smul_right_injective _ hv ?_
  dsimp only
  linear_combination (norm := module) h

end CategoryTheory

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The map `f ⊗ 1` between the comodules of words of lengths `m + 1` and `m' + 1`, for a map of
comodules `f` between the comodules of words of lengths `m` and `m'`: the action of `f` on all
letters but the last. -/
noncomputable def wordWhiskerHom {m m' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m') :
    OqSL.wordComodule q n (m + 1) ⟶ OqSL.wordComodule q n (m' + 1) :=
  (OqSL.wordSuccIso q n m).hom ≫ f ▷ OqSL.vectorComodule q n ≫ (OqSL.wordSuccIso q n m').inv

theorem wordWhisker_eq_wordWhiskerHom (m : ℕ) (f : End (OqSL.wordComodule q n m)) :
    wordWhisker q n m f = wordWhiskerHom f :=
  wordWhisker_apply m f

@[simp]
theorem wordWhiskerHom_id (m : ℕ) :
    wordWhiskerHom (𝟙 (OqSL.wordComodule q n m)) = 𝟙 (OqSL.wordComodule q n (m + 1)) := by
  rw [wordWhiskerHom, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

theorem wordWhiskerHom_comp {m m' m'' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m')
    (g : OqSL.wordComodule q n m' ⟶ OqSL.wordComodule q n m'') :
    wordWhiskerHom (f ≫ g) = wordWhiskerHom f ≫ wordWhiskerHom g := by
  simp only [wordWhiskerHom, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

/-- The map `f ⊗ 1` is the conjugate, by the isomorphisms of the words with the tensor powers of
the vector comodule, of the map `f' ⊗ V` of the tensor powers, `f'` the conjugate of `f`. -/
theorem wordWhiskerHom_eq_conj {m m' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m') :
    wordWhiskerHom f = (OqSL.wordLpowIso q n (m + 1)).hom ≫
      ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m').hom) ▷
        OqSL.vectorComodule q n ≫ (OqSL.wordLpowIso q n (m' + 1)).inv := by
  rw [wordWhiskerHom, OqSL.wordLpowIso_succ, OqSL.wordLpowIso_succ]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc]

/-- **Jucys–Murphy elements are natural on words.** For every map of comodules `f` between the
comodules of words of lengths `m` and `m'`, the map `f ⊗ 1` intertwines the actions of the
multiplicative Jucys–Murphy elements of the last strands, up to the scalars `(c / q) ^ (2 m)`
and `(c / q) ^ (2 m')` of the double braiding, `c ^ n q = 1`. -/
theorem heckeEnd_jmMul_comp_wordWhiskerHom {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) {m m' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m') :
    (c * (↑q⁻¹ : ℂ)) ^ (2 * m) •
        (OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          wordWhiskerHom f) =
      (c * (↑q⁻¹ : ℂ)) ^ (2 * m') •
        (wordWhiskerHom f ≫
          OqSL.heckeEnd q n (m' + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m')) := by
  have h := lpowHecke_jmMul_comp_whiskerRight hc
    ((OqSL.wordLpowIso q n m).inv ≫ f ≫ (OqSL.wordLpowIso q n m').hom)
  rw [OqSL.lpowHecke_apply, OqSL.lpowHecke_apply] at h
  have h1 := congrArg (fun z => (OqSL.wordLpowIso q n (m + 1)).hom ≫ z ≫
    (OqSL.wordLpowIso q n (m' + 1)).inv) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    Linear.comp_smul, Linear.smul_comp] at h1
  rw [wordWhiskerHom_eq_conj]
  simp only [Category.assoc]
  exact h1

/-- The action of the multiplicative Jucys–Murphy element of the last strand on words, in terms
of the additive one. -/
theorem heckeEnd_jmMul_eq (m : ℕ) :
    OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) =
      ((q : ℂ) ^ 2) ^ m • ((1 : End (OqSL.wordComodule q n (m + 1))) +
        ((q : ℂ) ^ 2 - 1) • OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m)) := by
  rw [OqSL.jmMul_eq_pathJm, map_smul, map_add, map_one, map_smul]

/-- The scalars of the double braiding on words whose lengths differ by `n`. -/
theorem doubleBraid_scalar_mul {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) (m : ℕ) :
    (c * (↑q⁻¹ : ℂ)) ^ (2 * (n + m)) * ((q : ℂ) ^ 2) ^ (n + m) * (q : ℂ) ^ 2 =
      (c * (↑q⁻¹ : ℂ)) ^ (2 * m) * ((q : ℂ) ^ 2) ^ m := by
  have hq0 : (q : ℂ) ≠ 0 := Units.ne_zero q
  have h1 : (↑q⁻¹ : ℂ) * (q : ℂ) = 1 := by rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ hq0]
  calc (c * (↑q⁻¹ : ℂ)) ^ (2 * (n + m)) * ((q : ℂ) ^ 2) ^ (n + m) * (q : ℂ) ^ 2
      = (c ^ n * (q : ℂ)) ^ 2 * ((↑q⁻¹ : ℂ) * (q : ℂ)) ^ (2 * n) *
          ((c * (↑q⁻¹ : ℂ)) ^ (2 * m) * ((q : ℂ) ^ 2) ^ m) := by ring
    _ = (c * (↑q⁻¹ : ℂ)) ^ (2 * m) * ((q : ℂ) ^ 2) ^ m := by
        rw [hc, h1, one_pow, one_pow, one_mul, one_mul]

/-- The value of the polynomial `1 + q ^ 2 X` at an endomorphism of words. -/
theorem aeval_one_add_mul_X (m : ℕ) (L : End (OqSL.wordComodule q n m)) :
    aeval L (1 + C ((q : ℂ) ^ 2) * X) =
      (1 : End (OqSL.wordComodule q n m)) + (q : ℂ) ^ 2 • L := by
  rw [map_add, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- **Shift of the contents by one column.** For a map of comodules `g` from the words of
length `n + m` to the words of length `m`, the additive Jucys–Murphy elements `L` of the last
strand of `m + 1` strands and `L'` of `n + m + 1` strands satisfy
`L' ≫ (g ⊗ 1) = (g ⊗ 1) ≫ (1 + q ^ 2 L)`. -/
theorem heckeEnd_pathJm_comp_wordWhiskerHom (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {m : ℕ}
    (g : OqSL.wordComodule q n (n + m) ⟶ OqSL.wordComodule q n m) :
    OqSL.heckeEnd q n (n + m + 1) (OqSL.pathJm q (n + m + 1) (n + m)) ≫ wordWhiskerHom g =
      wordWhiskerHom g ≫ aeval (OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m))
        (1 + C ((q : ℂ) ^ 2) * X) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((↑q⁻¹ : ℂ)) (Nat.pos_of_ne_zero hn)
  have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc]; simp
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn, zero_mul] at hc'
    exact zero_ne_one hc'
  have hq0 : (q : ℂ) ≠ 0 := Units.ne_zero q
  have hv : (c * (↑q⁻¹ : ℂ)) ^ (2 * (n + m)) * ((q : ℂ) ^ 2) ^ (n + m) * ((q : ℂ) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc0 (Units.ne_zero _)))
      (pow_ne_zero _ (pow_ne_zero _ hq0))) (sub_ne_zero.2 hq)
  have key := comp_eq_add_smul_comp_of_smul_comp_eq (wordWhiskerHom g)
    (OqSL.heckeEnd q n (m + 1) (OqSL.pathJm q (m + 1) m))
    (OqSL.heckeEnd q n (m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m))
    (OqSL.heckeEnd q n (n + m + 1) (OqSL.pathJm q (n + m + 1) (n + m)))
    (OqSL.heckeEnd q n (n + m + 1) (jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n + m)))
    _ _ _ _ ((q : ℂ) ^ 2) (heckeEnd_jmMul_eq m) (heckeEnd_jmMul_eq (n + m))
    (heckeEnd_jmMul_comp_wordWhiskerHom hc' g) (doubleBraid_scalar_mul hc' m) hv
  rw [key, aeval_one_add_mul_X]
  exact ((Preadditive.comp_add _ _ _ _ _ _).trans
    (congrArg₂ _ (Category.comp_id _) (Linear.comp_smul _ _ _ _ _ _))).symm

/-- The shift of the contents by one column for polynomials in the last Jucys–Murphy element:
`P(L') ≫ (g ⊗ 1) = (g ⊗ 1) ≫ P(1 + q ^ 2 L)` for a map of comodules `g` from the words of
length `n + m` to the words of length `m`. -/
theorem heckeEnd_aeval_pathJm_comp_wordWhiskerHom (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {m : ℕ}
    (g : OqSL.wordComodule q n (n + m) ⟶ OqSL.wordComodule q n m) (P : ℂ[X]) :
    OqSL.heckeEnd q n (n + m + 1) (aeval (OqSL.pathJm q (n + m + 1) (n + m)) P) ≫
        wordWhiskerHom g =
      wordWhiskerHom g ≫ OqSL.heckeEnd q n (m + 1)
        (aeval (OqSL.pathJm q (m + 1) m) (P.comp (1 + C ((q : ℂ) ^ 2) * X))) := by
  rw [← aeval_algHom_apply, ← aeval_algHom_apply]
  exact aeval_comp_eq_comp_aeval_comp _ _ _ _ (heckeEnd_pathJm_comp_wordWhiskerHom hn hq g) P

/-! ### The shift maps -/

/-- The maps `i ⊗ 1` from the words of length `k` to the words of length `n + k`, for a map of
comodules `i` from the words of length `0` to the words of length `n`: the map `i` in front of
the word. -/
noncomputable def wordShiftIn (i : OqSL.wordComodule q n 0 ⟶ OqSL.wordComodule q n n) :
    ∀ k : ℕ, OqSL.wordComodule q n k ⟶ OqSL.wordComodule q n (n + k)
  | 0 => i
  | k + 1 => wordWhiskerHom (wordShiftIn i k)

/-- The maps `r ⊗ 1` from the words of length `n + k` to the words of length `k`, for a map of
comodules `r` from the words of length `n` to the words of length `0`: the map `r` on the first
`n` letters. -/
noncomputable def wordShiftOut (r : OqSL.wordComodule q n n ⟶ OqSL.wordComodule q n 0) :
    ∀ k : ℕ, OqSL.wordComodule q n (n + k) ⟶ OqSL.wordComodule q n k
  | 0 => r
  | k + 1 => wordWhiskerHom (wordShiftOut r k)

/-- If `i ≫ r = 1`, then `(i ⊗ 1) ≫ (r ⊗ 1) = 1` on words of every length. -/
theorem wordShiftIn_comp_wordShiftOut {i : OqSL.wordComodule q n 0 ⟶ OqSL.wordComodule q n n}
    {r : OqSL.wordComodule q n n ⟶ OqSL.wordComodule q n 0} (h : i ≫ r = 𝟙 _) (k : ℕ) :
    wordShiftIn i k ≫ wordShiftOut r k = 𝟙 _ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change wordWhiskerHom (wordShiftIn i k) ≫ wordWhiskerHom (wordShiftOut r k) = 𝟙 _
    rw [← wordWhiskerHom_comp, ih, wordWhiskerHom_id]

/-- **The idempotent of a shifted tableau.** Let the idempotent on words of a standard tableau
`C` with `n` cells be `r ≫ i` for maps of comodules `r`, `i` to and from the words of length
`0`. If the tableau `S'` begins with `C` and continues like the tableau `S` moved one column to
the right, then the idempotent of `S'` is `(r ⊗ 1) ≫ p_S ≫ (i ⊗ 1)`. -/
theorem pathIdem_eq_of_isColumnShift (hn : n ≠ 0) (hq : (q : ℂ) ^ 2 ≠ 1) {C : Std n}
    (i : OqSL.wordComodule q n 0 ⟶ OqSL.wordComodule q n n)
    (r : OqSL.wordComodule q n n ⟶ OqSL.wordComodule q n 0)
    (hC : OqSL.pathIdem q n n C = r ≫ i) {m : ℕ} {S : Std m} {S' : Std (n + m)}
    (h : IsColumnShift n C m S S') :
    OqSL.pathIdem q n (n + m) S' =
      wordShiftOut r m ≫ OqSL.pathIdem q n m S ≫ wordShiftIn i m := by
  induction h with
  | zero S =>
    have h1 : OqSL.pathIdem q n 0 S = 𝟙 _ := by
      rw [OqSL.pathIdem, OqSL.pathElt_zero, map_one]
      rfl
    rw [h1, Category.id_comp]
    exact hC
  | @succ m S S' _ hc ha ih =>
    have e := lagPoly_comp_shift (q ^ 2) n ha (S.content (Fin.last m))
    rw [Units.val_pow_eq_pow_val] at e
    have key : OqSL.pathIdem q n (n + m + 1) S' =
        wordWhiskerHom (wordShiftOut r m) ≫ OqSL.pathIdem q n (m + 1) S ≫
          wordWhiskerHom (wordShiftIn i m) := by
      rw [pathIdem_eq_heckeEnd_comp_wordWhisker S', pathIdem_eq_heckeEnd_comp_wordWhisker S, ih,
        wordWhisker_eq_wordWhiskerHom, wordWhisker_eq_wordWhiskerHom, wordWhiskerHom_comp,
        wordWhiskerHom_comp, ← Category.assoc,
        heckeEnd_aeval_pathJm_comp_wordWhiskerHom hn hq, hc, e]
      simp only [Category.assoc]
    exact key

/-! ### The column tableau -/

/-- A negligible endomorphism between two maps of comodules is negligible. -/
theorem IsNegligible.comp_comp {X Y : FDComod ℂ (OqSL ℂ q n).1} {f : X ⟶ X}
    (hf : IsNegligible f) (a : Y ⟶ X) (b : X ⟶ Y) : IsNegligible (a ≫ f ≫ b) := fun g => by
  rw [Category.assoc, quantumTrace_comp_comm, Category.assoc, Category.assoc]
  exact hf (b ≫ g ≫ a)

/-- The idempotent of a tableau that begins with the column tableau with `n` cells and continues
like the tableau `S` moved one column to the right is the idempotent of `S` between the
determinant functional and the determinant vector on the first `n` letters. -/
theorem exists_pathIdem_eq_of_isColumnShift (hn : n ≠ 0) (hnl : n < orderOf (q ^ 2)) {m : ℕ}
    {S : Std m} {S' : Std (n + m)} (h : IsColumnShift n (Std.column n) m S S') :
    ∃ (ι : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n (n + m))
      (ρ : OqSL.wordComodule q n (n + m) ⟶ OqSL.wordComodule q n m),
      ι ≫ ρ = 𝟙 _ ∧ OqSL.pathIdem q n (n + m) S' = ρ ≫ OqSL.pathIdem q n m S ≫ ι := by
  have hq : (q : ℂ) ^ 2 ≠ 1 := by
    intro h1
    have h2 : q ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])
    rw [h2, orderOf_one] at hnl
    omega
  refine ⟨wordShiftIn ((OqSL.wordZeroIso q n).hom ≫ OqSL.detIn q n) m,
    wordShiftOut (OqSL.detOut q n ≫ (OqSL.wordZeroIso q n).inv) m,
    wordShiftIn_comp_wordShiftOut ?_ m, pathIdem_eq_of_isColumnShift hn hq _ _ ?_ h⟩
  · rw [Category.assoc, ← Category.assoc (OqSL.detIn q n), OqSL.detIn_detOut_of_lt_orderOf hnl,
      Category.id_comp, Iso.hom_inv_id]
  · rw [OqSL.pathIdem_column hnl, Category.assoc, Iso.inv_hom_id_assoc]

/-- If the idempotent of the tableau `S` is negligible, so is the idempotent of every tableau
that begins with the column tableau with `n` cells and continues like `S` moved one column to
the right. -/
theorem isNegligible_pathIdem_of_isColumnShift (hn : n ≠ 0) (hnl : n < orderOf (q ^ 2)) {m : ℕ}
    {S : Std m} {S' : Std (n + m)} (h : IsColumnShift n (Std.column n) m S S')
    (hS : IsNegligible (OqSL.pathIdem q n m S)) : IsNegligible (OqSL.pathIdem q n (n + m) S') := by
  obtain ⟨ι, ρ, -, h1⟩ := exists_pathIdem_eq_of_isColumnShift hn hnl h
  rw [h1]
  exact hS.comp_comp ρ ι

/-- If the idempotent of the tableau `S` is a retraction onto the unit comodule followed by its
section, so is the idempotent of every tableau that begins with the column tableau with `n`
cells and continues like `S` moved one column to the right. -/
theorem exists_unit_retract_pathIdem_of_isColumnShift (hn : n ≠ 0) (hnl : n < orderOf (q ^ 2))
    {m : ℕ} {S : Std m} {S' : Std (n + m)} (h : IsColumnShift n (Std.column n) m S S')
    (ν : 𝟙_ (FDComod ℂ (OqSL ℂ q n).1) ⟶ OqSL.wordComodule q n m)
    (π : OqSL.wordComodule q n m ⟶ 𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) (h1 : ν ≫ π = 𝟙 _)
    (h2 : π ≫ ν = OqSL.pathIdem q n m S) :
    ∃ (ν' : 𝟙_ (FDComod ℂ (OqSL ℂ q n).1) ⟶ OqSL.wordComodule q n (n + m))
      (π' : OqSL.wordComodule q n (n + m) ⟶ 𝟙_ (FDComod ℂ (OqSL ℂ q n).1)),
      ν' ≫ π' = 𝟙 _ ∧ π' ≫ ν' = OqSL.pathIdem q n (n + m) S' := by
  obtain ⟨ι, ρ, h3, h4⟩ := exists_pathIdem_eq_of_isColumnShift hn hnl h
  refine ⟨ν ≫ ι, ρ ≫ π, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc ι, h3, Category.id_comp, h1]
  · rw [h4, ← h2]
    simp only [Category.assoc]

end VerlindeSL
