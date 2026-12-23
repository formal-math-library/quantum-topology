/-
Graded lines of order three as a modular crossed category over the trivial group.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryGaussSum

/-!
# Lines of order three

`ShortProofs.SurgeryTernary.ternary` is the category of vector spaces graded by `ZMod 3` with
trivial associator and the braiding `ω^(a b)`, as a crossed category over the trivial group.

* `ShortProofs.SurgeryTernary.isGModular_ternary`, `ShortProofs.SurgeryTernary.isNeutralRank_root`:
  it is modular, with rank `√3`.
* `ShortProofs.SurgeryTernary.neutralGaussSum_ternary`: its sums are `Δ₊ = i√3` and `Δ₋ = -i√3`.
* `ShortProofs.SurgeryTernary.colouredBraidTrace_ternary`: a closed braid coloured by lines has
  the value `ω` to the power of the quadratic form of its linking matrix.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology
  groupCohomology.mulAbelianCocycles₃
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim pivotalIso pivotalIso_naturality)
open ReshetikhinTuraev (Component)

namespace ShortProofs.SurgeryTernary

/-- The abelian cocycle with trivial associator and braiding `ω^(a b)`. -/
def cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ :=
  ofBicharacter (fun a b => char (a.toAdd * b.toAdd))
    (fun a b d => by rw [toAdd_mul, add_mul, AddChar.map_add_eq_mul])
    (fun a b d => by rw [toAdd_mul, mul_add, AddChar.map_add_eq_mul])

/-- Vector spaces graded by `ZMod 3` with the braiding `ω^(a b)`, over the trivial group. -/
abbrev ternary : BraidedGCrossed ℂ Unit (VecG ℂ (toCocycle cocycle)) :=
  VecG.crossedOfHom cocycle (1 : Multiplicative (ZMod 3) →* Unit)

/-- The category of vector spaces graded by `ZMod 3` with this braiding. -/
abbrev Lines := VecG ℂ (toCocycle cocycle)

theorem cocycle_assoc (a b c : Multiplicative (ZMod 3)) : (toCocycle cocycle).1 a b c = 1 := rfl

theorem cocycle_braid (a b : Multiplicative (ZMod 3)) :
    cocycle.1.2 a b = char (a.toAdd * b.toAdd) := rfl

theorem component_one (g : Unit) (X : VecG ℂ (toCocycle cocycle)) :
    ternary.grading.component g X := fun _ => Subsingleton.elim _ _

/-- All entries of a morphism are equal to a scalar. -/
def HasEntry {X Y : VecG ℂ (toCocycle cocycle)} (f : X ⟶ Y) (v : ℂ) : Prop :=
  ∀ p q, VecG.mat f p q = v

/-- An object with exactly one basis vector. -/
def IsLine (X : VecG ℂ (toCocycle cocycle)) : Prop :=
  Nonempty (Unique X.ι)

variable {X Y Z W : VecG ℂ (toCocycle cocycle)}

theorem IsLine.subsingleton (h : IsLine X) : Subsingleton X.ι := by
  obtain ⟨u⟩ := h
  infer_instance

theorem IsLine.tensor (hX : IsLine X) (hY : IsLine Y) : IsLine (X ⊗ Y) := by
  obtain ⟨u⟩ := hX
  obtain ⟨u'⟩ := hY
  exact ⟨{ default := (u.default, u'.default), uniq := fun p => Prod.ext (u.uniq _) (u'.uniq _) }⟩

theorem isLine_unit : IsLine (𝟙_ (VecG ℂ (toCocycle cocycle))) :=
  ⟨inferInstanceAs (Unique PUnit)⟩

theorem HasEntry.comp {f : X ⟶ Y} {g : Y ⟶ Z} {u v : ℂ} (hY : IsLine Y) (hf : HasEntry f u)
    (hg : HasEntry g v) : HasEntry (f ≫ g) (u * v) := fun p q => by
  obtain ⟨i⟩ := hY
  rw [VecG.mat_comp_apply, Fintype.sum_unique, hf, hg]

theorem hasEntry_id (hX : IsLine X) : HasEntry (𝟙 X) 1 := fun p q => by
  have := hX.subsingleton
  rw [Subsingleton.elim q p, VecG.mat_id_apply_self]

theorem hasEntry_eqToHom (hX : IsLine X) (e : X = Y) : HasEntry (eqToHom e) 1 := by
  subst e
  exact hasEntry_id hX

theorem HasEntry.whiskerRight {f : X ⟶ Y} {v : ℂ} (hf : HasEntry f v) (hZ : IsLine Z) :
    HasEntry (f ▷ Z) v := fun p q => by
  have := hZ.subsingleton
  exact (VecG.mat_whiskerRight f Z p q).trans ((if_pos (Subsingleton.elim _ _)).trans (hf _ _))

theorem HasEntry.whiskerLeft {f : X ⟶ Y} {v : ℂ} (hf : HasEntry f v) (hZ : IsLine Z) :
    HasEntry (Z ◁ f) v := fun p q => by
  have := hZ.subsingleton
  exact (VecG.mat_whiskerLeft Z f p q).trans ((if_pos (Subsingleton.elim _ _)).trans (hf _ _))

theorem hasEntry_associator (hX : IsLine X) (hY : IsLine Y) (hZ : IsLine Z) :
    HasEntry (α_ X Y Z).hom 1 ∧ HasEntry (α_ X Y Z).inv 1 := by
  have := hX.subsingleton
  have := hY.subsingleton
  have := hZ.subsingleton
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [VecG.mat_associator_hom, if_pos (Subsingleton.elim _ _), cocycle_assoc, Units.val_one]
  · rw [VecG.mat_associator_inv, if_pos (Subsingleton.elim _ _), cocycle_assoc, inv_one,
      Units.val_one]

/-- The scalar of the braiding of two lines of known degrees. -/
theorem hasEntry_braiding (hX : IsLine X) (hY : IsLine Y) {a b : ZMod 3}
    (ha : ∀ p, (X.deg p).toAdd = a) (hb : ∀ p, (Y.deg p).toAdd = b) :
    HasEntry (β_ X Y).hom (char (a * b)) ∧ HasEntry (β_ X Y).inv (char (-(a * b))) := by
  have := hX.subsingleton
  have := hY.subsingleton
  have := (hX.tensor hY).subsingleton
  have := (hY.tensor hX).subsingleton
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [VecG.mat_braiding_hom, if_pos (Subsingleton.elim _ _), cocycle_braid, ha, hb]
  · rw [VecG.braiding_inv_eq, VecG.mat_mono_apply, if_pos (Subsingleton.elim _ _), cocycle_braid,
      ha, hb, AddChar.map_neg_eq_inv]

theorem scalarTrace_of_hasEntry (hX : IsLine X) {f : X ⟶ X} {v : ℂ} (hf : HasEntry f v) :
    scalarTrace ℂ f = v := by
  obtain ⟨u⟩ := hX
  rw [VecG.scalarTrace_eq, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, hf]

theorem scalarDim_of_isLine (hX : IsLine X) : scalarDim ℂ X = 1 := by
  obtain ⟨u⟩ := hX
  rw [VecG.scalarDim_eq, Fintype.card_unique, Nat.cast_one]

/-- The unit isomorphism of the trivial action is the identity. -/
theorem unitIso_app (Z : VecG ℂ (toCocycle cocycle)) :
    (ternary.action.unitIso.hom.app Z : Z ⟶ Z) = 𝟙 Z :=
  BraidedGCrossed.ofBraided_unitIso_hom_app (VecG.gradingOfHom 1) _ Z

/-- The braiding of the neutral component is the braiding of the graded vector spaces. -/
theorem trivialBraiding_eq (hX : ternary.grading.component 1 X) :
    (ternary.trivialBraiding X hX Y).hom = (β_ X Y).hom := by
  rw [BraidedGCrossed.trivialBraiding_hom, unitIso_app]
  change (β_ X Y).hom ≫ 𝟙 Y ▷ X = _
  rw [id_whiskerRight, Category.comp_id]

/-- A representative family of simples consists of one line of each degree. -/
theorem exists_equiv_lines {N : ℕ} {R : Fin N → VecG ℂ (toCocycle cocycle)} {g : Unit}
    (h : ternary.grading.IsRepresentativeSimples ℂ g R) :
    ∃ e : Fin N ≃ ZMod 3, ∀ i, IsLine (R i) ∧ ∀ p, ((R i).deg p).toAdd = e i := by
  obtain ⟨e, he⟩ := VecG.exists_equiv_fibre (1 : Multiplicative (ZMod 3) →* Unit) g h
  refine ⟨e.trans ((Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).trans
    Multiplicative.toAdd), fun i => ?_⟩
  obtain ⟨⟨a, ha⟩, hd⟩ := he i
  exact ⟨⟨⟨⟨a⟩, ha⟩⟩, fun p => congrArg Multiplicative.toAdd (hd p)⟩

theorem eq_zero_or_double : ∀ a : ZMod 3, a = 0 ∨ a + a = 1 ∨ a + a = 2 := by decide

theorem three_eq_zero : (3 : ZMod 3) = 0 := rfl

theorem surjective_one : Function.Surjective (1 : Multiplicative (ZMod 3) →* Unit) :=
  fun _ => ⟨1, Subsingleton.elim _ _⟩

/-- The category of lines of order three is ribbon over the trivial group. -/
theorem isGRibbon_ternary : ternary.IsGRibbon := by
  refine ⟨fun g X _ => component_one _ _, fun g X => ⟨𝟙 _, ?_, ?_⟩, fun g X hX hY => ?_⟩
  · change 𝟙 (Xᘁ : Lines) ▷ X ≫ ε_ X (Xᘁ : Lines) = 𝟙 _ ≫ ε_ X (Xᘁ : Lines) ≫ 𝟙 _
    simp
  · change X ◁ 𝟙 (Xᘁ : Lines) ≫ (pivotalIso X).hom ▷ (Xᘁ : Lines) ≫
        ε_ (Xᘁ : Lines) ((Xᘁ : Lines)ᘁ : Lines) =
      𝟙 _ ≫ ((pivotalIso X).hom ▷ (Xᘁ : Lines) ≫
        ε_ (Xᘁ : Lines) ((Xᘁ : Lines)ᘁ : Lines)) ≫ 𝟙 _
    simp
  · have hθ : ∀ g (Z : VecG ℂ (toCocycle cocycle)) (hZ : ternary.grading.component g Z),
        (ternary.crossedTwist g Z hZ : Z ⟶ Z) =
          (pivotalTwist Lines pivotalIso pivotalIso_naturality).hom.app Z := fun g Z hZ =>
      BraidedGCrossed.ofBraided_kink (VecG.gradingOfHom 1) _ g Z hZ
    have hdual : rightAdjointMate
        ((pivotalTwist Lines pivotalIso pivotalIso_naturality).hom.app X) =
          (pivotalTwist Lines pivotalIso pivotalIso_naturality).hom.app
            (Xᘁ : Lines) := by
      rw [VecG.pivotalTwist_eq_twist]
      exact (VecG.isRibbon_twist cocycle).2 X
    have hl := (BraidedGCrossed.ofBraided_transport (k := ℂ) (VecG.gradingOfHom 1)
      (fun g h Z hZ => component_one _ Z) g
      (ternary.crossedTwist g⁻¹ (Xᘁ : Lines) hY)).trans
        ((hθ g⁻¹ _ hY).trans hdual.symm)
    refine (congrArg (fun f : (Xᘁ : Lines) ⟶ (Xᘁ : Lines) =>
      f ▷ X ≫ ε_ X (Xᘁ : Lines)) hl).trans ?_
    refine (rightAdjointMate_comp_evaluation _).trans ?_
    refine Eq.trans ?_ (congrArg (fun f : X ⟶ X =>
      (Xᘁ : Lines) ◁ f ≫ 𝟙 _ ≫ ε_ X (Xᘁ : Lines) ≫ 𝟙 _) (hθ g X hX)).symm
    simp

/-- The category of lines of order three is modular. -/
theorem isGModular_ternary : ternary.IsGModular := by
  refine ⟨VecG.isGFusion_gradingOfHom _ surjective_one, inferInstance, isGRibbon_ternary,
    fun n I hI => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_lines hI
  let b : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ℂˣ := fun g h =>
    cocycle.1.2 g h * cocycle.1.2 h g
  have hdet : (PairingMatrix.matrix b).det ≠ 0 := by
    refine (PairingMatrix.det_matrix_ne_zero_iff b
      (IsAbelianMulCocycle₃.pairing_mul_left cocycle.2)
      (IsAbelianMulCocycle₃.pairing_mul_right cocycle.2)).2 fun g hg => ?_
    have h1 := congrArg Units.val (hg (Multiplicative.ofAdd 1))
    rw [Units.val_mul, cocycle_braid, cocycle_braid, toAdd_ofAdd, mul_one, one_mul,
      ← Units.val_mul, ← AddChar.map_add_eq_mul, Units.val_one] at h1
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_one]
    generalize g.toAdd = a at h1 ⊢
    have ha : a = 0 ∨ a + a = 1 ∨ a + a = 2 := eq_zero_or_double a
    rcases ha with rfl | ha | ha
    · rfl
    · rw [ha, char_one'] at h1
      exact absurd h1 omega_ne_one
    · rw [ha, char_two'] at h1
      exact absurd ((mul_one omega).symm.trans ((congrArg (omega * ·) h1.symm).trans
        ((pow_succ' omega 2).symm.trans omega_cube))) omega_ne_one
  rw [← Matrix.det_submatrix_equiv_self (e.trans Multiplicative.ofAdd)] at hdet
  rw [isUnit_iff_ne_zero]
  convert hdet using 1
  refine congrArg Matrix.det ?_
  ext i j
  obtain ⟨hi, hdi⟩ := he i
  obtain ⟨hj, hdj⟩ := he j
  rw [Matrix.submatrix_apply, PairingMatrix.matrix_apply, Matrix.of_apply, trivialBraiding_eq,
    trivialBraiding_eq, scalarTrace_of_hasEntry (hi.tensor hj)
      ((hasEntry_braiding hi hj hdi hdj).1.comp (hj.tensor hi)
        (hasEntry_braiding hj hi hdj hdi).1)]
  exact (Units.val_mul _ _).symm

/-- `√3` is a rank of the lines of order three. -/
theorem isNeutralRank_root : DefectTQFT.IsNeutralRank ternary root := by
  rw [DefectTQFT.isNeutralRank_iff_sum_sq inferInstance]
  intro N R hR
  obtain ⟨e, he⟩ := exists_equiv_lines hR
  rw [root_sq, Finset.sum_congr rfl fun i _ => by rw [scalarDim_of_isLine (he i).1, one_pow],
    Finset.sum_const, nsmul_one, Finset.card_univ, Fintype.card_congr e, ZMod.card]
  norm_num

/-- The Gauss sums: `Δ₊ = i√3` and `Δ₋ = -i√3`. -/
theorem neutralGaussSum_ternary {N : ℕ} {R : Fin N → VecG ℂ (toCocycle cocycle)}
    (hR : ternary.grading.IsRepresentativeSimples ℂ 1 R) :
    DefectTQFT.neutralGaussSum ternary R hR.mem true = Complex.I * root ∧
      DefectTQFT.neutralGaussSum ternary R hR.mem false = -(Complex.I * root) := by
  obtain ⟨e, he⟩ := exists_equiv_lines hR
  have key : ∀ i, (ternary.trivialBraiding (R i) (hR.mem i) (R i)).inv = (β_ (R i) (R i)).inv :=
    fun i => by
      rw [← cancel_epi (ternary.trivialBraiding (R i) (hR.mem i) (R i)).hom, Iso.hom_inv_id,
        trivialBraiding_eq, Iso.hom_inv_id]
  have h2 : ∀ i, scalarDim ℂ (R i) = 1 := fun i => scalarDim_of_isLine (he i).1
  constructor
  · unfold DefectTQFT.neutralGaussSum
    rw [Finset.sum_congr rfl fun i _ => by
      rw [cond_true, h2, one_mul, trivialBraiding_eq,
        scalarTrace_of_hasEntry ((he i).1.tensor (he i).1)
          (hasEntry_braiding (he i).1 (he i).1 (he i).2 (he i).2).1],
      e.sum_comp (fun a => (char (a * a) : ℂ))]
    have h := sum_char_sq 1 one_ne_zero
    simp only [one_mul, sq] at h
    rw [h, show (1 : ZMod 3).valMinAbs = 1 from rfl, Int.cast_one, mul_one]
  · unfold DefectTQFT.neutralGaussSum
    rw [Finset.sum_congr rfl fun i _ => by
      rw [cond_false, h2, one_mul, key,
        scalarTrace_of_hasEntry ((he i).1.tensor (he i).1)
          (hasEntry_braiding (he i).1 (he i).1 (he i).2 (he i).2).2],
      e.sum_comp (fun a => (char (-(a * a)) : ℂ))]
    have h := sum_char_sq (-1) (by decide)
    simp only [neg_one_mul, sq] at h
    rw [h, show (-1 : ZMod 3).valMinAbs = -1 from rfl, Int.cast_neg, Int.cast_one, mul_neg_one]

section Braid

variable {n : ℕ}

section Rows

variable {ι : Type} (V : ι → Lines) (x : ι → ZMod 3)

theorem adjSwap_eq (i : Fin (n - 1)) :
    Braid.BraidGroup.adjSwap n i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := rfl

/-- Over the trivial group a crossing exchanges the two neighbours in the row. -/
theorem crossRow_ofFn (d : ι → Unit) : ∀ {n : ℕ} (f : Fin n → Unit × ι) (i : ℕ) (e : Bool)
    (hi : i + 1 < n), DefectTQFT.crossRow d i e (List.ofFn f) =
      List.ofFn fun a => f (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ a)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | 1, _, _, _, hi => absurd hi (by omega)
  | n + 2, f, 0, e, _ => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    cases e <;>
      simp [DefectTQFT.crossRow, Equiv.swap_apply_def, Fin.ext_iff]
  | n + 2, f, i + 1, e, hi => by
    rw [List.ofFn_succ]
    conv_rhs => rw [List.ofFn_succ]
    refine Eq.trans (b := f 0 :: DefectTQFT.crossRow d i e (List.ofFn fun a => f a.succ)) rfl ?_
    rw [crossRow_ofFn d (fun a => f a.succ) i e (by omega)]
    have h0 : Equiv.swap (⟨i + 1, by omega⟩ : Fin (n + 2)) ⟨i + 1 + 1, hi⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [h0]
    congr 2
    funext a
    congr 1
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ, add_left_inj]
    split_ifs <;> simp

/-- Over the trivial group a crossing made twice changes nothing. -/
theorem crossRow_crossRow (d : ι → Unit) : ∀ (i : ℕ) (e : Bool) (r : List (Unit × ι)),
    DefectTQFT.crossRow d i e (DefectTQFT.crossRow d i e r) = r
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (a :: ·) (crossRow_crossRow d i e r)

variable (hV : ∀ c, IsLine (V c) ∧ ∀ p, ((V c).deg p).toAdd = x c)

include hV

theorem isLine_rowObj : ∀ r : List (Unit × ι), IsLine (DefectTQFT.rowObj ternary V r)
  | [] => isLine_unit
  | a :: r => IsLine.tensor (X := (V a.2)) (hV a.2).1 (isLine_rowObj r)

/-- The scalar of a crossing of lines is the braiding scalar of the two strands. -/
theorem hasEntry_crossHom (d : ι → Unit) (hd : ∀ c, ternary.grading.component (d c) (V c)) :
    ∀ (i : ℕ) (e : Bool) (r : List (Unit × ι)) (h : i + 1 < r.length),
      HasEntry (DefectTQFT.crossHom ternary d V hd i e r)
        (char ((if e then 1 else -1) * (x r[i].2 * x r[i + 1].2)))
  | _, _, [], h => absurd h (by simp)
  | 0, _, [_], h => absurd h (by simp)
  | 0, true, a :: b :: r, _ => by
    have la := (hV a.2).1
    have lb := (hV b.2).1
    have lr := isLine_rowObj V x hV r
    have hb := (hasEntry_braiding la lb (hV a.2).2 (hV b.2).2).1
    have h := (hasEntry_associator la lb lr).2.comp ((la.tensor lb).tensor lr)
      ((((hb.comp (lb.tensor la) ((hasEntry_id lb).whiskerRight la)).whiskerRight lr).comp
        ((lb.tensor la).tensor lr) (hasEntry_associator lb la lr).1))
    intro p q
    refine (h p q).trans ?_
    simp
  | 0, false, a :: b :: r, _ => by
    have la := (hV a.2).1
    have lb := (hV b.2).1
    have lr := isLine_rowObj V x hV r
    have hb := (hasEntry_braiding lb la (hV b.2).2 (hV a.2).2).2
    have h := (hasEntry_associator la lb lr).2.comp ((la.tensor lb).tensor lr)
      ((((((hasEntry_eqToHom la rfl).comp la (hasEntry_id la)).whiskerRight lb).comp
        (la.tensor lb) hb).whiskerRight lr).comp
          ((lb.tensor la).tensor lr) (hasEntry_associator lb la lr).1)
    intro p q
    refine (h p q).trans ?_
    simp [mul_comm]
  | i + 1, e, a :: r, h =>
    HasEntry.whiskerLeft (Z := V a.2)
      (hasEntry_crossHom d hd i e r (by simpa using h)) (hV a.2).1

/-- The scalar of a braid word, read from its top row. -/
theorem hasEntry_wordHom (d : ι → Unit) (hd : ∀ c, ternary.grading.component (d c) (V c))
    (lab : Fin n → ι) :
    ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) (r : List (Unit × ι)),
      DefectTQFT.wordRow d w r = List.ofFn (fun a => (((), lab (p a)) : Unit × ι)) →
      HasEntry (DefectTQFT.wordHom ternary d V hd w r)
        (char (-((∑ a, ∑ b, ((x (lab a)).val : ℤ) * ((x (lab b)).val : ℤ) *
          ReshetikhinTuraev.crossingAux w p a b : ℤ) : ZMod 3)))
  | [], _, r, _ => by
    simp only [ReshetikhinTuraev.crossingAux, mul_zero, Finset.sum_const_zero, Int.cast_zero,
      neg_zero, char_zero']
    exact hasEntry_id (isLine_rowObj V x hV r)
  | (i, e) :: w, p, r, h => by
    have hw : DefectTQFT.wordRow d w r = List.ofFn fun a =>
        (((), lab ((p * Braid.BraidGroup.adjSwap n i) a)) : Unit × ι) := by
      rw [← crossRow_crossRow d i.val e (DefectTQFT.wordRow d w r)]
      refine (congrArg (DefectTQFT.crossRow d i.val e) h).trans ?_
      rw [crossRow_ofFn d _ i.val e (by omega)]
      rfl
    have hl : i.val + 1 < (DefectTQFT.wordRow d w r).length := by
      rw [hw, List.length_ofFn]
      omega
    have hc := (hasEntry_wordHom d hd lab w (p * Braid.BraidGroup.adjSwap n i) r hw).comp
      (isLine_rowObj V x hV _) (hasEntry_crossHom V x hV d hd i.val e _ hl)
    intro p' q'
    refine (hc p' q').trans ?_
    rw [← Units.val_mul, ← AddChar.map_add_eq_mul, ReshetikhinTuraev.sum_crossingAux_cons]
    congr 2
    simp only [hw, List.getElem_ofFn, Equiv.Perm.mul_apply, adjSwap_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id]
    cases e
    · simp
      linear_combination -(x (lab (p ⟨i.val, by omega⟩)) * x (lab (p ⟨i.val + 1, by omega⟩))) *
        three_eq_zero
    · simp
      linear_combination (x (lab (p ⟨i.val, by omega⟩)) * x (lab (p ⟨i.val + 1, by omega⟩))) *
        three_eq_zero

end Rows

/-- The value of a closed braid coloured by lines is `ω` to the power of the quadratic form of
the linking matrix in the degrees of the colours. -/
theorem colouredBraidTrace_ternary {w : List (Fin (n - 1) × Bool)} (t : Fin n → Unit)
    (d : Component w → Unit) (V : Component w → Lines) (x : Component w → ZMod 3)
    (hV : ∀ c, IsLine (V c) ∧ ∀ p, ((V c).deg p).toAdd = x c)
    (hd : ∀ c, ternary.grading.component (d c) (V c))
    (ht : DefectTQFT.wordRow d w (DefectTQFT.slotRow w t) = DefectTQFT.slotRow w t) :
    DefectTQFT.colouredBraidTrace ternary w t d V hd ht =
      char (dotProduct x (((ReshetikhinTuraev.linkingMatrix w).map
        (Int.cast : ℤ → ZMod 3)).mulVec x)) := by
  have h0 := hasEntry_wordHom V x hV d hd (Component.mk w) w 1 (DefectTQFT.slotRow w t)
    (ht.trans rfl)
  unfold DefectTQFT.colouredBraidTrace
  rw [scalarTrace_of_hasEntry (isLine_rowObj V x hV _)
    (h0.comp (isLine_rowObj V x hV _) (hasEntry_eqToHom (isLine_rowObj V x hV _)
      (congrArg (DefectTQFT.rowObj ternary V) ht))), mul_one]
  congr 2
  have key : (∑ a, ∑ b, ((x (Component.mk w a)).val : ℤ) * ((x (Component.mk w b)).val : ℤ) *
      ReshetikhinTuraev.crossingAux w 1 a b) =
      ∑ c, ∑ c', 2 * ReshetikhinTuraev.linkingMatrix w c c' *
        (((x c).val : ℤ) * ((x c').val : ℤ)) := by
    simp only [ReshetikhinTuraev.two_mul_linkingMatrix, Finset.sum_mul]
    refine (ReshetikhinTuraev.sum_sum_sum_sum_ite (Component.mk w) _).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [h.1, h.2, ReshetikhinTuraev.crossing]
      ring
    · rw [zero_mul]
  rw [key]
  push_cast
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, ZMod.natCast_val, ZMod.cast_id,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  linear_combination -((ReshetikhinTuraev.linkingMatrix w c c' : ZMod 3) * x c * x c') *
    three_eq_zero

end Braid

end ShortProofs.SurgeryTernary

end
