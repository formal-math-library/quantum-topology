import Canon.RepresentationTheory.Endoscopy.OrbitalIntegral
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Endoscopy.OrbitalIntegral

section Finite

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The normalised counting measure `(1 / |G|) · count` on a finite group. -/
def normCount (H : Type*) [Finite H] [MeasurableSpace H] : Measure H :=
  (Nat.card H : ENNReal)⁻¹ • Measure.count

omit [TopologicalSpace G] [DiscreteTopology G] [DiscreteMeasurableSpace G] in
/-- `normCount G (univ) = 1`. -/
theorem normCount_univ [MeasurableSingletonClass G] : normCount G Set.univ = 1 := by
  have := Fintype.ofFinite G
  rw [normCount, Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_natCard,
    ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Counting measure on a finite discrete group is a Haar measure. -/
theorem isHaarMeasure_count : (Measure.count : Measure G).IsHaarMeasure where
  lt_top_of_isCompact K _ := by
    have := Fintype.ofFinite G
    exact (Measure.count_apply_lt_top.2 K.toFinite)
  map_mul_left_eq_self := Measure.IsMulLeftInvariant.map_mul_left_eq_self
  open_pos U _ hU := (Measure.count_ne_zero_iff).2 hU

/-- The normalised counting measure on a finite discrete group is a Haar measure. -/
theorem isHaarMeasure_normCount : (normCount G).IsHaarMeasure := by
  have := isHaarMeasure_count (G := G)
  exact Measure.IsHaarMeasure.smul (μ := Measure.count)
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.2 (by exact_mod_cast (Nat.card_pos (α := G)).ne'))

/-- `I × (I \ G) ≃ G`, `(t, q) ↦ t · q.out`. -/
def rightCosetEquiv (I : Subgroup G) : I × Quotient (QuotientGroup.rightRel I) ≃ G where
  toFun p := p.1 * p.2.out
  invFun g := (⟨g * (Quotient.mk _ g : Quotient (QuotientGroup.rightRel I)).out⁻¹,
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel I) g)⟩,
    Quotient.mk _ g)
  left_inv p := by
    obtain ⟨t, q⟩ := p
    have hq : (Quotient.mk (QuotientGroup.rightRel I) (t * q.out)) = q := by
      conv_rhs => rw [← Quotient.out_eq q]
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      simp [mul_inv_rev]
    ext
    · simp [hq]
    · exact hq
  right_inv g := by simp

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Weil's formula for a finite discrete group: `dg` the normalised counting measure, `dt` the
counting measure on `I` and `dg/dt = |G|⁻¹ · count` on `I \ G` (so `vol(I \ G) = 1 / |I|`). -/
theorem weil_finite (I : Subgroup G) (φ : G → ℂ) :
    ∫ g, φ g ∂normCount G =
      ∫ q, ∫ t, φ (↑t * q.out) ∂(Measure.count : Measure I)
        ∂((Nat.card G : ENNReal)⁻¹ • Measure.count :
          Measure (Quotient (QuotientGroup.rightRel I))) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite I
  have := Fintype.ofFinite (Quotient (QuotientGroup.rightRel I))
  simp only [normCount, integral_smul_measure, integral_count]
  congr 1
  rw [← Equiv.sum_comp (rightCosetEquiv I), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The orbital measure of a finite discrete group `G` with `K = G`: `dg = dg/dt` normalised
counting measure (`vol(G) = 1`), `dt` counting measure on `I`. -/
def finiteOrbitalMeasure (I : Subgroup G) : MulAction.OrbitalMeasure (⊤ : Subgroup G) I where
  dh := normCount G
  isHaarMeasure_dh := isHaarMeasure_normCount
  dg_K := by rw [Subgroup.coe_top, normCount_univ]
  dt := Measure.count
  isHaarMeasure_dt := isHaarMeasure_count
  quot := (Nat.card G : ENNReal)⁻¹ • Measure.count
  weil φ _ _ := weil_finite I φ

end Finite

/-- `G = SL₂(𝔽₃)`, the group of `𝔽₃`-points of `SL₂`, with the discrete topology. -/
def SL23 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- The group structure of `SL₂(𝔽₃)`. -/
instance : Group SL23 := inferInstanceAs (Group (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))

/-- `SL₂(𝔽₃)` is finite. -/
instance : Finite SL23 := inferInstanceAs (Finite (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))

/-- The discrete topology on `SL₂(𝔽₃)`. -/
instance : TopologicalSpace SL23 := ⊥

/-- `SL₂(𝔽₃)` is discrete. -/
instance : DiscreteTopology SL23 := ⟨rfl⟩

/-- The discrete σ-algebra on `SL₂(𝔽₃)`. -/
instance : MeasurableSpace SL23 := ⊤

/-- `SL₂(𝔽₃)` is measurably discrete. -/
instance : DiscreteMeasurableSpace SL23 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The underlying matrix of an element of `SL₂(𝔽₃)`. -/
def mat (g : SL23) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  (show Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) from g).1

/-- `mat` is multiplicative. -/
theorem mat_mul (g h : SL23) : mat (g * h) = mat g * mat h :=
  Matrix.SpecialLinearGroup.coe_mul (show Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) from g) h

/-- `mat 1 = 1`. -/
theorem mat_one : mat 1 = 1 := Matrix.SpecialLinearGroup.coe_one

/-- The adjoint action of `SL₂(𝔽₃)` on `𝔤 = M₂(𝔽₃)`, `g • x = g x g⁻¹`. -/
instance : MulAction SL23 (Matrix (Fin 2) (Fin 2) (ZMod 3)) where
  smul g x := mat g * x * mat g⁻¹
  one_smul x := by
    change mat 1 * x * mat 1⁻¹ = x
    rw [inv_one, mat_one, Matrix.one_mul, Matrix.mul_one]
  mul_smul g h x := by
    change mat (g * h) * x * mat (g * h)⁻¹ = mat g * (mat h * x * mat h⁻¹) * mat g⁻¹
    rw [mul_inv_rev, mat_mul, mat_mul]
    simp only [Matrix.mul_assoc]

/-- The adjoint action, unfolded. -/
theorem smul_def (g : SL23) (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    g • x = mat g * x * mat g⁻¹ := rfl

/-- The adjoint action is linear: `g • (-x) = -(g • x)`. -/
theorem smul_neg' (g : SL23) (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) : g • (-x) = -(g • x) := by
  rw [smul_def, smul_def, Matrix.mul_neg, Matrix.neg_mul]

/-- The regular nilpotent `e = [[0, 1], [0, 0]] ∈ 𝔰𝔩₂(𝔽₃)`. -/
def e : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 0, 0]

/-- `I_e = I_{-e}` (the adjoint action is linear). -/
theorem stabilizer_neg_e : MulAction.stabilizer SL23 (-e) = MulAction.stabilizer SL23 e := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, smul_neg', neg_inj]

/-- `e` and `-e` are not `SL₂(𝔽₃)`-conjugate: the `(0,1)` entry of `g e g⁻¹` is `a²`, and `-1` is
not a square in `𝔽₃`. -/
theorem not_smul_e_eq_neg (g : SL23) : g • e ≠ -e := by
  intro h
  have hinv : mat g⁻¹ = Matrix.adjugate (mat g) :=
    Matrix.SpecialLinearGroup.coe_inv (show Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) from g)
  have h01 := congrFun (congrFun h 0) 1
  rw [smul_def, hinv, Matrix.adjugate_fin_two] at h01
  simp only [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.neg_apply] at h01
  have key : ∀ a : ZMod 3, a * a ≠ -1 := by decide
  exact key (mat g 0 0) (by linear_combination h01)

/-- The stable class of `e`: its `GL₂(𝔽₃)`-class, the union of the `SL₂(𝔽₃)`-classes of `e`
and `-e` (the nonzero nilpotents). -/
def stableClass : SubMulAction SL23 (Matrix (Fin 2) (Fin 2) (ZMod 3)) where
  carrier := {x | (∃ g : SL23, g • e = x) ∨ ∃ g : SL23, g • (-e) = x}
  smul_mem' h x hx := by
    rcases hx with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact Or.inl ⟨h * g, mul_smul _ _ _⟩
    · exact Or.inr ⟨h * g, mul_smul _ _ _⟩

/-- `e` lies in its stable class. -/
theorem e_mem : e ∈ stableClass := Or.inl ⟨1, one_smul _ _⟩

/-- `-e` lies in the stable class of `e`. -/
theorem neg_e_mem : -e ∈ stableClass := Or.inr ⟨1, one_smul _ _⟩

/-- `J = I_e(𝔽₃) = {±1} × U(𝔽₃)`, the centraliser of `e`. -/
abbrev Je : Subgroup SL23 := MulAction.stabilizer SL23 e

/-- An element of `I_e` commutes with `e` as a matrix. -/
theorem mat_mul_e_of_mem {x : SL23} (hx : x ∈ Je) : mat x * e = e * mat x := by
  have h : mat x * e * mat x⁻¹ = e := hx
  calc mat x * e = mat x * e * (mat x⁻¹ * mat x) := by
        rw [← mat_mul, inv_mul_cancel, mat_one, Matrix.mul_one]
    _ = e * mat x := by rw [← Matrix.mul_assoc, h]

/-- An element of `I_e` is upper triangular with equal diagonal entries. -/
theorem entries_of_mem {x : SL23} (hx : x ∈ Je) : mat x 1 0 = 0 ∧ mat x 1 1 = mat x 0 0 := by
  have h := mat_mul_e_of_mem hx
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    at h00 h01
  constructor
  · linear_combination -h00
  · linear_combination -h01

/-- `I_e = {±1} × U(𝔽₃)` is commutative. -/
theorem Je_comm {x y : SL23} (hx : x ∈ Je) (hy : y ∈ Je) : x * y = y * x := by
  obtain ⟨hx1, hx2⟩ := entries_of_mem hx
  obtain ⟨hy1, hy2⟩ := entries_of_mem hy
  apply Subtype.ext
  change mat (x * y) = mat (y * x)
  rw [mat_mul, mat_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    simp only [hx1, hx2, hy1, hy2] <;> ring

open Classical in
/-- The split form in the class of `γ`: `e` if `γ` is `SL₂(𝔽₃)`-conjugate to `e`, else `-e`. -/
def base (γ : stableClass) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  if ∃ g : SL23, g • e = (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) then e else -e

/-- `γ` is conjugate to `base γ`. -/
theorem exists_smul_base (γ : stableClass) :
    ∃ g : SL23, g • base γ = (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  unfold base
  split_ifs with h
  · exact h
  · exact γ.2.resolve_left h

/-- A chosen `g ∈ SL₂(𝔽₃)` with `g • base γ = γ`. -/
def rep (γ : stableClass) : SL23 := (exists_smul_base γ).choose

/-- `rep γ • base γ = γ`. -/
theorem rep_smul (γ : stableClass) :
    rep γ • base γ = (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  (exists_smul_base γ).choose_spec

/-- Being conjugate to `e` is a property of the `SL₂(𝔽₃)`-class. -/
theorem conj_e_smul_iff (g : SL23) (γ : stableClass) :
    (∃ h : SL23, h • e = ((g • γ : stableClass) : Matrix (Fin 2) (Fin 2) (ZMod 3))) ↔
      ∃ h : SL23, h • e = (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨g⁻¹ * h, ?_⟩
    rw [mul_smul, hh]
    exact inv_smul_smul g (γ : Matrix (Fin 2) (Fin 2) (ZMod 3))
  · rintro ⟨h, hh⟩
    refine ⟨g * h, ?_⟩
    rw [mul_smul, hh]
    rfl

/-- `base` is constant on `SL₂(𝔽₃)`-classes. -/
theorem base_smul (g : SL23) (γ : stableClass) : base (g • γ) = base γ := by
  unfold base
  congr 1
  exact propext (conj_e_smul_iff g γ)

/-- `I_{base γ} = I_e`. -/
theorem stabilizer_base (γ : stableClass) : MulAction.stabilizer SL23 (base γ) = Je := by
  unfold base
  split_ifs
  · rfl
  · exact stabilizer_neg_e

/-- The isomorphism `J = I_e ≃* I_γ`, conjugation by `rep γ`. -/
def isoJ (γ : stableClass) :
    Je ≃* MulAction.stabilizer SL23 (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  (MulEquiv.subgroupCongr (stabilizer_base γ).symm).trans
    (MulAction.stabilizerEquivStabilizer (rep_smul γ).symm)

/-- `J_a ≅ I_γ` is conjugation by `rep γ`. -/
theorem isoJ_apply (γ : stableClass) (j : Je) : (isoJ γ j : SL23) = rep γ * j * (rep γ)⁻¹ := by
  simp [isoJ, MulAction.stabilizerEquivStabilizer_apply]

/-- Canonicity: `J ≅ I_{gγ}` is `J ≅ I_γ` followed by `ad(g)` (as `I_e` is commutative). -/
theorem isoJ_smul (g : SL23) (γ : stableClass) (j : Je) :
    (isoJ (g • γ) j : SL23) = g * isoJ γ j * g⁻¹ := by
  set k := (g * rep γ)⁻¹ * rep (g • γ) with hk
  have hmem : k ∈ Je := by
    rw [← stabilizer_base γ, MulAction.mem_stabilizer_iff]
    calc k • base γ = (g * rep γ)⁻¹ • (rep (g • γ) • base (g • γ)) := by
          rw [base_smul, hk, mul_smul]
      _ = (g * rep γ)⁻¹ • (g • (γ : Matrix (Fin 2) (Fin 2) (ZMod 3))) := by
          rw [rep_smul]; rfl
      _ = base γ := by
          rw [mul_inv_rev, mul_smul, inv_smul_smul, ← rep_smul γ, inv_smul_smul]
  have hrep : rep (g • γ) = g * rep γ * k := by rw [hk, mul_inv_cancel_left]
  have hc : k * j = j * k := Je_comm hmem j.2
  rw [isoJ_apply, isoJ_apply, hrep]
  calc g * rep γ * k * ↑j * (g * rep γ * k)⁻¹ = g * rep γ * (k * ↑j) * k⁻¹ * (rep γ)⁻¹ * g⁻¹ := by
        group
    _ = g * (rep γ * ↑j * (rep γ)⁻¹) * g⁻¹ := by rw [hc]; group

open Classical in
/-- `inv(e, γ) ∈ H¹(𝔽₃, I_e) = 𝔽₃ˣ / 𝔽₃ˣ² ≅ ℤˣ`: `1` on the class of `e`, `-1` on that of `-e`. -/
def invE (γ : stableClass) : ℤˣ :=
  if ∃ g : SL23, g • e = (γ : Matrix (Fin 2) (Fin 2) (ZMod 3)) then 1 else -1

/-- `inv(e, -)` is constant on `SL₂(𝔽₃)`-classes. -/
theorem invE_smul (g : SL23) (γ : stableClass) : invE (g • γ) = invE γ := by
  unfold invE
  congr 1
  exact propext (conj_e_smul_iff g γ)

/-- Equal invariants give equal split forms. -/
theorem base_eq_of_invE_eq {γ γ' : stableClass} (h : invE γ = invE γ') : base γ = base γ' := by
  unfold invE at h
  unfold base
  split_ifs at h ⊢ <;> first | rfl | exact absurd h (by decide)

/-- `inv(e, -)` is injective on `SL₂(𝔽₃)`-classes. -/
theorem invE_injective (γ γ' : stableClass) (h : invE γ = invE γ') :
    ∃ g : SL23, g • γ = γ' := by
  refine ⟨rep γ' * (rep γ)⁻¹, Subtype.ext ?_⟩
  rw [SubMulAction.val_smul, mul_smul, ← rep_smul γ, inv_smul_smul, base_eq_of_invE_eq h,
    rep_smul]

/-- Model (Ngô, Définition 1.7.1, over `𝔽₃`): the κ-orbital data of the regular nilpotent class
of `𝔰𝔩₂(𝔽₃)`: stable class = `{±e}`-classes, `J = I_e` with counting measure, the orbital measures
of `SL₂(𝔽₃)` (`vol(G) = 1`), and `inv(e, -)` with values in `ℤˣ = 𝔽₃ˣ / 𝔽₃ˣ²`. -/
def kappaOrbitalDataSL23 :
    Endoscopy.KappaOrbitalData (⊤ : Subgroup SL23) stableClass
      (Measure.count : Measure Je) ℤˣ where
  basepoint := ⟨e, e_mem⟩
  iso := isoJ
  iso_smul := isoJ_smul
  meas γ := finiteOrbitalMeasure _
  dg_eq _ _ := rfl
  dt_eq γ := by
    refine (Measure.ext_iff_singleton.2 fun y => ?_).symm
    have := Fintype.ofFinite Je
    rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton y)]
    have hp : (isoJ γ) ⁻¹' {y} = {(isoJ γ).symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (isoJ γ).toEquiv.eq_symm_apply.symm
    change Measure.count _ = Measure.count _
    rw [Measure.count_singleton, hp, Measure.count_singleton]
  inv := invE
  inv_basepoint := if_pos ⟨1, one_smul _ _⟩
  inv_smul := invE_smul
  inv_injective := invE_injective

/-- The two classes are genuinely distinct: `inv(e, -e) = -1`. -/
theorem kappaOrbitalDataSL23_inv_neg : kappaOrbitalDataSL23.inv ⟨-e, neg_e_mem⟩ = -1 :=
  if_neg fun ⟨g, hg⟩ => not_smul_e_eq_neg g hg

/-- Model (Ngô §1.7 over `𝔽₃`): the orbital measure on `I_e \ SL₂(𝔽₃)`, `I_e` the centraliser of
the regular nilpotent `e` (order 6), `dg` normalised by `vol(SL₂(𝔽₃)) = 1`, `dt` counting measure.
-/
def orbitalMeasureSL23 : MulAction.OrbitalMeasure (⊤ : Subgroup SL23) Je :=
  finiteOrbitalMeasure Je

/-- Model (Ngô §1.13, finite-group form): the global orbital measure of `γ = e`, `G_γ = I_e`
carrying counting measure, `dg` normalised by `vol(G) = 1`. -/
def globalOrbitalMeasureSL23 : Endoscopy.GlobalOrbitalMeasure (⊤ : Subgroup SL23) Je e where
  toOrbitalMeasure := finiteOrbitalMeasure Je
  le_stabilizer := le_rfl
  dt_eq_count := rfl

end NT.Witnesses.RepresentationTheory.Endoscopy.OrbitalIntegral
