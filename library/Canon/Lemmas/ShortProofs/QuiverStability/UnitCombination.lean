/-
The orbit of a stable representation avoids the destabilised ones and the zero of the line.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.DestabilisedClosed
import Canon.Lemmas.ShortProofs.QuiverStability.OrderedLevels
import Mathlib.Algebra.Group.Pi.Units

/-!
# A polynomial equal to one along the orbit

On `M_fr(Q, d) × ℂ`, with `g` acting by change of basis and on the line by `∏ det ^ (-θ)`, the
closure of the orbit of a point over a representation that is not destabilised misses the zero
of the line and the lines over the destabilised ones.  So some polynomial vanishing there is
equal to one on the orbit.  This is the Hilbert–Mumford criterion, read in a valuation ring of
the function field of `GL_d`.

## Main results

* `ShortProofs.QuiverStability.exists_unit_combination`.
-/

noncomputable section

universe u v w w'

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- Change of basis by invertible matrices. -/
def changeBasis {R : Type w} [CommRing R] (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ)
    (y : Q.Entry d → R) : Q.Entry d → R :=
  conjugate (fun v => (g v).val) (fun v => ((g v)⁻¹).val) y

theorem changeBasis_mul {R : Type w} [CommRing R]
    (g h : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) (y : Q.Entry d → R) :
    changeBasis (fun v => g v * h v) y = changeBasis g (changeBasis h y) := by
  simp only [changeBasis, conjugate_conjugate, Units.val_mul, _root_.mul_inv_rev]

theorem changeBasis_inv_changeBasis {R : Type w} [CommRing R]
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) (y : Q.Entry d → R) :
    changeBasis (fun v => (g v)⁻¹) (changeBasis g y) = y := by
  rw [← changeBasis_mul]
  simp [changeBasis, conjugate_one]

theorem map_changeBasis {R : Type w} {R' : Type w'} [CommRing R] [CommRing R'] (φ : R →+* R')
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) (y : Q.Entry d → R) :
    φ ∘ changeBasis g y =
      changeBasis (fun v => Units.map φ.mapMatrix.toMonoidHom (g v)) (φ ∘ y) :=
  funext fun e => (map_conjugate φ _ _ y e).trans rfl

/-- Change of basis by diagonal matrices scales each entry. -/
theorem changeBasis_diagonal {R : Type w} [CommRing R] (a : ∀ v, Fin (d v) → Rˣ)
    (y : Q.Entry d → R) (e : Q.Entry d) :
    changeBasis (fun v => Units.map (Matrix.diagonalRingHom (Fin (d v)) R).toMonoidHom
      (MulEquiv.piUnits.symm (a v))) y e =
      a (Q.doubledSource e.1) e.2.1 * y e *
        ((a (Q.doubledTarget e.1) e.2.2)⁻¹ : Rˣ) := by
  change (Matrix.diagonal (fun i => ((a (Q.doubledSource e.1) i : Rˣ) : R)) * arrowMatrix y e.1 *
    Matrix.diagonal (fun j => (((a (Q.doubledTarget e.1) j)⁻¹ : Rˣ) : R))) e.2.1 e.2.2 = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

variable [Fintype Q.I₀]

/-- The weight `∏ det ^ (-θ)` of invertible matrices at the vertices. -/
def weightUnit {R : Type w} [CommRing R] (θ : Q.I₀ → ℤ)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) : Rˣ :=
  ∏ v, Units.map Matrix.detMonoidHom (g v) ^ (-θ v)

theorem map_weightUnit {R : Type w} {R' : Type w'} [CommRing R] [CommRing R'] (φ : R →+* R')
    (θ : Q.I₀ → ℤ) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) :
    Units.map φ.toMonoidHom (weightUnit θ g) =
      weightUnit θ (fun v => Units.map φ.mapMatrix.toMonoidHom (g v)) := by
  rw [weightUnit, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_zpow]
  congr 1
  exact Units.ext (φ.map_det _)

/-- A unit of a valuation ring from an element of valuation one. -/
theorem exists_unit_of_valuation_eq_one {F : Type w} [Field F] (O : ValuationSubring F) {x : F}
    (hx : O.valuation x = 1) : ∃ u : Oˣ, ((u : O) : F) = x :=
  ⟨((O.valuation_eq_one_iff ⟨x, (O.valuation_le_one_iff x).1 hx.le⟩).2 hx).unit, rfl⟩

/-- The determinant of a matrix invertible over a valuation ring has valuation one. -/
theorem valuation_det_eq_one {F : Type w} [Field F] (O : ValuationSubring F) {N : ℕ}
    (u : (Matrix (Fin N) (Fin N) O)ˣ) :
    O.valuation (ofIntegral O u.val).det = 1 := by
  rw [← RingHom.map_det]
  exact (O.valuation_eq_one_iff _).1 ((Matrix.isUnit_iff_isUnit_det _).1 u.isUnit)

variable [Fintype Q.I₁]

/-- Over a valuation ring: if `changeBasis g x` and `∏ det g ^ (-θ)` are integral and `x` is not
destabilised, then `g` is a scalar multiple of bases invertible over the ring, as far as its
action goes, and the weight is a unit. -/
theorem exists_integral_basis {F : Type w} [Field F] [Algebra ℂ F] (O : ValuationSubring F)
    (hO : ∀ c : ℂ, algebraMap ℂ F c ∈ O) {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {x : Q.Entry d → ℂ} (hx : ¬ IsDestabilised θ x)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ)
    (hg : ∀ e, changeBasis g (algebraMap ℂ F ∘ x) e ∈ O)
    (hw : O.valuation (weightUnit θ g : F) ≤ 1) :
    O.valuation (weightUnit θ g : F) = 1 ∧ ∃ k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) O)ˣ,
      changeBasis g (algebraMap ℂ F ∘ x) =
        changeBasis (fun v => Units.map (ofIntegral O).toMonoidHom (k v)) (algebraMap ℂ F ∘ x) := by
  classical
  choose p q D hD using fun v => exists_units_mul_diagonal_mul O (g v).val
  have hdet : ∀ v, O.valuation (g v).val.det = ∏ i, O.valuation (D v i) := fun v => by
    rw [hD v, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul,
      valuation_det_eq_one, valuation_det_eq_one, map_prod, one_mul, mul_one]
  have hD0 : ∀ v i, D v i ≠ 0 := fun v i h => by
    have h1 : O.valuation (g v).val.det ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((Matrix.isUnit_iff_isUnit_det _).1 (g v).isUnit).ne_zero
    exact h1 (by rw [hdet v]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  let pU : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (ofIntegral O).toMonoidHom (p v)
  let qU : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (ofIntegral O).toMonoidHom (q v)
  let DU : ∀ v, Fin (d v) → Fˣ := fun v i => Units.mk0 (D v i) (hD0 v i)
  let δ : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (Matrix.diagonalRingHom (Fin (d v)) F).toMonoidHom (MulEquiv.piUnits.symm (DU v))
  have hgU : g = fun v => pU v * δ v * qU v := funext fun v => Units.ext (hD v)
  set xF := algebraMap ℂ F ∘ x
  -- the diagonal part acts integrally on the integral entries `z`
  let z := changeBasis qU xF
  have hzO : ∀ e, changeBasis δ z e ∈ O := by
    have heq : changeBasis δ z = changeBasis (fun v => (pU v)⁻¹) (changeBasis g xF) := by
      rw [hgU, changeBasis_mul, changeBasis_mul, changeBasis_inv_changeBasis]
    intro e
    have h : O.subtype ∘ changeBasis (fun v => (p v)⁻¹) (fun e => ⟨_, hg e⟩) =
        changeBasis δ z := by
      rw [heq, map_changeBasis]
      simp only [map_inv]
      rfl
    rw [← congrFun h e]
    exact SetLike.coe_mem _
  let a : (Σ v, Fin (d v)) → O.ValueGroupˣ := fun s =>
    Units.mk0 (O.valuation (D s.1 s.2)) ((Valuation.ne_zero_iff _).2 (hD0 _ _))
  have hstep : ∀ e : Q.Entry d, (a ⟨_, e.2.1⟩ : O.ValueGroup) * O.valuation (z e) ≤
      a ⟨_, e.2.2⟩ := fun e => by
    have h := (O.valuation_le_one_iff _).2 (hzO e)
    rw [changeBasis_diagonal, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀] at h
    rwa [mul_inv_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))),
      one_mul] at h
  let θ' : (Σ v, Fin (d v)) → ℤ := fun s => θ s.1
  have hθ' : ∑ s, θ' s = 0 := by
    rw [← hθ, Fintype.sum_sigma]
    simp [θ', mul_comm]
  -- the proper level sets have negative weight
  have hlev : ∀ γ, (∃ s, γ ≤ a s) → (∃ s, a s < γ) → ∑ s with γ ≤ a s, θ' s < 0 := by
    rintro γ ⟨s, hs⟩ ⟨t, ht⟩
    let S : ∀ v, Finset (Fin (d v)) := fun v => Finset.univ.filter fun i => γ ≤ a ⟨v, i⟩
    have hsum : ∑ s with γ ≤ a s, θ' s = ∑ v, θ v * ((S v).card : ℤ) := by
      rw [Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      simp [θ', S, mul_comm]
    rw [hsum]
    by_contra hcon
    obtain ⟨k₀, hk₀⟩ := exists_specialisation O hO q xF x fun e => by simp [xF]
    refine hx ⟨k₀, S, ⟨s.1, s.2, by simp [S, hs]⟩,
      ⟨t.1, fun h => not_le.2 ht ?_⟩, not_lt.1 hcon, fun e he he' => ?_⟩
    · have : t.2 ∈ S t.1 := h ▸ Finset.mem_univ _
      simpa [S] using this
    · have key := hk₀ (X e)
      simp only [aeval_X, eval_X] at key
      refine key ?_
      change z e ∈ O.nonunits
      rw [ValuationSubring.mem_nonunits_iff]
      by_contra hz1
      have h1 : a ⟨_, e.2.1⟩ ≤ a ⟨_, e.2.2⟩ :=
        Units.val_le_val.1 ((le_mul_of_one_le_right' (not_lt.1 hz1)).trans (hstep e))
      have h2 : γ ≤ a ⟨_, e.2.1⟩ := by simpa [S] using he
      exact he' (by simpa [S] using h2.trans h1)
  have hlev' : ∀ γ, ∑ s with γ ≤ a s, θ' s ≤ 0 := fun γ => by
    by_cases h₁ : ∃ s, γ ≤ a s
    · by_cases h₂ : ∃ s, a s < γ
      · exact (hlev γ h₁ h₂).le
      · push Not at h₂
        rw [Finset.filter_true_of_mem fun s _ => h₂ s, hθ']
    · push Not at h₁
      rw [Finset.filter_false_of_mem fun s _ => not_le.2 (h₁ s)]
      simp
  -- the weight is the inverse of the product of the powers
  have hweight : O.valuation (weightUnit θ g : F) = ((∏ s, a s ^ θ' s)⁻¹ : O.ValueGroupˣ) := by
    have : Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom (weightUnit θ g) =
        (∏ s, a s ^ θ' s)⁻¹ := by
      rw [weightUnit, map_prod, Fintype.prod_sigma, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_zpow, zpow_neg, _root_.inv_inj]
      simp only [θ']
      rw [Finset.prod_zpow]
      congr 1
      refine Units.ext ?_
      rw [Units.coe_prod]
      exact hdet v
    exact congrArg Units.val this
  have hle : ∏ s, a s ^ θ' s ≤ 1 := prod_zpow_le_one θ' hθ' a hlev'
  have hge : (1 : O.ValueGroupˣ) ≤ ∏ s, a s ^ θ' s := by
    rw [hweight] at hw
    exact inv_le_one'.1 (Units.val_le_val.1 (hw.trans_eq Units.val_one.symm))
  have heq1 : ∏ s, a s ^ θ' s = 1 := le_antisymm hle hge
  refine ⟨by rw [hweight, heq1, inv_one, Units.val_one], ?_⟩
  have hconst : ∀ s t, a s = a t := fun s t => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (prod_zpow_lt_one θ' hθ' a hlev ⟨s, t, h⟩).ne heq1
    · exact (prod_zpow_lt_one θ' hθ' a hlev ⟨t, s, h⟩).ne heq1
  obtain ⟨c, hc⟩ : ∃ c : Fˣ, ∀ v i, O.valuation (D v i / c) = 1 := by
    rcases isEmpty_or_nonempty (Σ v, Fin (d v)) with h | ⟨⟨s⟩⟩
    · exact ⟨1, fun v i => (h.false ⟨v, i⟩).elim⟩
    · refine ⟨DU s.1 s.2, fun v i => ?_⟩
      rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))]
      exact congrArg Units.val (hconst ⟨v, i⟩ s)
  choose u hu using fun v i => exists_unit_of_valuation_eq_one O (hc v i)
  refine ⟨fun v => p v * Units.map (Matrix.diagonalRingHom (Fin (d v)) O).toMonoidHom
    (MulEquiv.piUnits.symm (u v)) * q v, ?_⟩
  let uF : ∀ v, Fin (d v) → Fˣ := fun v i => Units.map O.subtype.toMonoidHom (u v i)
  have hdiag : ∀ v, Units.map (ofIntegral O).toMonoidHom
      (Units.map (Matrix.diagonalRingHom (Fin (d v)) O).toMonoidHom
        (MulEquiv.piUnits.symm (u v))) =
      Units.map (Matrix.diagonalRingHom (Fin (d v)) F).toMonoidHom
        (MulEquiv.piUnits.symm (uF v)) := fun v =>
    Units.ext (Matrix.diagonal_map (map_zero O.subtype))
  simp only [map_mul, hdiag]
  rw [hgU, changeBasis_mul, changeBasis_mul, changeBasis_mul, changeBasis_mul]
  congr 1
  funext e
  rw [changeBasis_diagonal, changeBasis_diagonal]
  have hu' : ∀ v i, DU v i = c * uF v i := fun v i => Units.ext (by
    simp [DU, uF, hu, mul_div_cancel₀ _ c.ne_zero])
  rw [hu', hu']
  simp only [qU, _root_.mul_inv_rev, Units.val_mul]
  linear_combination ((uF (Q.doubledSource e.1) e.2.1 : F) *
    changeBasis (fun v => Units.map (ofIntegral O).toMonoidHom (q v)) xF e *
    ((uF (Q.doubledTarget e.1) e.2.2)⁻¹ : Fˣ)) * c.mul_inv

/-- **A polynomial equal to one along the orbit.** -/
theorem exists_unit_combination {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {x : Q.Entry d → ℂ} (hx : ¬ IsDestabilised θ x) :
    ∃ q : MvPolynomial (Option (Q.Entry d)) ℂ,
      (∀ y, eval (fun o => o.elim 0 y) q = 0) ∧
      (∀ y c, IsDestabilised θ y → eval (fun o => o.elim c y) q = 0) ∧
      ∀ k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ,
        eval (fun o => o.elim (weightUnit θ k : ℂ) (changeBasis k x)) q = 1 := by
  classical
  let R := BasisRing Q d PEmpty.{1}
  let F := FractionRing R
  let G : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ := fun v => genericBasis (d := d) PEmpty.{1} v
  let zR : Option (Q.Entry d) → R := fun o =>
    o.elim (weightUnit θ G : R) (changeBasis G (algebraMap ℂ R ∘ x))
  let gF : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) F)ˣ := fun v =>
    Units.map (algebraMap R F).mapMatrix.toMonoidHom (G v)
  let z : Option (Q.Entry d) → F := algebraMap R F ∘ zR
  let L : Ideal (MvPolynomial (Option (Q.Entry d)) ℂ) :=
    (⨅ y : Q.Entry d → ℂ, RingHom.ker (eval fun o => o.elim 0 y)) ⊓
      ⨅ y : {y : Q.Entry d → ℂ // IsDestabilised θ y}, ⨅ c : ℂ,
        RingHom.ker (eval fun o => o.elim c y.1)
  by_cases hL : ∃ q ∈ L, aeval z q = 1
  · obtain ⟨q, ⟨hq₀, hqW⟩, hq1⟩ := hL
    simp only [SetLike.mem_coe, Ideal.mem_iInf, RingHom.mem_ker] at hq₀ hqW
    refine ⟨q, hq₀, fun y c hy => hqW ⟨y, hy⟩ c, fun k => ?_⟩
    have hqR : aeval zR q = 1 := by
      refine IsFractionRing.injective R F ?_
      rw [map_one, ← hq1]
      exact (aeval_algebraMap_apply F zR q).symm
    obtain ⟨ε, hεk, -⟩ := exists_evaluation (Q := Q) (d := d) (τ := PEmpty.{1}) k PEmpty.elim
    have hG : (fun v => Units.map ε.toRingHom.mapMatrix.toMonoidHom (G v)) = k := funext hεk
    have hpt : ε ∘ zR = fun o => o.elim (weightUnit θ k : ℂ) (changeBasis k x) := funext fun o => by
      cases o with
      | none =>
        change ε (weightUnit θ G : R) = (weightUnit θ k : ℂ)
        rw [← hG, ← map_weightUnit]
        rfl
      | some e =>
        have h := congrFun (map_changeBasis ε.toRingHom G (algebraMap ℂ R ∘ x)) e
        rw [hG] at h
        refine h.trans (congrArg (fun y => changeBasis k y e) (funext fun e' => ?_))
        exact ε.commutes _
    rw [← hpt, ← coe_aeval_eq_eval]
    exact ((comp_aeval_apply (f := zR) ε q).symm.trans (by rw [hqR, map_one]))
  push Not at hL
  exfalso
  obtain ⟨O, hOC, hzO, hO⟩ := exists_valuationSubring_of_image z L hL
  have hsome : ∀ e, z (some e) = changeBasis gF (algebraMap ℂ F ∘ x) e := fun e => by
    refine (congrFun (map_changeBasis (algebraMap R F) G (algebraMap ℂ R ∘ x)) e).trans ?_
    refine congrArg (fun y => changeBasis gF y e) (funext fun e' => ?_)
    exact (IsScalarTower.algebraMap_apply ℂ R F (x e')).symm
  have hnone : z none = (weightUnit θ gF : F) :=
    congrArg Units.val (map_weightUnit (algebraMap R F) θ G)
  obtain ⟨hw, k, hk⟩ := exists_integral_basis O hOC hθ hx gF
    (fun e => hsome e ▸ hzO (some e))
    ((O.valuation_le_one_iff _).2 (hnone ▸ hzO none))
  obtain ⟨k₀, hk₀⟩ := exists_specialisation O hOC k (algebraMap ℂ F ∘ x) x fun e => by simp
  have hdest : IsDestabilised θ (changeBasis k₀ x) := by
    refine isDestabilised_of_forall_eval_eq_zero θ _ fun P hP => hk₀ P ?_
    have hmem : X none * rename some P ∈ L := by
      refine Submodule.mem_inf.2 ⟨Ideal.mem_iInf.2 fun y => RingHom.mem_ker.2 ?_,
        Ideal.mem_iInf.2 fun y => Ideal.mem_iInf.2 fun c => RingHom.mem_ker.2 ?_⟩
      · simp
      · rw [map_mul, eval_rename, show ((fun o : Option _ => o.elim c y.1) ∘ some) = y.1 from rfl,
          hP y.1 y.2, mul_zero]
    have h := hO _ hmem
    rw [map_mul, aeval_X, aeval_rename, hnone, ValuationSubring.mem_nonunits_iff, map_mul, hw,
      one_mul] at h
    rw [ValuationSubring.mem_nonunits_iff]
    have hz : z ∘ some = conjugate (fun v => (k v).val.map O.subtype)
        (fun v => ((k v)⁻¹).val.map O.subtype) (algebraMap ℂ F ∘ x) := by
      funext e
      rw [Function.comp_apply, hsome, hk]
      simp only [changeBasis, ← map_inv]
      rfl
    rwa [hz] at h
  have h := hdest.conjugate fun v => (k₀ v)⁻¹
  exact hx (changeBasis_inv_changeBasis k₀ x ▸ h)

end ShortProofs.QuiverStability
