import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Blocks
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.TelescopeColimit
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv

/-!
# Orthogonal spectra with a size

Every orthogonal spectrum `X` is level equivalent to one whose points have a size that vanishes
only at the base point: the points are the pairs `(r, x)` with `r ≥ 0`, where `x` is the base point
if `r = 0`.

## Main definitions

* `OrthogonalSpectrum.whisker`: the functor; `OrthogonalSpectrum.ofWhisker`: the level equivalence.
-/

open CategoryTheory OnePoint Filter Topology
open scoped Matrix

noncomputable section

namespace OrthogonalSpectrum

variable {n m k p : ℕ}

/-- The function `exp (-|v|²)` on the sphere. -/
def gauss (v : OnePoint (Fin m → ℝ)) : ℝ :=
  v.elim 0 fun v => Real.exp (-(v ⬝ᵥ v))

theorem gauss_coe (v : Fin m → ℝ) : gauss (v : OnePoint (Fin m → ℝ)) = Real.exp (-(v ⬝ᵥ v)) := rfl

theorem continuous_gauss : Continuous (gauss : OnePoint (Fin m → ℝ) → ℝ) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  induction v using OnePoint.rec with
  | infty =>
    refine continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact]
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    refine tendsto_atTop_mono (fun v => ?_)
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := Fin m → ℝ)))
    refine (Real.le_sqrt (norm_nonneg v) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).1
      ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_)
    rw [pow_two]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  | coe v =>
    refine (continuousAt_coe).2 (Continuous.continuousAt ?_)
    exact Real.continuous_exp.comp (continuous_id.dotProduct continuous_id).neg

theorem gauss_eq_zero (v : OnePoint (Fin m → ℝ)) (h : gauss v = 0) : v = ∞ := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact absurd h (Real.exp_pos _).ne'

theorem gauss_nonneg (v : OnePoint (Fin m → ℝ)) : 0 ≤ gauss v := by
  induction v using OnePoint.rec with
  | infty => exact le_rfl
  | coe v => exact (Real.exp_pos _).le

theorem gauss_append (a : Fin m → ℝ) (b : Fin p → ℝ) :
    gauss (Fin.append a b : OnePoint (Fin (m + p) → ℝ)) =
      gauss (a : OnePoint (Fin m → ℝ)) * gauss (b : OnePoint (Fin p → ℝ)) := by
  rw [gauss_coe, gauss_coe, gauss_coe, ← Real.exp_add]
  congr 1
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem gauss_mulVec (B : Matrix.orthogonalGroup (Fin m) ℝ) (v : OnePoint (Fin m → ℝ)) :
    gauss (OnePoint.map B.1.mulVec v) = gauss v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    rw [OnePoint.map_some, gauss_coe, gauss_coe, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 B.2, Matrix.one_mulVec]

variable {X Y : OrthogonalSpectrum.{0}}

/-- The pairs `(r, x)` with `r ≥ 0`, where `x` is the base point if `r = 0`. -/
abbrev WhiskerLevel (X : OrthogonalSpectrum.{0}) (n : ℕ) : Type :=
  {q : ℝ × X.X n // 0 ≤ q.1 ∧ (q.1 = 0 → q.2 = X.base n)}

theorem WhiskerLevel.ext_zero {p q : WhiskerLevel X n} (hp : p.1.1 = 0) (hq : q.1.1 = 0) : p = q :=
  Subtype.ext (Prod.ext (hp.trans hq.symm) ((p.2.2 hp).trans (q.2.2 hq).symm))

variable (X) in
/-- The spectrum of the pairs `(r, x)` with `r ≥ 0`, where `x` is the base point if `r = 0`. -/
def whiskerObj : OrthogonalSpectrum.{0} where
  X := WhiskerLevel X
  base n := ⟨(0, X.base n), le_rfl, fun _ => rfl⟩
  act n A q := ⟨(q.1.1, X.act n A q.1.2), q.2.1, fun h =>
    (congrArg (X.act n A) (q.2.2 h)).trans (X.act_base n A)⟩
  σ n m k h q v := ⟨(q.1.1 * gauss v, X.σ n m k h q.1.2 v), mul_nonneg q.2.1 (gauss_nonneg v),
    fun h' => by
      rcases mul_eq_zero.1 h' with h' | h'
      · rw [q.2.2 h', X.σ_base]
      · rw [gauss_eq_zero v h', X.σ_infty]⟩
  act_one n q := Subtype.ext (Prod.ext rfl (X.act_one n _))
  act_mul n A B q := Subtype.ext (Prod.ext rfl (X.act_mul n A B _))
  act_base n A := Subtype.ext (Prod.ext rfl (X.act_base n A))
  continuous_act n := ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    ((X.continuous_act n).comp (continuous_fst.prodMk (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
  continuous_σ n m k h := (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_gauss.comp continuous_snd)).prodMk ((X.continuous_σ n m k h).comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))).subtype_mk _
  σ_base n m k h v := Subtype.ext (Prod.ext (zero_mul _) (X.σ_base n m k h v))
  σ_infty n m k h q := Subtype.ext (Prod.ext (mul_zero _) (X.σ_infty n m k h _))
  σ_zero n q := Subtype.ext (Prod.ext (by simp [gauss_coe]) (X.σ_zero n _))
  σ_assoc n m p k l h₁ h₂ q a b := Subtype.ext (Prod.ext (by
    dsimp only
    rw [gauss_append, mul_assoc]) (X.σ_assoc n m p k l h₁ h₂ _ a b))
  σ_equivariant n m k h A B C hC q v := Subtype.ext (Prod.ext
    (congrArg (q.1.1 * ·) (gauss_mulVec B v)) (X.σ_equivariant n m k h A B C hC _ v))

/-- The functor `X ↦ {(r, x)}`. -/
def whisker : OrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0} where
  obj := whiskerObj
  map f :=
    { f := fun n q => ⟨(q.1.1, f.f n q.1.2), q.2.1, fun h =>
        (congrArg (f.f n) (q.2.2 h)).trans (f.f_base n)⟩
      continuous_f := fun n => ((continuous_fst.comp continuous_subtype_val).prodMk
        ((f.continuous_f n).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      f_base := fun n => Subtype.ext (Prod.ext rfl (f.f_base n))
      f_act := fun n A _ => Subtype.ext (Prod.ext rfl (f.f_act n A _))
      f_σ := fun n m k h _ v => Subtype.ext (Prod.ext rfl (f.f_σ n m k h _ v)) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map `(r, x) ↦ x`. -/
def ofWhisker : whisker ⟶ 𝟭 OrthogonalSpectrum.{0} where
  app _ :=
    { f := fun _ q => q.1.2
      continuous_f := fun _ => continuous_snd.comp continuous_subtype_val
      f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl
      f_σ := fun _ _ _ _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The map `(r, x) ↦ x` is a weak homotopy equivalence at every level. -/
theorem isWeakHomotopyEquiv_ofWhisker (X : OrthogonalSpectrum.{0}) (n : ℕ) :
    (levelHom (ofWhisker.app X) n).IsWeakHomotopyEquiv := by
  let g : C(X.X n, WhiskerLevel X n) :=
    ⟨fun x => ⟨(1, x), zero_le_one, fun h => absurd h one_ne_zero⟩, by fun_prop⟩
  refine Export.isWeakHomotopyEquiv_of_homotopic (X := WhiskerLevel X n) (Y := X.X n) _ g
    ⟨{  toFun := fun q => ⟨((1 - q.1) + q.1 * q.2.1.1, q.2.1.2), ?_, fun h => q.2.2.2 ?_⟩
        continuous_toFun := ?_
        map_zero_left := fun q => ?_
        map_one_left := fun q => ?_ }⟩ (.refl _)
  · exact add_nonneg (sub_nonneg.2 q.1.2.2) (mul_nonneg q.1.2.1 q.2.2.1)
  · dsimp only at h
    have h₁ := mul_nonneg q.1.2.1 q.2.2.1
    have h₂ : (q.1 : ℝ) = 1 := by linarith [q.1.2.2]
    rw [h₂] at h
    linarith
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (Prod.ext (show (1 : ℝ) - (0 : unitInterval) + (0 : unitInterval) * q.1.1 = 1
      by simp) rfl)
  · exact Subtype.ext (Prod.ext (by simp) rfl)

theorem bijective_piMap_of_isWeakHomotopyEquiv {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv) {a : A} {b : B} (h : f a = b)
    (d : ℕ) : Function.Bijective (DeltaGeneratedQuillen.piMap f h d) := by
  subst h
  exact hf.2 d a

theorem isLevelBijective_of_isWeakHomotopyEquiv {f : X ⟶ Y}
    (hf : ∀ n, (levelHom f n).IsWeakHomotopyEquiv) : IsLevelBijective f :=
  fun d n => bijective_piMap_of_isWeakHomotopyEquiv (hf n) (f.f_base n) d

/-- The size of the pairs `(r, x)`. -/
def whiskerSize (W : ℕ ⥤ OrthogonalSpectrum.{0}) : TelescopeSize (W ⋙ whisker) where
  size {k n} (q : WhiskerLevel (W.obj k) n) := q.1.1
  continuous_size := continuous_fst.comp continuous_subtype_val
  size_map _ _ := rfl
  size_eq_zero _ := ⟨fun h => WhiskerLevel.ext_zero h rfl, fun h => congrArg (fun q => q.1.1) h⟩

end OrthogonalSpectrum
