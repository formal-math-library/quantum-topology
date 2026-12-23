import Canon.RepresentationTheory.Endoscopy.Transfer
import Mathlib.Analysis.Complex.Convex
import Mathlib.FieldTheory.Separable

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Endoscopy.Transfer

open _root_.Endoscopy

/-- `Ĝ = GL₂(ℂ)`, as the top subgroup of itself. -/
abbrev GL2hat : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) := ⊤

/-- `diag(1, -1)` squares to `1`. -/
theorem diag_one_neg_one_mul_self :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- `s' = diag(1, -1) ∈ GL₂(ℂ)`. -/
def sDiag : GL2hat :=
  ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], diag_one_neg_one_mul_self, diag_one_neg_one_mul_self⟩,
    Subgroup.mem_top _⟩

/-- `Ĝ' = Cent(s', GL₂(ℂ))`, the diagonal torus. -/
abbrev torusHat : Subgroup GL2hat := Subgroup.centralizer {sDiag}

theorem isSemisimple_sDiag : Module.End.IsSemisimple (Matrix.toLin'
    ((sDiag : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree ?_
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
  rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
  change Matrix.toLin' (!![1, 0; 0, -1] * !![1, 0; 0, -1]) - 1 = 0
  rw [diag_one_neg_one_mul_self, Matrix.toLin'_one, Module.End.one_eq_id, sub_self]

/-- `(a, b) ↦ diag(a, b)`, `ℂˣ × ℂˣ → GL₂(ℂ)`. -/
def diagUnit (p : ℂˣ × ℂˣ) : GL2hat :=
  ⟨⟨!![(p.1 : ℂ), 0; 0, p.2], !![((p.1⁻¹ : ℂˣ) : ℂ), 0; 0, (p.2⁻¹ : ℂˣ)],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩, Subgroup.mem_top _⟩

theorem continuous_diagUnit : Continuous diagUnit := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := simp)

/-- The centraliser of `diag(1, -1)` is the diagonal torus. -/
theorem torusHat_eq_range : (torusHat : Set GL2hat) = Set.range diagUnit := by
  ext g
  simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Set.mem_range]
  constructor
  · intro hg
    have hm := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) hg
    simp only [Subgroup.coe_mul, Units.val_mul] at hm
    change _ * !![1, 0; 0, -1] = !![1, 0; 0, -1] * _ at hm
    rw [Matrix.eta_fin_two (((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)), Matrix.mul_fin_two, Matrix.mul_fin_two] at hm
    have h01 := congrFun (congrFun hm 0) 1
    have h10 := congrFun (congrFun hm 1) 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h01 h10
    replace h01 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
      by linear_combination (-1 / 2 : ℂ) * h01
    replace h10 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      by linear_combination (1 / 2 : ℂ) * h10
    have hinv := congrArg (fun x : GL2hat => ((x : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel g)
    simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, OneMemClass.coe_one,
      Units.val_one] at hinv
    have h00 := congrFun (congrFun hinv 0) 0
    have h11 := congrFun (congrFun hinv 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at h00 h11
    refine ⟨(Units.mk0 _ (left_ne_zero_of_mul_eq_one h00),
      Units.mk0 _ (left_ne_zero_of_mul_eq_one h11)), ?_⟩
    refine Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagUnit, h01, h10]
  · rintro ⟨p, rfl⟩
    refine Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagUnit, sDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal torus is connected, being the image of `ℂˣ × ℂˣ`. -/
theorem isPreconnected_torusHat : IsPreconnected (torusHat : Set GL2hat) := by
  rw [torusHat_eq_range]; exact isPreconnected_range continuous_diagUnit

/-- The `L`-embedding `ξ' : Ĝ' × W ↪ Ĝ × W` extending the inclusion `η`, `W = 1`. -/
def torusξ : LMorphism (1 : Unit →* MulAut torusHat) (1 : Unit →* MulAut GL2hat)
    torusHat.subtype where
  toHom := SemidirectProduct.map torusHat.subtype (MonoidHom.id Unit) fun _ => by ext; simp
  continuous_toHom := by
    have h : Continuous fun p : torusHat × Unit => ((p.1 : GL2hat), p.2) := by fun_prop
    first
      | exact continuous_induced_rng.2 (h.comp (continuous_induced_dom
          (f := ⇑(SemidirectProduct.equivProd :
            SemidirectProduct torusHat Unit 1 ≃ torusHat × Unit))) :)
      | exact continuous_induced_rng.2 (h.comp (continuous_induced_dom
          (f := fun x : SemidirectProduct torusHat Unit 1 => (x.left, x.right))) :)
      | exact h
      | exact (continuous_fst.comp h :)
      | exact continuous_induced_rng.2 h
      | exact continuous_of_discreteTopology
      | fun_prop
  right_toHom _ := rfl
  toHom_inl _ := SemidirectProduct.map_inl _ _ _ _

/-- The standard example: the endoscopic datum `(T, ᴸT, diag(1, -1), ξ')` of `G = GL₂`,
`G' = T` the split maximal torus, `Ĝ' = Cent(diag(1, -1), GL₂(ℂ))` the diagonal torus;
Arthur, §27, (27.9), p. 199. -/
def torusDatumGL2 : LanglandsShelstadDatum (1 : Unit →* MulAut GL2hat) fun _ : Unit => ⊤ where
  Hhat := torusHat
  ρH := 1
  isOpen_ker := isOpen_discrete _
  finiteIndex_ker := by first | infer_instance | exact ⟨by simp⟩
  φ := 1
  outer_eq _ := ⟨1, fun _ => by simp⟩
  s := sDiag
  isSemisimple_s := isSemisimple_sDiag
  η := torusHat.subtype
  isEmbedding_η := Topology.IsEmbedding.subtypeVal
  ξ := torusξ
  range_eq := by
    rw [MonoidHom.coe_range, Subgroup.coe_subtype, Subtype.range_coe,
      isPreconnected_torusHat.connectedComponentIn (Subgroup.one_mem _)]
  exists_cocycle := by
    refine ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun x => ?_,
      fun _ => ⟨1, Subgroup.one_mem _, fun _ _ => by simp⟩⟩
    have hx : (x.left : GL2hat) * sDiag = sDiag * x.left :=
      Subgroup.mem_centralizer_singleton_iff.mp x.left.2
    ext; simp [torusξ, hx]

end NT.Witnesses.RepresentationTheory.Endoscopy.Transfer
