import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Develop

/-!
# Families of developing maps

Along a continuous family of Riley pairs the images of the representation and the developing maps
are continuous in the parameter and the point together.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.continuous_developing_family`
-/

noncomputable section

open Matrix Set Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

variable {X : Type*} [TopologicalSpace X] {Q : X → Parameters} (hQ : ∀ x, (Q x).IsRiley)
  (hm : Continuous fun x => (Q x).eigen) (hu : Continuous fun x => (Q x).root)
include hQ hm hu

/-- The pairings depend continuously on the parameter. -/
theorem continuous_pairing (f : Fin 4) :
    Continuous fun c => ((Q c).pairing f : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hm' : Continuous fun c => (Q c).eigen⁻¹ := hm.inv₀ fun x => (hQ x).eigen_ne_zero
  have hX : Continuous fun c => ((Q c).meridianMatrix : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_matrix fun a d => by
      fin_cases a <;> fin_cases d <;> simp [(hQ _).coe_meridianMatrix] <;> fun_prop
  have hY : Continuous fun c => ((Q c).secondMeridianMatrix : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_matrix fun a d => by
      fin_cases a <;> fin_cases d <;> simp [(hQ _).coe_secondMeridianMatrix] <;> fun_prop
  fin_cases f <;> simp [pairing, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  exacts [(hY.matrix_mul hX.matrix_adjugate).matrix_mul hY.matrix_adjugate,
    hX.matrix_adjugate, continuous_const, hY.matrix_mul hX.matrix_adjugate]

/-- Each image of the representation depends continuously on the parameter. -/
theorem exists_continuous_lift (γ : figureEightGroup) :
    ∃ g : X → SL(2, ℂ), Continuous (fun c => (g c : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∀ c, (Q c).holonomy γ = toIsometryEquiv (g c) := by
  have hmul : ∀ {g g' : X → SL(2, ℂ)},
      Continuous (fun c => (g c : Matrix (Fin 2) (Fin 2) ℂ)) →
      Continuous (fun c => (g' c : Matrix (Fin 2) (Fin 2) ℂ)) →
        Continuous fun c => ((g c * g' c : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun hg hg' => by simp only [Matrix.SpecialLinearGroup.coe_mul]; exact hg.matrix_mul hg'
  have hinv : ∀ {g : X → SL(2, ℂ)},
      Continuous (fun c => (g c : Matrix (Fin 2) (Fin 2) ℂ)) →
        Continuous fun c => (((g c)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun hg => by simp only [Matrix.SpecialLinearGroup.coe_inv]; exact hg.matrix_adjugate
  have hγ : γ ∈ Subgroup.closure (Set.range groupPairing) :=
    closure_groupPairing ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨fun c => (Q c).pairing f, continuous_pairing hQ hm hu f,
      fun c => holonomy_groupPairing (hQ c) f⟩
  | one => exact ⟨fun _ => 1, continuous_const, fun c => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg, hgx⟩ := hx
    obtain ⟨g', hg', hgy⟩ := hy
    exact ⟨fun c => g c * g' c, hmul hg hg', fun c => by simp [hgx, hgy]⟩
  | inv x _ hx =>
    obtain ⟨g, hg, hgx⟩ := hx
    exact ⟨fun c => (g c)⁻¹, hinv hg, fun c => by simp [hgx]⟩

/-- The shifts depend continuously on the parameter. -/
theorem continuous_shift (i : Fin 2) (j l : Fin 4) :
    Continuous fun c => (Q c).shift i j l := by
  have hm' : Continuous fun c => (Q c).eigen⁻¹ := hm.inv₀ fun x => (hQ x).eigen_ne_zero
  have hlog : ∀ {f : X → ℂ}, Continuous f → (∀ x, f x ≠ 0) →
      Continuous fun x => Real.log (Complex.normSq (f x)) := fun hf h0 =>
    (Complex.continuous_normSq.comp hf).log fun x => (Complex.normSq_pos.2 (h0 x)).ne'
  have ha := hlog hm fun x => (hQ x).eigen_ne_zero
  have hb := hlog hu fun x => (hQ x).root_ne_zero
  have hc := hlog (f := fun x => (Q x).corner) ((continuous_const.sub (hm'.pow 2)).sub hu)
    fun x => (hQ x).corner_ne_zero
  have hd := hlog (f := fun x => (Q x).secondShape) ((continuous_const.sub (hm.pow 2)).sub hu)
    fun x => (hQ x).secondShape_ne_zero
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [shift] <;> fun_prop

/-- The cusps depend continuously on the parameter. -/
theorem continuous_cusp (i : Fin 2) (k : Fin 4) (a : Fin 2) :
    Continuous fun c => (Q c).cusp i k a := by
  have hm' : Continuous fun c => (Q c).eigen⁻¹ := hm.inv₀ fun x => (hQ x).eigen_ne_zero
  have hu' : Continuous fun c => (Q c).root⁻¹ := hu.inv₀ fun c => (hQ c).root_ne_zero
  fin_cases i <;> fin_cases k <;> fin_cases a <;>
    simp [cusp, originImage, div_eq_mul_inv] <;> fun_prop

/-- The developing maps are continuous in the parameter and the point together. -/
theorem continuous_developing_family :
    Continuous fun z : X × UpperHalfSpace3 => (Q z.1).developing z.2 := by
  refine (locallyFinite_tile.preimage_continuous continuous_snd).continuous
    (Set.iUnion_eq_univ_iff.2 fun z => exists_mem_tile z.2)
    (fun t => (isClosed_tile t).preimage continuous_snd) fun t => ?_
  obtain ⟨g, hg, hgeq⟩ := exists_continuous_lift hQ hm hu t.1
  set S : Set (X × UpperHalfSpace3) := Prod.snd ⁻¹' tile t
  set W : X × UpperHalfSpace3 → Fin 4 → ℝ := fun z =>
    weightTwist ((Q z.1).shift t.2) (weightsAt t.2 (t.1⁻¹ • z.2))
  set M : X × UpperHalfSpace3 → Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    (g z.1 : Matrix (Fin 2) (Fin 2) ℂ) * nullSum ((Q z.1).cusp t.2) (W z) *
      (g z.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  have hw : ContinuousOn (fun z : X × UpperHalfSpace3 => weightsAt t.2 (t.1⁻¹ • z.2)) S :=
    (continuousOn_weightsAt t).comp continuousOn_snd fun _ h => h
  have hW : ContinuousOn W S := by
    refine continuousOn_pi.2 fun k => ContinuousOn.div ?_ ?_ fun z hz =>
      (twistTotal_pos (weightsAt_of_mem hz).1.mem_stdSimplex _).ne'
    all_goals
      have hd : ∀ j l, ContinuousOn (fun z : X × UpperHalfSpace3 => (Q z.1).shift t.2 j l) S :=
        fun j l => ((continuous_shift hQ hm hu t.2 j l).comp continuous_fst).continuousOn
      have he : ∀ j, ContinuousOn (fun z : X × UpperHalfSpace3 =>
          weightsAt t.2 (t.1⁻¹ • z.2) j *
            Real.exp (∑ l, (Q z.1).shift t.2 j l * weightsAt t.2 (t.1⁻¹ • z.2) l)) S := fun j =>
        (continuousOn_pi.1 hw j).mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_finsetSum _ fun l _ => (hd j l).mul (continuousOn_pi.1 hw l)))
    · exact he k
    · exact continuousOn_finsetSum _ fun j _ => he j
  have hM : ContinuousOn M S := by
    have hN : ∀ a c, ContinuousOn
        (fun z : X × UpperHalfSpace3 => nullSum ((Q z.1).cusp t.2) (W z) a c) S :=
            fun a c => by
      simp only [nullSum_apply]
      exact continuousOn_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_pi.1 hW k)).mul
          (((continuous_cusp hQ hm hu t.2 k a).comp continuous_fst).continuousOn.mul
            (Complex.continuous_conj.comp
              ((continuous_cusp hQ hm hu t.2 k c).comp continuous_fst)).continuousOn)
    have hgz : Continuous fun z : X × UpperHalfSpace3 =>
        (g z.1 : Matrix (Fin 2) (Fin 2) ℂ) := hg.comp continuous_fst
    have hNm : ContinuousOn
        (fun z : X × UpperHalfSpace3 => nullSum ((Q z.1).cusp t.2) (W z)) S :=
      continuousOn_pi.2 fun a => continuousOn_pi.2 fun c => hN a c
    rw [continuousOn_iff_continuous_domRestrict] at hNm ⊢
    exact ((hgz.comp continuous_subtype_val).matrix_mul hNm).matrix_mul
      (hgz.comp continuous_subtype_val).matrix_conjTranspose
  have heq : ∀ z ∈ S, (Q z.1).developing z.2 = formPoint (M z) ∧
      (0 < (M z 1 1).re ∧ 0 < (M z).det.re) := by
    intro z hz
    have hb := hQ z.1
    obtain ⟨hw', -⟩ := weightsAt_of_mem hz
    obtain ⟨h11, hdet⟩ := nullSum_weight_pos hb t.2 (isWeight_weightTwist ((Q z.1).shift t.2) hw')
    refine ⟨?_, ?_⟩
    · rw [developing_eq hb hz, tileImage, hgeq, cellPoint,
        show M z = _ from rfl, formPoint_congr _ (isHermitian_nullSum _ _) h11 hdet]
      rfl
    · set p := g z.1 • formPoint (nullSum ((Q z.1).cusp t.2) (W z))
      have hMz : M z = √(nullSum ((Q z.1).cusp t.2) (W z)).det.re • p.toHermitian := by
        rw [toHermitian_smul, toHermitian_formPoint (isHermitian_nullSum _ _) h11 hdet,
          Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ (Real.sqrt_pos.2 hdet).ne']
      obtain ⟨h1, h2⟩ := smul_toHermitian_pos (Real.sqrt_pos.2 hdet) p
      rw [hMz]
      exact ⟨h1, by rw [h2]; exact pow_pos (Real.sqrt_pos.2 hdet) 2⟩
  exact (continuousOn_formPoint.comp hM fun z hz => (heq z hz).2).congr fun z hz => (heq z hz).1

omit [TopologicalSpace X] hQ hm hu in
/-- Each developing map is continuous. -/
theorem continuous_developing {P : Parameters} (hP : P.IsRiley) : Continuous P.developing :=
  (continuous_developing_family (Q := fun _ : Unit => P) (fun _ => hP) continuous_const
    continuous_const).comp (g := fun z => P.developing z.2) (f := fun p => ((), p))
    (continuous_const.prodMk continuous_id)

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
