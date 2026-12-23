import Canon.Models.ConcentricCircles
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.BracketValue
import Canon.Topology.Knot.Khovanov.BlackboardCable


noncomputable section

open Set LaurentPolynomial unitInterval Real

namespace UnknotCableModel

open RoundUnknotModel ConcentricCirclesModel

def cableRadius (n : ℕ) (j : Fin n) : ℝ :=
  Real.exp (((n : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) + 1 / 2) / (4 * n - 3) - 1 / 4)

theorem cableRadius_pos (n : ℕ) (j : Fin n) : 0 < cableRadius n j := Real.exp_pos _

theorem cableRadius_injective (n : ℕ) : Function.Injective (cableRadius n) := by
  intro j₁ j₂ h
  have h' := Real.exp_injective h
  have hn : (4 * (n : ℝ) - 3) ≠ 0 := by
    have : ((j₁ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j₁.2
    linarith [Nat.cast_nonneg (α := ℝ) (j₁ : ℕ)]
  have h3 : ((n : ℝ) - 1 + 2 * ((j₁ : ℕ) : ℝ) + 1 / 2) / (4 * n - 3) =
      ((n : ℝ) - 1 + 2 * ((j₂ : ℕ) : ℝ) + 1 / 2) / (4 * n - 3) := by linarith
  rw [div_left_inj' hn] at h3
  exact Fin.ext (by exact_mod_cast (by linarith : ((j₁ : ℕ) : ℝ) = (j₂ : ℕ)))

def unknotCableDiagram (n : ℕ) : Khovanov.PlaneDiagram :=
  concentricDiagram n (cableRadius n) (cableRadius_pos n) (cableRadius_injective n)

theorem unknot_cable_isBlackboardRibbon (n : ℕ) :
    (FramedLink.unknot.cable fun _ => n).IsBlackboardRibbon (unknotCableDiagram n) := by
  have hv : ∀ (i : Fin n) (t : ℝ), (unknotCableDiagram n).velocity i t =
      (cableRadius n i * (-sin (2 * π * t) * (2 * π)),
        cableRadius n i * (cos (2 * π * t) * (2 * π))) :=
    fun i t => concentricDiagram_velocity i t
  have key : ∀ (j : Fin n) (t : ℝ),
      (FramedLink.unknot.cable fun _ => n).core ⟨(), j⟩ (Circle.exp (2 * π * t)) =
          (((unknotCableDiagram n).toFun j t).1.1, ((unknotCableDiagram n).toFun j t).1.2,
            ((unknotCableDiagram n).toFun j t).2) ∧
        ∀ s : I, ∃ μ : ℝ, (FramedLink.unknot.cable fun _ => n).ribbonMap
            (⟨(), j⟩, Circle.exp (2 * π * t), s) =
          (((unknotCableDiagram n).toFun j t).1.1 - μ * ((unknotCableDiagram n).velocity j t).2,
            ((unknotCableDiagram n).toFun j t).1.2 + μ * ((unknotCableDiagram n).velocity j t).1,
            ((unknotCableDiagram n).toFun j t).2) := by
    intro j t
    refine ⟨?_, fun s => ?_⟩
    · simp only [FramedLink.core, FramedLink.cable, FramedLink.parallelCopy, FramedLink.unknot,
        SolidTorus.toEuclidean, SolidTorus.core, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        unknotCableDiagram, concentricDiagram, cableRadius, circleFun, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      norm_num
    · have hR := cableRadius_pos n j
      have hπ := Real.pi_pos
      refine ⟨(1 - Real.exp (((n : ℝ) - 1 + 2 * ((j : ℕ) : ℝ) + ((FramedLink.band s : I) : ℝ)) /
        (4 * n - 3) - 1 / 4) / cableRadius n j) / (2 * π), ?_⟩
      rw [hv]
      simp only [FramedLink.ribbonMap, FramedLink.cable, FramedLink.parallelCopy,
        FramedLink.unknot, SolidTorus.toEuclidean, SolidTorus.core, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, unknotCableDiagram, concentricDiagram, circleFun, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp
        ring
      · field_simp
        ring
      · norm_num
  exact ⟨{ toFun := fun k => k.2
           invFun := fun j => ⟨(), j⟩
           left_inv := fun ⟨⟨⟩, _⟩ => rfl
           right_inv := fun _ => rfl }, fun ⟨⟨⟩, j⟩ t => key j t⟩

theorem isBracketValue_iff_of_isEmpty (L : FramedLink (ℝ × ℝ × ℝ)) (hL : IsEmpty L.ι)
    (c : ℤ[T;T⁻¹]) : L.IsBracketValue c ↔ c = 1 := by
  constructor
  · rintro ⟨D, ⟨L', ⟨φ, -, hφ⟩, e, -⟩, rfl⟩
    have h0 : L.ribbon = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => isEmptyElim k
    rw [h0, image_empty] at hφ
    have hL' : IsEmpty L'.ι :=
      ⟨fun k => (eq_empty_iff_forall_notMem.1 hφ.symm) (L'.ribbonMap (k, 1, 0)) ⟨k, 1, 0, rfl⟩⟩
    exact D.kauffmanBracket_of_isEmpty e.symm.isEmpty
  · rintro rfl
    let D₀ : Khovanov.PlaneDiagram :=
      { n := 0
        toFun := fun i => i.elim0
        smooth := fun i => i.elim0
        periodic := fun i => i.elim0
        eq := fun i => i.elim0
        deriv_ne_zero := fun i => i.elim0
        no_triple := fun i => i.elim0
        transverse := fun i => i.elim0
        finite := Set.finite_empty.subset fun _ ⟨i, _⟩ => i.elim0 }
    refine ⟨D₀, ⟨L, ⟨ContinuousMap.id _,
      ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, image_id _⟩,
      ⟨{ toFun := fun k => isEmptyElim k
         invFun := fun i => i.elim0
         left_inv := fun k => isEmptyElim k
         right_inv := fun i => i.elim0 }, fun k => isEmptyElim k⟩⟩,
      D₀.kauffmanBracket_of_isEmpty (inferInstanceAs (IsEmpty (Fin 0)))⟩

theorem cableRadius_two_one : cableRadius 2 1 = Real.exp (9 / 20) := by
  rw [cableRadius]
  norm_num

theorem cableRadius_two_zero : cableRadius 2 0 = Real.exp (1 / 20) := by
  rw [cableRadius]
  norm_num

theorem scaledUnknot_isBlackboardRibbon :
    (scaleLink FramedLink.unknot (Real.exp (1 / 5)) (Real.exp_pos _)).IsBlackboardRibbon
      (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)) := by
  have he : Real.exp (1 / 5) * Real.exp (1 / 2 - 1 / 4) = Real.exp (9 / 20) := by
    rw [← Real.exp_add]
    norm_num
  refine ⟨Equiv.ofUnique Unit (Fin 1), fun k t => ⟨?_, fun s => ?_⟩⟩
  · simp only [FramedLink.core, scaleLink, scaleMap, FramedLink.unknot, SolidTorus.toEuclidean,
      SolidTorus.core, ContinuousMap.comp_apply, ContinuousMap.coe_mk, circleDiagram, circleFun,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Prod.smul_mk,
      smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← he]
      ring
    · rw [← he]
      ring
    · norm_num
  · have hρ := Real.exp_pos (9 / 20 : ℝ)
    have hπ := Real.pi_pos
    refine ⟨(1 - Real.exp (1 / 5) * Real.exp (((FramedLink.band s : I) : ℝ) - 1 / 4) /
      Real.exp (9 / 20)) / (2 * π), ?_⟩
    rw [circleDiagram_velocity]
    simp only [FramedLink.ribbonMap, scaleLink, scaleMap, FramedLink.unknot,
      SolidTorus.toEuclidean, SolidTorus.core, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      circleDiagram, circleFun, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · field_simp
      ring
    · field_simp
      ring
    · norm_num

theorem unknot_isBlackboardLinkOf_circle :
    FramedLink.unknot.IsBlackboardLinkOf (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)) :=
  ⟨_, isotopic_scaleLink _ _ _, scaledUnknot_isBlackboardRibbon⟩

theorem circle_isBlackboardCable_two :
    (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).IsBlackboardCable 2
      (unknotCableDiagram 2) := by
  have hρ := Real.exp_pos (9 / 20 : ℝ)
  have hρ' := Real.exp_pos (1 / 20 : ℝ)
  have hlt : Real.exp (1 / 20) < Real.exp (9 / 20) := Real.exp_lt_exp.2 (by norm_num)
  have hπ := Real.pi_pos
  set ε : ℝ := (1 - Real.exp (1 / 20) / Real.exp (9 / 20)) / (2 * π) with hεdef
  have hq : Real.exp (1 / 20) / Real.exp (9 / 20) < 1 := (div_lt_one hρ).2 hlt
  have hq0 : 0 < Real.exp (1 / 20) / Real.exp (9 / 20) := div_pos hρ' hρ
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have h2ε : 2 * π * ε = 1 - Real.exp (1 / 20) / Real.exp (9 / 20) := by
    rw [hεdef]
    field_simp
  let e : Fin 2 ≃ Fin 1 × Fin 2 :=
    { toFun := fun k => (0, Fin.rev k)
      invFun := fun p => Fin.rev p.2
      left_inv := fun k => Fin.rev_rev k
      right_inv := fun p => Prod.ext (Subsingleton.elim _ _) (Fin.rev_rev _) }
  have hvel : ∀ t : ℝ,
      (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).velocity (0 : Fin 1) t =
        (Real.exp (9 / 20) * (-sin (2 * π * t) * (2 * π)),
          Real.exp (9 / 20) * (cos (2 * π * t) * (2 * π))) :=
    fun t => circleDiagram_velocity _ _ _ t
  have hrad : ∀ k : Fin 2,
      cableRadius 2 k = Real.exp (9 / 20) * (1 - 2 * π * ε * ((Fin.rev k : ℕ) : ℝ)) := by
    intro k
    fin_cases k
    · have h0 : (Fin.rev (0 : Fin 2) : ℕ) = 1 := rfl
      simp only [Fin.zero_eta, Fin.isValue, h0, Nat.cast_one, mul_one, cableRadius_two_zero]
      rw [h2ε]
      field_simp
      ring
    · have h1 : (Fin.rev (1 : Fin 2) : ℕ) = 0 := rfl
      simp only [Fin.mk_one, Fin.isValue, h1, Nat.cast_zero, mul_zero, sub_zero, mul_one,
        cableRadius_two_one]
  have hA : ∀ (k : Fin 2) (t : ℝ), (unknotCableDiagram 2).toFun k t =
      (((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).toFun (0 : Fin 1) t).1 +
          (ε * ((Fin.rev k : ℕ) : ℝ)) •
            (-((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).velocity (0 : Fin 1) t).2,
              ((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).velocity (0 : Fin 1) t).1),
        ((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).toFun (0 : Fin 1) t).2) := by
    intro k t
    simp only [hvel]
    simp only [unknotCableDiagram, concentricDiagram, circleDiagram, circleFun, hrad]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul]
      ring
  refine ⟨ε, hε, e, fun k t => hA k t, fun δ hδ hδε => ?_⟩
  · have hr : ∀ k : Fin 2, ((Fin.rev k : ℕ) : ℝ) ≤ 1 := fun k => by
      have := (Fin.rev k).2
      exact_mod_cast Nat.lt_succ_iff.1 this
    have hδ2 : 2 * π * δ ≤ 2 * π * ε := by nlinarith
    have hpos : ∀ k : Fin 2,
        0 < Real.exp (9 / 20) * (1 - 2 * π * δ * ((Fin.rev k : ℕ) : ℝ)) := fun k => by
      have h1 : 2 * π * δ * ((Fin.rev k : ℕ) : ℝ) ≤ 2 * π * δ :=
        mul_le_of_le_one_right (by positivity) (hr k)
      have h2 : 0 < 1 - 2 * π * δ * ((Fin.rev k : ℕ) : ℝ) := by linarith
      positivity
    have hinj : Function.Injective fun k : Fin 2 =>
        Real.exp (9 / 20) * (1 - 2 * π * δ * ((Fin.rev k : ℕ) : ℝ)) := by
      intro i j h
      have h1 := mul_left_cancel₀ hρ.ne' h
      have h2 : (2 * π * δ) * ((Fin.rev i : ℕ) : ℝ) = (2 * π * δ) * ((Fin.rev j : ℕ) : ℝ) := by
        linarith
      have h3 := mul_left_cancel₀ (by positivity : (2 * π * δ) ≠ 0) h2
      exact Fin.rev_injective (Fin.ext (by exact_mod_cast h3))
    have hB : ∀ (k : Fin 2) (t : ℝ), (concentricDiagram 2 _ hpos hinj).toFun k t =
        (((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).toFun (0 : Fin 1) t).1 +
            (δ * ((Fin.rev k : ℕ) : ℝ)) •
              (-((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).velocity (0 : Fin 1) t).2,
                ((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).velocity (0 : Fin 1) t).1),
          ((circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).toFun (0 : Fin 1) t).2) := by
      intro k t
      simp only [hvel]
      simp only [concentricDiagram, circleDiagram, circleFun]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul]
        ring
    exact ⟨concentricDiagram 2 _ hpos hinj, rfl, fun k t => hB k t⟩

end UnknotCableModel
