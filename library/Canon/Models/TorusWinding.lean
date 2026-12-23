/-
The standard orientation of the torus by positive discs, and positive annuli in it.
-/
import Canon.Topology.MappingClassGroup.CentralExtension
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Positive squares in an annulus of the torus

The open annulus `(θ, t) ↦ (arctan t / π, θ)` of the torus `(ℝ/ℤ)²` carries embedded squares
that wind once counterclockwise around their centre (`TorusWinding.posSquares`).
-/

universe u

noncomputable section

namespace TorusWinding

open Set Topology unitInterval

/-- The coordinate `t ↦ arctan t / π`, an increasing map of the real line onto `(-1/2, 1/2)`. -/
def arcCoord (t : ℝ) : ℝ := Real.arctan t / Real.pi

/-- The coordinate `arctan t / π` lies in `[-1/2, 1/2)`, a fundamental domain of `ℝ/ℤ`. -/
theorem arcCoord_mem (t : ℝ) : arcCoord t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hp := Real.pi_pos
  constructor
  · rw [arcCoord, le_div_iff₀ hp]
    linarith
  · rw [arcCoord, div_lt_iff₀ hp]
    linarith

/-- The map `t ↦ arctan t / π mod ℤ` of the real line into the circle is injective. -/
theorem arcCoord_coe_injective :
    Function.Injective fun t : ℝ => ((arcCoord t : ℝ) : UnitAddCircle) := by
  intro s t h
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (arcCoord_mem s) (arcCoord_mem t)).1 h
  apply Real.arctan_injective
  have hp := Real.pi_pos.ne'
  simpa [arcCoord, div_left_inj' hp] using h'

/-- The map `t ↦ arctan t / π mod ℤ` of the real line into the circle is an open embedding. -/
theorem isOpenEmbedding_arcCoord_coe :
    IsOpenEmbedding fun t : ℝ => ((arcCoord t : ℝ) : UnitAddCircle) := by
  have harc : IsOpenEmbedding Real.arctan :=
    ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_arctan]; exact ordConnected_Ioo),
      by rw [Real.range_arctan]; exact isOpen_Ioo⟩
  have hdiv : IsOpenMap fun x : ℝ => x / Real.pi := by
    have : (fun x : ℝ => x / Real.pi) = Homeomorph.mulRight₀ Real.pi⁻¹
        (inv_ne_zero Real.pi_pos.ne') := by
      funext x
      simp [div_eq_mul_inv]
    rw [this]
    exact (Homeomorph.mulRight₀ _ _).isOpenMap
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ arcCoord_coe_injective ?_
  · unfold arcCoord
    exact continuous_quotient_mk'.comp (Real.continuous_arctan.div_const _)
  · exact (QuotientAddGroup.isOpenMap_coe).comp (hdiv.comp harc.isOpenMap)

/-- An open annulus of the torus: `(θ, t) ↦ (arctan t / π, θ)`, the torus less the circle
`{1/2} × S¹`; its core `t = 1/2` is the circle `{arctan(1/2) / π} × S¹`. -/
def annulusMap (p : UnitAddCircle × ℝ) : T2 := (((arcCoord p.2 : ℝ) : UnitAddCircle), p.1)

/-- The annulus `(θ, t) ↦ (arctan t / π, θ)` is an open embedding of `S¹ × ℝ` into the torus. -/
theorem isOpenEmbedding_annulusMap : IsOpenEmbedding annulusMap :=
  (Homeomorph.prodComm UnitAddCircle UnitAddCircle).isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_arcCoord_coe)

/-- The disc `(s, v) ↦ (arctan s / π, v / 2)` of the torus. -/
def annulusDisc : C(I × I, T2) :=
  ⟨fun x => (((arcCoord x.1 : ℝ) : UnitAddCircle), ((((x.2 : ℝ) / 2 : ℝ)) : UnitAddCircle)), by
    unfold arcCoord
    fun_prop⟩

/-- The disc `(s, v) ↦ (arctan s / π, v / 2)` of the torus is injective. -/
theorem annulusDisc_injective : Function.Injective annulusDisc := by
  intro x y h
  exact Prod.ext (Subtype.ext (arcCoord_coe_injective (congrArg Prod.fst h)))
    (half_coe_injective (congrArg Prod.snd h))

/-- A convex combination of two negative numbers is negative. -/
theorem mix_neg {a b t : ℝ} (ha : a < 0) (hb : b < 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b < 0 := by
  rcases h0.eq_or_lt with h | h
  · subst h
    linarith
  · nlinarith [mul_neg_of_pos_of_neg h hb, mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 ha.le)]

/-- The disc `(s, v) ↦ (arctan s / π, v / 2)` winds once counterclockwise around its centre: it
is joined to the standard disc through fields nonvanishing off the centre, since `arctan` is
increasing. -/
theorem wind_annulusDisc : wind annulusDisc = 2 * Real.pi := by
  rw [wind, vec_eq _ ⟨fun x => arcCoord x.1, by unfold arcCoord; fun_prop⟩
    ⟨fun x => (x.2 : ℝ) / 2, by fun_prop⟩ (fun _ => rfl) (fun _ => rfl), ← W_stdVec]
  symm
  refine W_eq_of_homotopy ⟨fun p => (⟨(1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) / 2 - 1 / 4) +
      (p.1 : ℝ) * (arcCoord p.2.1 - arcCoord (1 / 2)), (p.2.2 : ℝ) / 2 - 1 / 4⟩ : ℂ),
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun p : I × (I × I) => ((1 - (p.1 : ℝ)) * ((p.2.1 : ℝ) / 2 - 1 / 4) +
        (p.1 : ℝ) * (Real.arctan p.2.1 / Real.pi - Real.arctan (1 / 2) / Real.pi),
        (p.2.2 : ℝ) / 2 - 1 / 4))⟩ (fun t x hx => ?_) (fun x => ?_) (fun x => ?_)
  · intro h
    have hre : (1 - (t : ℝ)) * ((x.1 : ℝ) / 2 - 1 / 4) +
        (t : ℝ) * (arcCoord x.1 - arcCoord (1 / 2)) = 0 := congrArg Complex.re h
    have him : (x.2 : ℝ) / 2 - 1 / 4 = 0 := congrArg Complex.im h
    have h2 : (x.2 : ℝ) = 1 / 2 := by linarith
    have hp := Real.pi_pos
    rcases lt_trichotomy (x.1 : ℝ) (1 / 2) with hlt | heq | hgt
    · have hb : arcCoord x.1 - arcCoord (1 / 2) < 0 := by
        rw [sub_neg, arcCoord, arcCoord, div_lt_div_iff_of_pos_right hp]
        exact Real.arctan_lt_arctan_iff.2 hlt
      have := mix_neg (a := (x.1 : ℝ) / 2 - 1 / 4) (by linarith) hb t.2.1 t.2.2
      linarith
    · exact hx (Prod.ext (Subtype.ext heq) (Subtype.ext h2))
    · have hb : arcCoord (1 / 2) - arcCoord x.1 < 0 := by
        rw [sub_neg, arcCoord, arcCoord, div_lt_div_iff_of_pos_right hp]
        exact Real.arctan_lt_arctan_iff.2 hgt
      have := mix_neg (a := 1 / 4 - (x.1 : ℝ) / 2) (by linarith) hb t.2.1 t.2.2
      linarith
  · apply Complex.ext <;> simp [stdVec]
  · apply Complex.ext <;> norm_num [vecOf, ctr, half]

/-- The disc `(s, v) ↦ (s / 2, arctan v / π)` of the torus. -/
def annulusDisc' : C(I × I, T2) :=
  ⟨fun x => ((((x.1 : ℝ) / 2 : ℝ) : UnitAddCircle), ((arcCoord x.2 : ℝ) : UnitAddCircle)), by
    unfold arcCoord
    fun_prop⟩

/-- The disc `(s, v) ↦ (s / 2, arctan v / π)` of the torus is injective. -/
theorem annulusDisc'_injective : Function.Injective annulusDisc' := by
  intro x y h
  exact Prod.ext (half_coe_injective (congrArg Prod.fst h))
    (Subtype.ext (arcCoord_coe_injective (congrArg Prod.snd h)))

/-- The disc `(s, v) ↦ (s / 2, arctan v / π)` winds once counterclockwise around its centre: it
is joined to the standard disc through fields nonvanishing off the centre. -/
theorem wind_annulusDisc' : wind annulusDisc' = 2 * Real.pi := by
  rw [wind, vec_eq _ ⟨fun x => (x.1 : ℝ) / 2, by fun_prop⟩
    ⟨fun x => arcCoord x.2, by unfold arcCoord; fun_prop⟩ (fun _ => rfl) (fun _ => rfl),
    ← W_stdVec]
  symm
  refine W_eq_of_homotopy ⟨fun p => (⟨(p.2.1 : ℝ) / 2 - 1 / 4, (1 - (p.1 : ℝ)) *
      ((p.2.2 : ℝ) / 2 - 1 / 4) + (p.1 : ℝ) * (arcCoord p.2.2 - arcCoord (1 / 2))⟩ : ℂ),
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun p : I × (I × I) => ((p.2.1 : ℝ) / 2 - 1 / 4, (1 - (p.1 : ℝ)) *
        ((p.2.2 : ℝ) / 2 - 1 / 4) +
        (p.1 : ℝ) * (Real.arctan p.2.2 / Real.pi - Real.arctan (1 / 2) / Real.pi)))⟩
    (fun t x hx => ?_) (fun x => ?_) (fun x => ?_)
  · intro h
    have hre : (x.1 : ℝ) / 2 - 1 / 4 = 0 := congrArg Complex.re h
    have him : (1 - (t : ℝ)) * ((x.2 : ℝ) / 2 - 1 / 4) +
        (t : ℝ) * (arcCoord x.2 - arcCoord (1 / 2)) = 0 := congrArg Complex.im h
    have h1 : (x.1 : ℝ) = 1 / 2 := by linarith
    have hp := Real.pi_pos
    rcases lt_trichotomy (x.2 : ℝ) (1 / 2) with hlt | heq | hgt
    · have hb : arcCoord x.2 - arcCoord (1 / 2) < 0 := by
        rw [sub_neg, arcCoord, arcCoord, div_lt_div_iff_of_pos_right hp]
        exact Real.arctan_lt_arctan_iff.2 hlt
      have := mix_neg (a := (x.2 : ℝ) / 2 - 1 / 4) (by linarith) hb t.2.1 t.2.2
      linarith
    · exact hx (Prod.ext (Subtype.ext h1) (Subtype.ext heq))
    · have hb : arcCoord (1 / 2) - arcCoord x.2 < 0 := by
        rw [sub_neg, arcCoord, arcCoord, div_lt_div_iff_of_pos_right hp]
        exact Real.arctan_lt_arctan_iff.2 hgt
      have := mix_neg (a := 1 / 4 - (x.2 : ℝ) / 2) (by linarith) hb t.2.1 t.2.2
      linarith
  · apply Complex.ext <;> simp [stdVec]
  · apply Complex.ext <;> norm_num [vecOf, ctr, half]

end TorusWinding
