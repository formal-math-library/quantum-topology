/-
A resolution of a singular framed knot is isotopic to any small displacement with the same signs.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Displacement

/-!
# From a resolution to a small displacement

Let `L`, framed by `fr`, be joined to the singular framed knot `K` by the curves
`K + s • (L - K)`, `0 < s ≤ 1`, which are injective with nowhere tangent fields
`σ + s • (fr - σ)`.  If for one such `s` the convex combinations of the displacement `L - K` with
another displacement `e` (and of `fr - σ` with `ge`) also give injective curves with nowhere
tangent fields, then the knot `K + s • e`, framed by the normal part of `σ + s • ge`, has the same
limiting self-linking integral as `L` framed by `fr`
(`SelfLinkingOrder.exists_knot_limPushLinking_eq`).
-/

open Set Function Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SelfLinkingOrder

/-- The knot `K + s • e`, framed by the normal part of `σ + s • ge`, has the same limiting
self-linking integral as a resolution `L` of `K` framed by `fr`, if the convex combinations of the
two displacements, scaled by `s`, give injective curves with nowhere tangent fields. -/
theorem exists_knot_limPushLinking_eq (K : SingularFramedKnot) (L : ParametrizedKnot)
    {fr e ge : Circle → EuclideanSpace ℝ (Fin 3)} (hfr : ContDiff ℝ ∞ fun t => fr (Circle.exp t))
    (hfrn : ∀ t, ⟪fr (Circle.exp t), deriv (fun t => L.toFun (Circle.exp t)) t⟫_ℝ = 0)
    (he : ContDiff ℝ ∞ fun t => e (Circle.exp t)) (hge : ContDiff ℝ ∞ fun t => ge (Circle.exp t))
    (hres : ∀ s ∈ Ioc (0 : ℝ) 1,
      Injective (fun z => K.toFun z + s • (L.toFun z - K.toFun z)) ∧
      ∀ t, LinearIndependent ℝ
        ![deriv (fun t => K.toFun (Circle.exp t) +
            s • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t))) t,
          K.frame.toFun (Circle.exp t) + s • (fr (Circle.exp t) - K.frame.toFun (Circle.exp t))])
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hmix : ∀ u ∈ Icc (0 : ℝ) 1,
      Injective (fun z => K.toFun z + s • ((1 - u) • (L.toFun z - K.toFun z) + u • e z)) ∧
      ∀ t, LinearIndependent ℝ
        ![deriv (fun t => K.toFun (Circle.exp t) +
            s • ((1 - u) • (L.toFun (Circle.exp t) - K.toFun (Circle.exp t)) +
              u • e (Circle.exp t))) t,
          K.frame.toFun (Circle.exp t) +
            s • ((1 - u) • (fr (Circle.exp t) - K.frame.toFun (Circle.exp t)) +
              u • ge (Circle.exp t))]) :
    ∃ M : ParametrizedKnot, (∀ z, M.toFun z = K.toFun z + s • e z) ∧
      (∀ t, LinearIndependent ℝ ![deriv (fun t => M.toFun (Circle.exp t)) t,
        K.frame.toFun (Circle.exp t) + s • ge (Circle.exp t)]) ∧
      L.limPushLinking fr =
        M.limPushLinking (normalPart M.toFun fun z => K.frame.toFun z + s • ge z) := by
  have hκ := K.contDiff'
  have hl := L.contDiff'
  have hσ := K.frame.contDiff'
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hM1 := (hmix 1 h1mem).1
  have hM2 := (hmix 1 h1mem).2
  simp only [sub_self, zero_smul, zero_add, one_smul] at hM1 hM2
  set M : ParametrizedKnot := ⟨fun z => K.toFun z + s • e z, hM1, hκ.add (he.const_smul s),
    fun t => (hM2 t).ne_zero 0⟩ with hM
  set Km : ParametrizedKnot := ⟨fun z => K.toFun z + s • (L.toFun z - K.toFun z), (hres s hs).1,
    hκ.add ((hl.sub hκ).const_smul s), fun t => ((hres s hs).2 t).ne_zero 0⟩ with hKm
  refine ⟨M, fun z => rfl, hM2, ?_⟩
  have step1 := limPushLinking_eq_of_segment
    (c := fun σ z => K.toFun z + σ • (L.toFun z - K.toFun z))
    (φ := fun σ z => K.frame.toFun z + σ • (fr z - K.frame.toFun z)) (I := Ioc 0 1)
    ordConnected_Ioc
    ((hκ.comp contDiff_snd).add
      (contDiff_fst.smul ((hl.comp contDiff_snd).sub (hκ.comp contDiff_snd))))
    ((hσ.comp contDiff_snd).add
      (contDiff_fst.smul ((hfr.comp contDiff_snd).sub (hσ.comp contDiff_snd))))
    (fun σ hσ' => (hres σ hσ').1) (fun σ hσ' => (hres σ hσ').2) hs ⟨one_pos, le_rfl⟩
    (Ka := Km) (Kb := L) (νa := fun z => K.frame.toFun z + s • (fr z - K.frame.toFun z))
    (νb := fr) (fun z => rfl) (fun z => by simp) (fun z => rfl) (fun z => by simp)
  have step2 := limPushLinking_eq_of_segment
    (c := fun u z => K.toFun z + s • ((1 - u) • (L.toFun z - K.toFun z) + u • e z))
    (φ := fun u z => K.frame.toFun z + s • ((1 - u) • (fr z - K.frame.toFun z) + u • ge z))
    (I := Icc 0 1) ordConnected_Icc
    ((hκ.comp contDiff_snd).add ((((contDiff_const.sub contDiff_fst).smul
      ((hl.comp contDiff_snd).sub (hκ.comp contDiff_snd))).add
        (contDiff_fst.smul (he.comp contDiff_snd))).const_smul s))
    ((hσ.comp contDiff_snd).add ((((contDiff_const.sub contDiff_fst).smul
      ((hfr.comp contDiff_snd).sub (hσ.comp contDiff_snd))).add
        (contDiff_fst.smul (hge.comp contDiff_snd))).const_smul s))
    (fun u hu => (hmix u hu).1) (fun u hu => (hmix u hu).2) ⟨le_rfl, zero_le_one⟩ h1mem
    (Ka := Km) (Kb := M) (νa := fun z => K.frame.toFun z + s • (fr z - K.frame.toFun z))
    (νb := fun z => K.frame.toFun z + s • ge z)
    (fun z => by simp [hKm]) (fun z => by simp [hM]) (fun z => by simp) (fun z => by simp)
  rw [normalPart_eq_self hfrn] at step1
  rw [← step1, step2]

end SelfLinkingOrder
