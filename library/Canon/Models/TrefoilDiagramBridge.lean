import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Topology.Knot.Polynomial.SkeinRelations
import Canon.Topology.Plane.JordanSchoenflies
import Canon.Models.Trefoil.NotIsotopic


noncomputable section

open Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilDiagramBridge

def toR3 : ((ℝ × ℝ) × ℝ) ≃ₜ ℝ³ where
  toFun p := !₂[p.1.1, p.1.2, p.2]
  invFun x := ((x 0, x 1), x 2)
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem not_exists_homeomorph_trefoilR3 :
    ¬ ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range TrefoilR3.trefoilR3 = range TrefoilR3.circleR3 := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨Ψ, hΨ⟩ := TrefoilR3.SphereExtend.extend_sphere ψ
  have hE : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range (fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z))
      = range TrefoilKnotTube.greatCircle := by
    refine ⟨Ψ, ?_⟩
    have h1 : Ψ '' range (fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z)) =
        TrefoilR3.sig '' (ψ '' range TrefoilR3.trefoilR3) := by
      simp only [← range_comp]
      congr 1
      funext z
      simp [hΨ]
    have h2 : TrefoilR3.sig '' range TrefoilR3.circleR3 = range TrefoilKnotTube.greatCircle := by
      rw [← range_comp]
      congr 1
      funext z
      exact TrefoilR3.sig_circle z
    rw [h1, hψ, h2]
  exact TrefoilComplement.Join.not_exists_homeomorph
    (TrefoilR3.coarseEquivalent_trans (TrefoilR3.coarseEquivalent_symm TrefoilR3.Join.sig_trefoil)
      hE)

theorem not_exists_homeomorph_of_toR3 {A B : Set ((ℝ × ℝ) × ℝ)}
    (hA : toR3 '' A = range TrefoilR3.trefoilR3) (hB : toR3 '' B = range TrefoilR3.circleR3) :
    ¬ ∃ g : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ), g '' A = B := by
  rintro ⟨g, hg⟩
  refine not_exists_homeomorph_trefoilR3 ⟨toR3.symm.trans (g.trans toR3), ?_⟩
  rw [← hA, ← hB, ← hg, image_image, image_image]
  congr 1

theorem coe_exp_pow (θ : ℝ) (n : ℕ) :
    (((Circle.exp θ) ^ n : Circle) : ℂ) = Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) := by
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem toR3_image_torusCurve :
    toR3 '' range (fun t : ℝ => (((2 + cos (6 * π * t)) * cos (4 * π * t),
      (2 + cos (6 * π * t)) * sin (4 * π * t)), sin (6 * π * t))) =
      range TrefoilR3.trefoilR3 := by
  have key : ∀ θ : ℝ, TrefoilR3.trefoilR3 (Circle.exp θ) =
      toR3 (((2 + cos (6 * π * (θ / (2 * π)))) * cos (4 * π * (θ / (2 * π))),
        (2 + cos (6 * π * (θ / (2 * π)))) * sin (4 * π * (θ / (2 * π)))),
        sin (6 * π * (θ / (2 * π)))) := by
    intro θ
    have e3 : 6 * π * (θ / (2 * π)) = ((3 : ℕ) : ℝ) * θ := by field_simp; ring
    have e2 : 4 * π * (θ / (2 * π)) = ((2 : ℕ) : ℝ) * θ := by field_simp; ring
    rw [e3, e2]
    simp only [TrefoilR3.trefoilR3, coe_exp_pow, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ext i
    fin_cases i <;> simp [toR3]
  rw [← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp (2 * π * t), ?_⟩
    rw [key]
    have ht : 2 * π * t / (2 * π) = t := by field_simp
    simp only [Function.comp_apply, ht]
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ / (2 * π), (key θ).symm⟩

theorem toR3_image_unitCircle :
    toR3 '' range (fun θ : ℝ => ((cos θ, sin θ), (0 : ℝ))) = range TrefoilR3.circleR3 := by
  rw [← range_comp]
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨Circle.exp θ, ?_⟩
    ext i
    fin_cases i <;> simp [TrefoilR3.circleR3, toR3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · rintro ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨θ, ?_⟩
    ext i
    fin_cases i <;> simp [TrefoilR3.circleR3, toR3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

theorem not_exists_homeomorph_torusCurve_unitCircle :
    ¬ ∃ g : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
      g '' range (fun t : ℝ => (((2 + cos (6 * π * t)) * cos (4 * π * t),
        (2 + cos (6 * π * t)) * sin (4 * π * t)), sin (6 * π * t))) =
        range (fun θ : ℝ => ((cos θ, sin θ), (0 : ℝ))) :=
  not_exists_homeomorph_of_toR3 toR3_image_torusCurve toR3_image_unitCircle

theorem exists_homeomorph_image_of_isotopicIn {D D' : Khovanov.PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsotopicIn K D') :
    ∃ g : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
      g '' (⋃ i, range (D.toFun i)) = ⋃ i, range (D'.toFun i) := by
  obtain ⟨H, -, -, -, σ, hσ⟩ := h
  refine ⟨H 1, ?_⟩
  ext y
  simp only [mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨x, ⟨i, s, rfl⟩, rfl⟩
    obtain ⟨φ, -, -, hφ⟩ := hσ i
    exact ⟨σ i, φ s, (hφ s).symm⟩
  · rintro ⟨j, u, rfl⟩
    obtain ⟨φ, -, -, hφ⟩ := hσ (σ.symm j)
    refine ⟨D.toFun (σ.symm j) (φ.symm u), ⟨σ.symm j, _, rfl⟩, ?_⟩
    rw [hφ, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem exists_circle_lift {X : Type*} [TopologicalSpace X] {c : ℝ → X} (hc : Continuous c)
    (hp : Function.Periodic c 1) :
    ∃ G : Circle → X, Continuous G ∧ ∀ t, G (Circle.exp (2 * π * t)) = c t := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap (map_continuous _)
      Circle.exp_surjective
  let G : Circle → X := fun z => c (Classical.choose (Circle.exp_surjective z) / (2 * π))
  have hG : ∀ θ, G (Circle.exp θ) = c (θ / (2 * π)) := by
    intro θ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Classical.choose_spec (Circle.exp_surjective
      (Circle.exp θ)))
    have e : Classical.choose (Circle.exp_surjective (Circle.exp θ)) / (2 * π) =
        θ / (2 * π) + (m : ℝ) * 1 := by
      rw [hm]; field_simp
    show c _ = _
    rw [e, hp.int_mul m]
  refine ⟨G, hq.continuous_iff.2 ?_, fun t => ?_⟩
  · have : G ∘ Circle.exp = fun θ => c (θ / (2 * π)) := funext hG
    rw [this]
    exact hc.comp (by fun_prop)
  · rw [hG]
    congr 1
    field_simp

theorem exists_homeomorph_image_unitCircle_of_isTrivialKnot {D : Khovanov.PlaneDiagram}
    (hT : D.IsTrivialKnot) :
    ∃ g : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
      g '' (⋃ i, range (D.toFun i)) = range (fun θ : ℝ => ((cos θ, sin θ), (0 : ℝ))) := by
  obtain ⟨hn, hx⟩ := hT
  let i0 : Fin D.n := ⟨0, by omega⟩
  have hi : ∀ i : Fin D.n, i = i0 := fun i => Fin.ext (by have := i.2; simp [i0]; omega)
  obtain ⟨G, hGc, hG⟩ := exists_circle_lift (D.smooth i0).continuous (D.periodic i0)
  let E := Complex.equivRealProdCLM.toHomeomorph
  let γ : Circle → ℂ := fun z => E.symm (G z).1
  have hγc : Continuous γ := E.symm.continuous.comp (continuous_fst.comp hGc)
  have hγi : Function.Injective γ := by
    intro z w hzw
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨b, rfl⟩ := Circle.exp_surjective w
    have ha : G (Circle.exp a) = D.toFun i0 (a / (2 * π)) := by
      rw [← hG]; congr 2; field_simp
    have hb : G (Circle.exp b) = D.toFun i0 (b / (2 * π)) := by
      rw [← hG]; congr 2; field_simp
    have h1 : (D.toFun i0 (a / (2 * π))).1 = (D.toFun i0 (b / (2 * π))).1 := by
      rw [← ha, ← hb]; exact E.symm.injective hzw
    have h2 : D.toFun i0 (a / (2 * π)) = D.toFun i0 (b / (2 * π)) := by
      by_contra hne
      have hmem : (D.toFun i0 (a / (2 * π))).1 ∈ D.crossings :=
        ⟨i0, i0, _, _, rfl, h1.symm, hne⟩
      rw [hx] at hmem
      exact hmem
    obtain ⟨-, k, hk⟩ := D.eq i0 i0 _ _ h2
    rw [Circle.exp_eq_exp]
    refine ⟨-k, ?_⟩
    have hk' : b = a + k * (2 * π) := by
      field_simp at hk
      linarith
    rw [hk']
    push_cast
    ring
  obtain ⟨Φ, hΦ, -⟩ := Schoenflies.schoenflies_plane γ hγc hγi
  have hemb : Topology.IsClosedEmbedding ((↑) : Circle → ℂ) :=
    (show IsClosed (Submonoid.unitSphere ℂ : Set ℂ) from
      Metric.isClosed_sphere).isClosedEmbedding_subtypeVal
  obtain ⟨H, hH⟩ := ContinuousMap.exists_extension' hemb
    ⟨fun z => (G z).2, continuous_snd.comp hGc⟩
  let ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (E.symm.trans Φ.symm).trans E
  let h : ℝ × ℝ → ℝ := fun p => H (Φ.symm (E.symm p))
  have hc : Continuous h := H.continuous.comp (Φ.symm.continuous.comp E.symm.continuous)
  let S : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
    { toFun := fun q => (q.1, q.2 - h q.1)
      invFun := fun q => (q.1, q.2 + h q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨S.trans (ψ.prodCongr (Homeomorph.refl ℝ)), ?_⟩
  have key : ∀ t, (S.trans (ψ.prodCongr (Homeomorph.refl ℝ))) (D.toFun i0 t) =
      ((cos (2 * π * t), sin (2 * π * t)), (0 : ℝ)) := by
    intro t
    rw [← hG t]
    set z := Circle.exp (2 * π * t) with hzdef
    have hz : Φ.symm (E.symm (G z).1) = (z : ℂ) := by
      rw [Homeomorph.symm_apply_eq]
      exact (hΦ z).symm
    have hH' : H (z : ℂ) = (G z).2 := congrFun hH z
    have e1 : (S.trans (ψ.prodCongr (Homeomorph.refl ℝ))) (G z) = (E (z : ℂ), (0 : ℝ)) := by
      show (ψ (G z).1, (G z).2 - h (G z).1) = _
      simp only [ψ, h, Homeomorph.trans_apply, hz, hH', sub_self]
    rw [e1, hzdef, Circle.coe_exp]
    show (((Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)).re,
      (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)).im), (0 : ℝ)) = _
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hU : (⋃ i, range (D.toFun i)) = range (D.toFun i0) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hxi⟩
      rw [hi i] at hxi
      exact hxi
    · exact fun hx => ⟨i0, hx⟩
  rw [hU, ← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨2 * π * t, (key t).symm⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨θ / (2 * π), ?_⟩
    simp only [Function.comp_apply, key]
    congr 3 <;> field_simp

end TrefoilDiagramBridge
