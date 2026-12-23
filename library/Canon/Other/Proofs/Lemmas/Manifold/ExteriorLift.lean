import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocalAtTarget

/-!
# Lifting circle-valued maps from the exterior to the complement

A map to the circle on the complement of the core of a tube that lifts to `ℝ` on the exterior
lifts on the whole complement, as the tube without its core retracts to its boundary torus.
-/

noncomputable section

open Topology unitInterval

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- A lift on the exterior extends to a lift on the complement of the core. -/
theorem IsTube.exists_lift_of_exterior_lift [T2Space X] (h : IsTube τ)
    (P : C(↥(tubeCore τ)ᶜ, Circle)) (L : C(knotExterior τ, ℝ))
    (hL : ∀ x, Circle.exp (L x) = P (knotExteriorToCompl τ x)) :
    ∃ Lt : C(↥(tubeCore τ)ᶜ, ℝ), ∀ x, Circle.exp (Lt x) = P x := by
  have hA : ∀ p : ↥(τ ⁻¹' (tubeCore τ)ᶜ), (p.1.2 : ℂ) ≠ 0 := fun p h0 => p.2
    ⟨p.1.1, congrArg τ (Prod.ext rfl (Subtype.ext h0.symm))⟩
  have hA' : ∀ p : SolidTorus, (p.2 : ℂ) ≠ 0 → τ p ∈ (tubeCore τ)ᶜ := fun p hp ⟨z, hz⟩ =>
    hp (congrArg (fun q : SolidTorus => (q.2 : ℂ)) (h.isEmbedding.injective hz)).symm
  have hmemD : ∀ x : I × ↥(τ ⁻¹' (tubeCore τ)ᶜ),
      ((((1 - (x.1 : ℝ)) / ‖(x.2.1.2 : ℂ)‖ + x.1 : ℝ) : ℂ) * x.2.1.2) ∈
        Metric.closedBall (0 : ℂ) 1 ∧
      ((((1 - (x.1 : ℝ)) / ‖(x.2.1.2 : ℂ)‖ + x.1 : ℝ) : ℂ) * x.2.1.2) ≠ 0 := fun x => by
    have hn : 0 < ‖(x.2.1.2 : ℂ)‖ := norm_pos_iff.2 (hA x.2)
    have h1 := mem_closedBall_zero_iff.1 x.2.1.2.2
    have hc : 0 < (1 - (x.1 : ℝ)) / ‖(x.2.1.2 : ℂ)‖ + x.1 := by
      rcases x.1.2.2.lt_or_eq with ht | ht
      · have := div_pos (sub_pos.2 ht) hn
        linarith [x.1.2.1]
      · rw [ht]; norm_num
    refine ⟨mem_closedBall_zero_iff.2 ?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (hA x.2)⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, add_mul, div_mul_cancel₀ _ hn.ne']
    nlinarith [x.1.2.1]
  let ρ : C(I × ↥(τ ⁻¹' (tubeCore τ)ᶜ), ↥(τ ⁻¹' (tubeCore τ)ᶜ)) :=
    ⟨fun x => ⟨(x.2.1.1, ⟨_, (hmemD x).1⟩), hA' _ (hmemD x).2⟩, by
      refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (Continuous.subtype_mk ?_ _)).subtype_mk _
      have hw : Continuous fun x : I × ↥(τ ⁻¹' (tubeCore τ)ᶜ) => (x.2.1.2 : ℂ) := by fun_prop
      exact (Complex.continuous_ofReal.comp ((((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).div hw.norm
          fun x => norm_ne_zero_iff.2 (hA x.2))).add
            (continuous_subtype_val.comp continuous_fst))).mul hw⟩
  let ι : C(↥(τ ⁻¹' (tubeCore τ)ᶜ), ↥(tubeCore τ)ᶜ) :=
    ⟨fun p => ⟨τ p.1, p.2⟩, (h.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hρ0 : ∀ a : ↥(τ ⁻¹' (tubeCore τ)ᶜ), τ (ρ (0, a)).1 ∈ knotExterior τ := fun a => by
    simp only [tubeExterior, Set.iUnion_const, Set.mem_compl_iff]
    rintro ⟨q, hq, e⟩
    obtain rfl := h.isEmbedding.injective e
    simp [ρ, SolidTorus.openPart, hA a] at hq
  let r : C(↥(τ ⁻¹' (tubeCore τ)ᶜ), knotExterior τ) :=
    ⟨fun a => ⟨τ (ρ (0, a)).1, hρ0 a⟩, (h.isEmbedding.continuous.comp
      (continuous_subtype_val.comp (ρ.continuous.comp (.prodMk_right 0)))).subtype_mk _⟩
  let H : C(I × ↥(τ ⁻¹' (tubeCore τ)ᶜ), Circle) := P.comp (ι.comp ρ)
  have hH0 : ∀ a, H (0, a) = Circle.exp (L.comp r a) := fun a => (hL (r a)).symm
  let G := Circle.isCoveringMap_exp.liftHomotopy H (L.comp r) hH0
  have hG : ∀ x, Circle.exp (G x) = H x := fun x =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (L.comp r) hH0) x
  have hρ1 : ∀ a, ρ (1, a) = a := fun a =>
    Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [ρ])))
  have hconst : ∀ a : ↥(τ ⁻¹' (tubeCore τ)ᶜ), ‖(a.1.2 : ℂ)‖ = 1 → G (1, a) = L (r a) :=
    fun a ha => by
    have e := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : I => G (t, a)) (g₂ := fun _ : I => G (0, a)) (by fun_prop) (by fun_prop)
      (funext fun t => by
        have hρt : ρ (t, a) = ρ (0, a) :=
          Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [ρ, ha])))
        simp only [Function.comp_apply, hG, H, ContinuousMap.comp_apply, hρt]) 0 rfl
    exact (congr_fun e 1).trans
      (Circle.isCoveringMap_exp.liftHomotopy_zero H (L.comp r) hH0 a)
  let S : C(knotExterior τ ⊕ ↥(τ ⁻¹' (tubeCore τ)ᶜ), ↥(tubeCore τ)ᶜ) :=
    ⟨Sum.elim (knotExteriorToCompl τ) ι,
      (knotExteriorToCompl τ).continuous.sumElim ι.continuous⟩
  let T : C(knotExterior τ ⊕ ↥(τ ⁻¹' (tubeCore τ)ᶜ), ℝ) :=
    ⟨Sum.elim L (fun a => G (1, a)), L.continuous.sumElim (by fun_prop)⟩
  have hsurj : Function.Surjective S := fun x => by
    rcases (h.knotExterior_union_range ▸ Set.mem_univ x.1 :
      x.1 ∈ knotExterior τ ∪ Set.range τ) with hx | ⟨p, hp⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨p, (hp.symm ▸ x.2 : τ p ∈ (tubeCore τ)ᶜ)⟩, Subtype.ext hp⟩
  have hτc : IsClosedEmbedding τ :=
    h.isEmbedding.continuous.isClosedEmbedding h.isEmbedding.injective
  have hinl : IsClosedMap (knotExteriorToCompl τ) := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.1 hs
    refine isClosed_induced_iff.2 ⟨t ∩ knotExterior τ, ht.inter h.isClosed_knotExterior, ?_⟩
    ext x
    exact ⟨fun hx => ⟨⟨x.1, hx.2⟩, hx.1, Subtype.ext rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨hy, y.2⟩⟩
  have hclosed : IsClosedMap S :=
    hinl.sumElim (hτc.restrictPreimage _).isClosedMap
  have hfac : Function.FactorsThrough T S := by
    have key : ∀ (x : knotExterior τ) (a : ↥(τ ⁻¹' (tubeCore τ)ᶜ)),
      (x : X) = τ a.1 → L x = G (1, a) := fun x a e => by
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
        (h.knotExterior_inter_range ▸ ⟨x.2, a.1, e.symm⟩ : (x : X) ∈ τ '' SolidTorus.boundary)
      have ha : a.1 = boundaryMap t := h.isEmbedding.injective (e.symm.trans ht.symm)
      have hn : ‖(a.1.2 : ℂ)‖ = 1 := by rw [ha]; exact Circle.norm_coe t.2
      rw [hconst a hn]
      refine congrArg L (Subtype.ext ?_)
      refine e.trans (congrArg τ ?_)
      exact Prod.ext rfl (Subtype.ext (by simp [ρ, hn]))
    rintro (x | a) (y | b) e <;> have e' := congrArg Subtype.val e
    · exact congrArg L (Subtype.ext e')
    · exact key x b e'
    · exact (key y a e'.symm).symm
    · exact congrArg (fun c => G (1, c)) (Subtype.ext (h.isEmbedding.injective e'))
  have hq : IsQuotientMap S := hclosed.isQuotientMap S.continuous hsurj
  refine ⟨hq.lift T hfac, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj x
  rw [show hq.lift T hfac (S y) = T y from congrArg (fun F => F y) (hq.lift_comp T hfac)]
  rcases y with x | a
  · exact hL x
  · show Circle.exp (G (1, a)) = P (ι a)
    rw [hG]
    exact congrArg (P ∘ ι) (hρ1 a)

end Canon
