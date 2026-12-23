import Canon.Other.Proofs.Lemmas.Manifold.DehnSurgery
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Fillings of the solid torus along its meridian

Filling the boundary of a solid torus along the meridian never gives a simply connected space:
the projection to the circle extends over the filling.
-/

noncomputable section

open Topology unitInterval

namespace Canon

open SolidTorus

/-- A map from the boundary torus to the circle that is null-homotopic on the meridian extends
over the solid torus. -/
theorem exists_extension_of_meridian_nullhomotopic (φ : C(Torus, Circle))
    (h : (φ.comp ⟨fun w => (1, w), by fun_prop⟩ : C(Circle, Circle)).Nullhomotopic) :
    ∃ g : C(SolidTorus, Circle), ∀ t, g (boundaryMap t) = φ t := by
  let d : C(Torus, Circle) := ⟨fun t => φ t * (φ (t.1, 1))⁻¹, by fun_prop⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨H⟩ := hc.symm
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = c * (φ ((1 : Circle), (1 : Circle)))⁻¹ :=
    ⟨_, Circle.exp_arg _⟩
  let H₁ : C(I × Circle, Circle) := ⟨fun p => H p * (φ ((1 : Circle), (1 : Circle)))⁻¹, by fun_prop⟩
  let L₁ := Circle.isCoveringMap_exp.liftHomotopy H₁ (ContinuousMap.const Circle a)
    (fun z => by simp [H₁, ha])
  have hL₁ : ∀ p, Circle.exp (L₁ p) = H₁ p := fun p => congr_fun
    (Circle.isCoveringMap_exp.liftHomotopy_lifts H₁ (ContinuousMap.const Circle a)
      (fun z => by simp [H₁, ha])) p
  let b : C(Circle, ℝ) := ⟨fun w => L₁ (1, w), by fun_prop⟩
  have hb : ∀ w, Circle.exp (b w) = d (1, w) := fun w => by
    show Circle.exp (L₁ (1, w)) = _
    rw [hL₁]
    simp [H₁, d]
  let H₂ : C(I × Circle, Circle) :=
    ⟨fun p => d (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩
  let L := Circle.isCoveringMap_exp.liftHomotopy H₂ b (fun w => by simp [H₂, hb])
  have hL : ∀ p, Circle.exp (L p) = H₂ p := fun p => congr_fun
    (Circle.isCoveringMap_exp.liftHomotopy_lifts H₂ b (fun w => by simp [H₂, hb])) p
  have h0 : ∀ w, L (0, w) = b w := fun w =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H₂ b (fun w => by simp [H₂, hb]) w
  have hbase : (fun t : I => L (t, 1)) = fun _ => L (0, 1) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_)
      0 rfl
    simp [hL, H₂, d]
  have hend : ∀ w, L (1, w) = L (0, w) := by
    refine fun w => congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun w => L (1, w)) (g₂ := fun w => L (0, w)) (by fun_prop) (by fun_prop)
      (funext fun u => ?_) 1 (congr_fun hbase 1)) w
    simp [hL, H₂, d]
  let E : C(I × Circle, Torus) := ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩
  have hsurj : Function.Surjective E := fun ⟨z, w⟩ => by
    obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    refine ⟨(⟨Int.fract (s / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, w), ?_⟩
    refine Prod.ext ?_ rfl
    show Circle.exp (2 * Real.pi * Int.fract (s / (2 * Real.pi))) = z
    rw [← hs, Circle.exp_eq_exp]
    refine ⟨-⌊s / (2 * Real.pi)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  have hq : IsQuotientMap E := E.continuous.isClosedMap.isQuotientMap E.continuous hsurj
  have hfac : Function.FactorsThrough L E := by
    rintro ⟨s, w⟩ ⟨s', w'⟩ e
    simp only [E, ContinuousMap.coe_mk, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
    have hm' : (s : ℝ) = s' + m := by
      refine mul_left_cancel₀ (Real.two_pi_pos.ne') ?_
      linear_combination hm
    have hs := s.2
    have hs' := s'.2
    have hm1 : (-1 : ℤ) ≤ m := by exact_mod_cast (by linarith [hs.1, hs'.2] : (-1 : ℝ) ≤ m)
    have hm2 : m ≤ 1 := by exact_mod_cast (by linarith [hs.2, hs'.1] : (m : ℝ) ≤ 1)
    interval_cases m
    · have : s = 0 ∧ s' = 1 := by
        constructor <;> refine Subtype.ext ?_ <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] <;>
          push_cast at hm' <;> linarith [hs.1, hs'.2]
      rw [this.1, this.2, hend]
    · rw [show s = s' from Subtype.ext (by simpa using hm')]
    · have : s = 1 ∧ s' = 0 := by
        constructor <;> refine Subtype.ext ?_ <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] <;>
          push_cast at hm' <;> linarith [hs.2, hs'.1]
      rw [this.1, this.2, hend]
  let θ : C(Torus, ℝ) := hq.lift L hfac
  have hθ : ∀ t, Circle.exp (θ t) = d t := fun t => by
    obtain ⟨p, rfl⟩ := hsurj t
    have : θ (E p) = L p := congrArg (fun f => f p) (hq.lift_comp L hfac)
    rw [this, hL]
    rfl
  obtain ⟨Θ, hΘ⟩ := θ.exists_extension'
    (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective)
  refine ⟨⟨fun p => φ (p.1, 1) * Circle.exp (Θ p), by fun_prop⟩, fun t => ?_⟩
  show φ (t.1, 1) * Circle.exp (Θ (boundaryMap t)) = φ t
  rw [show Θ (boundaryMap t) = θ t from congr_fun hΘ t, hθ]
  simp [d, mul_comm (φ t)]

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A map to the circle of a manifold that is null-homotopic on a curve extends over the filling
along the slope of that curve. -/
theorem IsDehnFillingBy.exists_extension [T2Space N] {e : Torus → M} {p q : ℤ}
    {hpq : IsCoprime p q} {j : M → N} {h : Unit → SolidTorus → N}
    (hN : IsDehnFillingBy (fun _ : Unit => e) (fun _ => Slope.ofCoprime p q hpq) j h)
    (P : C(M, Circle))
    (hP : ((P.comp ⟨e, (hN.isEmbedding ()).continuous⟩).comp (torusCurve p q)).Nullhomotopic) :
    ∃ R : C(N, Circle), ∀ m, R (j m) = P m := by
  let e' : C(Torus, M) := ⟨e, (hN.isEmbedding ()).continuous⟩
  have hje : IsEmbedding (j ∘ e) :=
    hN.isClosedEmbedding.isEmbedding.comp (hN.isEmbedding ())
  have him : h () '' SolidTorus.boundary = Set.range (j ∘ e) := by
    rw [← hN.image_torus (), Set.range_comp]
  have hmem : ∀ t, h () (boundaryMap t) ∈ Set.range (j ∘ e) := fun t =>
    him ▸ ⟨_, Set.mem_range_self t, rfl⟩
  let ψ : C(Torus, Torus) :=
    ⟨fun t => hje.toHomeomorph.symm ⟨h () (boundaryMap t), hmem t⟩,
      hje.toHomeomorph.symm.continuous.comp
        (((hN.isClosedEmbedding_solidTorus ()).continuous.comp continuous_boundaryMap).subtype_mk
          _)⟩
  have hψ : ∀ t, j (e (ψ t)) = h () (boundaryMap t) := fun t =>
    congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply ⟨h () (boundaryMap t), hmem t⟩)
  obtain ⟨hC, hs⟩ := hN.meridian_slope ()
  obtain ⟨f, hf, hCc⟩ := (Quotient.exact hs : AreAmbientIsotopic _ (Set.range (torusCurve p q)))
  have hc : IsEmbedding (torusCurve p q) :=
    ((torusCurve p q).continuous.isClosedEmbedding (torusCurve_injective hpq)).isEmbedding
  let m : C(Circle, Torus) := ⟨fun w => (1, w), by fun_prop⟩
  have hin : ∀ w, f (ψ (m w)) ∈ Set.range (torusCurve p q) := fun w => by
    have hmem' : ψ (m w) ∈ (j ∘ e) ⁻¹' ((h () ∘ boundaryMap) '' SolidTorus.meridian) :=
      ⟨m w, rfl, (hψ _).symm⟩
    have h2 := Set.mem_image_of_mem f hmem'
    rw [hCc] at h2
    exact h2
  let φ : C(Circle, Circle) := ⟨fun w => hc.toHomeomorph.symm ⟨f (ψ (m w)), hin w⟩, by fun_prop⟩
  have hφ : ∀ w, torusCurve p q (φ w) = f (ψ (m w)) := fun w =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨f (ψ (m w)), hin w⟩)
  obtain ⟨c, hcn⟩ := hP
  have hnull : (((P.comp e').comp ψ).comp m).Nullhomotopic := by
    have hom := (hf.homotopic_comp (P.comp e')).comp
      (ContinuousMap.Homotopic.refl (ψ.comp m))
    have h2 := hcn.comp (ContinuousMap.Homotopic.refl φ)
    refine ⟨c, hom.trans ?_⟩
    rw [show ((P.comp e').comp (f : C(Torus, Torus))).comp (ψ.comp m) =
      ((P.comp e').comp (torusCurve p q)).comp φ from
        ContinuousMap.ext fun w => congrArg (P.comp e') (hφ w).symm]
    exact h2
  obtain ⟨g, hg⟩ := exists_extension_of_meridian_nullhomotopic ((P.comp e').comp ψ) hnull
  have hcov : Set.range j ∪ Set.range (h ()) = Set.univ := by
    rw [← hN.union_eq_univ]; congr 1; exact (Set.iUnion_const (ι := Unit) _).symm
  let S : C(M ⊕ SolidTorus, N) :=
    ⟨Sum.elim j (h ()), hN.isClosedEmbedding.continuous.sumElim
      (hN.isClosedEmbedding_solidTorus ()).continuous⟩
  let T : C(M ⊕ SolidTorus, Circle) :=
    ⟨Sum.elim P g, P.continuous.sumElim g.continuous⟩
  have hsurj : Function.Surjective S := fun x => by
    rcases (hcov ▸ Set.mem_univ x : x ∈ Set.range j ∪ Set.range (h ())) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]
  have hclosed : IsClosedMap S :=
    hN.isClosedEmbedding.isClosedMap.sumElim (hN.isClosedEmbedding_solidTorus ()).isClosedMap
  have hq : IsQuotientMap S := hclosed.isQuotientMap S.continuous hsurj
  have key : ∀ a b, j a = h () b → P a = g b := fun a b he => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
      (hN.inter_eq () ▸ ⟨⟨a, he⟩, Set.mem_range_self b⟩ : h () b ∈ h () '' SolidTorus.boundary)
    obtain rfl := (hN.isClosedEmbedding_solidTorus ()).injective ht
    rw [← hψ t] at he
    rw [hN.isClosedEmbedding.injective he, hg]
    rfl
  have hfac : Function.FactorsThrough T S := by
    rintro (a | a) (b | b) he
    · exact congrArg P (hN.isClosedEmbedding.injective he)
    · exact key a b he
    · exact (key b a he.symm).symm
    · exact congrArg g ((hN.isClosedEmbedding_solidTorus ()).injective he)
  exact ⟨hq.lift T hfac, fun m => congrArg (fun F => F (Sum.inl m)) (hq.lift_comp T hfac)⟩

/-- The projection of a solid torus to the circle extends over its filling along the meridian. -/
theorem exists_projection_of_meridian_filling [T2Space N] {j : SolidTorus → N}
    {h : Unit → SolidTorus → N}
    (hN : IsDehnFillingBy (fun _ : Unit => boundaryMap) (fun _ => Slope.meridian) j h) :
    ∃ R : C(N, Circle), ∀ z, R (j (core z)) = z := by
  obtain ⟨R, hR⟩ := IsDehnFillingBy.exists_extension (p := 1) (q := 0)
    (hpq := isCoprime_one_left) hN ContinuousMap.fst
    ⟨1, by
      rw [show ((ContinuousMap.fst : C(SolidTorus, Circle)).comp
        ⟨boundaryMap, (hN.isEmbedding ()).continuous⟩).comp (torusCurve 1 0) =
          ContinuousMap.const Circle 1 from ContinuousMap.ext fun z => by
            simp [torusCurve, boundaryMap]]⟩
  exact ⟨R, fun z => hR (core z)⟩

/-- No filling of the solid torus along the meridian is simply connected. -/
theorem not_simplyConnectedSpace_of_meridian_filling [T2Space N] [LocallyPathConnectedSpace N]
    (hN : IsDehnFilling (fun _ : Unit => boundaryMap) (fun _ => Slope.meridian) N) :
    ¬ SimplyConnectedSpace N := fun _ => by
  obtain ⟨j, h, hjh⟩ := hN
  obtain ⟨R, hR⟩ := exists_projection_of_meridian_filling hjh
  let x₀ := j (core 1)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts R x₀
    (Complex.arg (R x₀)) (Circle.exp_arg _)
  let l : C(Circle, ℝ) := ⟨fun z => L (j (core z)),
    L.continuous.comp (hjh.isClosedEmbedding.continuous.comp (by unfold core; fun_prop))⟩
  let e : C(ℝ, Circle) := Circle.exp
  obtain ⟨c, hc⟩ := id_nullhomotopic ℝ
  have hid : e.comp l = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
    (congr_fun hL (j (core z))).trans (hR z)
  have hn : (e.comp l).Nullhomotopic :=
    ⟨e c, ((ContinuousMap.Homotopic.refl e).comp hc).comp (ContinuousMap.Homotopic.refl l)⟩
  exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (fun z => by simp [hid]) hn)

end Canon
