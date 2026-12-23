import Canon.Other.Proofs.Lemmas.Analysis.InvolutionFixedPoint
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicJacobian
import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts to the plane of maps of the torus isotopic to the identity

Such a map lifts to the sum of the identity and a doubly periodic displacement. The degree of a
periodic map being zero, an involution of the torus isotopic to the identity with finitely many
fixed points has none.
-/

noncomputable section

open Filter Set Real
open scoped Manifold ContDiff Topology

namespace Canon.TorusExamples

/-- The universal covering of the torus. -/
def expPair (z : ℝ × ℝ) : Circle × Circle := (Circle.exp z.1, Circle.exp z.2)

theorem expPair_add (z w : ℝ × ℝ) : expPair (z + w) = expPair z * expPair w := by
  simp [expPair, Circle.exp_add]

theorem contMDiff_expPair :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ expPair :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

theorem continuous_expPair : Continuous expPair := contMDiff_expPair.continuous

theorem expPair_add_period (z : ℝ × ℝ) :
    expPair (z + (2 * π, 0)) = expPair z ∧ expPair (z + (0, 2 * π)) = expPair z := by
  constructor <;> rw [expPair_add] <;> simp [expPair]

/-- Two continuous lifts to the plane of the same map are equal if they agree somewhere. -/
theorem eq_of_expPair_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, expPair (f x) = expPair (g x)) (x₀ : X)
    (h₀ : f x₀ = g x₀) : f = g := by
  funext x
  exact Prod.ext
    (congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hf.fst hg.fst
      (funext fun y => congrArg Prod.fst (h y)) x₀ (congrArg Prod.fst h₀)) x)
    (congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hf.snd hg.snd
      (funext fun y => congrArg Prod.snd (h y)) x₀ (congrArg Prod.snd h₀)) x)

/-- Near a point the covering is injective. -/
theorem eventually_expPair_eq_imp (z : ℝ × ℝ) :
    ∀ᶠ x in 𝓝 z, expPair x = expPair z → x = z := by
  have h : ∀ a : ℝ, ∀ᶠ x in 𝓝 a, Circle.exp x = Circle.exp a → x = a := fun a => by
    obtain ⟨U, hU, ha, hinj⟩ :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective a
    filter_upwards [hU.mem_nhds ha] with x hx he
    exact hinj hx ha he
  filter_upwards [((continuous_fst.tendsto z).eventually (h z.1)),
    ((continuous_snd.tendsto z).eventually (h z.2))] with x h₁ h₂ he
  exact Prod.ext (h₁ (congrArg Prod.fst he)) (h₂ (congrArg Prod.snd he))

/-- A displacement in the circle deformed to zero has a periodic lift, smooth if it is. -/
theorem exists_periodic_displacement {u : ℝ × (ℝ × ℝ) → Circle} (hu : Continuous u)
    (h0 : ∀ z, u (0, z) = 1)
    (hp : ∀ t z, u (t, z + (2 * π, 0)) = u (t, z) ∧ u (t, z + (0, 2 * π)) = u (t, z))
    (hs : ContDiff ℝ ∞ fun z => (u (1, z) : ℂ)) :
    ∃ L : ℝ × ℝ → ℝ, ContDiff ℝ ∞ L ∧
      (∀ z, L (z + (2 * π, 0)) = L z ∧ L (z + (0, 2 * π)) = L z) ∧
      ∀ z, Circle.exp (L z) = u (1, z) := by
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨u, hu⟩ : C(ℝ × (ℝ × ℝ), Circle)) (0, 0) (e₀ := (0 : ℝ)) (by simpa using (h0 0).symm)
  have hΛ : ∀ q, Circle.exp (Λ q) = u q := congr_fun hΛ
  have h0' : ∀ z, Λ (0, z) = 0 := congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun z => Λ (0, z)) (g₂ := fun _ => (0 : ℝ)) (by fun_prop) (by fun_prop)
    (funext fun z => by simp [hΛ, h0]) 0 hΛ0)
  have key : ∀ v : ℝ × ℝ, (∀ t z, u (t, z + v) = u (t, z)) → ∀ z, Λ (1, z + v) = Λ (1, z) :=
    fun v hv z => congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun q : ℝ × (ℝ × ℝ) => Λ (q.1, q.2 + v)) (g₂ := fun q => Λ q) (by fun_prop)
      (by fun_prop) (funext fun q => by simp [hΛ, hv]) (0, 0) (by simp [h0'])) (1, z)
  refine ⟨fun z => Λ (1, z), ?_, fun z => ⟨key _ (fun t z => (hp t z).1) z,
    key _ (fun t z => (hp t z).2) z⟩, fun z => hΛ _⟩
  have hL := contDiff_of_exp_eq (L := fun z => (Λ (1, z) : ℂ) * Complex.I)
    (f := fun z => (u (1, z) : ℂ)) (by fun_prop) hs fun z => by rw [← hΛ, Circle.coe_exp]
  simpa [Function.comp_def] using Complex.imCLM.contDiff.comp hL

theorem contDiff_coe_circle {f : ℝ × ℝ → Circle} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ f) :
    ContDiff ℝ ∞ fun z => (f z : ℂ) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hf)

/-- A diffeomorphism of the torus isotopic to the identity moves the points of the covering plane
by a doubly periodic displacement. -/
theorem exists_periodic_lift {φ : Circle × Circle → Circle × Circle}
    (hφ : IsSmoothlyIsotopicToId ((𝓡 1).prod (𝓡 1)) ∅ φ) :
    ∃ p : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ p ∧
      (∀ z, p (z + (2 * π, 0)) = p z ∧ p (z + (0, 2 * π)) = p z) ∧
      ∀ z, expPair (z + p z) = φ (expPair z) := by
  obtain ⟨F, -, hF, -, -, -, -, hF0, hF1⟩ := hφ
  set d : ℝ × (ℝ × ℝ) → Circle × Circle := fun q => (expPair q.2)⁻¹ * F (q.1, expPair q.2)
  have hd : Continuous d := (continuous_expPair.comp continuous_snd).inv.mul
    (hF.continuous.comp (continuous_fst.prodMk (continuous_expPair.comp continuous_snd)))
  have hp : ∀ t z, d (t, z + (2 * π, 0)) = d (t, z) ∧ d (t, z + (0, 2 * π)) = d (t, z) :=
    fun t z => by simp [d, expPair_add_period]
  have h0 : ∀ z, d (0, z) = 1 := fun z => by simp [d, hF0]
  have hd1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun z => d (1, z) :=
    contMDiff_expPair.inv.mul
      (hF.comp (contMDiff_const.prodMk contMDiff_expPair))
  obtain ⟨L₁, hL₁, pL₁, eL₁⟩ := exists_periodic_displacement (u := fun q => (d q).1) hd.fst
    (fun z => by simp [h0]) (fun t z => by simp [hp]) (contDiff_coe_circle hd1.fst)
  obtain ⟨L₂, hL₂, pL₂, eL₂⟩ := exists_periodic_displacement (u := fun q => (d q).2) hd.snd
    (fun z => by simp [h0]) (fun t z => by simp [hp]) (contDiff_coe_circle hd1.snd)
  refine ⟨fun z => (L₁ z, L₂ z), hL₁.prodMk hL₂, fun z => by simp [pL₁, pL₂], fun z => ?_⟩
  have he : expPair (L₁ z, L₂ z) = d (1, z) := Prod.ext (eL₁ z) (eL₂ z)
  rw [expPair_add, he, ← hF1 (expPair z)]
  simp [d]

/-- An involution of the torus isotopic to the identity with finitely many fixed points has
none. -/
theorem fixedPoints_eq_empty_of_isotopic_involution {φ : Circle × Circle → Circle × Circle}
    (hinv : Function.Involutive φ) (hfin : (Function.fixedPoints φ).Finite)
    (hφ : IsSmoothlyIsotopicToId ((𝓡 1).prod (𝓡 1)) ∅ φ) : Function.fixedPoints φ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
  obtain ⟨a, ha⟩ := Circle.exp_surjective y.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective y.2
  obtain ⟨p, hp, hper, hlift⟩ := exists_periodic_lift hφ
  -- the lift fixing a point over `y`
  set c := p (a, b)
  have hc : expPair c = 1 := by
    have h := hlift (a, b)
    rw [expPair_add, show expPair (a, b) = y from Prod.ext ha hb, hy] at h
    exact mul_left_cancel (h.trans (mul_one y).symm)
  set q : ℝ × ℝ → ℝ × ℝ := fun z => p z - c with hq
  set f : ℝ × ℝ → ℝ × ℝ := fun z => z + q z with hf
  have hq' : ContDiff ℝ ∞ q := hp.sub contDiff_const
  have hf' : ContDiff ℝ ∞ f := contDiff_id.add hq'
  have hlift' : ∀ z, expPair (f z) = φ (expPair z) := fun z => by
    rw [← hlift z, ← mul_one (expPair (f z)), ← hc, ← expPair_add]
    congr 1
    simp only [hf, hq]
    abel
  have h0 : f (a, b) = (a, b) := by simp [hf, hq, c]
  have hff : Function.Involutive f := congr_fun (eq_of_expPair_eq (f := f ∘ f) (g := id)
    (hf'.continuous.comp hf'.continuous) continuous_id
    (fun z => by simp [hlift', hinv (expPair z)]) (a, b) (by simp [h0]))
  refine ne_zero_of_periodic_of_det_pos (hq'.of_le (by exact WithTop.coe_le_coe.2 le_top))
    two_pi_pos (fun z => by simp [hq, hper]) (fun z => by simp [hq, hper]) (fun z hz => ?_) (a, b)
    (by simp [hq, c])
  have hfz : f z = z := by simp [hf, hz]
  have hnear : ∀ᶠ x in 𝓝 z, f x = x → x = z := by
    have hU := (continuous_expPair.tendsto z).eventually
      (((hfin.subset (sdiff_subset (t := {expPair z}))).isClosed.isOpen_compl).mem_nhds
        (by simp))
    filter_upwards [hU, eventually_expPair_eq_imp z] with x hx hinj hfx
    refine hinj (not_not.1 fun hne => hx ⟨?_, hne⟩)
    show φ (expPair x) = expPair x
    rw [← hlift', hfx]
  have hd : fderiv ℝ q z = -(2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have h := fderiv_eq_neg_id_of_involutive (hf'.of_le (by simp)).contDiffAt
      (Eventually.of_forall hff) hfz hnear
    rw [hf, show (fun z => z + q z) = id + q from rfl,
      fderiv_add differentiableAt_id (hq'.differentiable (by simp) z), fderiv_id] at h
    rw [eq_sub_of_add_eq' h]
    module
  simp [det_prod_eq, hd]

end Canon.TorusExamples

end
