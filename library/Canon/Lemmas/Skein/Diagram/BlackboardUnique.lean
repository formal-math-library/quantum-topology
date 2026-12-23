/-
Framed links of link diagrams without crossings.
-/
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Export.Skein.StateSumValue
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Skein.MarkedReidemeister.EasyDirection

/-!
# The blackboard framing of diagrams without crossings

A link diagram without crossings on a surface is the union of disjoint smooth circles, so it is
the set of curves of a marked diagram without vertices.  Two such marked diagrams whose curves
are carried onto each other by an isotopy of the surface differ, after that isotopy, by a
renumbering and changes of parameter, and all their Tait numbers vanish; so their framed links in
an oriented `I`-bundle are ambient isotopic.

## Main results

* `Diagram.MarkedDiagram.exists_vertexFree`: the marked diagram of a diagram without crossings.
* `Diagram.MarkedDiagram.ambientIsotopic_of_image_eq`: the uniqueness of the framed link.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- A marked diagram is vertex free when points of the circles with one image are equal. -/
def IsVertexFree (D : MarkedDiagram J F n) : Prop :=
  ∀ i j s t, D i s = D j t → SameParam i j s t

/-- A vertex-free marked diagram has no marks. -/
theorem IsVertexFree.not_isAhead {D : MarkedDiagram J F n} (h : D.IsVertexFree) (i : Fin n)
    (s : ℝ) : ¬ D.IsAhead i s := by
  intro ha
  obtain ⟨j, t, he, hne⟩ := D.isAhead_crossing ha
  exact hne (h i j s t he)

/-- The Tait numbers of a vertex-free marked diagram vanish. -/
theorem IsVertexFree.tait_eq_zero {D : MarkedDiagram J F n} (h : D.IsVertexFree) (i : Fin n) :
    D.tait i = 0 := by
  have h0 : ∀ x, D.selfSign i x = 0 := fun x => by
    rw [selfSign, if_neg, if_neg]
    · rintro ⟨s, t, hs, ht, hne⟩
      exact hne (h i i s t (hs.trans ht.symm))
    · rintro ⟨s, t, hs, ht, hne, -⟩
      exact hne (h i i s t (hs.trans ht.symm))
  simp [tait, h0]

/-- The curves of a vertex-free marked diagram, run once on each interval of length `1`, form a
core system of the surface. -/
theorem IsVertexFree.isCoreSystem [IsManifold J ∞ F] {D : MarkedDiagram J F n}
    (h : D.IsVertexFree) :
    IsCoreSystem J fun i t => D i (2 * Real.pi * t) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlin : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  refine ⟨fun i => (D.contMDiff i).comp hlin.contMDiff, fun i s => ?_, fun i s => ?_,
    fun i j s s' he => ?_, fun i s => D.interior' i _⟩
  · show D i (2 * Real.pi * (s + 1)) = D i (2 * Real.pi * s)
    rw [mul_add, mul_one]
    exact D.periodic i _
  · refine Manifold.clm_real_injective_of_ne_zero (E := E') fun h0 => ?_
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) J (D i ∘ fun t : ℝ => 2 * Real.pi * t) s =
        (mfderiv 𝓘(ℝ, ℝ) J (D i) (2 * Real.pi * s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) s) :=
      mfderiv_comp s ((D.contMDiff i).mdifferentiableAt (by simp))
        hd.differentiableAt.mdifferentiableAt
    refine D.mfderiv_ne_zero' i (2 * Real.pi * s) (ContinuousLinearMap.ext_ring ?_)
    have h1 := DFunLike.congr_fun (hcomp.symm.trans h0) ((2 * Real.pi)⁻¹ : ℝ)
    have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) s ((2 * Real.pi)⁻¹ : ℝ) =
        (1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) s ((2 * Real.pi)⁻¹ : ℝ) = 1
      exact ((fderiv_eq_smul_deriv _).trans (by rw [hd.deriv, smul_eq_mul, inv_mul_cancel₀ hpi]))
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) J (D i) (2 * Real.pi * s)) e2).symm.trans h1
  · obtain ⟨hij, k, hk⟩ := h i j _ _ he
    refine ⟨hij, -k, ?_⟩
    have h1 : 2 * Real.pi * s' = 2 * Real.pi * (s + ((-k : ℤ) : ℝ)) := by
      push_cast
      linarith
    exact mul_left_cancel₀ hpi h1

end General

section Reparam

/-- A smooth lift between two periodic parametrisations of one circle with nowhere vanishing
derivative is, in the parameter of period `2π` and up to the direction, a change of parameter of
the circle. -/
theorem exists_isCircleReparam_flip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ s, deriv θ s ≠ 0) (hper : ∀ s, ∃ k : ℤ, θ (s + 1) = θ s + k)
    (hinj : ∀ s s', (∃ k : ℤ, θ s' = θ s + k) → ∃ k : ℤ, s' = s + k) :
    ∃ (ε : Bool) (φ : ℝ → ℝ), IsCircleReparam φ ∧
      ∀ t, φ t = 2 * Real.pi * θ (PlaneDiagram.flipParam ε t / (2 * Real.pi)) := by
  -- a direction in which the lift increases
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, ∀ s, 0 < (bif ε then (-1 : ℝ) else 1) * deriv θ s := by
    have hc : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
    rcases lt_or_gt_of_ne (hd 0) with h | h
    · refine ⟨true, fun s => ?_⟩
      rcases lt_or_gt_of_ne (hd s) with hs | hs
      · simpa using neg_pos.2 hs
      · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc (c := (0 : ℝ))
          ⟨0, h.le⟩ ⟨s, hs.le⟩
        exact absurd hu (hd u)
    · refine ⟨false, fun s => ?_⟩
      rcases lt_or_gt_of_ne (hd s) with hs | hs
      · obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hc (c := (0 : ℝ))
          ⟨s, hs.le⟩ ⟨0, h.le⟩
        exact absurd hu (hd u)
      · simpa using hs
  set σ : ℝ := bif ε then (-1 : ℝ) else 1 with hσ
  have hσ2 : σ = 1 ∨ σ = -1 := by cases ε <;> simp [hσ]
  have hflip : ∀ t, PlaneDiagram.flipParam ε t = σ * t := fun t => by
    cases ε <;> simp [hσ, PlaneDiagram.flipParam]
  set ψ : ℝ → ℝ := fun s => θ (σ * s) with hψ
  have hψd : ∀ s, HasDerivAt ψ (deriv θ (σ * s) * σ) s := fun s => by
    have h : HasDerivAt (fun u : ℝ => σ * u) σ s := by
      simpa using (hasDerivAt_id s).const_mul σ
    exact HasDerivAt.comp s (hθ.differentiable (by simp) (σ * s)).hasDerivAt h
  have hψpos : ∀ s, 0 < deriv θ (σ * s) * σ := fun s => mul_comm σ _ ▸ hε _
  have hmono : StrictMono ψ := strictMono_of_deriv_pos fun s => by
    rw [(hψd s).deriv]
    exact hψpos s
  have hψc : Continuous ψ := hθ.continuous.comp (continuous_const.mul continuous_id)
  have hψinj : ∀ s s', (∃ k : ℤ, ψ s' = ψ s + k) → ∃ k : ℤ, s' = s + k := fun s s' h => by
    obtain ⟨k, hk⟩ := hinj _ _ h
    rcases hσ2 with h1 | h1
    · exact ⟨k, by rw [h1, one_mul, one_mul] at hk; exact hk⟩
    · exact ⟨-k, by rw [h1] at hk; push_cast; linarith⟩
  have hψper : ∀ s, ∃ k : ℤ, ψ (s + 1) = ψ s + k := fun s => by
    rcases hσ2 with h1 | h1
    · obtain ⟨k, hk⟩ := hper s
      exact ⟨k, by simp only [hψ, h1, one_mul]; exact hk⟩
    · obtain ⟨k, hk⟩ := hper (-s - 1)
      refine ⟨-k, ?_⟩
      simp only [hψ, h1]
      rw [show (-1 : ℝ) * (s + 1) = -s - 1 by ring, show (-1 : ℝ) * s = -s - 1 + 1 by ring, hk]
      push_cast
      ring
  -- one turn of the parameter is one turn of the circle
  have hone : ∀ s, ψ (s + 1) = ψ s + 1 := fun s => by
    obtain ⟨k, hk⟩ := hψper s
    have hlt : ψ s < ψ (s + 1) := hmono (lt_add_one s)
    have hk1 : (1 : ℤ) ≤ k := by
      by_contra hneg
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (Int.not_lt.1 (fun h => hneg h))
      linarith
    rcases eq_or_lt_of_le hk1 with h1 | h1
    · rw [hk, ← h1]
      simp
    · exfalso
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast h1
      obtain ⟨u, hu, hueq⟩ := intermediate_value_Ioo (lt_add_one s).le hψc.continuousOn
        (show ψ s + 1 ∈ Ioo (ψ s) (ψ (s + 1)) from ⟨by linarith, by linarith⟩)
      obtain ⟨m, hm⟩ := hψinj s u ⟨1, by rw [hueq]; simp⟩
      have h3 : (0 : ℤ) < m := by
        by_contra h
        have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
        linarith [hu.1]
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h3
      linarith [hu.2]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd' : ∀ t, HasDerivAt (fun t => 2 * Real.pi * ψ (t / (2 * Real.pi)))
      (deriv θ (σ * (t / (2 * Real.pi))) * σ) t := fun t => by
    have h := ((hψd (t / (2 * Real.pi))).comp t
      ((hasDerivAt_id t).div_const (2 * Real.pi))).const_mul (2 * Real.pi)
    refine HasDerivAt.congr_deriv h ?_
    field_simp
  refine ⟨ε, fun t => 2 * Real.pi * ψ (t / (2 * Real.pi)), ⟨?_, fun t => ?_, fun t => ?_⟩,
    fun t => ?_⟩
  · exact contDiff_const.mul
      ((hθ.comp (contDiff_const.mul contDiff_id)).comp (contDiff_id.div_const _))
  · show 2 * Real.pi * ψ ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [add_div, div_self hpi, hone]
    ring
  · rw [(hd' t).deriv]
    exact hψpos _
  · rw [hflip, mul_div_assoc]

end Reparam

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a link diagram without crossings on a surface without marked points are those
of a marked diagram without vertices. -/
theorem exists_vertexFree {D : SurfaceDiagram (∅ : Set F)} (hD : D.crossings = ∅) :
    ∃ (n : ℕ) (P : MarkedDiagram (𝓡∂ 2) F n), P.IsVertexFree ∧
      D.carrier = ⋃ k, range (P k) := by
  classical
  have hfin := SurfaceDiagram.finite_components D.isCompact_carrier
    (SurfaceDiagram.exists_isCrossingAt_of_local_model D)
  set f := hfin.toFinset.equivFin
  have hmem : ∀ i, ∃ q ∈ D.carrier, (f.symm i : Set F) = connectedComponentIn D.carrier q :=
    fun i => hfin.mem_toFinset.1 (f.symm i).2
  choose q hq hqc using hmem
  choose γ hsm hper himm hinj hint hrange using
    fun i => Export.isSmoothSimpleClosedCurve_connectedComponentIn hD (hq i)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hkey : ∀ i j s t, γ i (s / (2 * Real.pi)) = γ j (t / (2 * Real.pi)) →
      SameParam i j s t := by
    intro i j s t h
    have h1 : γ i (s / (2 * Real.pi)) ∈ connectedComponentIn D.carrier (q i) :=
      hrange i ▸ mem_range_self _
    have h2 : γ i (s / (2 * Real.pi)) ∈ connectedComponentIn D.carrier (q j) :=
      hrange j ▸ ⟨_, h.symm⟩
    obtain rfl : i = j := f.symm.injective (Subtype.ext (by
      rw [hqc, hqc, connectedComponentIn_eq h1, connectedComponentIn_eq h2]))
    exact ⟨rfl, Surface.exists_sub_eq_of_comp_div_two_pi (hinj i) h⟩
  let P : MarkedDiagram (𝓡∂ 2) F _ :=
    { toFun := fun i t => γ i (t / (2 * Real.pi))
      finrank_eq_two' := by simp
      contMDiff' := fun i => (hsm i).comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
      periodic' := fun i => Surface.periodic_comp_div_two_pi (hper i)
      interior' := fun i t => hint i _
      mfderiv_ne_zero' := fun i t => Surface.mfderiv_comp_div_two_pi_ne_zero (hsm i) (himm i) t
      transversal' := fun i j s t h hne => absurd (hkey i j s t h) hne
      no_triple' := fun i j k s t u h _ => Or.inl (hkey i j s t h)
      IsAhead := fun _ _ => False
      isAhead_periodic' := fun _ _ => Iff.rfl
      isAhead_crossing' := fun _ _ h => h.elim }
  refine ⟨_, P, hkey, ?_⟩
  have hr : ∀ i, range (P i) = connectedComponentIn D.carrier (q i) := fun i => by
    rw [← hrange i, ← Surface.range_comp_div_two_pi (γ i)]
  refine Set.Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
  · have hxS : connectedComponentIn D.carrier x ∈ hfin.toFinset :=
      hfin.mem_toFinset.2 ⟨x, hx, rfl⟩
    refine mem_iUnion.2 ⟨f ⟨_, hxS⟩, ?_⟩
    rw [hr, ← hqc, Equiv.symm_apply_apply]
    exact mem_connectedComponentIn hx
  · rw [hr]
    exact connectedComponentIn_subset _ _

/-- **Uniqueness of the framed link of a diagram without vertices.**  If an isotopy of the
surface carries the union of the curves of one vertex-free marked diagram onto that of another,
their framed links in an oriented `I`-bundle over the surface are ambient isotopic. -/
theorem ambientIsotopic_of_image_eq (hE : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {p : M → F} {s₀ : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s₀) {n n' : ℕ}
    {P : MarkedDiagram (𝓡∂ 2) F n} {P' : MarkedDiagram (𝓡∂ 2) F n'} (hP : P.IsVertexFree)
    (hP' : P'.IsVertexFree) {L L' : Set M} (h : P.IsRealization o p L)
    (h' : P'.IsRealization o p L')
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (hΦ0 : ∀ x, Φ (0, x) = (0, x))
    (himage : (fun x => (Φ (1, x)).2) '' (⋃ k, range (P k)) = ⋃ k, range (P' k)) :
    AmbientIsotopic I L L' := by
  set ψ : ℝ → F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F := fun t => SurfaceDiagram.timeDiffeo Φ hΦ t with hψ
  set c : Fin n → ℝ → F := fun i t => ψ 1 (P i (2 * Real.pi * t)) with hc
  have hc' := hP'.isCoreSystem
  have hPc := hP.isCoreSystem
  have hcs : IsCoreSystem (𝓡∂ 2) c := by
    refine ⟨fun i => (ψ 1).contMDiff.comp (hPc.1 i), fun i s => congrArg (ψ 1) (hPc.2.1 i s),
      fun i s => ?_, fun i j s s' he => hPc.2.2.2.1 i j s s' ((ψ 1).injective he),
      fun i s => ?_⟩
    · have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (ψ 1 ∘ fun t => P i (2 * Real.pi * t)) s =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ 1) (P i (2 * Real.pi * s))).comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => P i (2 * Real.pi * t)) s) :=
        mfderiv_comp s ((ψ 1).mdifferentiable (by simp) _)
          ((hPc.1 i).mdifferentiableAt (by simp))
      show Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (ψ 1 ∘ fun t => P i (2 * Real.pi * t)) s)
      rw [hcomp]
      exact ((ψ 1).mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hPc.2.2.1 i s)
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hPc.2.2.2.2 i s)
        ((SurfaceDiagram.isBoundaryPoint_homeomorph_iff (ψ 1).toHomeomorph _).1 hb)
  have hrange : ∀ {m : ℕ} (Q : MarkedDiagram (𝓡∂ 2) F m),
      (⋃ k, range fun t => Q k (2 * Real.pi * t)) = ⋃ k, range (Q k) := fun Q =>
    iUnion_congr fun k => (mul_left_surjective₀ (by positivity)).range_comp (Q k)
  have hun : (⋃ i, range (c i)) = ⋃ j, range fun t => P' j (2 * Real.pi * t) := by
    rw [hrange P', ← himage, ← hrange P, image_iUnion]
    exact iUnion_congr fun i => range_comp (fun x => (Φ (1, x)).2) _
  obtain ⟨τ, θ, hθ, hθd, hθeq, -⟩ := hcs.exists_reparam hc' hun
  have hθper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (hcs.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1))
      ((hθeq j s).symm.trans ((hc'.2.1 j s).symm.trans (hθeq j (s + 1))))).2
  have hθinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ?_).2
    have hp : Function.Periodic (c (τ j)) 1 := hcs.2.1 (τ j)
    refine (hθeq j s).trans (Eq.trans ?_ (hθeq j s').symm)
    rw [hk]
    simpa using ((hp.int_mul k) (θ j s)).symm
  choose ε φ hφ hφeq using fun i => exists_isCircleReparam_flip (hθ (τ.symm i))
    (hθd (τ.symm i)) (hθper _) (hθinj _)
  have hiso : P.IsotopicVia τ.symm P' := by
    refine ⟨ε, φ, hφ, ⟨inferInstance, inferInstance, ψ, ?_, ?_, ?_⟩, fun i t => ?_⟩
    · exact contMDiff_snd.comp Φ.contMDiff
    · exact Diffeomorph.ext fun x => congrArg Prod.snd (hΦ0 x)
    · funext x
      have hcθ := hθeq (τ.symm x.1) (PlaneDiagram.flipParam (ε x.1) x.2 / (2 * Real.pi))
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Equiv.apply_symm_apply]
        at hcθ
      show ψ 1 (P x.1 (φ x.1 x.2)) = P' (τ.symm x.1) (PlaneDiagram.flipParam (ε x.1) x.2)
      rw [hcθ, hφeq]
    · refine iff_of_false ?_ (hP.not_isAhead _ _)
      rintro ⟨⟨j, u, he, hne⟩, -⟩
      obtain ⟨hij, hk⟩ := hP' _ _ _ _ he
      exact hne ⟨τ.symm.injective hij, hk⟩
  refine ambientIsotopic_of_moveEquivalentVia hE (by simp) o hps h h'
    (MoveEquivalentVia.refl.isotopy hiso) fun i => ?_
  rw [hP.tait_eq_zero, hP'.tait_eq_zero]

end Surface

end Diagram.MarkedDiagram
