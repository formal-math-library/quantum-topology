/-
Parallel curves of an oriented surface cobound a smooth annulus.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.ParallelCopy
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Surface.SmoothPrimitiveTopology
import Canon.Lemmas.Topology.FinitePieces

/-!
# Topological and smooth annuli between curves of a surface

Two smooth simple closed curves of an oriented surface, not bounding discs, cobound a
topologically embedded annulus exactly when they cobound a smoothly embedded one.

The annulus makes the second curve freely homotopic to the first, hence to a parallel copy of the
first; so an isotopy of the surface carries the first curve and its copy to the two given curves,
and it carries the smooth annulus between the former to one between the latter.

## Main results

* `Published3.Links.ParallelCurves.coboundSmoothAnnulus_iff`
-/

open Set Function Surface
open scoped Manifold ContDiff

namespace Published3.Links.ParallelCurves

/-- Simple loops along the two edges of an embedded annulus are freely homotopic, up to the
direction of the second. -/
theorem exists_loopHomotopic {X : Type*} [TopologicalSpace X] [T2Space X] {S S' : Set X}
    (h : CoboundAnnulus S S') {γ γ' : ℝ → X} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hγS : range γ = S) (hγ' : Continuous γ')
    (hγp' : Periodic γ' 1) (hγi' : ∀ t t', γ' t = γ' t' → ∃ k : ℤ, t' = t + k)
    (hγS' : range γ' = S') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun s => γ' (ε * s) := by
  obtain ⟨g, hg, hg0, hg1⟩ := h
  let c : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hc : Continuous c := by fun_prop
  have hcp : Periodic c 1 := fun t => by
    simp only [c]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hcs : range c = univ := by
    refine eq_univ_of_forall fun z => ⟨z.1.arg / (2 * Real.pi), ?_⟩
    simp only [c]
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hci : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k := fun t t' ht =>
    ((exp_prodMap_unitInterval_eq_iff (p := (t, 0)) (q := (t', 0))).1 (Prod.ext ht rfl)).2
  have hedge : ∀ u : unitInterval, Continuous (fun t => g (c t, u)) ∧
      Periodic (fun t => g (c t, u)) 1 ∧
      (∀ t t', g (c t, u) = g (c t', u) → ∃ k : ℤ, t' = t + k) ∧
      range (fun t => g (c t, u)) = g '' {p | p.2 = u} := fun u => by
    refine ⟨hg.continuous.comp (by fun_prop), fun t => by simp only [hcp t],
      fun t t' ht => hci t t' (congrArg Prod.fst (hg.injective ht)), ?_⟩
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, v⟩, rfl, rfl⟩
      obtain ⟨t, rfl⟩ := hcs.ge (mem_univ z)
      exact ⟨t, rfl⟩
  obtain ⟨h0c, h0p, h0i, h0r⟩ := hedge 0
  obtain ⟨h1c, h1p, h1i, h1r⟩ := hedge 1
  obtain ⟨ε, hε, hH⟩ := LoopHomotopic.of_range_subset_range hγ hγp hγi h0c h0p h0i
    (hγS.trans (hg0.symm.trans h0r.symm)).subset
  obtain ⟨δ, hδ, hH'⟩ := LoopHomotopic.of_range_subset_range h1c h1p h1i hγ' hγp' hγi'
    (h1r.trans (hg1.trans hγS'.symm)).subset
  have hann : LoopHomotopic (fun t => g (c t, 0)) fun t => g (c t, 1) :=
    ⟨fun p => g (c p.2, projIcc 0 1 zero_le_one p.1),
      hg.continuous.comp ((hc.comp continuous_snd).prodMk
        (continuous_projIcc.comp continuous_fst)), fun t => by simp, fun t => by simp,
      fun u t => by simp only [hcp t]⟩
  refine ⟨δ * ε, ?_, (hH.trans (hann.comp_mul hε)).trans ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using hH'.comp_mul hε

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Pairwise disjoint smooth simple closed curves are the images of the curves of a system. -/
theorem exists_isCurveSystem {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hdisj : Pairwise (onFun Disjoint c)) :
    ∃ γ : Fin n → ℝ → F, IsCurveSystem γ ∧ ∀ i, range (γ i) = c i := by
  choose γ hsm hper hinj heq hint hrange using hc
  refine ⟨γ, ⟨hsm, hper, fun i t h0 => ?_, fun i j t t' h => ?_, hint⟩, hrange⟩
  · have h1 := hinj i t
    rw [h0] at h1
    exact one_ne_zero (α := ℝ) (h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, heq i t t' h⟩
    · have h1 : γ i t ∈ c i := hrange i ▸ mem_range_self t
      have h2 : γ i t ∈ c j := h ▸ hrange j ▸ mem_range_self t'
      exact (Set.disjoint_left.1 (hdisj hij) h1 h2).elim

/-- **Parallel curves.**  Let `S` and `S'` be smooth simple closed curves of an oriented surface
and let `S` bound no smooth disc.  They cobound a smooth annulus exactly when they cobound a
topologically embedded annulus. -/
theorem coboundSmoothAnnulus_iff (o : Manifold.Orientation (𝓡∂ 2) F) {S S' : Set F}
    (hS : IsSmoothSimpleClosedCurve S) (hS' : IsSmoothSimpleClosedCurve S')
    (hd : ¬ BoundsSmoothDisk S) : CoboundSmoothAnnulus S S' ↔ CoboundAnnulus S S' := by
  refine ⟨CoboundSmoothAnnulus.coboundAnnulus, fun h => ?_⟩
  obtain ⟨S₁, hcob, hiso, -, -⟩ := Skein.exists_parallel_copy o hS hd
  have hS₁ := hcob.isSmoothSimpleClosedCurve_right
  let c : Fin 2 → Set F := ![S, S₁]
  let c' : Fin 2 → Set F := ![S, S']
  have hpair : ∀ {A B : Set F}, Disjoint A B → Pairwise (onFun Disjoint ![A, B]) := by
    intro A B hAB i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hAB, hAB.symm, absurd rfl hij]
  have hc : ∀ i, IsSmoothSimpleClosedCurve (c i) := Fin.forall_fin_two.2 ⟨hS, hS₁⟩
  have hc' : ∀ i, IsSmoothSimpleClosedCurve (c' i) := Fin.forall_fin_two.2 ⟨hS, hS'⟩
  obtain ⟨γ, hγ, hγr⟩ := exists_isCurveSystem hc (hpair hcob.disjoint)
  obtain ⟨γ', hγ', hγr'⟩ := exists_isCurveSystem hc' (hpair h.disjoint)
  have hinj : ∀ {n : ℕ} {γ : Fin n → ℝ → F}, IsCurveSystem γ → ∀ i t t', γ i t = γ i t' →
      ∃ k : ℤ, t' = t + k := fun h i t t' e => (h.eq_imp i i t t' e).2
  have hH : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (γ i) fun s => γ' i (ε * s) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact LoopHomotopic.of_range_subset_range (hγ.contMDiff 0).continuous (hγ.periodic 0)
        (hinj hγ 0) (hγ'.contMDiff 0).continuous (hγ'.periodic 0) (hinj hγ' 0)
        ((hγr 0).trans (hγr' 0).symm).subset
    · obtain ⟨ε, hε, h1⟩ := exists_loopHomotopic hcob.coboundAnnulus.symm
        (hγ.contMDiff 1).continuous (hγ.periodic 1) (hinj hγ 1) (hγr 1)
        (hγ.contMDiff 0).continuous (hγ.periodic 0) (hinj hγ 0) (hγr 0)
      obtain ⟨δ, hδ, h2⟩ := exists_loopHomotopic h
        (hγ.contMDiff 0).continuous (hγ.periodic 0) (hinj hγ 0) (hγr 0)
        (hγ'.contMDiff 1).continuous (hγ'.periodic 1) (hinj hγ' 1) (hγr' 1)
      refine ⟨δ * ε, ?_, h1.trans ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
      · simpa only [mul_assoc] using h2.comp_mul hε
  choose ε hε hH using hH
  obtain ⟨hsys, hU⟩ := hγ'.comp_equiv_mul (Equiv.refl _) hε
  have hnull : ∀ i x, ¬ LoopHomotopic (γ i) fun _ => x := fun i x hx => by
    have hb : BoundsSmoothDisk (c i) := hγr i ▸ (hγ.boundsSmoothDisk_range_iff o i).2 ⟨x, hx⟩
    fin_cases i
    exacts [hd hb, hd (hiso.symm.boundsSmoothDisk hb)]
  obtain ⟨φ, hφ⟩ :=
    (hγ.smoothIsotopic_of_forall_not_loopHomotopic o hsys hnull hH).2.exists_diffeomorph
  rw [hU, image_iUnion] at hφ
  simp only [hγr, hγr'] at hφ
  have hφc : ∀ i, IsSmoothSimpleClosedCurve (φ '' c i) := fun i => (hc i).image φ
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv (fun i => (hφc i).isConnected)
    (fun i => (hφc i).isCompact.isClosed)
    (fun i j hij => (disjoint_image_iff φ.injective).2 (hpair hcob.disjoint hij))
    (fun i => (hc' i).isConnected) (fun i => (hc' i).isCompact.isClosed) (hpair h.disjoint) hφ
  have himage : CoboundSmoothAnnulus (c' (e 0)) (c' (e 1)) := by
    rw [← he, ← he]
    exact hcob.image φ
  have hne : e 0 ≠ e 1 := e.injective.ne (by simp)
  generalize e 0 = i, e 1 = j at himage hne
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hne, himage, himage.symm, absurd rfl hne]

end Published3.Links.ParallelCurves
