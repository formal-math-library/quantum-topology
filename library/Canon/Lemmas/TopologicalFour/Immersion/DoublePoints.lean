/-
Finitely many double points of an immersion with good pairs.
-/
import Canon.Lemmas.TopologicalFour.Immersion.PerturbTransverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Double points are finite

Let `f : A → M` be a smooth map with `2 dim A ≤ dim M`, an immersion on a compact set `K` of
interior points which it sends to interior points, all pairs of points of `K` being in general
position.  Then only finitely many pairs of different points of `K` have one image.

## Main results

* `TopologicalFour.finite_setOf_double`: the finiteness.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]

omit [T2Space M] in
/-- A transverse meeting of two sheets of complementary dimension is isolated. -/
theorem exists_mem_nhds_forall_eq_of_surjective (hdim : 2 * finrank ℝ EA ≤ finrank ℝ EM)
    {f : A → M} (hf : ContMDiff IA IM ∞ f) {a b : A} (ha : IA.IsInteriorPoint a)
    (hb : IA.IsInteriorPoint b) (hfi : IM.IsInteriorPoint (f a)) (hab : f a = f b)
    (h : Surjective (Manifold.sumDeriv IA IA IM f f a b)) :
    ∃ W ∈ 𝓝 (a, b), ∀ p ∈ W, f p.1 = f p.2 → p = (a, b) := by
  let la : EuclideanSpace ℝ (Fin (finrank ℝ EA)) ≃L[ℝ] EA :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let lb : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  obtain ⟨e, hae, -, -, het, heo, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint lb hfi univ_mem
  obtain ⟨c, hac, -, hcs, hct, hco, hci, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint la ha
      (hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hae))
  obtain ⟨c', hbc, -, hc's, hc't, hc'o, hc'i, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint la hb
      (hf.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hab ▸ hae)))
  have hsm : ∀ d : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))),
      d.target = univ → d.source ⊆ f ⁻¹' e.source →
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ d.symm →
      ContDiff ℝ ∞ fun v => e (f (d.symm v)) := fun d hdt hds hdi =>
    (heo.comp_contMDiff (hf.comp hdi) fun v =>
      hds (d.map_target (hdt ▸ mem_univ v))).contDiff
  have hg := hsm c hct hcs hci
  have hg' := hsm c' hc't hc's hc'i
  set v₀ := c a
  set w₀ := c' b
  have hfd := hf.mdifferentiable (by simp)
  -- the differentials in the three charts
  have hde : MDiffAt e (f a) :=
    (heo.contMDiffAt (e.open_source.mem_nhds hae)).mdifferentiableAt (by simp)
  have hsurjD : Surjective ((fderiv ℝ (fun v => e (f (c.symm v))) v₀).coprod
      (fderiv ℝ (fun w => e (f (c'.symm w))) w₀)) := by
    have h1 : fderiv ℝ (fun v => e (f (c.symm v))) v₀ = (mfderiv IM 𝓘(ℝ, _) e (f (c.symm v₀))).comp
        ((mfderiv IA IM f (c.symm v₀)).comp
          (mfderiv 𝓘(ℝ, _) IA c.symm v₀)) := by
      rw [← mfderiv_eq_fderiv, ← mfderiv_comp v₀ (hfd _) (hci.mdifferentiable (by simp) _)]
      exact mfderiv_comp v₀ (f := f ∘ c.symm)
        (show MDiffAt e (f (c.symm v₀)) by rwa [c.left_inv hac])
        ((hfd _).comp v₀ (hci.mdifferentiable (by simp) _))
    have h2 : fderiv ℝ (fun w => e (f (c'.symm w))) w₀ =
        (mfderiv IM 𝓘(ℝ, _) e (f (c'.symm w₀))).comp ((mfderiv IA IM f (c'.symm w₀)).comp
          (mfderiv 𝓘(ℝ, _) IA c'.symm w₀)) := by
      rw [← mfderiv_eq_fderiv, ← mfderiv_comp w₀ (hfd _) (hc'i.mdifferentiable (by simp) _)]
      exact mfderiv_comp w₀ (f := f ∘ c'.symm)
        (show MDiffAt e (f (c'.symm w₀)) by rwa [c'.left_inv hbc, ← hab])
        ((hfd _).comp w₀ (hc'i.mdifferentiable (by simp) _))
    -- the differentials of the charts are onto
    have hes : Surjective (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e (f a)) :=
      surjective_of_injective_clm (E := EM) (F := EuclideanSpace ℝ (Fin (finrank ℝ EM))) (by simp)
        (injective_mfderiv_of_leftInverse (g := e.symm)
          (hei.mdifferentiable (by simp) _) hde
          (Filter.mem_of_superset (e.open_source.mem_nhds hae) fun y hy => e.left_inv hy))
    have hcs' : ∀ d : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))),
        d.target = univ → ContMDiffOn IA 𝓘(ℝ, _) ∞ d d.source →
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ d.symm →
        ∀ v, Surjective (mfderiv 𝓘(ℝ, _) IA d.symm v) := fun d hdt hdo hdi v =>
      surjective_of_injective_clm (E := EuclideanSpace ℝ (Fin (finrank ℝ EA))) (F := EA) (by simp)
        (injective_mfderiv_of_leftInverse (g := d)
          ((hdo.contMDiffAt (d.open_source.mem_nhds
            (d.map_target (hdt ▸ mem_univ v)))).mdifferentiableAt (by simp))
          (hdi.mdifferentiable (by simp) _)
          (Eventually.of_forall fun w => d.right_inv (hdt ▸ mem_univ w)))
    have hsum : Surjective (fun u : EA × EA =>
        mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e (f a)
          (Manifold.sumDeriv IA IA IM f f a b u)) := hes.comp h
    intro z
    obtain ⟨⟨u, u'⟩, hu⟩ := hsum z
    obtain ⟨x, hx⟩ := hcs' c hct hco hci v₀ u
    obtain ⟨y, hy⟩ := hcs' c' hc't hc'o hc'i w₀ u'
    refine ⟨(x, y), ?_⟩
    rw [ContinuousLinearMap.coprod_apply, h1, h2, c.left_inv hac, c'.left_inv hbc]
    refine Eq.trans ?_ hu
    refine Eq.trans ?_ (map_add (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e (f a))
      _ _).symm
    have aux : ∀ {z z' : M}, z = z' →
        (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e z : EM → _) =
          (mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e z' : EM → _) := by
      rintro z z' rfl
      rfl
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun t => mfderiv IM 𝓘(ℝ, _) e (f a) (mfderiv IA IM f a t)) hx
    · exact (congrFun (aux (z := f b) (z' := f a) hab.symm) _).trans
        (congrArg (fun t => mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) e (f a)
          (show EM from mfderiv IA IM f b t)) hy)
  set φ := fun p : EuclideanSpace ℝ (Fin (finrank ℝ EA)) × EuclideanSpace ℝ (Fin (finrank ℝ EA)) =>
    e (f (c.symm p.1)) - e (f (c'.symm p.2))
  set D := (fderiv ℝ (fun v => e (f (c.symm v))) v₀).coprod
    (-fderiv ℝ (fun w => e (f (c'.symm w))) w₀)
  have hφ : HasStrictFDerivAt φ D (v₀, w₀) := by
    have h1 := ((hg.contDiffAt (x := v₀)).hasStrictFDerivAt (by simp)).comp (v₀, w₀)
      (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (v₀, w₀)))
    have h2 := ((hg'.contDiffAt (x := w₀)).hasStrictFDerivAt (by simp)).comp (v₀, w₀)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (v₀, w₀)))
    refine (h1.sub h2).congr_fderiv ?_
    ext p <;> simp [D]
  have hDs : Surjective D := fun z => by
    obtain ⟨⟨x, y⟩, hxy⟩ := hsurjD z
    exact ⟨(x, -y), by simpa [D] using hxy⟩
  have hDi : Injective D := by
    have hle := LinearMap.finrank_range_le D.toLinearMap
    rw [LinearMap.range_eq_top.2 hDs, finrank_top] at hle
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) ?_).2 hDs
    simp only [finrank_prod, finrank_euclideanSpace_fin] at hle ⊢
    omega
  let D' := (LinearEquiv.ofBijective D.toLinearMap ⟨hDi, hDs⟩).toContinuousLinearEquiv
  have hφ' : HasStrictFDerivAt φ (D' : _ →L[ℝ] _) (v₀, w₀) :=
    hφ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  set E := hφ'.toOpenPartialHomeomorph φ
  refine ⟨(c.source ×ˢ c'.source) ∩ Prod.map c c' ⁻¹' E.source, inter_mem
    (prod_mem_nhds (c.open_source.mem_nhds hac) (c'.open_source.mem_nhds hbc))
    (((c.continuousAt hac).prodMap (c'.continuousAt hbc)).preimage_mem_nhds
      (E.open_source.mem_nhds hφ'.mem_toOpenPartialHomeomorph_source)), ?_⟩
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hp⟩ hxy
  have heq := E.injOn hp hφ'.mem_toOpenPartialHomeomorph_source (by
    show φ (c x, c' y) = φ (v₀, w₀)
    simp only [φ, v₀, w₀, c.left_inv hx, c'.left_inv hy, c.left_inv hac, c'.left_inv hbc]
    rw [hxy, hab, sub_self, sub_self])
  rw [Prod.map_apply, Prod.mk.injEq] at heq
  exact Prod.ext (c.injOn hx hac heq.1) (c'.injOn hy hbc heq.2)

/-- **Double points are finite.** -/
theorem finite_setOf_double (hdim : 2 * finrank ℝ EA ≤ finrank ℝ EM) {f : A → M}
    (hf : ContMDiff IA IM ∞ f) {K : Set A} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, IA.IsInteriorPoint x) (hKf : ∀ x ∈ K, IM.IsInteriorPoint (f x))
    (hi : ∀ x ∈ K, Injective (mfderiv IA IM f x))
    (hg : ∀ x ∈ K, ∀ y ∈ K, IsGoodPair IA IM f (x, y)) :
    {p : A × A | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite := by
  set Q := (K ×ˢ K) ∩ {p | f p.1 = f p.2} with hQ
  have hQc : IsCompact Q := (hK.prod hK).inter_right
    (isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd))
  have hloc : ∀ q ∈ Q, ∃ W ∈ 𝓝 q, ∀ p ∈ W, f p.1 = f p.2 → p.1 ≠ p.2 → p = q := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hab⟩
    rcases eq_or_ne a b with rfl | hne
    · obtain ⟨U, hU, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
        ((hf a).of_le (by simp)) (hi a ha)
      exact ⟨U ×ˢ U, prod_mem_nhds hU hU, fun p hp h hne => absurd (hinj hp.1 hp.2 h) hne⟩
    · have hs := ((hg a ha b hb).resolve_left hne).resolve_left fun h => h hab
      obtain ⟨W, hW, hWeq⟩ := exists_mem_nhds_forall_eq_of_surjective hdim hf (hKi a ha) (hKi b hb)
        (hKf a ha) hab hs
      exact ⟨W, hW, fun p hp h _ => hWeq p hp h⟩
  choose! W hW hWeq using hloc
  obtain ⟨T, hT, hcover⟩ := hQc.elim_nhds_subcover W hW
  refine T.finite_toSet.subset fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcover ⟨⟨hp.1, hp.2.1⟩, hp.2.2.2⟩)
  rw [hWeq q (hT q hq) p hpq hp.2.2.2 hp.2.2.1]
  exact hq

end TopologicalFour
