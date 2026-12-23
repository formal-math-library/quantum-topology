/-
Surgery along framed solid tori, restricted to open subsets.
-/
import Canon.Clasper.FramedSurgery
import Canon.Knot.Complement
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.RestrictOpens

/-!
# Surgery on open submanifolds

A surgery along framed solid tori that lie in an open subset of the manifold is a surgery on this
subset.  So surgery on a clasper in the complement of a knot turns the complement of the knot into
the complement of the knot after the surgery.

## Main results

* `StatementNotions.NullType.isFramedSurgery_restrictOpens`: the restricted surgery.
* `StatementNotions.NullType.isFramedSurgery_complement`: surgery on the complement of a knot.
-/

open Set TopologicalSpace Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.NullType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {ι : Type*} {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}
  (U : Opens M) [Nonempty U] (U' : Opens M') [Nonempty U']

/-- **Restriction of a surgery to open subsets.**  Let `f` and the solid tori `ν x` present
`(M', o')` as the result of the surgery along the solid tori `κ x` of `(M, o)`, let `U` be an open
subset of `M` that contains the solid tori `κ x`, and `U'` one of `M'` that contains the solid tori
`ν x` and exactly the images of the points of `U`.  Then `U'` is the result of the surgery on `U`
along the same solid tori. -/
theorem isFramedSurgery_restrictOpens (h : IsFramedSurgery o κ o' f ν)
    (hc : IsClosed (GraphClasper.tubeCores κ))
    (hκU : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1, κ x q ∈ U)
    (hfU : ∀ p ∉ GraphClasper.tubeCores κ, f p ∈ U' ↔ p ∈ U)
    (hνU : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q ∈ U') :
    IsFramedSurgery (o.restrictOpens U) (fun x => opensLift U (κ x)) (o'.restrictOpens U')
      (opensLift U' (f ∘ Subtype.val)) (fun x => opensLift U' (ν x)) := by
  obtain ⟨⟨hfin, hκs, hκo, hκinj⟩, hsm, hfinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hsub : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ⊆ univ ×ˢ Metric.closedBall (0 : ℂ) 1 :=
    prod_mono le_rfl Metric.ball_subset_closedBall
  have hκ0 : ∀ x t, κ x (t, 0) ∈ U := fun x t => hκU x _ ⟨mem_univ _, by simp⟩
  refine ⟨⟨hfin, fun x => contMDiffOn_opensLift (hκs x) (hκU x),
    fun x q hq => preservesAt_opensLift hball hq ((hκs x).mono hsub)
      (fun p hp => hκU x p (hsub hp)) (hκo x q hq), fun x x' q hq q' hq' => ?_⟩, ?_⟩
  · rw [← hκinj x x' q hq q' hq', opensLift_eq_iff (hκU x q hq), coe_opensLift (hκU x' q' hq')]
  rw [IsTubeRegluing, tubeCores_opensLift hκ0]
  set C : Set M := GraphClasper.tubeCores κ with hC
  have hfU' : ∀ p : U, (p : M) ∉ C → f p ∈ U' := fun p hp => (hfU p hp).2 p.2
  have hval : ∀ p : U, (p : M) ∉ C → (opensLift U' (f ∘ Subtype.val) p : M') = f p :=
    fun p hp => coe_opensLift (g := f ∘ Subtype.val) (hfU' p hp)
  have hopen : IsOpen ((Subtype.val : U → M) ⁻¹' C)ᶜ :=
    (hc.preimage continuous_subtype_val).isOpen_compl
  have hfval : ContMDiffOn I I' ∞ (f ∘ (Subtype.val : U → M)) ((Subtype.val : U → M) ⁻¹' C)ᶜ :=
    fun p hp => (hsm p hp).comp p (contMDiff_subtype_val p).contMDiffWithinAt fun q hq => hq
  refine ⟨contMDiffOn_opensLift hfval fun p hp => hfU' p hp, fun p hp q hq e => ?_,
    fun p hp => ?_, fun x => contMDiffOn_opensLift (hνs x) (hνU x),
    fun x q hq => preservesAt_opensLift hball hq (hνs x) (hνU x) (hνo x q hq),
    fun x x' q hq q' hq' => ?_, ?_, ?_, fun x t φ r hr => ?_⟩
  · exact Subtype.ext (hfinj hp hq (by rw [← hval p hp, ← hval q hq, e]))
  · refine preservesAt_opensLift hopen hp hfval (fun q hq => hfU' q hq) ?_
    exact Manifold.Orientation.PreservesAt.comp (hfor p hp) (o.restrictOpens_preserves U p)
      (((hsm.contMDiffAt (hc.isOpen_compl.mem_nhds hp))).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · rw [← hνinj x x' q hq q' hq', opensLift_eq_iff (hνU x q hq), coe_opensLift (hνU x' q' hq')]
  · rintro x s ⟨z, hz, e⟩
    refine hcore x s ⟨z, hz, ?_⟩
    rw [← hval z hz, ← coe_opensLift (hνU x (s, 0) ⟨mem_univ _, by simp⟩)]
    exact congrArg Subtype.val e
  · refine eq_univ_of_forall fun y => ?_
    have hy : (y : M') ∈ f '' Cᶜ ∪ ⋃ x, ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
      rw [hcov]
      exact mem_univ _
    rcases hy with ⟨p, hp, e⟩ | hy
    · have hpU : p ∈ U := (hfU p hp).1 (e ▸ y.2)
      exact Or.inl ⟨⟨p, hpU⟩, hp, Subtype.ext ((hval ⟨p, hpU⟩ hp).trans e)⟩
    · obtain ⟨x, q, hq, e⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨x, q, hq, Subtype.ext ((coe_opensLift (hνU x q hq)).trans e)⟩)
  · have hn : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := fun θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hκq := hκU x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      (hsub ⟨mem_univ _, mem_ball_zero_iff.2 (hn φ)⟩)
    have hνq : ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∈ U' :=
      hνU x _ ⟨mem_univ _, mem_ball_zero_iff.2 (hn t)⟩
    apply Subtype.ext
    rw [coe_opensLift hνq, ← hglue x t φ r hr, ← coe_opensLift hκq]
    refine coe_opensLift (g := f ∘ Subtype.val) ?_
    show f (opensLift U (κ x) (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : M) ∈ U'
    rw [coe_opensLift hκq, hglue x t φ r hr]
    exact hνq

/-- **Surgery on the complement of a knot.**  If solid tori miss a knot, the surgery along them
carries the complement of the knot to the complement of the new knot. -/
theorem isFramedSurgery_complement {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {ι : Type*}
    {κ : ι → ℝ × ℂ → M} {f : M → N} {ν : ι → ℝ × ℂ → N} {K : Knot.Link (𝓡 3) M 1}
    {K₁ : Knot.Link (𝓡 3) N 1} [Nonempty K.complement] [Nonempty K₁.complement]
    (hF : IsFramedSurgery o κ oN f ν) (hK : ∀ x s t (w : ℂ), ‖w‖ ≤ 1 → κ x (s, w) ≠ K 0 t)
    (hK₁ : ∀ t, K₁ 0 t = f (K 0 t)) :
    IsFramedSurgery (o.restrictOpens K.complement) (fun x => opensLift K.complement (κ x))
      (oN.restrictOpens K₁.complement) (opensLift K₁.complement (f ∘ Subtype.val))
      fun x => opensLift K₁.complement (ν x) := by
  have hKc : ∀ t, K 0 t ∉ GraphClasper.tubeCores κ := fun t ht => by
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 ht
    exact hK x s t 0 (by simp) hx
  refine isFramedSurgery_restrictOpens K.complement K₁.complement hF
    hF.1.isCompact_tubeCores.isClosed (fun x q hq => ?_) (fun p hp => ?_) ?_
  · refine (K.mem_complement _).2 fun i t e => ?_
    obtain rfl := Subsingleton.elim i 0
    exact hK x q.1 t q.2 (by simpa using hq.2) e.symm
  · rw [K.mem_complement, K₁.mem_complement]
    refine forall₂_congr fun i t => not_congr ?_
    obtain rfl := Subsingleton.elim i 0
    rw [hK₁]
    exact ⟨fun e => hF.2.2.1 (hKc t) hp e, fun e => e ▸ rfl⟩
  · rintro x ⟨s, w⟩ ⟨-, hw⟩
    refine (K₁.mem_complement _).2 fun i t e => ?_
    obtain rfl := Subsingleton.elim i 0
    rw [hK₁] at e
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hF.2.2.2.2.2.2.2.1 x s ⟨_, hKc t, e⟩
    · have hw1 : ‖w‖ < 1 := by simpa using hw
      have h1 := hF.2.2.2.2.2.2.2.2.2 x w.arg (-s) ‖w‖ ⟨norm_pos_iff.2 hw0, hw1⟩
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h1
      have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      have h2 := hF.2.2.1 (hKc t) (hF.1.notMem_tubeCores x w.arg
        (by rwa [← norm_ne_zero_iff, hn, norm_ne_zero_iff]) (hn.trans_lt hw1).le) (e.trans h1.symm)
      exact hK x w.arg t _ (hn.trans_lt hw1).le h2.symm

end StatementNotions.NullType

end
