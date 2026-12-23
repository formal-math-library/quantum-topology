/-
The triple of a wound family as a handle triple.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreMeans
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Ladder
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PairingMultiple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels

/-!
# The handle triple of a wound family

Let a map of the surface of a winding frame to the circle have a lower circle as one fibre and the
longitude as another one.  Then the wound longitude is homologous to that lower circle, by the fibre
function, whose jump across it is one.  So the lower circles, the wound family and the cores are a
handle triple, if the lower circles and the cores present a rational homology sphere.

## Main results

* `RefinedNotions.areBeside_bumpPoint`: points beside the returning longitude.
* `RefinedNotions.isHandleTriple_wound`: the handle triple.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.ContactClass FurtherProofs.OpenBook FloerTheory.AbsoluteGrading
open FloerTheory.TorsionNonvanishing

noncomputable section

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ}

/-- **Points beside the returning longitude.**  The points between its turns lie on both sides of
it. -/
theorem areBeside_bumpPoint {ε : ℝ} (hε : F.IsGap ε) {m : ℕ} (hm : m + 1 < n) :
    AreBeside (offTriple F.lower (F.wound (bumpShift n)) F.core)ᶜ (F.wound (bumpShift n) F.μ)
      (returnHeight n ((m + 1 : ℕ) + ε)) (F.bumpPoint n m) (F.bumpPoint n (m + 1)) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hcl {c : Fin d → Circle → S} (hc : IsCurveFamily c) : IsClosed (circleSet c) :=
    isClosed_iUnion_of_finite hc.isClosed_range
  rw [offTriple, compl_compl]
  refine ⟨F.bumpPoint_notMem (by omega), F.bumpPoint_notMem hm, fun f hf N hN => ?_⟩
  have hc := continuousOn_of_forall_connectedComponentIn (((hcl F.isCurveFamily_lower).union
    (hcl (F.isCurveFamily_wound (isShift_bumpShift n)))).union
      (hcl F.isCurveFamily_core)).isOpen_compl hf
  have h1 := hε.return_step hc (m := m + 1) hm (by push_cast at hN ⊢; exact hN)
  rw [hε.bumpPoint_eq hc (by omega), hε.bumpPoint_eq hc hm, h1, sub_sub_cancel]

omit [RiemannSurface S] in
/-- At a gap the returning longitude is off the lower circles and the cores. -/
theorem wound_returnHeight_add_notMem {ε : ℝ} (hε : F.IsGap ε) {m : ℕ} (hm : m < n) :
    F.wound (bumpShift n) F.μ (Circle.exp (returnHeight n (m + ε))) ∉
      circleSet F.lower ∪ circleSet F.core := by
  obtain ⟨hx, hv⟩ := returnHeight_spec (add_mem_Ioo hε.1 hm)
  generalize returnHeight n _ = t at hx hv
  rw [F.wound_self_exp _ (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), bumpShift, hv,
    show F.s₀ + -(2 * π * (m + ε)) = F.s₀ - 2 * π * ε + ((-m : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, (F.isBand _).periodic_int]
  exact hε.notMem (by linarith [hx.1]) (by linarith [hx.2])

variable {i₀ : Fin d} {A : C(S, Circle)} {b : S → ℝ} {f : S → ℤ} {z : S}

/-- **The fibre function** jumps by one across the wound longitude, which is therefore homologous to
a combination of lower circles. -/
theorem exists_isNullCombination_fibre (hn : 1 < n)
    (h : IsPointedTriple F.lower (F.wound (bumpShift n)) F.core z) (hA : IsFrameAngle F i₀ A)
    (hf : IsFibreFunction F i₀ A (bumpShift n) b f) :
    ∃ x : Fin d → ℤ, IsNullCombination h.2.1.isCurveFamily.continuous
        h.2.2.1.isCurveFamily.continuous x (Pi.single F.μ 1) ∧
      ∀ θ, F.wound (bumpShift n) F.μ (Circle.exp θ) ∉ circleSet F.lower →
        HasJump (fun p => f p - f z) (F.wound (bumpShift n) F.μ) θ 1 := by
  classical
  have hP := hf.isPeriodicDomain hA z
  obtain ⟨hS, ha, hb, hc, hab, -⟩ := id h
  have := hS.compactSpace
  obtain ⟨x, y, hxy, -, hy, -⟩ := FloerTheory.TorsionNonvanishing.exists_null_jumps hS ha hb hab hP
  have hsub : (offTriple F.lower (F.wound (bumpShift n)) F.core)ᶜᶜ ⊆
      univ \ (circleSet F.lower ∪ circleSet (F.wound (bumpShift n))) := fun p hp =>
    ⟨mem_univ _, fun h => not_not.1 hp (Or.inl h)⟩
  have hy1 : y = Pi.single F.μ 1 := funext fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨ε, hε⟩ := F.exists_isGap
      have h1 := (areBeside_bumpPoint hε hn).2.2 (fun p => f p - f z)
        (fun p hp q hq => hP.1 p (hsub hp) q (connectedComponentIn_mono p hsub hq)) (y F.μ)
      rw [hf.apply_bumpPoint hA (by omega), hf.apply_bumpPoint hA hn] at h1
      rw [Pi.single_eq_same, ← h1 (hy F.μ _ fun h =>
        wound_returnHeight_add_notMem hε hn (Or.inl h))]
      simp
    · rw [Pi.single_eq_of_ne hj]
      obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem hb.isCurveFamily ha.isCurveFamily
        (FloerTheory.GradingAgreement.isTransversePair_comm hab).crosses j
      refine (hy j θ fun h => ?_).unique ?_
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hθ i hi
      have hev : ∀ᶠ p in 𝓝 (F.wound (bumpShift n) j (Circle.exp θ)),
          f p = f (F.wound (bumpShift n) j (Circle.exp θ)) := by
        have hc : ContinuousOn (fun p => coreLevel (2 * π) (A p)) (range (F.lower i₀))ᶜ :=
          continuousOn_coreLevel.comp A.continuous.continuousOn fun p hp e =>
            hp ((hA.eq_one_iff p).1 e)
        have hc := continuousOn_int_of_mul (((hf.continuousOn.mono inter_subset_right).sub
          (hc.mono inter_subset_left)).add continuousOn_const) fun p _ => hf.mul_eq p
        exact (hc.continuousAt (((ha.isCurveFamily.isClosed_range i₀).isOpen_compl.inter
          (hb.isCurveFamily.isClosed_range F.μ).isOpen_compl).mem_nhds ⟨hθ i₀, fun h =>
            disjoint_left.1 (hb.isCurveFamily.disjoint hj) (mem_range_self _) h⟩)).eventually
          ((isOpen_discrete _).mem_nhds (mem_singleton _))
      have ev := (tendsto_sidePoint (F.wound (bumpShift n) j) θ).eventually hev
      filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds
        ((Continuous.tendsto' (f := fun e : ℝ => -e) (by fun_prop) _ _ neg_zero).eventually ev)]
        with e e₁ e₂
      rw [e₁, e₂, sub_self]
  subst hy1
  refine ⟨x, hxy, fun θ hθ => ?_⟩
  have := hy F.μ θ hθ
  rwa [Pi.single_eq_same] at this

/-- **The handle triple of a wound family.** -/
theorem isHandleTriple_wound (hn : 1 < n)
    (h : IsPointedTriple F.lower (F.wound (bumpShift n)) F.core z) (hA : IsFrameAngle F i₀ A)
    (hf : IsFibreFunction F i₀ A (bumpShift n) b f)
    (hdet : (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.core j)).det ≠ 0) :
    IsHandleTriple F.lower (F.wound (bumpShift n)) F.core z F.μ := by
  classical
  obtain ⟨x, hx, -⟩ := exists_isNullCombination_fibre hn h hA hf
  have hx := (isNullCombination_iff _ _ _ _).1 hx
  refine ⟨h, hdet, ⟨-x, 0, ?_⟩, Equiv.refl _, fun i hi => Or.inl ?_⟩
  · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hx
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero]
    exact (eq_neg_of_add_eq_zero_right hx).symm
  · have e : F.wound (bumpShift n) i = graphCircle (F.band i) translateHeight := by
      rw [WindingFrame.wound, update_of_ne hi]
    exact (degree_graphCircle (F.isBand i) translateHeight_spec.1.continuous
      translateHeight_spec.2.1 rfl e).symm

/-- **Loops from one pairing.**  Let a periodic domain of the first pair of a handle triple jump by
one across the exceptional circle.  Then the loops at a generator have as index the pairing of its
structure with this domain, times their jump, up to the basepoint. -/
theorem hasLoopIndex_of_hasChernPairing [Nonempty S] {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {N : ℕ} {H₁ H₂ : Set M} {ι : S → M}
    {a b c : Fin (N + 1 - 1) → Circle → S} {i₀ : Fin (N + 1 - 1)} (h : IsHandleTriple a b c z i₀)
    (hD : IsComplexHeegaardDiagram o N 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun _ => ι z)
      ι)
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P) {θ₀ : ℝ}
    (hθ₀ : b i₀ (Circle.exp θ₀) ∉ circleSet a) (hj : HasJump P (b i₀) θ₀ 1)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {w : ℤ}
    (hw : HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (extend ι P 0) s w)
    {x : SymmetricProductSpace S (N + 1 - 1)} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hxs : ∃ p, SymmetricProductSpace.mk p = x ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι z) (ι ∘ p) s) :
    HasLoopIndex a b z i₀ w x := by
  have hC := hD.complexStructure
  obtain ⟨hST, ha, hb, -, hab, -⟩ := id h.isPointed
  have := hST.compactSpace
  have := SmoothEmbedding.isManifold_real S
  have hθ₀' : ∀ j, b i₀ (Circle.exp θ₀) ∉ range (a j) := fun j hj => hθ₀ (mem_iUnion.2 ⟨j, hj⟩)
  have hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0 := by
    by_contra! h0
    obtain ⟨ε, h1, h2⟩ := (hj.and (FloerTheory.TriangleEdges.eventually_sidePoint_notMem
      hb.isCurveFamily ha.isCurveFamily i₀ θ₀ hθ₀')).exists
    rw [h0 _ fun h => ?_, h0 _ fun h => ?_] at h1
    · norm_num at h1
    all_goals
      rcases h with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exacts [(h2 j).2.2 hj, (h2 j).2.1 hj, (h2 j).1.2 hj, (h2 j).1.1 hj]
  obtain ⟨E, hE, hgen⟩ := h.exists_generator hP hne
  have hPE := hgen _ hP θ₀ 1 hθ₀ hj
  have hsmooth {γ : Circle → S} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ) :=
    hγ.contMDiff.comp contMDiff_circleExp
  intro φ μ f θ j hμ hf hθ hjf
  obtain ⟨hQ, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop hD.isPointed o hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq ha.isCurveFamily hb.isCurveFamily hab.crosses
    (fun i => hsmooth (ha.1 i)) (fun i => hsmooth (hb.1 i)) hx hxs hμ hf
  have hQE := hgen _ hQ θ j hθ (hjf.mono fun ε h => (sub_sub_sub_cancel_right _ _ _).trans h)
  have key := chernPairing_eq_mul hD.isPointed hk hw (n := j) fun q hq => by
    obtain ⟨p, rfl⟩ := hC.range_eq.ge hq.1
    rw [circleSet_comp, circleSet_comp, ← image_union] at hq
    have hp : p ∉ circleSet a ∪ circleSet b := fun h => hq.2 (mem_image_of_mem _ h)
    rw [hC.isEmbedding.injective.extend_apply, hC.isEmbedding.injective.extend_apply, hQE p hp,
      hPE p hp, one_mul]
  linear_combination key

end RefinedNotions

end
