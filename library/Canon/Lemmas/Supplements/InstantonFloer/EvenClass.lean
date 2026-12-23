/-
A class of even degree in instanton homology.
-/
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.Supplements.InstantonFloer.HandleBetti
import Canon.Lemmas.Supplements.InstantonFloer.NeckFrame
import Canon.Lemmas.Supplements.InstantonFloer.ReversedParts
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherNotions.InstantonFloer.PerturbedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Marked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThreeTorus

/-!
# A class of even degree

A handle keeps the instanton homology of the three-torus and raises the first Betti number by one.
So this number is even with or without the handle, and then one of the two orientations has a class
of even degree by duality.

## Main result

* `Supplements.exists_parityPart_zero_ne_bot`: a class of even degree.
-/

open Function GaugeAnalysis InstantonFloer.Admissible Manifold Module FurtherProofs.InstantonKnot Set
open scoped ContDiff

noncomputable section

namespace Supplements

/-- An open set contains a ball. -/
theorem Handle.exists_ball {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {U : Set Y} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ e : Handle.Ball Y, e.source ⊆ U := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi, hi', rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) y
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0 hy
  let L := (ContinuousLinearEquiv.smulLeft (M₁ := EuclideanSpace ℝ (Fin 3)) (R₁ := ℝ)
    (Units.mk0 r hr.ne')).toDiffeomorph
  obtain ⟨Φ, h2, h3, -⟩ := exists_partialDiffeomorph_of_injOn (U := Metric.ball 0 1) (n := ∞)
    (f := fun x => i (r • x))
    (fun x _ => IsLocalDiffeomorphAt.comp (𝓡 3) Y (L.isLocalDiffeomorph x) (hi _))
    (hi'.comp (smul_right_injective _ hr.ne')).injOn Metric.isOpen_ball
  refine ⟨⟨Φ.symm, h2⟩, h3.trans_subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine h (mem_ball_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hx)

/-- A space with a handle is connected. -/
theorem Handle.connectedSpace {Y K : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace K]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] {b : Bool → EuclideanSpace ℝ (Fin 3) → Y}
    {q : Y → K} (h : FurtherProofs.InstantonKnot.Handle.IsHandle b q) : ConnectedSpace K := by
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 3)) (x := 0).2 zero_le_one
  have : ConnectedSpace (rest b) := isConnected_iff_connectedSpace.1
    ⟨⟨_, (foot h true ⟨z, hz⟩).2⟩, isPreconnected_rest h⟩
  exact (glue_surjective h).connectedSpace (glue h).continuous

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- If the first Betti number is even, one of the two orientations has a class of even degree. -/
theorem exists_parityPart_zero_ne_bot_of_even
    (e : Nonempty (InstantonFloer.Closed.OrientedFrame o)) (d : OrientationData a)
    (hM : Even (finrank ℤ (SingularHomology.integralH1 M))) [Nontrivial d.homology] :
    ∃ (o : Manifold.Orientation (𝓡 3) M) (a : FloerData o w) (d : OrientationData a),
      d.parityPart 0 ≠ ⊥ := by
  by_cases h : d.parityPart 0 = ⊥
  · obtain ⟨a', ⟨d'⟩⟩ := a.marked.reversed.exists_orientationData
      (Marked.nonempty_orientedFrame_reversed e)
    refine ⟨-o, a', d', fun h' => ?_⟩
    have h1 := finrank_parityPart_neg e d d' 1
    rw [(ZMod.natCast_eq_zero_iff_even).2 hM, zero_add, sub_self, h', finrank_bot] at h1
    have h2 := d.isCompl_even_odd.sup_eq_top
    rw [h, bot_sup_eq] at h2
    rw [h2, finrank_top] at h1
    have : FiniteDimensional ℂ d.homology := a.marked.finiteDimensional_homology d
    exact finrank_pos.ne' h1
  · exact ⟨o, a, d, h⟩

/-- A finitely generated abelian group has a finitely generated group of maps to the integers. -/
theorem finite_addMonoidHom_int (G : Type*) [AddCommGroup G] [inst : Module ℤ G]
    [Module.Finite ℤ G] : Module.Finite ℤ (G →+ ℤ) := by
  obtain rfl : inst = AddCommGroup.toIntModule G := Subsingleton.elim _ _
  exact .equiv (addMonoidHomLequivInt ℤ).symm

/-- The classes of maps to the circle are counted by the first Betti number. -/
theorem finite_finrank_H1 (N : FloerSlice) : Module.Finite ℤ (Bruschlinsky.H1 N.Space) ∧
    finrank ℤ (Bruschlinsky.H1 N.Space) = N.marked.betti := by
  obtain ⟨e⟩ := nonempty_addEquiv_H1 (𝓡 3) N.Space
  have := finite_homology_one_of_compact (𝓡 3) (M := N.Space)
  have := finite_addMonoidHom_int (SingularHomology.integralH1 N.Space)
  refine ⟨.equiv e.symm.toIntLinearEquiv, ?_⟩
  have h := N.harmonicRank_eq
  rw [N.frame.harmonicRank_eq, (finite_finrank_deRhamCohomology_one (𝓡 3) N.Space).2] at h
  exact e.toIntLinearEquiv.finrank_eq.trans (Nat.succ_injective h)

/-- A handle keeps homology and raises the first Betti number by one. -/
theorem exists_nontrivial_handle {N : FloerSlice} [Nontrivial N.homology] (e : Handle.Ball N.Space)
    (he : ∀ y ∈ e.core, y ∉ N.marked.curve ∧ N.marked.surface y ≠ 1) :
    ∃ K : FloerSlice, Nontrivial K.homology ∧ K.marked.betti = N.marked.betti + 1 := by
  obtain ⟨b, q, hq, -⟩ := e.exists_isHandle
  obtain ⟨oK, hc, hK⟩ := e.exists_isCrossNeck N.marked.orientation
  have := Handle.connectedSpace hq
  have hF : Nonempty (InstantonFloer.Closed.OrientedFrame oK) := by
    obtain ⟨c, t, b, hc, -⟩ := hc
    obtain ⟨f⟩ := N.nonempty_orientedFrame
    refine nonempty_orientedFrame_of_neck oK f.isFrame (c := c) c.open_source
      (fun y => hc.mem_source (by simp) y) hc.contMDiffOn fun y => ?_
    obtain ⟨B, hB, -⟩ := hc.preservesAt (0, y) (hc.mem_source (by simp) y)
    exact (funext hB : ⇑B = _) ▸ B.injective
  obtain ⟨a, ⟨d⟩⟩ := (FurtherProofs.InstantonKnot.Handle.marked he hK).exists_orientationData hF
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  obtain ⟨F⟩ := nonempty_values
  obtain ⟨f, hf, -⟩ := FurtherProofs.InstantonKnot.Handle.exists_injective F he hK hc d
    (isParity_of_isCanonicalParity hε) hF
  let K : FloerSlice := .ofData d (isParity_of_isCanonicalParity hε) hF
  have := (finite_finrank_H1 N).1
  exact ⟨K, hf.nontrivial, (finite_finrank_H1 K).2.symm.trans
    ((Handle.finrank_H1 hq).trans (congrArg (· + 1) (finite_finrank_H1 N).2))⟩

/-- There is room for a handle outside of the surface and the curve of the three-torus. -/
theorem exists_ball_threeTorus : ∃ e : Handle.Ball threeTorus.Y,
    ∀ y ∈ e.core, y ∉ threeTorus.curve ∧ threeTorus.surface y ≠ 1 := by
  have hU : IsOpen {y | y ∉ threeTorus.curve ∧ threeTorus.surface y ≠ 1} :=
    (GaugeAnalysis.TwistedTorus.isClosed_dualCircle.isOpen_compl).inter
      (isOpen_ne_fun threeTorus.contMDiff_surface.continuous continuous_const)
  let x : EuclideanSpace ℝ (Fin 3) := !₂[1 / 2, 0, 1 / 2]
  have h1 : FlatTorus.proj x ∉ threeTorus.curve := fun h => by
    obtain ⟨⟨n, hn⟩, -⟩ := (GaugeAnalysis.TwistedTorus.mem_dualCircle_proj x).1 h
    have h2 : (1 : ℤ) = 2 * n := by
      have h3 : (1 / 2 : ℝ) = n := hn
      exact_mod_cast (by linarith : (1 : ℝ) = 2 * n)
    omega
  have h2 : threeTorus.surface (FlatTorus.proj x) ≠ 1 := fun h => by
    have h3 : x 2 = 1 / 2 := rfl
    rw [surface_threeTorus, torusCoordinate_proj, h3, mul_right_comm, mul_one_div_cancel two_ne_zero,
      one_mul, Circle.coe_exp, Complex.exp_pi_mul_I] at h
    norm_num at h
  obtain ⟨e, he⟩ := Handle.exists_ball hU ⟨FlatTorus.proj x, h1, h2⟩
  exact ⟨e, fun z hz => he (e.core_subset hz)⟩

/-- **A class of even degree** in the instanton homology of a closed three-manifold. -/
theorem exists_parityPart_zero_ne_bot :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (w : Set M) (a : FloerData o w)
      (d : OrientationData a), d.parityPart 0 ≠ ⊥ := by
  have hA : Nonempty (InstantonFloer.Closed.OrientedFrame threeTorus.orientation) :=
    ⟨InstantonFloer.Closed.torusModel⟩
  obtain ⟨a, ⟨d⟩⟩ := threeTorus.exists_orientationData hA
  have hd : finrank ℂ d.homology = 2 := FurtherNotions.InstantonFloer.finrank_homology_threeTorus d
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity d
  let N : FloerSlice := .ofData d (isParity_of_isCanonicalParity hε) hA
  have : Nontrivial N.homology := nontrivial_of_finrank_pos (hd.symm ▸ two_pos)
  obtain ⟨e, he⟩ := exists_ball_threeTorus
  obtain ⟨K, hK, h⟩ := exists_nontrivial_handle (N := N) e he
  have key (K : FloerSlice) [Nontrivial K.homology] (h : Even K.marked.betti) :
      ∃ (o : Manifold.Orientation (𝓡 3) K.Space) (w : Set K.Space) (a : FloerData o w)
        (d : OrientationData a), d.parityPart 0 ≠ ⊥ :=
    have ⟨_, _, _, h⟩ :=
      exists_parityPart_zero_ne_bot_of_even K.nonempty_orientedFrame K.orientation h
    ⟨_, _, _, _, h⟩
  rcases N.marked.betti.even_or_odd with h1 | h1
  · exact ⟨_, _, _, _, key N h1⟩
  · exact ⟨_, _, _, _, key K (h ▸ h1.add_one)⟩

end Supplements
