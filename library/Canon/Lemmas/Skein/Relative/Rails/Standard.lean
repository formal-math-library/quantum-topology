/-
Every system of framed points on the boundary of an `I`-bundle is related to a standard one.
-/
import Canon.Lemmas.Skein.Relative.Rails.Local
import Canon.Lemmas.Skein.Relative.Rails.Connected

/-!
# Framed points travel to the zero section over the boundary

Let `W` be a bundle of intervals over a surface `F` with zero section `s`, every component of
`F` having boundary.  A boundary arc of `W` is *standard* if it lies in the image under `s` of
the boundary of `F`.  This file proves that every boundary arc is equivalent, through sub-arcs
and longer arcs missing a given finite set, to a standard one
(`Skein.exists_arcEquiv_zeroSection`), and deduces that for any equivalence relation on systems
of framed points which contains the passage from an arc to a sub-arc, every system is related
to a standard one (`Skein.exists_standard_of_subArc_rel`).

The proof is a connectedness argument along the boundary of `W`: in the domain of a corner
chart all boundary arcs are equivalent (`Skein.IsCornerBoxChart.arcEquiv`), so the set of
points near which all boundary arcs are equivalent to a given one is open and closed in the
boundary (`Skein.exists_nhds_forall_arcEquiv`), and every component of the boundary of `W`
contains a point of the zero section over the boundary of `F`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

namespace IsCornerBoxChart

variable {Ψ : ℝ × ℝ × ℝ → W} {Φ : W → ℝ × ℝ × ℝ} {a b : ℝ × ℝ × ℝ} {N : Set W} {X : Set W}

/-- On every line of the boundary of the corner region parallel to the third coordinate axis
which meets the box of a corner chart, there is a boundary arc missing a given finite set. -/
theorem exists_line_arc [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {x₀ y₀ : ℝ} (hx : x₀ ∈ Ioo a.1 b.1) (hy : y₀ ∈ Ioo a.2.1 b.2.1) (hx0 : 0 ≤ x₀)
    (hy0 : 0 ≤ y₀) (hb : x₀ = 0 ∨ y₀ = 0) (hz : a.2.2 < b.2.2) :
    ∃ κ : ℝ → W, IsFramedArc I X κ ∧ MapsTo κ (Icc (-1) 1) N ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (Φ (κ t)).1 = x₀ ∧ (Φ (κ t)).2.1 = y₀ := by
  have hR : ∀ z ∈ Ioo a.2.2 b.2.2, (x₀, y₀, z) ∈ openBox a b ∩ cornerRegion :=
    fun z hz => ⟨⟨hx, hy, hz⟩, hx0, hy0⟩
  set Z : Set ℝ := {z | z ∈ Ioo a.2.2 b.2.2 ∧ Ψ (x₀, y₀, z) ∈ X} with hZ
  have hZf : Z.Finite := by
    refine (hX.image fun w => (Φ w).2.2).subset ?_
    rintro z ⟨hz, hzX⟩
    refine ⟨_, hzX, ?_⟩
    change (Φ (Ψ (x₀, y₀, z))).2.2 = z
    rw [hc.right_inv _ (hR z hz)]
  have hopen : IsOpen (Ioo a.2.2 b.2.2 \ Z) := isOpen_Ioo.sdiff hZf.isClosed
  obtain ⟨z₀, hz₀⟩ := ((Ioo_infinite hz).sdiff hZf).nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  have hmem : ∀ τ ∈ Icc (-1 : ℝ) 1, z₀ + r / 2 * τ ∈ Ioo a.2.2 b.2.2 \ Z := by
    intro τ hτ
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_pos (half_pos hr)]
    have : |τ| ≤ 1 := abs_le.2 hτ
    nlinarith
  have huniq : ∀ t ∈ Icc (-1 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t :=
    uniqueDiffOn_Icc (by norm_num)
  have hm : IsModelArc a b fun τ : ℝ => (x₀, y₀, z₀ + r / 2 * τ) := by
    refine ⟨by fun_prop, fun τ hτ h0 => ?_, fun τ hτ τ' hτ' h => ?_,
      fun τ hτ => ⟨hR _ (hmem τ hτ).1, hb⟩⟩
    · have h3 : HasDerivAt (fun τ : ℝ => z₀ + r / 2 * τ) (r / 2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (r / 2)).const_add z₀
      have h := HasDerivAt.prodMk (hasDerivAt_const τ x₀)
        (HasDerivAt.prodMk (hasDerivAt_const τ y₀) h3)
      rw [h.hasDerivWithinAt.derivWithin (huniq τ hτ)] at h0
      have h4 : r / 2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h0
      linarith
    · have h4 : z₀ + r / 2 * τ = z₀ + r / 2 * τ' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
      have h5 : r / 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ h5 (add_left_cancel h4)
  refine ⟨Ψ ∘ fun τ : ℝ => (x₀, y₀, z₀ + r / 2 * τ),
    hc.isFramedArc_comp hm fun τ hτ hX' => (hmem τ hτ).2 ⟨(hmem τ hτ).1, hX'⟩,
    fun τ hτ => hc.mapsTo_symm (hR _ (hmem τ hτ).1), fun τ hτ => ?_⟩
  simp only [Function.comp_apply, hc.right_inv _ (hR _ (hmem τ hτ).1), and_self]

/-- The domain of a corner chart about a boundary point contains a boundary arc missing a given
finite set. -/
theorem exists_isFramedArc [T1Space W] (hc : IsCornerBoxChart I Ψ Φ a b N) (hX : X.Finite)
    {y : W} (hy : y ∈ N) (hyb : y ∈ I.boundary W) :
    ∃ β : ℝ → W, IsFramedArc I X β ∧ MapsTo β (Icc (-1) 1) N := by
  have hq := hc.mapsTo hy
  have hbd := (hc.boundary _ hq).1 (by rw [hc.left_inv y hy]; exact hyb)
  obtain ⟨β, hβ, hβN, -⟩ := hc.exists_line_arc hX hq.1.1 hq.1.2.1 hq.2.1 hq.2.2 hbd
    (hq.1.2.2.1.trans hq.1.2.2.2)
  exact ⟨β, hβ, hβN⟩

end IsCornerBoxChart

section Global

variable [T2Space W] {X : Set W}

/-- **Arcs along a component of the boundary.**  Suppose every point of `W` has arbitrarily
small neighbourhoods which are domains of corner charts.  Let `α` be a boundary arc missing the
finite set `X`.  Then every point in the connected component of `α 0` in the boundary of `W`
has a neighbourhood all of whose boundary arcs missing `X` are equivalent to `α`. -/
theorem exists_nhds_forall_arcEquiv
    (hchart : ∀ y : W, ∀ U ∈ 𝓝 y, ∃ (Ψ : ℝ × ℝ × ℝ → W) (Φ : W → ℝ × ℝ × ℝ) (a b : ℝ × ℝ × ℝ)
      (N : Set W), IsCornerBoxChart I Ψ Φ a b N ∧ y ∈ N ∧ N ⊆ U)
    (hX : X.Finite) {α : ℝ → W} (hα : IsFramedArc I X α) {y : W}
    (hy : y ∈ connectedComponentIn (I.boundary W) (α 0)) :
    ∃ U ∈ 𝓝 y, ∀ β, IsFramedArc I X β → MapsTo β (Icc (-1) 1) U → ArcEquiv I X α β := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set A : Set W := {y | ∃ U, IsOpen U ∧ y ∈ U ∧
    ∀ β, IsFramedArc I X β → MapsTo β (Icc (-1) 1) U → ArcEquiv I X α β} with hA
  set B : Set W := {y | ∃ U, IsOpen U ∧ y ∈ U ∧
    ∀ β, IsFramedArc I X β → MapsTo β (Icc (-1) 1) U → ¬ArcEquiv I X α β} with hB
  have hAo : IsOpen A := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨U, hU, hyU, h⟩ := hy
    exact ⟨U, fun y' hy' => ⟨U, hU, hy', h⟩, hU, hyU⟩
  have hBo : IsOpen B := by
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨U, hU, hyU, h⟩ := hy
    exact ⟨U, fun y' hy' => ⟨U, hU, hy', h⟩, hU, hyU⟩
  have hK : IsPreconnected (connectedComponentIn (I.boundary W) (α 0)) :=
    isPreconnected_connectedComponentIn
  have hKb : connectedComponentIn (I.boundary W) (α 0) ⊆ I.boundary W :=
    connectedComponentIn_subset _ _
  have hcover : connectedComponentIn (I.boundary W) (α 0) ⊆ A ∪ B := by
    intro y hy
    obtain ⟨Ψ, Φ, a, b, N, hc, hyN, -⟩ := hchart y univ Filter.univ_mem
    obtain ⟨β₀, hβ₀, hβ₀N⟩ := hc.exists_isFramedArc hX hyN (hKb hy)
    by_cases h : ArcEquiv I X α β₀
    · exact Or.inl ⟨N, hc.isOpen, hyN, fun β hβ hβN =>
        Relation.EqvGen.trans _ _ _ h (hc.arcEquiv hX hβ₀ hβ₀N hβ hβN)⟩
    · exact Or.inr ⟨N, hc.isOpen, hyN, fun β hβ hβN h' =>
        h (Relation.EqvGen.trans _ _ _ h' (hc.arcEquiv hX hβ hβN hβ₀ hβ₀N))⟩
  have hα0 : α 0 ∈ I.boundary W := (hα.2.2.2 0 h0).1
  have hAne : (connectedComponentIn (I.boundary W) (α 0) ∩ A).Nonempty := by
    refine ⟨α 0, mem_connectedComponentIn hα0, ?_⟩
    obtain ⟨Ψ, Φ, a, b, N, hc, hyN, -⟩ := hchart (α 0) univ Filter.univ_mem
    have hcw : ContinuousWithinAt α (Icc (-1) 1) 0 := hα.1.continuousOn 0 h0
    obtain ⟨θ₀, hθ₀, hθsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hcw (hc.isOpen.mem_nhds hyN))
    set θ : ℝ := min θ₀ 1 / 2 with hθ
    have hm0 : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
    have hm1 : min θ₀ 1 ≤ 1 := min_le_right _ _
    have hm2 : min θ₀ 1 ≤ θ₀ := min_le_left _ _
    have hθ0 : 0 < θ := by rw [hθ]; linarith
    have hφθ : IsSubArcParam fun t => θ * t := by
      have := IsSubArcParam.affine (c := θ) (d := 0) hθ0 (by rw [hθ]; linarith)
        (by rw [hθ]; linarith)
      simpa using this
    have hα₁N : MapsTo (α ∘ fun t => θ * t) (Icc (-1) 1) N := by
      intro t ht
      refine hθsub ⟨?_, hφθ.2.2 ht⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hθ0]
      have : |t| ≤ 1 := abs_le.2 ht
      have h3 : θ < θ₀ := by rw [hθ]; linarith
      nlinarith
    exact ⟨N, hc.isOpen, hyN, fun β hβ hβN => Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (hα.arcEquiv_comp hφθ))
      (hc.arcEquiv hX (hα.comp hφθ) hα₁N hβ hβN)⟩
  have hBe : ¬(connectedComponentIn (I.boundary W) (α 0) ∩ B).Nonempty := by
    intro hBne
    obtain ⟨y, hyK, ⟨U, hU, hyU, hU'⟩, ⟨V, hV, hyV, hV'⟩⟩ := hK A B hAo hBo hcover hAne hBne
    obtain ⟨Ψ, Φ, a, b, N, hc, hyN, hNsub⟩ := hchart y (U ∩ V) ((hU.inter hV).mem_nhds ⟨hyU, hyV⟩)
    obtain ⟨β, hβ, hβN⟩ := hc.exists_isFramedArc hX hyN (hKb hyK)
    exact hV' β hβ (fun t ht => (hNsub (hβN ht)).2) (hU' β hβ fun t ht => (hNsub (hβN ht)).1)
  rcases hcover hy with ⟨U, hU, hyU, h⟩ | hyB
  · exact ⟨U, hU.mem_nhds hyU, h⟩
  · exact absurd ⟨y, hy, hyB⟩ hBe

end Global

section Bundle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W} [T2Space W] [IsManifold (𝓡∂ 2) ∞ F]

/-- **Every boundary arc is equivalent to a standard one.**  In a bundle of intervals with zero
section `s` over a surface `F` every component of which meets the boundary, every boundary arc
missing a finite set `X` is equivalent, through sub-arcs and longer arcs missing `X`, to an arc
in the image under `s` of the boundary of `F`. -/
theorem exists_arcEquiv_zeroSection (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) {X : Set W}
    (hX : X.Finite) {α : ℝ → W} (hα : IsFramedArc I X α) :
    ∃ β : ℝ → W, IsFramedArc I X β ∧ (∀ t ∈ Icc (-1 : ℝ) 1, β t ∈ s '' (𝓡∂ 2).boundary F) ∧
      ArcEquiv I X α β := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz, hsz⟩ := exists_mem_connectedComponentIn_boundary hps hF (hα.2.2.2 0 h0).1
  obtain ⟨U, hU, hUα⟩ := exists_nhds_forall_arcEquiv
    (fun y U hU => exists_isCornerBoxChart hps y hU) hX hα hsz
  obtain ⟨Ψ, Φ, a, b, N, hc, hszN, hNU, ha1, hb1, ha2, hb2, hstd⟩ :=
    exists_isCornerBoxChart_zeroSection hps hz hU
  have hq := hc.mapsTo hszN
  obtain ⟨β, hβ, hβN, hβc⟩ := hc.exists_line_arc hX (x₀ := 0) (y₀ := 1 / 2) ⟨ha1, hb1⟩
    ⟨ha2, hb2⟩ le_rfl (by norm_num) (Or.inl rfl) (hq.1.2.2.1.trans hq.1.2.2.2)
  refine ⟨β, hβ, fun t ht => ?_, hUα β hβ fun t ht => hNU (hβN ht)⟩
  have := hstd _ (hc.mapsTo (hβN ht)) (hβc t ht).1 (hβc t ht).2
  rwa [hc.left_inv _ (hβN ht)] at this

/-- **Every system of framed points is related to a standard one.**  Let `W` be a bundle of
intervals with zero section `s` over a surface `F` every component of which meets the boundary,
and let `r` be an equivalence relation on systems of `k` framed points on the boundary of `W`
which contains the passage from one arc to a sub-arc and relates systems that agree on
`[-1, 1]`.  Then every system of framed points is related to one all of whose arcs lie in the
image under `s` of the boundary of `F`. -/
theorem exists_standard_of_subArc_rel [IsManifold I ∞ W]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) {k : ℕ}
    {r : (Fin k → ℝ → W) → (Fin k → ℝ → W) → Prop} (hr : Equivalence r)
    (hsub : ∀ ξ, IsFramedPoints I univ ξ → ∀ i φ, IsSubArcParam φ →
      r ξ (Function.update ξ i (ξ i ∘ φ)))
    (hcongr : ∀ ξ ξ', IsFramedPoints I univ ξ → (∀ i, EqOn (ξ i) (ξ' i) (Icc (-1) 1)) → r ξ ξ')
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    ∃ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ' ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t ∈ s '' (𝓡∂ 2).boundary F) ∧ r ξ ξ' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key : ∀ S : Finset (Fin k), ∃ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ' ∧ r ξ ξ' ∧
      ∀ i ∈ S, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t ∈ s '' (𝓡∂ 2).boundary F := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨ξ, hξ, hr.refl ξ, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i₀ S _ ih =>
      obtain ⟨ξ', hξ', hrel, hstd⟩ := ih
      have hξa := isFramedPoints_univ_iff.1 hξ'
      have hXf : {x | ∃ j, j ≠ i₀ ∧ ξ' j 0 = x}.Finite :=
        (finite_range fun j => ξ' j 0).subset fun x ⟨j, _, hj⟩ => ⟨j, hj⟩
      have hα : IsFramedArc I {x | ∃ j, j ≠ i₀ ∧ ξ' j 0 = x} (ξ' i₀) :=
        ⟨(hξa.1 i₀).1, (hξa.1 i₀).2.1, (hξa.1 i₀).2.2.1, fun t ht =>
          ⟨((hξa.1 i₀).2.2.2 t ht).1, fun ⟨j, hj, hjx⟩ =>
            hξa.2 i₀ j (fun h => hj h.symm) t ht 0 h0 hjx.symm⟩⟩
      obtain ⟨β, -, hβstd, hαβ⟩ := exists_arcEquiv_zeroSection hps hF hXf hα
      obtain ⟨δ, hδ, hfr, hrel'⟩ := exists_rel_update_of_arcEquiv hr hsub hcongr hξ' i₀ hαβ
      refine ⟨_, hfr, hr.trans hrel hrel', fun i hi t ht => ?_⟩
      by_cases hii : i = i₀
      · subst hii
        simpa using hβstd t ht
      · have hiS : i ∈ S := (Finset.mem_insert.1 hi).resolve_left hii
        simp only [Function.update_of_ne hii]
        refine hstd i hiS _ ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2, (hδ i).1, (hδ i).2]
  obtain ⟨ξ', hξ', hrel, hstd⟩ := key Finset.univ
  exact ⟨ξ', hξ', fun i => hstd i (Finset.mem_univ i), hrel⟩

end Bundle

end Skein
