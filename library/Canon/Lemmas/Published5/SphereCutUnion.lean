/-
Decorated cobordisms cut along a separating sphere.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.PullbackUnion
import Canon.Lemmas.Published5.SphereCut

/-!
# Cutting along a separating sphere

A decorated cobordism which is a connected sum of two others along a sphere that its graph crosses
is cut along this sphere to the disjoint union of the two.

* `Published5.DecoratedCobordism.isSphereCut_of_isDisjointUnion`
-/

open AlgebraicTopology CGP Metric QuantumGroup.UnrolledSl2 Set
open Published5.IsSphereSum (IsArc outside)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- A map which carries the figure of one decorated cobordism into that of another one, and the
marked points of the ends to points of the graph, carries the graph into the graph. -/
theorem mapsTo_support {S S' T T' : DecoratedSurface r} {M : DecoratedCobordism S S'}
    {X : DecoratedCobordism T T'} {a : M.toBordismB.carrier → X.toBordismB.carrier}
    (h₁ : (M.graph.figure.map a).1 ⊆ X.graph.figure.1)
    (h₂ : (M.graph.figure.map a).2 ⊆ X.graph.figure.2)
    (hin : ∀ y ∈ MarkedPoint.pt '' S.marks, a (M.toBordismB.inEnd y) ∈ X.graph.support)
    (hout : ∀ y ∈ MarkedPoint.pt '' S'.marks, a (M.toBordismB.outEnd y) ∈ X.graph.support) :
    MapsTo a M.graph.support X.graph.support := by
  rintro x ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
  · refine Or.inl (Or.inl ?_)
    rw [X.graph.iUnion_chart_image_support_eq]
    rw [M.graph.iUnion_chart_image_support_eq] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact Or.inl ⟨_, h₁ ⟨z, hz, rfl⟩, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨_, h₂ ⟨w, hw, rfl⟩, q, rfl⟩)
  · exact hin y hy
  · exact hout y hy

/-- A decorated cobordism `M` which is a connected sum of `M₁` and `M₂` along a sphere that its
graph crosses twice in the colour `V_α` is cut along this sphere to each disjoint union of `M₁` and
`M₂`. -/
theorem isSphereCut_of_isDisjointUnion {α : ℂ}
    {M₁ : DecoratedCobordism S₁ S₁'} {M₂ : DecoratedCobordism S₂ S₂'}
    {M M' : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')} (hM' : M₁.IsDisjointUnion M₂ M')
    {i₁ : EuclideanSpace ℝ (Fin 3) → M₁.toBordismB.carrier}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂.toBordismB.carrier}
    {j₁ : M₁.toBordismB.carrier → M.toBordismB.carrier}
    {j₂ : M₂.toBordismB.carrier → M.toBordismB.carrier}
    {p v : EuclideanSpace ℝ (Fin 3)}
    (hg : IsSphereSum.IsGluing M₁.toBordismB.orientation M₂.toBordismB.orientation
      M.toBordismB.orientation i₁ i₂ j₁ j₂)
    (hcol₁ : ∀ᶠ t in 𝓝 (0 : EuclideanHalfSpace 1),
      (∀ x, j₁ (M₁.toBordismB.inCollar (t, x)) = M.toBordismB.inCollar (t, Sum.inl x)) ∧
        ∀ x, j₁ (M₁.toBordismB.outCollar (t, x)) = M.toBordismB.outCollar (t, Sum.inl x))
    (hcol₂ : ∀ᶠ t in 𝓝 (0 : EuclideanHalfSpace 1),
      (∀ x, j₂ (M₂.toBordismB.inCollar (t, x)) = M.toBordismB.inCollar (t, Sum.inr x)) ∧
        ∀ x, j₂ (M₂.toBordismB.outCollar (t, x)) = M.toBordismB.outCollar (t, Sum.inr x))
    (hc₁ : IsArc i₁ M₁.graph.figure (some (typicalModule r α)) p v)
    (hc₂ : IsArc i₂ M₂.graph.figure (some (typicalModule r α)) (-p) v)
    (hfig : ManifoldFigure.IsSame (outside (𝓡∂ (2 + 1)) M₁.graph.figure (i₁ '' ball 0 1) j₁ ⊔
      outside (𝓡∂ (2 + 1)) M₂.graph.figure (i₂ '' ball 0 1) j₂) M.graph.figure)
    (hcl₁ : ∃ c : relativeCohomology ℤ ↥(M₁.graph.support ∪ i₁ '' ball 0 1)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹'
          (M₁.toBordismB.inEnd '' range S₁.base ∪ M₁.toBordismB.outEnd '' range S₁'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        M₁.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j₁ c
        M.cohomologyClass)
    (hcl₂ : ∃ c : relativeCohomology ℤ ↥(M₂.graph.support ∪ i₂ '' ball 0 1)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹'
          (M₂.toBordismB.inEnd '' range S₂.base ∪ M₂.toBordismB.outEnd '' range S₂'.base)) 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c
        M₂.cohomologyClass ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j₂ c
        M.cohomologyClass)
    (hw : M.weight = M₁.weight + M₂.weight) : IsSphereCut α M M' := by
  obtain ⟨ψ, hψ, hf₁, hf₂, hp₁, hp₂, hw'⟩ := hM'
  set a₁ : M₁.toBordismB.carrier → M'.toBordismB.carrier := ψ ∘ Sum.inl with ha₁
  set a₂ : M₂.toBordismB.carrier → M'.toBordismB.carrier := ψ ∘ Sum.inr with ha₂
  have hd₁ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a₁ := fun x =>
    isLocalDiffeomorphAt_comp_inl_iff.2 (ψ.isLocalDiffeomorph _)
  have hd₂ : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a₂ := fun x =>
    isLocalDiffeomorphAt_comp_inr_iff.2 (ψ.isLocalDiffeomorph _)
  have hi₁ : Function.Injective a₁ := ψ.injective.comp Sum.inl_injective
  have hi₂ : Function.Injective a₂ := ψ.injective.comp Sum.inr_injective
  have hne : ∀ x y, a₁ x ≠ a₂ y := fun x y h => Sum.inl_ne_inr (ψ.injective h)
  have hcov : range a₁ ∪ range a₂ = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x | x, rfl⟩ := ψ.surjective y
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  obtain ⟨ho₁, ho₂⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 hψ.1
  set f : M'.toBordismB.carrier → M.toBordismB.carrier := Sum.elim j₁ j₂ ∘ ψ.symm with hf
  have hfa₁ : ∀ x, f (a₁ x) = j₁ x := fun x => congrArg (Sum.elim j₁ j₂) (ψ.symm_apply_apply _)
  have hfa₂ : ∀ x, f (a₂ x) = j₂ x := fun x => congrArg (Sum.elim j₁ j₂) (ψ.symm_apply_apply _)
  have hself := hg.isSelfSum hd₁ hd₂ hi₁ hi₂ ho₁ ho₂ hne hcov hfa₁ hfa₂
  refine ⟨a₁ ∘ i₁, a₂ ∘ i₂, f, p, v, hself, ?_, ?_, ?_, ?_, ?_, hw.trans hw'.symm⟩
  · obtain ⟨-, ⟨ε, hε, hin⟩, ε', hε', hout⟩ := hψ
    filter_upwards [hcol₁, hcol₂, eventually_apply_zero_lt hε, eventually_apply_zero_lt hε'] with
      t h₁ h₂ ht ht'
    refine ⟨Sum.rec (fun x => ?_) fun x => ?_, Sum.rec (fun x => ?_) fun x => ?_⟩
    · exact (congrArg f (hin (t, Sum.inl x) ht)).symm.trans ((hfa₁ _).trans (h₁.1 x))
    · exact (congrArg f (hin (t, Sum.inr x) ht)).symm.trans ((hfa₂ _).trans (h₂.1 x))
    · exact (congrArg f (hout (t, Sum.inl x) ht')).symm.trans ((hfa₁ _).trans (h₁.2 x))
    · exact (congrArg f (hout (t, Sum.inr x) ht')).symm.trans ((hfa₂ _).trans (h₂.2 x))
  · exact hc₁.union hg.1.1 hd₁ hi₁ hne hf₁ hf₂
  · exact hc₂.union hg.2.1.1 hd₂ hi₂ (fun x y => (hne y x).symm) (hf₁.trans (union_comm _ _))
      (hf₂.trans (union_comm _ _))
  · have hfd : ∀ x ∈ ({(a₁ ∘ i₁) 0, (a₂ ∘ i₂) 0}ᶜ : Set M'.toBordismB.carrier),
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f x := fun x hx =>
      (hself.2.2.2.1 ⟨x, hx⟩).mdifferentiableAt (by simp)
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      mem_ball_self one_pos
    rw [image_comp, image_comp, IsSphereSum.outside_union
      (fun x => (hd₁ _).mdifferentiableAt (by simp)) (fun x => (hd₂ _).mdifferentiableAt (by simp))
      hi₁ hi₂ hne hf₁ hf₂ (fun x hx => hfd _ ?_) fun x hx => hfd _ ?_,
      show f ∘ a₁ = j₁ from funext hfa₁, show f ∘ a₂ = j₂ from funext hfa₂]
    · exact hfig
    · rintro (h | h)
      · exact hx ⟨0, h0, (hi₁ h).symm⟩
      · exact hne _ _ h
    · rintro (h | h)
      · exact hne _ _ h.symm
      · exact hx ⟨0, h0, (hi₂ h).symm⟩
  · obtain ⟨c₁, hc₁, hc₁'⟩ := hcl₁
    obtain ⟨c₂, hc₂, hc₂'⟩ := hcl₂
    set P : Set M'.toBordismB.carrier :=
      M'.graph.support ∪ ((a₁ ∘ i₁) '' ball 0 1 ∪ (a₂ ∘ i₂) '' ball 0 1) with hP
    set B : Set ↥Pᶜ := Subtype.val ⁻¹' (M'.toBordismB.inEnd '' range (S₁.sum S₂).base ∪
          M'.toBordismB.outEnd '' range (S₁'.sum S₂').base) with hB
    let κ : C(↥Pᶜ, ↥(M'.graph.support)ᶜ) := ⟨fun x => ⟨x, fun h => x.2 (Or.inl h)⟩, by fun_prop⟩
    have hκ : MapsTo κ B M'.graph.basePoints := fun x hx => hx
    have hid : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        (relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 κ hκ M'.cohomologyClass)
        M'.cohomologyClass := ⟨κ, hκ, fun _ => rfl, rfl⟩
    have hin₁ : ∀ y, a₁ (M₁.toBordismB.inEnd y) = M'.toBordismB.inEnd (Sum.inl y) := fun y =>
      hψ.apply_inEnd (Sum.inl y)
    have hin₂ : ∀ y, a₂ (M₂.toBordismB.inEnd y) = M'.toBordismB.inEnd (Sum.inr y) := fun y =>
      hψ.apply_inEnd (Sum.inr y)
    have hout₁ : ∀ y, a₁ (M₁.toBordismB.outEnd y) = M'.toBordismB.outEnd (Sum.inl y) := fun y =>
      hψ.apply_outEnd (Sum.inl y)
    have hout₂ : ∀ y, a₂ (M₂.toBordismB.outEnd y) = M'.toBordismB.outEnd (Sum.inr y) := fun y =>
      hψ.apply_outEnd (Sum.inr y)
    have hs₁ : MapsTo a₁ M₁.graph.support M'.graph.support :=
      mapsTo_support (hf₁ ▸ subset_union_left) (hf₂ ▸ subset_union_left)
        (fun y hy => Or.inl (Or.inr ⟨_, (S₁.inl_mem_pt_sumMarks S₂ y).2 hy, (hin₁ y).symm⟩))
        fun y hy => Or.inr ⟨_, (S₁'.inl_mem_pt_sumMarks S₂' y).2 hy, (hout₁ y).symm⟩
    have hs₂ : MapsTo a₂ M₂.graph.support M'.graph.support :=
      mapsTo_support (hf₁ ▸ subset_union_right) (hf₂ ▸ subset_union_right)
        (fun y hy => Or.inl (Or.inr ⟨_, (S₁.inr_mem_pt_sumMarks S₂ y).2 hy, (hin₂ y).symm⟩))
        fun y hy => Or.inr ⟨_, (S₁'.inr_mem_pt_sumMarks S₂' y).2 hy, (hout₂ y).symm⟩
    have hP₁ : ∀ x, a₁ x ∈ P ↔ x ∈ M₁.graph.support ∪ i₁ '' ball 0 1 := by
      obtain ⟨ι, -, hι, -⟩ := hp₁
      intro x
      constructor
      · rintro (h | ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · exact Or.inl (by_contra fun hx => (ι ⟨x, hx⟩).2 ((hι ⟨x, hx⟩).symm ▸ h))
        · exact Or.inr ⟨y, hy, hi₁ hyx⟩
        · exact absurd hyx.symm (hne _ _)
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact Or.inl (hs₁ h)
        · exact Or.inr (Or.inl ⟨y, hy, rfl⟩)
    have hP₂ : ∀ x, a₂ x ∈ P ↔ x ∈ M₂.graph.support ∪ i₂ '' ball 0 1 := by
      obtain ⟨ι, -, hι, -⟩ := hp₂
      intro x
      constructor
      · rintro (h | ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
        · exact Or.inl (by_contra fun hx => (ι ⟨x, hx⟩).2 ((hι ⟨x, hx⟩).symm ▸ h))
        · exact absurd hyx (hne _ _)
        · exact Or.inr ⟨y, hy, hi₂ hyx⟩
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact Or.inl (hs₂ h)
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
    have hB₁ : ∀ x, a₁ x ∈ M'.toBordismB.inEnd '' range (S₁.sum S₂).base ∪
        M'.toBordismB.outEnd '' range (S₁'.sum S₂').base ↔
          x ∈ M₁.toBordismB.inEnd '' range S₁.base ∪ M₁.toBordismB.outEnd '' range S₁'.base := by
      intro x
      constructor
      · rintro (⟨y | y, hy, hyx⟩ | ⟨y | y, hy, hyx⟩)
        · exact Or.inl ⟨y, (S₁.inl_mem_range_sumBase S₂ y).1 hy, hi₁ ((hin₁ y).trans hyx)⟩
        · exact absurd ((hin₂ y).trans hyx).symm (hne _ _)
        · exact Or.inr ⟨y, (S₁'.inl_mem_range_sumBase S₂' y).1 hy, hi₁ ((hout₁ y).trans hyx)⟩
        · exact absurd ((hout₂ y).trans hyx).symm (hne _ _)
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨_, (S₁.inl_mem_range_sumBase S₂ y).2 hy, (hin₁ y).symm⟩
        · exact Or.inr ⟨_, (S₁'.inl_mem_range_sumBase S₂' y).2 hy, (hout₁ y).symm⟩
    have hB₂ : ∀ x, a₂ x ∈ M'.toBordismB.inEnd '' range (S₁.sum S₂).base ∪
        M'.toBordismB.outEnd '' range (S₁'.sum S₂').base ↔
          x ∈ M₂.toBordismB.inEnd '' range S₂.base ∪ M₂.toBordismB.outEnd '' range S₂'.base := by
      intro x
      constructor
      · rintro (⟨y | y, hy, hyx⟩ | ⟨y | y, hy, hyx⟩)
        · exact absurd ((hin₁ y).trans hyx) (hne _ _)
        · exact Or.inl ⟨y, (S₁.inr_mem_range_sumBase S₂ y).1 hy, hi₂ ((hin₂ y).trans hyx)⟩
        · exact absurd ((hout₁ y).trans hyx) (hne _ _)
        · exact Or.inr ⟨y, (S₁'.inr_mem_range_sumBase S₂' y).1 hy, hi₂ ((hout₂ y).trans hyx)⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact Or.inl ⟨_, (S₁.inr_mem_range_sumBase S₂ y).2 hy, (hin₂ y).symm⟩
        · exact Or.inr ⟨_, (S₁'.inr_mem_range_sumBase S₂' y).2 hy, (hout₂ y).symm⟩
    exact ⟨_, hid, relativeCohomology.IsPullbackOn.of_union (a₁ := a₁) (a₂ := a₂)
      (.of_continuous_injective_isOpenMap hd₁.contMDiff.continuous hi₁ hd₁.isOpenMap)
      (.of_continuous_injective_isOpenMap hd₂.contMDiff.continuous hi₂ hd₂.isOpenMap) hne hcov
      ((hc₁.trans hp₁).of_comp hid (fun _ _ => rfl) hd₁.contMDiff.continuous
        (fun x hx h => hx ((hP₁ x).1 h)) fun x hx => (hB₁ x).2 hx)
      ((hc₂.trans hp₂).of_comp hid (fun _ _ => rfl) hd₂.contMDiff.continuous
        (fun x hx h => hx ((hP₂ x).1 h)) fun x hx => (hB₂ x).2 hx)
      (fun x hx h => hx ((hP₁ x).2 h)) (fun x hx h => hx ((hP₂ x).2 h))
      (fun x _ hx => (hB₁ x).1 hx) (fun x _ hx => (hB₂ x).1 hx)
      ((funext hfa₁ : f ∘ a₁ = j₁) ▸ hc₁') ((funext hfa₂ : f ∘ a₂ = j₂) ▸ hc₂')⟩

end Published5.DecoratedCobordism
