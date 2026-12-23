/-
A torus end of the interior of a compact 3-manifold belongs to a boundary torus.
-/
import Canon.Lemmas.Manifold3.Proofs.EndTorus.Collar
import Canon.Manifold3.GromovNorm.Proofs.Ends.Sandwich
import Canon.Manifold3.GromovNorm.Proofs.Ends.TorusRecognition
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Manifold3.TorusDecomposition.Proofs.ThickenedTorusPiece

/-!
# Torus ends of the interior of a compact 3-manifold

## Main results

* `Manifold3.EndTorus.exists_interleaved`
-/

open Function Set Topology TopManifold
open scoped unitInterval NNReal

noncomputable section

namespace Manifold3.EndTorus

variable {M : Type*} [TopologicalSpace M] {E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ}

/-- The open part of a torus end, with the line as its heights. -/
def line (E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ) (q : (Circle × Circle) × ℝ) : M :=
  E (q.1, ⟨Real.exp q.2, (Real.exp_pos _).le⟩)

/-- The open part of a torus end is embedded. -/
theorem isEmbedding_line (hE : IsClosedEmbedding E) : IsEmbedding (line E) := by
  have h : IsEmbedding fun u : ℝ => (⟨Real.exp u, (Real.exp_pos _).le⟩ : ℝ≥0) :=
    .of_comp (by fun_prop) continuous_subtype_val Real.isOpenEmbedding_exp.isEmbedding
  exact IsEmbedding.subtypeVal.comp (hE.isEmbedding.comp (IsEmbedding.id.prodMap h))

/-- The points of positive height are those of the open part. -/
theorem line_log {p : (Circle × Circle) × ℝ≥0} (hp : 0 < p.2) :
    line E (p.1, Real.log p.2) = E p := by
  have : (⟨Real.exp (Real.log p.2), (Real.exp_pos _).le⟩ : ℝ≥0) = p.2 :=
    Subtype.ext (Real.exp_log (by exact_mod_cast hp))
  simp only [line, this]

/-- A closed torus end leaves every compact part of the interior. -/
theorem exists_forall_notMem (hE : IsClosedEmbedding E) {K : Set M} (hK : IsCompact K)
    (hKb : Disjoint K (boundary 3 M)) : ∃ r : ℝ≥0, 0 < r ∧ ∀ p, r ≤ p.2 → (E p : M) ∉ K := by
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set ↥(boundary 3 M)ᶜ) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2]
    · exact hK
    · exact fun x hx hb => disjoint_left.1 hKb hx hb
  obtain ⟨r, hr⟩ := ((hE.isCompact_preimage hK').image continuous_snd).bddAbove
  refine ⟨r + 1, by positivity, fun p hp hpK => ?_⟩
  have := hr ⟨p, hpK, rfl⟩
  exact absurd (hp.trans this) (by simp)

variable [CompactSpace M] {c : boundary 3 M × ℝ → M}

/-- **Interleaved ends.**  A closed torus end of the interior of a compact 3-manifold lies far out
in the collar of one component of the boundary, and contains the high part of that collar. -/
theorem exists_interleaved (hM : IsTopologicalManifold 3 M) (hE : IsClosedEmbedding E)
    (hc : IsOpenEmbedding c) (hcb : ∀ q, c q ∉ boundary 3 M)
    (hco : ∀ s, IsOpen (c '' {q | s < q.2} ∪ boundary 3 M))
    (hcK : ∀ K, IsCompact K → Disjoint K (boundary 3 M) → ∃ s, Disjoint K (c '' {q | s < q.2})) :
    ∃ (x : boundary 3 M) (t₁ s₁ t₂ : ℝ),
      line E '' {q | t₁ < q.2} ⊆ range (fun q : connectedComponent x × ℝ => c (q.1.1, q.2)) ∧
      (fun q : connectedComponent x × ℝ => c (q.1.1, q.2)) '' {q | s₁ < q.2} ⊆
        line E '' {q | t₁ < q.2} ∧
      line E '' {q | t₂ < q.2} ⊆
        (fun q : connectedComponent x × ℝ => c (q.1.1, q.2)) '' {q | s₁ < q.2} := by
  have := hM.t2Space
  have hB : IsOpen (boundary 3 M)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).isOpen_compl
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  -- far out the torus end lies high in the collar
  have hP : ∀ s, ∃ t, line E '' {q | t < q.2} ⊆ c '' {q | s < q.2} := fun s => by
    obtain ⟨r, hr0, hr⟩ := exists_forall_notMem hE (K := (c '' {q | s < q.2} ∪ boundary 3 M)ᶜ)
      (hco s).isClosed_compl.isCompact (disjoint_left.2 fun y hy hb => hy (Or.inr hb))
    refine ⟨Real.log r, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine (not_not.1 (hr (q.1, ⟨Real.exp q.2, (Real.exp_pos _).le⟩) ?_)).resolve_right
      (E (q.1, _)).2
    exact ((Real.log_lt_iff_lt_exp (by exact_mod_cast hr0)).1 hq).le
  obtain ⟨t₁, ht₁⟩ := hP 0
  have he := isEmbedding_line hE
  obtain ⟨-, -, ⟨cs⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1
    (IsTopologicalManifold.isTopologicalManifold_boundary (n := 2) hM)
  have : LocallyConnectedSpace ↥(boundary 3 M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hU : IsOpen (line E '' {q | t₁ < q.2}) :=
    (NormalSurfaces.TorusFamily.isOpen_image_and_subset_interior_torusLine hM.toOther
      (isOpen_lt continuous_const continuous_snd) he.continuous.continuousOn he.injective.injOn).1
  -- the component of the boundary
  obtain ⟨p₀, -, hp₀⟩ := ht₁ ⟨((1, 1), t₁ + 1), lt_add_one t₁, rfl⟩
  set x := p₀.1
  have h₁ : line E '' {q | t₁ < q.2} ⊆ c '' {q | q.1 ∈ connectedComponent x} := by
    have hpre : IsPreconnected {q : (Circle × Circle) × ℝ | t₁ < q.2} := by
      have h := (isPreconnected_univ (α := Circle × Circle)).prod (isPreconnected_Ioi (a := t₁))
      rwa [univ_prod] at h
    refine (hpre.image _ he.continuous.continuousOn).subset_left_of_subset_union
      (hc.isOpenMap _ (isOpen_connectedComponent.preimage continuous_fst))
      (hc.isOpenMap {q | q.1 ∉ connectedComponent x}
        (isClosed_connectedComponent.isOpen_compl.preimage continuous_fst))
      (disjoint_left.2 ?_) (fun y hy => ?_)
      ⟨_, ⟨((1, 1), t₁ + 1), lt_add_one t₁, rfl⟩, p₀, mem_connectedComponent, hp₀⟩
    · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      exact hq' (hc.injective h ▸ hq)
    · obtain ⟨q, -, rfl⟩ := ht₁ hy
      exact (em (q.1 ∈ connectedComponent x)).imp (fun h => ⟨q, h, rfl⟩) fun h => ⟨q, h, rfl⟩
  -- the part of the torus end below the height is compact
  have hK : IsCompact ((fun p : (Circle × Circle) × ℝ => (E (p.1, p.2.toNNReal) : M)) ''
      (univ ×ˢ Icc 0 (Real.exp t₁))) :=
    (isCompact_univ.prod isCompact_Icc).image
      (continuous_subtype_val.comp (hE.continuous.comp (by fun_prop)))
  obtain ⟨s₁, hs₁⟩ := hcK _ hK (disjoint_left.2 fun y hy => by
    obtain ⟨p, -, rfl⟩ := hy
    exact (E _).2)
  obtain ⟨t₂, ht₂⟩ := hP s₁
  have h₃ : line E '' {q | max t₁ t₂ < q.2} ⊆
      (fun q : connectedComponent x × ℝ => c (q.1.1, q.2)) '' {q | s₁ < q.2} := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : max t₁ t₂ < q.2 := hq
    obtain ⟨p, hp, hpq⟩ := ht₂ ⟨q, (le_max_right t₁ t₂).trans_lt hq', rfl⟩
    obtain ⟨p', hp', hpq'⟩ := h₁ ⟨q, (le_max_left t₁ t₂).trans_lt hq', rfl⟩
    obtain rfl := hc.injective (hpq.trans hpq'.symm)
    exact ⟨(⟨p.1, hp'⟩, p.2), hp, hpq⟩
  refine ⟨x, t₁, s₁, max t₁ t₂, fun y hy => ?_, ?_, h₃⟩
  · obtain ⟨q, hq, rfl⟩ := h₁ hy
    exact ⟨(⟨q.1, hq⟩, q.2), rfl⟩
  · have hpre : IsPreconnected {q : connectedComponent x × ℝ | s₁ < q.2} := by
      have : PreconnectedSpace (connectedComponent x) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
      have h := (isPreconnected_univ (α := connectedComponent x)).prod
        (isPreconnected_Ioi (a := s₁))
      rwa [univ_prod] at h
    refine (hpre.image _ (hc.continuous.comp (by fun_prop)).continuousOn)
      |>.subset_left_of_subset_union hU (hB.isOpenMap_subtype_val _ hE.isClosed_range.isOpen_compl)
      (disjoint_left.2 ?_) ?_ ?_
    · rintro _ ⟨q, -, rfl⟩ ⟨y, hy, h⟩
      exact hy ⟨_, Subtype.ext h.symm⟩
    · rintro _ ⟨q, hq, rfl⟩
      by_cases h : (⟨c (q.1.1, q.2), hcb _⟩ : ↥(boundary 3 M)ᶜ) ∈ range E
      · obtain ⟨p, hp⟩ := h
        have hp' : (E p : M) = c (q.1.1, q.2) := congrArg Subtype.val hp
        have hlt : Real.exp t₁ < p.2 := not_le.1 fun hle =>
          disjoint_left.1 hs₁ ⟨(p.1, p.2), ⟨mem_univ _, p.2.2, hle⟩, by
            simp [← hp']⟩ ⟨(q.1.1, q.2), hq, rfl⟩
        have h0 : 0 < p.2 := by exact_mod_cast (Real.exp_pos t₁).trans hlt
        exact Or.inl ⟨(p.1, Real.log p.2),
          (Real.lt_log_iff_exp_lt (by exact_mod_cast h0)).2 hlt, (line_log h0).trans hp'⟩
      · exact Or.inr ⟨_, h, rfl⟩
    · have hq : max t₁ t₂ < max t₁ t₂ + 1 := lt_add_one _
      exact ⟨_, h₃ ⟨((1, 1), max t₁ t₂ + 1), hq, rfl⟩, _, (le_max_left t₁ t₂).trans_lt hq, rfl⟩

end Manifold3.EndTorus
