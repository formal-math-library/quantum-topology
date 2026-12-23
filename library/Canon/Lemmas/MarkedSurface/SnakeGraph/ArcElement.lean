/-
The element of an arc of a bordered surface and its snake graph.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.ClusterArcCorrespondence
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingVariable
import Canon.Lemmas.MarkedSurface.SnakeGraph.PrincipalSum

/-!
# The element of an arc and its snake graph

Every arc of a bordered surface has an element of the field of a surface cluster algebra: for an arc
that is a plain tagged arc it is its cluster variable, and for a loop around a puncture it is the
product of the variables of the enclosed radius plain and notched at the puncture. The snake graph
sum is that element for all arcs alike.

## Main results

* `MarkedSurface.exists_arcElement`: the elements of the arcs.
-/

open Set Function Cluster ClusterAlgebra FareySet FurtherTheory.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

/-- **The elements of the arcs.** Every arc has an element: its cluster variable if it is a plain
tagged arc, the product of the variables of the enclosed arc plain and notched if it is a loop
around a puncture. For an arc of the triangulation it is the weight, and for any other arc the sum
over the perfect matchings of the snake graph, divided by the crossed weights and the auxiliary
sum. -/
theorem exists_arcElement (hS : IsBordered o M) (R : Realisation o T) {P F : Type*}
    [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB₀ : S₀.B = R.matrix) : ∃ V : Arc (𝓡∂ 2) M → F,
      (∀ φ, IsClusterArcCorrespondence T S₀ φ → (∀ z, (φ z).notched = ∅ → z.1 = V (φ z).arc) ∧
        ∀ (ℓ r : Arc (𝓡∂ 2) M) (q : S), ℓ.IsEnclosingLoop r q →
          ∃ z z', (φ z).arc = r ∧ (φ z).notched = ∅ ∧ (φ z').arc = r ∧ (φ z').notched = {q} ∧
            V ℓ = z.1 * z'.1) ∧
      (∀ i, V (T i) = arcWeight T S₀.x i) ∧
      ∀ γ ∉ range T, ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d),
        c.IsCrossingSequence γ → ∀ Pmin, c.IsMinimalMatching Pmin →
          ∀ J : Finset c.SnakeEdge → Finset (Fin d),
            (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
            ∃ s : P, (s : WithZero P) = ∑ Q ∈ c.perfectMatchings,
                ((∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j) : P) : WithZero P) ∧
              (IsTropicalSemifield S₀.y → s = 1) ∧
              SemifieldSeed.coeff s * (∏ j, arcWeight T S₀.x (c.label j)) * V γ =
                ∑ Q ∈ c.perfectMatchings,
                  SemifieldSeed.coeff (∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j)) *
                    c.matchingWeight (arcWeight T S₀.x) Q := by
  classical
  obtain ⟨hT, hTri⟩ := R.isIdealTriangulation
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, hR, hseed, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  refine ⟨fun γ => Mod.arcVar Ev ∅ (arcOrbit L γ), fun φ hφ => ⟨fun z hz => ?_,
    fun ℓ r q hq => ?_⟩, fun i => ?_, fun γ hnot d c hc Pmin hmin J hJ => ?_⟩
  · exact (hφ.eq_taggedVar L hR hco hseed z).trans (congrArg (Mod.arcVar Ev · _)
      (show markedPoint L ⁻¹' (φ z).notched = ∅ by rw [hz, preimage_empty]))
  · obtain ⟨q, rfl, hl⟩ := (isEnclosingLoop_iff L).1 hq
    have hr : ¬ r.CutsOutOncePuncturedMonogon := fun h => by
      obtain ⟨a, q', h⟩ := (cutsOutOncePuncturedMonogon_iff L).1 h
      exact ArcSystem.not_isEnclosing_of_isLoop (S := L.arcSystem hι) hl ⟨a, q', h⟩
    obtain ⟨z, -, hz⟩ := hφ.bijOn.surjOn
      (show (⟨r, ∅, empty_subset _, hr⟩ : TaggedArc (𝓡∂ 2) M) ∈ _ from fun _ _ => rfl)
    obtain ⟨z', -, hz'⟩ := hφ.bijOn.surjOn (show (⟨r, {markedPoint L q}, singleton_subset_iff.2
        ⟨hq.1, (isPuncture_markedPoint_iff L q).2 hl.ends_eq.1⟩, hr⟩ : TaggedArc (𝓡∂ 2) M) ∈ _ from
      fun _ hM => by
        have := L.subsingleton_cuspOrbit fun a ha b hb => Finset.card_le_one.1 hM.le a ha b hb
        exact (not_isLoopAround_of_subsingleton _ _ q hl).elim)
    refine ⟨z, z', by rw [hz], by rw [hz], by rw [hz'], by rw [hz'], ?_⟩
    rw [hφ.eq_taggedVar L hR hco hseed z, hφ.eq_taggedVar L hR hco hseed z', hz, hz']
    refine (hR.arcVar_mul_arcVar ∅ hl).symm.trans (congrArg₂ (· * ·) ?_ ?_)
    · exact congrArg (Mod.arcVar Ev · _) preimage_empty.symm
    · refine congrArg (Mod.arcVar Ev · _) (Set.ext fun q' => ?_)
      simp [Set.mem_symmDiff, taggedOrbit, (markedPoint_injective L).eq_iff]
  · have hcl : ∀ j, S₀.x j =
        Mod.taggedVar Ev (((L.arcSystem hι).tag (arcOrbit L (T j))).toggle ∅) := fun j => by
      rw [ArcSystem.Tagged.toggle_empty]
      exact congrFun hseed.cluster_eq j
    rw [arcWeight_eq_mul_prod L T S₀.x i]
    by_cases h : (L.arcSystem hι).IsEnclosing (arcOrbit L (T i))
    · obtain ⟨a, q, hl⟩ := h
      obtain ⟨j, rfl⟩ := (hY.enclosed (S := L.arcSystem hι) hl (mem_range_self i)).1
      rw [Finset.prod_eq_single_of_mem j (by simpa using ⟨q, hl⟩) fun k hk hkj => ?_, hcl i, hcl j,
        Farey.CuspModel.taggedVar_of_isLoopAround hl, Farey.CuspModel.taggedVar_of_not_isEnclosing
          (ArcSystem.not_isEnclosing_of_isLoop (S := L.arcSystem hι) hl), mul_comm]
      · exact (hR.arcVar_mul_arcVar ∅ hl).symm
      · obtain ⟨q', hk⟩ := (Finset.mem_filter.1 hk).2
        exact absurd (hT (arcOrbit_injective L ((L.arcSystem hι).eq_of_isLoop hk hl).1)) hkj
    · rw [Finset.filter_false_of_mem fun k _ ⟨q, hk⟩ => h ⟨_, q, hk⟩, Finset.prod_empty, mul_one,
        hcl, Farey.CuspModel.taggedVar_of_not_isEnclosing h]
  · have hd : 0 < d := hc.one_le hnot
    -- the element is that of the ends of the strip
    obtain ⟨a, b, -, hab, hvar⟩ := hc.exists_clusterVar_eq_strip Mod Ev hnot hd hπ hL
    have hV' : Mod.arcVar Ev ∅ (arcOrbit L γ) = Mod.clusterVar Ev (a, false) (b, false) := by
      have h0 : ∀ c : C, Farey.mark (∅ : Set (CuspOrbit C G)) c = (c, false) := fun c => by
        simp [Farey.mark]
      rw [Mod.arcVar_eq Ev _ hab.symm, Farey.CuspModel.pairVar_mk, h0, h0]
    beta_reduce
    rw [hV', hvar]
    -- the values of the darts
    have hxv : ∀ e, Ev.toF ((Farey.sideChart (R.triangulation :
        Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
        (Sum.elim some fun _ => none)).x e) =
        Sum.elim (arcWeight T S₀.x) (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
      have h := hx e
      simp only [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
      refine h.trans ?_
      rcases R.triangulation.side e.1 e.2 with i | i
      · exact (arcWeight_eq_mul_prod L T S₀.x i).symm
      · rfl
    have hyv : ∀ e, Ev.toP ((Farey.sideChart (R.triangulation :
        Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
        (Sum.elim some fun _ => none)).y e) =
        Sum.elim (arcCoefficient T S₀.y) (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
      refine (hy e).trans ?_
      rcases R.triangulation.side e.1 e.2 with i | i
      · exact (arcCoefficient_eq_div_prod L T S₀.y i).symm
      · rfl
    have hglue := fun j => Farey.partner_eq_of_glued (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
    obtain ⟨s, hs, hsum⟩ := c.exists_sum_eq_mul_clusterVar Ev hd rfl hglue hxv hyv hmin J hJ
    rw [hco] at hsum
    exact ⟨s, hs, fun hy' => hc.sum_eq_one hnot hd hπ hL hV hι hT hy' hglue hmin hJ hs, hsum⟩

end MarkedSurface

end
