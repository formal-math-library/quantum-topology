/-
Homotopic simple arcs of a closed surface with marked points are isotopic.
-/
import Canon.Lemmas.Checks.Proofs.SurfaceArcs
import Canon.Lemmas.MarkedSurface.SeveralArcs
import Canon.Lemmas.Surface.CurveGraph.GluedTriangulation
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Teichmuller.Penner.IsotopyArcs

/-!
# Homotopic arcs are isotopic

On a closed surface with marked points a simple arc between two different marked points, which
avoids the others, is determined up to isotopy by its homotopy class in the surface without the
marked points: a homotopy keeps the two cusps at the ends of a lift to the universal cover.

## Main results

* `MarkedSurface.not_cutsOutUnpuncturedPolygon_range`: such an arc bounds no disc.
* `MarkedSurface.ambientIsotopic_range_of_homotopy`: homotopic arcs are isotopic.
* `MarkedSurface.IsArcFamily.exists_isotopy_of_homotopy`: several disjoint arcs at once.
-/

open Set Topology Metric
open scoped Manifold ContDiff unitInterval

namespace MarkedSurface

variable {K : Type*} [TopologicalSpace K]

/-- On a surface without boundary an arc with two different ends cuts out no monogon or digon. -/
theorem not_cutsOutUnpuncturedPolygon_range [T2Space K] [ChartedSpace (EuclideanHalfSpace 2) K]
    {M : Finset K} (hb : (𝓡∂ 2).boundary K = ∅) {γ : I → K} (hγ : Continuous γ)
    (hi : Function.Injective γ) (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) :
    ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) M (range γ) := by
  rintro ⟨e, he, hei, hsub, hsup, hM⟩
  rw [hb, union_empty] at hsup
  let j : Circle → closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, by rw [mem_closedBall_zero_iff, z.norm_coe]⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hmem : ∀ z, e (j z) ∈ range γ := fun z =>
    hsup ⟨j z, mem_sphere_zero_iff_norm.2 z.norm_coe, rfl⟩
  have hend : ∀ x ∈ M, x ∈ range γ → ∃ z : closedBall (0 : ℂ) 1,
      ((z : ℂ) = 1 ∨ (z : ℂ) = -1) ∧ e z = x := by
    intro x hx hxγ
    obtain ⟨z, -, rfl⟩ := hsub hxγ
    exact ⟨z, (hM z hx).1, rfl⟩
  have hinj : ∀ z w, e (j z) = e (j w) → z = w := by
    intro z w h
    rcases hei _ _ h with h | ⟨-, h⟩
    · exact Subtype.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) h)
    · exfalso
      -- both ends of the arc are the value at the two vertices
      have key : ∀ v : closedBall (0 : ℂ) 1, ((v : ℂ) = 1 ∨ (v : ℂ) = -1) → e v = e (j z) := by
        intro v hv
        rcases h with ⟨hz, hw⟩ | ⟨hz, hw⟩ <;> rcases hv with hv | hv
        · exact congrArg e (Subtype.ext (hv.trans hz.symm))
        · exact (congrArg e (Subtype.ext (hv.trans hw.symm))).trans h.symm
        · exact (congrArg e (Subtype.ext (hv.trans hw.symm))).trans h.symm
        · exact congrArg e (Subtype.ext (hv.trans hz.symm))
      obtain ⟨a, ha, ha'⟩ := hend _ h0 ⟨0, rfl⟩
      obtain ⟨b, hb', hb''⟩ := hend _ h1 ⟨1, rfl⟩
      exact zero_ne_one (hi (ha'.symm.trans ((key a ha).trans ((key b hb').symm.trans hb''))))
  let f := (hγ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  refine Circle.not_injective_of_continuous (f := fun z => (f.symm ⟨e (j z), hmem z⟩ : ℝ))
    (continuous_subtype_val.comp (f.symm.continuous.comp ((he.comp hj).subtype_mk _)))
    fun z w h => ?_
  exact hinj z w (congrArg Subtype.val (f.symm.injective (Subtype.ext h)))

/-- **Homotopic simple arcs are isotopic.**  On a closed surface with marked points, at least three
if it is a sphere, let a homotopy keep the ends of an arc at marked points and the rest away from
them.  If it starts and ends with a simple arc with two different ends, then an isotopy of the
surface that fixes the marked points carries the one to the other. -/
theorem ambientIsotopic_range_of_homotopy {g : ℕ} (hK : Surface.IsOfType K g 0 0) {M : Set K}
    (hM : M.Finite) (h0 : 0 < M.ncard) (h2 : 2 < 2 * g + M.ncard) {F : I × I → K}
    (hF : Continuous F) (hF0 : ∀ s, F (s, 0) ∈ M) (hF1 : ∀ s, F (s, 1) ∈ M)
    (hint : ∀ s t, t ≠ 0 → t ≠ 1 → F (s, t) ∉ M) (hi0 : Function.Injective fun t => F (0, t))
    (hi1 : Function.Injective fun t => F (1, t)) :
    AmbientIsotopic M (range fun t => F (0, t)) (range fun t => F (1, t)) := by
  have := hK.t2Space
  have := hK.compactSpace
  obtain ⟨_⟩ := hK.nonempty_chartedSpace
  have hb : (𝓡∂ 2).boundary K = ∅ := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact hK.topManifold_boundary_eq_empty_iff.2 rfl
  lift M to Finset K using hM
  have hc := hK.compl_of_closed M.finite_toSet
  obtain ⟨E, T₀, -⟩ := hc.exists_idealTriangulation_glued h0 h2
  have := hc.connectedSpace
  obtain ⟨G, C, _, _, _, E', _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  obtain ⟨a, b, hab⟩ := Checks.SurfaceArcs.exists_isLiftedArc_of_homotopy T M.finite_toSet hF hF0
    hF1 hint
  have hsc : ∀ s, (Function.Injective fun t => F (s, t)) →
      IsSimpleArcCurve (𝓡∂ 2) M (range fun t => F (s, t)) := fun s hi =>
    ⟨⟨_, hF.comp (Continuous.prodMk_right s), rfl, hF0 s, hF1 s, fun _ _ h => Or.inl (hi h),
      fun t n0 n1 => ⟨hint s t n0 n1, hb ▸ notMem_empty _⟩⟩,
      not_cutsOutUnpuncturedPolygon_range hb (hF.comp (Continuous.prodMk_right s)) hi (hF0 s)
        (hF1 s)⟩
  have key : ∀ s, (Function.Injective fun t => F (s, t)) →
      HasCuspPair p cusp (range fun t => F (s, t)) s(a, b) := fun s hi => by
    obtain ⟨u, hu⟩ := hab s
    exact ⟨_, hF.comp (Continuous.prodMk_right s), rfl, hF0 s, hF1 s, fun _ _ h => Or.inl (hi h),
      fun t n0 n1 => ⟨hint s t n0 n1, hb ▸ notMem_empty _⟩, u, a, b, hu, rfl⟩
  obtain ⟨hi, hs, e⟩ := arcOrbit_eq_mk T ⟨hsc 0 hi0, rfl⟩ (key 0 hi0)
  obtain ⟨hi', hs', e'⟩ := arcOrbit_eq_mk T ⟨hsc 1 hi1, rfl⟩ (key 1 hi1)
  exact Arc.mk_eq_mk_iff.1 (arcOrbit_injective T (e.trans e'.symm))

/-- **Disjoint homotopic arcs are isotopic all at once.**  On a closed surface with marked points,
at least three if it is a sphere, let the arcs of a family be homotopic to those of another, each
with its ends fixed and the rest away from the marked points.  If no two arcs have the same ends,
one isotopy of the surface that fixes the marked points carries every arc to its partner. -/
theorem IsArcFamily.exists_isotopy_of_homotopy {κ : Type*} [Finite κ] {g : ℕ}
    (hK : Surface.IsOfType K g 0 0) {M : Set K} (hM : M.Finite) (h2 : 2 < 2 * g + M.ncard)
    {F : κ → I × I → K} (hF : ∀ i, Continuous (F i)) (hF0 : ∀ i s, F i (s, 0) ∈ M)
    (hF1 : ∀ i s, F i (s, 1) ∈ M) (hint : ∀ i s t, t ≠ 0 → t ≠ 1 → F i (s, t) ∉ M)
    (h : IsArcFamily M fun i t => F i (0, t)) (h' : IsArcFamily M fun i t => F i (1, t))
    (hends : ∀ i j, F i (0, 0) ∈ range (fun t => F j (0, t)) →
      F i (0, 1) ∈ range (fun t => F j (0, t)) → i = j) :
    ∃ H : I → K ≃ₜ K, Continuous (fun x : I × K => H x.1 x.2) ∧ H 0 = Homeomorph.refl K ∧
      (∀ t, ∀ x ∈ M, H t x = x) ∧
        ∀ i, H 1 '' range (fun t => F i (0, t)) = range fun t => F i (1, t) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => Homeomorph.refl K, continuous_snd, rfl, fun _ _ _ => rfl, fun i => hκ.elim i⟩
  have := hK.t2Space
  have := hK.compactSpace
  have := hK.connectedSpace
  obtain ⟨_⟩ := hK.nonempty_chartedSpace
  have hb : (𝓡∂ 2).boundary K = ∅ := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact hK.topManifold_boundary_eq_empty_iff.2 rfl
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hK
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl (Surface.standard g)))
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 2))
  have := e.isManifold_pullback (𝓡 2) ∞
  have := e.secondCountableTopology
  have h1 : 1 < M.ncard := (one_lt_ncard hM).2
    ⟨_, hF0 i₀ 0, _, hF1 i₀ 0, (h.injective i₀).ne zero_ne_one⟩
  have hconst : ∀ i, F i (1, 0) = F i (0, 0) ∧ F i (1, 1) = F i (0, 1) := fun i =>
    ⟨Checks.SurfaceArcs.eq_of_forall_mem_finite hM (f := fun s => F i (s, 0))
      ((hF i).comp (Continuous.prodMk_left 0)) (hF0 i) 1 0,
    Checks.SurfaceArcs.eq_of_forall_mem_finite hM (f := fun s => F i (s, 1))
      ((hF i).comp (Continuous.prodMk_left 1)) (hF1 i) 1 0⟩
  exact h.exists_isotopy (J := 𝓡 2) ⟨by simp, hM⟩ (fun x _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter]
      exact h1.ne') (fun i t _ _ => hb ▸ notMem_empty _) h' (fun i t _ _ => hb ▸ notMem_empty _)
    (fun i => ambientIsotopic_range_of_homotopy hK hM (by omega) h2 (hF i) (hF0 i) (hF1 i) (hint i)
      (h.injective i) (h'.injective i)) (fun i => (hconst i).1) (fun i => (hconst i).2) hends

end MarkedSurface
