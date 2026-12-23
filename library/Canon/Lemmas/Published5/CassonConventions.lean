/-
Every smooth Heegaard splitting of an integral homology sphere has orientations that follow Casson's
conventions.
-/
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.FloerAnalysis.BDC.SplittingGlue
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.DiscClassification

/-!
# Casson's conventions can be met

The group of an integral homology sphere is perfect, so by the theorem of van Kampen the first
homology of the Heegaard surface is the sum of those of the two handlebodies, up to torsion, and a
chart adapted to the splitting has a marking.  One marking orients the loci for all of them.

## Main results

* `Published5.exists_isCassonOrientation`: orientations that follow Casson's conventions.
-/

noncomputable section

open Set Matrix Metric
open Casson.IsCassonOrientation
open FarTopology.SkeinFloer.Splitting
open scoped Manifold ContDiff

namespace Published5

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ : Set M} {x₀ : M} {o : Manifold.Orientation (𝓡 3) M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

omit [T2Space M] in
/-- A chart adapted to a Heegaard splitting may be translated along the surface. -/
theorem isDiscChart_translate (h : IsDiscChart o H₁ H₂ χ) {c : EuclideanSpace ℝ (Fin 3)}
    (hc : c 2 = 0) : IsDiscChart o H₁ H₂ fun v => χ (v + c) := by
  refine ⟨h.1.comp (Homeomorph.addRight c).isOpenEmbedding, fun v => ?_, fun v => ?_,
    fun v hv => ?_⟩
  · rw [h.2.1]
    simp [hc]
  · rw [h.2.2.1]
    simp [hc]
  · obtain ⟨h1, h2⟩ := h.2.2.2 (v + c) (by simpa [hc] using hv)
    have ht : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v + c) v :=
      (contDiff_id.add contDiff_const).contMDiff v
    refine ⟨h1.comp v ht, Manifold.Orientation.PreservesAt.comp h2 ?_
      (h1.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))⟩
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, fderiv_add_const, fderiv_fun_id]
    have h1 : (fun j : Fin 3 => (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single j (1 : ℝ))) = ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext j
      simp
    rw [h1, Module.Basis.det_self]
    exact one_pos

omit [T2Space M] in
/-- An adapted chart can be chosen with its unit disc off a given point of the surface. -/
theorem exists_isDiscChart_mem_puncturedSurface (h : IsDiscChart o H₁ H₂ χ)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsDiscChart o H₁ H₂ ψ ∧ x₀ ∈ puncturedSurface H₁ H₂ ψ := by
  by_cases hx : x₀ ∈ range χ
  · obtain ⟨b, rfl⟩ := hx
    have hb : b 2 = 0 := le_antisymm ((h.2.1 b).1 hx₀.1) ((h.2.2.1 b).1 hx₀.2)
    refine ⟨_, isDiscChart_translate h (c := b + !₂[2, 0, 0]) (by simp [hb]), hx₀, ?_⟩
    rintro ⟨w, ⟨-, hw⟩, hwb⟩
    have e : w + (b + !₂[2, 0, 0]) = b := h.1.injective hwb
    have e0 : w 0 = -2 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      simp at this
      linarith
    have := PiLp.norm_apply_le w 0
    rw [e0] at this
    norm_num at this
    linarith
  · exact ⟨χ, h, hx₀, fun ⟨w, _, hw⟩ => hx ⟨w, hw⟩⟩

/-- The punctured surface of an adapted chart of a splitting of genus zero is a disc. -/
theorem simplyConnectedSpace_puncturedSurface (hs : Manifold3.IsHeegaardSplitting 0 H₁ H₂)
    (hχ : IsDiscChart o H₁ H₂ χ) : SimplyConnectedSpace ↥(puncturedSurface H₁ H₂ χ) := by
  obtain ⟨D, hD, -, hmem⟩ := Casson.exists_surfaceDisc hχ
  obtain ⟨Φ⟩ := hs.nonempty_homeomorph_inter_standard
  let U : Set (Surface.standard 0) :=
    ((⋃ _j : Fin 1, (fun v => Φ (D v)) '' ball 0 1) ∪ ((∅ : Finset (Surface.standard 0)) : Set _))ᶜ
  have hU : ∀ x : ↥(H₁ ∩ H₂), Φ x ∈ U ↔ (x : M) ∈ puncturedSurface H₁ H₂ χ := fun x => by
    rw [← hmem]
    simp [U]
  let e : ↥(puncturedSurface H₁ H₂ χ) ≃ₜ ↥U :=
    { toFun := fun x => ⟨Φ ⟨x, x.2.1⟩, (hU _).2 x.2⟩
      invFun := fun y => ⟨Φ.symm y, (hU _).1 (by rw [Φ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hT : Surface.IsOfType ↥(puncturedSurface H₁ H₂ χ) 0 1 0 :=
    ⟨fun _ v => Φ (D v), ∅, fun _ => Φ.isOpenEmbedding.comp hD,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl, ⟨e⟩⟩
  obtain ⟨e⟩ := hT.nonempty_homeomorph_closedBall
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := e.contractibleSpace
  infer_instance

/-- A splitting of genus zero has a marking, because all groups are trivial. -/
theorem exists_isMarking_genus_zero (hs : Manifold3.IsHeegaardSplitting 0 H₁ H₂)
    (hχ : IsDiscChart o H₁ H₂ χ) (hx₀ : x₀ ∈ H₁ ∩ H₂) (hP : x₀ ∈ puncturedSurface H₁ H₂ χ) :
    ∃ (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ χ)))
      (c : FreeGroupBasis (Fin (2 * 0)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ χ) ⟨x₀, hP⟩))
      (x₁ : FreeGroupBasis (Fin 0) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin 0) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ χ hP ℓ c x₁ x₂ ∧
        SU2Rep.IsStandardGenerators
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ χ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (evenTerms c i))
          (fun i => FundamentalGroup.map
            (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
              C(↥(puncturedSurface H₁ H₂ χ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (oddTerms c i)) := by
  obtain ⟨ℓ, hℓ⟩ := Casson.exists_loop_eq_boundaryLoop hχ
  have := simplyConnectedSpace_puncturedSurface hs hχ
  have : SimplyConnectedSpace ↥(H₁ ∩ H₂) := by
    obtain ⟨Φ⟩ := hs.nonempty_homeomorph_inter_standard
    have : SimplyConnectedSpace (Surface.standard 0) := by
      rw [Surface.standard_zero_eq_sphere]
      exact EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
    exact Φ.toHomotopyEquiv.simplyConnectedSpace
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  have basis : ∀ (ι G : Type _) [Group G] [IsEmpty ι] [Subsingleton G],
      Nonempty (FreeGroupBasis ι G) := fun ι G _ _ _ =>
    haveI : Unique G := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    ⟨FreeGroupBasis.ofRepr MulEquiv.ofUnique⟩
  have : Subsingleton (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) :=
    (surjective_map_surface_fst hs ⟨x₀, hx₀⟩).subsingleton
  have : Subsingleton (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) :=
    (surjective_map_surface_snd hs ⟨x₀, hx₀⟩).subsingleton
  obtain ⟨c⟩ := basis (Fin (2 * 0)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ χ) ⟨x₀, hP⟩)
  obtain ⟨x₁⟩ := basis (Fin 0) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)
  obtain ⟨x₂⟩ := basis (Fin 0) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)
  refine ⟨ℓ, c, x₁, x₂, ⟨hχ, hℓ, ⟨PathConnectedSpace.somePath _ _, Subsingleton.elim _ _⟩, ?_⟩,
    Casson.isStandardGenerators_of_ker_eq _ _ (fun _ => ⟨1, Subsingleton.elim _ _⟩)
      (Subgroup.ext fun a => ?_)⟩
  · unfold IsPositiveBasis
    rw [Matrix.det_isEmpty]
    exact one_pos
  · rw [Subsingleton.elim a 1]
    exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Homomorphisms of the groups of the two pieces to a commutative group which agree on the surface
are trivial, when the group of the space is perfect. -/
theorem eq_one_of_perfect {A : Type*} [CommGroup A] (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hπ : commutator (FundamentalGroup M x₀) = ⊤) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* A) (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* A)
    (hf : f₁.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩ :
          C(↥(H₁ ∩ H₂), ↥H₁)) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map
        (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(H₁ ∩ H₂), ↥H₂)) ⟨x₀, hx₀⟩)) : f₁ = 1 ∧ f₂ = 1 := by
  obtain ⟨F, rfl, rfl⟩ := FloerAnalysis.BDC.exists_monoidHom_of_agree hs hx₀ f₁ f₂ hf
  have hF : F = 1 := MonoidHom.ext fun a =>
    Abelianization.commutator_subset_ker F (hπ ▸ Subgroup.mem_top a)
  rw [hF]
  exact ⟨rfl, rfl⟩

/-- **Casson's conventions can be met** for every Heegaard splitting of an integral homology sphere
whose surface is covered by adapted charts. -/
theorem exists_isCassonOrientation (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (hcov : ∀ x ∈ H₁ ∩ H₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M,
      IsDiscChart o H₁ H₂ χ ∧ x ∈ Set.range χ)
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ o₁ o₂ oS, Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS := by
  obtain ⟨χ, hχ, -⟩ := hcov x₀ hx₀
  obtain ⟨ψ, hψ, hP⟩ := exists_isDiscChart_mem_puncturedSurface hχ hx₀
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨ℓ, c, x₁, x₂, hm, hstd⟩ := exists_isMarking_genus_zero hs hψ hx₀ hP
    exact Casson.exists_isCassonOrientation_of_marking hM hs hcov hm hstd
  · have hπ := InstantonFloer.Closed.commutator_eq_top_of_isIntegralHomologySphere hM x₀
    obtain ⟨ℓ, c, x₁, x₂, hm, hstd⟩ := Casson.exists_isMarking_of_forall_eq_one hs hg hψ hx₀ hP
      (eq_one_of_perfect hs hπ hx₀)
    exact Casson.exists_isCassonOrientation_of_marking hM hs hcov hm hstd

end Published5
