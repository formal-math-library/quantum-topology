/-
Classes of the first cohomology that extend over a link.
-/
import Canon.Lemmas.BranchedCover.FlatRemoval
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian
import Canon.RelativeModular.Spherical.StateSum.Proofs.TameLink

/-!
# Classes that extend over a link

Let `L` be a tame link in a connected 3-manifold `M`.  Restriction from `M` to the complement of `L`
is injective on first cohomology, and a class on the complement extends over `M` exactly when it
vanishes on the meridians of `L`.  So a class on the complement that vanishes on the meridians is
the same as a class of `M`.

## Main results

* `QuantumHyperbolic.IsTameLink.injective_map_compl_and_exists_iff`
* `RelativeModular.injective_restrict_and_exists_iff`: the link of an H-triangulation.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace BranchedCover.FlatChart

variable {M : Type*} [TopologicalSpace M] {B : Set M}

/-- Every point of the set in a flat chart has small open neighbourhoods that stay connected when
the set is removed. -/
theorem exists_isOpen_isPreconnected_diff (c : FlatChart M B) {b : M} (hb : b ∈ B)
    (hbc : b ∈ c.source) {V : Set M} (hV : V ∈ 𝓝 b) :
    ∃ U ⊆ V, IsOpen U ∧ b ∈ U ∧ (U \ B).Nonempty ∧ IsPreconnected (U \ B) := by
  let g : ℂ × ℝ → M := fun q => c.toHomeomorph.symm q
  have hg : IsOpenEmbedding g :=
    c.isOpen_source.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.symm.isOpenEmbedding
  have hgB : ∀ q, g q ∈ B ↔ q.1 = 0 := fun q => by
    rw [c.mem_iff, Homeomorph.apply_symm_apply]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, g (0, s) = b := by
    refine ⟨(c.toHomeomorph ⟨b, hbc⟩).2, ?_⟩
    have h := (c.mem_iff ⟨b, hbc⟩).1 hb
    change (c.toHomeomorph.symm (0, _) : M) = b
    rw [← h]
    exact congrArg Subtype.val (c.toHomeomorph.symm_apply_apply _)
  subst hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hg.continuous.continuousAt hV)
  have hdiff : g '' Metric.ball ((0 : ℂ), s) ε \ B =
      g '' (Metric.ball ((0 : ℂ), s) ε \ {x : ℂ × ℝ | x.1 = 0}) := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, ⟨hq, fun h => hx ((hgB q).2 h)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, fun h => hq0 ((hgB q).1 h)⟩
  refine ⟨g '' Metric.ball ((0 : ℂ), s) ε, image_subset_iff.2 hsub,
    hg.isOpenMap _ Metric.isOpen_ball, ⟨_, Metric.mem_ball_self hε, rfl⟩, ?_, ?_⟩
  · rw [hdiff]
    refine ⟨_, ((ε / 2 : ℝ), s), ⟨?_, ?_⟩, rfl⟩
    · rw [← ball_prod_same]
      refine ⟨?_, Metric.mem_ball_self hε⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · exact fun h => by
        have := Complex.ofReal_eq_zero.1 (show ((ε / 2 : ℝ) : ℂ) = 0 from h)
        linarith
  · rw [hdiff]
    exact (isPreconnected_ball_diff_axis s ε).image g hg.continuous.continuousOn

/-- A closed set that has flat charts does not disconnect a connected space. -/
theorem isConnected_compl [ConnectedSpace M] (hB : IsClosed B)
    (h : ∀ b ∈ B, ∃ c : FlatChart M B, b ∈ c.source) : IsConnected Bᶜ := by
  refine ⟨?_, isPreconnected_compl_of_forall_exists_isPreconnected_diff hB fun b hb V hV => ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty M)
    by_cases hx : x ∈ B
    · obtain ⟨c, hc⟩ := h x hx
      obtain ⟨U, -, -, -, hne, -⟩ := c.exists_isOpen_isPreconnected_diff hx hc Filter.univ_mem
      exact hne.mono fun y hy => hy.2
    · exact ⟨x, hx⟩
  · obtain ⟨c, hc⟩ := h b hb
    exact c.exists_isOpen_isPreconnected_diff hb hc hV

end BranchedCover.FlatChart

namespace QuantumHyperbolic.IsTameLink

open BranchedCover

variable {M : Type*} [TopologicalSpace M]

/-- An open tube about a circle is, away from one of its fibres, a chart in which the link is the
axis. -/
theorem exists_chart {L : Set M} {σ : Circle × ℂ → M} (hσ : IsOpenEmbedding σ)
    (hL : ∀ p, σ p ∈ L ↔ p.2 = 0) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph M (ℂ × ℝ), e.target = univ ∧
      (∀ z ∈ e.source, z ∈ L ↔ (e z).1 = 0) ∧
      e.source = range fun q : ℂ × ℝ => σ (Circle.exp (t + 2 * Real.arctan q.2), q.1) := by
  let k : ℂ × ℝ → Circle × ℂ := fun q => (Circle.exp (t + 2 * Real.arctan q.2), q.1)
  have h1 : IsOpenMap fun r : ℝ => Circle.exp (t + 2 * Real.arctan r) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp (isOpenMap_add_two_mul_arctan t)
  have h2 : IsOpenMap (Prod.map (fun r : ℝ => Circle.exp (t + 2 * Real.arctan r)) (id : ℂ → ℂ)) :=
    h1.prodMap IsOpenMap.id
  have h3 : IsOpenMap (Prod.map (fun r : ℝ => Circle.exp (t + 2 * Real.arctan r)) (id : ℂ → ℂ) ∘
      Prod.swap) := h2.comp (Homeomorph.prodComm ℂ ℝ).isOpenMap
  have hinj : Function.Injective k := fun a b h => by
    refine Prod.ext (congrArg Prod.snd h) (Real.arctan_injective ?_)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have ha := Real.arctan_mem_Ioo a.2
    have hb := Real.arctan_mem_Ioo b.2
    have hπ := Real.pi_pos
    have h0 : n = 0 := by
      by_contra hn0
      rcases Int.lt_or_gt_of_ne hn0 with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [ha.1, ha.2, hb.1, hb.2]
    rw [h0] at hn
    push_cast at hn
    linarith
  have hk : IsOpenEmbedding k := .of_continuous_injective_isOpenMap (by fun_prop) hinj h3
  let e := ((hσ.comp hk).toOpenPartialHomeomorph (σ ∘ k)).symm
  refine ⟨e, rfl, fun z hz => ?_, image_univ⟩
  have hgz : σ (k (e z)) = z := e.left_inv hz
  exact (iff_of_eq (congrArg (· ∈ L) hgz.symm)).trans (hL _)

/-- A tame link is covered by finitely many flat charts. -/
theorem exists_flatCharts [T2Space M] {L : Set M} (hL : IsTameLink L) :
    ∃ (k : ℕ) (e : Fin k × Bool → OpenPartialHomeomorph M (ℂ × ℝ)), (∀ j, (e j).target = univ) ∧
      (∀ j, ∀ z ∈ (e j).source, z ∈ L ↔ (e j z).1 = 0) ∧ L ⊆ ⋃ j, (e j).source := by
  obtain ⟨k, σ, hσ, hd, rfl⟩ := hL.exists_openTubes
  have hmem : ∀ i p, σ i p ∈ (⋃ i, σ i '' {p | p.2 = 0}) ↔ p.2 = 0 := fun i p => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h
    rcases eq_or_ne i j with rfl | hij
    · exact (hσ i).injective hqp ▸ hq
    · exact (disjoint_left.1 (hd hij) ⟨p, rfl⟩ ⟨q, hqp⟩).elim
  choose e ht he hs using fun j : Fin k × Bool =>
    exists_chart (hσ j.1) (hmem j.1) (if j.2 then 0 else Real.pi)
  refine ⟨k, e, ht, he, fun x hx => ?_⟩
  obtain ⟨i, ⟨z, w⟩, rfl : w = 0, rfl⟩ := mem_iUnion.1 hx
  rcases eq_or_ne (Complex.arg z) Real.pi with h | h
  · refine mem_iUnion.2 ⟨(i, false), (hs _).symm.subset ⟨(0, 0), ?_⟩⟩
    simp only [Bool.false_eq_true, if_false, Real.arctan_zero, mul_zero, add_zero]
    rw [← h, Circle.exp_arg]
  · refine mem_iUnion.2 ⟨(i, true), (hs _).symm.subset ⟨(0, Real.tan (Complex.arg z / 2)), ?_⟩⟩
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi z) h
    simp only [if_true, zero_add]
    rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- **Classes on the complement of a link.**  Let `L` be a tame link in a connected 3-manifold `M`.
Restriction to the complement of `L` is injective on first cohomology, and a class on the complement
extends over `M` exactly when it vanishes on the meridians of `L`. -/
theorem injective_map_compl_and_exists_iff [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Set M} (hL : IsTameLink L) (A : Type*)
    [AddCommGroup A] :
    Function.Injective
        (singularCohomologyB.map ℤ A 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, M))) ∧
      ∀ ψ : singularCohomologyB ℤ ↥Lᶜ A 1,
        (∃ φ, singularCohomologyB.map ℤ A 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, M)) φ =
          ψ) ↔
        ∀ (x : ↥Lᶜ) (μ : Path x x),
          IsMeridianAt L (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) →
            singularCohomologyB.evalLoop ℤ A μ ψ = 0 := by
  have hLc : IsClosed L := by
    obtain ⟨k, σ, hσ, -, rfl⟩ := hL.exists_openTubes
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    have : σ i '' {p | p.2 = 0} = range fun z : Circle => σ i (z, 0) := by
      ext x
      exact ⟨fun ⟨⟨z, w⟩, hw, hx⟩ => ⟨z, hx ▸ congrArg (σ i) (Prod.ext rfl (Eq.symm hw))⟩,
        fun ⟨z, hx⟩ => ⟨(z, 0), rfl, hx⟩⟩
    rw [this]
    exact isCompact_range ((hσ i).continuous.comp (by fun_prop))
  obtain ⟨k, e, ht, he, hcov⟩ := hL.exists_flatCharts
  let c : Fin k × Bool → FlatChart M L := fun j => (e j).toFlatChart (ht j) (he j)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : PathConnectedSpace ↥Lᶜ := isPathConnected_iff_pathConnectedSpace.1
    (hLc.isOpen_compl.isConnected_iff_isPathConnected.1 (FlatChart.isConnected_compl hLc
      fun b hb => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hb)
        exact ⟨c j, hj⟩))
  let i : C(↥Lᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨fun φ φ' h => ?_, fun ψ => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨y₀⟩ : Nonempty ↥Lᶜ := inferInstance
    obtain ⟨hs, -⟩ := FlatChart.surjective_map_and_ker_map hLc c hcov y₀ fun _ =>
      PathConnectedSpace.somePath _ _
    refine (singularCohomologyOneEquivHom ℤ M A (i y₀)).injective (AddMonoidHom.ext fun g => ?_)
    obtain ⟨g, rfl⟩ := hs g.toMul
    have := congrArg (fun f => singularCohomologyOneEquivHom ℤ ↥Lᶜ A y₀ f (Additive.ofMul g)) h
    simp only [singularCohomologyOneEquivHom_map] at this
    exact this
  · rintro ⟨φ, rfl⟩ x μ hμ
    obtain ⟨c', γ, hγ⟩ := hμ.exists_flatChart
    obtain ⟨-, hk⟩ := FlatChart.surjective_map_and_ker_map (J := Option (Fin k × Bool)) hLc
      (fun j => j.elim c' c) (hcov.trans (iUnion_subset fun j => subset_iUnion_of_subset (some j)
        subset_rfl)) x fun j => j.rec γ fun _ => PathConnectedSpace.somePath _ _
    have h1 : FundamentalGroup.map i x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = 1 := by
      rw [← MonoidHom.mem_ker, hk, ← hγ]
      exact Subgroup.subset_normalClosure ⟨none, rfl⟩
    have h2 := singularCohomologyB.evalLoop_eq_equivHom x (singularCohomologyB.map ℤ A 1 i φ) μ
      (Path.refl x)
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl, singularCohomologyOneEquivHom_map]
      at h2
    refine h2.trans ((congrArg (singularCohomologyOneEquivHom ℤ M A (i x) φ)
      (congrArg Additive.ofMul h1)).trans (map_zero _))
  · obtain ⟨y₀⟩ : Nonempty ↥Lᶜ := inferInstance
    obtain ⟨hs, hk⟩ := FlatChart.surjective_map_and_ker_map hLc c hcov y₀ fun _ =>
      PathConnectedSpace.somePath _ _
    let f := AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ ↥Lᶜ A y₀ ψ)
    have hf : (FundamentalGroup.map i y₀).ker ≤ f.ker := by
      rw [hk]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      have h1 := h _ (c j).meridian ⟨e j, _, (c j).meridian, Path.refl _, ht j, he j,
        fun s => (e j).coe_toFlatChart_meridian (ht j) (he j) s,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
      rw [singularCohomologyB.evalLoop_eq_equivHom y₀ ψ _ (PathConnectedSpace.somePath _ _)] at h1
      exact h1
    let F := MonoidHom.liftOfSurjective (FundamentalGroup.map i y₀) hs ⟨f, hf⟩
    refine ⟨(singularCohomologyOneEquivHom ℤ M A (i y₀)).symm
      (AddMonoidHom.toMultiplicativeRight.symm F),
      (singularCohomologyOneEquivHom ℤ ↥Lᶜ A y₀).injective ?_⟩
    rw [singularCohomologyOneEquivHom_map, LinearEquiv.apply_symm_apply]
    refine AddMonoidHom.ext fun g => ?_
    exact congrArg Multiplicative.toAdd (MonoidHom.liftOfRightInverse_comp_apply
      (FundamentalGroup.map i y₀) _ (Function.rightInverse_surjInv hs) ⟨f, hf⟩ g.toMul)

end QuantumHyperbolic.IsTameLink

namespace RelativeModular

open QuantumHyperbolic SpineCalculus TuraevViro

/-- **The class of a state sum.**  Let `L` be the link of an H-triangulation of a closed connected
oriented 3-manifold `M`.  A class of `H¹(M ∖ L; G)` that vanishes on the meridians of `L` is the
same as a class of `H¹(M; G)`: restriction is injective, and its image consists of these classes. -/
theorem injective_restrict_and_exists_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] (o : Manifold.Orientation (𝓡 3) M) {L : Set M} (H : HTriangulation M L)
    (G : Type*) [AddCommGroup G] :
    Function.Injective
        (singularCohomologyB.map ℤ G 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, M))) ∧
      ∀ ψ : singularCohomologyB ℤ ↥Lᶜ G 1,
        (∃ φ, singularCohomologyB.map ℤ G 1 (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Lᶜ, M)) φ =
          ψ) ↔
        ∀ (x : ↥Lᶜ) (μ : Path x x),
          IsMeridianAt L (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) →
            singularCohomologyB.evalLoop ℤ G μ ψ = 0 := by
  obtain ⟨μ⟩ := nonempty_rOrientation o
  exact (HTriangulation.isTameLink μ H).injective_map_compl_and_exists_iff G

end RelativeModular

end
