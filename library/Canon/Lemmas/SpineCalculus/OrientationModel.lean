/-
Orientations of a manifold in any universe read on a smooth model in `Type`.
-/
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.LocalCycle

/-!
# Orientations on a smooth model

A `ℤ`-orientation passes along a homeomorphism, also between spaces in different universes, so
that corresponding relative cycles give the orientation together. On a `C¹` manifold it gives an
orientation of the tangent spaces, whose local cycles give back the `ℤ`-orientation.

## Main results

* `SpineCalculus.ofSimplex_univ_eq_relChainClass`: the class of a simplex as a class of a chain.
* `SpineCalculus.exists_rOrientation_transport`: the orientation along a homeomorphism.
* `SpineCalculus.exists_orientation_of_rOrientation`: the orientation of the tangent spaces.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace SpineCalculus

universe u v

/-- The class of a singular simplex modulo a subset is the class of its chain. -/
theorem ofSimplex_univ_eq_relChainClass {X : Type u} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    relativeHomology.ofSimplex ℤ (univ : Set X) S (subset_univ S) n s =
      relChainClass S n (Finsupp.single (SingularSimplex.ofMap s) 1) := by
  refine (dif_pos fun x => mem_univ (s x)).trans (congrArg (cycleClass ℤ _ n) ?_)
  rw [toRelativeChain_single, one_smul]
  rfl

/-- **An orientation along a homeomorphism.** A `ℤ`-orientation of `X` gives one of `Y` with
which a relative cycle at a point agrees exactly when its preimage does with the first. -/
theorem exists_rOrientation_transport {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y] {d : ℕ} (e : X ≃ₜ Y) (μ : TopManifold.ROrientation ℤ (d + 1) X) :
    ∃ ν : TopManifold.ROrientation ℤ (d + 1) Y, ∀ (x : X) (z : singularChain X (d + 1)),
      singularChainBoundary X (d + 1) z ∈ singularChainsIn X ({x}ᶜ : Set X) d →
        (relChainClass ({x}ᶜ : Set X) (d + 1) z = (μ.toFun x).val ↔
          relChainClass ({e x}ᶜ : Set Y) (d + 1) (singularChainTransport e (d + 1) z) =
            (ν.toFun (e x)).val) := by
  let f : C(X, Y) := e
  let g : C(Y, X) := e.symm
  have hf : ∀ A : Set Y, MapsTo f (e ⁻¹' A)ᶜ Aᶜ := fun A x hx => hx
  have hg : ∀ A : Set Y, MapsTo g Aᶜ (e ⁻¹' A)ᶜ := fun A y hy hy' =>
    hy (by simpa [g] using hy')
  have hgf : ∀ n (c : singularChain X n),
      singularChainTransport g n (singularChainTransport f n c) = c :=
    singularChainTransport_leftInverse e.symm_apply_apply
  have hfg : ∀ n (c : singularChain Y n),
      singularChainTransport f n (singularChainTransport g n c) = c :=
    singularChainTransport_leftInverse e.apply_symm_apply
  -- equal classes before and after are the same condition
  have key : ∀ (A : Set Y) (z z' : singularChain X (d + 1)),
      singularChainBoundary X (d + 1) z ∈ singularChainsIn X (e ⁻¹' A)ᶜ d →
      singularChainBoundary X (d + 1) z' ∈ singularChainsIn X (e ⁻¹' A)ᶜ d →
      (relChainClass (e ⁻¹' A)ᶜ (d + 1) z = relChainClass (e ⁻¹' A)ᶜ (d + 1) z' ↔
        relChainClass Aᶜ (d + 1) (singularChainTransport f (d + 1) z) =
          relChainClass Aᶜ (d + 1) (singularChainTransport f (d + 1) z')) := fun A z z' hz hz' => by
    refine ⟨fun h => relChainClass_eq_of_homologousRel (n := d + 1)
      (boundary_transport_mem (hf A) hz) ((homologousRel_of_relChainClass_eq hz hz' h).transport
        (hf A)), fun h => ?_⟩
    have h' := (homologousRel_of_relChainClass_eq (boundary_transport_mem (hf A) hz)
      (boundary_transport_mem (hf A) hz') h).transport (hg A)
    rw [hgf, hgf] at h'
    exact relChainClass_eq_of_homologousRel (n := d + 1) hz h'
  have hpre : ∀ x : X, e ⁻¹' ({e x} : Set Y) = {x} := fun x => Set.ext fun y => by simp
  choose z hzb hz using fun x : X =>
    exists_relChainClass_eq ({x}ᶜ : Set X) d (μ.toFun x).val
  let val := fun y : Y =>
    relChainClass ({y}ᶜ : Set Y) (d + 1) (singularChainTransport f (d + 1) (z (e.symm y)))
  have hspec : ∀ (x : X) (c : singularChain X (d + 1)),
      singularChainBoundary X (d + 1) c ∈ singularChainsIn X ({x}ᶜ : Set X) d →
        (relChainClass ({x}ᶜ : Set X) (d + 1) c = (μ.toFun x).val ↔
          relChainClass ({e x}ᶜ : Set Y) (d + 1) (singularChainTransport f (d + 1) c) =
            val (e x)) := fun x c hc => by
    have h := key {e x} c (z x) (by rwa [hpre]) (by rw [hpre]; exact hzb x)
    rw [hpre] at h
    simp only [val, e.symm_apply_apply]
    rw [← hz x]
    exact h
  have hgen : ∀ y, Submodule.span ℤ {val y} = ⊤ := fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    refine eq_top_iff.2 fun κ _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({e x}ᶜ : Set Y) d κ
    have hcg := boundary_transport_mem (hg {e x}) hc
    rw [hpre] at hcg
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 ((μ.toFun x).span_eq_top.symm ▸
      Submodule.mem_top : relChainClass ({x}ᶜ : Set X) (d + 1)
        (singularChainTransport g (d + 1) c) ∈ _)
    have hmz : singularChainBoundary X (d + 1) (m • z x) ∈ singularChainsIn X ({x}ᶜ : Set X) d := by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hzb x)
    have h := key {e x} (m • z x) (singularChainTransport g (d + 1) c) (by rwa [hpre])
      (by rwa [hpre])
    rw [hpre, hfg, map_smul] at h
    have hzf : singularChainBoundary Y (d + 1) (singularChainTransport f (d + 1) (z x)) ∈
        singularChainsIn Y ({e x}ᶜ : Set Y) d :=
      boundary_transport_mem (hf _) (by rw [hpre]; exact hzb x)
    refine ⟨m, ?_⟩
    simp only [val, e.symm_apply_apply]
    rw [← h.1 (by rw [relChainClass_zsmul (n := d + 1) (hzb x), hz x, ← hm]
                  exact (int_smul_eq_zsmul _ m _).symm),
      relChainClass_zsmul (n := d + 1) hzf]
    exact int_smul_eq_zsmul _ m _
  refine ⟨⟨fun y => ⟨val y, hgen y⟩, fun y => ?_⟩, hspec⟩
  obtain ⟨U, hU, hyU, κ, -, hκ⟩ := μ.locally_consistent (e.symm y)
  obtain ⟨w, hwb, rfl⟩ := exists_relChainClass_eq Uᶜ d κ
  have hUe : e ⁻¹' (e.symm ⁻¹' U) = U := Set.ext fun p => by simp
  have hfw := boundary_transport_mem (hf (e.symm ⁻¹' U)) (by rw [hUe]; exact hwb)
  have hres : ∀ p (hp : p ∈ e.symm ⁻¹' U),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) (d + 1)).hom
        (relChainClass (e.symm ⁻¹' U)ᶜ (d + 1) (singularChainTransport f (d + 1) w)) = val p := by
    intro p hp
    obtain ⟨x, rfl⟩ := e.surjective p
    have hx : x ∈ U := by simpa using hp
    rw [restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hp) hfw]
    refine (hspec x w (singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 hx)) d hwb)).1 ?_
    rw [← hκ x hx, restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hx) hwb]
  exact ⟨e.symm ⁻¹' U, hU.preimage e.symm.continuous, hyU, _,
    fun p hp => by rw [hres p hp]; exact hgen p, hres⟩

/-- **The orientation of the tangent spaces.** On a Hausdorff `C¹` manifold without boundary a
`ℤ`-orientation has an orientation of the tangent spaces whose local cycles have its classes,
which differ from their negatives. -/
theorem exists_orientation_of_rOrientation {M : Type} [TopologicalSpace M] [T2Space M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I 1 M] [BoundarylessManifold I M] {n : ℕ} (hn : finrank ℝ E = n) (hn0 : n ≠ 0)
    (ν : TopManifold.ROrientation ℤ n M) :
    ∃ o : Manifold.Orientation I M, ∀ x : M, -(ν.toFun x).val ≠ (ν.toFun x).val ∧
      ∀ z : singularChain M n, Manifold.IsLocalCycleAt o z x →
        relChainClass ({x}ᶜ : Set M) n z = (ν.toFun x).val := by
  subst hn
  obtain ⟨o, ho⟩ := Manifold.exists_orientation_of_isLocallyConsistent (I := I) hn0
    (fun x => (ν.toFun x).val) (fun x => (ν.toFun x).span_eq_top) fun x => by
      obtain ⟨U, hU, hxU, z, -, hz⟩ := ν.locally_consistent x
      exact ⟨U, hU, hxU, z, hz⟩
  refine ⟨o, fun x => ⟨Manifold.neg_ne_self_of_span_eq_top
    (BoundarylessManifold.isInteriorPoint (I := I)) (ν.toFun x).span_eq_top, fun z hz => ?_⟩⟩
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hz
  have hint : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hg := Manifold.continuousOn_extChartAt_symm_interior (I := I) x
  have ha : ∀ t, SingularSimplex.affine a t ∈ interior (extChartAt I x).target := fun t => by
    have h := Manifold.extChartAt_mem_interior_target ((extChartAt I x).map_target (hτ t).1)
      (BoundarylessManifold.isInteriorPoint (I := I))
    rwa [(extChartAt I x).right_inv (hτ t).1] at h
  have hτe : τ = affineSimplexOn hg a ha := by
    apply SingularSimplex.ext_toMap
    intro t
    rw [affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact (hτ t).2
  have hx0 : (extChartAt I x).symm (SingularSimplex.affine a t₀) = x := by
    rw [show SingularSimplex.affine a t₀ = extChartAt I x x from hp]
    exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hw' : ∀ i, b i = a i.succ - a 0 := fun i => hb i _ rfl
  have hbd := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg)
    (Manifold.injOn_extChartAt_symm_interior x) a ha b hw' c (A := {x})
    (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, hx0⟩)
  have hrel : relChainClass ({x}ᶜ : Set M) (finrank ℝ E) (Finsupp.single τ c) =
      relChainClass ({x}ᶜ : Set M) (finrank ℝ E) z :=
    relChainClass_eq_of_homologousRel (by rw [hτe]; exact hbd) ⟨w, u, hu, hw⟩
  have hcl := fun (ω : _root_.Orientation ℝ E (Fin (finrank ℝ E))) κ
      (h : HasSimplexClass hg x ω κ) (hω : b.orientation = ω) =>
    h.relChainClass_eq isOpen_interior (Manifold.injOn_extChartAt_symm_interior x) a ha t₀ ht₀
      hx0 b hw' hω
  rw [← hrel, hτe]
  rcases hor with ⟨hω, rfl⟩ | ⟨hω, rfl⟩
  · exact hcl _ _ (ho x) hω
  · have h1 := hcl _ _ ((ho x).neg rfl hn0 isOpen_interior
      (Manifold.injOn_extChartAt_symm_interior x)) hω
    have hbd1 := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg)
      (Manifold.injOn_extChartAt_symm_interior x) a ha b hw' 1 (A := {x})
      (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, hx0⟩)
    have e : Finsupp.single (affineSimplexOn hg a ha) (-1 : ℤ) =
        (-1 : ℤ) • Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, relChainClass_zsmul hbd1, h1, neg_one_zsmul, neg_neg]

end SpineCalculus

end
