/-
The intersection form of a bordered surface in a basis in which the boundary is the relator.
-/
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Surface.BoundaryDuality
import Canon.Lemmas.Surface.CircleBoundedChain
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# The symplectic intersection form of a surface with one boundary circle

On a smooth compact oriented surface whose boundary circle is the surface relator in free
generators of the fundamental group, two fundamental cycles differ by a boundary and a chain in
the boundary: modulo the circle each is a multiple of a chain bounded by it, and at an interior
point the two multiples agree.  So there is exactly one intersection form, and it is a sign times
the symplectic form on the classes of the generators.

## Main results

* `Surface.IsOfType.exists_symplectic_isHomologyIntersectionForm`
* `Surface.IsOfType.exists_boundaryFrame`
-/

open CategoryTheory AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A fundamental cycle of a manifold with an interior point is, modulo the boundary, at most a
unit multiple of another chain. -/
private theorem IsFundamentalCycle.mul_self_eq_one {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [T2Space M] {o : Orientation I M} {μ : singularChain M 2}
    (hμ : IsFundamentalCycle o μ) {x : M} (hx : I.IsInteriorPoint x) {B : Set M}
    (hxB : x ∉ B) (hμB : singularChainBoundary M 2 μ ∈ singularChainsIn M B 1) {k : ℤ}
    {w : singularChain M 2} (hw : singularChainBoundary M 2 w ∈ singularChainsIn M B 1)
    (h : relChainClass B 2 μ = k • relChainClass B 2 w) : k * k = 1 := by
  have hkw : singularChainBoundary M 2 (k • w) ∈ singularChainsIn M B 1 := by
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ hw
  have hcls : relChainClass B 2 μ = relChainClass B 2 (k • w) :=
    h.trans (@relChainClass_zsmul M _ B 2 w hw k).symm
  obtain ⟨v, hv⟩ := (cycleClass_eq_cycleClass_iff ℤ 2 _ _
    (@isCycle_toRelativeChain M _ B 2 μ hμB) (@isCycle_toRelativeChain M _ B 2 (k • w) hkw)).1 hcls
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective B 3 v
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hv
  have hsub : singularChainsIn M B 2 ≤ singularChainsIn M {x}ᶜ 2 :=
    singularChainsIn_mono (fun y hy hyx => hxB ((mem_singleton_iff.1 hyx : y = x) ▸ hy)) 2
  obtain ⟨m, w', u, hu, hm⟩ := IsLocalCycleAt.exists_homologousRel_zsmul (d := 1) hμ.1 hx
    (hμ.2.2 x hx) (c := w) (singularChainsIn_mono
      (fun y hy hyx => hxB ((mem_singleton_iff.1 hyx : y = x) ▸ hy)) 1 hw)
  have hkm : k * m = 1 := by
    by_contra hne
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) hμ.1 hx (hμ.2.2 x hx)
      (sub_ne_zero.2 hne) ⟨k • w' + v, k • u - (singularChainBoundary M (2 + 1) v - (μ - k • w)),
        Submodule.sub_mem _ (Submodule.smul_mem _ k hu) (hsub hv), ?_⟩
    have hm' : singularChainBoundary M (2 + 1) w' = w - m • μ - u := hm
    change singularChainBoundary M (2 + 1) (k • w' + v) =
      0 - (k * m - 1) • μ - (k • u - (singularChainBoundary M (2 + 1) v - (μ - k • w)))
    rw [map_add, map_zsmul, hm']
    module
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkm with rfl | rfl <;> rfl

end Manifold

namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- **Two fundamental cycles of a surface bounded by a relator differ by a boundary and a chain
in the boundary circle.** -/
private theorem exists_boundary_eq_sub_sub_of_boundaryWord [PathConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (γ : C(Circle, S)) (hγ : Injective γ)
    (hrange : range γ = (𝓡∂ 2).boundary S) {x₀ : S} (hx : γ 1 = x₀)
    (h2 : Subsingleton ((singularChainComplexB ℤ S).homology 2))
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    {x : S} (hxB : x ∉ range γ) (hxint : (𝓡∂ 2).IsInteriorPoint x)
    {μ μ' : singularChain S 2} (hμ : Manifold.IsFundamentalCycle o μ)
    (hμ' : Manifold.IsFundamentalCycle o μ') :
    ∃ v ∈ singularChainsIn S ((𝓡∂ 2).boundary S) 2, ∃ w : singularChain S 3,
      singularChainBoundary S 3 w = μ - μ' - v := by
  subst hx
  have hδ : E (FundamentalGroup.circleClass γ) = surfaceRelator g := hE
  obtain ⟨w, -, -, hdec⟩ := exists_eq_zsmul_add_of_boundary_mem_circle γ hγ h2 (by
    rw [loopClass_eq_sum_valueHom E]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [valueHom_eq_one_of_surfaceRelator E _ hδ, toAdd_one, zero_smul])
  obtain ⟨k, v, t, hv, e⟩ := hdec μ (hrange ▸ hμ.2.1)
  obtain ⟨k', v', t', hv', e'⟩ := hdec μ' (hrange ▸ hμ'.2.1)
  have hsub : singularChainsIn S (range γ) 2 ≤ singularChainsIn S {x}ᶜ 2 :=
    singularChainsIn_mono (fun y hy hyx => hxB ((mem_singleton_iff.1 hyx : y = x) ▸ hy)) 2
  have h1 : HomologousRel {x}ᶜ (k • w) μ := ⟨t, v, hsub hv, by rw [e]; abel⟩
  have h1' : HomologousRel {x}ᶜ (k' • w) μ' := ⟨t', v', hsub hv', by rw [e']; abel⟩
  have hloc : HomologousRel {x}ᶜ μ μ' := Manifold.IsLocalCycleAt.homologousRel hμ.1 hxint
    (hμ.2.2 x hxint) (hμ'.2.2 x hxint)
  have hkk : k = k' := by
    by_contra hne
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) hμ.1 hxint
      (hμ.2.2 x hxint) (sub_ne_zero.2 hne) ?_
    have h : HomologousRel {x}ᶜ (k • w) (k' • w) := h1.trans (hloc.trans h1'.symm)
    refine (h1.symm.zsmul (k - k')).trans ?_
    have h0 := (h.add (HomologousRel.refl _ (-(k' • w)))).zsmul k
    simp only [add_neg_cancel, smul_zero] at h0
    convert h0 using 1
    module
  subst hkk
  refine ⟨v - v', hrange ▸ Submodule.sub_mem _ hv hv', t - t', ?_⟩
  rw [map_sub, e, e']
  abel

/-- **The intersection form of a bordered surface.**  It exists and is unique, and on the classes
of free generators in which the boundary circle is the surface relator it is a sign times the
symplectic form. -/
theorem IsOfType.exists_symplectic_isHomologyIntersectionForm
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g 1 0) {x₀ : S} (γ : C(Circle, S))
    (hγ : Injective γ) (hrange : range γ = (𝓡∂ 2).boundary S) (hx : γ 1 = x₀)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g) :
    ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
      Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
      (∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) ∧
      ∃ k : ℤ, k * k = 1 ∧ ∀ x y,
        Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of x))))
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of y)))) =
          k * symplecticSum (Pi.single x 1) (Pi.single y 1) := by
  classical
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have hbd : TopManifold.boundary 2 S = (𝓡∂ 2).boundary S :=
    TopManifold.boundary_eq_modelBoundary
  -- the second homology vanishes
  have h2 : Subsingleton ((singularChainComplexB ℤ S).homology 2) := by
    obtain ⟨Φ, hΦ, h0⟩ : x₀ ∈ TopManifold.boundary 2 S := by
      rw [hbd, ← hrange, ← hx]
      exact mem_range_self 1
    refine (subsingleton_homology_univ_iff 2).1 (subsingleton_homology_univ_of_boundary_point ℤ
      (TopManifold.exists_halfSpace_embedding hS.isTopologicalManifold) ?_)
    exact ⟨Φ.source, fun z => Φ z, ⟨x₀, hΦ⟩, Φ.open_source, Φ.isOpenEmbedding_restrict, h0⟩
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_surface o
  have hμB : singularChainBoundary S 2 μ ∈ singularChainsIn S (range γ) 1 := hrange ▸ hμ.2.1
  obtain ⟨x, hxi⟩ : ∃ x : S, x ∉ (𝓡∂ 2).boundary S := by
    obtain ⟨G, -, hG, -⟩ := TopManifold.exists_push_off_boundary hS.isTopologicalManifold
    exact ⟨G (x₀, 1), hbd ▸ hG _⟩
  have hxint : (𝓡∂ 2).IsInteriorPoint x := by
    by_contra h
    exact hxi (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 h)
  obtain ⟨k, A, hk, -, hA⟩ := exists_dual_cocycles γ hγ hx h2 E hE hμB
    fun j w hw hrel => hμ.mul_self_eq_one hxint (hrange ▸ hxi) hμB hw hrel
  let b : Fin g ⊕ Fin g → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) := fun x =>
    Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
      (Additive.ofMul (E.symm (FreeGroup.of x)))
  have hmem : ∀ v, A v ∈ relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1 := fun v =>
    hrange ▸ (hA v).1
  have hcap : ∀ v, Manifold.IsHomologyIntersectionForm.IsCapClass (p := 1) (q := 1) μ (A v)
      (∑ x, v x • b x) := fun v =>
    (Manifold.IsHomologyIntersectionForm.isCapClass_iff (hmem v) hμ.2.1).2 (hA v).2.1.symm
  have hsurj : ∀ c, ∃ α : relativeCocycles ℤ S ℤ ((𝓡∂ 2).boundary S) 1,
      Manifold.IsHomologyIntersectionForm.IsCapClass (p := 1) (q := 1) μ α.1 c := fun c => by
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ c
    obtain ⟨z, rfl⟩ := Additive.ofMul.surjective y
    refine ⟨⟨A fun x => Multiplicative.toAdd (valueHom E (Pi.single x 1) z), hmem _⟩, ?_⟩
    rw [loopClass_eq_sum_valueHom E z]
    exact hcap _
  obtain ⟨Q, hQ, huniq⟩ := Manifold.existsUnique_isHomologyIntersectionForm (k := 1)
    (fun ν ν' h h' => exists_boundary_eq_sub_sub_of_boundaryWord γ hγ hrange hx h2 E hE
      (hrange ▸ hxi) hxint h h') hμ hsurj
  refine ⟨Q, hQ, huniq, k, hk, fun i j => ?_⟩
  have hsum : ∀ i, ∑ x, (Pi.single i (1 : ℤ) : Fin g ⊕ Fin g → ℤ) x • b x = b i := fun i => by
    rw [Finset.sum_eq_single i (fun x _ hne => by simp [hne]) (by simp)]
    simp
  have hi := hcap (Pi.single i 1)
  have hj := hcap (Pi.single j 1)
  rw [hsum] at hi hj
  exact (hQ.2 μ ⟨_, hmem _⟩ ⟨_, hmem _⟩ _ _ hμ hi hj).trans ((hA _).2.2 _)

/-- **A frame exists.**  A surface with one boundary circle has, at each point of the circle,
free generators in which the circle is the surface relator. -/
theorem IsOfType.exists_boundaryFrame (hS : IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (γ : C(Circle, S)) (hx : γ 1 = x₀) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)),
      Injective γ ∧ range γ = (𝓡∂ 2).boundary S ∧
      E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g := by
  have hbd : TopManifold.boundary 2 S = (𝓡∂ 2).boundary S :=
    TopManifold.boundary_eq_modelBoundary
  obtain ⟨γ, hγ, hrange, hx⟩ := hS.exists_boundaryCircle (hbd ▸ hx₀)
  obtain ⟨E, hE⟩ := hS.exists_mulEquiv_circleClass γ hγ fun z => by
    have h : γ z ∈ TopManifold.boundary 2 S := hrange ▸ mem_range_self z
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  subst hx
  exact ⟨γ, rfl, E, hγ, hrange.trans hbd, hE⟩

end Surface
