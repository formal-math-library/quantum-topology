/-
A non-zero summand of sutured Floer homology modulo two makes the homology non-zero.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.FloerModTwo

/-!
# Summands of the homology modulo two

When no counted disk joins generators of different `Spin^c` classes, inclusion and projection of
the generators of one class are chain maps, so the summand of a class is a retract of the
homology modulo two.  A decomposition of a non-empty sutured manifold is not empty.

## Main results

* `HeegaardFloer.nontrivial_differentialHomology_of_retract`
* `Sutured.BalancedDiagram.nontrivial_homologyModTwo_of_spinc`
* `Sutured.DecomposingSurface.IsDecomposition.nonempty`
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace HeegaardFloer

/-- If a complex is a retract of another by chain maps and has non-zero homology, so has the
other. -/
theorem nontrivial_differentialHomology_of_retract {V W : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] {δ : V →ₗ[ZMod 2] V}
    {ε : W →ₗ[ZMod 2] W} {i : V →ₗ[ZMod 2] W} {p : W →ₗ[ZMod 2] V}
    (hi : ∀ v, i (δ v) = ε (i v)) (hp : ∀ w, p (ε w) = δ (p w)) (hpi : ∀ v, p (i v) = v)
    (h : Nontrivial (differentialHomology δ)) : Nontrivial (differentialHomology ε) := by
  change Nontrivial (↥(LinearMap.ker δ) ⧸ _) at h
  change Nontrivial (↥(LinearMap.ker ε) ⧸ _)
  obtain ⟨a, ha⟩ :=
    exists_ne (0 : ↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).comap (LinearMap.ker δ).subtype)
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ a
  rw [Submodule.mkQ_apply, ne_eq] at ha
  have hiv : i v ∈ LinearMap.ker ε := by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← hi, hv, map_zero]
  refine nontrivial_of_ne
    (Submodule.Quotient.mk (⟨i v, hiv⟩ : ↥(LinearMap.ker ε))) 0
    fun h0 => ha ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  exact ⟨p w, by
    rw [← hp, show ε w = i v from hw, hpi]
    rfl⟩

end HeegaardFloer

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- If no counted disk joins a generator of the class `s` to one of another class and the summand
of `s` is not zero, then the homology modulo two is not zero. -/
theorem BalancedDiagram.nontrivial_homologyModTwo_of_spinc (D : BalancedDiagram γ)
    [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path) (s : γ.Spinc)
    (hsame : ∀ x y φ, D.IsCounted x y φ → (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s))
    (h : Nontrivial (D.spincHomologyModTwo T J s)) : Nontrivial (D.homologyModTwo T J) := by
  classical
  have := D.t2Space_surface
  have : Finite D.Generator := (FloerAnalysis.finite_generators D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse).to_subtype
  have : Fintype D.Generator := Fintype.ofFinite _
  let n : D.Generator → D.Generator → ZMod 2 := fun x y =>
    diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
      (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)
  have hn : ∀ x y, ¬ (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s) → n x y = 0 :=
    fun x y hxy => finsum_eq_zero_of_forall_eq_zero fun φ =>
      if_neg fun hφ => hxy (hsame x y φ hφ.2)
  let G : Set D.Generator := {x | D.IsGeneratorSpinc x s}
  have hsum : ∀ {ι : Type} [Finite ι] (f : ι → ZMod 2) (z : ι),
      (∑ᶠ y, Finsupp.single y (f y)) z = f z := by
    intro ι _ f z
    have : Fintype ι := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  let i := Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((↑) : ↥G → D.Generator)
  let p : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] ↥G →₀ ZMod 2 :=
    Finsupp.lcomapDomain ((↑) : ↥G → D.Generator) Subtype.val_injective
  let δ : (↥G →₀ ZMod 2) →ₗ[ZMod 2] ↥G →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y : ↥G, Finsupp.single y (n x y)
  let ε : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] D.Generator →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (n x y)
  refine nontrivial_differentialHomology_of_retract (δ := δ) (ε := ε) (i := i) (p := p) ?_ ?_
    (fun v => Finsupp.comapDomain_mapDomain _ Subtype.val_injective v) h
  · refine LinearMap.congr_fun (f := i ∘ₗ δ) (g := ε ∘ₗ i) <|
      Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [LinearMap.comp_apply, δ, ε, i, Finsupp.linearCombination_single, map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_apply, hsum]
    by_cases hz : z ∈ G
    · rw [show z = ((⟨z, hz⟩ : ↥G) : D.Generator) from rfl,
        Finsupp.mapDomain_apply Subtype.val_injective, hsum]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hz),
        show n x.1 z = 0 from hn x.1 z fun h => hz (h.1 x.2), smul_zero]
  · refine LinearMap.congr_fun (f := p ∘ₗ ε) (g := δ ∘ₗ p) <|
      Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [LinearMap.comp_apply, δ, ε, p, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply]
    change a • (∑ᶠ y, Finsupp.single y (n x y)) z.1 = _
    rw [hsum]
    by_cases hx : x ∈ G
    · rw [show Finsupp.lcomapDomain ((↑) : ↥G → D.Generator) Subtype.val_injective
            (Finsupp.single x a)
          = Finsupp.single (⟨x, hx⟩ : ↥G) a from Finsupp.ext fun w => by
        rcases eq_or_ne w ⟨x, hx⟩ with rfl | hw
        · simp
        · simp [Finsupp.single_eq_of_ne hw,
            Finsupp.single_eq_of_ne (show w.1 ≠ x from fun h => hw (Subtype.ext h))]]
      simp [hsum]
    · rw [show Finsupp.lcomapDomain ((↑) : ↥G → D.Generator) Subtype.val_injective
            (Finsupp.single x a)
          = (0 : ↥G →₀ ZMod 2) from Finsupp.ext fun w => by
        simp [show x ≠ w.1 from fun h => hx (h ▸ w.2)],
        map_zero, show n x z.1 = 0 from hn x z.1 fun h => hx (h.2 z.2)]
      simp

/-- A decomposition of a non-empty sutured manifold is not empty. -/
theorem DecomposingSurface.IsDecomposition.nonempty {S : DecomposingSurface γ} {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
    [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    {γ' : SuturedManifold o'} (h : S.IsDecomposition γ') [Nonempty M] : Nonempty M' := by
  obtain ⟨g, -, hg, -⟩ := h
  suffices h : S.cut.Nonempty by
    obtain ⟨p, hp⟩ := h
    obtain ⟨q, -⟩ := hg.symm.subset hp
    exact ⟨q⟩
  rcases isEmpty_or_nonempty S.Surface with hS | ⟨⟨x⟩⟩
  · exact ⟨Classical.arbitrary M, fun ⟨q, _⟩ => hS.false q.1⟩
  · refine ⟨S.tube (x, 1), fun ⟨q, hq, hqe⟩ => ?_⟩
    obtain rfl := S.isDecomposingTube.2.1.injective hqe
    exact lt_irrefl (1 : ℝ) hq.2

end Sutured
