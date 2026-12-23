/-
Gluing a family of manifolds along open subsets.
-/
import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Gluing a family of manifolds

A set covered by injective maps of oriented manifolds is an oriented manifold in which they are open
submanifolds, if the changes from one of them to another are smooth and preserve the orientations.

## Main result

* `Manifold.exists_familyGluing`: the manifold glued from a family.
-/

open Set Function Filter Topology FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

attribute [local instance] sigmaChartedSpace

variable {ι E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ι → Type} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]

/-- The change from one member of a family to another, as a map of the disjoint union. -/
private theorem exists_transition (o : ∀ i, Orientation I (M i)) {j : ∀ i, M i → Z}
    (hj : ∀ i, Injective (j i))
    (ht : ∀ i k x y, j i x = j k y → i ≠ k → ∃ φ : M i → M k, φ x = y ∧ ContMDiffAt I I ∞ φ x ∧
      (o i).PreservesAt (o k) φ x ∧ ∀ᶠ z in 𝓝 x, j k (φ z) = j i z)
    (p p' : Σ i, M i) (h : j p.1 p.2 = j p'.1 p'.2) :
    letI := isManifold_sigmaChartedSpace M I (n := 1)
    ∃ φ : (Σ i, M i) → Σ i, M i, φ p = p' ∧ ContMDiffAt I I ∞ φ p ∧
      (sigmaOrientation o).PreservesAt (sigmaOrientation o) φ p ∧
      ∀ᶠ z in 𝓝 p, j (φ z).1 (φ z).2 = j z.1 z.2 := by
  let := isManifold_sigmaChartedSpace M I (n := 1)
  let := isManifold_sigmaChartedSpace M I (n := ∞)
  obtain ⟨i, x⟩ := p
  obtain ⟨k, y⟩ := p'
  by_cases hik : i = k
  · subst hik
    obtain rfl : x = y := hj i h
    exact ⟨id, rfl, contMDiffAt_id, Orientation.preservesAt_id _ _, .of_forall fun _ => rfl⟩
  obtain ⟨φ, hφ, hs, ho, he⟩ := ht i k x y h hik
  let Φ : (Σ i, M i) → Σ i, M i := extend (Sigma.mk i) (Sigma.mk k ∘ φ) id
  have hc : Φ ∘ Sigma.mk i = Sigma.mk k ∘ φ := extend_comp sigma_mk_injective _ _
  have hm (l : ι) := isLocalDiffeomorph_sigmaMk M I (n := ∞) l
  have hmo (l : ι) := Orientation.preserves_iff_forall_preservesAt.1 (preserves_sigmaMk o l)
  have hs' : ContMDiffAt I I ∞ (Φ ∘ Sigma.mk i) x := by
    rw [hc]
    exact (hm k).contMDiff.contMDiffAt.comp x hs
  have hs₂ : ContMDiffAt I I ∞ Φ (Sigma.mk i x) := (hm i x).contMDiffAt_comp_iff.1 hs'
  have hd {N N' : Type} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace N']
    [ChartedSpace H N'] {f : N → N'} {x : N} (hf : ContMDiffAt I I ∞ f x) :
    MDifferentiableAt I I f x := hf.mdifferentiableAt (by simp)
  refine ⟨Φ, (congrFun hc x).trans (congrArg (Sigma.mk k) hφ), hs₂,
    (hmo i x).of_comp_right ?_ (hd hs₂) (hd (hm i).contMDiff.contMDiffAt), ?_⟩
  · rw [hc]
    exact (hmo k _).comp ho (hd (hm k).contMDiff.contMDiffAt) (hd hs)
  · rw [Sigma.nhds_mk, eventually_map]
    filter_upwards [he] with z hz
    have h1 : Φ (Sigma.mk i z) = ⟨k, φ z⟩ := congrFun hc z
    rw [h1]
    exact hz

/-- **Manifolds glued from a family.**  Let `j i` be injective maps of oriented manifolds which
cover a set.  If the changes from one to another are smooth and preserve the orientations, then the
set is an oriented manifold in which all of them are open. -/
theorem exists_familyGluing [FiniteDimensional ℝ E] (o : ∀ i, Orientation I (M i))
    {j : ∀ i, M i → Z} (hj : ∀ i, Injective (j i)) (hZ : ∀ z, ∃ i x, j i x = z)
    (ht : ∀ i k x y, j i x = j k y → i ≠ k → ∃ φ : M i → M k, φ x = y ∧ ContMDiffAt I I ∞ φ x ∧
      (o i).PreservesAt (o k) φ x ∧ ∀ᶠ z in 𝓝 x, j k (φ z) = j i z) :
    ∃ (_ : TopologicalSpace Z) (_ : ChartedSpace H Z) (_ : IsManifold I ∞ Z)
      (oZ : Orientation I Z), ∀ i, IsOpenEmbedding (j i) ∧ IsLocalDiffeomorph I I ∞ (j i) ∧
        (o i).Preserves oZ (j i) := by
  let := isManifold_sigmaChartedSpace M I (n := 1)
  let := isManifold_sigmaChartedSpace M I (n := ∞)
  let q : (Σ i, M i) → Z := fun p => j p.1 p.2
  have hT (p p' : Σ i, M i) (h : q p = q p') := exists_transition o hj ht p p' h
  let tZ : TopologicalSpace Z := .coinduced q inferInstance
  have hqc : Continuous q := continuous_coinduced_rng
  have hqs : Surjective q := fun z => by
    obtain ⟨i, x, h⟩ := hZ z
    exact ⟨⟨i, x⟩, h⟩
  have hqo : IsOpenMap q := fun U hU => isOpen_coinduced.2 <| isOpen_iff_mem_nhds.2 <| by
    rintro p ⟨p', hp', h⟩
    obtain ⟨φ, rfl, hs, -, he⟩ := hT p p' h.symm
    filter_upwards [he, hs.continuousAt (hU.mem_nhds hp')] with z hz hz'
    exact ⟨φ z, hz', hz⟩
  have hjo (i : ι) : IsOpenEmbedding (j i) :=
    .of_continuous_injective_isOpenMap (hqc.comp continuous_sigmaMk) (hj i)
      (hqo.comp isOpenMap_sigmaMk)
  have hql : IsLocalHomeomorph q := fun ⟨i, x⟩ =>
    (IsLocalHomeomorphOn.of_comp_right (g := q) (f := Sigma.mk i) (s := univ)
      (hjo i).isLocalHomeomorph.isLocalHomeomorphOn
      IsOpenEmbedding.sigmaMk.isLocalHomeomorph.isLocalHomeomorphOn) _ ⟨x, trivial, rfl⟩
  have htr : HasContMDiffTransitions I ∞ q := fun p p' h => by
    obtain ⟨φ, h1, h2, -, h3⟩ := hT p p' h
    exact ⟨φ, h2, h1, h3⟩
  let cZ : ChartedSpace H Z := hql.chartedSpace hqs
  have mZ : IsManifold I ∞ Z := isManifold_chartedSpace hql hqs htr
  have hqd : IsLocalDiffeomorph I I ∞ q := isLocalDiffeomorph_chartedSpace hql hqs htr
  obtain ⟨oZ, hoZ, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) (sigmaOrientation o) hqd hqs fun p p' h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := hT p p' h
      exact ⟨φ, h1, h4, h2.mdifferentiableAt (by simp), h3⟩
  have hm (i : ι) := isLocalDiffeomorph_sigmaMk M I (n := ∞) i
  refine ⟨tZ, cZ, mZ, oZ, fun i => ⟨hjo i, fun x => (hm i x).comp I Z (hqd _),
    Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_⟩⟩
  exact (Orientation.preserves_iff_forall_preservesAt.1 hoZ _).comp
    (Orientation.preserves_iff_forall_preservesAt.1 (preserves_sigmaMk o i) x)
    (hqd.contMDiff.mdifferentiable (by simp) _) ((hm i).contMDiff.mdifferentiable (by simp) x)

end Manifold
