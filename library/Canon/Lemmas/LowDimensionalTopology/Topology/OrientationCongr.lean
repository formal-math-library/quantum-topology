/-
Maps of oriented manifolds that agree near a point of each component.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Orientations carried by maps that agree

An open embedding that agrees near some point of each component with a map keeping the
orientations keeps them too.  In particular a homeomorphism that fixes an open set in each
component keeps every orientation.  A map keeps pulled back orientations when the composite
keeps the orientations.

## Main results

* `LowDimensionalTopology.mapsOrientation_pullback`.
* `LowDimensionalTopology.mapsOrientation_of_agree`, `LowDimensionalTopology.mapsOrientation_of_fixed`.
* `LowDimensionalTopology.isOpenEmbedding_of_injective_of_euclidean_charts`.
-/

open AlgebraicTopology Set Topology Filter

namespace LowDimensionalTopology

variable {M N Z : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Z] {n : ℕ}
  {O : singularChain M n → M → Prop} {P : singularChain N n → N → Prop}

/-- A map keeps the pulled back orientation when the composite keeps the orientation. -/
theorem mapsOrientation_pullback {g : C(M, Z)} {p : C(Z, N)} (hp : Function.Injective p)
    (h : MapsOrientation (p.comp g) O P) : MapsOrientation g O (pullbackOrientation p P) :=
  fun z x hz => by
  refine ⟨univ, isOpen_univ, mem_univ _, hp.injOn, singularChainPush n g z,
    (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _, HomologousRel.refl _ _, ?_⟩
  rw [← singularChainPush_comp]
  exact h z x hz

/-- Sign one is keeping the orientation. -/
theorem hasOrientationSign_one_iff {f : C(M, N)} :
    HasOrientationSign f O P 1 ↔ MapsOrientation f O P := by
  rw [HasOrientationSign, show signedOrientation 1 P = P from
    funext fun z => funext fun x => congrArg (fun c => P c x) (one_smul ℤˣ z)]

/-- A continuous injection between manifolds without boundary of one dimension is an open
embedding. -/
theorem isOpenEmbedding_of_injective_of_euclidean_charts
    (hM : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    (hN : ∀ y : N, ∃ ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), y ∈ ψ.source)
    {g : M → N} (hg : Continuous g) (hinj : Function.Injective g) : IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hg hinj
    (TopManifold.isOpenMap_of_injective_of_euclidean_charts hM hN hg hinj)

variable [T2Space M] [T2Space N]

/-- **An open embedding that agrees in each component with a map keeping the orientations keeps
them.** -/
theorem mapsOrientation_of_agree (hO : IsOrientation O) (hP : IsOrientation P) (hn : n ≠ 0)
    {f g : C(M, N)} (hf : IsOpenEmbedding f) (hg : MapsOrientation g O P)
    (hagree : ∀ x, ∃ y ∈ connectedComponent x, ⇑f =ᶠ[𝓝 y] ⇑g) : MapsOrientation f O P := by
  intro z x hz
  have := locallyPathConnectedSpace_of_forall_exists_chart (M := M) (n := n) fun a =>
    (hO a).imp fun _ h => h.1
  set U := connectedComponent x
  have hU : IsOpen U := isOpen_connectedComponent
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hU.isOpenEmbedding_subtypeVal
  have : PreconnectedSpace U :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have : Nonempty U := ⟨⟨x, mem_connectedComponent⟩⟩
  have hOU := hO.pullback hι.isLocalHomeomorph
  have h1 : HasOrientationSign ι (pullbackOrientation ι O) O 1 :=
    hasOrientationSign_one_iff.2 (mapsOrientation_pullbackOrientation_self hO hι.injective)
  obtain ⟨u, hu⟩ := exists_hasOrientationSign hOU hP hn (f := f.comp ι) (hf.comp hι)
  have hgι := h1.comp (hasOrientationSign_one_iff.2 hg)
  rw [one_mul] at hgι
  obtain ⟨y, hy, hfg⟩ := hagree x
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hfg
  obtain rfl : u = 1 := hu.eq_of_eqOn hOU hP hn hgι (hWo.preimage ι.continuous)
    ⟨⟨y, hy⟩, hyW⟩ fun a ha => hW a ha
  obtain ⟨A, hA, z₀, -, hz₀⟩ := hOU.exists_nhds ⟨x, mem_connectedComponent⟩
  have hz₁ := hz₀ _ (mem_of_mem_nhds hA)
  have hO₀ : O (singularChainPush n ι z₀) x :=
    mapsOrientation_pullbackOrientation_self hO hι.injective _ _ hz₁
  have h2 := (hasOrientationSign_one_iff.1 hu) _ _ hz₁
  rw [singularChainPush_comp] at h2
  have h3 := (hO.homologousRel hO₀ hz).singularChainPush_compl hf.injective
  rw [image_singleton] at h3
  exact hP.of_homologousRel h2 h3

/-- **A homeomorphism onto an open part that fixes an open set in each component keeps the
orientation.** -/
theorem mapsOrientation_of_fixed (hO : IsOrientation O) (hn : n ≠ 0) {f : C(M, M)}
    (hf : IsOpenEmbedding f) (hfix : ∀ x, ∃ y ∈ connectedComponent x, ∀ᶠ a in 𝓝 y, f a = a) :
    MapsOrientation f O O :=
  mapsOrientation_of_agree hO hO hn hf (mapsOrientation_id O) hfix

end LowDimensionalTopology
