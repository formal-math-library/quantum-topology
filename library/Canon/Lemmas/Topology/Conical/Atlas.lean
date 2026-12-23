/-
Construction of conically smooth atlases.
-/
import Canon.Lemmas.Topology.Conical.Composition
import Mathlib.Order.Zorn

/-!
# Construction of conically smooth atlases

Every collection of charts which satisfies the first two conditions on an atlas lies in a maximal
one, so it determines a conically smooth structure; over empty links conical smoothness is
smoothness; and the changes of charts of a structure are conically smooth.

## Main results

* `Topology.exists_atlas_superset`: an atlas through a given collection of charts.
* `Topology.smoothOn_of_contDiffOn`: smooth maps of Euclidean spaces are conically smooth.
* `Topology.smoothOn_transition`: changes of charts are conically smooth.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel

/-- A collection satisfying the first two conditions lies in a maximal one. -/
theorem exists_atlas_superset {X : StratifiedSpace.{0}} {r : ℕ∞} (hr : X.HasRank r)
    (hX : IsCZeroStratified X) {A₀ : Set (BasicChart (upTo r).Str X)}
    (hA₀ : (upTo r).IsPreAtlas r X A₀) :
    ∃ A : (upTo r).Atlas r X, A₀ ⊆ A.charts := by
  suffices hub : ∀ c ⊆ {A | (upTo r).IsPreAtlas r X A}, IsChain (· ⊆ ·) c → c.Nonempty →
      (upTo r).IsPreAtlas r X (⋃₀ c) by
    obtain ⟨A, hle, hA⟩ := zorn_subset_nonempty {A | (upTo r).IsPreAtlas r X A}
      (fun c hc hchain hne => ⟨⋃₀ c, hub c hc hchain hne, fun s hs => subset_sUnion_of_mem hs⟩)
      A₀ hA₀
    exact ⟨⟨A, hr, hX, hA⟩, hle⟩
  intro c hc hchain hne
  obtain ⟨s₀, hs₀⟩ := hne
  refine ⟨fun φ ⟨s, hs, hφ⟩ => (hc hs).compactSpace φ hφ,
    fun φ ⟨s, hs, hφ⟩ => (hc hs).rank_lt φ hφ,
    fun φ ⟨s, hs, hφ⟩ => (hc hs).isStratifiedOpenEmbedding φ hφ,
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,
    fun φ ⟨s, hs, hφ⟩ ψ ⟨t, ht, hψ⟩ g hg => ?_⟩
  · rintro _ ⟨φ, ⟨s, hs, hφ⟩, rfl⟩
    exact (hc hs).isTopologicalBasis.isOpen (mem_image_of_mem _ hφ)
  · intro x u hxu hu
    obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ :=
      (hc hs₀).isTopologicalBasis.exists_subset_of_mem_open hxu hu
    exact ⟨_, mem_image_of_mem _ (mem_sUnion_of_mem hφ hs₀), hx, hsub⟩
  · rcases hchain.total hs ht with h | h
    · exact (hc ht).transition φ (h hφ) ψ hψ g hg
    · exact (hc hs).transition φ hφ ψ (h hψ) g hg

/-- A structure on an empty space has no charts. -/
theorem ConicallySmoothStructure.charts_eq_empty {X : StratifiedSpace.{0}} [IsEmpty X.carrier]
    (a : ConicallySmoothStructure X) : a.charts = ∅ :=
  Set.eq_empty_of_forall_notMem fun φ _ => isEmptyElim (φ.map (0, OpenCone.apex))

/-- Over empty links, a smooth map on an open domain is conically smooth. -/
theorem smoothOn_of_contDiffOn {Y Z : StratifiedSpace.{0}} [IsEmpty Y.carrier] [IsEmpty Z.carrier]
    (a : ConicallySmoothStructure Y) (b : ConicallySmoothStructure Z) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E × OpenCone Y.carrier)} {g : E × OpenCone Y.carrier → F × OpenCone Z.carrier}
    (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1)
      {p | (p, OpenCone.apex) ∈ U}) :
    conicallySmoothLevel.SmoothOn a b E F U g := by
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(ConicallyContDiffAlong.of_contDiffOn (k := 0) hU hg).continuousOn,
    fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => ?_⟩, ?_, ?_⟩
  · exact (ConicallyContDiffAlong.of_contDiffOn hU hg).mono inter_subset_left
  · exact fun ψ hψ => absurd (show ψ ∈ a.charts from hψ) (by simp [a.charts_eq_empty])
  · exact fun χ hχ => absurd (show χ ∈ b.charts from hχ) (by simp [b.charts_eq_empty])

/-- The change between two charts of a structure is conically smooth where it is defined. -/
theorem smoothOn_transition {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    {φ ψ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) (hψ : ψ ∈ a.charts)
    (g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier)
    (U : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier))
    (hg : EqOn (ψ.map ∘ g) φ.map U) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U g := by
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  have hφe := a.isOpenEmbedding_map hφ
  have hψe := a.isOpenEmbedding_map hψ
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hxτ, hτsub⟩ :=
    a.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open
      (show φ.map x ∈ range φ.map ∩ range ψ.map from ⟨mem_range_self _, ⟨g x, hg hx⟩⟩)
      (hφe.isOpen_range.inter hψe.isOpen_range)
  choose g₁ hg₁ using fun z => (hτsub (mem_range_self z) : τ.map z ∈ _).1
  choose g₂ hg₂ using fun z => (hτsub (mem_range_self z) : τ.map z ∈ _).2
  have h₁ := a.transition hτ hφ g₁ (funext hg₁)
  have h₂ := a.transition hτ hψ g₂ (funext hg₂)
  have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hinv : Function.LeftInverse (Function.invFun g₁) g₁ :=
    Function.leftInverse_invFun h₁.1.injective
  obtain ⟨z, hz⟩ := hxτ
  refine ⟨range g₁, h₁.1.isOpen_range, ⟨z, hφe.injective ((hg₁ z).trans hz)⟩, ?_⟩
  refine (((ConicalLevel.SmoothOn.comp h₂.2.1 (h₁.2.2 _ hinv) (mapsTo_univ _ _))).mono
    inter_subset_right).congr fun y hy => ?_
  obtain ⟨w, hw⟩ := hy.2
  refine hψe.injective ((hg hy.1).trans ?_)
  rw [← hw, Function.comp_apply, hinv w, hg₁ w, hg₂ w]

end Topology
