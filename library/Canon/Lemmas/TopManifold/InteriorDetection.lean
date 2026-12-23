/-
Detection of relative top classes by one interior point.
-/
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# Detection of relative top classes by one interior point

* `TopManifold.eq_zero_of_restriction_eq_zero`: on an `n`-manifold `M` with preconnected
  interior whose boundary `B` has a collar, a class of `H_n(M, B; R)` whose restriction to one
  interior point vanishes is zero.  The collar is given as a self-map `ρ`, homotopic to the
  identity through maps preserving `B`, which sends the complement of a compact subset of the
  interior into `B`.
-/

open AlgebraicTopology CategoryTheory Set Topology

namespace TopManifold

variable (R : Type) [CommRing R] {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]

/-- The restriction `H_n(M, B; R) → H_n(M | x; R)` to a point `x` outside `B`. -/
noncomputable def pairRestriction (B : Set M) (x : M) (hx : x ∉ B) :
    relativeHomology R (univ : Set M) B (subset_univ _) n ⟶ homologyAlong R ({x} : Set M) n :=
  relativeHomology.map R (ContinuousMap.id M) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton_val ⟨x, hx⟩) n

/-- An interior point has a neighbourhood in the interior whose points carry the same
restrictions as it does. -/
theorem exists_nhds_pairRestriction_eq_zero_iff (hM : IsTopologicalManifold n M) {x : M}
    (hx : x ∉ boundary n M) (hB : IsClosed (boundary n M)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ hy : y ∉ boundary n M,
      ∀ δ : relativeHomology R (univ : Set M) (boundary n M) (subset_univ _) n,
        (pairRestriction R (boundary n M) y hy).hom δ = 0 ↔
          (pairRestriction R (boundary n M) x hx).hom δ = 0 := by
  have := hM.t2Space
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
  set U : Set M := Φ.source ∩ (boundary n M)ᶜ with hUdef
  have hU : IsOpen U := Φ.open_source.inter hB.isOpen_compl
  let φ : U → EuclideanHalfSpace n := fun y => Φ y
  have hφ : IsOpenEmbedding φ := Φ.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion (inter_subset_left : U ⊆ Φ.source)
      (hU.preimage continuous_subtype_val))
  have hu : 0 < (φ ⟨x, hΦ, hx⟩).1 0 :=
    (Φ x).2.lt_of_ne fun h => hx ⟨Φ, hΦ, h.symm⟩
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_closedBall_chart hU φ hφ ⟨x, hΦ, hx⟩
  set r := min (ε / 2) ((φ ⟨x, hΦ, hx⟩).1 0 / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hu)
  obtain ⟨hK, hKc, hKU, hnhds⟩ := h r hr ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hpos : ∀ q ∈ (Subtype.val ⁻¹' Metric.closedBall (φ ⟨x, hΦ, hx⟩).1 r :
      Set (EuclideanHalfSpace n)), 0 < q.1 0 := by
    intro q hq
    have h1 : ‖q.1 - (φ ⟨x, hΦ, hx⟩).1‖ ≤ r := by
      rw [← dist_eq_norm]
      exact hq
    have h2 : |q.1 0 - (φ ⟨x, hΦ, hx⟩).1 0| ≤ ‖q.1 - (φ ⟨x, hΦ, hx⟩).1‖ := by
      simpa using PiLp.norm_apply_le (q.1 - (φ ⟨x, hΦ, hx⟩).1) 0
    have h3 := (abs_le.1 (h2.trans (h1.trans (min_le_right _ _)))).1
    linarith
  set A : Set M := Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹'
    Metric.closedBall (φ ⟨x, hΦ, hx⟩).1 r))
  have hAB : ∀ y ∈ A, y ∉ boundary n M := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2.2
  refine ⟨A, hnhds, fun y hy => ⟨hAB y hy, fun δ => ?_⟩⟩
  let δA : homologyAlong R A n := (relativeHomology.map R (ContinuousMap.id M)
    (subset_univ (boundary n M)) (subset_univ Aᶜ) (mapsTo_univ _ _)
    (fun z hz hzA => hAB z hzA hz) n).hom δ
  have key : ∀ z (hz : z ∈ A), (pairRestriction R (boundary n M) z (hAB z hz)).hom δ = 0 ↔
      δA = 0 := by
    intro z hz
    have hfac : (homologyAlong.restrict R (singleton_subset_iff.2 hz) n).hom δA =
        (pairRestriction R (boundary n M) z (hAB z hz)).hom δ :=
      congrArg (fun φ => φ.hom δ) (relativeHomology.map_id_comp_map_id R (subset_univ _)
        (subset_univ Aᶜ) (subset_univ ({z}ᶜ : Set M)) (mapsTo_univ _ _)
        (fun w hw hwA => hAB w hwA hw) (mapsTo_univ _ _)
        (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hz) hw) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val ⟨z, hAB z hz⟩) n)
    have := homologyAlong.isIso_restrict_singleton_of_convex_of_interior R hU φ hφ hK hKc hKU
      hpos hz n
    have hinj : Function.Injective (homologyAlong.restrict R (singleton_subset_iff.2 hz) n).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    rw [← hfac]
    exact ⟨fun h => hinj (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  exact (key y hy).trans (key x (mem_of_mem_nhds hnhds)).symm

/-- **A relative top class is detected by one interior point.**  Let `M` be a manifold with
preconnected interior, and `ρ` a self-map homotopic to the identity through maps preserving the
boundary which sends the complement of a compact subset `K` of the interior into the boundary.
A class of `H_n(M, ∂M; R)` whose restriction to one interior point vanishes is zero. -/
theorem eq_zero_of_restriction_eq_zero (hM : IsTopologicalManifold n M)
    (hB : IsClosed (boundary n M)) (hconn : IsPreconnected (boundary n M)ᶜ)
    {ρ : C(M, M)} {K : Set M} (hK : IsCompact K) (hKB : Disjoint K (boundary n M))
    (hρ : MapsTo ρ Kᶜ (boundary n M)) (H : C(M × unitInterval, M)) (h0 : ∀ x, H (x, 0) = x)
    (h1 : ∀ x, H (x, 1) = ρ x) (hH : ∀ x ∈ boundary n M, ∀ t, H (x, t) ∈ boundary n M)
    {x : M} (hx : x ∉ boundary n M)
    (δ : relativeHomology R (univ : Set M) (boundary n M) (subset_univ _) n)
    (hδ : (pairRestriction R (boundary n M) x hx).hom δ = 0) : δ = 0 := by
  have := hM.t2Space
  have hall : ∀ y (hy : y ∉ boundary n M), (pairRestriction R (boundary n M) y hy).hom δ = 0 := by
    let Z : Set M := {y | ∃ hy : y ∉ boundary n M,
      (pairRestriction R (boundary n M) y hy).hom δ = 0}
    let N : Set M := {y | ∃ hy : y ∉ boundary n M,
      (pairRestriction R (boundary n M) y hy).hom δ ≠ 0}
    have hZ : IsOpen Z := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro y ⟨hy, h⟩
      obtain ⟨V, hV, hiff⟩ := exists_nhds_pairRestriction_eq_zero_iff R hM hy hB
      refine Filter.mem_of_superset hV fun w hw => ?_
      obtain ⟨hw', hwiff⟩ := hiff w hw
      exact ⟨hw', (hwiff δ).2 h⟩
    have hN : IsOpen N := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro y ⟨hy, h⟩
      obtain ⟨V, hV, hiff⟩ := exists_nhds_pairRestriction_eq_zero_iff R hM hy hB
      refine Filter.mem_of_superset hV fun w hw => ?_
      obtain ⟨hw', hwiff⟩ := hiff w hw
      exact ⟨hw', fun h' => h ((hwiff δ).1 h')⟩
    intro y hy
    by_contra hne
    obtain ⟨w, -, ⟨hw, hw0⟩, ⟨_, hw1⟩⟩ := hconn Z N hZ hN (fun w hw => by
      by_cases h : (pairRestriction R (boundary n M) w hw).hom δ = 0
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩) ⟨x, hx, hx, hδ⟩ ⟨y, hy, hy, hne⟩
    exact hw1 hw0
  have hBK : MapsTo (ContinuousMap.id M) (boundary n M) Kᶜ := fun y hy hyK =>
    Set.disjoint_left.1 hKB hyK hy
  have himage : (relativeHomology.map R (ContinuousMap.id M) (subset_univ (boundary n M))
      (subset_univ Kᶜ) (mapsTo_univ _ _) hBK n).hom δ = 0 := by
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun y => ?_) hK).2 _
      fun y hy => ?_
    · obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
      exact ⟨Φ.source, Φ.source.domRestrict Φ, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
    · have hyB : y ∉ boundary n M := Set.disjoint_left.1 hKB hy
      exact (congrArg (fun φ => φ.hom δ) (relativeHomology.map_id_comp_map_id R
        (subset_univ _) (subset_univ Kᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_univ _ _) hBK
        (mapsTo_univ _ _) (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hy) hw)
        (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨y, hyB⟩) n)).trans (hall y hyB)
  have hhom := relativeHomology.map_eq_of_homotopy R (f := ContinuousMap.id M)
    (g := ρ.comp (ContinuousMap.id M)) (mapsTo_id _) (hρ.comp hBK) H h0 h1 hH n
  rw [relativeHomology.map_id R _ (mapsTo_univ _ _) (mapsTo_id _) n,
    relativeHomology.map_comp R (ContinuousMap.id M) ρ _ (subset_univ Kᶜ) _
      (mapsTo_univ _ _) hBK (mapsTo_univ _ _) hρ n] at hhom
  have e := congrArg (fun φ => φ.hom δ) hhom
  simp only [ModuleCat.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [e, himage, map_zero]

end TopManifold
