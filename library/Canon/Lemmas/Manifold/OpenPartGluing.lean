/-
Gluing a family of open parts of one manifold.
-/
import Canon.Lemmas.Manifold.FamilyGluing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# Gluing open parts of a manifold

Maps `j i` of open subsets `U i` of an oriented manifold to a set say which points are glued.  If
the changes from one subset to another are orientation preserving local diffeomorphisms and points
which are not glued have neighbourhoods which are not, the glued space is an oriented Hausdorff
manifold.

## Main results

* `Manifold.exists_openPartGluing`: the glued manifold.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {ι E H N Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Near the parameter `x` of the map `j`, an orientation preserving local diffeomorphism which
takes `x` to `y` changes this parameter to one of the map `j'`. -/
def IsPartChange (o : Orientation I N) (j j' : N → Z) (x y : N) : Prop :=
  ∃ φ : N → N, φ x = y ∧ IsLocalDiffeomorphAt I I ∞ φ x ∧ o.PreservesAt o φ x ∧
    ∀ᶠ z in 𝓝 x, j' (φ z) = j z

/-- A change of parameters can be inverted. -/
theorem IsPartChange.symm {o : Orientation I N} {j j' : N → Z} {x y : N}
    (h : IsPartChange o j j' x y) : IsPartChange o j' j y x := by
  obtain ⟨φ, rfl, ⟨Φ, hx, he⟩, ho, hj⟩ := h
  have he' : φ =ᶠ[𝓝 x] Φ := Filter.mem_of_superset (Φ.open_source.mem_nhds hx) he
  have hy : φ x = Φ x := he hx
  have hs : φ x ∈ Φ.target := hy ▸ Φ.map_source hx
  have hxy : Φ.symm (φ x) = x := hy ▸ Φ.left_inv hx
  have hl : IsLocalDiffeomorphAt I I ∞ Φ.symm (φ x) := ⟨Φ.symm, hs, fun _ _ => rfl⟩
  refine ⟨Φ.symm, hxy, hl, ?_, ?_⟩
  · refine ho.of_comp_right ?_ (hl.mdifferentiableAt (by simp))
      (IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φ, hx, he⟩ (by simp))
    refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_source.mem_nhds hx] with z hz
    rw [comp_apply, he hz]
    exact (Φ.left_inv hz).symm
  · have h1 : Tendsto Φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa only [ContinuousAt, hxy] using hl.contMDiffAt.continuousAt
    filter_upwards [h1.eventually hj, h1.eventually (Φ.open_source.mem_nhds hx),
      Φ.open_target.mem_nhds hs] with z hz hz' hzt
    rw [← hz, he hz']
    exact congrArg j' (Φ.right_inv hzt)

open Classical in
/-- **Open parts of a manifold glued together.**  The maps `j i` say which points of the open
subsets `U i` are glued.  The points of the glued manifold are their values. -/
theorem exists_openPartGluing [FiniteDimensional ℝ E] [T2Space N] (o : Orientation I N)
    {U : ι → Opens N} {j : ι → N → Z} (hne : ∃ i, (U i : Set N).Nonempty)
    (hj : ∀ i, InjOn (j i) (U i))
    (ht : ∀ i k, i ≠ k → ∀ x ∈ U i, ∀ y ∈ U k, j i x = j k y → IsPartChange o (j i) (j k) x y)
    (hs : ∀ i k, i ≠ k → ∀ x ∈ U i, ∀ y ∈ U k, j i x ≠ j k y →
      ∀ᶠ p in 𝓝 (x, y), p.1 ∈ U i → p.2 ∈ U k → j i p.1 ≠ j k p.2) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace H X)
      (_ : IsManifold I ∞ X) (oX : Orientation I X) (π : Z → X),
      (∀ x, ∃ i, ∃ a ∈ U i, π (j i a) = x) ∧
      (∀ i k, ∀ a ∈ U i, ∀ b ∈ U k, π (j i a) = π (j k b) ↔ j i a = j k b) ∧
      ∀ i, ∀ a ∈ U i, IsLocalDiffeomorphAt I I ∞ (fun a => π (j i a)) a ∧
        o.PreservesAt oX (fun a => π (j i a)) a := by
  let X := {z // ∃ i, ∃ a ∈ U i, j i a = z}
  let q (i : ι) (a : U i) : X := ⟨j i a, i, a, a.2, rfl⟩
  have hq (i : ι) : Injective (q i) := fun a b h =>
    Subtype.ext (hj i a.2 b.2 (congrArg Subtype.val h))
  obtain ⟨tX, cX, mX, oX, hX⟩ := exists_familyGluing (fun i => o.restrictOpens (U i)) hq
    (fun ⟨z, i, a, ha, h⟩ => ⟨i, ⟨a, ha⟩, Subtype.ext h⟩) fun i k x y h hik => by
      obtain ⟨φ, hφ, hl, ho, he⟩ := ht i k hik x x.2 y y.2 (congrArg Subtype.val h)
      have hk : ∀ᶠ z in 𝓝 (x : N), φ z ∈ U k :=
        hl.contMDiffAt.continuousAt ((U k).isOpen.mem_nhds (hφ ▸ y.2))
      let φ' : U i → U k := fun z => if h : φ z ∈ U k then ⟨φ z, h⟩ else y
      have hφ' : Subtype.val ∘ φ' =ᶠ[𝓝 x] φ ∘ Subtype.val := by
        filter_upwards [continuous_subtype_val.continuousAt.eventually hk] with z hz
        simp only [φ', comp_apply, dif_pos hz]
      have hc : ContMDiffAt I I ∞ φ' x := contMDiffWithinAt_opens_iff.2 <|
        (hl.contMDiffAt.comp x (contMDiff_subtype_val x)).congr_of_eventuallyEq hφ'
      refine ⟨φ', Subtype.ext (hφ'.self_of_nhds.trans hφ), hc, ?_, ?_⟩
      · refine Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U k → N))
          (o.restrictOpens_preserves (U k) _) ?_
          (contMDiff_subtype_val.mdifferentiable (n := 1) (by simp) _)
          (hc.mdifferentiableAt (by simp))
        exact (ho.comp (o.restrictOpens_preserves (U i) x) (hl.mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiable (n := 1) (by simp) _)).congr_of_eventuallyEq
            hφ'.symm
      · filter_upwards [hφ', continuous_subtype_val.continuousAt.eventually he] with z hz hz'
        exact Subtype.ext ((congrArg (j k) hz).trans hz')
  have hXT : T2Space X := by
    refine t2Space_iff_nhds.2 fun {x y} hxy => ?_
    obtain ⟨_, i, a, ha, rfl⟩ := x
    obtain ⟨_, k, b, hb, rfl⟩ := y
    obtain rfl | hik := eq_or_ne i k
    · have hab : (⟨a, ha⟩ : U i) ≠ ⟨b, hb⟩ := fun h => hxy (congrArg (q i) h)
      obtain ⟨A, hA, B, hB, hAB⟩ := t2Space_iff_nhds.1 inferInstance hab
      exact ⟨q i '' A, (hX i).1.image_mem_nhds.2 hA, q i '' B, (hX i).1.image_mem_nhds.2 hB,
        (disjoint_image_iff (hq i)).2 hAB⟩
    · have h1 := hs i k hik a ha b hb fun h => hxy (Subtype.ext h)
      rw [nhds_prod_eq] at h1
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 h1
      refine ⟨q i '' (Subtype.val ⁻¹' {z | A z}), (hX i).1.image_mem_nhds (x := ⟨a, ha⟩) |>.2
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hA),
        q k '' (Subtype.val ⁻¹' {z | B z}), (hX k).1.image_mem_nhds (x := ⟨b, hb⟩) |>.2
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hB), ?_⟩
      rw [disjoint_left]
      rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', h⟩
      exact hAB ha' hb' a'.2 b'.2 (congrArg Subtype.val h).symm
  obtain ⟨i₀, a₀, ha₀⟩ := hne
  let π : Z → X := fun z => if h : ∃ i, ∃ a ∈ U i, j i a = z then ⟨z, h⟩ else q i₀ ⟨a₀, ha₀⟩
  have hπ (i : ι) (a : N) (ha : a ∈ U i) : π (j i a) = q i ⟨a, ha⟩ := dif_pos ⟨i, a, ha, rfl⟩
  refine ⟨X, tX, hXT, cX, mX, oX, π, ?_, fun i k a ha b hb => ?_, fun i a ha => ?_⟩
  · rintro ⟨_, i, a, ha, rfl⟩
    exact ⟨i, a, ha, hπ i a ha⟩
  · rw [hπ i a ha, hπ k b hb]
    exact Subtype.ext_iff
  · have hc : (fun a => π (j i a)) ∘ (Subtype.val : U i → N) = q i := funext fun a => hπ i a a.2
    have hv := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U i) ⟨a, ha⟩
    have hl : IsLocalDiffeomorphAt I I ∞ (fun a => π (j i a)) a :=
      isLocalDiffeomorphAt_of_comp_right hv (hc ▸ (hX i).2.1 _)
    refine ⟨hl, (o.restrictOpens_preserves (U i) ⟨a, ha⟩).of_comp_right ?_
      (hl.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))⟩
    rw [hc]
    exact (hX i).2.2 _

end Manifold
