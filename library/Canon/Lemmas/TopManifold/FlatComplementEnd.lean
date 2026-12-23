/-
The complement of a connected locally flat submanifold of codimension at least two has one end.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The end of the complement of a locally flat submanifold

Let `Z` be a closed preconnected subset of a compact Hausdorff space `N`, and suppose that every
point of `Z` has arbitrarily small open neighbourhoods `V` with `V ∖ Z` path connected.  Then the
complement of `Z` has *one end*: every compact subset `L` of the complement lies in a compact
subset `L'` of the complement such that any two points off `L'` are joined by a path off `L`
(`TopManifold.exists_isCompact_forall_joinedIn_compl`).

The hypothesis holds when `Z` has a flat chart of codimension at least two at each of its points
(`TopManifold.HasFlatChartAt.exists_isOpen_isPathConnected_diff`): a ball of `ℝⁿ` centred on the
coordinate plane `ℝᵏ × 0`, `k + 2 ≤ n`, minus that plane is path connected
(`TopManifold.isPathConnected_ball_diff_coordPlane`).
-/

open Set
open scoped Topology

noncomputable section

namespace TopManifold

/-! ### Balls minus a coordinate plane -/

section Plane

variable {n k : ℕ}

/-- The coordinate plane `ℝᵏ × 0` of `ℝⁿ`, as a subspace. -/
def coordPlaneSubmodule (n k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := coordPlane n k
  add_mem' := fun {a b} ha hb i hi => by
    change a i + b i = 0
    rw [ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c a ha i hi => by
    change c * a i = 0
    rw [ha i hi, mul_zero]

@[simp]
theorem coe_coordPlaneSubmodule (n k : ℕ) :
    (coordPlaneSubmodule n k : Set (EuclideanSpace ℝ (Fin n))) = coordPlane n k :=
  rfl

/-- The complement of the coordinate plane `ℝᵏ × 0` in `ℝⁿ` is path connected when the plane has
codimension at least two. -/
theorem isPathConnected_compl_coordPlane (hk : k + 2 ≤ n) :
    IsPathConnected (coordPlane n k)ᶜ := by
  rw [← coe_coordPlaneSubmodule]
  refine isPathConnected_compl_of_one_lt_codim ?_
  -- the projection to the last `n - k` coordinates
  have hlt : ∀ j : Fin (n - k), k + (j : ℕ) < n := fun j => by omega
  let p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (n - k) → ℝ) :=
    LinearMap.pi fun j => (EuclideanSpace.proj (⟨k + j, hlt j⟩ : Fin n)).toLinearMap
  have hp : Function.Surjective p := fun v => by
    refine ⟨WithLp.toLp 2 fun i => if h : k ≤ (i : ℕ) then v ⟨i - k, by omega⟩ else 0,
      funext fun j => ?_⟩
    change (if h : k ≤ k + (j : ℕ) then v ⟨k + j - k, _⟩ else 0) = v j
    rw [dif_pos (Nat.le_add_right k j)]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left k j)
  have hker : LinearMap.ker p = coordPlaneSubmodule n k := by
    ext y
    rw [LinearMap.mem_ker]
    constructor
    · intro h i hi
      have h' := congrFun h ⟨i - k, by omega⟩
      change y ⟨k + (i - k), _⟩ = 0 at h'
      rwa [show (⟨k + ((i : ℕ) - k), hlt ⟨i - k, by omega⟩⟩ : Fin n) = i from
        Fin.ext (Nat.add_sub_cancel' hi)] at h'
    · intro h
      exact funext fun j => h ⟨k + j, hlt j⟩ (Nat.le_add_right k j)
  rw [← hker, (LinearMap.quotKerEquivOfSurjective p hp).rank_eq, rank_fin_fun]
  exact_mod_cast (by omega : 1 < n - k)

/-- A ball of `ℝⁿ` centred on the coordinate plane `ℝᵏ × 0` of codimension at least two, minus
that plane, is path connected. -/
theorem isPathConnected_ball_diff_coordPlane (hk : k + 2 ≤ n) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ coordPlane n k) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ coordPlane n k) := by
  -- the radial map of the whole space onto the ball
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < 1 + ‖x‖ := fun x =>
    add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => c + (r / (1 + ‖x‖)) • x :=
    continuous_const.add ((continuous_const.div (continuous_const.add continuous_norm)
      fun x => (hpos x).ne').smul continuous_id)
  have hc' : c ∈ coordPlaneSubmodule n k := hc
  have himage : (fun x : EuclideanSpace ℝ (Fin n) => c + (r / (1 + ‖x‖)) • x) ''
      (coordPlane n k)ᶜ = Metric.ball c r \ coordPlane n k := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hne : r / (1 + ‖x‖) ≠ 0 := (div_pos hr (hpos x)).ne'
      refine ⟨?_, fun hmem => hx ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr (hpos x)), div_mul_eq_mul_div, div_lt_iff₀ (hpos x)]
        nlinarith [norm_nonneg x]
      · have h1 : c + (r / (1 + ‖x‖)) • x ∈ coordPlaneSubmodule n k := hmem
        exact ((coordPlaneSubmodule n k).smul_mem_iff hne).1
          ((coordPlaneSubmodule n k).add_mem_iff_right hc' |>.1 h1)
    · rintro ⟨hy, hyE⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hs : 0 < r - ‖y - c‖ := sub_pos.2 hy
      refine ⟨(r - ‖y - c‖)⁻¹ • (y - c), fun hmem => hyE ?_, ?_⟩
      · have h1 : (r - ‖y - c‖)⁻¹ • (y - c) ∈ coordPlaneSubmodule n k := hmem
        have h2 : y - c ∈ coordPlaneSubmodule n k :=
          ((coordPlaneSubmodule n k).smul_mem_iff (inv_pos.2 hs).ne').1 h1
        have h3 := (coordPlaneSubmodule n k).add_mem h2 hc'
        rwa [sub_add_cancel] at h3
      · have hnorm : ‖(r - ‖y - c‖)⁻¹ • (y - c)‖ = ‖y - c‖ / (r - ‖y - c‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_eq_div]
        have hscal : r / (1 + ‖y - c‖ / (r - ‖y - c‖)) * (r - ‖y - c‖)⁻¹ = 1 := by
          field_simp
          ring
        change c + (r / (1 + ‖(r - ‖y - c‖)⁻¹ • (y - c)‖)) • (r - ‖y - c‖)⁻¹ • (y - c) = y
        rw [hnorm, smul_smul, hscal, one_smul, add_sub_cancel]
  rw [← himage]
  exact (isPathConnected_compl_coordPlane hk).image hcont

end Plane

/-! ### Punctured neighbourhoods in a flat chart -/

variable {M : Type*} [TopologicalSpace M]

/-- **Small punctured neighbourhoods of a point of a flat submanifold of codimension at least two
are path connected.**  If `Z` has a flat chart of type (α) at its point `z`, with `k + 2 ≤ n`,
then every neighbourhood of `z` contains an open neighbourhood `V` of `z` such that `V ∖ Z` is
path connected. -/
theorem HasFlatChartAt.exists_isOpen_isPathConnected_diff {n k : ℕ} (hk : k + 2 ≤ n) {Z : Set M}
    {z : M} (h : HasFlatChartAt n k Z z) (hz : z ∈ Z) {U : Set M} (hU : U ∈ 𝓝 z) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ IsPathConnected (V \ Z) := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := h
  have hc : Φ z ∈ coordPlane n k := by
    have h1 : Φ z ∈ Φ '' (Φ.source ∩ Z) := mem_image_of_mem Φ ⟨hzΦ, hz⟩
    rw [hΦ] at h1
    exact h1.2
  -- a ball around the image of `z` whose preimage lies in `U`
  have hnhds : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ z) := by
    refine Filter.inter_mem (Φ.open_target.mem_nhds (Φ.map_source hzΦ)) ?_
    refine (Φ.continuousAt_symm (Φ.map_source hzΦ)).preimage_mem_nhds ?_
    rwa [Φ.left_inv hzΦ]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) r, fun x hx => ?_,
    Φ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hzΦ, Metric.mem_ball_self hr⟩, ?_⟩
  · have h1 := (hball hx.2).2
    rwa [mem_preimage, Φ.left_inv hx.1] at h1
  -- the punctured neighbourhood is the image of the punctured ball
  have himage : (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ z) r) \ Z =
      Φ.symm '' (Metric.ball (Φ z) r \ coordPlane n k) := by
    ext x
    constructor
    · rintro ⟨⟨hxΦ, hxB⟩, hxZ⟩
      refine ⟨Φ x, ⟨hxB, fun hxE => hxZ ?_⟩, Φ.left_inv hxΦ⟩
      have h1 : Φ x ∈ Φ '' (Φ.source ∩ Z) := by
        rw [hΦ]
        exact ⟨Φ.map_source hxΦ, hxE⟩
      obtain ⟨x', ⟨hx'Φ, hx'Z⟩, hx'⟩ := h1
      rwa [← Φ.injOn hx'Φ hxΦ hx']
    · rintro ⟨y, ⟨hyB, hyE⟩, rfl⟩
      have hyt : y ∈ Φ.target := (hball hyB).1
      refine ⟨⟨Φ.map_target hyt, ?_⟩, fun hZ => hyE ?_⟩
      · rw [mem_preimage, Φ.right_inv hyt]
        exact hyB
      · have h1 : Φ (Φ.symm y) ∈ Φ '' (Φ.source ∩ Z) :=
          mem_image_of_mem Φ ⟨Φ.map_target hyt, hZ⟩
        rw [hΦ, Φ.right_inv hyt] at h1
        exact h1.2
  rw [himage]
  exact (isPathConnected_ball_diff_coordPlane hk hc hr).image'
    (Φ.continuousOn_symm.mono fun y hy => (hball hy.1).1)

/-! ### One end -/

/-- **The complement of a connected subset with connected punctured neighbourhoods has one end.**
Let `Z` be a closed preconnected subset of a compact Hausdorff space such that every point of `Z`
has arbitrarily small open neighbourhoods `V` with `V ∖ Z` path connected.  Then every compact
subset `L` of the complement of `Z` lies in a compact subset `L'` of the complement such that any
two points of the complement off `L'` are joined by a path in the complement off `L`. -/
theorem exists_isCompact_forall_joinedIn_compl {N : Type*} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] {Z : Set N} (hZ : IsClosed Z) (hZc : IsPreconnected Z)
    (hloc : ∀ z ∈ Z, ∀ U ∈ 𝓝 z, ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ IsPathConnected (V \ Z))
    {L : Set ↥Zᶜ} (hL : IsCompact L) :
    ∃ L' : Set ↥Zᶜ, IsCompact L' ∧ L ⊆ L' ∧ ∀ x, x ∉ L' → ∀ y, y ∉ L' → JoinedIn Lᶜ x y := by
  classical
  -- neighbourhoods of the points of `Z` which miss `L`, with connected punctured part
  have hLc : IsClosed (Subtype.val '' L : Set N) := (hL.image continuous_subtype_val).isClosed
  have hLZ : ∀ z ∈ Z, (Subtype.val '' L : Set N)ᶜ ∈ 𝓝 z := fun z hz =>
    hLc.isOpen_compl.mem_nhds (by
      rintro ⟨x, -, rfl⟩
      exact x.2 hz)
  choose! V hVL hVo hzV hVpc using fun z hz => hloc z hz _ (hLZ z hz)
  obtain ⟨t, htZ, hcover⟩ := hZ.isCompact.elim_nhds_subcover V fun z hz =>
    (hVo z hz).mem_nhds (hzV z hz)
  -- the union of the punctured neighbourhoods is path connected
  have hP : ∀ a ∈ (⋃ z ∈ t, V z) \ Z, ∀ b ∈ (⋃ z ∈ t, V z) \ Z,
      JoinedIn ((⋃ z ∈ t, V z) \ Z) a b := by
    intro a ha
    have hsub : ∀ z ∈ t, V z \ Z ⊆ (⋃ z ∈ t, V z) \ Z := fun z hz =>
      sdiff_subset_sdiff_left (subset_biUnion_of_mem (u := V) hz)
    -- a punctured neighbourhood which meets the path component of `a` lies in it
    have hgood : ∀ z ∈ t, ∀ p ∈ V z \ Z, JoinedIn ((⋃ z ∈ t, V z) \ Z) a p →
        ∀ q ∈ V z \ Z, JoinedIn ((⋃ z ∈ t, V z) \ Z) a q := fun z hz p hp hap q hq =>
      hap.trans (((hVpc z (htZ z hz)).joinedIn p hp q hq).mono (hsub z hz))
    by_contra hcon
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ (⋃ z ∈ t, V z) \ Z, ¬ JoinedIn ((⋃ z ∈ t, V z) \ Z) a b := by
      by_contra h
      exact hcon fun b hb => not_not.1 fun hab => h ⟨b, hb, hab⟩
    -- the neighbourhoods whose punctured part lies in the path component of `a`, and the others
    let G : Set N := ⋃ z ∈ {z : N | z ∈ t ∧ ∀ q ∈ V z \ Z, JoinedIn ((⋃ z ∈ t, V z) \ Z) a q}, V z
    let B : Set N := ⋃ z ∈ {z : N | z ∈ t ∧ ¬ ∀ q ∈ V z \ Z, JoinedIn ((⋃ z ∈ t, V z) \ Z) a q}, V z
    have hGo : IsOpen G := isOpen_biUnion fun z hz => hVo z (htZ z hz.1)
    have hBo : IsOpen B := isOpen_biUnion fun z hz => hVo z (htZ z hz.1)
    have hZGB : Z ⊆ G ∪ B := fun x hx => by
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcover hx)
      by_cases hg : ∀ q ∈ V z \ Z, JoinedIn ((⋃ z ∈ t, V z) \ Z) a q
      · exact Or.inl (mem_biUnion (show z ∈ {z : N | z ∈ t ∧ _} from ⟨hzt, hg⟩) hxz)
      · exact Or.inr (mem_biUnion (show z ∈ {z : N | z ∈ t ∧ _} from ⟨hzt, hg⟩) hxz)
    have hG : (Z ∩ G).Nonempty := by
      obtain ⟨z₀, hz₀t, haz₀⟩ := mem_iUnion₂.1 ha.1
      exact ⟨z₀, htZ z₀ hz₀t, mem_biUnion (show z₀ ∈ {z : N | z ∈ t ∧ _} from
        ⟨hz₀t, hgood z₀ hz₀t a ⟨haz₀, ha.2⟩ (JoinedIn.refl ha)⟩) (hzV z₀ (htZ z₀ hz₀t))⟩
    have hB : (Z ∩ B).Nonempty := by
      obtain ⟨z₁, hz₁t, hbz₁⟩ := mem_iUnion₂.1 hb.1
      exact ⟨z₁, htZ z₁ hz₁t, mem_biUnion (show z₁ ∈ {z : N | z ∈ t ∧ _} from
        ⟨hz₁t, fun h => hab (h b ⟨hbz₁, hb.2⟩)⟩) (hzV z₁ (htZ z₁ hz₁t))⟩
    obtain ⟨z, hzZ, hzG, hzB⟩ := hZc G B hGo hBo hZGB hG hB
    obtain ⟨z', ⟨hz't, hz'g⟩, hzz'⟩ := mem_iUnion₂.1 hzG
    obtain ⟨z'', ⟨hz''t, hz''b⟩, hzz''⟩ := mem_iUnion₂.1 hzB
    obtain ⟨V₀, hV₀, -, -, hV₀pc⟩ := hloc z hzZ (V z' ∩ V z'')
      (Filter.inter_mem ((hVo z' (htZ z' hz't)).mem_nhds hzz')
        ((hVo z'' (htZ z'' hz''t)).mem_nhds hzz''))
    obtain ⟨p, hp⟩ := hV₀pc.nonempty
    exact hz''b (hgood z'' hz''t p ⟨(hV₀ hp.1).2, hp.2⟩ (hz'g p ⟨(hV₀ hp.1).1, hp.2⟩))
  -- the compact set
  have hKc : IsCompact (Subtype.val ⁻¹' (⋃ z ∈ t, V z)ᶜ : Set ↥Zᶜ) := by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2
      (isOpen_biUnion fun z hz => hVo z (htZ z hz)).isClosed_compl.isCompact
    rw [Subtype.range_coe]
    exact compl_subset_compl.2 hcover
  refine ⟨Subtype.val ⁻¹' (⋃ z ∈ t, V z)ᶜ, hKc, fun x hx hxV => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 hxV
    exact hVL z (htZ z hzt) hxz ⟨x, hx, rfl⟩
  · have hx' : (x : N) ∈ (⋃ z ∈ t, V z) \ Z := ⟨not_not.1 hx, x.2⟩
    have hy' : (y : N) ∈ (⋃ z ∈ t, V z) \ Z := ⟨not_not.1 hy, y.2⟩
    have hj := hP x hx' y hy'
    -- the path lies in the complement of `Z`, off `L`
    refine ⟨⟨⟨fun s => ⟨hj.somePath s, (hj.somePath_mem s).2⟩,
      hj.somePath.continuous.subtype_mk _⟩, Subtype.ext hj.somePath.source,
      Subtype.ext hj.somePath.target⟩, fun s hs => ?_⟩
    obtain ⟨z, hzt, hsz⟩ := mem_iUnion₂.1 (hj.somePath_mem s).1
    exact hVL z (htZ z hzt) hsz ⟨_, hs, rfl⟩

end TopManifold
