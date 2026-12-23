/-
The fundamental group of a connected sum of dimension at least three.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.GroupTheory.CoprodFinite
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# The fundamental group of a connected sum

In dimension at least three a punctured ball is simply connected.  So removing a point from a
manifold does not change its fundamental group, and by the Seifert-van Kampen theorem the group
of a connected sum is the free product of the groups of the summands.  In particular, if the
group of the sum is finite, one summand is simply connected and the other has the group of the
sum.

## Main results

* `Manifold3.bijective_map_compl_centre`: deleting the centre of a chart keeps the fundamental
  group.
* `Manifold3.IsConnectedSum.pathConnectedSpace`: a sum of path-connected manifolds is path
  connected.
* `Manifold3.nonempty_coprod_mulEquiv_of_copies`: a space covered by copies of two punctured
  spaces with simply connected overlap has the free product of their groups.
* `Manifold3.IsConnectedSum.nonempty_coprod_mulEquiv`: the group of the sum is the free product.
* `Manifold3.IsConnectedSum.simplyConnected_left_or_right`: if the group of the sum is finite,
  one summand is simply connected and the other one has the same group.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

section Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] {i : E → X}

omit [FiniteDimensional ℝ E] in
/-- The range of a chart on the whole space is simply connected. -/
theorem isSimplyConnected_range_chart (hi : IsOpenEmbedding i) : IsSimplyConnected (range i) := by
  rw [← image_univ, hi.isEmbedding.isSimplyConnected_image]
  have : ContractibleSpace ↥(univ : Set E) := convex_univ.contractibleSpace univ_nonempty
  exact SimplyConnectedSpace.ofContractible _

/-- A chart less its centre is simply connected in dimension at least three. -/
theorem isSimplyConnected_image_compl_zero (hE : 2 < Module.finrank ℝ E)
    (hi : IsOpenEmbedding i) : IsSimplyConnected (i '' {0}ᶜ) := by
  rw [hi.isEmbedding.isSimplyConnected_image, compl_eq_univ_sdiff]
  exact convex_univ.isSimplyConnected_diff_singleton hE isOpen_univ (mem_univ _)

/-- A path-connected space less the centre of a chart of dimension at least three is path
connected. -/
theorem isPathConnected_compl_centre [T1Space X] [PathConnectedSpace X]
    (hE : 2 < Module.finrank ℝ E) (hi : IsOpenEmbedding i) :
    IsPathConnected ({i 0}ᶜ : Set X) := by
  refine isPathConnected_of_isOpen_union_of_inter isOpen_compl_singleton hi.isOpen_range ?_ ?_
  · exact eq_univ_of_forall fun x => (em (x = i 0)).elim (fun h => Or.inr ⟨0, h.symm⟩) Or.inl
  · have h : ({i 0}ᶜ : Set X) ∩ range i = i '' {0}ᶜ := by
      rw [inter_comm, ← sdiff_eq, ← image_univ, ← image_singleton, ← image_sdiff hi.injective,
        compl_eq_univ_sdiff]
    rw [h]
    exact (isSimplyConnected_image_compl_zero hE hi).isPathConnected

/-- In dimension at least three, deleting the centre of a chart does not change the fundamental
group. -/
theorem bijective_map_compl_centre [T1Space X] [PathConnectedSpace X]
    (hE : 2 < Module.finrank ℝ E) (hi : IsOpenEmbedding i) (x : ↥({i 0}ᶜ : Set X)) :
    Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i 0}ᶜ : Set X), X)) x) := by
  refine FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton isClosed_singleton
    hi.isOpen_range ⟨0, rfl⟩ (isSimplyConnected_range_chart hi) ?_ x
  have h : range i \ {i 0} = i '' {0}ᶜ := by
    rw [← image_univ, ← image_singleton, ← image_sdiff hi.injective, compl_eq_univ_sdiff]
  rw [h]
  exact isSimplyConnected_image_compl_zero hE hi

/-- A copy of a punctured path-connected space has the fundamental group of that space. -/
theorem nonempty_mulEquiv_copy [T1Space X] [PathConnectedSpace X]
    (hE : 2 < Module.finrank ℝ E) (hi : IsOpenEmbedding i) {P : Type*} [TopologicalSpace P]
    {j : X → P} (hj : IsEmbedding (({i 0}ᶜ : Set X).domRestrict j)) (x : X)
    (u : ↥(j '' {i 0}ᶜ)) :
    Nonempty (FundamentalGroup ↥(j '' {i 0}ᶜ) u ≃* FundamentalGroup X x) := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_centre hE hi)
  let e : ↥({i 0}ᶜ : Set X) ≃ₜ ↥(j '' {i 0}ᶜ) :=
    hj.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict j _))
  exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e.symm u)).trans
    ((MulEquiv.ofBijective _ (bijective_map_compl_centre hE hi (e.symm u))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x))⟩

variable {Y : Type*} [TopologicalSpace Y] {k : E → Y}

/-- A space covered by open copies of two punctured path-connected spaces which meet in a simply
connected set has as fundamental group the free product of the groups of the two spaces. -/
theorem nonempty_coprod_mulEquiv_of_copies [T1Space X] [T1Space Y] [PathConnectedSpace X]
    [PathConnectedSpace Y] (hE : 2 < Module.finrank ℝ E) (hi : IsOpenEmbedding i)
    (hk : IsOpenEmbedding k) {P : Type*} [TopologicalSpace P] {j : X → P} {l : Y → P}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set X).domRestrict j))
    (hl : IsOpenEmbedding (({k 0}ᶜ : Set Y).domRestrict l))
    (hcov : j '' {i 0}ᶜ ∪ l '' {k 0}ᶜ = univ)
    (hint : IsSimplyConnected (j '' {i 0}ᶜ ∩ l '' {k 0}ᶜ)) (x : X) (y : Y) (z : P) :
    Nonempty (Monoid.Coprod (FundamentalGroup X x) (FundamentalGroup Y y) ≃*
      FundamentalGroup P z) := by
  have hUo : IsOpen (j '' {i 0}ᶜ) := range_domRestrict j _ ▸ hj.isOpen_range
  have hVo : IsOpen (l '' {k 0}ᶜ) := range_domRestrict l _ ▸ hl.isOpen_range
  have hU : IsPathConnected (j '' {i 0}ᶜ) := (isPathConnected_compl_centre hE hi).image'
    (continuousOn_iff_continuous_domRestrict.2 hj.continuous)
  have hV : IsPathConnected (l '' {k 0}ᶜ) := (isPathConnected_compl_centre hE hk).image'
    (continuousOn_iff_continuous_domRestrict.2 hl.continuous)
  have : PathConnectedSpace P := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact hU.union hV hint.isPathConnected.nonempty
  obtain ⟨z₀, hz₀U, hz₀V⟩ := hint.isPathConnected.nonempty
  have hsub : Subsingleton (FundamentalGroup
      ↥(j '' {i 0}ᶜ ∩ l '' {k 0}ᶜ) ⟨z₀, hz₀U, hz₀V⟩) := by
    have : SimplyConnectedSpace ↥(j '' {i 0}ᶜ ∩ l '' {k 0}ᶜ) := hint
    infer_instance
  obtain ⟨e, -, -⟩ := FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union hUo hVo hcov hU hV
    hint.isPathConnected hz₀U hz₀V hsub
  obtain ⟨eU⟩ := nonempty_mulEquiv_copy hE hi hj.isEmbedding x ⟨z₀, hz₀U⟩
  obtain ⟨eV⟩ := nonempty_mulEquiv_copy hE hk hl.isEmbedding y ⟨z₀, hz₀V⟩
  exact ⟨((eU.coprodCongr eV).symm.trans e).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z₀ z)⟩

end Puncture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
  {oP : Manifold.Orientation I P}

/-- The two copies in a connected sum of dimension at least three are open, cover it, and meet in
a simply connected set. -/
theorem IsConnectedSum.exists_open_cover [T1Space M] [T1Space N]
    (hE : 2 < Module.finrank ℝ E) (h : IsConnectedSum oM oN oP) :
    ∃ (i₁ : E → M) (i₂ : E → N) (j₁ : M → P) (j₂ : N → P),
      IsOpenEmbedding i₁ ∧ IsOpenEmbedding i₂ ∧
      IsOpenEmbedding (({i₁ 0}ᶜ : Set M).domRestrict j₁) ∧
      IsOpenEmbedding (({i₂ 0}ᶜ : Set N).domRestrict j₂) ∧
      j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
      IsSimplyConnected (j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by lia)
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, h12, h13, -⟩ :=
    isConnectedSum_iff_mapsInto.1 h
  have hi₁ : IsOpenEmbedding i₁ := h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2
  have hi₂ : IsOpenEmbedding i₂ := h3.isLocalHomeomorph.isOpenEmbedding_of_injective h4
  have e₁ := isOpenEmbedding_restrict_of_isLocalHomeomorphOn h6.isLocalHomeomorphOn h7
    isOpen_compl_singleton
  have e₂ := isOpenEmbedding_restrict_of_isLocalHomeomorphOn h8.isLocalHomeomorphOn h9
    isOpen_compl_singleton
  refine ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, e₁, e₂, h12, ?_⟩
  have hmem : ∀ v : ↥({0}ᶜ : Set E), i₁ (v : E) ∈ ({i₁ 0}ᶜ : Set M) := fun v hv => v.2 (h2 hv)
  let c : ↥({0}ᶜ : Set E) → P := fun v => j₁ (i₁ v)
  have hc : IsEmbedding c :=
    e₁.isEmbedding.comp ((hi₁.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem)
  have hrange : range c = j₁ '' (i₁ '' {0}ᶜ) := by
    rw [image_image]
    exact (image_eq_range (fun v => j₁ (i₁ v)) _).symm
  rw [h13, ← hrange]
  have : SimplyConnectedSpace ↥({0}ᶜ : Set E) := by
    rw [compl_eq_univ_sdiff]
    exact convex_univ.isSimplyConnected_diff_singleton hE isOpen_univ (mem_univ _)
  exact hc.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A connected sum of path-connected manifolds of dimension at least three is path connected. -/
theorem IsConnectedSum.pathConnectedSpace [T1Space M] [T1Space N] [PathConnectedSpace M]
    [PathConnectedSpace N] (hE : 2 < Module.finrank ℝ E) (h : IsConnectedSum oM oN oP) :
    PathConnectedSpace P := by
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, e₁, e₂, hcov, hint⟩ := h.exists_open_cover hE
  have hU : IsPathConnected (j₁ '' {i₁ 0}ᶜ) := (isPathConnected_compl_centre hE hi₁).image'
    (continuousOn_iff_continuous_domRestrict.2 e₁.continuous)
  have hV : IsPathConnected (j₂ '' {i₂ 0}ᶜ) := (isPathConnected_compl_centre hE hi₂).image'
    (continuousOn_iff_continuous_domRestrict.2 e₂.continuous)
  rw [pathConnectedSpace_iff_univ, ← hcov]
  exact hU.union hV hint.isPathConnected.nonempty

/-- The fundamental group of a connected sum of dimension at least three is the free product of
the fundamental groups of the summands. -/
theorem IsConnectedSum.nonempty_coprod_mulEquiv [T1Space M] [T1Space N] [PathConnectedSpace M]
    [PathConnectedSpace N] (hE : 2 < Module.finrank ℝ E) (h : IsConnectedSum oM oN oP)
    (x : M) (y : N) (z : P) :
    Nonempty (Monoid.Coprod (FundamentalGroup M x) (FundamentalGroup N y) ≃*
      FundamentalGroup P z) := by
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, e₁, e₂, hcov, hint⟩ := h.exists_open_cover hE
  exact nonempty_coprod_mulEquiv_of_copies hE hi₁ hi₂ e₁ e₂ hcov hint x y z

/-- If the fundamental group of a connected sum of dimension at least three is finite, then one
of the summands is simply connected and the other one has the fundamental group of the sum. -/
theorem IsConnectedSum.simplyConnected_left_or_right [T1Space M] [T1Space N]
    [PathConnectedSpace M] [PathConnectedSpace N] (hE : 2 < Module.finrank ℝ E)
    (h : IsConnectedSum oM oN oP) (x : M) (y : N) (z : P) [Finite (FundamentalGroup P z)] :
    (SimplyConnectedSpace M ∧ Nonempty (FundamentalGroup N y ≃* FundamentalGroup P z)) ∨
      (SimplyConnectedSpace N ∧ Nonempty (FundamentalGroup M x ≃* FundamentalGroup P z)) := by
  obtain ⟨e⟩ := h.nonempty_coprod_mulEquiv hE x y z
  have : Finite (Monoid.Coprod (FundamentalGroup M x) (FundamentalGroup N y)) :=
    Finite.of_equiv _ e.toEquiv.symm
  rcases Monoid.Coprod.subsingleton_left_or_right (G := FundamentalGroup M x)
    (H := FundamentalGroup N y) with hM | hN
  · refine Or.inl ⟨simply_connected_iff_loops_nullhomotopic.2 ⟨‹_›, fun x' γ => ?_⟩, ⟨?_⟩⟩
    · have : Subsingleton (FundamentalGroup M x') :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x' x).injective.subsingleton
      exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (Subsingleton.elim
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x')))))
    · exact (MulEquiv.ofBijective Monoid.Coprod.inr
        ⟨Monoid.Coprod.inr_injective, fun w => ⟨Monoid.Coprod.snd w, by
          have : Monoid.Coprod.inr.comp (Monoid.Coprod.snd (M := FundamentalGroup M x)
              (N := FundamentalGroup N y)) = MonoidHom.id _ :=
            Monoid.Coprod.hom_ext (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one])
              (MonoidHom.ext fun a => by simp)
          exact DFunLike.congr_fun this w⟩⟩).trans e
  · refine Or.inr ⟨simply_connected_iff_loops_nullhomotopic.2 ⟨‹_›, fun y' γ => ?_⟩, ⟨?_⟩⟩
    · have : Subsingleton (FundamentalGroup N y') :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y' y).injective.subsingleton
      exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (Subsingleton.elim
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y')))))
    · exact (MulEquiv.ofBijective Monoid.Coprod.inl
        ⟨Monoid.Coprod.inl_injective, fun w => ⟨Monoid.Coprod.fst w, by
          have : Monoid.Coprod.inl.comp (Monoid.Coprod.fst (M := FundamentalGroup M x)
              (N := FundamentalGroup N y)) = MonoidHom.id _ :=
            Monoid.Coprod.hom_ext (MonoidHom.ext fun a => by simp)
              (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one])
          exact DFunLike.congr_fun this w⟩⟩).trans e

end Manifold3
