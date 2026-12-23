/-
A cycle generating the local homology of the manifold glued from two pieces.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Closed.GlueChains
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Glued
import Canon.Lemmas.TopManifold.Boundary

/-!
# The fundamental cycle of the glued manifold

Two bounded manifolds with relative fundamental cycles and a connected common boundary glue to a
closed manifold with a cycle that generates the local homology everywhere.  No relation between
the boundaries of the two cycles is assumed.

Route: the two cycles, moved a little across the seam along the collar, generate on a band around
it, so agree there up to one sign, and glue.

## Main results

* `FarTopology.Rank.exists_shift`: moving across the seam.
* `FarTopology.Rank.exists_isLocallyGenerating_glued`: the cycle.
-/

open AlgebraicTopology Set Topology TopManifold TopManifold.IsRhoInvariant TopologicalFour.LTwo
open FarTopology.Rho

noncomputable section

namespace FarTopology.Rank

variable {M V W Y : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace Y] {iV : C(M, V)} {iW : C(M, W)}

/-- The change of the collar parameter that moves the seam to the level `c`. -/
def shiftLevel (c s : ℝ) : ℝ := s + c * max 0 (1 - |s| / 2)

/-- The seam goes to the level `c`. -/
theorem shiftLevel_zero (c : ℝ) : shiftLevel c 0 = c := by simp [shiftLevel]

/-- The parameters at distance two from the seam stay. -/
theorem shiftLevel_of_two_le (c : ℝ) {s : ℝ} (hs : 2 ≤ |s|) : shiftLevel c s = s := by
  rw [shiftLevel, max_eq_left (by linarith), mul_zero, add_zero]

/-- The change is continuous. -/
theorem continuous_shiftLevel (c : ℝ) : Continuous (shiftLevel c) := by
  unfold shiftLevel
  fun_prop

/-- The change is increasing. -/
theorem strictMono_shiftLevel {c : ℝ} (hc : |c| ≤ 1) : StrictMono (shiftLevel c) := by
  intro a b hab
  have h : |max 0 (1 - |b| / 2) - max 0 (1 - |a| / 2)| ≤ (b - a) / 2 := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; linarith) ?_)
    rw [show 1 - |b| / 2 - (1 - |a| / 2) = (|a| - |b|) / 2 by ring, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) (by norm_num)
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)]
  have h2 : |c * (max 0 (1 - |b| / 2) - max 0 (1 - |a| / 2))| ≤ (b - a) / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h
  simp only [shiftLevel]
  linarith [(abs_le.1 h2).1]

/-- The change takes every value. -/
theorem surjective_shiftLevel {c : ℝ} (hc : |c| ≤ 1) : Function.Surjective (shiftLevel c) := by
  intro t
  have h : ∀ s, |shiftLevel c s - s| ≤ 1 := fun s => by
    rw [shiftLevel, add_sub_cancel_left, abs_mul, abs_of_nonneg (le_max_left 0 (1 - |s| / 2))]
    exact mul_le_one₀ hc (le_max_left _ _)
      (max_le zero_le_one (by linarith [abs_nonneg s]))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show t - 1 ≤ t + 1 by linarith)
    (continuous_shiftLevel c).continuousOn (show t ∈ Icc _ _ from
      ⟨by linarith [(abs_le.1 (h (t - 1))).2], by linarith [(abs_le.1 (h (t + 1))).1]⟩)
  exact ⟨s, hs⟩

variable [CompactSpace Y] [T2Space Y] [CompactSpace M]

/-- A homeomorphism that moves the middle level of a seam to the level `c` along the collar and
fixes everything off the collar. -/
theorem exists_shift (S : Seam Y M) {c : ℝ} (hc : |c| ≤ 1) :
    ∃ Φ : Y ≃ₜ Y, (∀ s y, Φ (S.collar (s, y)) = S.collar (shiftLevel c s, y)) ∧
      ∀ x ∉ range S.collar, Φ x = x := by
  set f : C(Y, Y) := (S.push (shiftLevel c) (continuous_shiftLevel c)
    fun s => shiftLevel_of_two_le c).comp ⟨fun x => (1, x), by fun_prop⟩
  have hf : ∀ s y, f (S.collar (s, y)) = S.collar (shiftLevel c s, y) := fun s y =>
    S.push_one_collar (continuous_shiftLevel c) (fun s => shiftLevel_of_two_le c) s y
  have hoff : ∀ x ∉ range S.collar, f x = x := fun x hx => S.pushFun_of_notMem _ 1 hx
  have hinj : Function.Injective f := by
    intro x x' h
    by_cases hx : x ∈ range S.collar <;> by_cases hx' : x' ∈ range S.collar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hx
      obtain ⟨⟨s', y'⟩, rfl⟩ := hx'
      rw [hf, hf] at h
      obtain ⟨hs, rfl⟩ := Prod.ext_iff.1 (S.isOpenEmbedding.injective h)
      rw [(strictMono_shiftLevel hc).injective hs]
    · obtain ⟨⟨s, y⟩, rfl⟩ := hx
      rw [hf, hoff x' hx'] at h
      exact absurd ⟨_, h⟩ hx'
    · obtain ⟨⟨s', y'⟩, rfl⟩ := hx'
      rw [hf, hoff x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hoff x hx, hoff x' hx'] at h
  have hsurj : Function.Surjective f := fun x => by
    by_cases hx : x ∈ range S.collar
    · obtain ⟨⟨t, y⟩, rfl⟩ := hx
      obtain ⟨s, rfl⟩ := surjective_shiftLevel hc t
      exact ⟨_, hf s y⟩
    · exact ⟨x, hoff x hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
    f.continuous, hf, hoff⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace M] in
/-- A piece moved by a homeomorphism of a space without boundary is a piece. -/
theorem IsPiece.homeomorph_comp {P : Type} [TopologicalSpace P] (hY : boundary 4 Y = ∅)
    {e : C(P, Y)} (he : IsPiece e) (Φ : Y ≃ₜ Y) : IsPiece ((Φ : C(Y, Y)).comp e) :=
  ⟨Φ.isClosedEmbedding.comp he.1, fun p _ => by simp [hY], Φ.isOpenEmbedding.comp he.2.2⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace M] in
/-- The image of the open first manifold is the complement of the second piece. -/
theorem image_compl_boundary_eA (G : Glued iV iW Y) (hbV : range iV = boundary 4 V) :
    G.eA '' (boundary 4 V)ᶜ = G.seam.Bᶜ := by
  rw [← hbV, image_compl_eq_range_sdiff_image G.isEmbedding_eA.injective, ← range_comp,
    ← ContinuousMap.coe_comp, G.eA_comp, G.range_eA, ← G.seam.inter_eq, sdiff_self_inter]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨(G.seam.union.symm.subset (mem_univ x)).resolve_right h, h⟩⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace M] in
/-- The image of the open second manifold is the complement of the first piece. -/
theorem image_compl_boundary_eB (G : Glued iV iW Y) (hbW : range iW = boundary 4 W) :
    G.eB '' (boundary 4 W)ᶜ = G.seam.Aᶜ := by
  rw [← hbW, image_compl_eq_range_sdiff_image G.isEmbedding_eB.injective, ← range_comp,
    ← ContinuousMap.coe_comp, G.eB_comp, G.range_eB, ← G.seam.inter_eq, inter_comm,
    sdiff_self_inter]
  ext x
  exact ⟨fun h => h.2, fun h => ⟨(G.seam.union.symm.subset (mem_univ x)).resolve_left h, h⟩⟩

omit [CompactSpace Y] [T2Space Y] [CompactSpace M] in
/-- The glued manifold has no boundary. -/
theorem boundary_eq_empty_of_glued (G : Glued iV iW Y) : boundary 4 Y = ∅ :=
  boundary_eq_empty_of_forall_exists_chart G.exists_chart

omit [CompactSpace Y] [T2Space Y] [CompactSpace M] in
/-- The two manifolds are pieces of the glued one. -/
theorem isPiece_glued (G : Glued iV iW Y) (hbV : range iV = boundary 4 V)
    (hbW : range iW = boundary 4 W) : IsPiece G.eA ∧ IsPiece G.eB := by
  refine ⟨⟨⟨G.isEmbedding_eA, G.range_eA ▸ G.seam.isClosed_A⟩,
      fun p _ => by simp [boundary_eq_empty_of_glued G],
      G.isEmbedding_eA.comp IsEmbedding.subtypeVal, ?_⟩,
    ⟨⟨G.isEmbedding_eB, G.range_eB ▸ G.seam.isClosed_B⟩,
      fun p _ => by simp [boundary_eq_empty_of_glued G],
      G.isEmbedding_eB.comp IsEmbedding.subtypeVal, ?_⟩⟩
  · rw [range_domRestrict, image_compl_boundary_eA G hbV]
    exact G.seam.isClosed_B.isOpen_compl
  · rw [range_domRestrict, image_compl_boundary_eB G hbW]
    exact G.seam.isClosed_A.isOpen_compl

/-- **The cycle of the glued manifold.** -/
theorem exists_isLocallyGenerating_glued [PreconnectedSpace M] [Nonempty M]
    (hV : IsTopologicalManifold 4 V) (hW : IsTopologicalManifold 4 W) (G : Glued iV iW Y)
    (hbV : range iV = boundary 4 V) (hbW : range iW = boundary 4 W)
    {zV : singularChain V 4} (hzV : IsRelativeFundamentalCycle zV)
    {zW : singularChain W 4} (hzW : IsRelativeFundamentalCycle zW) :
    ∃ z : singularChain Y 4, IsLocallyGenerating z := by
  obtain ⟨heA, heB⟩ := isPiece_glued G hbV hbW
  have h0 := boundary_eq_empty_of_glued G
  set S := G.seam
  obtain ⟨ΦA, hΦA, hΦA'⟩ := exists_shift S (c := -1) (by norm_num)
  obtain ⟨ΦB, hΦB, hΦB'⟩ := exists_shift S (c := 1) (by norm_num)
  set fA : C(V, Y) := (ΦA : C(Y, Y)).comp G.eA
  set fB : C(W, Y) := (ΦB : C(Y, Y)).comp G.eB
  -- the two thickened pieces
  have hsubA : S.nhdA ⊆ fA '' (boundary 4 V)ᶜ := by
    rw [ContinuousMap.coe_comp, image_comp, image_compl_boundary_eA G hbV]
    intro x hx
    obtain ⟨x', rfl⟩ := ΦA.surjective x
    refine mem_image_of_mem ΦA fun hB => ?_
    by_cases hc : x' ∈ range S.collar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hc
      have hs : shiftLevel (-1) s ≤ -1 := by
        have := (strictMono_shiftLevel (c := -1) (by norm_num)).monotone ((S.mem_B s y).1 hB)
        rwa [shiftLevel_zero] at this
      rw [hΦA] at hx
      rcases hx with hx | ⟨⟨t, y'⟩, ⟨ht, -⟩, he⟩
      · linarith [(S.mem_A _ _).1 hx]
      · rw [(Prod.ext_iff.1 (S.isOpenEmbedding.injective he)).1] at ht
        exact not_lt.2 hs ht
    · rw [hΦA' x' hc] at hx
      rcases hx with hx | ⟨q, -, hq⟩
      · obtain ⟨y, hy⟩ := S.inter ⟨hx, hB⟩
        exact hc ⟨_, hy⟩
      · exact hc ⟨q, hq⟩
  have hsubB : S.nhdB ⊆ fB '' (boundary 4 W)ᶜ := by
    rw [ContinuousMap.coe_comp, image_comp, image_compl_boundary_eB G hbW]
    intro x hx
    obtain ⟨x', rfl⟩ := ΦB.surjective x
    refine mem_image_of_mem ΦB fun hA => ?_
    by_cases hc : x' ∈ range S.collar
    · obtain ⟨⟨s, y⟩, rfl⟩ := hc
      have hs : 1 ≤ shiftLevel 1 s := by
        have := (strictMono_shiftLevel (c := 1) (by norm_num)).monotone ((S.mem_A s y).1 hA)
        rwa [shiftLevel_zero] at this
      rw [hΦB] at hx
      rcases hx with hx | ⟨⟨t, y'⟩, ⟨ht, -⟩, he⟩
      · linarith [(S.mem_B _ _).1 hx]
      · rw [(Prod.ext_iff.1 (S.isOpenEmbedding.injective he)).1] at ht
        exact not_lt.2 hs ht
    · rw [hΦB' x' hc] at hx
      rcases hx with hx | ⟨q, -, hq⟩
      · obtain ⟨y, hy⟩ := S.inter ⟨hA, hx⟩
        exact hc ⟨_, hy⟩
      · exact hc ⟨q, hq⟩
  have gA : ∀ x ∈ S.nhdA, GeneratesAt (singularChainPush 4 fA zV) x := fun x hx =>
    generatesAt_push hV (heA.homeomorph_comp h0 ΦA) hzV (hsubA hx)
  have gB : ∀ x ∈ S.nhdB, GeneratesAt (singularChainPush 4 fB zW) x := fun x hx =>
    generatesAt_push hW (heB.homeomorph_comp h0 ΦB) hzW (hsubB hx)
  have bA : singularChainBoundary Y 4 (singularChainPush 4 fA zV) ∈
      singularChainsIn Y S.nhdAᶜ 3 := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn 3 fA ?_ hzV.1
    rintro p hp hfp
    obtain ⟨q, hq, hqp⟩ := hsubA hfp
    exact hq ((heA.homeomorph_comp h0 ΦA).1.injective hqp ▸ hp)
  have bB : singularChainBoundary Y 4 (singularChainPush 4 fB zW) ∈
      singularChainsIn Y S.nhdBᶜ 3 := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn 3 fB ?_ hzW.1
    rintro p hp hfp
    obtain ⟨q, hq, hqp⟩ := hsubB hfp
    exact hq ((heB.homeomorph_comp h0 ΦB).1.injective hqp ▸ hp)
  -- agreement on the band
  set U : Set Y := S.collar '' (Ioo (-1) 1 ×ˢ univ)
  have hU : IsPreconnected U :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ S.collar.continuous.continuousOn
  have hUA : U ⊆ S.nhdA := fun _ ⟨q, hq, h⟩ => Or.inr ⟨q, ⟨hq.1.1, hq.2⟩, h⟩
  have hUB : U ⊆ S.nhdB := fun _ ⟨q, hq, h⟩ => Or.inr ⟨q, ⟨hq.1.2, hq.2⟩, h⟩
  obtain ⟨y₀⟩ := ‹Nonempty M›
  have hx₀ : S.mid y₀ ∈ U := ⟨(0, y₀), ⟨by norm_num, trivial⟩, rfl⟩
  obtain ⟨u, hu, hu₀⟩ :=
    (gB _ (hUB hx₀)).exists_unit (gA _ (hUA hx₀)) (G.exists_chart _)
  set c₁ := singularChainPush 4 fA zV
  set c₂ := u • singularChainPush 4 fB zW
  have bB' : singularChainBoundary Y 4 c₂ ∈ singularChainsIn Y S.nhdBᶜ 3 := by
    rw [map_zsmul]
    exact zsmul_mem bB u
  have hloc : ∀ x ∈ U, HomologousRel {x}ᶜ (c₁ - c₂) 0 := fun x hx =>
    homologousRel_zero_of_isPreconnected hU (fun y _ => G.exists_chart y)
      (by
        rw [map_sub]
        exact sub_mem (singularChainsIn_mono (compl_subset_compl.2 hUA) _ bA)
          (singularChainsIn_mono (compl_subset_compl.2 hUB) _ bB'))
      hx₀ (by simpa [sub_eq_add_neg] using hu₀.add (HomologousRel.refl _ (-c₂))) hx
  exact exists_isLocallyGenerating_of_agree G.exists_chart S.isClosed_A.isCompact
    S.isClosed_B.isCompact S.union
    (singularChainsIn_mono (compl_subset_compl.2 subset_union_left) _ bA)
    (singularChainsIn_mono (compl_subset_compl.2 subset_union_left) _ bB')
    (fun x hx => gA x (Or.inl hx)) (fun x hx => (gB x (Or.inl hx)).zsmul hu)
    fun x hx => hloc x (by
      obtain ⟨y, rfl⟩ := S.inter hx
      exact ⟨(0, y), ⟨by norm_num, trivial⟩, rfl⟩)

end FarTopology.Rank

end
