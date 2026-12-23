/-
The part of a fundamental cycle near the centre of the ball and its trace on the sphere.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.TopologicalTheories.Rank.Closed.GlueChains
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.Duality.Orientation
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# The centre of the ball

A fundamental cycle of the glued space, made small, is a chain of the inner ball and chains each
missing one of any two disjoint supports.  The boundary of the chain of the inner ball projects to
a cycle of the sphere, which is, up to sign, a fundamental cycle missing in each simplex one of any
two disjoint seam images.

## Main results

* `FarTopology.Rank.Base.IsSeamGlued.exists_central_split`: the splitting.
* `FarTopology.Rank.Base.IsSeamGlued.exists_isUnit_trace`: the cycle of the sphere.
-/

open Set Metric Topology AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsRhoInvariant
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier)

section Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The simplices of a sum of chains of two sets lie in one of them. -/
theorem forall_support_of_mem_sup {U V : Set X} {c : singularChain X n}
    (hc : c ∈ singularChainsIn X U n ⊔ singularChainsIn X V n) :
    ∀ σ ∈ c.support, (∀ t, toMap σ t ∈ U) ∨ ∀ t, toMap σ t ∈ V := by
  classical
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hc
  intro σ hσ
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
  · exact Or.inl ((mem_singularChainsIn_iff u).1 hu σ h)
  · exact Or.inr ((mem_singularChainsIn_iff v).1 hv σ h)

/-- Chains whose simplices lie in one of two sets are sums of chains of the two sets. -/
theorem mem_sup_of_forall_support {U V : Set X} {c : singularChain X n}
    (hc : ∀ σ ∈ c.support, (∀ t, toMap σ t ∈ U) ∨ ∀ t, toMap σ t ∈ V) :
    c ∈ singularChainsIn X U n ⊔ singularChainsIn X V n := by
  have h := singularChainPush_mem_sup_of_forall_support (ContinuousMap.id X) hc
  rwa [show singularChainPush n (ContinuousMap.id X) c = c from Finsupp.mapDomain_id] at h

/-- A simplex of a chain, pushed along an injective map, is one of the pushed chain. -/
theorem map_mem_support_push {f : C(X, Y)} (hf : Function.Injective f) {c : singularChain X n}
    {σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk n))}
    (hσ : σ ∈ c.support) : singularSimplexMap n f σ ∈ (singularChainPush n f c).support := by
  classical
  rw [singularChainPush, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
  exact Finset.mem_image_of_mem _ hσ

/-- The boundary of a chain of two sets is one. -/
theorem boundary_mem_sup {U V : Set X} {c : singularChain X (n + 1)}
    (hc : c ∈ singularChainsIn X U (n + 1) ⊔ singularChainsIn X V (n + 1)) :
    singularChainBoundary X (n + 1) c ∈ singularChainsIn X U n ⊔ singularChainsIn X V n := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (singularChainBoundary_mem_singularChainsIn (n := n + 1) hu))
    (Submodule.mem_sup_right (singularChainBoundary_mem_singularChainsIn (n := n + 1) hv))

end Chains

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)} {W : Type} [TopologicalSpace W]
  {j : C(Ball₄, W)} {j₂ : C(Manifold3.smoothHandlebody g × Circle, W)}

/-- The half ball in the glued space. -/
def innerBall (j : C(Ball₄, W)) : Set W :=
  j '' {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 / 2}

/-- Off the solid lie the images of the points inside the ball. -/
theorem IsSeamGlued.notMem_range_solid (h : IsSeamGlued β j j₂) {b : Ball₄}
    (hb : ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 1) : j b ∉ range j₂ := by
  rintro ⟨y, hy⟩
  obtain ⟨q, -, rfl, -⟩ := h.meet b y hy.symm
  exact hb.ne (norm_ballPoint _)

/-- **The splitting of a fundamental cycle.** -/
theorem IsSeamGlued.exists_central_split [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z) {ι : Type} [Finite ι]
    {Z : ι → Set (Manifold3.smoothHandlebody g × Circle)} (hZ : ∀ k, IsAdmissible (Z k)) :
    ∃ (zB : singularChain Ball₄ 4) (zR v : singularChain W 4) (w : singularChain W 5),
      zB ∈ singularChainsIn Ball₄ {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} 4 ∧
      v ∈ singularChainsIn W (boundary 4 W) 4 ∧
      zR ∈ singularChainsIn W (innerBall j)ᶜ 4 ∧
      (∀ k k', Disjoint (Z k) (Z k') → zR ∈ singularChainsIn W (support β j j₂ (Z k))ᶜ 4 ⊔
        singularChainsIn W (support β j j₂ (Z k'))ᶜ 4) ∧
      singularChainBoundary W 5 w = z - singularChainPush 4 j zB - zR - v ∧
      singularChainBoundary W 4 (singularChainPush 4 j zB + zR) ∈
        singularChainsIn W (boundary 4 W) 3 := by
  classical
  have hj := h.isClosedEmbedding_ball
  have hnorm : Continuous fun b : Ball₄ => ‖(b : EuclideanSpace ℝ (Fin 4))‖ :=
    continuous_subtype_val.norm
  set N := j '' {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4}
  have hN : IsOpen N := by
    have e : N = (range j₂ ∪ j '' {b | 3 / 4 ≤ ‖(b : EuclideanSpace ℝ (Fin 4))‖})ᶜ := by
      ext x
      constructor
      · rintro ⟨b, hb : ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4, rfl⟩ (hx | ⟨b', hb', he⟩)
        · exact h.notMem_range_solid (hb.trans (by norm_num)) hx
        · exact hb.not_ge (hj.injective he ▸ hb')
      · intro hx
        rcases h.union_range.symm.subset (mem_univ x) with ⟨b, rfl⟩ | hx'
        · exact ⟨b, (not_le.1 fun hb => hx (Or.inr ⟨b, hb, rfl⟩) :
            ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4), rfl⟩
        · exact absurd (Or.inl hx') hx
    rw [e]
    exact (h.isClosedEmbedding_solid.isClosed_range.union
      (hj.isClosedMap _ (isClosed_le continuous_const hnorm))).isOpen_compl
  have hhalf : IsClosed (innerBall j) := hj.isClosedMap _ (isClosed_le hnorm continuous_const)
  let good : Set (Set ι) := {A | ∀ k k', Disjoint (Z k) (Z k') → k ∈ A ∨ k' ∈ A}
  let part : Set ι → Set W := fun A => (innerBall j)ᶜ ∩ ⋂ k ∈ A, (support β j j₂ (Z k))ᶜ
  have hpart : ∀ A, IsOpen (part A) := fun A => hhalf.isOpen_compl.inter
    (A.toFinite.isOpen_biInter fun k _ => (h.isClosed_support (hZ k)).isOpen_compl)
  have hcov : ⋃ V ∈ insert N (part '' good), interior V = univ := by
    refine eq_univ_iff_forall.2 fun x => ?_
    by_cases hx : x ∈ innerBall j
    · obtain ⟨b, hb, rfl⟩ := hx
      refine mem_iUnion₂.2 ⟨N, mem_insert _ _, hN.interior_eq.symm ▸ ⟨b, ?_, rfl⟩⟩
      exact show ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4 from lt_of_le_of_lt hb (by norm_num)
    · refine mem_iUnion₂.2 ⟨part {k | x ∉ support β j j₂ (Z k)},
        mem_insert_of_mem _ ⟨_, fun k k' hd => ?_, rfl⟩, ?_⟩
      · by_contra hkk
        rw [not_or] at hkk
        obtain ⟨b, hb, hb'⟩ := h.mem_half_ball_of_mem_supports (hZ k) (hZ k') hd
          (not_not.1 hkk.1) (not_not.1 hkk.2)
        exact hx ⟨b, hb', hb⟩
      · rw [(hpart _).interior_eq]
        exact ⟨hx, mem_iInter₂.2 fun k hk => hk⟩
  obtain ⟨z', hz', hsmall, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub hcov hz.1
  let P : (TopCat.toSSet.obj (TopCat.of W)).obj (Opposite.op (SimplexCategory.mk 4)) → Prop :=
    fun σ => ∀ t, toMap σ t ∈ N
  obtain ⟨zB, hzB⟩ := exists_singularChainPush_eq_of_isEmbedding hj.isEmbedding
    (c := z'.filter P) ((mem_singularChainsIn_iff _).2 fun σ hσ t => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hσ
      exact image_subset_range _ _ (hσ.2 t))
  have hR : ∀ σ ∈ (z'.filter fun σ => ¬P σ).support, ∃ A ∈ good, ∀ t, toMap σ t ∈ part A := by
    intro σ hσ
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    obtain ⟨V, hV, hσV⟩ := hsmall σ hσ.1
    rcases hV with rfl | ⟨A, hA, rfl⟩
    · exact absurd hσV hσ.2
    · exact ⟨A, hA, hσV⟩
  refine ⟨zB, z'.filter fun σ => ¬P σ, v, w, ?_, hv, ?_, fun k k' hd => ?_, ?_, ?_⟩
  · refine mem_singularChainsIn_of_singularChainPush_mem hj.injective ?_
    rw [hzB]
    exact (mem_singularChainsIn_iff _).2 fun σ hσ t => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hσ
      exact hσ.2 t
  · refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    obtain ⟨A, -, hσA⟩ := hR σ hσ
    exact (hσA t).1
  · refine mem_sup_of_forall_support fun σ hσ => ?_
    obtain ⟨A, hA, hσA⟩ := hR σ hσ
    exact (hA k k' hd).imp (fun hk t => mem_iInter₂.1 (hσA t).2 k hk)
      fun hk t => mem_iInter₂.1 (hσA t).2 k' hk
  · rw [hw, hzB, sub_sub z (z'.filter P), Finsupp.filter_add_filter_not]
  · rwa [hzB, Finsupp.filter_add_filter_not]

/-- The trace of the inner chain on the sphere: a chain of the punctured ball with this boundary
projects to a cycle of simplices each of which misses one of two disjoint seam images. -/
theorem IsSeamGlued.exists_trace [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    {ι : Type} {Z : ι → Set (Manifold3.smoothHandlebody g × Circle)}
    (hZ : ∀ k, IsAdmissible (Z k)) {zB : singularChain Ball₄ 4} {zR : singularChain W 4}
    (hR : zR ∈ singularChainsIn W (innerBall j)ᶜ 4)
    (hRS : ∀ k k', Disjoint (Z k) (Z k') → zR ∈ singularChainsIn W (support β j j₂ (Z k))ᶜ 4 ⊔
      singularChainsIn W (support β j j₂ (Z k'))ᶜ 4)
    (hd : singularChainBoundary W 4 (singularChainPush 4 j zB + zR) ∈
      singularChainsIn W (boundary 4 W) 3) :
    ∃ e₀ : singularChain punctured 3,
      singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) e₀ =
        singularChainBoundary Ball₄ 4 zB ∧
      singularChainBoundary punctured 3 e₀ = 0 ∧
      ∀ k k', Disjoint (Z k) (Z k') → singularChainPush 3 direction e₀ ∈
        singularChainsIn Sphere₃ (seamImage β (Z k))ᶜ 3 ⊔
          singularChainsIn Sphere₃ (seamImage β (Z k'))ᶜ 3 := by
  classical
  have hj := h.isClosedEmbedding_ball
  obtain ⟨hball, -, -⟩ := h.notMem_boundary
  have hbd : boundary 4 W ⊆ (innerBall j)ᶜ := by
    rintro _ hp ⟨b, hb, rfl⟩
    exact hball b (lt_of_le_of_lt hb (by norm_num)) hp
  have hpush : singularChainPush 3 j (singularChainBoundary Ball₄ 4 zB) =
      singularChainBoundary W 4 (singularChainPush 4 j zB + zR) -
        singularChainBoundary W 4 zR := by
    rw [← singularChainBoundary_singularChainPush 4 j, map_add, add_sub_cancel_right]
  have hhalf : singularChainPush 3 j (singularChainBoundary Ball₄ 4 zB) ∈
      singularChainsIn W (innerBall j)ᶜ 3 := by
    rw [hpush]
    exact Submodule.sub_mem _ (singularChainsIn_mono hbd _ hd)
      (singularChainBoundary_mem_singularChainsIn (n := 4) hR)
  have hnorm : ∀ σ ∈ (singularChainBoundary Ball₄ 4 zB).support, ∀ t,
      1 / 2 < ‖(toMap σ t : EuclideanSpace ℝ (Fin 4))‖ := fun σ hσ t => not_le.1 fun hle => by
    have h' := (mem_singularChainsIn_iff _).1 hhalf _ (map_mem_support_push hj.injective hσ) t
    rw [toMap_singularSimplexMap] at h'
    exact h' ⟨_, hle, rfl⟩
  have hmem : singularChainBoundary Ball₄ 4 zB ∈ singularChainsIn Ball₄ punctured 3 :=
    (mem_singularChainsIn_iff _).2 fun σ hσ t h0 => by
      have h' := hnorm σ hσ t
      rw [h0, norm_zero] at h'
      norm_num at h'
  rw [singularChainsIn_eq_range_singularChainPush, LinearMap.mem_range] at hmem
  obtain ⟨e₀, he₀⟩ := hmem
  refine ⟨e₀, he₀, ?_, fun k k' hkk => ?_⟩
  · refine singularChainPush_injective 2 Subtype.val_injective
      (f := (ContinuousMap.id Ball₄).restrict punctured) ?_
    rw [← singularChainBoundary_singularChainPush 3, map_zero, he₀]
    exact singularChainBoundary_singularChainBoundary 2 zB
  · have hS : singularChainPush 3 j (singularChainBoundary Ball₄ 4 zB) ∈
        singularChainsIn W (support β j j₂ (Z k))ᶜ 3 ⊔
          singularChainsIn W (support β j j₂ (Z k'))ᶜ 3 := by
      rw [hpush]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (singularChainsIn_mono
        (h.disjoint_boundary_support (hZ k)).subset_compl_right _ hd))
        (boundary_mem_sup (hRS k k' hkk))
    refine singularChainPush_mem_sup_of_forall_support direction fun τ hτ => ?_
    have hι : Function.Injective ((ContinuousMap.id Ball₄).restrict punctured) :=
      Subtype.val_injective
    have hσ : singularSimplexMap 3 ((ContinuousMap.id Ball₄).restrict punctured) τ ∈
        (singularChainBoundary Ball₄ 4 zB).support := he₀ ▸ map_mem_support_push hι hτ
    have key : ∀ k, (∀ t, toMap (singularSimplexMap 3 j
        (singularSimplexMap 3 ((ContinuousMap.id Ball₄).restrict punctured) τ)) t ∈
          (support β j j₂ (Z k))ᶜ) → ∀ t, direction (toMap τ t) ∈ (seamImage β (Z k))ᶜ := by
      intro k hk t hm
      have h' := hk t
      rw [toMap_singularSimplexMap, toMap_singularSimplexMap] at h'
      refine h' ((h.ball_mem_support_iff (hZ k) _).2 fun hc => ?_)
      exact direction_mem_of_mem_coneOver hc hm
    exact (forall_support_of_mem_sup hS _ (map_mem_support_push hj.injective hσ)).imp
      (key k) (key k')

/-- **The trace is a fundamental cycle up to sign.** -/
theorem IsSeamGlued.exists_isUnit_trace [T2Space W] [CompactSpace W] (h : IsSeamGlued β j j₂)
    {z zR v : singularChain W 4} (hz : IsRelativeFundamentalCycle z) {w : singularChain W 5}
    {zB : singularChain Ball₄ 4}
    (hzB : zB ∈ singularChainsIn Ball₄ {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4} 4)
    (hv : v ∈ singularChainsIn W (boundary 4 W) 4)
    (hR : zR ∈ singularChainsIn W (innerBall j)ᶜ 4)
    (hw : singularChainBoundary W 5 w = z - singularChainPush 4 j zB - zR - v)
    {e₀ : singularChain punctured 3}
    (he₀ : singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) e₀ =
      singularChainBoundary Ball₄ 4 zB) (hde₀ : singularChainBoundary punctured 3 e₀ = 0)
    {O : singularChain Sphere₃ 3 → Sphere₃ → Prop} (hO : IsOrientation O) :
    ∃ m : ℤ, IsUnit m ∧
      IsOrientedFundamentalChain O univ (m • singularChainPush 3 direction e₀) := by
  classical
  have hj := h.isClosedEmbedding_ball
  obtain ⟨hball, -, -⟩ := h.notMem_boundary
  set zero : Ball₄ := ⟨0, mem_closedBall_self zero_le_one⟩
  have hzero : ‖(zero : EuclideanSpace ℝ (Fin 4))‖ = 0 := norm_zero
  set x₀ := j zero
  have hx₀ : x₀ ∉ boundary 4 W := hball zero (hzero.trans_lt one_pos)
  have hne : {b : Ball₄ | j b ∈ ({x₀}ᶜ : Set W)} ⊆ punctured := fun b hb h0 =>
    hb (congrArg j (Subtype.ext h0))
  -- a chain of the inner ball with the projected boundary of a fundamental chain
  obtain ⟨c₀, hc₀⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have hdc₀ : singularChainBoundary Sphere₃ 3 c₀ = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left
      (by simpa using hc₀.1) (by simpa using hc₀.1)
  obtain ⟨p₀⟩ : Nonempty Sphere₃ :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 4)).2 zero_le_one).to_subtype
  have hmem : ∀ (t : unitInterval) (x : Sphere₃),
      ‖(1 - (t : ℝ)) • ((5 / 8 : ℝ) • p₀.1) + (t : ℝ) • ((5 / 8 : ℝ) • x.1)‖ ≤ 5 / 8 :=
    fun t x => by
      refine mem_closedBall_zero_iff.1 (convex_closedBall _ _ ?_ ?_ (by linarith [t.2.2]) t.2.1
        (sub_add_cancel 1 _)) <;>
        simp [norm_smul, mem_sphere_zero_iff_norm.1 p₀.2, mem_sphere_zero_iff_norm.1 x.2]
  let H : C(unitInterval × Sphere₃, Ball₄) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • ((5 / 8 : ℝ) • p₀.1) + (p.1 : ℝ) • ((5 / 8 : ℝ) • p.2.1),
      mem_closedBall_zero_iff.2 ((hmem p.1 p.2).trans (by norm_num))⟩, by fun_prop⟩
  let inner : Set Ball₄ := {b | ‖(b : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4}
  let scaled : C(Sphere₃, punctured) :=
    ⟨fun x => ⟨⟨(5 / 8 : ℝ) • x.1, mem_closedBall_zero_iff.2 (by
        rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2]
        norm_num)⟩, smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere x)⟩, by fun_prop⟩
  have hdir : ∀ x, direction (scaled x) = x := fun x => Subtype.ext (by
    show ‖(5 / 8 : ℝ) • x.1‖⁻¹ • ((5 / 8 : ℝ) • x.1) = x.1
    rw [norm_smul, mem_sphere_zero_iff_norm.1 x.2, smul_smul]
    norm_num)
  set eD := singularChainPush 3 scaled c₀ -
    singularChainPush 3 (scaled.comp (ContinuousMap.const Sphere₃ p₀)) c₀
  set D := prismOperator H 3 c₀
  have hD : singularChainBoundary Ball₄ 4 D =
      singularChainPush 3 ((ContinuousMap.id Ball₄).restrict punctured) eD := by
    obtain ⟨r, hr, hr₀, -⟩ := exists_singularChainBoundary_prismOperator H 3 c₀
    rw [hr, hr₀ hdc₀, sub_zero, map_sub, ← singularChainPush_comp, ← singularChainPush_comp]
    congr 2 <;>
      exact congrArg (singularChainPush 3) (ContinuousMap.ext fun x => Subtype.ext
        (by simp [H, scaled, homotopySlice]))
  have hDin : D ∈ singularChainsIn Ball₄ inner 4 :=
    prismOperator_mem_singularChainsIn (S := univ) H 3
      (fun x _ t => show ‖(H (t, x) : EuclideanSpace ℝ (Fin 4))‖ < 3 / 4 from
        lt_of_le_of_lt (hmem t x) (by norm_num))
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  -- a multiple of the inner chain has its boundary, near the centre
  obtain ⟨n, hn⟩ := ((Rho.isRelativeFundamentalCycle_iff.1 hz).2 x₀ hx₀).2
    (singularChainPush 4 j D) (by
      rw [singularChainBoundary_singularChainPush 4 j, hD, ← singularChainPush_comp]
      exact singularChainPush_mem_singularChainsIn_of_forall _ _
        (fun b => fun he => b.2 (congrArg Subtype.val (hj.injective he))) _)
  have hzz : HomologousRel {x₀}ᶜ z (singularChainPush 4 j zB) := by
    refine HomologousRel.symm ⟨w, zR + v, Submodule.add_mem _ (singularChainsIn_mono
      (fun p (hp : p ∈ (innerBall j)ᶜ) (he : p = x₀) =>
        hp ⟨zero, hzero.trans_le (by norm_num), he.symm⟩) _ hR)
      (singularChainsIn_mono (subset_compl_singleton_iff.2 hx₀) _ hv), ?_⟩
    rw [hw]
    abel
  obtain ⟨w₁, u₁, hu₁, hw₁⟩ := hn.trans (hzz.zsmul n)
  have hN₀ : IsOpen (range j₂)ᶜ := h.isClosedEmbedding_solid.isClosed_range.isOpen_compl
  have hinner : ∀ c ∈ singularChainsIn Ball₄ inner 4,
      singularChainPush 4 j c ∈ singularChainsIn W (range j₂)ᶜ 4 := fun c hc =>
    singularChainPush_mem_singularChainsIn _ _
      (fun b hb => h.notMem_range_solid (lt_of_lt_of_le hb (by norm_num))) hc
  obtain ⟨e, -, wN, hwN, wP, hwP, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hN₀ isOpen_compl_singleton (c := w₁) (U := (range j₂)ᶜ) (V := ({x₀}ᶜ : Set W))
    ((mem_singularChainsIn_iff _).2 fun σ _ t => (em (toMap σ t = x₀)).imp
      (fun hte => Eq.mpr (congrArg (· ∈ (range j₂)ᶜ) hte)
        (h.notMem_range_solid (hzero.trans_lt one_pos))) fun hte => hte) (by
      rw [hw₁, ← map_zsmul]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.mem_sup_left (hinner _ (Submodule.smul_mem _ n hzB)))
        (Submodule.mem_sup_left (hinner _ hDin))) (Submodule.mem_sup_right hu₁))
  obtain ⟨wB, hwB⟩ := exists_singularChainPush_eq_of_isEmbedding hj.isEmbedding
    (singularChainsIn_mono (fun p hp => (h.union_range.symm.subset (mem_univ p)).resolve_right hp)
      _ hwN)
  set d := n • zB - D - singularChainBoundary Ball₄ 5 wB
  have hd : singularChainPush 4 j d ∈ singularChainsIn W {x₀}ᶜ 4 := by
    have h0 := singularChainBoundary_singularChainBoundary 4 e
    change singularChainBoundary W 5 (singularChainBoundary W 6 e) = 0 at h0
    rw [show singularChainBoundary W 6 e = w₁ - wN - wP from he, map_sub, map_sub, hw₁,
      ← hwB, singularChainBoundary_singularChainPush 5 j, sub_eq_zero, sub_eq_iff_eq_add] at h0
    have e' : singularChainPush 4 j d = singularChainBoundary W 5 wP + u₁ := by
      rw [map_sub, map_sub, map_zsmul]
      linear_combination (norm := module) h0
    rw [e']
    exact Submodule.add_mem _ (singularChainBoundary_mem_singularChainsIn (n := 5) hwP) hu₁
  have hdP : d ∈ singularChainsIn Ball₄ punctured 4 :=
    (mem_singularChainsIn_iff _).2 fun σ hσ t => hne (by
      have h' := (mem_singularChainsIn_iff _).1 hd _ (map_mem_support_push hj.injective hσ) t
      rwa [toMap_singularSimplexMap] at h')
  rw [singularChainsIn_eq_range_singularChainPush, LinearMap.mem_range] at hdP
  obtain ⟨u₀, hu₀⟩ := hdP
  have hrel : singularChainBoundary punctured 4 u₀ = n • e₀ - eD := by
    refine singularChainPush_injective 3 (Subtype.val_injective)
      (f := (ContinuousMap.id Ball₄).restrict punctured) ?_
    rw [← singularChainBoundary_singularChainPush 4, map_sub, map_zsmul, he₀, ← hD, hu₀]
    rw [map_sub, map_sub, map_zsmul, singularChainBoundary_singularChainBoundary 3 wB, sub_zero]
  -- on the sphere
  set e := singularChainPush 3 direction e₀
  have hde : singularChainBoundary Sphere₃ 3 e = 0 := by
    rw [singularChainBoundary_singularChainPush 3 direction, hde₀, map_zero]
  let q : Sphere₃ := -p₀
  have hq : q ≠ p₀ := fun he => ne_neg_of_mem_unit_sphere ℝ p₀ he.symm
  set k₀ := singularChainPush 3 (ContinuousMap.const Sphere₃ p₀) c₀
  have hk₀ : k₀ ∈ singularChainsIn Sphere₃ ({q}ᶜ : Set Sphere₃) 3 :=
    singularChainPush_mem_singularChainsIn_of_forall _ _ (fun _ => hq.symm) _
  have heD : singularChainPush 3 direction eD = c₀ - k₀ := by
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
      show direction.comp scaled = ContinuousMap.id Sphere₃ from ContinuousMap.ext hdir,
      show direction.comp (scaled.comp (ContinuousMap.const Sphere₃ p₀)) =
        ContinuousMap.const Sphere₃ p₀ from ContinuousMap.ext fun _ => hdir p₀,
      show singularChainPush 3 (ContinuousMap.id Sphere₃) c₀ = c₀ from Finsupp.mapDomain_id]
  have hc₀q : HomologousRel {q}ᶜ c₀ (n • e) := by
    refine ⟨singularChainPush 4 direction u₀, -k₀, Submodule.neg_mem _ hk₀, ?_⟩
    rw [singularChainBoundary_singularChainPush 4 direction, hrel, map_sub, map_zsmul, heD]
    abel
  obtain ⟨E, hqE, hE⟩ := hO q
  have hcyc := (hE q hqE c₀).1 (hc₀.2 q (mem_univ q))
  obtain ⟨m, hm⟩ := hcyc.exists_homologousRel_zsmul three_ne_zero e (by
    rw [hde]
    exact zero_mem _)
  have hnm : n * m - 1 = 0 := by
    refine hcyc.eq_zero_of_homologousRel_zsmul three_ne_zero ?_
    have h1 := ((hc₀q.trans (hm.zsmul n)).add (HomologousRel.refl _ (-c₀))).symm
    rwa [add_neg_cancel, smul_smul, ← sub_eq_add_neg, ← one_zsmul c₀, smul_smul, mul_one,
      ← sub_smul] at h1
  have hu : IsUnit m := IsUnit.of_mul_eq_one n (by linarith [mul_comm n m])
  refine ⟨m, hu, ?_, fun y _ => ?_⟩
  · rw [map_zsmul, hde, smul_zero]
    exact zero_mem _
  have hloc : HomologousRel {q}ᶜ (m • e - c₀) 0 := by
    have h1 := (hm.zsmul m).add (HomologousRel.refl _ (-c₀))
    rwa [smul_smul, Int.isUnit_mul_self hu, one_zsmul, add_neg_cancel, ← sub_eq_add_neg] at h1
  have hconn : IsPreconnected (univ : Set Sphere₃) := by
    have : PreconnectedSpace Sphere₃ := Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank]
      norm_num) 0 1)
    exact isPreconnected_univ
  have hy : HomologousRel {y}ᶜ (m • e - c₀) 0 :=
    homologousRel_zero_of_isPreconnected (d := 2) hconn
      (fun p _ => (hO p).imp fun _ hp => hp.1)
      (by rw [map_sub, map_zsmul, hde, hdc₀, smul_zero, sub_zero]; exact zero_mem _)
      (mem_univ q) hloc (mem_univ y)
  exact hO.of_homologousRel (hc₀.2 y (mem_univ y)) (HomologousRel.of_sub hy)

end FarTopology.Rank.Base

end
