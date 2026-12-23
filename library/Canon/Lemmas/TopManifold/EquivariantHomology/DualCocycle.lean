/-
The cocycles dual to the classes of a covering of a 4-manifold, and their intersection numbers.
-/
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.TopManifold.EquivariantHomology.Trivialised

/-!
# Dual cocycles and intersection numbers

Let `p : E → W` be a regular covering of a compact oriented 4-manifold, and let a system of
coefficients on `W` with values in a group `Γ` be trivial on `E`.  Every cycle of degree 2 of `E`
has a Poincaré dual among the cocycles of `W` with coefficients in `ℂ[Γ]` that vanish on the
boundary.  The value of this cocycle on another cycle of `E` has the intersection numbers of the
first cycle with the translates of the second as coefficients.

## Main results

* `TopManifold.EquivariantHomology.exists_trivialisation_of_loops`: coefficients that are trivial on
  the loops of `E`.
* `TopManifold.EquivariantHomology.exists_dualCocycle`: the dual cocycle.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex CassonGordon
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant FarTopology.Rho TopologicalFour
open TopologicalFour.InfiniteRank MixedLemmas Topology SingularHomology

noncomputable section

namespace TopManifold.EquivariantHomology

/-- **The value on a fundamental cycle.**  Let a path connected oriented manifold `Y` be openly
embedded in `X`, and let `z` be a chain of `X` that generates the local homology at a point of `Y`,
with the orientation of `Y`, and has its boundary off `Y`.  Then `z` takes on the cocycles with
compact support in `Y` the same values as the orientation. -/
theorem linearCombination_eq_of_homologousRel {Y X : Type} [TopologicalSpace Y] [T2Space Y]
    [PathConnectedSpace Y] [TopologicalSpace X] [T2Space X] {ι : C(Y, X)} {d : ℕ}
    {O : singularChain Y (d + 1) → Y → Prop} (hO : IsOrientation O) (hι : IsOpenEmbedding ι)
    {z : singularChain X (d + 1)} {S : Set X}
    (hzS : singularChainBoundary X (d + 1) z ∈ singularChainsIn X S d)
    (hS : Disjoint S (Set.range ι)) (x : Y) (hgen : ∀ c : singularChain X (d + 1),
      singularChainBoundary X (d + 1) c ∈ singularChainsIn X {ι x}ᶜ d →
        ∃ (m : ℤ) (w : singularChain X (d + 2)) (u : singularChain X (d + 1)),
          u ∈ singularChainsIn X {ι x}ᶜ (d + 1) ∧
            singularChainBoundary X (d + 2) w = c - m • z - u)
    {z₁ : singularChain Y (d + 1)} (hz₁ : O z₁ x)
    (hz : HomologousRel {ι x}ᶜ z (singularChainPush (d + 1) ι z₁)) {K : Set Y} (hK : IsCompact K)
    {ω : singularCochain X ℚ (d + 1)} (hω : singularCoboundary ℚ X ℚ (d + 1) ω = 0)
    (hωK : IsVanishingOn ω (ι '' K)ᶜ) {zK : singularChain Y (d + 1)}
    (hzK : IsOrientedFundamentalChain O K zK) : Finsupp.linearCombination ℤ ω z =
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (d + 1) ι ω) zK := by
  obtain ⟨r, -, hr⟩ := exists_value_eq_mul hO hι hzS hS x hgen
  obtain ⟨φ, hφx, hφ, y, hy, hφy⟩ := exists_point_cocycle hO (Nat.succ_ne_zero d) x
  obtain ⟨ω₁, hω₁x, hω₁, η, hη, hpull⟩ :=
    exists_isVanishingOn_compl_image_extension hι isCompact_singleton hφx hφ
  have h1 : Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (d + 1) ι ω₁) y = 1 := by
    rw [hpull, linearCombination_add_cochain, linearCombination_singularCoboundary_eq,
      hη.linearCombination_eq_zero hy.1, add_zero, hφy]
  have h2 : Finsupp.linearCombination ℤ ω₁ z = 1 := by
    rw [HomologousRel.linearCombination_eq (R := ℚ) (by rwa [Set.image_singleton] at hω₁x) hω₁ hz,
      ← linearCombination_singularCochainMap_eq (R := ℚ), ← h1]
    refine HomologousRel.linearCombination_eq (R := ℚ) ?_ ?_ (hO.homologousRel hz₁ (hy.2 x rfl))
    · have h := IsVanishingOn.singularCochainMap ℚ ι hω₁x
      rwa [Set.preimage_compl, Set.preimage_image_eq _ hι.injective] at h
    · rw [← singularCochainMap_singularCoboundary, hω₁, map_zero]
  have h3 := hr _ isCompact_singleton ω₁ hω₁ hω₁x y hy
  rw [h1, h2, mul_one] at h3
  rw [hr K hK ω hω hωK zK hzK, ← h3, one_mul]

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1}

/-- **The trivialisation.**  A system of coefficients that is trivial on the loops of a path
connected covering space is a quotient on its edges. -/
theorem exists_trivialisation_of_loops [PathConnectedSpace E] (ha : IsGroupCocycle a) (p : C(E, W))
    (e₀ : E) (h : ∀ γ : Path e₀ e₀, a (ofPath (γ.map p.continuous)) = 1) :
    ∃ u : E → Γ, u e₀ = 1 ∧ ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 p e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹ := by
  have hpath : ∀ {x y : E} (γ : Path x y), singularSimplexMap 1 p (ofPath γ) =
      ofPath (γ.map p.continuous) := fun γ =>
    ext_toMap fun t => by simp [toMap_singularSimplexMap, toMap_ofPath]
  obtain ⟨u, hu⟩ := Twisted.IsCocycle.exists_gauge_of_loops_eq (b := fun _ => (1 : Γ))
    ((isCocycle_of_isGroupCocycle ha).comp_singularSimplexMap p) (fun τ => one_mul 1) e₀
    fun γ => (congrArg a (hpath γ)).trans (h γ)
  refine ⟨fun e => u e * (u e₀)⁻¹, mul_inv_cancel _, fun e => ?_⟩
  have h1 := congrFun hu e
  simp only [Twisted.gauge, Function.comp_apply] at h1
  rw [mul_assoc, inv_mul_eq_one] at h1
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  exact eq_mul_inv_of_mul_eq h1.symm

section Deck

variable {p : C(E, W)} {u : E → Γ}
  (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌, a (singularSimplexMap 1 p e) =
    u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
include hu

/-- The system of coefficients on the image of a path. -/
theorem value_path {e e' : E} (γ : Path e e') :
    a (ofPath (γ.map p.continuous)) = u e * (u e')⁻¹ := by
  have h := hu (ofPath γ)
  rw [show singularSimplexMap 1 p (ofPath γ) = ofPath (γ.map p.continuous) from
    ext_toMap fun t => by simp [toMap_singularSimplexMap, toMap_ofPath]] at h
  rw [h]
  congr 2 <;> simp [toMap_ofPath]

/-- A covering transformation changes the trivialisation by one element of the group. -/
theorem inv_mul_deck_eq [PathConnectedSpace E] (τ : deckTransformations p) (e e' : E) :
    (u (τ.1 e))⁻¹ * u e = (u (τ.1 e'))⁻¹ * u e' := by
  let γ := PathConnectedSpace.somePath e e'
  have h1 := value_path hu γ
  have h2 := value_path hu (γ.map τ.1.continuous)
  have h3 : ofPath ((γ.map τ.1.continuous).map p.continuous) = ofPath (γ.map p.continuous) :=
    ext_toMap fun t => by
      simp only [toMap_ofPath]
      exact congrFun τ.2 _
  rw [h3, h1] at h2
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h2, inv_mul_cancel_right]

end Deck

/-- Cycles have the same class if and only if they differ by a boundary. -/
theorem chainClass_eq_iff {X : Type} [TopologicalSpace X] {k : ℕ} {c c' : singularChain X k}
    (hc : singularChainBoundary X k c = 0) (hc' : singularChainBoundary X k c' = 0) :
    chainClass c = chainClass c' ↔ ∃ w, singularChainBoundary X (k + 1) w = c - c' := by
  obtain ⟨L, -, hL, hL0⟩ := FarTopology.Rank.exists_classMap (X := X) k
  refine Iff.trans ?_ (hL0 (⟨c, hc⟩ - ⟨c', hc'⟩))
  rw [map_sub, hL, hL, sub_eq_zero]
  rfl

/-- A chain with the local class of a chain of a subset is homologous to it. -/
theorem homologousRel_singularChainPush_of_map_eq {X : Type} [TopologicalSpace X] {S : Set X}
    {d : ℕ} {x : S} {z : singularChain X (d + 1)}
    (hz : singularChainBoundary X (d + 1) z ∈ singularChainsIn X {(x : X)}ᶜ d)
    {y : singularChain S (d + 1)}
    (hy : singularChainBoundary S (d + 1) y ∈ singularChainsIn S {x}ᶜ d)
    (h : relChainClass {(x : X)}ᶜ (d + 1) z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (d + 1)).hom
        (relChainClass {x}ᶜ (d + 1) y)) :
    HomologousRel {(x : X)}ᶜ z
      (singularChainPush (d + 1) ⟨Subtype.val, continuous_subtype_val⟩ y) := by
  have hm : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) {x}ᶜ {(x : X)}ᶜ :=
    fun y hy h => hy (Subtype.ext h)
  refine homologousRel_of_relChainClass_eq hz ?_ (h.trans (map_relChainClass _ hm hy))
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ _ hm hy

/-- **The dual cocycle** of a cycle of a regular covering on which the system of coefficients is
trivial.  It is a twisted cocycle relative to the boundary, its cap product with the relative
fundamental cycle is homologous to the cycle, and its values on the cycles of the covering space are
the intersection numbers of the translates. -/
theorem exists_dualCocycle [CompactSpace W] [PathConnectedSpace W] [PathConnectedSpace E]
    (hW : IsTopologicalManifold (2 + 2) W) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {p : C(E, W)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {o : Orientation (2 + 2) E} {o' : Orientation (2 + 2) W}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hzo : ∀ x : ↥(manifoldInterior (2 + 2) W), relChainClass {(x : W)}ᶜ (2 + 2) z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (2 + 2)).hom
        (o'.toFun x).val)
    (ha : IsGroupCocycle a) {u : E → Γ} (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 p e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹) (e₀ : E)
    {c : singularChain E 2} (hc : singularChainBoundary E 2 c = 0) :
    ∃ φ ∈ equivariantCocycles a (boundary 4 W),
      capProduct a z φ - coverMap ℂ p u 2 c ∈ LinearMap.range (coverBoundary ℂ a 2) ∧
      ∀ d : singularChain E 2, singularChainBoundary E 2 d = 0 → ∀ f : deckTransformations p → ℤ,
        (∀ g : deckTransformations p, IsIntersectionNumber o (chainClass c)
          (integralH2Map (g.1 : C(E, E)) (chainClass d)) (f g)) →
        (Function.support f).Finite ∧
          Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ (coverMap ℂ p u 2 d) =
            ∑ᶠ g : deckTransformations p,
              MonoidAlgebra.single ((u e₀)⁻¹ * u (g.1 e₀)) ((f g : ℤ) : ℂ) := by
  have := hW.t2Space
  have hE := HalfSolvable.isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap
  have := hE.t2Space
  have hN : manifoldInterior (2 + 2) E = p ⁻¹' manifoldInterior (2 + 2) W :=
    HalfSolvable.manifoldInterior_eq_preimage hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨O, π, hO, hOo, hπp, hπO, hπOo⟩ := FurtherNotions.Wall.exists_pullbackOrientation two_pos hE hW
    hp.isCoveringMap.isLocalHomeomorph ho
  obtain ⟨act, hq, hact⟩ := FurtherNotions.Wall.exists_isAddQuotientCoveringMap hp hs hN
  rw [show (fun e : ↥(manifoldInterior (2 + 2) E) =>
      (⟨p e, hN.le e.2⟩ : ↥(manifoldInterior (2 + 2) W))) = π from
    funext fun e => Subtype.ext (hπp e).symm] at hq
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := HalfSolvable.pathConnectedSpace_manifoldInterior hW
  let ι : C(↥(manifoldInterior (2 + 2) E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the dual cocycle of the covering space
  obtain ⟨c', hc', hcl⟩ := exists_interior_chainClass_eq hE (chainClass c)
  obtain ⟨m, hm⟩ := exists_isIntersectionNumber hE two_pos o (chainClass c) (chainClass c)
  obtain ⟨α, hα, hdual, hval⟩ :=
    IsIntersectionNumber.exists_dual_cochain hE two_pos hπO hπOo hc' hcl hm
  obtain ⟨K, hK, -, hαK⟩ := hα.1
  -- its transfer
  have hpι : ∀ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of ↥(manifoldInterior (2 + 2) E))) _⦋n⦌),
      singularSimplexMap n (coverProj hq) s = singularSimplexMap n p (singularSimplexMap n ι s) :=
    fun s => ext_toMap fun t => by
      simp only [toMap_singularSimplexMap]
      exact hπp _
  have hu' : ∀ e : (TopCat.toSSet.obj (TopCat.of ↥(manifoldInterior (2 + 2) E))) _⦋1⦌,
      a (singularSimplexMap 1 (coverProj hq) e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹ := fun e => by
    rw [hpι, hu, toMap_singularSimplexMap]
    rfl
  obtain ⟨Φ, hΦ0, hΦK, hΦU⟩ := exists_twistedTransfer hq (u := fun e => u e) hu'
    hW.isOpen_manifoldInterior ha hK hαK hα.2
  have hmap : ∀ b : singularChain ↥(manifoldInterior (2 + 2) E) 2,
      coverMap ℂ (coverProj hq) (fun e => u e) 2 b = coverMap ℂ p u 2 (singularChainPush 2 ι b) :=
    fun b => by
      induction b using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add f g hf hg => simp only [map_add, hf, hg]
      | single s m =>
        rw [singularChainPush_single, coverMap_single, coverMap_single, hpι,
          toMap_singularSimplexMap]
        rfl
  -- the cap product
  let j : C(↥(manifoldInterior (2 + 2) W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hbd : Disjoint (boundary 4 W) (Set.range j) := Set.disjoint_left.2 (by
    rintro _ hw ⟨y, rfl⟩
    exact mem_manifoldInterior_iff.1 y.2 hw)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior (2 + 2) W))
  obtain ⟨z₁, hz₁⟩ := exists_isOrientedFundamentalChain hO (isCompact_singleton (x := x₀))
  have hz₁' : HomologousRel {j x₀}ᶜ z (singularChainPush 4 j z₁) :=
    homologousRel_singularChainPush_of_map_eq (singularChainsIn_mono
      (Set.subset_compl_singleton_iff.2 (mem_manifoldInterior_iff.1 x₀.2)) 3 hz.1) hz₁.1
      ((hzo x₀).trans (congrArg _ ((hOo z₁ x₀).1 (hz₁.2 x₀ rfl)).2.symm))
  have hcap := capProduct_sub_smul_coverMap_mem hq (u := fun e => u e) hu' hO ha (z := z) (r := 1)
    (fun L hL ω hω hωL zL hzL => by
      rw [one_mul]
      exact linearCombination_eq_of_homologousRel hO hj hz.1 hbd x₀
        (hz.2 x₀ (mem_manifoldInterior_iff.1 x₀.2)) (hz₁.2 x₀ rfl) hz₁' hL hω hωL hzL)
    hK hαK hα.2 hdual hΦ0 hΦK hΦU
  rw [one_smul, hmap] at hcap
  have hι : ∀ {b : singularChain ↥(manifoldInterior (2 + 2) E) 2}, singularChainBoundary _ 2 b = 0 →
      singularChainBoundary E 2 (singularChainPush 2 ι b) = 0 := fun hb => by
    rw [singularChainBoundary_singularChainPush, hb, map_zero]
  have hrange : ∀ {b b' : singularChain E 2}, singularChainBoundary E 2 b = 0 →
      singularChainBoundary E 2 b' = 0 → chainClass b = chainClass b' →
        coverMap ℂ p u 2 b - coverMap ℂ p u 2 b' ∈ LinearMap.range (coverBoundary ℂ a 2) :=
    fun hb hb' h => by
      obtain ⟨w, hw⟩ := (chainClass_eq_iff hb hb').1 h
      exact ⟨coverMap ℂ p u 3 w, by rw [coverBoundary_coverMap hu, hw, map_sub]⟩
  refine ⟨Φ, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    mem_relativeCochains_iff_forall.1 hΦK σ fun s => ?_, hΦ0⟩, ?_, fun d hd f hf => ?_⟩
  · rintro ⟨e, -, he⟩
    exact mem_manifoldInterior_iff.1 (coverProj_mem hq e) (he ▸ hσ s)
  · exact sub_add_sub_cancel (capProduct a z Φ) _ (coverMap ℂ p u 2 c) ▸
      add_mem hcap (hrange (hι hc') hc hcl)
  · obtain ⟨d', hd', hdl⟩ := exists_interior_chainClass_eq hE (chainClass d)
    obtain ⟨hfin, hsum⟩ := linearCombination_coverMap_of_twistedLiftSum hq (u := fun e => u e) hK
      hαK hΦU (h := fun g => (u (g.toMul.1 e₀))⁻¹ * u e₀) (fun g e =>
        (congrArg (fun y => (u y)⁻¹ * u e) (hact g.toMul e)).trans
          (inv_mul_deck_eq hu g.toMul e e₀)) d'
    have hcoef : ∀ g : deckTransformations p, Finsupp.linearCombination ℤ α
        (singularChainPush 2 (translate hq (.ofMul g)) d') = f g := fun g => by
      refine hval _ (by rw [singularChainBoundary_singularChainPush, hd', map_zero]) _ ?_
      have h := hf g
      rw [← hdl, map_chainClass _ (hι hd'), ← singularChainPush_comp,
        show (g.1 : C(E, E)).comp ι = ι.comp (translate hq (.ofMul g)) from
          ContinuousMap.ext fun e => (hact g e).symm, singularChainPush_comp] at h
      exact h
    refine ⟨(hfin.preimage Additive.ofMul.injective.injOn).subset fun g hg h => hg
      (Int.cast_eq_zero.1 ((hcoef g).symm.trans h)), ?_⟩
    obtain ⟨w, hw⟩ := hrange hd (hι hd') hdl.symm
    have hval0 := linearCombination_coverBoundary a Φ w
    rw [hw, hΦ0, map_sub, ← hmap, hsum] at hval0
    refine (sub_eq_zero.1 (hval0.trans (by simp))).trans
      ((finsum_comp_equiv Additive.ofMul).symm.trans (finsum_congr fun g => ?_))
    rw [hcoef, Rat.cast_intCast, mul_inv_rev, inv_inv]
    rfl

end TopManifold.EquivariantHomology

end
