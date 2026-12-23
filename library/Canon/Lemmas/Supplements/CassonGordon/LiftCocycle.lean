/-
Cocycles dual to the lifts of a class of a covering.
-/
import Canon.Lemmas.TopologicalTheories.CG.Lifts.Transfer
import Canon.Lemmas.Knot.Solvable.LiftedNumber
import Canon.Lemmas.Knot.Solvable.WallForm

/-!
# Cocycles dual to the lifts of a class

Let `p : E → V` be a regular covering of a compact 4-manifold, and let the interior of `V` lie
openly in a space `W₁`.  A lift `J` of the interior of `E` to a space `T` over `W₁` is a covering of
its image, and the cocycle dual to a class `x` of `E` has a transfer along `J`.  This is an integral
cocycle of `T` with compact support, dual to the image of `x`, whose values on the images of classes
under other lifts are sums of intersection numbers in `E`.

## Main results

* `Supplements.exists_liftCocycle`: the cocycle.
* `Supplements.isIntersectionNumber_swap`: intersection numbers in the other order.
-/

open AlgebraicTopology CassonGordon CategoryTheory Set SingularHomology TopManifold Topology
open FarTopology.CG MixedLemmas MixedLemmas.HalfSolvable
open Finsupp (linearCombination)

noncomputable section

namespace Supplements

variable {V W₁ E T : Type} [TopologicalSpace V] [TopologicalSpace W₁] [TopologicalSpace E]
  [TopologicalSpace T]

/-- A local homeomorphism on the interiors. -/
def onInterior {n : ℕ} {p : C(E, V)} (hp : IsLocalHomeomorph p) :
    C(↥(manifoldInterior n E), ↥(manifoldInterior n V)) :=
  ⟨fun e => ⟨p e, (manifoldInterior_eq_preimage hp).le e.2⟩, by fun_prop⟩

/-- A covering transformation on the interior. -/
abbrev deckInterior {n : ℕ} {p : C(E, V)} (τ : deckTransformations p) :
    C(↥(manifoldInterior n E), ↥(manifoldInterior n E)) :=
  onInterior (p := (τ.1 : C(E, E))) τ.1.isLocalHomeomorph

/-- The class of a cycle of the interior. -/
abbrev interiorClass {n : ℕ} (c : singularChain ↥(manifoldInterior n E) 2) : integralH2 E :=
  chainClass (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ c)

/-- Two lifts along a local homeomorphism that agree at a point are equal. -/
theorem eq_of_comp_eq [T2Space T] {ρ : C(T, W₁)} (hρ : IsLocalHomeomorph ρ) {N : Type*}
    [TopologicalSpace N] [PreconnectedSpace N] {J K : C(N, T)} (h : ρ.comp J = ρ.comp K) {e : N}
    (he : J e = K e) : J = K :=
  DFunLike.coe_injective ((T2Space.isSeparatedMap ρ).eq_of_comp_eq hρ.isLocallyInjective
    J.continuous K.continuous (congrArg DFunLike.coe h) e he)

section Lift

variable {n : ℕ} {p : C(E, V)} (hp : IsNormalCovering p)
  {f : C(↥(manifoldInterior n V), W₁)} {ρ : C(T, W₁)} {J K : C(↥(manifoldInterior n E), T)}

/-- A lift after a covering transformation is a lift. -/
theorem comp_deckInterior
    (hJ : ρ.comp J = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph))
    (τ : deckTransformations p) :
    ρ.comp (J.comp (deckInterior τ)) = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph) := by
  rw [← ContinuousMap.comp_assoc, hJ]
  exact ContinuousMap.ext fun e => congrArg f (Subtype.ext (congrFun τ.2 e.1))

/-- **Points with the same image under two lifts** differ by a covering transformation that takes
one lift to the other. -/
theorem exists_deck_of_lift_eq [T2Space T] [PreconnectedSpace ↥(manifoldInterior n E)]
    (hf : Function.Injective f) (hρ : IsLocalHomeomorph ρ)
    (hJ : ρ.comp J = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph))
    (hK : ρ.comp K = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph))
    {e e' : ↥(manifoldInterior n E)} (h : J e' = K e) :
    ∃ τ : deckTransformations p, deckInterior τ e = e' ∧ J.comp (deckInterior τ) = K := by
  have h1 : p e = p e' := congrArg Subtype.val (hf ((DFunLike.congr_fun hK e).symm.trans
    ((congrArg ρ h.symm).trans (DFunLike.congr_fun hJ e'))))
  obtain ⟨τ, hτ, hτe⟩ := hp.exists_deck e.1 e'.1 h1
  have h2 : deckInterior (n := n) ⟨τ, hτ⟩ e = e' := Subtype.ext hτe
  exact ⟨⟨τ, hτ⟩, h2, eq_of_comp_eq hρ ((comp_deckInterior hp hJ _).trans hK.symm) (e := e)
    ((congrArg J h2).trans h)⟩

/-- **A lift is a covering of its image**, with a group of covering transformations. -/
theorem exists_isQuotientCoveringMap_of_lift [T2Space T] [PreconnectedSpace E]
    [PreconnectedSpace ↥(manifoldInterior n E)] (hf : Function.Injective f)
    (hρ : IsLocalHomeomorph ρ) (hJl : IsLocalHomeomorph J)
    (hJ : ρ.comp J = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph)) :
    ∃ (H : Subgroup (deckTransformations p)) (_ : MulAction H ↥(manifoldInterior n E)),
      (∀ τ : deckTransformations p, τ ∈ H ↔ J.comp (deckInterior τ) = J) ∧
      IsQuotientCoveringMap (rangeFactorization J) H ∧
      ∀ (τ : H) (e : ↥(manifoldInterior n E)), τ • e = deckInterior τ.1 e := by
  let H : Subgroup (deckTransformations p) :=
    { carrier := {τ | J.comp (deckInterior τ) = J}
      one_mem' := ContinuousMap.ext fun _ => rfl
      mul_mem' := fun {σ τ} hσ hτ => ContinuousMap.ext fun e =>
        (DFunLike.congr_fun hσ (deckInterior τ e)).trans (DFunLike.congr_fun hτ e)
      inv_mem' := fun {τ} hτ => ContinuousMap.ext fun e =>
        (DFunLike.congr_fun hτ (deckInterior τ⁻¹ e)).symm.trans
          (congrArg J (Subtype.ext (τ.1.apply_symm_apply e.1))) }
  let act : MulAction H ↥(manifoldInterior n E) :=
    { smul := fun τ e => deckInterior τ.1 e
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hopen : IsOpenMap (rangeFactorization J) := fun U hU =>
    ⟨J '' U, hJl.isOpenMap U hU, by
      ext ⟨y, hy⟩
      simp [rangeFactorization]⟩
  refine ⟨H, act, fun _ => Iff.rfl,
    { toIsQuotientMap := hopen.isQuotientMap (by fun_prop) rangeFactorization_surjective
      continuous_const_smul := fun τ => (deckInterior τ.1).continuous
      apply_eq_iff_mem_orbit := fun {a b} => ⟨fun h => ?_, ?_⟩
      disjoint := fun e => ?_ }, fun _ _ => rfl⟩
  · obtain ⟨τ, hτ, hτJ⟩ := exists_deck_of_lift_eq hp hf hρ hJ hJ (congrArg Subtype.val h)
    exact ⟨⟨τ, hτJ⟩, hτ⟩
  · rintro ⟨τ, rfl⟩
    exact Subtype.ext (DFunLike.congr_fun τ.2 b)
  · obtain ⟨Φ, he, hΦ⟩ := hp.isCoveringMap.isLocalHomeomorph e.1
    refine ⟨Subtype.val ⁻¹' Φ.source, continuous_subtype_val.continuousAt
      (Φ.open_source.mem_nhds he), fun τ => ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hu'⟩
    have h1 : p (τ.1.1 u.1) = p u.1 := congrFun τ.1.2 u.1
    have h2 : τ.1.1 u.1 = u.1 := Φ.injOn hu' hu (by rw [← hΦ]; exact h1)
    exact Subtype.ext (Subtype.ext (Homeomorph.ext (congrFun (hp.isCoveringMap.eq_of_comp_eq
      τ.1.1.continuous continuous_id τ.1.2 u.1 h2))))

end Lift

open scoped Classical in
/-- **The cocycle of a lift.** -/
theorem exists_liftCocycle [CompactSpace V] [PathConnectedSpace E]
    (hV : IsTopologicalManifold (2 + 2) V) {p : C(E, V)} (hp : IsNormalCovering p)
    (o : Orientation (2 + 2) E) {f : C(↥(manifoldInterior (2 + 2) V), W₁)}
    (hf : IsOpenEmbedding f) [T2Space T] {ρ : C(T, W₁)} (hρ : IsLocalHomeomorph ρ)
    {J : C(↥(manifoldInterior (2 + 2) E), T)}
    (hJ : ρ.comp J = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph))
    {a : singularChain ↥(manifoldInterior (2 + 2) E) 2} (ha : singularChainBoundary _ 2 a = 0) :
    ∃ (Φ : singularCochain T ℤ 2) (A : Set T), A ⊆ range J ∧
      IsDualPair A Φ (singularChainPush 2 J a) ∧
      ∀ K : C(↥(manifoldInterior (2 + 2) E), T),
        ρ.comp K = f.comp (onInterior hp.isCoveringMap.isLocalHomeomorph) →
        ∀ b, singularChainBoundary _ 2 b = 0 → ∀ m : ℤ,
        (∀ τ : deckTransformations p, IsIntersectionNumber o (interiorClass a)
          (integralH2Map (τ.1 : C(E, E)) (interiorClass b)) (if τ = 1 then m else 0)) →
        linearCombination ℤ Φ (singularChainPush 2 K b) = if K = J then m else 0 := by
  have hE : IsTopologicalManifold (2 + 2) E := isTopologicalManifold_of_isCoveringMap hV
    hp.isCoveringMap
  have := hE.t2Space
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  have := pathConnectedSpace_manifoldInterior hE
  have hJl : IsLocalHomeomorph J := by
    refine .of_comp (g := ρ) ?_ hρ J.continuous
    rw [← ContinuousMap.coe_comp, hJ]
    refine hf.isLocalHomeomorph.comp (.of_comp (g := Subtype.val) ?_
      hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph (by fun_prop))
    exact hp.isCoveringMap.isLocalHomeomorph.comp
      hE.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  obtain ⟨H, _, hH, hq, hact⟩ :=
    exists_isQuotientCoveringMap_of_lift hp hf.injective hρ hJl hJ
  have hU : IsOpen (range J) := hJl.isOpenMap.isOpen_range
  -- the dual cocycle of the interior
  obtain ⟨O', hO', hOo'⟩ := exists_isOrientation_manifoldInterior hE two_pos o
  obtain ⟨m₀, hm₀⟩ := exists_isIntersectionNumber hE two_pos o (interiorClass a) (interiorClass a)
  obtain ⟨x', α, hx', hα, hαd, hαv⟩ := hm₀.exists_dual hE two_pos hO' hOo'
  obtain rfl : chainClass a = x' := (bijective_homologyMap_manifoldInterior hE 2).1
    ((map_chainClass _ ha).trans hx'.symm)
  obtain ⟨⟨A, hA, -, hαA⟩, -⟩ := mem_compactSupportCocycles.1 hα
  have hαA : IsVanishingOn α.1 Aᶜ := fun σ hσ =>
    Int.cast_injective ((hαA σ hσ).trans Int.cast_zero.symm)
  have hdual : IsDualPair A α.1 a :=
    { isCompact := hA
      isVanishingOn := hαA
      singularCoboundary_eq_zero := α.2
      singularChainBoundary_eq_zero := ha
      exists_cupPairing_eq := fun O hO => by
        obtain ⟨u, hu⟩ := exists_eq_signedOrientation hO hO' (by norm_num) isPreconnected_univ
          fun x => ⟨.id _, mem_univ _, LowDimensionalTopology.mapsOrientation_id _,
            LowDimensionalTopology.mapsOrientation_id _⟩
        refine ⟨u, fun w hw => ?_⟩
        rw [hu, cupPairing_signedOrientation hO' (by norm_num) u rfl (by rwa [cocyclesOn_univ]) hα,
          ← hαd ⟨_, hw⟩, singularCocycleEval_chainClass _ ha] }
  -- its transfer
  obtain ⟨Φ, hΦ⟩ := exists_isTransfer hq hU hA hαA α.2
  refine ⟨Φ, J '' A, image_subset_range _ _, hdual.transfer hq hU hΦ, fun K hK b hb m hm => ?_⟩
  have hval : ∀ {c : singularChain ↥(manifoldInterior (2 + 2) E) 2},
      singularChainBoundary _ 2 c = 0 → singularChainBoundary E 2
        (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ c) = 0 := fun hc => by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  by_cases h : ∃ τ : deckTransformations p, J.comp (deckInterior τ) = K
  · obtain ⟨τ, rfl⟩ := h
    have hτb : singularChainBoundary _ 2 (singularChainPush 2 (deckInterior τ) b) = 0 := by
      rw [singularChainBoundary_singularChainPush, hb, map_zero]
    have h1 : ∀ g : H, linearCombination ℤ α.1 (singularChainPush 2 (smulMap hq g)
        (singularChainPush 2 (deckInterior τ) b)) = if g.1 * τ = 1 then m else 0 := fun g => by
      have hc : singularChainBoundary _ 2 (singularChainPush 2 (smulMap hq g)
          (singularChainPush 2 (deckInterior τ) b)) = 0 := by
        rw [singularChainBoundary_singularChainPush, hτb, map_zero]
      rw [← singularCocycleEval_chainClass α hc]
      refine hαv _ _ ?_
      rw [map_chainClass _ hc]
      convert hm (g.1 * τ) using 1
      rw [integralH2Map, map_chainClass _ (hval hb), ← singularChainPush_comp,
        ← singularChainPush_comp, ← singularChainPush_comp]
      exact congrArg (fun g => chainClass (singularChainPush 2 g b))
        (ContinuousMap.ext fun e => congrArg Subtype.val (hact g (deckInterior τ e)))
    rw [singularChainPush_comp, (hΦ.linearCombination_push hq hU hA hαA α.2 hτb).2, finsum_congr h1]
    have h2 : J.comp (deckInterior τ) = J ↔ τ ∈ H := (hH τ).symm
    by_cases hτ : τ ∈ H
    · rw [if_pos (h2.2 hτ), finsum_eq_single _ ⟨τ⁻¹, H.inv_mem hτ⟩ fun g hg => ?_]
      · simp
      · exact if_neg fun h => hg (Subtype.ext (eq_inv_of_mul_eq_one_left h))
    · rw [if_neg (mt h2.1 hτ)]
      refine finsum_eq_zero_of_forall_eq_zero fun g => if_neg fun h => hτ ?_
      rw [← inv_eq_of_mul_eq_one_right h]
      exact H.inv_mem g.2
  · rw [if_neg fun hKJ : K = J => h ⟨1, (ContinuousMap.ext fun _ => rfl).trans hKJ.symm⟩]
    refine hΦ.isVanishingOn.linearCombination_eq_zero
      (singularChainPush_mem_singularChainsIn_of_forall 2 K (fun e => ?_) b)
    rintro ⟨e', -, he'⟩
    obtain ⟨τ, -, hτ⟩ := exists_deck_of_lift_eq hp hf.injective hρ hJ hK he'
    exact h ⟨τ, hτ⟩

/-- **Cocycles dual to one cycle** have the same values on cycles, up to a sign. -/
theorem exists_linearCombination_eq_of_isDualPair [T2Space T] {A A' : Set T}
    {α α' : singularCochain T ℤ 2} {c : singularChain T 2} (h : IsDualPair A α c)
    (h' : IsDualPair A' α' c) {O : singularChain T 4 → T → Prop} (hO : IsOrientation O) :
    ∃ u : ℤˣ, ∀ z, singularChainBoundary T 2 z = 0 →
      linearCombination ℤ α z = u * linearCombination ℤ α' z := by
  have hmem : ∀ {A : Set T} {α : singularCochain T ℤ 2}, IsDualPair A α c →
      ratCochain α ∈ compactSupportCocycles (univ : Set T) 2 := fun {A α} h =>
    mem_compactSupportCocycles.2 ⟨⟨A, h.isCompact, subset_univ A, h.isVanishingOn.ratCochain⟩, by
      rw [← ratCochain_singularCoboundary, h.singularCoboundary_eq_zero]
      exact funext fun _ => Int.cast_zero⟩
  obtain ⟨u, hu⟩ := h.exists_cupPairing_eq O hO
  obtain ⟨u', hu'⟩ := h'.exists_cupPairing_eq O hO
  refine ⟨u * u', fun z hz => Int.cast_injective (α := ℚ) ?_⟩
  have h1 := linearCombination_eq_of_cupPairing_eq hO (hmem h)
    (Submodule.smul_mem _ (((u * u' : ℤˣ) : ℤ) : ℚ) (hmem h')) (fun w hw => ?_) hz
  · rw [linearCombination_ratCochain] at h1
    rw [h1, linearCombination_smul_cochain, linearCombination_ratCochain, smul_eq_mul, Int.cast_mul]
  · have hw' : singularCoboundary ℚ T ℚ 2 w = 0 := by rwa [cocyclesOn_univ] at hw
    rw [Oriented.cupPairing_smul_right hO isOpen_univ rfl _ hw (hmem h'), hu w hw', hu' w hw',
      ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, mul_assoc u, Int.units_mul_self, mul_one]

open scoped Classical in
/-- **Intersection numbers with the translates in the other order**, when only one of them is not
zero. -/
theorem isIntersectionNumber_swap [CompactSpace V] [PathConnectedSpace E]
    (hV : IsTopologicalManifold (2 + 2) V) {p : C(E, V)} (hp : IsNormalCovering p)
    {o : Orientation (2 + 2) E} {x y : integralH2 E} {m : ℤ}
    (h : ∀ τ : deckTransformations p,
      IsIntersectionNumber o x (integralH2Map (τ.1 : C(E, E)) y) (if τ = 1 then m else 0))
    (τ : deckTransformations p) :
    IsIntersectionNumber o y (integralH2Map (τ.1 : C(E, E)) x) (if τ = 1 then m else 0) := by
  obtain ⟨B, hs, hB⟩ :=
    exists_intersectionForm (isTopologicalManifold_of_isCoveringMap hV hp.isCoveringMap) o
  have hid : ∀ z : integralH2 E, integralH2Map (ContinuousMap.id E) z = z := fun z => by
    rw [integralH2Map, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hB, hs]
  by_cases hτ : τ = 1
  · subst hτ
    exact ((hB _ _ _).1 (h 1)).trans
      ((congrArg (B x) (hid y)).trans (congrArg (B · y) (hid x)).symm)
  · obtain ⟨u, hu⟩ := exists_isIntersectionNumber_lift hV hV hp hp.isCoveringMap (f := .id V)
      hV.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal (J := (τ.1 : C(E, E)))
      (ContinuousMap.ext (congrFun τ.2)) o o
    have h1 := (hB _ _ _).1 (hu (.id E) rfl x y _ h)
    rw [hid] at h1
    rw [← h1, if_neg hτ, finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
    exact fun σ hσ => if_neg fun h1 => hτ (Subtype.ext (Homeomorph.ext fun e => by
      subst h1
      exact DFunLike.congr_fun hσ e))

end Supplements
