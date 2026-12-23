/-
Cycles of the infinite cyclic covering from an open part that carries its homology.
-/
import Canon.Lemmas.CyclicCover.GermChains
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.OpenCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.Descent
import Canon.Lemmas.MixedLemmas.HalfSolvable.OpenPart

/-!
# Cycles from an open part

Let `X` be an oriented 4-manifold with a map `f` to the circle, let `t` be the deck transformation
of the infinite cyclic covering given by `f`, and let `X₀` be an open part of `X`.  If `(t - 1) ^ 2`
moves every class of dimension two of the covering into the image of the homology of the part over
`X₀`, then cycles over `X₀` with dual cocycles as in `MixedLemmas.HalfSolvable.IsCoverLagrangian` are
such cycles for `X` too.  For a cocycle `ω` of bounded height which vanishes on their translates
vanishes on the cycles over `X₀` orthogonal to them.  So the values of `ω` on the translates of
another orthogonal cycle form a finite sequence with vanishing second differences: they are zero.

## Main results

* `MixedLemmas.HalfSolvable.IsCoverLagrangian.exists_of_isOpenEmbedding`
-/

open AlgebraicTopology CategoryTheory CyclicCovering FarTopology.CG Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- A finite sequence with vanishing second differences is zero. -/
theorem eq_zero_of_forall_sub_sub {f : ℤ →₀ ℚ}
    (h : ∀ k, f (k + 2) - f (k + 1) - (f (k + 1) - f k) = 0) : f = 0 := by
  have h1 : ∀ k, f (k + 1) - f k = 0 := fun k =>
    apply_eq_zero_of_forall_ge (f := Finsupp.equivMapDomain (Equiv.subRight 1) f - f)
      fun j _ => sub_eq_zero.1 ((congrArg (fun i => f i - f (j + 1) - (f (j + 1) - f j))
        (add_assoc j 1 1)).trans (h j))
  exact Finsupp.ext fun k => apply_eq_zero_of_forall_ge fun j _ => sub_eq_zero.1 (h1 j)

/-- **Chains for a relation between classes.**  If `(t - 1) ^ 2` moves the class of the cycle `Z`
into the image of the homology of a part, it moves `Z` to a cycle of the part, up to a boundary. -/
theorem exists_boundary_eq_of_sub_sub_eq {U U' : Type} [TopologicalSpace U] [TopologicalSpace U']
    (τ : C(U, U)) (i : C(U', U)) {n : ℕ} {Z : singularChain U n}
    (hZ : singularChainBoundary U n Z = 0)
    {v : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of U')}
    (hv : (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom i)).hom v =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom τ)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom τ)).hom (AlgebraicTopology.chainClass U n Z) -
            AlgebraicTopology.chainClass U n Z) -
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom τ)).hom (AlgebraicTopology.chainClass U n Z) -
            AlgebraicTopology.chainClass U n Z)) :
    ∃ (c : singularChain U' n) (B : singularChain U (n + 1)), singularChainBoundary U' n c = 0 ∧
      singularChainBoundary U (n + 1) B =
        singularChainPush n τ (singularChainPush n τ Z - Z) - (singularChainPush n τ Z - Z) -
          singularChainPush n i c := by
  obtain ⟨c, hc, hcv⟩ := exists_chainClass_eq ((chainHomologyEquiv U' n).symm v)
  obtain rfl : AlgebraicTopology.chainClass U' n c = v :=
    (congrArg (chainHomologyEquiv U' n) hcv).trans ((chainHomologyEquiv U' n).apply_symm_apply v)
  have hpush : ∀ {A : singularChain U n}, singularChainBoundary U n A = 0 →
      singularChainBoundary U n (singularChainPush n τ A) = 0 := fun hA => by
    rw [singularChainBoundary_singularChainPush, hA, map_zero]
  have h1 : singularChainBoundary U n (singularChainPush n τ Z - Z) = 0 := by
    rw [map_sub, hpush hZ, hZ, sub_zero]
  have h2 : singularChainBoundary U n (singularChainPush n τ (singularChainPush n τ Z - Z) -
      (singularChainPush n τ Z - Z)) = 0 := by
    rw [map_sub, hpush h1, h1, sub_zero]
  have h3 : singularChainBoundary U n (singularChainPush n i c) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨B, hB⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero
    (z := singularChainPush n τ (singularChainPush n τ Z - Z) - (singularChainPush n τ Z - Z) -
      singularChainPush n i c) (by rw [map_sub, h2, h3, sub_zero]) (by
    rw [AlgebraicTopology.chainClass_sub h2 h3, AlgebraicTopology.chainClass_sub (hpush h1) h1,
      ← AlgebraicTopology.map_chainClass τ h1, AlgebraicTopology.chainClass_sub (hpush hZ) hZ,
      ← AlgebraicTopology.map_chainClass τ hZ, ← AlgebraicTopology.map_chainClass i hc]
    exact sub_eq_zero.2 hv.symm)
  exact ⟨c, B, hc, hB⟩

/-- **The part of a covering that carries the classes up to `(t - 1) ^ 2`**, on chains. -/
theorem LineCover.exists_boundary_eq_sub_part {X₀ X : Type} [TopologicalSpace X₀]
    [TopologicalSpace X] {j : C(X₀, X)} (hj : IsOpenEmbedding j) {f : C(X, Circle)} {U : Set X}
    (hU : range j = U) {n : ℕ} {Z : singularChain (LineCover f) n}
    (hZ : singularChainBoundary _ n Z = 0)
    (h : ∀ x, ∃ v, overHom (fun z : LineCover f => z.1.1) U n v =
      shiftHom (deck (isAddQuotientCoveringMap f) 1) n
        (shiftHom (deck (isAddQuotientCoveringMap f) 1) n x - x) -
          (shiftHom (deck (isAddQuotientCoveringMap f) 1) n x - x)) :
    ∃ (c : singularChain (LineCover (f.comp j)) n) (B : singularChain (LineCover f) (n + 1)),
      singularChainBoundary _ n c = 0 ∧ singularChainBoundary _ (n + 1) B =
        singularChainPush n (deck (isAddQuotientCoveringMap f) 1)
          (singularChainPush n (deck (isAddQuotientCoveringMap f) 1) Z - Z) -
        (singularChainPush n (deck (isAddQuotientCoveringMap f) 1) Z - Z) -
          singularChainPush n (partMap j f) c := by
  subst hU
  obtain ⟨v, hv⟩ := h (AlgebraicTopology.chainClass _ n Z)
  obtain ⟨c, B, hc, hB⟩ := exists_boundary_eq_of_sub_sub_eq (deck (isAddQuotientCoveringMap f) 1)
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥((fun z : LineCover f => z.1.1) ⁻¹' range j), LineCover f)) hZ hv
  -- the part of the covering over the image is the covering of the part
  let κ := (isOpenEmbedding_partMap hj f).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_partMap f))
  let κ' : C(↥((fun z : LineCover f => z.1.1) ⁻¹' range j), LineCover (f.comp j)) :=
    ⟨κ.symm, κ.symm.continuous⟩
  refine ⟨singularChainPush n κ' c, B, by
    rw [singularChainBoundary_singularChainPush, hc, map_zero], ?_⟩
  rw [← singularChainPush_comp, show (partMap j f).comp κ' = ⟨Subtype.val, continuous_subtype_val⟩
    from ContinuousMap.ext fun x => congrArg Subtype.val (κ.apply_symm_apply x)]
  exact hB

variable {X₀ X : Type} [TopologicalSpace X₀] [TopologicalSpace X] {j : C(X₀, X)}
  {f : C(X, Circle)} {m : ℕ} {L₀ : Set X₀} {α₀ : Fin m → singularCochain (LineCover (f.comp j)) ℚ 2}
  {l₀ : Fin m → singularChain (LineCover (f.comp j)) 2}

/-- A cocycle of bounded height which vanishes on the translates of the cycles `l₀ i` of the part
vanishes on a cycle `Z` orthogonal to these, if `(t - 1) ^ 2` moves `Z` into the part. -/
theorem linearCombination_eq_zero_of_part {O₀ : singularChain X₀ 4 → X₀ → Prop}
    (h₀ : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap (f.comp j)) O₀ L₀ α₀ l₀)
    {α : Fin m → singularCochain (LineCover f) ℚ 2}
    (hα : ∀ i, singularCoboundary ℚ _ ℚ 2 (α i) = 0)
    (hαc : ∀ i c, singularChainBoundary _ 2 c = 0 →
      Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (LineCover.partMap j f) c) =
        Finsupp.linearCombination ℤ (α₀ i) c)
    {θ : C(LineCover f, ℝ)} (hθ : IsTurnHeight θ) {K : Set (LineCover f)}
    (hK : Bornology.IsBounded (θ '' K)) {ω : singularCochain (LineCover f) ℚ 2}
    (hωK : IsVanishingOn ω Kᶜ) (hω : singularCoboundary ℚ _ ℚ 2 ω = 0)
    (hωl : ∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush 2
      (deck (LineCover.isAddQuotientCoveringMap f) k)
        (singularChainPush 2 (LineCover.partMap j f) (l₀ i))) = 0)
    {Z : singularChain (LineCover f) 2}
    (hαZ : ∀ i k, Finsupp.linearCombination ℤ (α i)
      (singularChainPush 2 (deck (LineCover.isAddQuotientCoveringMap f) k) Z) = 0)
    {c : singularChain (LineCover (f.comp j)) 2} (hc : singularChainBoundary _ 2 c = 0)
    {B : singularChain (LineCover f) 3}
    (hB : singularChainBoundary _ 3 B =
      singularChainPush 2 (deck (LineCover.isAddQuotientCoveringMap f) 1)
          (singularChainPush 2 (deck (LineCover.isAddQuotientCoveringMap f) 1) Z - Z) -
        (singularChainPush 2 (deck (LineCover.isAddQuotientCoveringMap f) 1) Z - Z) -
          singularChainPush 2 (LineCover.partMap j f) c) :
    Finsupp.linearCombination ℤ ω Z = 0 := by
  set hp := LineCover.isAddQuotientCoveringMap f
  set hp₀ := LineCover.isAddQuotientCoveringMap (f.comp j)
  set J := LineCover.partMap j f
  have hdeck : ∀ k (A : singularChain (LineCover (f.comp j)) 2),
      singularChainPush 2 (deck hp k) (singularChainPush 2 J A) =
        singularChainPush 2 J (singularChainPush 2 (deck hp₀ k) A) := fun k A => by
    rw [← singularChainPush_comp, ← singularChainPush_comp]
    rfl
  -- the values of a cocycle on the translates of the chain of the part
  have hval : ∀ φ : singularCochain (LineCover f) ℚ 2, singularCoboundary ℚ _ ℚ 2 φ = 0 → ∀ k,
      Finsupp.linearCombination ℤ φ (singularChainPush 2 J (singularChainPush 2 (deck hp₀ k) c)) =
        Finsupp.linearCombination ℤ φ (singularChainPush 2 (deck hp (k + 2)) Z) -
          Finsupp.linearCombination ℤ φ (singularChainPush 2 (deck hp (k + 1)) Z) -
          (Finsupp.linearCombination ℤ φ (singularChainPush 2 (deck hp (k + 1)) Z) -
            Finsupp.linearCombination ℤ φ (singularChainPush 2 (deck hp k) Z)) := by
    intro φ hφ k
    have hadd : ∀ A : singularChain (LineCover f) 2,
        singularChainPush 2 (deck hp k) (singularChainPush 2 (deck hp 1) A) =
          singularChainPush 2 (deck hp (k + 1)) A := fun A => by
      rw [← singularChainPush_comp]
      exact congrArg (singularChainPush 2 · A) (ContinuousMap.ext fun x => (add_vadd k 1 x).symm)
    have hadd' : ∀ A : singularChain (LineCover f) 2,
        singularChainPush 2 (deck hp (k + 1)) (singularChainPush 2 (deck hp 1) A) =
          singularChainPush 2 (deck hp (k + 2)) A := fun A => by
      rw [← singularChainPush_comp]
      refine congrArg (singularChainPush 2 · A) (ContinuousMap.ext fun x => ?_)
      exact ((add_vadd (k + 1) 1 x).symm).trans (congrArg (· +ᵥ x) (add_assoc k 1 1))
    have h := linearCombination_singularCoboundary_eq (R := ℚ) 2 φ
      (singularChainPush 3 (deck hp k) B)
    rw [hφ, Finsupp.linearCombination_zero, LinearMap.zero_apply,
      singularChainBoundary_singularChainPush, hB] at h
    simp only [map_sub, hadd, hadd', hdeck] at h
    linarith
  -- the cocycle vanishes on the translates of the chain of the part
  have hωc : ∀ k, Finsupp.linearCombination ℤ ω
      (singularChainPush 2 J (singularChainPush 2 (deck hp₀ k) c)) = 0 := fun k => by
    rw [← linearCombination_singularCochainMap_eq (R := ℚ)]
    refine h₀.orthogonal (θ.comp J) (fun k x => hθ k (J x)) (J ⁻¹' K) (hK.subset ?_) _
      (hωK.singularCochainMap ℚ J) (by rw [← singularCochainMap_singularCoboundary, hω, map_zero])
      (fun i k => ?_) _ (by rw [singularChainBoundary_singularChainPush, hc, map_zero])
      fun i l => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨J x, hx, rfl⟩
    · rw [linearCombination_singularCochainMap_eq, ← hdeck]
      exact hωl i k
    · rw [← singularChainPush_comp, show (deck hp₀ l).comp (deck hp₀ k) = deck hp₀ (l + k) from
        ContinuousMap.ext fun x => (add_vadd l k x).symm, ← hαc i _ (by
          rw [singularChainBoundary_singularChainPush, hc, map_zero]), hval _ (hα i), hαZ, hαZ, hαZ,
        sub_self]
  obtain ⟨w, hw, -⟩ := hθ.exists_values hp hK hωK
  have h1 := hw Z 0
  rw [eq_zero_of_forall_sub_sub (f := w Z) fun k => by rw [hw, hw, hw, ← hval ω hω, hωc],
    linearCombination_singularChainPush, show ω ∘ singularSimplexMap _ (deck hp 0) = ω from
      funext fun σ => congrArg ω (CassonGordon.singularSimplexMap_deck_zero hp σ)] at h1
  exact h1.symm

/-- **Cycles from an open part.**  Let `X₀` be an open part of an oriented 4-manifold `X`, such that
`(t - 1) ^ 2` moves all classes of dimension two of the infinite cyclic covering into the image of
the homology of the part over `X₀`.  Cycles over `X₀` with intersection numbers zero whose
translates fill their own orthogonal complement do so in the whole covering. -/
theorem IsCoverLagrangian.exists_of_isOpenEmbedding [T2Space X₀] [T2Space X]
    {O : singularChain X 4 → X → Prop}
    (h₀ : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap (f.comp j))
      (pullbackOrientation j O) L₀ α₀ l₀) (hj : IsOpenEmbedding j) (hO : IsOrientation O)
    {U : Set X} (hU : range j = U)
    (h : ∀ x, ∃ v, overHom (fun z : LineCover f => z.1.1) U 2 v =
      shiftHom (deck (LineCover.isAddQuotientCoveringMap f) 1) 2
        (shiftHom (deck (LineCover.isAddQuotientCoveringMap f) 1) 2 x - x) -
          (shiftHom (deck (LineCover.isAddQuotientCoveringMap f) 1) 2 x - x)) :
    ∃ α, IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O univ α
      fun i => singularChainPush 2 (LineCover.partMap j f) (l₀ i) := by
  obtain ⟨K, hK, -, hαK⟩ := h₀.support
  obtain ⟨α, hα, hαJ, hαd, -, hαc⟩ :=
    exists_dual_cocycles_of_isOpenEmbedding hj hO h₀.cocycle hK hαK h₀.dual
  refine ⟨α, hα, fun i => ?_, ⟨_, hK.image (LineCover.partMap j f).continuous, subset_univ _, hαJ⟩,
    hαd, fun i i' k => ?_, fun θ hθ K' hK' ω hωK hω hωl Z hZ hαZ => ?_⟩
  · rw [singularChainBoundary_singularChainPush, h₀.cycle, map_zero]
  · rw [← singularChainPush_comp, LineCover.deck_comp_partMap, singularChainPush_comp, hαc,
      h₀.isotropic]
    rw [singularChainBoundary_singularChainPush, h₀.cycle, map_zero]
  · obtain ⟨c, B, hc, hB⟩ := LineCover.exists_boundary_eq_sub_part hj hU hZ h
    exact linearCombination_eq_zero_of_part h₀ hα hαc hθ hK' hωK hω hωl hαZ hc hB

end MixedLemmas.HalfSolvable
