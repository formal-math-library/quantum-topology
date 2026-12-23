/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.KTheory.UnitalRestriction
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero

/-!
# The classes of invariant components

Over a compact space the indicator of an invariant open and closed set is a fixed idempotent
section of a twisting by `ℂ`, with a class of rank one on the set and zero elsewhere.  These
classes are kept by pull-back, multiplied by exterior products and moved by extension by zero as
the sets are.

## Main definitions

* `QuantisationTheory.SurfaceCorrespondence.indicatorClass`: the class of an invariant component.
-/

noncomputable section

open Matrix Topology KTheory KTheory.CompactOperatorBundle FurtherNotions.TwistedPairing

namespace QuantisationTheory.SurfaceCorrespondence

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [CompactSpace X] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X ℂ P)

/-- The indicator of an open and closed set, as a section. -/
def indicatorSection (U : Set X) (hU : IsClopen U) : σ.sectionAlgebra :=
  ⟨fun p => U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj p),
    (hU.continuous_indicator continuous_const).comp σ.continuous_proj,
    fun _ => isCompactOperator_of_locallyCompactSpace_dom _,
    fun p u => by
      beta_reduce
      rw [σ.proj_act]
      by_cases h : σ.proj p ∈ U
      · rw [Set.indicator_of_mem h, mul_one, Unitary.star_mul_self_of_mem u.2]
      · rw [Set.indicator_of_notMem h, mul_zero, zero_mul],
    fun _ _ => ⟨Set.univ, isCompact_univ, fun _ hp => absurd (Set.mem_univ _) hp⟩⟩

/-- The class of an invariant open and closed set. -/
def indicatorClass (U : Set X) (hU : IsClopen U) (hG : ∀ (g : G) (x : X), g • x ∈ U ↔ x ∈ U) :
    equivariantK0 σ.action :=
  equivariantK0.of (σ.idempotentOfSection (indicatorSection σ U hU)
    (Subtype.ext (funext fun p => by
      change U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj p) * U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj p) = U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj p)
      by_cases h : σ.proj p ∈ U <;> simp [h]))
    (fun g => Subtype.ext (funext fun p => by
      change U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj (g⁻¹ • p)) = U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj p)
      rw [σ.proj_smul]
      by_cases h : σ.proj p ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hG _ _).2 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hG _ _).1 h')])))

variable {U : Set X} {hU : IsClopen U} {hG : ∀ (g : G) (x : X), g • x ∈ U ↔ x ∈ U}

/-- It is in the twisted group. -/
theorem indicatorClass_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] :
    indicatorClass σ U hU hG ∈ σ.twistedK :=
  σ.of_idempotentOfSection_mem_twistedK _ _ _

/-- Its rank is one on the set and zero elsewhere. -/
theorem rankAt_indicatorClass (p : P) :
    σ.rankAt p (indicatorClass σ U hU hG) = U.indicator (fun _ => 1) (σ.proj p) := by
  rw [indicatorClass, rankAt_of]
  change σ.valueAt p (Matrix.trace (Matrix.of fun _ _ : Fin 1 =>
    ((indicatorSection σ U hU : σ.sectionAlgebra) : Unitization ℂ σ.sectionAlgebra))) = _
  by_cases h : σ.proj p ∈ U <;> simp [Matrix.trace, valueAt_apply, indicatorSection, h]

/-- For the whole space it is the class of the section one. -/
theorem indicatorClass_univ {h : σ.IsSection 1} (hT : ∀ x, x ∈ U) :
    indicatorClass σ U hU hG = σ.oneClass h :=
  equivariantK0.of_eq_of_rank_one rfl rfl
    (fun _ _ _ _ => congrArg (fun s : σ.sectionAlgebra => (s : Unitization ℂ σ.sectionAlgebra))
      (Subtype.ext (funext fun p => Set.indicator_of_mem (hT (σ.proj p)) fun _ => (1 : ℂ →L[ℂ] ℂ)) :
        indicatorSection σ U hU = ⟨1, h⟩))
    rfl rfl

section pullback

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Pull-back takes the class of a set to that of its preimage. -/
theorem pullbackK0_indicatorClass {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [CompactSpace Y] (f : EquivariantMap G Y X) (hf : IsProperMap f.1)
    {V : Set Y} {hV : IsClopen V} {hGV : ∀ (g : G) (y : Y), g • y ∈ V ↔ y ∈ V}
    (hUV : ∀ y, y ∈ V ↔ f.1 y ∈ U) :
    σ.pullbackK0 f hf (indicatorClass σ U hU hG) = indicatorClass (σ.pullback f) V hV hGV := by
  refine (equivariantK0.map_of _ _ _).trans ?_
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i j k l => ?_) rfl rfl
  change σ.pullbackUnit f hf ((indicatorSection σ U hU : σ.sectionAlgebra) :
      Unitization ℂ σ.sectionAlgebra) =
    ((indicatorSection (σ.pullback f) V hV : (σ.pullback f).sectionAlgebra) :
      Unitization ℂ (σ.pullback f).sectionAlgebra)
  simp [pullbackUnit, Unitization.lift_apply]
  refine Subtype.ext (funext fun q => ?_)
  change U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj q.1.2) = V.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) q.1.1
  rw [← q.2]
  by_cases h : f.1 q.1.1 ∈ U
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hUV _).2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hUV _).1 h')]

omit [CompactSpace X] in
/-- Extension by zero takes the class of a set to that of its image. -/
theorem pushOpen_indicatorClass {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [CompactSpace Y] [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] [CompactSpace Z] [T2Space Z]
    (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
    (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)
    {V : Set Y} {hV : IsClopen V} {hGV : ∀ (g : G) (y : Y), g • y ∈ V ↔ y ∈ V}
    {W : Set Z} {hW : IsClopen W} {hGW : ∀ (g : G) (z : Z), g • z ∈ W ↔ z ∈ W}
    (hVW : W = j.1 '' V) :
    σ.pushOpen a b j hab hj (indicatorClass (σ.pullback a) V hV hGV) =
      indicatorClass (σ.pullback b) W hW hGW := by
  refine (equivariantK0.map_of _ _ _).trans ?_
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i k l m => ?_) rfl rfl
  change σ.extendUnit a b j hab hj ((indicatorSection (σ.pullback a) V hV :
      (σ.pullback a).sectionAlgebra) : Unitization ℂ (σ.pullback a).sectionAlgebra) =
    ((indicatorSection (σ.pullback b) W hW : (σ.pullback b).sectionAlgebra) :
      Unitization ℂ (σ.pullback b).sectionAlgebra)
  simp [extendUnit, Unitization.lift_apply]
  refine Subtype.ext (funext fun r => ?_)
  change Function.extend (σ.frameMap a b j hab) (fun q => V.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) q.1.1) 0 r =
    W.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) r.1.1
  by_cases h : r.1.1 ∈ Set.range j.1
  · obtain ⟨y, hy⟩ := h
    have hr : r = σ.frameMap a b j hab
        ⟨(y, r.1.2), ((hab y).symm.trans (congrArg b.1 hy)).trans r.2⟩ :=
      Subtype.ext (Prod.ext hy.symm rfl)
    rw [hr, (σ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]
    change V.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) y = W.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (j.1 y)
    by_cases h' : y ∈ V
    · rw [Set.indicator_of_mem h', Set.indicator_of_mem (hVW ▸ Set.mem_image_of_mem _ h')]
    · rw [Set.indicator_of_notMem h', Set.indicator_of_notMem
        (by rwa [hVW, hj.injective.mem_set_image])]
  · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
      h ⟨q.1.1, congrArg (fun s : σ.PullbackFrames b => s.1.1) hq⟩,
      Set.indicator_of_notMem fun h' => h (Set.image_subset_range _ _ (hVW ▸ h')), Pi.zero_apply]

end pullback

variable {X₁ X₂ P₁ P₂ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [CompactSpace X₁] [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [CompactSpace X₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {τ₁ : CompactOperatorBundle G X₁ ℂ P₁} {τ₂ : CompactOperatorBundle G X₂ ℂ P₂}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- The product of the classes of two sets is the class of their product. -/
theorem isProduct_indicatorClass (μ : Pairing τ₁ τ₂ σ f) (hf : IsHomeomorph f.1)
    {U₁ : Set X₁} {hU₁ : IsClopen U₁} {hG₁ : ∀ (g : G) (x : X₁), g • x ∈ U₁ ↔ x ∈ U₁}
    {U₂ : Set X₂} {hU₂ : IsClopen U₂} {hG₂ : ∀ (g : G) (x : X₂), g • x ∈ U₂ ↔ x ∈ U₂}
    (hmem : ∀ x₁ x₂, f.1 (x₁, x₂) ∈ U ↔ x₁ ∈ U₁ ∧ x₂ ∈ U₂) :
    μ.IsProduct (indicatorClass τ₁ U₁ hU₁ hG₁) (indicatorClass τ₂ U₂ hU₂ hG₂)
      (indicatorClass σ U hU hG) := by
  have h₀ : σ.augmentation (indicatorClass σ U hU hG) = 0 :=
    augmentation_idempotentOfSection _ _ _ _
  refine ⟨hf, augmentation_idempotentOfSection _ _ _ _, augmentation_idempotentOfSection _ _ _ _,
    h₀, (equivariantK0.map_of _ _ _).trans (Eq.trans ?_ (equivariantK0.cross_of _ _ _).symm)⟩
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i j k l => Subtype.ext ?_) rfl
    (MonoidHom.ext fun g => ?_)
  · change (μ.targetMap ((indicatorSection σ U hU : σ.sectionAlgebra) :
        Unitization ℂ σ.sectionAlgebra)).1 =
      (μ.commutingMaps.left ((indicatorSection τ₁ U₁ hU₁ : τ₁.sectionAlgebra) :
          Unitization ℂ τ₁.sectionAlgebra) *
        μ.commutingMaps.right ((indicatorSection τ₂ U₂ hU₂ : τ₂.sectionAlgebra) :
          Unitization ℂ τ₂.sectionAlgebra)).1
    simp [Pairing.targetMap, Pairing.commutingMaps, Unitization.lift_apply, Pairing.ofTarget,
      Pairing.ofLeft, Pairing.ofRight, Prod.ext_iff]
    refine funext fun p => funext fun q => ?_
    change U.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (σ.proj (μ.frame p q)) =
      μ.left (U₁.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (τ₁.proj p)) * μ.right (U₂.indicator (fun _ => (1 : ℂ →L[ℂ] ℂ)) (τ₂.proj q))
    rw [μ.proj_frame]
    by_cases h : f.1 (τ₁.proj p, τ₂.proj q) ∈ U
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem _ _).1 h).1,
        Set.indicator_of_mem ((hmem _ _).1 h).2, map_one, map_one, one_mul]
    · rw [Set.indicator_of_notMem h]
      by_cases h₁ : τ₁.proj p ∈ U₁
      · rw [Set.indicator_of_notMem fun h₂ => h ((hmem _ _).2 ⟨h₁, h₂⟩), map_zero, mul_zero]
      · rw [Set.indicator_of_notMem h₁, map_zero, zero_mul]
  · ext i j
    simp [CommutingMaps.prod, CommutingMaps.prodRep, idempotentOfSection]
    rfl

end QuantisationTheory.SurfaceCorrespondence

end
