/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.HQFT.GluingBordism
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Gluings with given collars

The manifolds of two coloured cobordisms are glued so that given collars of the surface between them
fit together smoothly.

## Main definitions

* `Supplements.GraphHQFT.half`: the two coloured graphs that are glued.
* `Supplements.GraphHQFT.bicollar`: two collars of a surface as one map.

## Main results

* `Supplements.GraphHQFT.exists_bicollar`: the gluing.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT Manifold
open FurtherTheory.GraphHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

/-- Two collars of the surface `N` as one map of its product with the line, where the collar
`b false` is on the side of the negative numbers. -/
def bicollar {N Z : Type*} (b : Bool → EuclideanHalfSpace 1 × N → Z) (p : ℝ × N) : Z :=
  b (0 < p.1) (halfLineMk |p.1|, p.2)

/-- The collar `b i` is a half of the two-sided collar. -/
theorem bicollar_apply {N Z : Type*} {b : Bool → EuclideanHalfSpace 1 × N → Z}
    (hb : ∀ y, b false (halfLineMk 0, y) = b true (halfLineMk 0, y)) (i : Bool) {t : ℝ}
    (ht : 0 ≤ cond i t (-t)) (y : N) : bicollar b (t, y) = b i (halfLineMk (cond i t (-t)), y) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · cases i
    · simp [bicollar, h.not_gt, abs_of_neg h]
    · exact (ht.not_gt h).elim
  · cases i <;> simp [bicollar, hb]
  · cases i
    · exact (ht.not_gt (neg_lt_zero.2 h)).elim
    · simp [bicollar, h, abs_of_pos h]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} (P : ColouredCobordism L M) (R : ColouredCobordism M N)

/-- The two coloured graphs that are glued. -/
def half : Bool → ColouredXGraph S φ
  | false => P.toColouredXGraph
  | true => R.toColouredXGraph

/-- The ends along which they are glued. -/
def sideEnd : ∀ b, M.EndIso (half P R b) !b
  | false => P.target
  | true => R.source

variable {P R} {W : XCobordism.{0} PUnit.{1} PUnit.unit 2}
  (g : XCobordism.Gluing P.bare R.bare W (seam P R))

/-- The inclusions of both manifolds into the glued one. -/
def sideMap : ∀ b, (half P R b).space.W → W.W
  | false => g.j₀
  | true => g.j₁

theorem isClosedEmbedding_sideMap (b) : IsClosedEmbedding (sideMap g b) := by
  cases b
  exacts [g.isClosedEmbedding₀, g.isClosedEmbedding₁]

theorem sideMap_toFun (b) (m : M.M) :
    sideMap g b ((sideEnd P R b).toFun m) = g.j₀ (P.target.toFun m) := by
  cases b
  exacts [rfl, (glue_target g m).symm]

/-- The two manifolds meet in the surface along which they are glued. -/
theorem exists_sideEnd_eq {b} {w : (half P R b).space.W} {w' : (half P R !b).space.W}
    (h : sideMap g b w = sideMap g (!b) w') :
    ∃ m, (sideEnd P R b).toFun m = w ∧ (sideEnd P R !b).toFun m = w' := by
  cases b
  exacts [exists_target_eq g h, (exists_target_eq g h.symm).imp fun _ => And.symm]

/-- Off the surface between them the inclusions are local diffeomorphisms that preserve the
orientation. -/
theorem isLocalDiffeomorphAt_sideMap {b} {w : (half P R b).space.W}
    (hw : w ∉ range (sideEnd P R b).toFun) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (sideMap g b) w ∧
      (half P R b).space.orientation.toOrientation.PreservesAt W.orientation.toOrientation
        (sideMap g b) w := by
  rw [ColouredSurface.EndIso.range_toFun] at hw
  cases b
  exacts [isLocalDiffeomorphAt_gluing₀ g hw, isLocalDiffeomorphAt_gluing₁ g hw]

/-- A gluing is changed by diffeomorphisms of both manifolds that fix their boundary. -/
def changeGluing (Φ : ∀ b, (half P R b).space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (half P R b).space.W)
    (ho : ∀ b, (half P R b).space.orientation.IsPreserving (half P R b).space.orientation (Φ b))
    (hb : ∀ b, ∀ w ∈ (𝓡∂ (2 + 1)).boundary (half P R b).space.W, Φ b w = w) :
    XCobordism.Gluing P.bare R.bare W (seam P R) :=
  have h₀ : ∀ m, Φ false (P.space.incl₀ m) = P.space.incl₀ m := fun m =>
    hb false _ (P.space.range_union.subset (.inl ⟨m, rfl⟩))
  have h₁ : ∀ m, Φ true (R.space.incl₁ m) = R.space.incl₁ m := fun m =>
    hb true _ (R.space.range_union.subset (.inr ⟨m, rfl⟩))
  have h₂ : ∀ m, Φ false (P.space.incl₁ m) = P.space.incl₁ m := fun m =>
    hb false _ (P.space.range_union.subset (.inr ⟨m, rfl⟩))
  have h₃ : ∀ m, Φ true (R.space.incl₀ m) = R.space.incl₀ m := fun m =>
    hb true _ (R.space.range_union.subset (.inl ⟨m, rfl⟩))
  have hr : range (g.j₀ ∘ Φ false) = range g.j₀ := (Φ false).surjective.range_comp g.j₀
  have hr' : range (g.j₁ ∘ Φ true) = range g.j₁ := (Φ true).surjective.range_comp g.j₁
  { g with
    j₀ := g.j₀ ∘ Φ false
    j₁ := g.j₁ ∘ Φ true
    isClosedEmbedding₀ := g.isClosedEmbedding₀.comp (Φ false).toHomeomorph.isClosedEmbedding
    isClosedEmbedding₁ := g.isClosedEmbedding₁.comp (Φ true).toHomeomorph.isClosedEmbedding
    contMDiff₀ := g.contMDiff₀.comp (Φ false).contMDiff
    contMDiff₁ := g.contMDiff₁.comp (Φ true).contMDiff
    isPreserving₀ := g.isPreserving₀.comp (ho false) (g.contMDiff₀.mdifferentiable (by simp))
      ((Φ false).mdifferentiable (by simp))
    isPreserving₁ := g.isPreserving₁.comp (ho true) (g.contMDiff₁.mdifferentiable (by simp))
      ((Φ true).mdifferentiable (by simp))
    glue := fun m => (congrArg g.j₀ (h₂ m)).trans ((g.glue m).trans (congrArg g.j₁ (h₃ _)).symm)
    range_inter := (congrArg₂ (· ∩ ·) hr hr').trans (g.range_inter.trans
      (congrArg range (funext fun m => (congrArg g.j₀ (h₂ m)).symm)))
    range_union := (congrArg₂ (· ∪ ·) hr hr').trans g.range_union
    incl₀_comp := fun m => (congrArg g.j₀ (h₀ m)).trans (g.incl₀_comp m)
    incl₁_comp := fun m => (congrArg g.j₁ (h₁ m)).trans (g.incl₁_comp m)
    charMap₀ := fun _ => rfl
    charMap₁ := fun _ => rfl }

/-- Two collars of the surface between both manifolds fit together. -/
theorem bicollar_sideMap {c : ∀ b, EuclideanHalfSpace 1 × M.M → (half P R b).space.W}
    (h₀ : ∀ b m, c b (halfLineMk 0, m) = (sideEnd P R b).toFun m) (b : Bool) {t : ℝ}
    (ht : 0 ≤ cond b t (-t)) (m : M.M) : bicollar (fun b => sideMap g b ∘ c b) (t, m) =
      sideMap g b (c b (halfLineMk (cond b t (-t)), m)) :=
  bicollar_apply (fun y => (congrArg (sideMap g false) (h₀ false y)).trans
    ((sideMap_toFun g false y).trans
      ((congrArg (sideMap g true) (h₀ true y)).trans (sideMap_toFun g true y)).symm)) b ht m

/-- Off the middle the two-sided collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_bicollar {c : ∀ b, EuclideanHalfSpace 1 × M.M → (half P R b).space.W}
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (c b))
    (hi : ∀ b, Injective (c b)) (h₀ : ∀ b m, c b (halfLineMk 0, m) = (sideEnd P R b).toFun m)
    {p : ℝ × M.M} (hp : p.1 ≠ 0) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (bicollar fun b => sideMap g b ∘ c b) p := by
  have key : ∀ b (q : EuclideanHalfSpace 1 × M.M), 0 < halfLineCoord q.1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (sideMap g b ∘ c b) q := by
    intro b q hq
    refine IsLocalDiffeomorphAt.comp _ _ (hc b q) (isLocalDiffeomorphAt_sideMap g ?_).1
    rintro ⟨m, hm⟩
    have h := congrArg (fun q : EuclideanHalfSpace 1 × M.M => halfLineCoord q.1)
      (hi b ((h₀ b m).trans hm))
    rw [halfLineCoord_mk_of_nonneg le_rfl] at h
    exact hq.ne h
  rcases hp.lt_or_gt with h | h
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_prod_halfLineMk_sub (J := 𝓡 2) (a := 0) h) (key false _ ?_)) ?_
    · rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
    · filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds h] with q hq
      rw [Function.comp_apply, zero_sub]
      exact (bicollar_sideMap g h₀ false (neg_nonneg.2 (le_of_lt hq)) q.2).symm
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 2) (a := 0) (by simpa using h))
        (key true _ ?_)) ?_
    · rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
    · filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds h] with q hq
      rw [Function.comp_apply, zero_add]
      exact (bicollar_sideMap g h₀ true (le_of_lt hq) q.2).symm

variable (P R) in
/-- **Two coloured cobordisms are glued along given collars** of the surface between them, which fit
together smoothly. -/
theorem exists_bicollar {c : ∀ b, EuclideanHalfSpace 1 × M.M → (half P R b).space.W}
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (c b))
    (hi : ∀ b, Injective (c b)) (h₀ : ∀ b m, c b (halfLineMk 0, m) = (sideEnd P R b).toFun m) :
    ∃ (W : XCobordism.{0} PUnit.{1} PUnit.unit 2)
      (g : XCobordism.Gluing P.bare R.bare W (seam P R)), IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2))
        (𝓡∂ (2 + 1)) ∞ (bicollar fun b => sideMap g b ∘ c b) := by
  obtain ⟨W, ⟨g⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing P.bare R.bare (seam P R)
  obtain ⟨C₀, C₁, ⟨hC₀, iC₀, eC₀⟩, ⟨hC₁, iC₁, eC₁⟩, H⟩ := exists_fitting_collars g
  -- these collars, read on the surface `M`
  let e := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr P.target.toDiffeomorph
  let C : ∀ b, EuclideanHalfSpace 1 × M.M → (half P R b).space.W
    | false => C₀ ∘ e
    | true => C₁ ∘ e
  have hC : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (C b)
    | false => fun p => (e.isLocalDiffeomorph p).comp _ _ (hC₀ _)
    | true => fun p => (e.isLocalDiffeomorph p).comp _ _ (hC₁ _)
  have hCi : ∀ b, Injective (C b)
    | false => iC₀.comp e.injective
    | true => iC₁.comp e.injective
  have hC₀ : ∀ b m, C b (halfLineMk 0, m) = (sideEnd P R b).toFun m
    | false, m => eC₀ _
    | true, m => (eC₁ _).trans (congrArg (fun m => R.space.incl₀ (R.source.toDiffeomorph m))
        (P.target.toDiffeomorph.symm_apply_apply m))
  have hK : ∀ b, IsClosed (range (endIncl (half P R b).space b))
    | false => P.space.isClosedEmbedding₀.isClosed_range
    | true => R.space.isClosedEmbedding₁.isClosed_range
  have hd : ∀ b, Disjoint (range (endIncl (half P R b).space b)) (range (sideEnd P R b).toFun) :=
    fun b => by
      rw [ColouredSurface.EndIso.range_toFun]
      cases b
      exacts [P.space.disjoint_range, R.space.disjoint_range.symm]
  have hΦ : ∀ b, ∃ Φ : (half P R b).space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (half P R b).space.W,
      (half P R b).space.orientation.IsPreserving (half P R b).space.orientation Φ ∧
      (∀ w ∈ (𝓡∂ (2 + 1)).boundary (half P R b).space.W, Φ w = w) ∧
      ∃ ε > 0, ∀ p : EuclideanHalfSpace 1 × M.M, halfLineCoord p.1 < ε → Φ (c b p) = C b p :=
    fun b => by
      obtain ⟨Φ, hΦ, ⟨ε, hε, h⟩, hK'⟩ := exists_diffeomorph_straightening_collar (hc b) (hi b)
        (hC b) (hCi b) (fun m => (h₀ b m).trans (hC₀ b m).symm)
        (Manifold.Orientation.preserves_comap (half P R b).space.orientation.toOrientation (C b)
          ((hC b).contMDiff.of_le (by simp)) fun p => ((hC b p).mfderivToContinuousLinearEquiv
            (by simp)).bijective) (K := range (endIncl (half P R b).space b)) (hK b)
              fun m hm => disjoint_left.1 (hd b) hm ⟨_, (hC₀ b m).symm⟩
      refine ⟨Φ, (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 hΦ, fun w hw => ?_,
        ε, hε, h⟩
      have hw : w ∈ range (endIncl (half P R b).space b) ∨ w ∈ range (sideEnd P R b).toFun := by
        rw [ColouredSurface.EndIso.range_toFun]
        cases b
        exacts [P.space.range_union.superset hw, (R.space.range_union.superset hw).symm]
      rcases hw with hw | ⟨m, rfl⟩
      · exact (hK' w hw).self_of_nhds
      · rw [← h₀, h _ (by rwa [halfLineCoord_mk_of_nonneg le_rfl]), h₀, hC₀]
  choose Φ ho hb ε hε h using hΦ
  refine ⟨W, changeGluing g Φ ho hb, fun p => ?_⟩
  by_cases hp : p.1 = 0
  · obtain ⟨_, m⟩ := p
    obtain rfl := hp
    let e' := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr P.target.toDiffeomorph
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((e'.isLocalDiffeomorph (0, m)).comp _ _
      (H (P.target.toDiffeomorph m))) ?_
    have h₁ : ∀ᶠ q : ℝ × M.M in 𝓝 (0, m), ∀ b, |q.1| < ε b := eventually_all.2 fun b =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show |(0 : ℝ)| < ε b by simpa using hε b)
    filter_upwards [h₁] with q hq
    have h₂ : ∀ b t, |t| < ε b → 0 ≤ t → Φ b (c b (halfLineMk t, q.2)) = C b (halfLineMk t, q.2) :=
      fun b t ht ht₀ => h b _ (by rwa [halfLineCoord_mk_of_nonneg ht₀, ← abs_of_nonneg ht₀])
    show (if q.1 ≤ 0 then g.j₀ (C₀ (halfLineMk (-q.1), P.target.toDiffeomorph q.2))
      else g.j₁ (C₁ (halfLineMk q.1, P.target.toDiffeomorph q.2))) = _
    by_cases h₃ : q.1 ≤ 0
    · rw [if_pos h₃]
      exact (congrArg g.j₀ (h₂ false (-q.1) (by simpa using hq false) (neg_nonneg.2 h₃)).symm).trans
        (bicollar_sideMap (changeGluing g Φ ho hb) h₀ false (neg_nonneg.2 h₃) q.2).symm
    · rw [if_neg h₃]
      exact (congrArg g.j₁ (h₂ true q.1 (hq true) (not_le.1 h₃).le).symm).trans
        (bicollar_sideMap (changeGluing g Φ ho hb) h₀ true (not_le.1 h₃).le q.2).symm
  · exact isLocalDiffeomorphAt_bicollar _ hc hi h₀ hp

end Supplements.GraphHQFT
