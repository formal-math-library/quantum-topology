/-
Unions of manifolds along their boundary, compared with gluings of collared bordisms.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.Bordism.SigmaManifold
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Unions of `S`-manifolds and gluings of bordisms

An `S`-manifold with a collar of its boundary is a collared bordism from the empty manifold to
`S`. Under this dictionary a union `A ∪ B̄` along `S` is a gluing of bordisms, with the glued
manifold read over the Euclidean model or over the half-space. So unions exist, and unions of
equivalent pairs for any collars are diffeomorphic by an orientation-preserving diffeomorphism,
from the existence and uniqueness of gluings and the uniqueness of collars.

## Main results

* `BordismB.SigmaManifold.exists_isCollar`: the boundary of an `S`-manifold has a collar.
* `BordismB.SigmaManifold.exists_isUnionAlong`: every pair of collars gives a union.
* `BordismB.SigmaManifold.IsUnion.diffeomorphic_of_equiv`: unions are well defined on classes.
* `BordismB.SigmaManifold.IsUnion.symm_reverse`: `B ∪ Ā` is the reverse of `A ∪ B̄`.
-/

open scoped Manifold ContDiff Topology
open Function Set Manifold

noncomputable section

namespace BordismB

section Seam

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- A map which is, through a collar, one side of a two-sided collar is smooth with bijective
differential at the boundary point. -/
theorem contMDiffAt_bijective_mfderiv_of_seam {f : A → Y} {c : EuclideanHalfSpace 1 × N → A}
    {g : ℝ × N → Y} {σ : ℝ} (hσ : σ ≠ 0) {y : N}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, y))
    (hg : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞ g (0, y))
    (hf : ∀ q, f (c q) = g (σ * halfLineCoord q.1, q.2)) :
    ContMDiffAt (𝓡∂ (m + 1)) J ∞ f (c (halfLineMk 0, y)) ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) J f (c (halfLineMk 0, y))) := by
  set ν : EuclideanHalfSpace 1 × N → ℝ × N := fun q => (σ * halfLineCoord q.1, q.2) with hν
  set p : EuclideanHalfSpace 1 × N := (halfLineMk 0, y) with hp
  have h0 : ν p = ((0 : ℝ), y) := by
    simp [hν, hp, halfLineCoord_mk_of_nonneg le_rfl]
  have hνs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ ν :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd
  have hfc : f ∘ c = g ∘ ν := funext hf
  have hgν : ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) J ∞ (g ∘ ν) p := by
    refine ContMDiffAt.comp p ?_ hνs.contMDiffAt
    rw [h0]
    exact hg.contMDiffAt
  have hfs : ContMDiffAt (𝓡∂ (m + 1)) J ∞ f (c p) := by
    refine hc.contMDiffAt_of_comp ?_
    rw [hfc]
    exact hgν
  refine ⟨hfs, ?_⟩
  set L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin m) :=
    ((σ • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))) with hL
  have hLd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ν p L := by
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
        (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) p
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))) :=
      HasMFDerivAt.comp p (hasMFDerivAt_halfLineCoord p.1) (hasMFDerivAt_fst p)
    exact (h1.const_smul σ).prodMk (hasMFDerivAt_snd p)
  have hLb : Bijective L := by
    refine ⟨fun u v huv => ?_, fun w => ⟨(EuclideanSpace.single 0 (σ⁻¹ * w.1), w.2), ?_⟩⟩
    · have h1 : σ * u.1 0 = σ * v.1 0 := congrArg Prod.fst huv
      refine Prod.ext ?_ (congrArg Prod.snd huv :)
      ext k
      rw [Subsingleton.elim k 0]
      exact mul_left_cancel₀ hσ h1
    · simp [hL, hσ]
  have hgd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J g (ν p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) J g (ν p)) := by
    rw [h0]
    exact (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have hgb : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) J g (ν p)) := by
    rw [h0, ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hg (by simp)]
    exact ContinuousLinearEquiv.bijective _
  have hcomp : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) J (f ∘ c) p) := by
    rw [hfc, (hgd.comp p hLd).mfderiv]
    exact hgb.comp hLb
  rw [mfderiv_comp p (hfs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))] at hcomp
  have hcb : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hc (by simp)]
    exact ContinuousLinearEquiv.bijective _
  exact (Bijective.of_comp_iff _ hcb).1 hcomp

end Seam

namespace SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The boundary of an `S`-manifold has a collar. -/
theorem exists_isCollar (A : SigmaManifold S) : ∃ a, A.IsCollar a := by
  obtain ⟨a, ha, hinj, h0, -⟩ :=
    A.isBoundary_boundaryMap.exists_collar_reverses A.contMDiff_boundaryMap
  exact ⟨a, ha, hinj, h0⟩

variable {A B : SigmaManifold S} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier}

/-- The points of time `0` of a collar are the boundary. -/
theorem IsCollar.image_zero (ha : A.IsCollar a) :
    a '' {p | p.1.1 0 = 0} = range A.boundaryMap := by
  ext w
  rw [Manifold.mem_image_halfLine_zero_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, ((ha.2.2 y).symm.trans hy.symm)⟩,
    fun ⟨y, hy⟩ => ⟨y, (hy.symm.trans (ha.2.2 y).symm)⟩⟩

/-- The bordism from the empty manifold to `S` given by an `S`-manifold with a collar. -/
def toBordism (A : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (ha : A.IsCollar a) : BordismB (ClosedOrientedManifold.empty m) S where
  carrier := A.carrier
  orientation := A.orientation
  inCollar p := isEmptyElim p.2
  outCollar := a
  isLocalDiffeomorph_inCollar p := isEmptyElim p.2
  injective_inCollar p := isEmptyElim p.2
  preserves_inCollar p := isEmptyElim p.2
  isLocalDiffeomorph_outCollar := ha.1
  injective_outCollar := ha.2.1
  reverses_outCollar := A.isBoundary_boundaryMap.reverses_collar ha.1 ha.2.2
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  boundary_eq := by
    rw [ha.image_zero, A.isBoundary_boundaryMap.2.2.1,
      Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.empty_union]

/-- Equivalent `S`-manifolds give equivalent bordisms, whatever the collars are. -/
theorem Equiv.toBordism_equiv {A' : SigmaManifold S}
    {a' : EuclideanHalfSpace 1 × S.carrier → A'.carrier} (h : A.Equiv A') (ha : A.IsCollar a)
    (ha' : A'.IsCollar a') : (A.toBordism a ha).Equiv (A'.toBordism a' ha') := by
  obtain ⟨f, hf, hb⟩ := h
  refine BordismB.equiv_of_boundary (W := A.toBordism a ha) (W' := A'.toBordism a' ha') f hf
    (fun x => isEmptyElim x) fun y => ?_
  change f (a (halfLineMk 0, y)) = a' (halfLineMk 0, y)
  rw [ha.2.2, ha'.2.2, hb]

/-- **Every pair of collars gives a union** of `A` and the reverse of `B` along `S`. -/
theorem exists_isUnionAlong (ha : A.IsCollar a) (hb : B.IsCollar b) :
    ∃ (X : ClosedOrientedManifold (m + 1)) (i : A.carrier → X.carrier)
      (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j := by
  set W₁ := A.toBordism a ha with hW₁
  set W₂ := (B.toBordism b hb).reverse with hW₂
  set G := BordismB.glue W₁ W₂ with hG
  obtain ⟨j₁, j₂, hgl⟩ : ∃ j₁ j₂, IsGluing W₁ W₂ G j₁ j₂ :=
    ⟨_, _, BordismB.isGluing_glue W₁ W₂⟩
  let e := Manifold.OverEuclidean.diffeomorph (m + 1) G.carrier (∞ : WithTop ℕ∞)
  let X : ClosedOrientedManifold (m + 1) :=
    { carrier := Manifold.OverEuclidean (m + 1) G.carrier
      orientation := Manifold.OverEuclidean.orientation (m + 1) G.orientation }
  have he : G.orientation.Preserves X.orientation e :=
    Manifold.ModelChange.preserves_equiv _ _ _
  set i : A.carrier → X.carrier := fun w => e (j₁ w) with hi
  set j : B.carrier → X.carrier := fun w => e (j₂ w) with hj
  set g : ℝ × S.carrier → X.carrier := fun q => e (bicollar W₁ W₂ j₁ j₂ q) with hg
  have hgloc : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ g (0, p) :=
    fun p => IsLocalDiffeomorphAt.comp (𝓡 (m + 1)) X.carrier
      (hgl.isLocalDiffeomorphAt_bicollar p) (e.isLocalDiffeomorph _)
  have hmeet : ∀ x y, i x = j y ↔ ∃ p, x = A.boundaryMap p ∧ y = B.boundaryMap p := by
    intro x y
    refine e.injective.eq_iff.trans ((hgl.eq_iff x y).trans (exists_congr fun p => ?_))
    rw [← ha.2.2 p, ← hb.2.2 p]
    exact Iff.rfl
  have hia : ∀ q, i (a q) = g (-1 * halfLineCoord q.1, q.2) := by
    intro q
    have h0 : -1 * halfLineCoord q.1 ≤ 0 := by have := halfLineCoord_nonneg q.1; linarith
    simp only [hi, hg, bicollar]
    rw [if_pos h0, neg_mul, one_mul, neg_neg, halfLineMk_coord]
    rfl
  have hjb : ∀ q, j (b q) = g (1 * halfLineCoord q.1, q.2) := by
    intro q
    rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
    · have hq : q = (halfLineMk 0, q.2) := by
        rw [h0, halfLineMk_coord]
      simp only [hj, hg, bicollar, one_mul, ← h0, le_refl, if_true, neg_zero]
      rw [hq]
      exact (congrArg e ((hgl.eq_iff _ _).2 ⟨q.2, rfl, rfl⟩)).symm
    · simp only [hj, hg, bicollar, one_mul, not_le.2 h0, if_false, halfLineMk_coord]
      rfl
  have hA : ∀ x, (ContMDiffAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i x ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) i x)) ∧
      (x ∉ range A.boundaryMap → A.orientation.PreservesAt X.orientation i x) := by
    intro x
    by_cases hx : x ∈ range A.boundaryMap
    · obtain ⟨p, rfl⟩ := hx
      refine ⟨?_, fun h => absurd (mem_range_self p) h⟩
      rw [← ha.2.2 p]
      exact contMDiffAt_bijective_mfderiv_of_seam (neg_ne_zero.2 one_ne_zero) (ha.1 _)
        (hgloc p) hia
    · have hx' : x ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := ha.image_zero.symm ▸ hx
      have hl : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i x :=
        IsLocalDiffeomorphAt.comp (𝓡 (m + 1)) X.carrier
          (hgl.isLocalDiffeomorphAt_left x hx') (e.isLocalDiffeomorph _)
      exact ⟨⟨hl.contMDiffAt, (hl.mfderivToContinuousLinearEquiv (by simp)).bijective⟩,
        fun _ => Orientation.PreservesAt.comp (he _) (hgl.preservesAt_left x hx')
          (e.mdifferentiable (by simp) _)
          ((hgl.isLocalDiffeomorphAt_left x hx').mdifferentiableAt (by simp))⟩
  have hB : ∀ x, (ContMDiffAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j x ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) j x)) ∧
      (x ∉ range B.boundaryMap → B.orientation.PreservesAt (-X.orientation) j x) := by
    intro x
    by_cases hx : x ∈ range B.boundaryMap
    · obtain ⟨p, rfl⟩ := hx
      refine ⟨?_, fun h => absurd (mem_range_self p) h⟩
      rw [← hb.2.2 p]
      exact contMDiffAt_bijective_mfderiv_of_seam one_ne_zero (hb.1 _) (hgloc p) hjb
    · have hx' : x ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := hb.image_zero.symm ▸ hx
      have hl : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j x :=
        IsLocalDiffeomorphAt.comp (𝓡 (m + 1)) X.carrier
          (hgl.isLocalDiffeomorphAt_right x hx') (e.isLocalDiffeomorph _)
      refine ⟨⟨hl.contMDiffAt, (hl.mfderivToContinuousLinearEquiv (by simp)).bijective⟩,
        fun _ => ?_⟩
      have h : (-B.orientation).PreservesAt X.orientation j x :=
        Orientation.PreservesAt.comp (he _) (hgl.preservesAt_right x hx')
          (e.mdifferentiable (by simp) _)
          ((hgl.isLocalDiffeomorphAt_right x hx').mdifferentiableAt (by simp))
      rw [← Orientation.preservesAt_neg_neg_iff, Orientation.neg_neg]
      exact h
  have key : ∀ (C : SigmaManifold S) (c : EuclideanHalfSpace 1 × S.carrier → C.carrier)
      (f : C.carrier → X.carrier) (o : Manifold.Orientation (𝓡 (m + 1)) X.carrier),
      C.IsCollar c → (∀ x, (ContMDiffAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f x ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x)) ∧
      (x ∉ range C.boundaryMap → C.orientation.PreservesAt o f x)) →
      C.orientation.Preserves o f := by
    intro C c f o hc h x
    by_cases hx : x ∈ range C.boundaryMap
    · obtain ⟨p, rfl⟩ := hx
      have hcont : Continuous fun t : EuclideanHalfSpace 1 => c (t, p) :=
        hc.1.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
      refine Orientation.PreservesAt.of_isPreconnected (U := range fun t => c (t, p))
        (isPreconnected_range hcont) (fun y _ => (h y).1.1.of_le (by simp))
        (fun y _ => (h y).1.2) (x₀ := c (halfLineMk 1, p)) ⟨_, rfl⟩ ((h _).2 ?_)
        ⟨halfLineMk 0, hc.2.2 p⟩
      rintro ⟨p', hp'⟩
      rw [← hc.2.2 p'] at hp'
      have h01 : halfLineCoord (halfLineMk 0) = halfLineCoord (halfLineMk 1) :=
        congrArg halfLineCoord (congrArg Prod.fst (hc.2.1 hp'))
      rw [halfLineCoord_mk_of_nonneg le_rfl, halfLineCoord_mk_of_nonneg zero_le_one] at h01
      exact zero_ne_one h01
    · exact (h x).2 hx
  refine ⟨X, i, j, ha, hb, fun x => (hA x).1.1, fun x => (hB x).1.1,
    e.injective.comp hgl.injective_left, e.injective.comp hgl.injective_right, ?_, hmeet,
    key A a i X.orientation ha hA, key B b j (-X.orientation) hb hB, fun p => ?_⟩
  · change range (e ∘ j₁) ∪ range (e ∘ j₂) = univ
    rw [range_comp, range_comp, ← image_union, hgl.range_union, image_univ]
    exact e.surjective.range_eq
  · have hu : unionBicollar a b i j = g := by
      funext q
      simp only [unionBicollar, hg, bicollar, hi, hj]
      split_ifs <;> rfl
    rw [hu]
    exact hgloc p

/-- Two unions of equivalent pairs of `S`-manifolds, for any collars, are diffeomorphic by an
orientation-preserving diffeomorphism. -/
theorem IsUnion.diffeomorphic_of_equiv {A' B' : SigmaManifold S}
    {X X' : ClosedOrientedManifold (m + 1)} (hA : A.Equiv A') (hB : B.Equiv B')
    (h : A.IsUnion B X) (h' : A'.IsUnion B' X') :
    X.orientation.Diffeomorphic X'.orientation := by
  have key : ∀ (P Q : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → P.carrier)
      (b : EuclideanHalfSpace 1 × S.carrier → Q.carrier) (Y : ClosedOrientedManifold (m + 1))
      (i : P.carrier → Y.carrier) (j : Q.carrier → Y.carrier) (hP : P.IsCollar a)
      (hQ : Q.IsCollar b), P.IsUnionAlong Q a b Y i j →
      ∃ (j₁ : P.carrier → (BordismB.ofClosed (M := ClosedOrientedManifold.empty m)
          (N := ClosedOrientedManifold.empty m) (Manifold.OverHalfSpace (m + 1) Y.carrier)
          (Manifold.OverHalfSpace.orientation (m + 1) Y.orientation)).carrier) (j₂ : Q.carrier → _),
        IsGluing (P.toBordism a hP) (Q.toBordism b hQ).reverse
          (BordismB.ofClosed (M := ClosedOrientedManifold.empty m)
            (N := ClosedOrientedManifold.empty m) (Manifold.OverHalfSpace (m + 1) Y.carrier)
            (Manifold.OverHalfSpace.orientation (m + 1) Y.orientation)) j₁ j₂ := by
    intro P Q a b Y i j hP hQ ⟨_, _, hi, hj, hii, hji, hcov, heq, hio, hjo, hbi⟩
    let e := Manifold.OverHalfSpace.diffeomorph (m + 1) Y.carrier (∞ : WithTop ℕ∞)
    have he : Y.orientation.Preserves
        (Manifold.OverHalfSpace.orientation (m + 1) Y.orientation) e :=
      Manifold.ModelChange.preserves_equiv _ _ _
    have hint : ∀ (C : SigmaManifold S) (f : C.carrier → Y.carrier)
        (o : Manifold.Orientation (𝓡 (m + 1)) Y.carrier) (x : C.carrier),
        ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f → C.orientation.Preserves o f →
        x ∉ range C.boundaryMap →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f x := by
      intro C f o x hf ho hx
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
        (Filter.Eventually.of_forall fun y => hf y) ?_
      · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
        intro hb
        apply hx
        rw [C.isBoundary_boundaryMap.2.2.1]
        exact hb
      · obtain ⟨L, hL, -⟩ := ho x
        rw [show ⇑(mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x) = ⇑L from funext fun v => (hL v).symm]
        exact L.bijective
    have hl₁ : ∀ w, w ∉ (P.toBordism a hP).outCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i w := fun w hw =>
      hint P i _ w hi hio (hP.image_zero ▸ hw)
    have hl₂ : ∀ w, w ∉ (Q.toBordism b hQ).reverse.inCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j w := fun w hw =>
      hint Q j _ w hj hjo (hQ.image_zero ▸ hw)
    refine ⟨fun w => e (i w), fun w => e (j w), IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
    · exact e.continuous.comp hi.continuous
    · exact e.continuous.comp hj.continuous
    · exact e.injective.comp hii
    · exact e.injective.comp hji
    · change range (e ∘ i) ∪ range (e ∘ j) = univ
      rw [range_comp, range_comp, ← image_union, hcov, image_univ]
      exact e.surjective.range_eq
    · intro x y
      refine e.injective.eq_iff.trans ((heq x y).trans (exists_congr fun p => ?_))
      rw [← hP.2.2 p, ← hQ.2.2 p]
      exact Iff.rfl
    · exact fun w hw => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ (hl₁ w hw)
        (e.isLocalDiffeomorph _)
    · exact fun w hw => Orientation.PreservesAt.comp (he _) (hio w)
        (e.mdifferentiable (by simp) _) ((hl₁ w hw).mdifferentiableAt (by simp))
    · exact fun w hw => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ (hl₂ w hw)
        (e.isLocalDiffeomorph _)
    · intro w hw
      have h := Orientation.preservesAt_neg_neg_iff.2 (hjo w)
      rw [Orientation.neg_neg] at h
      exact Orientation.PreservesAt.comp (he _) h
        (e.mdifferentiable (by simp) _) ((hl₂ w hw).mdifferentiableAt (by simp))
    · intro p
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) _ (hbi p) (e.isLocalDiffeomorph _))
        (Filter.Eventually.of_forall fun q => ?_)
      simp only [bicollar]
      split_ifs <;> rfl
  obtain ⟨a, b, i, j, hu⟩ := h
  obtain ⟨a', b', i', j', hu'⟩ := h'
  obtain ⟨j₁, j₂, hgl⟩ := key A B a b X i j hu.1 hu.2.1 hu
  obtain ⟨j₁', j₂', hgl'⟩ := key A' B' a' b' X' i' j' hu'.1 hu'.2.1 hu'
  obtain ⟨ψ, hψ, -, -⟩ := hgl.equiv_of_equiv hgl' (hA.toBordism_equiv hu.1 hu'.1)
    (hB.toBordism_equiv hu.2.1 hu'.2.1).reverse
  let ψ' : Manifold.OverHalfSpace (m + 1) X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
    Manifold.OverHalfSpace (m + 1) X'.carrier := ψ
  have hψ' : (Manifold.OverHalfSpace.orientation (m + 1) X.orientation).Preserves
      (Manifold.OverHalfSpace.orientation (m + 1) X'.orientation) ψ' := hψ
  refine ⟨(Manifold.OverHalfSpace.diffeomorph (m + 1) X.carrier ∞).trans
    (ψ'.trans (Manifold.OverHalfSpace.diffeomorph (m + 1) X'.carrier ∞).symm), ?_⟩
  exact Orientation.Preserves.diffeomorph_trans (Manifold.ModelChange.preserves_equiv _ _ _)
    (hψ'.diffeomorph_trans (Manifold.ModelChange.preserves_equiv_symm _ _ _))

/-- If `X` is `A ∪ B̄`, then `X` with the opposite orientation is `B ∪ Ā`. -/
theorem IsUnion.symm_reverse {X : ClosedOrientedManifold (m + 1)} (h : A.IsUnion B X) :
    B.IsUnion A X.reverse := by
  obtain ⟨a, b, i, j, ha, hb, hi, hj, hii, hji, hcov, heq, hio, hjo, hbi⟩ := h
  refine ⟨b, a, j, i, hb, ha, hj, hi, hji, hii, (union_comm _ _).trans hcov, fun y x => ?_, hjo,
    ?_, fun p => ?_⟩
  · exact eq_comm.trans ((heq x y).trans (exists_congr fun _ => and_comm))
  · intro w
    change A.orientation.PreservesAt (- -X.orientation) i w
    rw [Orientation.neg_neg]
    exact hio w
  · let ν : (ℝ × S.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × S.carrier) :=
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 m) S.carrier ∞)
    have hν : ∀ q, ν q = (-q.1, q.2) := fun q => rfl
    have hu : unionBicollar b a j i = unionBicollar a b i j ∘ ν := by
      funext q
      rw [comp_apply, hν]
      obtain ⟨s, y⟩ := q
      simp only [unionBicollar]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · simp [hs.le, not_le.2 (neg_pos.2 hs)]
      · simp only [le_refl, if_true, neg_zero]
        exact ((heq _ _).2 ⟨y, ha.2.2 y, hb.2.2 y⟩).symm
      · simp [not_le.2 hs, hs.le]
    have hl := hbi p
    have h0 : ν (0, p) = ((0 : ℝ), p) := by simp [hν]
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 (m + 1)) X.carrier (ν.isLocalDiffeomorph (0, p)) ?_)
      (Filter.Eventually.of_forall fun q => (congrFun hu q).symm)
    rw [h0]
    exact hl

end SigmaManifold

end BordismB
