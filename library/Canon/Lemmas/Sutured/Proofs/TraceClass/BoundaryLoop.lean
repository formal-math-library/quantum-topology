/-
The oriented boundary curves of a surface in a 3-manifold.
-/
import Canon.Lemmas.Links3.BingWhitehead.Nest
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.FurtherNotions.SurfaceBoundaryLoops
import Canon.Lemmas.Sutured.Proofs.TraceClass.PositivePlane
import Canon.Lemmas.Topology.CircleMaps
import Canon.Manifold.Orientation.Pullback

/-!
# Boundary loops

A surface in an oriented 3-manifold is given with a product neighbourhood, whose second coordinate
increases along the positive normal.  So the surface and its boundary are oriented, and every
component of the boundary is the range of a loop that runs in the direction of the boundary.

## Main definitions

* `Sutured.IsBoundaryLoop o c b`: the loop `b` runs once round a component of the boundary of the
  surface, in the direction of the boundary.
* `Sutured.IsBoundaryCurve o c l`: the closed curve `l` is the image of such a loop.

## Main results

* `Sutured.exists_isBoundaryLoop`: every component of the boundary is the range of such a loop.
* `Sutured.IsBoundaryLoop.positive_band`: the direction is the right one all along the product
  neighbourhood.
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The loop `b` runs once round a component of the boundary of the surface `S`, in the direction of
the boundary of `S`.  Here `S` lies in the oriented 3-manifold `M` by `x ↦ c (x, 0)` and is oriented
by its normal, the velocity of `t ↦ c (x, t)`.  So an outward vector, the velocity of the loop and
the normal are a positive basis. -/
structure IsBoundaryLoop [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (c : S × ℝ → M) (b : Circle → S) : Prop where
  /-- The loop is smooth. -/
  contMDiff : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ b
  /-- It runs once. -/
  injective : Injective b
  /-- It runs in the boundary. -/
  mem_boundary : ∀ z, b z ∈ (𝓡∂ 2).boundary S
  /-- It runs in the direction of the boundary. -/
  positive : ∀ (z : Circle) ν, Manifold.IsOutwardPointing (𝓡∂ 3) (c (b z, 0)) ν →
    IsPositiveFrame o (c (b z, 0))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (b (z * Circle.exp s), 0)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (b z, t)) 0 (1 : ℝ)]

/-- The closed curve `l` in the subset `A` of `M` is a component of the boundary of the surface `S`
with its orientation as a boundary (`IsBoundaryLoop`). -/
def IsBoundaryCurve [IsManifold (𝓡∂ 3) ∞ M] (o : Manifold.Orientation (𝓡∂ 3) M) (c : S × ℝ → M)
    {A : Set M} (l : C(Circle, A)) : Prop :=
  ∃ b, IsBoundaryLoop o c b ∧ ∀ z, (l z : M) = c (b z, 0)

namespace TraceClass

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- A simple closed curve in another one is all of it. -/
theorem range_eq_of_subset {X : Type*} [TopologicalSpace X] [T2Space X] {f g : Circle → X}
    (hf : Continuous f) (hfi : Injective f) (hg : Continuous g) (hgi : Injective g)
    (h : range f ⊆ range g) : range f = range g := by
  let e := (hg.isClosedEmbedding hgi).isEmbedding.toHomeomorph
  let φ : Circle → Circle := fun z => e.symm ⟨f z, h (mem_range_self z)⟩
  have hφ : ∀ z, g (φ z) = f z := fun z => congrArg Subtype.val (e.apply_symm_apply _)
  have hs : Surjective φ := Circle.surjective_of_continuous_of_injective
    (e.symm.continuous.comp (hf.subtype_mk _)) fun z w hzw => hfi (by rw [← hφ, ← hφ, hzw])
  rw [← hs.range_comp g]
  exact congrArg range (funext fun z => (hφ z).symm)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem ne_zero_of_isPositiveFrame [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {p : M} {ν x y : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![ν, x, y]) : x ≠ 0 := by
  obtain ⟨b, hb, -⟩ := h
  have h1 := hb (Fin.cast finrank_euclideanSpace_fin.symm 1)
  have h2 := b.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1)
  rw [h1] at h2
  exact h2

theorem not_isPositiveFrame_neg {p : M} {ν x y : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![ν, x, y]) : ¬ IsPositiveFrame o p ![ν, -x, y] := fun h' => by
  rw [isPositiveFrame_iff_det] at h h'
  have e : frameDet ![ν, -x, y] = -frameDet ![ν, x, y] := by
    have key : ∀ u v w : E3, spaceDet ![u, -v, w] = -spaceDet ![u, v, w] := fun u v w => by
      simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
      ring
    exact key ν x y
  rw [e] at h'
  linarith

section Band

variable [IsManifold (𝓡∂ 2) ∞ S] {c : S × ℝ → M}
  (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c)
  (hci : ∀ p, Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p))

include hc in
omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The band over a curve is smooth. -/
theorem contMDiff_band {β : ℝ → S} (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ fun u : ℝ × ℝ => c (β u.1, u.2) :=
  hc.comp ((hβ.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)

include hc in
omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The derivative of the band over a curve. -/
theorem mfderiv_band {β : ℝ → S} (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β) (u v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (β u.1, u.2)) u v : E3) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c (β u.1, u.2)
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β u.1 v.1, v.2) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h1 := ((hβ u.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
    (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).hasMFDerivAt
  have h2 := h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).hasMFDerivAt
  have h3 := ((hc (β u.1, u.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u h2
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (β u.1, u.2)) u = _ := h3.mfderiv
  rw [h4]
  rfl

include hc hci in
omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The band over an immersed curve is immersed. -/
theorem injective_mfderiv_band {β : ℝ → S} (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β)
    (hβ0 : ∀ θ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β θ ≠ 0) (u : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (β u.1, u.2)) u) := by
  have hinj := Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ)
    (W := EuclideanSpace ℝ (Fin 2)) (by simp) (hβ0 u.1)
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) h
  have h' := hci _ (((mfderiv_band hc hβ u v).symm.trans h).trans (mfderiv_band hc hβ u w))
  have hsnd := congrArg Prod.snd h'
  exact Prod.ext (hinj (congrArg Prod.fst h')) hsnd

variable [CompactSpace M] [T2Space M]
  (hcb : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, c (x, t) ∈ (𝓡∂ 3).boundary M)

include hc hci hcb in
omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The band over a boundary loop makes positive frames everywhere. -/
theorem _root_.Sutured.IsBoundaryLoop.positive_band {b : Circle → S} (hb : IsBoundaryLoop o c b)
    (u : ℝ × ℝ) (ν : TangentSpace (𝓡∂ 3) (c (b (Circle.exp u.1), u.2)))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 3) (c (b (Circle.exp u.1), u.2)) ν) :
    IsPositiveFrame o (c (b (Circle.exp u.1), u.2))
      ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) u
          ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) u
          ((0, 1) : ℝ × ℝ)] := by
  have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (b ∘ Circle.exp) := hb.contMDiff.comp contMDiff_circleExp
  have hs := contMDiff_band hc hβ
  have hline : ∀ θ : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun s : ℝ => c (b (Circle.exp θ * Circle.exp s), 0)) 0 (1 : ℝ) : E3) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) (θ, 0)
          ((1, 0) : ℝ × ℝ) := fun θ =>
    mfderiv_line ((hs (θ, 0)).mdifferentiableAt (by simp)) fun t => by simp [Circle.exp_add]
  have hfib : ∀ θ : ℝ, (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (b (Circle.exp θ), t)) 0 (1 : ℝ) :
      E3) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) (θ, 0)
          ((0, 1) : ℝ × ℝ) := fun θ =>
    mfderiv_line ((hs (θ, 0)).mdifferentiableAt (by simp)) fun t => by simp
  have hbd : ∀ u : ℝ × ℝ, c (b (Circle.exp u.1), u.2) ∈ (𝓡∂ 3).boundary M := fun u =>
    hcb _ (hb.mem_boundary _) _
  have hpos : ∀ θ (ν : TangentSpace (𝓡∂ 3) (c (b (Circle.exp θ), 0))),
      Manifold.IsOutwardPointing (𝓡∂ 3) (c (b (Circle.exp θ), 0)) ν →
      IsPositiveFrame o (c (b (Circle.exp θ), 0))
        ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) (θ, 0)
          ((1, 0) : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3)
            (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) (θ, 0) ((0, 1) : ℝ × ℝ)] := fun θ ν hν =>
    (congrArg₂ (fun a e : E3 => IsPositiveFrame o (c (b (Circle.exp θ), 0)) ![(ν : E3), a, e])
      (hline θ) (hfib θ)).mp (hb.positive (Circle.exp θ) ν hν)
  have hβ0 : ∀ θ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (b ∘ Circle.exp) θ ≠ 0 := fun θ h0 => by
    obtain ⟨ν', hν'⟩ := Manifold.exists_isOutwardPointing (hbd (θ, 0))
    refine ne_zero_of_isPositiveFrame (hpos θ ν' hν') ((mfderiv_band hc hβ (θ, 0) (1, 0)).trans ?_)
    rw [h0]
    exact map_zero _
  rcases forall_isPositiveFrame_or_reversed o hs hbd (injective_mfderiv_band hc hci hβ hβ0)
    with h | h
  · exact h u ν hν
  · obtain ⟨ν', hν'⟩ := Manifold.exists_isOutwardPointing (hbd (0, 0))
    have h1 := h (0, 0) ν' hν'
    have e : ∀ D : ℝ × ℝ →L[ℝ] E3, D (-1, 0) = -D (1, 0) := fun D => by
      rw [← map_neg]
      simp
    exact absurd ((congrArg (fun a : E3 => IsPositiveFrame o (c (b (Circle.exp 0), 0)) ![(ν' : E3),
      a, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (b (Circle.exp u.1), u.2)) (0, 0)
        ((0, 1) : ℝ × ℝ)]) (e _)).mp h1) (not_isPositiveFrame_neg (hpos 0 ν' hν'))

omit [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace M] [T2Space M] in
include hc in
/-- A closed curve of the boundary, run in the right direction, is a boundary loop. -/
theorem isBoundaryLoop_circleDescent {β : ℝ → S} (hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β)
    (hper : Periodic β (2 * π)) (hinj : ∀ s t, β s = β t → ∃ k : ℤ, s - t = k * (2 * π))
    (hb : ∀ θ, β θ ∈ (𝓡∂ 2).boundary S) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ (u : ℝ × ℝ) ν, Manifold.IsOutwardPointing (𝓡∂ 3) (c (β u.1, u.2)) ν →
      IsPositiveFrame o (c (β u.1, u.2))
        ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (β u.1, u.2)) u ((ε, 0) : ℝ × ℝ),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (fun u : ℝ × ℝ => c (β u.1, u.2)) u ((0, 1) : ℝ × ℝ)]) :
    IsBoundaryLoop o c (Manifold.circleDescent fun θ => β (ε * θ)) ∧
      range (Manifold.circleDescent fun θ => β (ε * θ)) = range β := by
  have hs := contMDiff_band hc hβ
  have hper' : Periodic (fun θ => β (ε * θ)) (2 * π) := fun θ => by
    rcases hε with rfl | rfl
    · simpa using hper θ
    · simpa [neg_add, sub_eq_add_neg] using (hper (-(θ + 2 * π))).symm
  have hd := Manifold.circleDescent_exp hper'
  refine ⟨⟨Manifold.contMDiff_circleDescent (hβ.comp (contDiff_const.mul contDiff_id).contMDiff)
    hper', Manifold.injective_circleDescent fun s t hst => ?_, fun z => hb _, fun z ν hν => ?_⟩,
    (Manifold.range_circleDescent hper').trans (Surjective.range_comp (fun θ => ⟨ε * θ, ?_⟩) β)⟩
  · obtain ⟨k, hk⟩ := hinj _ _ hst
    rcases hε with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have hp : c (Manifold.circleDescent (fun θ => β (ε * θ)) (Circle.exp θ), 0) =
      c (β (ε * θ), 0) := by rw [hd]
    have h1 := h (ε * θ, 0) (ν : E3) ((congrArg (fun q => Manifold.IsOutwardPointing (𝓡∂ 3) q
      (show TangentSpace (𝓡∂ 3) q from (ν : E3))) hp).mp hν)
    have h2 := mfderiv_line ((hs (ε * θ, 0)).mdifferentiableAt (by simp)) (v := (ε, 0)) (s := 0)
      (L := fun s : ℝ => c (Manifold.circleDescent (fun θ => β (ε * θ))
        (Circle.exp θ * Circle.exp s), 0)) fun t => by
        rw [zero_add, ← Circle.exp_add, hd]
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
        rw [mul_add, mul_comm t]
    have h3 := mfderiv_line ((hs (ε * θ, 0)).mdifferentiableAt (by simp)) (v := (0, 1)) (s := 0)
      (L := fun t : ℝ => c (Manifold.circleDescent (fun θ => β (ε * θ)) (Circle.exp θ), t))
      fun t => by rw [hd]; simp
    rw [← h2, ← h3] at h1
    exact (congrArg (fun q => IsPositiveFrame o q (show Fin 3 → TangentSpace (𝓡∂ 3) q from
      (![(ν : E3), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (Manifold.circleDescent
        (fun θ => β (ε * θ)) (Circle.exp θ * Circle.exp s), 0)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (Manifold.circleDescent (fun θ => β (ε * θ))
          (Circle.exp θ), t)) 0 (1 : ℝ)] : Fin 3 → E3))) hp).mpr h1
  · rcases hε with rfl | rfl <;> simp

end Band

end TraceClass

open TraceClass

section Exists

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {c : S × ℝ → M}
  (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c)
  (hci : ∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p))
  (hcb : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, c (x, t) ∈ (𝓡∂ 3).boundary M)

include hc hci hcb

/-- **Every boundary curve is a boundary loop.**  The component of a boundary point of a compact
surface with a product neighbourhood is the range of a boundary loop. -/
theorem exists_isBoundaryLoop (o : Manifold.Orientation (𝓡∂ 3) M) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ b, IsBoundaryLoop o c b ∧ range b = connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.swap : ℝ × S → S × ℝ) := contMDiff_snd.prodMk contMDiff_fst
  have hb : ∀ q, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) (c ∘ Prod.swap) q) := fun q => by
    rw [mfderiv_comp q ((hc _).mdifferentiableAt (by simp)) ((hs q).mdifferentiableAt (by simp))]
    refine (hci _).comp ?_
    have hw : ∀ v, mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Prod.swap q v =
      (v.2, v.1) := fun v => mfderiv_prod_swap q v
    refine ⟨fun v v' h => ?_, fun v => ⟨(v.2, v.1), hw _⟩⟩
    have h' := (hw v).symm.trans (h.trans (hw v'))
    exact Prod.ext (congrArg Prod.snd h' :) (congrArg Prod.fst h' :)
  obtain ⟨R, -⟩ := Manifold.Orientation.exists_eq_prod_right
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) (Module.finBasis ℝ ℝ).orientation) (0 : ℝ)
    (o.comap _ ((hc.comp hs).of_le (by simp)) hb)
  obtain ⟨n, β, hβ, hper, hrange, hinj, hv⟩ := FurtherNotions.LasagnaBalls.exists_boundary_loops R
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hrange.superset hx)
  have hbd : ∀ θ, β i θ ∈ (𝓡∂ 2).boundary S := fun θ =>
    hrange.subset (mem_iUnion.2 ⟨i, mem_range_self θ⟩)
  have hβ0 : ∀ θ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β i) θ ≠ 0 := fun θ h0 => by
    obtain ⟨B, -, hB, -⟩ := hv i θ
    exact B.ne_zero 1 (hB.trans (by rw [h0]; rfl))
  -- the component is the range of the curve
  have hr : range (β i) = connectedComponentIn ((𝓡∂ 2).boundary S) (β i t) := by
    have hrd := fun j => Manifold.range_circleDescent (hper j)
    have h := Published3.BingWhitehead.connectedComponentIn_iUnion_image
      (f := fun j => Manifold.circleDescent (β j))
      (fun j => ((Manifold.contMDiff_circleDescent (hβ j) (hper j)).continuous.isClosedEmbedding
        (Manifold.injective_circleDescent fun s t h => (hinj j j s t h).2)))
      (fun j l hjl => by
        simp only [hrd]
        rw [disjoint_left]
        rintro _ ⟨s, rfl⟩ ⟨s', h⟩
        exact hjl (hinj l j s' s h).1.symm) univ i (mem_univ (Circle.exp t))
    simp only [image_univ, hrd, hrange, Manifold.circleDescent_exp (hper i)] at h
    rw [h, ← hrd i, ← image_univ, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  rw [← hr]
  rcases forall_isPositiveFrame_or_reversed o (contMDiff_band hc (hβ i))
    (fun u => hcb _ (hbd _) _) (injective_mfderiv_band hc (fun p => (hci p).1) (hβ i) hβ0)
    with h | h
  · exact ⟨_, isBoundaryLoop_circleDescent hc (hβ i) (hper i) (fun s t h => (hinj i i s t h).2) hbd
      (.inl rfl) h⟩
  · exact ⟨_, isBoundaryLoop_circleDescent hc (hβ i) (hper i) (fun s t h => (hinj i i s t h).2) hbd
      (.inr rfl) h⟩

/-- A boundary loop runs round a whole component of the boundary. -/
theorem IsBoundaryLoop.range_eq {b : Circle → S} (hb : IsBoundaryLoop o c b) (z : Circle) :
    range b = connectedComponentIn ((𝓡∂ 2).boundary S) (b z) := by
  obtain ⟨b', hb', hr⟩ := exists_isBoundaryLoop hc hci hcb o (hb.mem_boundary z)
  have hsub : range b ⊆ range b' := hr ▸ (isPreconnected_range
    hb.contMDiff.continuous).subset_connectedComponentIn (mem_range_self z)
      (range_subset_iff.2 hb.mem_boundary)
  exact (range_eq_of_subset hb.contMDiff.continuous hb.injective hb'.contMDiff.continuous
    hb'.injective hsub).trans hr

end Exists

end Sutured
