/-
Boundary tangles in the thickening of an open subset of a surface.
-/
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.VerticalBand

/-!
# Boundary tangles over an open subset

An open subset `V` of a surface `N` is a surface, and its thickening `V × ℝ` is an open part of
the thickening `N × ℝ`.  A system of bands of `N × ℝ` all of whose maps take their values in
`V × ℝ` is a system of bands of `V × ℝ`, and a boundary tangle of `N` with end locus `X` whose
bands lie over `V` is a boundary tangle of `V` with end locus the part of `X` in `V`.

## Main statements

* `Skein.mem_boundary_thickened_opens_iff`, `Skein.isInteriorPoint_thickened_opens_iff`: the
  boundary and the interior of `V × ℝ` are those of `N × ℝ`.
* `Skein.contMDiffWithinAt_thickened_of_val`: a map into `V × ℝ` is smooth as soon as it is
  smooth as a map into `N × ℝ`.
* `Skein.IsBandFamily.of_thickened_val`, `Skein.IsBandSystem.of_thickened_val`,
  `Skein.IsTangleParam.of_thickened_val`: annuli, systems of bands and boundary tangles of
  `N × ℝ` with values in `V × ℝ` are annuli, systems of bands and boundary tangles of `V × ℝ`.
* `Skein.IsTangleParam.congr_arcs`: a boundary tangle depends on its bands with ends only
  through their values on the rectangle `[0, 1] × [-1, 1]`.
* `Skein.isTangleParam_verticalBand_opens`: the vertical band over a curve of `V` is a boundary
  tangle of `V` when the vertical band over the same curve of `N` is one of `N`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V : TopologicalSpace.Opens N}

/-! ### The thickening of an open subset -/

/-- The inclusion of the thickening of an open subset into the thickening of the surface is
smooth. -/
theorem contMDiff_prodMap_subtype_val :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) :=
  contMDiff_subtype_val.prodMap contMDiff_id

/-- A point of the thickening of an open subset is a boundary point of it exactly when it is a
boundary point of the thickening of the surface. -/
theorem mem_boundary_thickened_opens_iff (p : V × ℝ) :
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (V × ℝ) ↔
      ((p.1 : N), p.2) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (N × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
  exact Iff.rfl

/-- A point of the thickening of an open subset is an interior point of it exactly when it is an
interior point of the thickening of the surface. -/
theorem isInteriorPoint_thickened_opens_iff (p : V × ℝ) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p ↔
      (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint ((p.1 : N), p.2) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr (mem_boundary_thickened_opens_iff p)

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {f : P → V × ℝ} {s : Set P} {x : P}

/-- A map into the thickening of an open subset is smooth within a set at a point as soon as it
is so as a map into the thickening of the surface. -/
theorem contMDiffWithinAt_thickened_of_val
    (h : ContMDiffWithinAt J (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q => (((f q).1 : N), (f q).2)) s x) :
    ContMDiffWithinAt J (I.prod 𝓘(ℝ, ℝ)) ∞ f s x := by
  rw [contMDiffWithinAt_prod_iff] at h ⊢
  exact ⟨(ContMDiffWithinAt.subtypeVal_comp_iff V (Prod.fst ∘ f) s x).1 h.1, h.2⟩

/-- A map into the thickening of an open subset is smooth as soon as it is so as a map into the
thickening of the surface. -/
theorem contMDiff_thickened_of_val
    (h : ContMDiff J (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q => (((f q).1 : N), (f q).2))) :
    ContMDiff J (I.prod 𝓘(ℝ, ℝ)) ∞ f := fun x =>
  contMDiffWithinAt_thickened_of_val (h x)

end Smooth

/-! ### Bands -/

/-- A family of maps into the thickening of an open subset which is a family of annuli of the
thickening of the surface is a family of annuli of the thickening of the open subset. -/
theorem IsBandFamily.of_thickened_val {n : ℕ} {c : Fin n → ℝ × ℝ → V × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i p => (((c i p).1 : N), (c i p).2))) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c := by
  obtain ⟨hsm, hper, hder, hemb, hint⟩ := hc
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c i) := fun i =>
    contMDiff_thickened_of_val (hsm i)
  refine ⟨hsm', fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t ht => (isInteriorPoint_thickened_opens_iff _).2 (hint i s t ht)⟩
  · have e := hper i s t
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  · have h1 : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) (c i (s, t)) :=
      contMDiff_prodMap_subtype_val.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, t) :=
      (hsm' i).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp (s, t) h1 h2
    have h4 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ c i) (s, t)) := hder i s t ht
    rw [h3] at h4
    exact Function.Injective.of_comp h4
  · exact hemb i j s t s' t' ht ht' (congrArg (fun r : V × ℝ => ((r.1 : N), r.2)) h)

/-- A system of maps into the thickening of an open subset which is a system of bands of the
thickening of the surface is a system of bands of the thickening of the open subset. -/
theorem IsBandSystem.of_thickened_val {n m : ℕ} {c : Fin n → ℝ × ℝ → V × ℝ}
    {a : Fin m → ℝ × ℝ → V × ℝ}
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i p => (((c i p).1 : N), (c i p).2))
      (fun j p => (((a j p).1 : N), (a j p).2))) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a := by
  obtain ⟨hc, hsm, hder, hinj, hbd, hdisj⟩ := h
  have hsm' : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect := fun j p hp =>
    contMDiffWithinAt_thickened_of_val (hsm j p hp)
  refine ⟨IsBandFamily.of_thickened_val hc, hsm', fun j p hp => ?_,
    fun j j' p hp p' hp' h =>
      hinj j j' p hp p' hp' (congrArg (fun r : V × ℝ => ((r.1 : N), r.2)) h),
    fun j p hp => (mem_boundary_thickened_opens_iff _).trans (hbd j p hp), ?_⟩
  · have h1 : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ)) (a j p) :=
      contMDiff_prodMap_subtype_val.mdifferentiableAt (by simp)
    have h2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect p :=
      (hsm' j p hp).mdifferentiableWithinAt (by simp)
    have h3 := mfderiv_comp_mfderivWithin p h1 h2 (TangleStack.uniqueMDiffOn_bandRect p hp)
    have h4 : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (Prod.map (Subtype.val : V → N) (id : ℝ → ℝ) ∘ a j) bandRect p) := hder j p hp
    rw [h3] at h4
    exact Function.Injective.of_comp h4
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro x ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hqx⟩ := hj
    exact hdisj ⟨i, s, t, ht, rfl⟩
      (mem_iUnion.2 ⟨j, q, hq, congrArg (fun r : V × ℝ => ((r.1 : N), r.2)) hqx⟩)

/-! ### Boundary tangles -/

/-- Two points of an open subset in one connected component of the part of `X` in the open
subset lie in one connected component of `X`. -/
theorem connectedComponentIn_val_eq {X : Set N} {x y : V}
    (h : connectedComponentIn (Subtype.val ⁻¹' X) x = connectedComponentIn (Subtype.val ⁻¹' X) y) :
    connectedComponentIn X (x : N) = connectedComponentIn X (y : N) := by
  by_cases hx : x ∈ (Subtype.val ⁻¹' X : Set V)
  · have hxy : x ∈ connectedComponentIn (Subtype.val ⁻¹' X) y := h ▸ mem_connectedComponentIn hx
    have hy : y ∈ (Subtype.val ⁻¹' X : Set V) := by
      by_contra hy
      rw [connectedComponentIn_eq_empty hy] at hxy
      exact hxy
    have hsub : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' X) y ⊆
        connectedComponentIn X (y : N) :=
      (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn hy, rfl⟩
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact connectedComponentIn_subset (Subtype.val ⁻¹' X) y hz)
    exact (connectedComponentIn_eq (hsub ⟨x, hxy, rfl⟩)).symm
  · have hy : y ∉ (Subtype.val ⁻¹' X : Set V) := by
      intro hy
      have := mem_connectedComponentIn hy
      rw [← h, connectedComponentIn_eq_empty hx] at this
      exact this
    rw [connectedComponentIn_eq_empty (show (x : N) ∉ X from hx),
      connectedComponentIn_eq_empty (show (y : N) ∉ X from hy)]

/-- A system of maps into the thickening `V × ℝ` of an open subset `V` of a surface `N` which is
a boundary tangle of `N` with end locus `X` is a boundary tangle of `V` with end locus the part
of `X` in `V`. -/
theorem IsTangleParam.of_thickened_val {X : Set N} {n m : ℕ} {c : Fin n → ℝ × ℝ → V × ℝ}
    {a : Fin m → ℝ × ℝ → V × ℝ}
    (h : IsTangleParam I X (fun i p => (((c i p).1 : N), (c i p).2))
      (fun j p => (((a j p).1 : N), (a j p).2))) :
    IsTangleParam I (Subtype.val ⁻¹' X) c a := by
  obtain ⟨hsys, hends, hmono, hheight⟩ := h
  refine ⟨IsBandSystem.of_thickened_val hsys,
    fun j t ht s hs => ⟨(hends j t ht s hs).1, Subtype.ext (hends j t ht s hs).2⟩, hmono,
    fun p hp q hq hpb hqb hcomp hpq => ?_⟩
  have key : ∀ r ∈ bandSystemSet c a, ((r.1 : N), r.2) ∈ bandSystemSet
      (fun i p => (((c i p).1 : N), (c i p).2)) (fun j p => (((a j p).1 : N), (a j p).2)) := by
    rintro r (⟨i, s, t, ht, rfl⟩ | hr)
    · exact Or.inl ⟨i, s, t, ht, rfl⟩
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hr
      exact Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)
  have e := hheight _ (key p hp) _ (key q hq) ((mem_boundary_thickened_opens_iff p).1 hpb)
    ((mem_boundary_thickened_opens_iff q).1 hqb) (connectedComponentIn_val_eq hcomp) hpq
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) hpq

/-- A boundary tangle depends on its bands with ends only through their values on the rectangle
`[0, 1] × [-1, 1]`. -/
theorem IsTangleParam.congr_arcs {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c a) (haa' : ∀ j, ∀ p ∈ bandRect, a' j p = a j p) :
    IsTangleParam I X c a' := by
  obtain ⟨⟨hc, hsm, hder, hinj, hbd, hdisj⟩, hends, hmono, hheight⟩ := h
  have harc : arcBandSet a' = arcBandSet a := by
    unfold arcBandSet
    exact iUnion_congr fun j => image_congr (haa' j)
  have hsys : bandSystemSet c a' = bandSystemSet c a := by
    rw [bandSystemSet, bandSystemSet, harc]
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  refine ⟨⟨hc, fun j => (hsm j).congr (haa' j), fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun j p hp => ?_, ?_⟩, fun j t ht s hs => ?_, fun j t ht => ?_, ?_⟩
  · rw [mfderivWithin_congr (haa' j) (haa' j p hp)]
    exact hder j p hp
  · rw [haa' j p hp, haa' j' p' hp'] at e
    exact hinj j j' p hp p' hp' e
  · rw [haa' j p hp]
    exact hbd j p hp
  · rw [harc]
    exact hdisj
  · rw [haa' j _ (hrect t ht s hs), haa' j _ (hrect t ht 0 h0)]
    exact hends j t ht s hs
  · exact (hmono j t ht).congr fun s hs => by rw [haa' j _ (hrect t ht s hs)]
  · rw [hsys]
    exact hheight

/-! ### Vertical bands -/

/-- Let `γ` be a curve of the open subset `V` of the surface `N` which agrees on `[0, 1]` with
the curve `γ₀` of `N`.  If the vertical band over `γ₀` is a boundary tangle of `N` with end
locus `X`, the vertical band over `γ` is a boundary tangle of `V` with end locus the part of
`X` in `V`. -/
theorem isTangleParam_verticalBand_opens {X : Set N} {γ : ℝ → V} {γ₀ : ℝ → N}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : N) = γ₀ t) {η : ℝ → ℝ} {r : ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ₀ η r)) :
    IsTangleParam I (Subtype.val ⁻¹' X) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η r) := by
  have h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (fun t => (γ t : N)) η r) :=
    h.congr_arcs fun _ p hp => by
      change ((γ p.1 : N), η p.1 + r * p.2) = (γ₀ p.1, η p.1 + r * p.2)
      rw [hγ p.1 hp.1]
  have hc : (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → N × ℝ)) = fun (i : Fin 0) (p : ℝ × ℝ) =>
      ((((i.elim0 : ℝ × ℝ → V × ℝ) p).1 : N), ((i.elim0 : ℝ × ℝ → V × ℝ) p).2) :=
    funext fun i => i.elim0
  rw [hc] at h'
  exact IsTangleParam.of_thickened_val h'

end Skein
