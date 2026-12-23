/-
Orientation preservation propagates over connected sets; collar twists preserve orientation.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Collar twists preserve orientation

A local diffeomorphism between oriented manifolds which preserves orientation at one point of a
preconnected set, and is a local diffeomorphism at every point of that set, preserves orientation
at every point of the set.  The set need not be open: a curve will do.

This is applied to the twist `Manifold.collarTwist c φ` of a manifold `W` along a collar
`c : [0, ∞) × N → W`.  Far out in the collar the twist is the identity, and every collar point
`c (p, x)` is joined to such a point by the curve `p ↦ c (p, x)`.  Hence the twist preserves
every orientation of `W` at each point at which it is a local diffeomorphism.

## Main results

* `Manifold.Orientation.PreservesAt.of_isPreconnected`,
  `Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt`: propagation over
  a preconnected set.
* `Manifold.Orientation.preservesAt_collarTwist_of_notMem`: the twist preserves orientation at
  the points away from the moved part of the collar.
* `Manifold.Orientation.preservesAt_collarTwist_of_isPreconnected`,
  `Manifold.Orientation.preservesAt_collarTwist_apply`,
  `Manifold.Orientation.preservesAt_collarTwist_of_pos`: the twist preserves orientation at
  collar points.
* `Manifold.Orientation.preserves_collarTwist_of_isLocalDiffeomorph`,
  `Manifold.Orientation.preserves_collarTwistDiffeomorph`,
  `Manifold.Orientation.preserves_collarTwistOfDiffeomorph`: twists which are diffeomorphisms
  preserve every orientation.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Manifold

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'}

/-- Propagation over a preconnected set, which need not be open: a map which is `C¹` with
bijective differential at every point of the set, and preserves orientation at one point of the
set, preserves orientation at every point of the set. -/
theorem Orientation.PreservesAt.of_isPreconnected {U : Set M} (hU : IsPreconnected U)
    (hf : ∀ x ∈ U, ContMDiffAt I I' 1 f x)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I I' f x)) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h₀ : o.PreservesAt o' f x₀) {x : M} (hx : x ∈ U) : o.PreservesAt o' f x := by
  have hopen : ∀ o'' : Orientation I' M',
      IsOpen {y | ContMDiffAt I I' 1 f y ∧ o.PreservesAt o'' f y} := by
    intro o''
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy1, hy2⟩
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hy1, hy2.eventually hy1]
      with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hor : ∀ y ∈ U, o.PreservesAt o' f y ∨ o.PreservesAt (-o') f y := fun y hy =>
    Orientation.preservesAt_or_neg o o' (hbij y hy)
  by_contra hcon
  have hneg : o.PreservesAt (-o') f x := (hor x hx).resolve_left hcon
  have hcover : U ⊆ {y | ContMDiffAt I I' 1 f y ∧ o.PreservesAt o' f y} ∪
      {y | ContMDiffAt I I' 1 f y ∧ o.PreservesAt (-o') f y} := by
    intro y hy
    rcases hor y hy with h | h
    · exact Or.inl ⟨hf y hy, h⟩
    · exact Or.inr ⟨hf y hy, h⟩
  obtain ⟨z, -, ⟨-, hz1⟩, ⟨-, hz2⟩⟩ := hU _ _ (hopen o') (hopen (-o')) hcover
    ⟨x₀, hx₀, hf x₀ hx₀, h₀⟩ ⟨x, hx, hf x hx, hneg⟩
  exact hz1.not_neg hz2

/-- Propagation over a preconnected set, for local diffeomorphisms: a map which is a local
diffeomorphism at every point of the set, and preserves orientation at one point of the set,
preserves orientation at every point of the set. -/
theorem Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {U : Set M} (hU : IsPreconnected U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I I' n f x) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h₀ : o.PreservesAt o' f x₀) {x : M} (hx : x ∈ U) : o.PreservesAt o' f x := by
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  refine h₀.of_isPreconnected hU (fun y hy => (hf y hy).contMDiffAt.of_le hn) (fun y hy => ?_)
    hx₀ hx
  exact ((hf y hy).mfderivToContinuousLinearEquiv hn0).bijective

end Propagation

/-- The set of points of the half line with coordinate greater than `a` is preconnected. -/
theorem isPreconnected_setOf_lt_halfLineCoord (a : ℝ) :
    IsPreconnected {p : EuclideanHalfSpace 1 | a < halfLineCoord p} := by
  have h : {p : EuclideanHalfSpace 1 | a < halfLineCoord p} = halfLineMk '' (Ioi a ∩ Ici 0) := by
    ext p
    constructor
    · intro hp
      exact ⟨halfLineCoord p, ⟨hp, halfLineCoord_nonneg p⟩, halfLineMk_coord p⟩
    · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩
      change a < halfLineCoord (halfLineMk t)
      rw [halfLineCoord_mk_of_nonneg ht0]
      exact ht
  rw [h]
  exact ((convex_Ioi a).inter (convex_Ici 0)).isPreconnected.image _
    continuous_halfLineMk.continuousOn

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {c : EuclideanHalfSpace 1 × N → W} {φ ψ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The twist by a function which fixes `[R, ∞)` preserves every orientation at the points
outside the part `c ({t ≤ R} × N)` of the collar: near such a point it is the identity. -/
theorem Orientation.preservesAt_collarTwist_of_notMem [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : Continuous c) (hinj : Function.Injective c) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) :
    o.PreservesAt o (collarTwist c φ) w := by
  refine (o.preservesAt_id w).congr_of_eventuallyEq ?_
  filter_upwards [(isClosed_image_halfLineCoord_le hc R).isOpen_compl.mem_nhds hw] with w' hw'
  exact (collarTwist_of_notMem_image hinj hR hw').symm

/-- The twist by a function which fixes `[R, ∞)` preserves every orientation at the collar points
`c (p, x)`, `p ∈ S`, whenever `S` is a preconnected set of parameters which contains a parameter
beyond `R` and the twist is a local diffeomorphism at all the points `c (p, x)`, `p ∈ S`. -/
theorem Orientation.preservesAt_collarTwist_of_isPreconnected [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : Continuous c) (hinj : Function.Injective c) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) {S : Set (EuclideanHalfSpace 1)} (hS : IsPreconnected S) {x : N}
    (hloc : ∀ p ∈ S, IsLocalDiffeomorphAt I I ∞ (collarTwist c φ) (c (p, x)))
    {p₀ : EuclideanHalfSpace 1} (hp₀ : p₀ ∈ S) (hRp₀ : R < halfLineCoord p₀)
    {p : EuclideanHalfSpace 1} (hp : p ∈ S) : o.PreservesAt o (collarTwist c φ) (c (p, x)) := by
  have hU : IsPreconnected ((fun p' : EuclideanHalfSpace 1 => c (p', x)) '' S) :=
    hS.image _ (hc.comp (Continuous.prodMk_left x)).continuousOn
  have h₀ : o.PreservesAt o (collarTwist c φ) (c (p₀, x)) := by
    apply o.preservesAt_collarTwist_of_notMem hc hinj hR
    rintro ⟨q, hq, h⟩
    have hq' : halfLineCoord q.1 ≤ R := hq
    rw [hinj h] at hq'
    exact absurd hRp₀ (not_lt.2 hq')
  refine h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU ?_ ⟨p₀, hp₀, rfl⟩
    ⟨p, hp, rfl⟩
  rintro _ ⟨p', hp', rfl⟩
  exact hloc p' hp'

/-- The twist by a function which fixes `[R, ∞)` preserves every orientation at the collar points
`c (p, x)`, `p ∈ S`, whenever `S` is a preconnected set of parameters which contains a parameter
beyond `R` and the map `(p, x) ↦ (halfLineMap φ p, x)` of `[0, ∞) × N` is a local diffeomorphism
at all the points `(p, x)`, `p ∈ S`. -/
theorem Orientation.preservesAt_collarTwist_apply [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Function.Injective c) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t)
    {S : Set (EuclideanHalfSpace 1)} (hS : IsPreconnected S) {x : N}
    (hloc : ∀ p ∈ S, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap φ) (id : N → N)) (p, x))
    {p₀ : EuclideanHalfSpace 1} (hp₀ : p₀ ∈ S) (hRp₀ : R < halfLineCoord p₀)
    {p : EuclideanHalfSpace 1} (hp : p ∈ S) : o.PreservesAt o (collarTwist c φ) (c (p, x)) :=
  o.preservesAt_collarTwist_of_isPreconnected hc.contMDiff.continuous hinj hR hS
    (fun p' hp' => isLocalDiffeomorphAt_collarTwist_apply hc hinj (hloc p' hp')) hp₀ hRp₀ hp

/-- The twist by a function which fixes `[R, ∞)` preserves every orientation at the collar points
`c (p, x)` with `p` of positive coordinate, whenever the map `(p, x) ↦ (halfLineMap φ p, x)` of
`[0, ∞) × N` is a local diffeomorphism at all such points `(p, x)`.  This covers twists which
push the boundary into the interior. -/
theorem Orientation.preservesAt_collarTwist_of_pos [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Function.Injective c) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t) {x : N}
    (hloc : ∀ p : EuclideanHalfSpace 1, 0 < halfLineCoord p →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (Prod.map (halfLineMap φ) (id : N → N)) (p, x))
    {p : EuclideanHalfSpace 1} (hp : 0 < halfLineCoord p) :
    o.PreservesAt o (collarTwist c φ) (c (p, x)) := by
  have h1 : (0 : ℝ) ≤ max R 0 + 1 := by positivity
  have h2 : halfLineCoord (halfLineMk (max R 0 + 1)) = max R 0 + 1 :=
    halfLineCoord_mk_of_nonneg h1
  refine o.preservesAt_collarTwist_apply hc hinj hR (isPreconnected_setOf_lt_halfLineCoord 0)
    (fun p' hp' => hloc p' hp') (p₀ := halfLineMk (max R 0 + 1)) ?_ ?_ hp
  · change 0 < halfLineCoord (halfLineMk (max R 0 + 1))
    rw [h2]
    positivity
  · rw [h2]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)

/-- A twist which fixes `[R, ∞)` and is a local diffeomorphism of `W` preserves every orientation
of `W`. -/
theorem Orientation.preserves_collarTwist_of_isLocalDiffeomorph [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : Continuous c) (hinj : Function.Injective c) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) (hloc : IsLocalDiffeomorph I I ∞ (collarTwist c φ)) :
    o.Preserves o (collarTwist c φ) := by
  intro w
  by_cases hw : w ∈ c '' {q | halfLineCoord q.1 ≤ R}
  · obtain ⟨q, -, rfl⟩ := hw
    have h1 : (0 : ℝ) ≤ max R 0 + 1 := by positivity
    have h2 : halfLineCoord (halfLineMk (max R 0 + 1)) = max R 0 + 1 :=
      halfLineCoord_mk_of_nonneg h1
    refine o.preservesAt_collarTwist_of_isPreconnected hc hinj hR isPreconnected_univ
      (fun p' _ => hloc _) (p₀ := halfLineMk (max R 0 + 1)) (mem_univ _) ?_ (mem_univ q.1)
    rw [h2]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  · exact o.preservesAt_collarTwist_of_notMem hc hinj hR hw

/-- The diffeomorphism of `W` given by two mutually inverse functions which are the identity far
out preserves every orientation of `W`. -/
theorem Orientation.preserves_collarTwistDiffeomorph [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Function.Injective c) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h0φ : ∀ t, 0 ≤ t → 0 ≤ φ t) (h0ψ : ∀ t, 0 ≤ t → 0 ≤ ψ t) {R : ℝ}
    (hRφ : ∀ t, R ≤ t → φ t = t) (hRψ : ∀ t, R ≤ t → ψ t = t)
    (hφψ : ∀ t, 0 ≤ t → φ (ψ t) = t) (hψφ : ∀ t, 0 ≤ t → ψ (φ t) = t) :
    o.Preserves o (collarTwistDiffeomorph hc hinj hφ hψ h0φ h0ψ hRφ hRψ hφψ hψφ) :=
  o.preserves_collarTwist_of_isLocalDiffeomorph hc.contMDiff.continuous hinj hRφ
    (collarTwistDiffeomorph hc hinj hφ hψ h0φ h0ψ hRφ hRψ hφψ hψφ).isLocalDiffeomorph

/-- The diffeomorphism of `W` given by a strictly increasing diffeomorphism of the line which
fixes `0` and is the identity on `[R, ∞)` preserves every orientation of `W`. -/
theorem Orientation.preserves_collarTwistOfDiffeomorph [T2Space W] [CompactSpace N]
    (o : Orientation I W) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hinj : Function.Injective c) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ)
    (h0 : Φ 0 = 0) {R : ℝ} (hR : ∀ t, R ≤ t → Φ t = t) :
    o.Preserves o (collarTwistOfDiffeomorph hc hinj Φ hmono h0 hR) :=
  o.preserves_collarTwist_of_isLocalDiffeomorph hc.contMDiff.continuous hinj hR
    (collarTwistOfDiffeomorph hc hinj Φ hmono h0 hR).isLocalDiffeomorph

end Collar

end Manifold
