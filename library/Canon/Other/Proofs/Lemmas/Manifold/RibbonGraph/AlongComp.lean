import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# What two ribbon graphs cover, followed by one map

Two ribbon graphs that cover the same along two maps cover the same along the two followed by one
map, and conversely when that map is an injective immersion.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_comp_eq_image`
* `Canon.EmbeddedRibbonGraph.strandsAlong_comp_congr`
* `Canon.EmbeddedRibbonGraph.strandsAlong_eq_of_comp`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T₁ : EmbeddedRibbonGraph κ Coupon I₁ M₁}
  {h : M → N} {h₁ : M₁ → N} {g : N → P} {U : Set M} {U₁ : Set M₁}

omit [FiniteDimensional ℝ E] in
/-- What a graph covers along a composite is the image, under the second map, of what it covers
along the first. -/
lemma strandsAlong_comp_eq_image (hh : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ U →
      MDifferentiableAt I J h (T.curve e t) ∧ MDifferentiableAt J K g (h (T.curve e t))) :
    T.strandsAlong K (g ∘ h) U = (fun q : κ × TangentBundle J N × Set E' ↦
      ((q.1, ⟨g q.2.1.proj, differential J K g q.2.1.proj q.2.1.2⟩,
        (fun v : E' ↦ (differential J K g q.2.1.proj v : E'')) '' q.2.2) :
        κ × TangentBundle K P × Set E'')) '' T.strandsAlong J h U := by
  have key : ∀ e t, t ∈ T.domain e → T.curve e t ∈ U → ((T.strandColour e,
      ⟨(g ∘ h) (T.curve e t), differential I K (g ∘ h) (T.curve e t) (T.band e t).2⟩,
      (fun a : ℝ ↦ a • differential I K (g ∘ h) (T.curve e t) (T.velocity e t)) '' Ioi 0) :
        κ × TangentBundle K P × Set E'') = (T.strandColour e,
      ⟨g (h (T.curve e t)), differential J K g (h (T.curve e t))
        (differential I J h (T.curve e t) (T.band e t).2)⟩,
      (fun v : E' ↦ (differential J K g (h (T.curve e t)) v : E'')) ''
        ((fun a : ℝ ↦ a • differential I J h (T.curve e t) (T.velocity e t)) '' Ioi 0)) :=
    fun e t ht hU ↦ by
      rw [differential_comp (hh e t ht hU).2 (hh e t ht hU).1, image_image]
      refine Prod.ext rfl (Prod.ext rfl (image_congr fun a _ ↦ ?_))
      exact ((differential J K g (h (T.curve e t))).map_smul a _).symm
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    exact ⟨_, ⟨e, t, ht, hU, rfl⟩, (key e t ht hU).symm⟩
  · rintro ⟨_, ⟨e, t, ht, hU, rfl⟩, rfl⟩
    exact ⟨e, t, ht, hU, (key e t ht hU).symm⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] in
/-- Equal strands along two maps give equal strands along the two followed by a map. -/
theorem strandsAlong_comp_congr
    (hh : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ U →
      MDifferentiableAt I J h (T.curve e t) ∧ MDifferentiableAt J K g (h (T.curve e t)))
    (hh₁ : ∀ e, ∀ t ∈ T₁.domain e, T₁.curve e t ∈ U₁ →
      MDifferentiableAt I₁ J h₁ (T₁.curve e t) ∧ MDifferentiableAt J K g (h₁ (T₁.curve e t)))
    (heq : T.strandsAlong J h U = T₁.strandsAlong J h₁ U₁) :
    T.strandsAlong K (g ∘ h) U = T₁.strandsAlong K (g ∘ h₁) U₁ := by
  rw [strandsAlong_comp_eq_image hh, strandsAlong_comp_eq_image hh₁, heq]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] in
/-- Equal strands along two maps followed by an injective immersion give equal strands along the
two maps. -/
theorem strandsAlong_eq_of_comp (hh : MDifferentiable I J h) (hh₁ : MDifferentiable I₁ J h₁)
    (hg : MDifferentiable J K g) (hinj : Injective g)
    (himm : ∀ y, Injective (differential J K g y))
    (heq : T.strandsAlong K (g ∘ h) U = T₁.strandsAlong K (g ∘ h₁) U₁) :
    T.strandsAlong J h U = T₁.strandsAlong J h₁ U₁ := by
  rw [strandsAlong_comp_eq_image fun e t _ _ ↦ ⟨hh _, hg _⟩,
    strandsAlong_comp_eq_image fun e t _ _ ↦ ⟨hh₁ _, hg _⟩] at heq
  refine Injective.image_injective ?_ heq
  rintro ⟨k, ⟨x, v⟩, S⟩ ⟨k', ⟨x', v'⟩, S'⟩ he
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  obtain ⟨hb, hS⟩ := Prod.mk.inj he
  obtain rfl : x = x' := hinj (congrArg Bundle.TotalSpace.proj hb :)
  obtain rfl : v = v' := himm x (congrArg (fun q : TangentBundle K P ↦ (q.2 : E'')) hb :)
  obtain rfl : S = S' := (himm x).image_injective hS
  rfl

end Canon.EmbeddedRibbonGraph

end
