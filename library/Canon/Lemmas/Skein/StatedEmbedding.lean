/-
Embeddings of surfaces with boundary: the boundary relations and the map of stated skein modules.
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Embeddings of surfaces with boundary and their stated skein modules

Let `j : S → S'` be an embedding of marked surfaces for the marked sets `∂S` and `∂S'`: a smooth
injective orientation-preserving map which sends boundary points to boundary points and does not
join two components of `∂S` inside `∂S'`.  The map `(x, t) ↦ (j x, t)` of the thickened surfaces
carries a chart of `S` at a boundary point to a chart of `S'` at a boundary point, and two ends
that are consecutive on a boundary component of `S` to two ends that are consecutive on a boundary
component of `S'`.  So it carries the pictures of the two boundary relations of the stated skein
module, the trivial arc and the exchange of states, to pictures of the same kind, and it induces a
linear map of the stated skein modules.

## Main statements

* `Skein.IsOrientedHalfDisc.mapEmbedding`: the image of a chart at a boundary point.
* `Skein.NoEndBetween.mapEmbedding`: consecutive ends stay consecutive.
* `Skein.image_addEnds`: the image of a state with two more ends.
* `Skein.StatedTangle.IsTrivialArcUnion.mapEmbedding`,
  `Skein.StatedTangle.IsStateExchange.mapEmbedding`: the images of the boundary pictures.
* `Skein.StatedSkein.exists_lift`: the universal property of the stated skein module.
* `Skein.StatedSkein.exists_linearMap_mapEmbedding`: the linear map of stated skein modules that
  sends the class of a stated tangle to the class of its image.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An embedding of surfaces with boundary carries an orientation-preserving chart at a boundary
point to an orientation-preserving chart at a boundary point. -/
theorem IsOrientedHalfDisc.mapEmbedding {P : Set S} {P' : Set S'}
    (h : IsMarkedEmbedding o o' P P' j)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) :
    IsOrientedHalfDisc o' (j ∘ ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  exact ⟨h.contMDiff.comp h1,
    fun x => (h.preserves (ψ x)).comp (h2 x) (h.contMDiff.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp)),
    h.injective.comp_injOn h3, fun x => h.mem_boundary_iff.trans (h4 x)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An embedding of surfaces with boundary carries two ends over the boundary component of the
boundary point `x`, between which no end of `B` lies, to two ends between which no end of the
image of `B` lies. -/
theorem NoEndBetween.mapEmbedding (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
    {B : Set (S × ℝ)} {x : S} (hx : x ∈ I.boundary S) {V U : Set (S × ℝ)}
    (hB : NoEndBetween I B x V U) :
    NoEndBetween I' (Prod.map j (id : ℝ → ℝ) '' B) (j x) (Prod.map j (id : ℝ → ℝ) '' V)
      (Prod.map j (id : ℝ → ℝ) '' U) := by
  rintro _ ⟨p, hp, rfl⟩ hpb hcomp _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  have hpb' : p.1 ∈ I.boundary S := h.mem_boundary_iff.1 hpb
  exact hB p hp hpb' (h.component p.1 hpb' x hx hcomp) q hq q' hq'

/-- The image of a state with two more ends is the image of the state with the images of the two
ends. -/
theorem image_addEnds {M M' L : Type*} (g : M → M') (e : L → Set M) (U V : Set M) (μ ν l : L) :
    g '' addEnds e U V μ ν l = addEnds (fun l => g '' e l) (g '' U) (g '' V) μ ν l := by
  ext y
  constructor
  · rintro ⟨p, (hp | ⟨hp, hμ⟩) | ⟨hp, hν⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨p, hp, rfl⟩, hμ⟩)
    · exact Or.inr ⟨⟨p, hp, rfl⟩, hν⟩
  · rintro ((⟨p, hp, rfl⟩ | ⟨⟨p, hp, rfl⟩, hμ⟩) | ⟨⟨p, hp, rfl⟩, hν⟩)
    · exact ⟨p, Or.inl (Or.inl hp), rfl⟩
    · exact ⟨p, Or.inl (Or.inr ⟨hp, hμ⟩), rfl⟩
    · exact ⟨p, Or.inr ⟨hp, hν⟩, rfl⟩

/-- The image of a standard picture under the composite of a chart and an embedding is the image
under the embedding of its image under the chart. -/
theorem image_prodMap_comp {X Y Z : Type*} (j : Y → Z) (ψ : X → Y) (f : ℝ → ℝ)
    (A : Set (X × ℝ)) :
    Prod.map (j ∘ ψ) f '' A = Prod.map j (id : ℝ → ℝ) '' (Prod.map ψ f '' A) := by
  rw [image_image]
  rfl

namespace StatedTangle

variable {L : Type*}

/-- An embedding of surfaces with boundary carries the union of a stated tangle with a trivial
arc at the boundary to the union of the image of the tangle with a trivial arc at the boundary,
with the same states on the two ends. -/
theorem IsTrivialArcUnion.mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) {μ ν : L}
    {T T' : StatedTangle I (I.boundary S) L} (hT : IsTrivialArcUnion o μ ν T T') :
    IsTrivialArcUnion o' μ ν (T.mapEmbedding h) (T'.mapEmbedding h) := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hT', he⟩ := hT
  have hinj := h.injective_prodMap
  refine ⟨j ∘ ψ, f, hψ.mapEmbedding h, hf, ?_, ?_, ?_, ?_⟩
  · rw [image_prodMap_comp, mapEmbedding_fst]
    exact (disjoint_image_iff hinj).2 hdisj
  · rw [image_prodMap_comp, image_prodMap_comp, mapEmbedding_fst]
    exact hno.mapEmbedding h ((hψ.2.2.2 0).2 rfl)
  · rw [mapEmbedding_fst, mapEmbedding_fst, hT', image_union, image_prodMap_comp]
  · funext l
    rw [mapEmbedding_snd, he, image_addEnds, image_prodMap_comp, image_prodMap_comp]
    rfl

/-- An embedding of surfaces with boundary carries an exchange of states at the boundary to an
exchange of states at the boundary, with the same states. -/
theorem IsStateExchange.mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L} (hT : IsStateExchange o μ ν T₁ T₂ T₃) :
    IsStateExchange o' μ ν (T₁.mapEmbedding h) (T₂.mapEmbedding h) (T₃.mapEmbedding h) := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, h13, h21, hno, he1, he2⟩ := hT
  have hinj := h.injective_prodMap
  refine ⟨j ∘ ψ, f, hψ.mapEmbedding h, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_prodMap_comp, image_prodMap_comp, mapEmbedding_fst, ← image_inter hinj, h1]
  · rw [image_prodMap_comp, image_prodMap_comp, mapEmbedding_fst, ← image_inter hinj, h3]
  · rw [image_prodMap_comp, mapEmbedding_fst, mapEmbedding_fst, ← image_sdiff hinj,
      ← image_sdiff hinj, h13]
  · rw [mapEmbedding_fst, mapEmbedding_fst, h21]
  · rw [image_prodMap_comp, image_prodMap_comp, mapEmbedding_fst]
    exact hno.mapEmbedding h ((hψ.2.2.2 0).2 rfl)
  · funext l
    rw [mapEmbedding_snd, he1, image_addEnds, image_prodMap_comp, image_prodMap_comp]
    rfl
  · funext l
    rw [mapEmbedding_snd, he2, image_addEnds, image_prodMap_comp, image_prodMap_comp]
    rfl

end StatedTangle

namespace StatedSkein

variable (o) (R : Type*) [CommRing R] (r : Rˣ)

/-- **The universal property of the stated skein module.**  A function on stated tangles with
values in an `R`-module which respects isotopy, the skein relation, the trivial loop relation, the
two trivial arc relations and the state exchange relation extends to a linear map on the stated
skein module. -/
theorem exists_lift {M : Type*} [AddCommGroup M] [Module R M]
    (f : StatedTangle I (I.boundary S) ℤˣ → M)
    (hiso : ∀ T T' : StatedTangle I (I.boundary S) ℤˣ, T.IsotopicB T' → f T = f T')
    (hskein : ∀ Tp T0 Ti : StatedTangle I (I.boundary S) ℤˣ,
      StatedTangle.IsSkeinTriple o Tp T0 Ti →
        f Tp = ((r ^ 2 : Rˣ) : R) • f T0 + (((r ^ 2)⁻¹ : Rˣ) : R) • f Ti)
    (hloop : ∀ T T' : StatedTangle I (I.boundary S) ℤˣ, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • f T))
    (harc : ∀ T T' : StatedTangle I (I.boundary S) ℤˣ,
      StatedTangle.IsTrivialArcUnion o 1 (-1) T T' → f T' = ((r⁻¹ : Rˣ) : R) • f T)
    (hsame : ∀ T T' : StatedTangle I (I.boundary S) ℤˣ,
      StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
        StatedTangle.IsTrivialArcUnion o (-1) (-1) T T' → f T' = 0)
    (hexch : ∀ T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ,
      StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
        f T₁ = ((r ^ 4 : Rˣ) : R) • f T₂ + ((r⁻¹ : Rˣ) : R) • f T₃) :
    ∃ F : StatedSkein o R r →ₗ[R] M, ∀ T, F (mk o R r T) = f T := by
  let w : StatedTangle.Class I (I.boundary S) ℤˣ → M := Quot.lift f hiso
  have h3 : ∀ (x y z : StatedTangle.Class I (I.boundary S) ℤˣ) (a b : R),
      Finsupp.linearCombination R w
          (Finsupp.single x 1 - a • Finsupp.single y 1 - b • Finsupp.single z (1 : R)) =
        w x - a • w y - b • w z := fun x y z a b => by simp
  have h2 : ∀ (x y : StatedTangle.Class I (I.boundary S) ℤˣ) (d : R),
      Finsupp.linearCombination R w (Finsupp.single y 1 + d • Finsupp.single x (1 : R)) =
        w y + d • w x := fun x y d => by simp
  have h2' : ∀ (x y : StatedTangle.Class I (I.boundary S) ℤˣ) (d : R),
      Finsupp.linearCombination R w (Finsupp.single y 1 - d • Finsupp.single x (1 : R)) =
        w y - d • w x := fun x y d => by simp
  have hw : ∀ ρ ∈ statedSkeinRelators o R r, Finsupp.linearCombination R w ρ = 0 := by
    rintro ρ ((((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) |
      ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩)
    · refine (h3 (Quot.mk _ Tp) (Quot.mk _ T0) (Quot.mk _ Ti) _ _).trans ?_
      change f Tp - ((r ^ 2 : Rˣ) : R) • f T0 - (((r ^ 2)⁻¹ : Rˣ) : R) • f Ti = 0
      rw [hskein Tp T0 Ti h]
      abel
    · refine (h2 (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
      change f T' + (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • f T = 0
      rw [hloop T T' h]
      abel
    · refine (h2' (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
      change f T' - ((r⁻¹ : Rˣ) : R) • f T = 0
      rw [harc T T' h, sub_self]
    · refine (Finsupp.linearCombination_single R (v := w) (1 : R) (Quot.mk _ T')).trans ?_
      rw [one_smul]
      exact hsame T T' h
    · refine (h3 (Quot.mk _ T₁) (Quot.mk _ T₂) (Quot.mk _ T₃) _ _).trans ?_
      change f T₁ - ((r ^ 4 : Rˣ) : R) • f T₂ - ((r⁻¹ : Rˣ) : R) • f T₃ = 0
      rw [hexch T₁ T₂ T₃ h]
      abel
  have hle : statedSkeinSubmodule o R r ≤ LinearMap.ker (Finsupp.linearCombination R w) :=
    Submodule.span_le.2 hw
  refine ⟨(statedSkeinSubmodule o R r).liftQ (Finsupp.linearCombination R w) hle, fun T => ?_⟩
  refine ((statedSkeinSubmodule o R r).liftQ_apply (Finsupp.linearCombination R w)
    (Finsupp.single (Quot.mk _ T) 1)).trans ?_
  refine (Finsupp.linearCombination_single R (v := w) (1 : R) (Quot.mk _ T)).trans ?_
  rw [one_smul]

variable {o R r}

/-- **Skein relation** in the stated skein module: the class of the crossing of a skein triple is
`q = r²` times the class of its `0`-smoothing plus `q⁻¹` times the class of its `∞`-smoothing. -/
theorem mk_skein {Tp T0 Ti : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    mk o R r Tp = ((r ^ 2 : Rˣ) : R) • mk o R r T0 + (((r ^ 2)⁻¹ : Rˣ) : R) • mk o R r Ti := by
  have h1 : mk o R r Tp - ((r ^ 2 : Rˣ) : R) • mk o R r T0 -
      (((r ^ 2)⁻¹ : Rˣ) : R) • mk o R r Ti = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩)))))
  rw [sub_sub, sub_eq_zero] at h1
  exact h1

/-- **Trivial loop relation** in the stated skein module: the class of the union of a stated
tangle with a trivial loop is `-(q² + q⁻²)` times the class of the tangle, with `q = r²`. -/
theorem mk_loop {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    mk o R r T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
      (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • mk o R r T) := by
  have h1 : mk o R r T' + (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
      (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • mk o R r T = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))))
  exact eq_neg_of_add_eq_zero_left h1

variable (R r)

/-- **An embedding of surfaces with boundary induces a linear map of stated skein modules**:
there is a linear map from the stated skein module of `S` to the stated skein module of `S'` that
sends the class of every stated tangle to the class of its image. -/
theorem exists_linearMap_mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ T : StatedTangle I (I.boundary S) ℤˣ,
        F (mk o R r T) = mk o' R r (T.mapEmbedding h) :=
  exists_lift o R r (fun T => mk o' R r (T.mapEmbedding h))
    (fun _ _ hT => mk_eq_of_isotopic (hT.mapEmbedding h))
    (fun _ _ _ hT => mk_skein (hT.mapEmbedding h))
    (fun _ _ hT => mk_loop (hT.mapEmbedding h))
    (fun _ _ hT => mk_trivialArc (hT.mapEmbedding h))
    (fun _ _ hT => mk_trivialArc_eq_zero
      (hT.imp (fun hT => hT.mapEmbedding h) (fun hT => hT.mapEmbedding h)))
    (fun _ _ _ hT => mk_stateExchange (hT.mapEmbedding h))

end StatedSkein

end Skein
