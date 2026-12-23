/-
Height changes and disjoint unions of boundary tangles in a thickened surface.
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Skein.Height

/-!
# Layers of boundary tangles

The product of two boundary tangles in a thickened surface `S × ℝ` puts the first above the
second.  This file contains the facts about parametrised tangles that make this product well
defined, associative and unital up to isotopy; they hold for every end locus.

## Main statements

* `Skein.TangleStack.isTangleParam_push`: a boundary tangle pushed along a height change
  `(x, t) ↦ (x, h t)` with positive derivative is a boundary tangle.
* `Skein.TangleStack.isTangleParam_append`: two boundary tangles without a common height form,
  put side by side, a boundary tangle.
* `Skein.TangleStack.isTangleParam_layers`: the two previous facts combined.
* `Skein.TangleStack.isSmoothBandDeformation_push`, `isSmoothBandDeformation_append`,
  `isSmoothBandDeformation_const`, `layers_deformation`: the same for smooth deformations.
* `Skein.TangleStack.bandSystemSet_comp`, `bandEnds_comp`, `bandSystemSet_append`,
  `bandEnds_append`: the sets swept out by the pushed and by the combined systems.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.TangleStack

/-! ### Set identities -/

section Sets

variable {M M' : Type*} {n m : ℕ} (g : M → M') (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)

/-- The annuli of a family composed with a map sweep out the image of the original set. -/
theorem bandSet_comp : bandSet (fun i => g ∘ c i) = g '' bandSet c := by
  ext x
  simp only [bandSet, mem_ofPred_eq, Function.comp_apply, mem_image]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨c i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-- The rectangles of a family composed with a map sweep out the image of the original set. -/
theorem arcBandSet_comp : arcBandSet (fun j => g ∘ a j) = g '' arcBandSet a := by
  simp only [arcBandSet, image_iUnion, image_comp]

/-- The bands of a system composed with a map sweep out the image of the original set. -/
theorem bandSystemSet_comp :
    bandSystemSet (fun i => g ∘ c i) (fun j => g ∘ a j) = g '' bandSystemSet c a := by
  rw [bandSystemSet, bandSystemSet, bandSet_comp, arcBandSet_comp, image_union]

/-- The ends with a given label of a family composed with a map are the images of the original
ends with that label. -/
theorem bandEnds_comp {L : Type*} (σ : Fin m → Bool → L) (l : L) :
    bandEnds (fun j => g ∘ a j) σ l = g '' bandEnds a σ l := by
  ext x
  simp only [bandEnds, mem_ofPred_eq, Function.comp_apply, mem_image]
  constructor
  · rintro ⟨j, s, hs, h1 | h1⟩
    · exact ⟨a j (0, s), ⟨j, s, hs, Or.inl ⟨h1.1, rfl⟩⟩, h1.2⟩
    · exact ⟨a j (1, s), ⟨j, s, hs, Or.inr ⟨h1.1, rfl⟩⟩, h1.2⟩
  · rintro ⟨y, ⟨j, s, hs, h1 | h1⟩, rfl⟩
    · exact ⟨j, s, hs, Or.inl ⟨h1.1, by rw [h1.2]⟩⟩
    · exact ⟨j, s, hs, Or.inr ⟨h1.1, by rw [h1.2]⟩⟩

variable {n' m' : ℕ} (c' : Fin n' → ℝ × ℝ → M) (a' : Fin m' → ℝ × ℝ → M)

/-- The annuli of two families put side by side sweep out the union of the two sets. -/
theorem bandSet_append : bandSet (Fin.append c c') = bandSet c ∪ bandSet c' := by
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, s, t, ht, by rw [Fin.append_left]⟩
    | right i => exact Or.inr ⟨i, s, t, ht, by rw [Fin.append_right]⟩
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd n' i, s, t, ht, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n i, s, t, ht, by rw [Fin.append_right]⟩

/-- The rectangles of two families put side by side sweep out the union of the two sets. -/
theorem arcBandSet_append : arcBandSet (Fin.append a a') = arcBandSet a ∪ arcBandSet a' := by
  ext x
  simp only [arcBandSet, mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, by rwa [Fin.append_left] at hj⟩
    | right j => exact Or.inr ⟨j, by rwa [Fin.append_right] at hj⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd m' j, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd m j, by rwa [Fin.append_right]⟩

/-- The bands of two systems put side by side sweep out the union of the two sets. -/
theorem bandSystemSet_append :
    bandSystemSet (Fin.append c c') (Fin.append a a') =
      bandSystemSet c a ∪ bandSystemSet c' a' := by
  rw [bandSystemSet, bandSystemSet, bandSystemSet, bandSet_append, arcBandSet_append,
    union_union_union_comm]

/-- The ends with a given label of two families put side by side are the union of the ends with
that label of the two families. -/
theorem bandEnds_append {L : Type*} (σ : Fin m → Bool → L) (σ' : Fin m' → Bool → L) (l : L) :
    bandEnds (Fin.append a a') (Fin.append σ σ') l = bandEnds a σ l ∪ bandEnds a' σ' l := by
  ext x
  simp only [bandEnds, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨j, s, hs, hj⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, s, hs, by simpa only [Fin.append_left] using hj⟩
    | right j => exact Or.inr ⟨j, s, hs, by simpa only [Fin.append_right] using hj⟩
  · rintro (⟨j, s, hs, hj⟩ | ⟨j, s, hs, hj⟩)
    · exact ⟨Fin.castAdd m' j, s, hs, by simpa only [Fin.append_left] using hj⟩
    · exact ⟨Fin.natAdd m j, s, hs, by simpa only [Fin.append_right] using hj⟩

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The rectangle `[0, 1] × [-1, 1]` has unique differentials at each of its points. -/
theorem uniqueMDiffOn_bandRect : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
  uniqueMDiffOn_iff_uniqueDiffOn.2
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))

/-- A point of `S × ℝ` is a boundary point exactly when its first coordinate is a boundary point
of `S`. -/
theorem mem_boundary_prod_real_iff {p : S × ℝ} :
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 ∈ I.boundary S := by
  rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, mem_compl_iff,
    mem_compl_iff, Height.mem_interior_prod_real_iff]

/-- A height change preserves the boundary of `S × ℝ`. -/
theorem prodMap_id_mem_boundary_iff {h : ℝ → ℝ} {p : S × ℝ} :
    Prod.map (id : S → S) h p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [mem_boundary_prod_real_iff, mem_boundary_prod_real_iff]
  rfl

/-! ### A height change of a tangle is a tangle -/

section Push

variable {n m : ℕ} {h : ℝ → ℝ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A height change with nonvanishing derivative keeps the differential, along the rectangle, of
a map from the rectangle into `S × ℝ` injective. -/
theorem injective_mfderivWithin_push {f : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f bandRect p))
    (hh : DifferentiableAt ℝ h (f p).2) (hd : deriv h (f p).2 ≠ 0) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) h ∘ f) bandRect p) := by
  have h1 : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) h)
      (f p) :=
    (mdifferentiableAt_id (I := I)).prodMap' hh.mdifferentiableAt
  rw [mfderiv_comp_mfderivWithin p h1 hf (uniqueMDiffOn_bandRect p hp)]
  exact (Height.injective_mfderiv_prodMap_id hh hd).comp hinj

/-- A family of embedded annuli in `S × ℝ`, pushed along a height change with positive
derivative, is a family of embedded annuli. -/
theorem isBandFamily_push (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map (id : S → S) h ∘ c i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hinj : Function.Injective (Prod.map (id : S → S) h) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨fun i => (Height.contMDiff_prodMap_id hh).comp (h1 i), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
  · simp only [Function.comp_apply, h2 i s t]
  · exact Height.injective_mfderiv_prodMap_id_comp
      ((h1 i).mdifferentiableAt (by simp)) (h3 i s t ht) (hdiff _) (hd _).ne'
  · exact h4 i j s t s' t' ht ht' (hinj heq)
  · exact Height.prodMap_id_mem_interior_iff.2 (h5 i s t ht)

/-- A system of bands in `S × ℝ`, pushed along a height change with positive derivative, is a
system of bands. -/
theorem isBandSystem_push (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map (id : S → S) h ∘ c i)
      (fun j => Prod.map (id : S → S) h ∘ a j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hinj : Function.Injective (Prod.map (id : S → S) h) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨isBandFamily_push h1 hh hd, fun j => (Height.contMDiff_prodMap_id hh).comp_contMDiffOn
    (h2 j), fun j p hp => ?_, fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (hinj heq),
    fun j p hp => ?_, ?_⟩
  · exact injective_mfderivWithin_push hp (((h2 j).mdifferentiableOn (by simp)) p hp)
      (h3 j p hp) (hdiff _) (hd _).ne'
  · exact prodMap_id_mem_boundary_iff.trans (h5 j p hp)
  · rw [bandSet_comp, arcBandSet_comp]
    exact (disjoint_image_iff hinj).2 h6

/-- A boundary tangle with end locus `X`, pushed along a height change with positive derivative,
is a boundary tangle with end locus `X`. -/
theorem isTangleParam_push {X : Set S} (hc : IsTangleParam I X c a) (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsTangleParam I X (fun i => Prod.map (id : S → S) h ∘ c i)
      (fun j => Prod.map (id : S → S) h ∘ a j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hmono : StrictMono h := strictMono_of_deriv_pos hd
  refine ⟨isBandSystem_push h1 hh hd, fun j t ht s hs => h2 j t ht s hs,
    fun j t ht => hmono.comp_strictMonoOn (h3 j t ht), ?_⟩
  rw [bandSystemSet_comp]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
  rw [h4 p hp q hq (prodMap_id_mem_boundary_iff.1 hpb) (prodMap_id_mem_boundary_iff.1 hqb) hpq
    (hmono.injective hheight)]

end Push

/-! ### The union of two disjoint tangles is a tangle -/

section Union

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}

/-- Two families of embedded annuli that sweep out disjoint sets form, put side by side, a
family of embedded annuli. -/
theorem isBandFamily_append (hc : IsBandFamily J c) (hc' : IsBandFamily J c')
    (hdisj : Disjoint (bandSet c) (bandSet c')) : IsBandFamily J (Fin.append c c') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hc'
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h1 i
    | right i => rw [Fin.append_right]; exact h1' i
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h2 i
    | right i => rw [Fin.append_right]; exact h2' i
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h3 i
    | right i => rw [Fin.append_right]; exact h3' i
  · intro s t s' t' ht ht' heq
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at heq
        obtain ⟨rfl, h⟩ := h4 i j s t s' t' ht ht' heq
        exact ⟨rfl, h⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right] at heq
        exact absurd heq fun h => disjoint_left.1 hdisj ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', h.symm⟩
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left] at heq
        exact absurd heq fun h => disjoint_left.1 hdisj ⟨j, s', t', ht', rfl⟩ ⟨i, s, t, ht, h⟩
      | right j =>
        rw [Fin.append_right, Fin.append_right] at heq
        obtain ⟨rfl, h⟩ := h4' i j s t s' t' ht ht' heq
        exact ⟨rfl, h⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h5 i
    | right i => rw [Fin.append_right]; exact h5' i

/-- Two systems of bands that sweep out disjoint sets form, put side by side, a system of
bands. -/
theorem isBandSystem_append (hc : IsBandSystem J c a) (hc' : IsBandSystem J c' a')
    (hdisj : Disjoint (bandSystemSet c a) (bandSystemSet c' a')) :
    IsBandSystem J (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hc'
  have d11 : Disjoint (bandSet c) (bandSet c') :=
    hdisj.mono subset_union_left subset_union_left
  have d12 : Disjoint (bandSet c) (arcBandSet a') :=
    hdisj.mono subset_union_left subset_union_right
  have d21 : Disjoint (arcBandSet a) (bandSet c') :=
    hdisj.mono subset_union_right subset_union_left
  have d22 : Disjoint (arcBandSet a) (arcBandSet a') :=
    hdisj.mono subset_union_right subset_union_right
  refine ⟨isBandFamily_append h1 h1' d11, fun j => ?_, fun j => ?_, fun j j' => ?_, fun j => ?_,
    ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h2 j
    | right j => rw [Fin.append_right]; exact h2' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · intro p hp p' hp' heq
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_left, Fin.append_left] at heq
        obtain ⟨rfl, h⟩ := h4 j j' p hp p' hp' heq
        exact ⟨rfl, h⟩
      | right j' =>
        rw [Fin.append_left, Fin.append_right] at heq
        exact absurd heq fun h => disjoint_left.1 d22 (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
          (mem_iUnion.2 ⟨j', p', hp', h.symm⟩)
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_right, Fin.append_left] at heq
        exact absurd heq fun h => disjoint_left.1 d22 (mem_iUnion.2 ⟨j', p', hp', rfl⟩)
          (mem_iUnion.2 ⟨j, p, hp, h⟩)
      | right j' =>
        rw [Fin.append_right, Fin.append_right] at heq
        obtain ⟨rfl, h⟩ := h4' j j' p hp p' hp' heq
        exact ⟨rfl, h⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h5 j
    | right j => rw [Fin.append_right]; exact h5' j
  · rw [bandSet_append, arcBandSet_append]
    exact (h6.union_right d12).union_left (d21.symm.union_right h6')

end Union

section UnionTangle

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- Two boundary tangles with end locus `X` such that no point of the first has the same height
as a point of the second form, put side by side, a boundary tangle with end locus `X`. -/
theorem isTangleParam_append {X : Set S} (hc : IsTangleParam I X c a)
    (hc' : IsTangleParam I X c' a')
    (hsep : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c' a', p.2 ≠ q.2) :
    IsTangleParam I X (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨h1', h2', h3', h4'⟩ := hc'
  have hdisj : Disjoint (bandSystemSet c a) (bandSystemSet c' a') :=
    disjoint_left.2 fun p hp hp' => hsep p hp p hp' rfl
  refine ⟨isBandSystem_append h1 h1' hdisj, fun j => ?_, fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h2 j
    | right j => rw [Fin.append_right]; exact h2' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · rw [bandSystemSet_append]
    rintro p (hp | hp) q (hq | hq) hpb hqb hpq hheight
    · exact h4 p hp q hq hpb hqb hpq hheight
    · exact absurd hheight (hsep p hp q hq)
    · exact absurd hheight.symm (hsep q hq p hp)
    · exact h4' p hp q hq hpb hqb hpq hheight

end UnionTangle

/-! ### Smooth deformations -/

section Deformation

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m n' m' : ℕ}

/-- A system of bands, repeated for every value of the parameter, is a smooth deformation. -/
theorem isSmoothBandDeformation_const {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (hc : IsBandSystem J c a) : IsSmoothBandDeformation J (fun _ => c) (fun _ => a) := by
  refine ⟨fun i => (hc.1.1 i).comp contDiff_snd.contMDiff, fun j => ?_⟩
  exact (hc.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2

/-- Two smooth deformations of systems of bands, put side by side, form a smooth
deformation. -/
theorem isSmoothBandDeformation_append {c : ℝ → Fin n → ℝ × ℝ → M} {a : ℝ → Fin m → ℝ × ℝ → M}
    {c' : ℝ → Fin n' → ℝ × ℝ → M} {a' : ℝ → Fin m' → ℝ × ℝ → M}
    (h : IsSmoothBandDeformation J c a) (h' : IsSmoothBandDeformation J c' a') :
    IsSmoothBandDeformation J (fun u => Fin.append (c u) (c' u))
      (fun u => Fin.append (a u) (a' u)) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact h.1 i
    | right i => simp only [Fin.append_right]; exact h'.1 i
  · induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact h.2 j
    | right j => simp only [Fin.append_right]; exact h'.2 j

end Deformation

section DeformationPush

variable {n m : ℕ}

/-- A smooth deformation of systems of bands in `S × ℝ`, pushed at each time `u` along the height
change `Hf u` of a jointly smooth family, is a smooth deformation. -/
theorem isSmoothBandDeformation_push {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    {Hf : ℝ → ℝ → ℝ} (hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => Hf q.1 q.2) :
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ))
      (fun u i => Prod.map (id : S → S) (Hf u) ∘ c u i)
      (fun u j => Prod.map (id : S → S) (Hf u) ∘ a u j) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Height.contMDiff_family_vector (H := fun q : ℝ × ℝ => Hf q.1 q.2) hH (h.1 i)
  · have h1 := h.2 j
    refine ContMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn h1) ?_
    exact hH.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space
      contDiff_fst.contMDiff.contMDiffOn (contMDiff_snd.comp_contMDiffOn h1))

end DeformationPush

/-! ### Layers -/

section Layers

variable {X : Set S} {n₁ m₁ n₂ m₂ : ℕ}

/-- The empty system is a boundary tangle. -/
theorem isTangleParam_empty {X : Set S} :
    IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun j : Fin 0 => j.elim0) := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) = ∅ := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  have ha : arcBandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → S × ℝ)) = ∅ := by
    simp [arcBandSet]
  refine ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    ?_⟩, fun j => j.elim0, fun j => j.elim0, ?_⟩
  · rw [hb]
    exact empty_disjoint _
  · rw [bandSystemSet, hb, ha, union_empty]
    intro p hp
    exact absurd hp (notMem_empty p)

/-- Two boundary tangles pushed along two height changes with positive derivative, such that
after the push no point of the first has the height of a point of the second, form a boundary
tangle. -/
theorem isTangleParam_layers {c₁ : Fin n₁ → ℝ × ℝ → S × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S × ℝ}
    {c₂ : Fin n₂ → ℝ × ℝ → S × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S × ℝ}
    (hc₁ : IsTangleParam I X c₁ a₁) (hc₂ : IsTangleParam I X c₂ a₂) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hd₁ : ∀ t, 0 < deriv h₁ t) (hh₂ : ContDiff ℝ ∞ h₂)
    (hd₂ : ∀ t, 0 < deriv h₂ t)
    (hsep : ∀ p ∈ bandSystemSet c₁ a₁, ∀ q ∈ bandSystemSet c₂ a₂, h₁ p.2 ≠ h₂ q.2) :
    IsTangleParam I X
      (Fin.append (fun i => Prod.map (id : S → S) h₁ ∘ c₁ i)
        (fun i => Prod.map (id : S → S) h₂ ∘ c₂ i))
      (Fin.append (fun j => Prod.map (id : S → S) h₁ ∘ a₁ j)
        (fun j => Prod.map (id : S → S) h₂ ∘ a₂ j)) := by
  refine isTangleParam_append (isTangleParam_push hc₁ hh₁ hd₁) (isTangleParam_push hc₂ hh₂ hd₂) ?_
  rw [bandSystemSet_comp, bandSystemSet_comp]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact hsep p hp q hq

/-- Two smooth deformations of boundary tangles, pushed at each time along height changes from
two jointly smooth families with positive derivative, such that at each time of `[0, 1]` no point
of the first has, after the push, the height of a point of the second, form a smooth deformation
of boundary tangles. -/
theorem layers_deformation {c₁ : ℝ → Fin n₁ → ℝ × ℝ → S × ℝ} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → S × ℝ}
    {c₂ : ℝ → Fin n₂ → ℝ × ℝ → S × ℝ} {a₂ : ℝ → Fin m₂ → ℝ × ℝ → S × ℝ}
    (hs₁ : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c₁ a₁)
    (ht₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c₁ u) (a₁ u))
    (hs₂ : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c₂ a₂)
    (ht₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c₂ u) (a₂ u)) {H₁ H₂ : ℝ → ℝ → ℝ}
    (hH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2) (hd₁ : ∀ u t, 0 < deriv (H₁ u) t)
    (hH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2) (hd₂ : ∀ u t, 0 < deriv (H₂ u) t)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c₁ u) (a₁ u),
      ∀ q ∈ bandSystemSet (c₂ u) (a₂ u), H₁ u p.2 ≠ H₂ u q.2) :
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ))
        (fun u => Fin.append (fun i => Prod.map (id : S → S) (H₁ u) ∘ c₁ u i)
          (fun i => Prod.map (id : S → S) (H₂ u) ∘ c₂ u i))
        (fun u => Fin.append (fun j => Prod.map (id : S → S) (H₁ u) ∘ a₁ u j)
          (fun j => Prod.map (id : S → S) (H₂ u) ∘ a₂ u j)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X
        (Fin.append (fun i => Prod.map (id : S → S) (H₁ u) ∘ c₁ u i)
          (fun i => Prod.map (id : S → S) (H₂ u) ∘ c₂ u i))
        (Fin.append (fun j => Prod.map (id : S → S) (H₁ u) ∘ a₁ u j)
          (fun j => Prod.map (id : S → S) (H₂ u) ∘ a₂ u j)) := by
  have hsm : ∀ {Hf : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : ℝ × ℝ => Hf q.1 q.2) →
      ∀ u, ContDiff ℝ ∞ (Hf u) := fun hH u => hH.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨isSmoothBandDeformation_append (isSmoothBandDeformation_push hs₁ hH₁)
    (isSmoothBandDeformation_push hs₂ hH₂), fun u hu => isTangleParam_layers (ht₁ u hu) (ht₂ u hu)
      (hsm hH₁ u) (hd₁ u) (hsm hH₂ u) (hd₂ u) (hsep u hu)⟩

end Layers

/-! ### Stated tangles: layers and isotopies -/

section Stated

variable {X : Set S} {L : Type*}

/-- The empty set, with no ends, is a stated boundary tangle. -/
theorem isStatedTangle_empty :
    IsStatedTangle I X L (∅ : Set (S × ℝ)) (fun _ => (∅ : Set (S × ℝ))) := by
  refine ⟨0, 0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, isTangleParam_empty, ?_, ?_⟩
  · ext x
    simp only [bandSystemSet, bandSet, arcBandSet, mem_empty_iff_false, mem_union, mem_ofPred_eq,
      mem_iUnion, false_iff, not_or, not_exists]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  · funext l
    ext x
    simp only [bandEnds, mem_empty_iff_false, mem_ofPred_eq, false_iff, not_exists]
    exact fun j => j.elim0

/-- Two stated boundary tangles pushed along two height changes with positive derivative and
without a common value form a stated boundary tangle; the ends keep their labels. -/
theorem isStatedTangle_layers {B₁ B₂ : Set (S × ℝ)} {e₁ e₂ : L → Set (S × ℝ)}
    (h₁ : IsStatedTangle I X L B₁ e₁) (h₂ : IsStatedTangle I X L B₂ e₂) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ t, 0 < deriv g₁ t) (hg₂ : ContDiff ℝ ∞ g₂)
    (hd₂ : ∀ t, 0 < deriv g₂ t) (hsep : ∀ s t, g₁ s ≠ g₂ t) :
    IsStatedTangle I X L (Prod.map (id : S → S) g₁ '' B₁ ∪ Prod.map (id : S → S) g₂ '' B₂)
      (fun l => Prod.map (id : S → S) g₁ '' e₁ l ∪ Prod.map (id : S → S) g₂ '' e₂ l) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, rfl, rfl⟩ := h₁
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, rfl, rfl⟩ := h₂
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂,
    isTangleParam_layers ht₁ ht₂ hg₁ hd₁ hg₂ hd₂ fun p _ q _ => hsep p.2 q.2, ?_, ?_⟩
  · rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp]
  · funext l
    rw [bandEnds_append, bandEnds_comp, bandEnds_comp]

/-- A stated boundary tangle is isotopic to itself, by the constant deformation. -/
theorem isotopic_refl (T : StatedTangle I X L) : T.IsotopicB T := by
  obtain ⟨n, m, c, a, σ, ht, hB, he⟩ := T.2
  exact ⟨n, m, fun _ => c, fun _ => a, σ, isSmoothBandDeformation_const ht.1, fun _ _ => ht,
    Prod.ext hB he, Prod.ext hB he⟩

/-- Isotopies of two stated boundary tangles combine to an isotopy of their layered unions, for
two height changes with positive derivative and without a common value. -/
theorem isotopic_layers {T₁ T₁' T₂ T₂' : StatedTangle I X L} (h₁ : T₁.IsotopicB T₁')
    (h₂ : T₂.IsotopicB T₂') {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hd₁ : ∀ t, 0 < deriv g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hd₂ : ∀ t, 0 < deriv g₂ t) (hsep : ∀ s t, g₁ s ≠ g₂ t)
    (U U' : StatedTangle I X L)
    (hU : U.1 = (Prod.map (id : S → S) g₁ '' T₁.1.1 ∪ Prod.map (id : S → S) g₂ '' T₂.1.1,
      fun l => Prod.map (id : S → S) g₁ '' T₁.1.2 l ∪ Prod.map (id : S → S) g₂ '' T₂.1.2 l))
    (hU' : U'.1 = (Prod.map (id : S → S) g₁ '' T₁'.1.1 ∪ Prod.map (id : S → S) g₂ '' T₂'.1.1,
      fun l => Prod.map (id : S → S) g₁ '' T₁'.1.2 l ∪ Prod.map (id : S → S) g₂ '' T₂'.1.2 l)) :
    U.IsotopicB U' := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hs₁, ht₁, e₁, e₁'⟩ := h₁
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, hs₂, ht₂, e₂, e₂'⟩ := h₂
  have hc₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₁ q.2 := hg₁.comp contDiff_snd
  have hc₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => g₂ q.2 := hg₂.comp contDiff_snd
  obtain ⟨hs, ht⟩ := layers_deformation (H₁ := fun _ => g₁) (H₂ := fun _ => g₂) hs₁ ht₁ hs₂ ht₂
    hc₁ (fun _ => hd₁) hc₂ (fun _ => hd₂) fun _ _ p _ q _ => hsep p.2 q.2
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂, hs, ht, ?_, ?_⟩
  · rw [hU, e₁, e₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp]
    · simp only [bandEnds_append, bandEnds_comp]
  · rw [hU', e₁', e₂']
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp]
    · simp only [bandEnds_append, bandEnds_comp]

/-- Moving a stated boundary tangle along a jointly smooth family of height changes with
positive derivative is an isotopy from its push along the first height change to its push along
the last. -/
theorem isotopic_push (T U U' : StatedTangle I X L) {Hf : ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => Hf q.1 q.2) (hd : ∀ u t, 0 < deriv (Hf u) t)
    (hU : U.1 = (Prod.map (id : S → S) (Hf 0) '' T.1.1,
      fun l => Prod.map (id : S → S) (Hf 0) '' T.1.2 l))
    (hU' : U'.1 = (Prod.map (id : S → S) (Hf 1) '' T.1.1,
      fun l => Prod.map (id : S → S) (Hf 1) '' T.1.2 l)) :
    U.IsotopicB U' := by
  obtain ⟨n, m, c, a, σ, ht, hB, he⟩ := T.2
  have hsm : ∀ u, ContDiff ℝ ∞ (Hf u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨n, m, fun u i => Prod.map (id : S → S) (Hf u) ∘ c i,
    fun u j => Prod.map (id : S → S) (Hf u) ∘ a j, σ,
    isSmoothBandDeformation_push (isSmoothBandDeformation_const ht.1) hH,
    fun u _ => isTangleParam_push ht (hsm u) (hd u), ?_, ?_⟩
  · rw [hU, hB, he]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_comp]
    · simp only [bandEnds_comp]
  · rw [hU', hB, he]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_comp]
    · simp only [bandEnds_comp]

/-- Stacking three stated boundary tangles in the two possible orders gives isotopic tangles: the
three layers are moved by the height changes `Height.assocTop`, `Height.assocMid` and
`Height.assocBot`. -/
theorem isotopic_assoc (T₁ T₂ T₃ U U' : StatedTangle I X L)
    (hU : U.1 = (Prod.map (id : S → S) Height.up ''
        (Prod.map (id : S → S) Height.up '' T₁.1.1 ∪ Prod.map (id : S → S) Height.down '' T₂.1.1) ∪
          Prod.map (id : S → S) Height.down '' T₃.1.1,
      fun l => Prod.map (id : S → S) Height.up ''
        (Prod.map (id : S → S) Height.up '' T₁.1.2 l ∪
          Prod.map (id : S → S) Height.down '' T₂.1.2 l) ∪
          Prod.map (id : S → S) Height.down '' T₃.1.2 l))
    (hU' : U'.1 = (Prod.map (id : S → S) Height.up '' T₁.1.1 ∪
        Prod.map (id : S → S) Height.down ''
          (Prod.map (id : S → S) Height.up '' T₂.1.1 ∪
            Prod.map (id : S → S) Height.down '' T₃.1.1),
      fun l => Prod.map (id : S → S) Height.up '' T₁.1.2 l ∪
        Prod.map (id : S → S) Height.down ''
          (Prod.map (id : S → S) Height.up '' T₂.1.2 l ∪
            Prod.map (id : S → S) Height.down '' T₃.1.2 l))) :
    U.IsotopicB U' := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  obtain ⟨n₃, m₃, c₃, a₃, σ₃, ht₃, hB₃, he₃⟩ := T₃.2
  obtain ⟨hs₂₃, ht₂₃⟩ := layers_deformation (H₁ := Height.assocMid) (H₂ := Height.assocBot)
    (isSmoothBandDeformation_const ht₂.1) (fun _ _ => ht₂) (isSmoothBandDeformation_const ht₃.1)
    (fun _ _ => ht₃) Height.contDiff_assocMid Height.deriv_assocMid_pos Height.contDiff_assocBot
    Height.deriv_assocBot_pos fun u _ p _ q _ => Height.assocMid_ne_assocBot u p.2 q.2
  obtain ⟨hs, ht⟩ := layers_deformation (H₁ := Height.assocTop) (H₂ := fun _ => id)
    (isSmoothBandDeformation_const ht₁.1) (fun _ _ => ht₁) hs₂₃ ht₂₃ Height.contDiff_assocTop
    Height.deriv_assocTop_pos contDiff_snd (fun _ => Height.deriv_id_pos) (by
      intro u _ p _ q hq
      rw [bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp] at hq
      rcases hq with ⟨q', _, rfl⟩ | ⟨q', _, rfl⟩
      · exact Height.assocTop_ne_assocMid u p.2 q'.2
      · exact Height.assocTop_ne_assocBot u p.2 q'.2)
  have e0t : Height.assocTop 0 = Height.up ∘ Height.up := funext Height.assocTop_zero
  have e0m : Height.assocMid 0 = Height.up ∘ Height.down := funext Height.assocMid_zero
  have e0b : Height.assocBot 0 = Height.down := funext Height.assocBot_zero
  have e1t : Height.assocTop 1 = Height.up := funext Height.assocTop_one
  have e1m : Height.assocMid 1 = Height.down ∘ Height.up := funext Height.assocMid_one
  have e1b : Height.assocBot 1 = Height.down ∘ Height.down := funext Height.assocBot_one
  have hcomp : ∀ f g : ℝ → ℝ, Prod.map (id : S → S) (f ∘ g) =
      Prod.map (id : S → S) f ∘ Prod.map (id : S → S) g := fun f g => by
    rw [Prod.map_comp_map, Function.id_comp]
  refine ⟨n₁ + (n₂ + n₃), m₁ + (m₂ + m₃), _, _, Fin.append σ₁ (Fin.append σ₂ σ₃), hs, ht, ?_, ?_⟩
  · rw [hU, hB₁, hB₂, hB₃, he₁, he₂, he₃]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e0t, e0m, e0b, hcomp, image_comp,
        image_union, Prod.map_id, image_id, union_assoc]
    · simp only [bandEnds_append, bandEnds_comp, e0t, e0m, e0b, hcomp, image_comp,
        image_union, Prod.map_id, image_id, union_assoc]
  · rw [hU', hB₁, hB₂, hB₃, he₁, he₂, he₃]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append, bandSystemSet_comp, e1t, e1m, e1b, hcomp, image_comp,
        image_union, Prod.map_id, image_id]
    · simp only [bandEnds_append, bandEnds_comp, e1t, e1m, e1b, hcomp, image_comp,
        image_union, Prod.map_id, image_id]

end Stated

end Skein.TangleStack
