/-
Stacking of band families in a thickened surface.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.Height

/-!
# Stacking band families

Two families of bands in a thickened surface `F × ℝ` are stacked by pushing the first one to
positive heights, the second one to negative heights, and putting them together.  This file
proves, for the band families of `Skein.IsBandFamily`, the two facts behind this construction and
the corresponding identities for the sets swept out.

## Main statements

* `Skein.bandSet_comp`, `Skein.bandSet_append`: the set swept out by a family of bands composed
  with a map, and by two families put together.
* `Skein.IsBandFamily.append`: two band families whose sets do not meet form a band family.
* `Skein.IsBandFamily.prodMap_id`: a height change `(x, t) ↦ (x, h t)` with positive derivative
  carries a band family in `F × ℝ` to a band family.
* `Skein.IsBandFamily.stack`: the stack of two band families is a band family.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Sets

variable {M : Type*}

/-- The set swept out by the composites `g ∘ b i` is the image under `g` of the set swept out by
the bands `b i`. -/
theorem bandSet_comp {N : Type*} (g : M → N) {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i p => g (b i p)) = g '' bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

/-- The set swept out by two families of bands put together is the union of the two sets. -/
theorem bandSet_append {n n' : ℕ} (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    bandSet (Fin.append b b') = bandSet b ∪ bandSet b' := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, s, t, ht, by rw [Fin.append_left]⟩
    | right j => exact Or.inr ⟨j, s, t, ht, by rw [Fin.append_right]⟩
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd n' i, s, t, ht, by rw [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n j, s, t, ht, by rw [Fin.append_right]⟩

/-- A point of a band of a family lies in the set swept out by the family. -/
theorem mem_bandSet {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i : Fin n) {s t : ℝ} (ht : |t| ≤ 1) :
    b i (s, t) ∈ bandSet b :=
  ⟨i, s, t, ht, rfl⟩

/-- The set swept out by the stack of two families of bands is the union of the first set pushed
up and the second set pushed down. -/
theorem bandSet_stack {F : Type*} {n n' : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ)
    (b' : Fin n' → ℝ × ℝ → F × ℝ) :
    bandSet (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) =
      Prod.map id Height.up '' bandSet b ∪ Prod.map id Height.down '' bandSet b' := by
  rw [bandSet_append]
  exact congrArg₂ _ (bandSet_comp (Prod.map id Height.up) b)
    (bandSet_comp (Prod.map id Height.down) b')

end Sets

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two families of pairwise disjoint embedded annuli whose sets do not meet form together a
family of pairwise disjoint embedded annuli. -/
theorem IsBandFamily.append {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') (hd : Disjoint (bandSet b) (bandSet b')) :
    IsBandFamily I (Fin.append b b') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hb'
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h1 i
    | right j => rw [Fin.append_right]; exact h1' j
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h2 i
    | right j => rw [Fin.append_right]; exact h2' j
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h3 i
    | right j => rw [Fin.append_right]; exact h3' j
  · intro s t s' t' ht ht' he
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at he
        obtain ⟨rfl, h⟩ := h4 i j s t s' t' ht ht' he
        exact ⟨rfl, h⟩
      | right j =>
        rw [Fin.append_left, Fin.append_right] at he
        exact (Set.disjoint_left.1 hd (mem_bandSet b i ht) (he ▸ mem_bandSet b' j ht')).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_right, Fin.append_left] at he
        exact (Set.disjoint_left.1 hd (he ▸ mem_bandSet b j ht') (mem_bandSet b' i ht)).elim
      | right j =>
        rw [Fin.append_right, Fin.append_right] at he
        obtain ⟨rfl, h⟩ := h4' i j s t s' t' ht ht' he
        exact ⟨rfl, h⟩
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact h5 i
    | right j => rw [Fin.append_right]; exact h5' j

end General

section Thickened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A height change `(x, t) ↦ (x, h t)` by a smooth function with positive derivative carries a
family of pairwise disjoint embedded annuli in `F × ℝ` to such a family. -/
theorem IsBandFamily.prodMap_id {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => ((b i p).1, h (b i p).2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hinj : Function.Injective h := Height.injective_of_deriv_pos hd
  refine ⟨fun i => Height.contMDiff_prodMap_id_comp hh (h1 i), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' he => ?_, fun i s t ht => ?_⟩
  · simp only [h2 i s t]
  · exact Height.injective_mfderiv_prodMap_id_comp ((h1 i).mdifferentiableAt (by simp))
      (h3 i s t ht) (hh.differentiable (by simp)).differentiableAt (hd _).ne'
  · have he2 := Prod.ext_iff.1 he
    exact h4 i j s t s' t' ht ht' (Prod.ext he2.1 (hinj he2.2))
  · exact (Height.prodMap_id_mem_interior_iff (h := h) (p := b i (s, t))).2 (h5 i s t ht)

/-- Two band families in `F × ℝ`, pushed by two height changes without a common value, form a band
family together. -/
theorem IsBandFamily.append_prodMap_id {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') {h h' : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (hh' : ContDiff ℝ ∞ h') (hd' : ∀ t, 0 < deriv h' t)
    (hne : ∀ s t, h s ≠ h' t) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => ((b i p).1, h (b i p).2)) fun i p => ((b' i p).1, h' (b' i p).2)) := by
  refine (hb.prodMap_id hh hd).append (hb'.prodMap_id hh' hd') ?_
  rw [Set.disjoint_left]
  rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
  exact hne _ _ (congrArg Prod.snd he).symm

/-- The stack of two band families in `F × ℝ` is a band family: the first family pushed to
positive heights by `Skein.Height.up` together with the second family pushed to negative heights
by `Skein.Height.down`. -/
theorem IsBandFamily.stack {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) :=
  hb.append_prodMap_id hb' Height.contDiff_up Height.deriv_up_pos Height.contDiff_down
    Height.deriv_down_pos Height.up_ne_down

end Thickened

end Skein
