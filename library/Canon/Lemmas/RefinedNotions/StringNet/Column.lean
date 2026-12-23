import Canon.Lemmas.FurtherTheorems.AnnularNets.Collar
import Canon.Lemmas.RefinedNotions.StringNet.Filling

/-!
# Columns on the collars

On a surface with discs glued to its boundary circles, the collar of every circle holds a rectangle
round a vertical line. It reaches below the circle, but not to the marked point.

## Main definitions

* `RefinedNotions.StringNet.column`: the rectangle.

## Main results

* `RefinedNotions.StringNet.IsFilling.isEmbeddedDisc_column`: it is a disc off the marked points.
-/

namespace RefinedNotions.StringNet

open Set BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t}
  {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A} {ι : S → T} {a : A}

variable (c ι a) in
/-- The rectangle round the vertical line in a collar, from the height `-3` to the height `3 / 4`,
on the surface with the discs. -/
noncomputable def column : ℂ → T :=
  ι ∘ c.map a ∘ patch (1 / 4) (3 / 4) (-3) (3 / 4)

/-- The vertical line of the rectangle. -/
theorem column_half {y : ℝ} :
    column c ι a ⟨1 / 2, (y + 3) * 4 / 15⟩ = ι (c.map a (proj ⟨1 / 2, y⟩)) := by
  refine congrArg (fun x => ι (c.map a x)) ((patch_apply _ _ _ _ _).trans (congrArg proj ?_))
  apply Complex.ext <;> norm_num

/-- The points of the rectangle. -/
theorem exists_of_mem_column {x : T} (hx : x ∈ column c ι a '' unitSquare) :
    ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ y ∈ Icc (-3 : ℝ) (3 / 4), x = ι (c.map a (proj ⟨s, y⟩)) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have := rectMap_mem (x₀ := 1 / 4) (x₁ := 3 / 4) (y₀ := -3) (y₁ := 3 / 4) (by norm_num)
    (by norm_num) hz
  exact ⟨_, this.1, _, this.2, rfl⟩

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {h : A → ℂ → T}

namespace IsFilling

variable (H : IsFilling c τ ι h)
include H

/-- The rectangles are discs off the marked points. -/
theorem isEmbeddedDisc_column (a : A) :
    IsEmbeddedDisc τ (range fun a => h a squareCentre)ᶜ (column c ι a) := by
  refine (H.isSurfaceEmbedding.disc ((c.isSurfaceEmbedding a).disc (isEmbeddedDisc_patch
    (U := univ) (a := 1 / 4) (b := 3 / 4) (s := -3) (t := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) fun _ _ _ _ => mem_univ _))).mono ?_
  rintro _ ⟨x, -, rfl⟩ ⟨b, e⟩
  exact H.apply_ne x b e.symm

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The rectangles on different collars are disjoint. -/
theorem disjoint_column :
    Pairwise fun a b => Disjoint (column c ι a '' unitSquare) (column c ι b '' unitSquare) := by
  refine fun a b hab => disjoint_left.2 ?_
  rintro _ ⟨z, -, rfl⟩ ⟨w, -, e⟩
  exact hab (c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)).1.symm

end IsFilling

end RefinedNotions.StringNet
