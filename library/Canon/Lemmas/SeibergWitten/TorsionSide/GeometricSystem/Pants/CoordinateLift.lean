/-
Coordinates in the circle times the plane less two points give the pair of pants times a circle.
-/
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Piece
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lifting coordinates to the pair of pants times a circle

A piece which is the circle times the plane less `0` and `1` in coordinates is the pair of pants
times a circle, preserving orientation if the circle is inverted when need be.

## Main definitions

* `SeibergWitten.TorsionSide.fibreFlip`, `SeibergWitten.TorsionSide.circleFlip`: the inversions.

## Main results

* `SeibergWitten.TorsionSide.Pants.exists_diffeomorph_of_range`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The possible inversion of the circle, on the circle times the plane. -/
def fibreFlip (ε : Bool) : C(Circle × ℂ, Circle × ℂ) :=
  ⟨fun q => (bif ε then q.1⁻¹ else q.1, q.2), by
    cases ε
    exacts [continuous_id, continuous_fst.inv.prodMk continuous_snd]⟩

/-- The possible inversion of the circle as a diffeomorphism. -/
def circleFlip (ε : Bool) : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun z := bif ε then z⁻¹ else z
  invFun z := bif ε then z⁻¹ else z
  left_inv z := by cases ε <;> simp
  right_inv z := by cases ε <;> simp
  contMDiff_toFun := by
    cases ε
    exacts [contMDiff_id, contMDiff_inv (𝓡 1) ∞]
  contMDiff_invFun := by
    cases ε
    exacts [contMDiff_id, contMDiff_inv (𝓡 1) ∞]

/-- The flip is smooth, as is its inverse. -/
theorem isLocalDiffeomorph_fibreFlip (ε : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fibreFlip ε) :=
  (circleFlip ε).isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph

/-- The circle times the plane less two points is connected. -/
private theorem isPreconnected_circle_prod_compl (a b : ℂ) :
    IsPreconnected {q : Circle × ℂ | q.2 ≠ a ∧ q.2 ≠ b} := by
  have h : IsPreconnected ({a, b} : Set ℂ)ᶜ :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
      ((finite_singleton b).insert a).countable).isConnected.isPreconnected
  rw [show {q : Circle × ℂ | q.2 ≠ a ∧ q.2 ≠ b} = univ ×ˢ ({a, b} : Set ℂ)ᶜ by
    ext q; simp [not_or]]
  exact isPreconnected_univ.prod h

namespace Pants

/-- **Coordinates onto those of the piece** give, after the inversion of the fibre if need be, an
orientation preserving diffeomorphism with the piece. -/
theorem exists_diffeomorph_of_range {E : TorusManifold} (g : E.carrier → Circle × ℂ)
    (hg : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g) (hinj : Function.Injective g)
    (hrange : range g = {q | q.2 ≠ 0 ∧ q.2 ≠ 1}) :
    ∃ (ε : Bool) (D : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ piece.carrier),
      E.orientation.Preserves piece.orientation D ∧ ∀ x, plane (D x) = fibreFlip ε (g x) := by
  have hgd : ∀ ε, IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fibreFlip ε ∘ g) := fun ε =>
    (isLocalDiffeomorph_fibreFlip ε).comp' hg
  have hfl : ∀ ε q, fibreFlip ε (fibreFlip ε q) = q := fun ε q => by
    cases ε <;> simp [fibreFlip]
  have hlift : ∀ ε, ∃ D : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ piece.carrier,
      ∀ x, plane (D x) = fibreFlip ε (g x) := fun ε => by
    let g' : C(E.carrier, Circle × ℂ) := ⟨fibreFlip ε ∘ g, (hgd ε).contMDiff.continuous⟩
    have hmem : ∀ x, g' x ∈ range plane := fun x => range_plane.ge
      (hrange.le (mem_range_self x) : (g x).2 ≠ 0 ∧ (g x).2 ≠ 1)
    let f := liftThrough isOpenEmbedding_plane.isEmbedding g' hmem
    have hf : ∀ x, plane (f x) = g' x := fun x =>
      congrArg (fun h : C(E.carrier, Circle × ℂ) => h x)
        (comp_liftThrough isOpenEmbedding_plane.isEmbedding g' hmem)
    have hfd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
      isLocalDiffeomorph_of_comp_left f.continuous isLocalDiffeomorph_plane
        (by rw [show plane ∘ f = fibreFlip ε ∘ g from funext hf]; exact hgd ε)
    have hbij : Function.Bijective f := by
      refine ⟨fun x y h => hinj ?_, fun y => ?_⟩
      · have h' := congrArg plane h
        rw [hf, hf] at h'
        exact ((hfl ε _).symm.trans (congrArg (fibreFlip ε) h')).trans (hfl ε _)
      · have hy : plane y ∈ {q : Circle × ℂ | q.2 ≠ 0 ∧ q.2 ≠ 1} :=
          range_plane.le (mem_range_self (f := ⇑plane) y)
        obtain ⟨x, hx⟩ := hrange.ge
          (show (fibreFlip ε (plane y)).2 ≠ 0 ∧ (fibreFlip ε (plane y)).2 ≠ 1 from hy)
        exact ⟨x, injective_plane ((hf x).trans ((congrArg (fibreFlip ε) hx).trans (hfl ε _)))⟩
    exact ⟨hfd.diffeomorphOfBijective hbij, hf⟩
  choose D hD using hlift
  have : PreconnectedSpace piece.carrier := ⟨by
    rw [← isOpenEmbedding_plane.isInducing.isPreconnected_image, image_univ, range_plane]
    exact isPreconnected_circle_prod_compl 0 1⟩
  have hconn : IsPreconnected (univ : Set E.carrier) := by
    rw [← (D false).symm.surjective.range_eq]
    exact isPreconnected_range (D false).symm.continuous
  let oM : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) :=
    Manifold.Orientation.prod Surface.circleOrientation
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
  have hflip : ∀ q, oM.PreservesAt (-oM) (fibreFlip true) q := fun q => by
    have h := Manifold.Orientation.PreservesAt.prodMap (p := q)
      (Surface.reverses_circleOrientation_inv q.1)
      (Manifold.Orientation.preservesAt_id
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation) q.2)
      ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero) mdifferentiableAt_id
    rw [Manifold.Orientation.neg_prod] at h
    exact h
  obtain ⟨oP, hoP, hrev⟩ : ∃ oP : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      (∀ y, piece.orientation.PreservesAt oP plane y) ∧
        ∀ q, oP.PreservesAt (-oP) (fibreFlip true) q := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg piece.orientation oM
      (n := ∞) (by simp) isPreconnected_univ (fun y _ => isLocalDiffeomorph_plane y) with h | h
    · exact ⟨oM, fun y => h y (mem_univ y), hflip⟩
    · exact ⟨-oM, fun y => h y (mem_univ y), fun q =>
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hflip q)⟩
  have hsign : ∀ ε, (∀ x, E.orientation.PreservesAt oP (plane ∘ D ε) x) →
      E.orientation.Preserves piece.orientation (D ε) := fun ε h x => by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg E.orientation piece.orientation
      (n := ∞) (by simp) hconn (fun x _ => (D ε).isLocalDiffeomorph x) with h' | h'
    · exact h' x (mem_univ x)
    · exact absurd (Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hoP (D ε x))) (h' x (mem_univ x))
        ((isLocalDiffeomorph_plane _).mdifferentiableAt (by simp))
        ((D ε).contMDiff.mdifferentiableAt (by simp))) (h x).not_neg
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg E.orientation oP (n := ∞) (by simp)
    hconn (fun x _ => hgd false x) with h | h
  · refine ⟨false, D false, hsign false fun x => ?_, hD false⟩
    rw [show plane ∘ D false = fibreFlip false ∘ g from funext (hD false)]
    exact h x (mem_univ x)
  · refine ⟨true, D true, hsign true fun x => ?_, hD true⟩
    have h' := Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hrev ((fibreFlip false ∘ g) x)))
      (h x (mem_univ x)) ((isLocalDiffeomorph_fibreFlip true _).mdifferentiableAt (by simp))
      ((hgd false x).mdifferentiableAt (by simp))
    rw [Manifold.Orientation.neg_neg] at h'
    rw [show plane ∘ D true = fibreFlip true ∘ (fibreFlip false ∘ g) from funext (hD true)]
    exact h'

end Pants

end SeibergWitten.TorsionSide

end
