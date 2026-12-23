import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Regions
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.Sphere
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Placing the dual handlebody in space

A placement puts the dual handlebody of a triangulation into space so that its rings become the
components of a framed link, each tube meeting the surface of its height in a band along the
framing. In a banded placement this band is the straight one.

## Main definitions

* `Canon.ChainMail.tetSimplex`: the inner simplex of a tetrahedron, inside its cell;
* `Canon.ChainMail.Placement`: the placement of the dual handlebody along a framed link;
* `Canon.ChainMail.Placement.IsBanded`: its tubes meet the level surfaces in the straight bands.
-/

open Set

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The point of a tetrahedron two thirds of the way to the centre. -/
def shrinkPoint (u : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => 1 / 6 + u.1 i / 3, fun i => by have := u.2.1 i; positivity, by
    have h := u.2.2
    simp only [Fin.sum_univ_four] at h ⊢
    linarith⟩

theorem continuous_shrinkPoint : Continuous shrinkPoint :=
  (continuous_pi fun i => continuous_const.add
    (((continuous_apply i).comp continuous_subtype_val).div_const _)).subtype_mk _

/-- The inner simplex of a tetrahedron. -/
def tetSimplex (t : T.Simplex 3) : C(stdSimplex ℝ (Fin 4), Space T) :=
  (OrderedSimplicialComplex.Simplex.toRealization t).comp ⟨shrinkPoint, continuous_shrinkPoint⟩

theorem tetSimplex_apply (t : T.Simplex 3) (u : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (tetSimplex t u).1 (t i) = 1 / 6 + u.1 i / 3 := by
  show stdSimplex.map t.1 (shrinkPoint u) (t i) = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single i (fun j hj hji =>
      absurd (t.injective (Finset.mem_filter.1 hj).2) hji) (by simp)]
  rfl

theorem le_tetSimplex_apply (t : T.Simplex 3) (u : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    1 / 6 ≤ (tetSimplex t u).1 (t i) := by
  rw [tetSimplex_apply]
  linarith [u.2.1 i]

theorem tetSimplex_mem_tetCell (t : T.Simplex 3) (u : stdSimplex ℝ (Fin 4)) :
    tetSimplex t u ∈ tetCell T t :=
  ⟨lowSet_mono (by norm_num) (mem_lowSet_of_le t (le_tetSimplex_apply t u)),
    fun i => (by norm_num : (3 / 32 : ℝ) ≤ 1 / 6).trans (le_tetSimplex_apply t u i)⟩

theorem tetSimplex_mem_lowSet (t : T.Simplex 3) (u : stdSimplex ℝ (Fin 4)) :
    tetSimplex t u ∈ lowSet T (2 / 3) :=
  lowSet_mono (by norm_num) (tetSimplex_mem_tetCell t u).1

variable (T) in
/-- The dual handlebody placed in space along the framed link `L`. -/
structure Placement (L : SpatialFramedLink) where
  /-- The embedding of the dual handlebody. -/
  map : C(lowSet T (2 / 3), EuclideanSpace ℝ (Fin 3))
  injective : Function.Injective map
  /-- It carries each inner simplex to the class of its sign in space. -/
  oriented : ∀ t : T.Simplex 3,
    HasLocalOrientationClass (n := 3) (standardOrientation 3)
      (map ⟨tetSimplex t SimplexSphere.barycentre, tetSimplex_mem_lowSet t _⟩)
      ((T.sign t : ℤ) • SingularSimplex.toChain
        (map.comp ⟨fun u => ⟨tetSimplex t u, tetSimplex_mem_lowSet t u⟩,
          (tetSimplex t).continuous.subtype_mk _⟩))
  /-- Each ring is a component. -/
  comp : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin L.numComponents
  range_curve : ∀ c, range (L.curve (comp c)) = map '' {x | x.1 ∈ ring T c}
  /-- The tubes of the framing. -/
  tube : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  hasTubeFramings : L.toLink.HasTubeFramings tube L.framingNumber
  /-- The tube of a ring stays between the heights near its own. -/
  tube_height : ∀ c, range (tube (comp c)) ⊆
    map '' {x | x.1 ∈ lowSet T (ringHeight T c + 1 / 25) ∧
      x.1 ∈ highSet T (ringHeight T c - 1 / 25)}
  /-- A tube meets the surface of its ring's height in its real axis, the lower side being the
  lower half plane. -/
  mem_lowSet_iff : ∀ c p x, map x = tube (comp c) p →
    (x.1 ∈ lowSet T (ringHeight T c) ↔ p.2.im ≤ 0)
  mem_highSet_iff : ∀ c p x, map x = tube (comp c) p →
    (x.1 ∈ highSet T (ringHeight T c) ↔ 0 ≤ p.2.im)

/-- The band round each ring is the middle segment of the real axis in its tube. -/
def Placement.IsBanded {L : SpatialFramedLink} (P : Placement T L) : Prop :=
  ∀ c, P.map '' {x | x.1 ∈ band T c} = P.tube (P.comp c) '' {p | p.2.im = 0 ∧ |p.2.re| ≤ 1}

/-- A placement is a closed embedding. -/
theorem Placement.isClosedEmbedding {L : SpatialFramedLink} (P : Placement T L) :
    Topology.IsClosedEmbedding P.map := by
  have : CompactSpace (lowSet T (2 / 3)) :=
    isCompact_iff_compactSpace.1 (isClosed_lowSet (T := T) _).isCompact
  exact P.map.continuous.isClosedEmbedding P.injective

/-- Each ring is a circle, parametrised through the component it becomes. -/
theorem Placement.exists_ringParam {L : SpatialFramedLink} (P : Placement T L)
    (c : T.Simplex 1 ⊕ T.Simplex 2) :
    ∃ φ : Circle → Space T, Continuous φ ∧ Function.Injective φ ∧ range φ = ring T c := by
  let i := P.comp c
  let g : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3) := (L.periodic i).lift
  have hg : Continuous g := continuous_quot_lift _ (L.smooth i).continuous
  have hgi : Function.Injective g := fun x y h => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨-, k, hk⟩ := L.eq_imp i i a b h
    subst hk
    simp
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hrange : range g = range (L.curve i) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hm : ∀ θ : Circle, g (e.symm θ) ∈ range P.map := fun θ => by
    have h : g (e.symm θ) ∈ range (L.curve (P.comp c)) := hrange ▸ mem_range_self _
    rw [P.range_curve] at h
    exact image_subset_range _ _ h
  let ψ : Circle → lowSet T (2 / 3) := fun θ =>
    P.isClosedEmbedding.isEmbedding.toHomeomorph.symm ⟨g (e.symm θ), hm θ⟩
  have hψ : ∀ θ, P.map (ψ θ) = g (e.symm θ) := fun θ => congrArg Subtype.val
    (P.isClosedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨g (e.symm θ), hm θ⟩)
  refine ⟨fun θ => (ψ θ).1, continuous_subtype_val.comp ((Homeomorph.continuous _).comp
    ((hg.comp e.symm.continuous).subtype_mk _)), fun x y h => ?_, ?_⟩
  · have h' := congrArg P.map (Subtype.ext h : ψ x = ψ y)
    rw [hψ, hψ] at h'
    exact e.symm.injective (hgi h')
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨θ, rfl⟩
      have h : g (e.symm θ) ∈ range (L.curve (P.comp c)) := hrange ▸ mem_range_self _
      rw [P.range_curve] at h
      obtain ⟨y, hy, hyz⟩ := h
      show (ψ θ).1 ∈ ring T c
      rwa [P.injective ((hψ θ).trans hyz.symm)]
    · have hlow : x ∈ lowSet T (2 / 3) := by
        rcases c with c | c
        · exact lowSet_mono (by norm_num) (edgeRing_subset_levelSet c hx).1
        · exact lowSet_mono (by norm_num) (triangleRing_subset_levelSet c hx).1
      have h : P.map ⟨x, hlow⟩ ∈ range (L.curve (P.comp c)) :=
        (P.range_curve c).symm ▸ mem_image_of_mem _ hx
      rw [← hrange] at h
      obtain ⟨y, hy⟩ := h
      refine ⟨e y, congrArg Subtype.val (P.injective (a₁ := ψ (e y)) (a₂ := ⟨x, hlow⟩) ?_)⟩
      rw [hψ, e.symm_apply_apply, hy]

end Canon.ChainMail

end
