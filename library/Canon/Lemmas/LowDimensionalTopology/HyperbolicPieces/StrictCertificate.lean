/-
Certificates of lattices with strict inequalities on a grid.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CubeCover

/-!
# Strict certificates

The conditions of a certificate with every inequality strict, no incidence borderline and the
covering tested at the corners of a grid.  They are finitely many equations, identities and strict
inequalities, so they persist under small deformations that keep the equations, and they are what
exact numbers decide.

## Main definitions

* `LowDimensionalTopology.LatticeData.IsStrictCertificate`.

## Main results

* `LowDimensionalTopology.LatticeData.IsStrictCertificate.isCertificate`.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G J : Type*} [Group G] (D : LatticeData G J)

/-- The conditions of a certificate with strict inequalities, the covering tested on the grid of
side `1 / (n + 1)` between `-N` and `N`. -/
structure IsStrictCertificate (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (K : Subgroup G)
    (n N : ℕ) : Prop where
  /-- The radius is positive. -/
  one_lt_bigRadius : 1 < D.bigRadius
  /-- The room is positive. -/
  one_lt_room : 1 < D.room
  /-- The room is less than the radius. -/
  room_lt : D.room < D.bigRadius
  /-- The covered ball holds the ball with a margin. -/
  ball_lt : (D.bigRadius + D.bigRadius⁻¹) / 2 < D.coverCosh
  /-- The cusp vectors are null and future. -/
  isFutureNull : ∀ j, IsFutureNull (D.null j)
  /-- The first vector is horospherical. -/
  fstVec_perp : ∀ j, lorentzProd (D.fstVec j) (D.null j) = 0
  /-- The second vector is horospherical. -/
  sndVec_perp : ∀ j, lorentzProd (D.sndVec j) (D.null j) = 0
  /-- The two vectors are independent. -/
  gram_pos : ∀ j, 0 < gram (D.fstVec j) (D.sndVec j)
  /-- The first generator is the first translation. -/
  isTranslation_fst : ∀ j, IsTranslation (D.null j) (D.fstVec j) (ρ (D.fstGen j))
  /-- The second generator is the second translation. -/
  isTranslation_snd : ∀ j, IsTranslation (D.null j) (D.sndVec j) (ρ (D.sndGen j))
  /-- The translations lie in the subgroup. -/
  fstGen_mem : ∀ j, D.fstGen j ∈ K
  /-- The other elements of the stabiliser fix the null vector. -/
  stabList_fix : ∀ j, ∀ t ∈ D.stabList j, linearRep (ρ t) (D.null j) = D.null j
  /-- The stabiliser is that of translations times the list. -/
  stab_eq : ∀ j, ∀ p ∈ D.stab j, ∃ k l : ℤ, ∃ t ∈ D.stabList j,
    p = D.fstGen j ^ k * D.sndGen j ^ l * t
  /-- The identity is listed. -/
  one_mem : (1 : G) ∈ D.nearList
  /-- The list is symmetric. -/
  inv_mem : ∀ u ∈ D.nearList, u⁻¹ ∈ D.nearList
  /-- Products of listed elements are listed unless they move further. -/
  mul_mem : ∀ u ∈ D.nearList, ∀ v ∈ D.nearList,
    D.twiceCosh < cosh (dist (ρ (u * v) D.center) D.center) ∨ u * v ∈ D.nearList
  /-- Listed elements carry listed horoballs far or to listed ones. -/
  mul_coset_mem : ∀ j, ∀ u ∈ D.nearList, ∀ f ∈ D.cuspList j,
    D.twiceCosh < cosh (dist (ρ u D.center) D.center) ∨
      D.bigRadius < level D.center (D.nullAt ρ j (u * f)) ∨
        ∃ f' ∈ D.cuspList j, (u * f)⁻¹ * f' ∈ D.stab j
  /-- Balls at one listed horoball are far or listed. -/
  mul_inv_mem : ∀ j, ∀ f ∈ D.cuspList j, ∀ f' ∈ D.cuspList j, ∀ t ∈ D.stabList j, ∀ k l : ℤ,
    |k| ≤ D.bound j → |l| ≤ D.bound j →
      D.twiceCosh <
          cosh (dist (ρ (f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹) D.center) D.center) ∨
        f * (D.fstGen j ^ k * D.sndGen j ^ l * t) * f'⁻¹ ∈ D.nearList
  /-- Longer translations move further than twice the radius. -/
  bound_lt : ∀ j, ∀ f ∈ D.cuspList j, ∀ f' ∈ D.cuspList j, ∀ t ∈ D.stabList j,
    D.bigRadius ^ 2 * cosh (dist (ρ f⁻¹ D.center) (ρ (t * f'⁻¹) D.center)) <
      1 + level (ρ (t * f'⁻¹) D.center) (D.null j) ^ 2 * gram (D.fstVec j) (D.sndVec j) *
        ((D.bound j : ℝ) + 1) ^ 2 / (2 * (-lorentzProd (D.fstVec j) (D.fstVec j) +
          -lorentzProd (D.sndVec j) (D.sndVec j)))
  /-- Different listed horoballs are apart. -/
  eq_or_apart : ∀ i j, ∀ f ∈ D.cuspList i, ∀ f' ∈ D.cuspList j,
    2 < lorentzProd (D.nullAt ρ i f) (D.nullAt ρ j f') ∨ i = j ∧ f⁻¹ * f' ∈ D.stab i
  /-- The grid is large enough. -/
  grid_large : 2 * D.coverCosh * time (coord D.center) < ((n + 1 : ℕ) : ℝ)⁻¹ * N
  /-- Each cube is far from the ball, or deep in a covering ball or a covering horoball. -/
  cubes : ∀ k : Fin 3 → ℤ, (∀ i, -(N : ℤ) ≤ k i ∧ k i < N) →
    D.coverCosh + 4 * ((n + 1 : ℕ) : ℝ)⁻¹ * time (coord D.center) <
        lorentzProd (lift (cubeCorner ((n + 1 : ℕ) : ℝ)⁻¹ k 0)) (hyperboloid D.center) ∨
      (∃ w ∈ D.coverList, ∀ e, lorentzProd (lift (cubeCorner ((n + 1 : ℕ) : ℝ)⁻¹ k e))
        (hyperboloid (ρ w D.center)) < (D.bigRadius / D.room + D.room / D.bigRadius) / 2) ∨
      ∃ j, ∃ f ∈ D.coverCusps j, ∀ e,
        D.room * lorentzProd (lift (cubeCorner ((n + 1 : ℕ) : ℝ)⁻¹ k e)) (D.nullAt ρ j f) < 1
  /-- The covered ball reaches beyond the bands of the horoballs modulo the translations. -/
  band_lt : ∀ j, ((level D.center (D.null j))⁻¹ + level D.center (D.null j) * D.room +
    level D.center (D.null j) * (-lorentzProd (D.fstVec j) (D.fstVec j) +
      -lorentzProd (D.sndVec j) (D.sndVec j)) / 2) / 2 < D.coverCosh
  /-- Covering balls are far or listed. -/
  coverList_ball : ∀ w ∈ D.coverList,
    D.twiceCosh < cosh (dist (ρ w D.center) D.center) ∨ w ∈ D.nearList
  /-- Covering balls are far from a horoball or list it. -/
  coverList_cusp : ∀ w ∈ D.coverList, ∀ j, D.bigRadius < level (ρ w D.center) (D.null j) ∨
    ∃ f ∈ D.cuspList j, (w⁻¹)⁻¹ * f ∈ D.stab j
  /-- Covering horoballs are far or listed. -/
  coverCusps_ball : ∀ i, ∀ f ∈ D.coverCusps i,
    D.bigRadius < level D.center (D.nullAt ρ i f) ∨ ∃ f' ∈ D.cuspList i, f⁻¹ * f' ∈ D.stab i
  /-- Covering horoballs are equal to or apart from the horoballs of the cusps. -/
  coverCusps_cusp : ∀ i, ∀ f ∈ D.coverCusps i, ∀ j,
    D.nullAt ρ i f = D.null j ∨ 2 < lorentzProd (D.nullAt ρ i f) (D.null j)
  /-- Each cusp has a translate at the ball. -/
  exists_coset : ∀ j, ∃ f ∈ D.cuspList j, level D.center (D.nullAt ρ j f) < D.bigRadius
  /-- The elements whose balls meet the ball generate. -/
  closure_eq_top : Subgroup.closure
    {u | u ∈ D.nearList ∧ cosh (dist (ρ u D.center) D.center) < D.twiceCosh} = ⊤
  /-- No listed element other than the identity acts trivially. -/
  eq_one_of_map_eq_one : ∀ u ∈ D.nearList, ρ u = 1 → u = 1

variable {D}

/-- **A strict certificate is a certificate.** -/
theorem IsStrictCertificate.isCertificate {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {K : Subgroup G} {n N : ℕ}
    (h : D.IsStrictCertificate ρ K n N) : D.IsCertificate ρ K where
  one_lt_bigRadius := h.one_lt_bigRadius
  one_lt_room := h.one_lt_room
  ball_le := h.ball_lt.le
  isFutureNull := h.isFutureNull
  fstVec_perp := h.fstVec_perp
  sndVec_perp := h.sndVec_perp
  gram_pos := h.gram_pos
  isTranslation_fst := h.isTranslation_fst
  isTranslation_snd := h.isTranslation_snd
  fstGen_mem := h.fstGen_mem
  stabList_fix := h.stabList_fix
  stab_eq := h.stab_eq
  one_mem := h.one_mem
  inv_mem := h.inv_mem
  mul_mem u hu v hv hlt := (h.mul_mem u hu v hv).resolve_left hlt.not_gt
  mul_coset_mem j u hu f hf hu' hf' :=
    ((h.mul_coset_mem j u hu f hf).resolve_left hu'.not_gt).resolve_left hf'.not_gt
  mul_inv_mem j f hf f' hf' t ht k l hk hl hlt :=
    (h.mul_inv_mem j f hf f' hf' t ht k l hk hl).resolve_left hlt.not_gt
  bound_le j f hf f' hf' t ht := (h.bound_lt j f hf f' hf' t ht).le
  eq_of_inter i j f hf f' hf' hlt := (h.eq_or_apart i j f hf f' hf').resolve_left hlt.not_gt
  cover := cover_of_cubes (one_pos.trans h.one_lt_room) h.room_lt.le h.isFutureNull
    (by positivity) h.grid_large fun k hk => (h.cubes k hk).imp_right fun hin =>
      hin.imp (fun ⟨w, hw, he⟩ => ⟨w, hw, fun e => (he e).le⟩)
        fun ⟨j, f, hf, he⟩ => ⟨j, f, hf, fun e => (he e).le⟩
  band_le j := (h.band_lt j).le
  coverList_ball w hw hlt := (h.coverList_ball w hw).resolve_left hlt.not_gt
  coverList_cusp w hw j hlt := (h.coverList_cusp w hw j).resolve_left hlt.not_gt
  coverCusps_ball i f hf hlt := (h.coverCusps_ball i f hf).resolve_left hlt.not_gt
  coverCusps_cusp i f hf j := (h.coverCusps_cusp i f hf j).imp_right le_of_lt
  exists_coset := h.exists_coset
  closure_eq_top := h.closure_eq_top
  eq_one_of_map_eq_one := h.eq_one_of_map_eq_one

end LatticeData

end LowDimensionalTopology
