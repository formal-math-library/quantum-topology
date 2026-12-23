/-
The group of a torus through the seam and the flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Loops on a torus

The straight loops of an embedded torus, read along a path from the base point, give the
stabiliser of its wall when the collared set is injective.  At a seam point a crossing times the
flip moves them as the flip moves the torus.

## Main definitions

* `LowDimensionalTopology.Chambers.torusLoop`: a straight loop of a torus along a path.

## Main results

* `LowDimensionalTopology.Chambers.smul_torus_piece_iff`: the stabiliser of the wall.
* `LowDimensionalTopology.Chambers.crossing_conj_torusLoop`: the crossing at a seam point.
-/

noncomputable section

open Set Function Topology
open Canon (Piece Torus torusBaseClass)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

namespace Chambers

/-- The class of a straight loop of a torus, read along a path. -/
def torusLoop (h : C(Torus, M)) {x₀ y : M} (hy : h 1 = y) (γ : Path x₀ y) (p q : ℤ) :
    FundamentalGroup M x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
    (FundamentalGroup.mapOfEq h hy (torusBaseClass p q))

variable {h : C(Torus, M)} {x₀ y : M} {hy : h 1 = y} {γ : Path x₀ y}

/-- Loops add. -/
theorem torusLoop_mul (p q p' q' : ℤ) :
    torusLoop h hy γ p q * torusLoop h hy γ p' q' = torusLoop h hy γ (p + p') (q + q') := by
  rw [torusLoop, torusLoop, ← map_mul, ← map_mul, Canon.torusBaseClass_mul]
  rfl

/-- The loop of nothing is trivial. -/
theorem torusLoop_zero : torusLoop h hy γ 0 0 = 1 := by
  rw [torusLoop, Canon.torusBaseClass_zero, map_one, map_one]

/-- Powers are multiples. -/
theorem torusLoop_zpow (p q n : ℤ) :
    torusLoop h hy γ p q ^ n = torusLoop h hy γ (n * p) (n * q) := by
  rw [torusLoop, ← map_zpow, ← map_zpow, Canon.torusBaseClass_zpow]
  rfl

/-- In an injective torus only the loop of nothing is trivial. -/
theorem torusLoop_eq_one_iff (hh : Injective (FundamentalGroup.map h 1)) {p q : ℤ} :
    torusLoop h hy γ p q = 1 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun e => ?_, fun ⟨hp, hq⟩ => by rw [hp, hq, torusLoop_zero]⟩
  rw [torusLoop, EmbeddingLike.map_eq_one_iff] at e
  subst hy
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at e
  exact Canon.torusBaseClass_inj.1 ((hh (e.trans (map_one _).symm)).trans
    Canon.torusBaseClass_zero.symm)

/-- **The stabiliser of the wall of a torus** is made of its straight loops. -/
theorem smul_torus_piece_iff {A : Set M} {κ : Torus → A} (hκ : IsOpenEmbedding κ)
    (hκc : IsClosed (range κ)) (hhκ : ∀ z, h z = κ z) (hmem : y ∈ A)
    (g : FundamentalGroup M x₀) :
    g • Piece.of hmem (qmk γ) = Piece.of hmem (qmk γ) ↔ ∃ p q, g = torusLoop h hy γ p q := by
  subst hy
  rw [Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨l, rfl⟩
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hy' : κ 1 = ⟨h 1, hmem⟩ := Subtype.ext (hhκ 1).symm
    have hr : ∀ t, l t ∈ range κ := fun t =>
      (isPreconnected_range l.continuous).subset_isClopen ⟨hκc, hκ.isOpen_range⟩
        ⟨⟨h 1, hmem⟩, ⟨0, l.source⟩, 1, hy'⟩ (mem_range_self t)
    let e := hκ.isEmbedding.toHomeomorph
    have hes : ∀ z : range κ, κ (e.symm z) = z := fun z =>
      congrArg Subtype.val (e.apply_symm_apply z)
    let l' : Path (1 : Torus) 1 := ⟨⟨fun t => e.symm ⟨l t, hr t⟩, by fun_prop⟩,
      hκ.injective (by rw [hes]; exact l.source.trans hy'.symm),
      hκ.injective (by rw [hes]; exact l.target.trans hy'.symm)⟩
    obtain ⟨p, q, hpq⟩ := Canon.exists_eq_torusBaseClass (qmk l' : FundamentalGroup Torus 1)
    refine ⟨p, q, ?_⟩
    rw [torusLoop, ← hpq, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    have hl : (l'.map h.continuous) = l.map continuous_subtype_val := Path.ext (funext fun t => by
      show h (l' t) = (l t : M)
      rw [hhκ]
      exact congrArg Subtype.val (hes _))
    show _ = (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
      (FundamentalGroup.fromPath (qmk (l'.map h.continuous)))
    rw [hl]
    rfl
  · rintro ⟨p, q, rfl⟩
    let κ' : C(Torus, A) := ⟨κ, hκ.continuous⟩
    refine ⟨FundamentalGroup.mapOfEq κ' (Subtype.ext (hhκ 1).symm) (torusBaseClass p q), ?_⟩
    rw [torusLoop]
    generalize torusBaseClass p q = a
    induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
    simp only [FundamentalGroup.mapOfEq_apply]
    refine congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm ?_
    exact congrArg qmk (Path.ext (funext fun t => (hhκ (a t)).symm))

end Chambers

namespace Doubling

variable (D : Doubling X M) (a₀ : D.seam) {a : D.seam}

/-- A crossing conjugates the flip of a loop along its path to the flipped loop along it. -/
theorem crossing_conj (γ : Path (D.base a₀) (D.copy false a))
    (l : FundamentalGroup M (D.copy false a)) :
    D.crossing a₀ (qmk γ) *
        D.flipHom a₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm l) *
          (D.crossing a₀ (qmk γ))⁻¹ =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm
        (FundamentalGroup.mapOfEq D.flip (D.flip_seam a) l) := by
  set Γ := qmk γ with hΓ
  set Q := D.flipTo a₀ Γ with hQ
  have hF : (D.flipHom a₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm l)).toPath =
      Q.trans ((FundamentalGroup.mapOfEq D.flip (D.flip_seam a) l).toPath.trans Q.symm) := by
    rw [D.toPath_flipHom]
    show D.flipTo a₀ (a := a₀) (Γ.trans (l.toPath.trans Γ.symm)) = _
    rw [flipTo, map_trans_quotient, map_trans_quotient, map_symm_quotient,
      trans_cast (D.flip_seam a₀).symm (D.flip_seam a).symm (D.flip_seam a₀).symm,
      trans_cast (D.flip_seam a).symm (D.flip_seam a).symm (D.flip_seam a₀).symm, ← symm_cast,
      FundamentalGroup.mapOfEq_apply]
    rfl
  refine congrArg FundamentalGroup.fromPath
    (a₁ := ((D.crossing a₀ Γ)⁻¹).toPath.trans ((D.flipHom a₀
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm l)).toPath.trans
        (D.crossing a₀ Γ).toPath))
    (a₂ := Γ.trans ((FundamentalGroup.mapOfEq D.flip (D.flip_seam a) l).toPath.trans Γ.symm)) ?_
  rw [hF]
  show ((Q.trans Γ.symm).symm).trans ((Q.trans (_ : Quotient _ _)).trans (Q.trans Γ.symm)) = _
  generalize (FundamentalGroup.mapOfEq D.flip (D.flip_seam a) l).toPath = L
  clear_value Q Γ
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  induction Γ using Path.Homotopic.Quotient.ind with | mk Γ => ?_
  rw [show ((qmk Q).trans (qmk Γ).symm).symm = (qmk Γ).trans (qmk Q).symm by
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm]]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc (qmk Q).symm (qmk Q),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end Doubling

namespace Chambers

/-- **At a seam point of a torus turned over by the flip** a crossing times the flip keeps the
longitudes and inverts the meridians. -/
theorem crossing_conj_torusLoop (D : Doubling X M) (a₀ : D.seam) {a : D.seam} {h : C(Torus, M)}
    (hy : h 1 = D.copy false a) (γ : Path (D.base a₀) (D.copy false a))
    (hflip : ∀ z w, D.flip (h (z, w)) = h (z, w⁻¹)) (p q : ℤ) :
    D.crossing a₀ (qmk γ) * D.flipHom a₀ (torusLoop h hy γ p q) *
        (D.crossing a₀ (qmk γ))⁻¹ = torusLoop h hy γ (-p) q := by
  rw [torusLoop, D.crossing_conj a₀ γ, torusLoop]
  refine congrArg _ ?_
  have e : D.flip.comp h = h.comp (Canon.torusMatrixMap 1 0 0 (-1)) :=
    ContinuousMap.ext fun ⟨z, w⟩ => by
      simp [Canon.torusMatrixMap, Canon.torusCharacter, hflip]
  have h1 : (D.flip.comp h) (1 : Torus) = D.copy false a := by
    show D.flip (h 1) = _
    rw [hy, D.flip_seam]
  rw [Canon.mapOfEq_comp _ _ _ _ h1, Canon.mapOfEq_congr e _ (by
      show h (Canon.torusMatrixMap 1 0 0 (-1) 1) = _
      rw [Canon.torusMatrixMap_one, hy]),
    ← Canon.mapOfEq_comp _ _ (Canon.torusMatrixMap_one 1 0 0 (-1)) hy,
    Canon.mapOfEq_torusMatrixMap]
  norm_num

end Chambers

end LowDimensionalTopology

end
