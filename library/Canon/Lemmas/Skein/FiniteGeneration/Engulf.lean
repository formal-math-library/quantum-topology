/-
Finite generation of the skein algebra of a surface from an open part into which every compact
set can be moved.
-/
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.Functoriality

/-!
# Engulfing: the skein algebra of a surface from an open part

Let `U` be an open subset of an oriented surface `F`.  Suppose that every compact set of interior
points of `F` can be moved into `U` along the surface: there is a smooth family `Φ u : F → F`,
`0 ≤ u ≤ 1`, of injective orientation-preserving maps which starts at the identity and whose end
`Φ 1` carries the compact set into `U`.  The maps need not be onto, and the family may depend on
the compact set.  Then the homomorphism from the skein algebra of `U` to the skein algebra of `F`
induced by the inclusion is onto: the thickened maps `(x, t) ↦ (Φ u x, t)` all induce the same
endomorphism of the skein module of `F × ℝ`, the identity, and the image of a framed link under
the last one lies over `U`.  In particular the skein algebra of `F` is finitely generated when
that of `U` is.

This is how the ends of a surface of finite type are removed: `U` is the interior of a compact
piece, and every compact set is pushed into it through the collars of the ends.

## Main results

* `Skein.SkeinAlgebra.mk_mem_range_inclOpens_of_family`: the class of a framed link that a
  family of maps of the surface moves over `U` is in the image of the skein algebra of `U`.
* `Skein.SkeinAlgebra.inclOpens_surjective_of_forall_family`: the homomorphism is onto when
  every compact set of interior points can be moved into `U`.
* `Skein.SkeinAlgebra.finiteType_of_forall_family`: finite generation passes from `U` to `F`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinAlgebra

/-- **Moving a framed link over an open part.**  Let `Φ u : F → F` be maps of the oriented
surface `F` such that `(u, x) ↦ Φ u x` is smooth, `Φ 0` is the identity, and `Φ u` is injective
and preserves the orientation for every `u` in `[0, 1]`.  If `Φ 1` carries the points of `F` under
the framed link `L` of `F × ℝ` into the open subset `U`, then the class of `L` is in the image of
the skein algebra of `U`. -/
theorem mk_mem_range_inclOpens_of_family [T2Space F] {U : Opens F}
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {Φ : ℝ → F → F}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × F => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (Φ u))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u))
    (h1 : ∀ p ∈ (L : Set (F × ℝ)), Φ 1 p.1 ∈ U) :
    SkeinModule.mk (thickenedOrientation o) R A L ∈ (inclOpens o R A U).range := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ1 : ContMDiff I I ∞ (Φ 1) := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hfam := SkeinModule.map_prodMap_id_eq_of_family (R := R) (A := A) hΦ hinj ho
  have hid : Prod.map (Φ 0) (id : ℝ → ℝ) = id := by
    funext p
    exact Prod.ext (h0 p.1) rfl
  rw [hid, SkeinModule.map_id] at hfam
  have hL : SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A (L.map (Prod.map (Φ 1) id)) := by
    rw [← SkeinModule.map_prodMap_id_mk hΦ1 (hinj 1 hone) (ho 1 hone), ← hfam]
    rfl
  rw [hL]
  refine mk_mem_range_inclOpens o R A fun p hp => ?_
  rw [SetLike.mem_coe, ← SetLike.mem_coe,
    FramedLink.coe_map_prodMap_id hΦ1 (hinj 1 hone) (ho 1 hone)] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h1 q hq

/-- **Engulfing makes the inclusion onto.**  Let `U` be an open subset of the oriented surface
`F` such that every compact set `K` of interior points of `F` is carried into `U` by the end
`Φ 1` of a smooth family `Φ u : F → F`, `0 ≤ u ≤ 1`, of injective orientation-preserving maps
starting at the identity.  Then the homomorphism from the skein algebra of `U` to the skein
algebra of `F` induced by the inclusion is onto. -/
theorem inclOpens_surjective_of_forall_family [T2Space F] {U : Opens F}
    (h : ∀ K : Set F, IsCompact K → K ⊆ I.interior F → ∃ Φ : ℝ → F → F,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Injective (Φ u)) ∧ (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u)) ∧
      ∀ x ∈ K, Φ 1 x ∈ U) :
    Surjective (inclOpens o R A U) := by
  intro x
  rw [← AlgHom.mem_range]
  induction x using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨Φ, hΦ, h0, hinj, ho, h1⟩ := h (Prod.fst '' (L : Set (F × ℝ)))
      (L.isCompact_coe.image continuous_fst)
      (by
        rintro x ⟨p, hp, rfl⟩
        exact L.fst_mem_interior hp)
    exact mk_mem_range_inclOpens_of_family o R A hΦ h0 hinj ho
      fun p hp => h1 _ (mem_image_of_mem _ hp)
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul r x hx => exact Subalgebra.smul_mem _ hx r

/-- **Finite generation from an engulfing open part.**  Let `U` be an open subset of the oriented
surface `F` such that every compact set of interior points of `F` is carried into `U` by the end
of a smooth family of injective orientation-preserving maps of `F` starting at the identity.  If
the skein algebra of `U` is finitely generated, so is the skein algebra of `F`. -/
theorem finiteType_of_forall_family [T2Space F] {U : Opens F}
    (h : ∀ K : Set F, IsCompact K → K ⊆ I.interior F → ∃ Φ : ℝ → F → F,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Injective (Φ u)) ∧ (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u)) ∧
      ∀ x ∈ K, Φ 1 x ∈ U)
    (hU : Algebra.FiniteType R (SkeinAlgebra (o.restrictOpens U) R A)) :
    Algebra.FiniteType R (SkeinAlgebra o R A) :=
  hU.of_surjective (inclOpens o R A U) (inclOpens_surjective_of_forall_family o R A h)

end SkeinAlgebra

end Skein
