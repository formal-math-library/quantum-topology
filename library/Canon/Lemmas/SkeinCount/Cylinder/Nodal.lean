/-
A nodal curve on the standing cylinder.
-/
import Canon.Lemmas.SkeinCount.Cylinder.Discs
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# The twofold disc

The disc `z ↦ (z², 0, 0)`, and the same disc with the points `1/2` and `-1/2` identified to a node,
are stable maps of one class.

## Main definitions

* `SkeinsOnBranes.Cylinder.twofold`, `SkeinsOnBranes.Cylinder.nodal`.
* `SkeinsOnBranes.Cylinder.lone`: the nodal curve without its normalisation.
-/

noncomputable section

open Set Metric AlgebraicTopology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

theorem contMDiff_twofold :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun p : Surface => firstAxis (val p ^ 2) :=
  ((firstAxis.contDiff.comp (contDiff_id.pow 2)).contMDiff).comp Disc.contMDiff_val

/-- The twofold disc `z ↦ (z², 0, 0)`. -/
def twofold : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  discCurve.withMap (fun p => firstAxis (val p ^ 2)) contMDiff_twofold

/-- The point `e / 2` of the disc. -/
def half (e : ℤˣ) : Surface :=
  ⟨((e : ℤ) : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_intCast, ← Int.cast_abs,
      Int.isUnit_iff_abs_eq.1 e.isUnit]
    norm_num⟩

theorem half_mem_interior (e : ℤˣ) : half e ∈ (𝓡∂ 2).interior Surface := by
  rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
  show ¬ ‖((e : ℤ) : ℂ) / 2‖ = 1
  rw [norm_div, Complex.norm_intCast, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 e.isUnit]
  norm_num

theorem half_ne : half 1 ≠ half (-1) := fun h => by
  have h' : ((1 : ℤˣ) : ℤ) / (2 : ℂ) = (((-1 : ℤˣ) : ℤ) : ℂ) / 2 := congrArg val h
  norm_num at h'

theorem isNodeSet_halves :
    IsNodeSet (fun p : Surface => firstAxis (val p ^ 2)) {s(half 1, half (-1))} := by
  intro p q h
  rw [Finset.mem_singleton, Sym2.eq_iff] at h
  have hsq : val (half 1) ^ 2 = val (half (-1)) ^ 2 := by
    show (((1 : ℤˣ) : ℤ) / (2 : ℂ)) ^ 2 = ((((-1 : ℤˣ) : ℤ) : ℂ) / 2) ^ 2
    norm_num
  have hval := congrArg firstAxis hsq
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨hval, iff_of_true (half_mem_interior _) (half_mem_interior _),
      fun h => absurd h half_ne, fun q' h' => ?_⟩
    rw [Finset.mem_singleton, Sym2.eq_iff] at h'
    rcases h' with h' | h'
    exacts [h'.2, absurd h'.1 half_ne]
  · refine ⟨hval.symm, iff_of_true (half_mem_interior _) (half_mem_interior _),
      fun h => absurd h half_ne.symm, fun q' h' => ?_⟩
    rw [Finset.mem_singleton, Sym2.eq_iff] at h'
    rcases h' with h' | h'
    exacts [absurd h'.1 half_ne.symm, h'.2]

/-- The twofold disc with its points `1/2` and `-1/2` identified. -/
def nodal : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { twofold with
    nodes := {s(half 1, half (-1))}
    isNodeSet := isNodeSet_halves }

theorem mapsTo_twofold :
    MapsTo (fun p : Surface => (firstAxis (val p ^ 2), (0 : ℝ))) ((𝓡∂ 2).boundary Surface)
      (track standing.map) := fun p hp => by
  refine (range_cylinderMap one_pos).symm.subset ?_
  show firstAxis (val p ^ 2) ∈ _
  rw [firstAxis_apply]
  refine ⟨?_, rfl, rfl⟩
  show ‖val p ^ 2‖ = 1
  rw [norm_pow, (mem_boundary_iff p).1 hp, one_pow]

/-- The class of the twofold disc. -/
def twofoldClass : standing.RelativeClass :=
  (relativeHomology.map ℤ
    (⟨fun p => (firstAxis (val p ^ 2), 0), contMDiff_twofold.continuous.prodMk continuous_const⟩ :
      C(Surface, (Fin 3 → ℂ) × ℝ)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    mapsTo_twofold 2).hom Disc.fundamentalClass

theorem hasClass_twofold :
    twofold.HasClass standing 0 twofoldClass ∧ nodal.HasClass standing 0 twofoldClass :=
  ⟨⟨Disc.fundamentalClass, mapsTo_twofold,
      fun φ h₀ hc hi hm hh => Disc.fundamentalClass_restrict φ h₀ hc hi hm hh, rfl⟩,
    ⟨Disc.fundamentalClass, mapsTo_twofold,
      fun φ h₀ hc hi hm hh => Disc.fundamentalClass_restrict φ h₀ hc hi hm hh, rfl⟩⟩

theorem mfderiv_twofold (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p : Surface => firstAxis (val p ^ 2)) p v =
      firstAxis (2 * val p * (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v)) := by
  have h1 : HasFDerivAt (fun z : ℂ => z ^ 2)
      ((ContinuousLinearMap.toSpanSingleton ℂ (2 * val p)).restrictScalars ℝ) (val p) := by
    have := (hasDerivAt_pow 2 (val p)).hasFDerivAt.restrictScalars ℝ
    simpa using this
  have h := (firstAxis.hasFDerivAt.comp (val p) h1).hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) p).hasMFDerivAt
  refine (DFunLike.congr_fun h.mfderiv v).trans (congrArg firstAxis ?_)
  rw [← Disc.mfderiv_val]
  exact mul_comm _ _

theorem pairing_twofold (p : Surface) :
    Flat.form ![(show Fin 3 → ℂ from twofold.partialDeriv p 1), twofold.partialDeriv p 0] =
      4 * Complex.normSq (val p) * Complex.normSq (Disc.scale (Disc.index p) (val p)) := by
  have h : ∀ k, twofold.partialDeriv p k = firstAxis (2 * val p *
      (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv (EuclideanSpace.single k 1))) :=
    fun k => mfderiv_twofold p _
  rw [h 0, h 1, Disc.planeEquiv_single_zero, Disc.planeEquiv_single_one, Flat.form_apply]
  simp [Fin.sum_univ_three, firstAxis_apply, Complex.normSq_apply]
  ring

/-- The twofold disc and the nodal one are stable maps. -/
theorem isCurveAt_twofold :
    twofold.IsCurveAt standing.toBraneFamily twofoldClass 0 ∧ nodal.IsCurveAt standing.toBraneFamily
    twofoldClass 0 := by
  have h0 : ∀ p : Surface, 0 ≤ Flat.form ![(show Fin 3 → ℂ from twofold.partialDeriv p 1),
      twofold.partialDeriv p 0] := fun p => by
    rw [pairing_twofold]
    exact mul_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  have h1 : 0 < Flat.form ![(show Fin 3 → ℂ from twofold.partialDeriv (half 1) 1),
      twofold.partialDeriv (half 1) 0] := by
    rw [pairing_twofold]
    refine mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.2 ?_))
      (Complex.normSq_pos.2 (scale_ne_zero _))
    show (((1 : ℤˣ) : ℤ) / (2 : ℂ)) ≠ 0
    norm_num
  have hmem : ∀ p : Surface, half 1 ∈ connectedComponent p := fun p =>
    PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _
  have hL : MapsTo twofold.toFun ((𝓡∂ 2).boundary Surface) (range (standing.map 0)) :=
    fun p hp => mapsTo_twofold hp
  refine ⟨⟨⟨{ twofold with
    mapsTo_boundary := hL
    mapsTo_elliptic := fun _ h => absurd h (Finset.notMem_empty _)
    isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := twofold)
      (fun p' _ => h0 p') ⟨half 1, hmem p, h1⟩).ne' }, rfl⟩, hasClass_twofold.1⟩,
    ⟨⟨{ nodal with
    mapsTo_boundary := hL
    mapsTo_elliptic := fun p h => ?_
    isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := nodal)
      (fun p' _ => h0 p') ⟨half 1, hmem p, h1⟩).ne' }, rfl⟩, hasClass_twofold.2⟩⟩
  have h' : s((p : Surface), p) = s(half 1, half (-1)) := Finset.mem_singleton.1 h
  rcases Sym2.eq_iff.1 h' with h' | h'
  exacts [absurd (h'.1.symm.trans h'.2) half_ne, absurd (h'.2.symm.trans h'.1) half_ne]

/-- The normalisation of the nodal curve is the twofold disc, and another curve. -/
theorem not_isomorphic_nodal : ¬ nodal.Isomorphic nodal.normalisation := by
  rintro ⟨e, -, -, h⟩
  have h' : Sym2.map e s(half 1, half (-1)) ∈ (∅ : Set (Sym2 nodal.carrier)) := by
    rw [← Finset.coe_empty]
    exact h.subset (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  exact h'

/-- The twofold disc is no embedding. -/
theorem not_isEmbedded_twofold : ¬ twofold.IsEmbedded := fun h =>
  half_ne (h.2.1 (isNodeSet_halves _ _ (Finset.mem_singleton_self _)).1)

/-- A family with the nodal curve alone, without its normalisation. -/
abbrev lone : CurveFamily standing twofoldClass where
  Label := Unit
  curve _ := nodal
  eq_of_isomorphic _ _ _ := rfl
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt _ := ⟨0, isCurveAt_twofold.2⟩
  isCurveAt_time _ _ _ := isCurveAt_twofold.2

end SkeinsOnBranes.Cylinder
