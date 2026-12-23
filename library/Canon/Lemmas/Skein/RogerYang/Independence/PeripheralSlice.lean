/-
The representations of a punctured surface with parabolic punctures, in a free basis.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.RogerYang.Independence.RepVariety
import Canon.Lemmas.Surface.PuncturedBasis.Basic

/-!
# The representations with parabolic punctures

For a closed surface of genus `g` without `m + 1` centres of discs, the representations of the
fundamental group with trace `-2` at every loop round a centre are those of the slice of a free
basis adapted to the discs.  So of two polynomial functions with product zero on them, the first
is zero as soon as the second is even and not identically zero on them.

Route: the trace is a class function and unchanged by inversion, and the circle round a centre
represents a word of `Surface.peripheralWord` or its inverse in the basis of
`Surface.exists_mulEquiv_freeGroup_punctured`.

## Main results

* `Skein.RogerYang.RelativeVariety.exists_mem_sliceReps_iff`: the basis.
* `Skein.RogerYang.RelativeVariety.eq_zero_of_mul_eq_zero_of_mem_parabolicReps`: the functions.
-/

open Matrix Metric Set Topology Function
open scoped MatrixGroups
open CharacterVariety (coordinateRing)

namespace Skein.RogerYang.RelativeVariety

variable {Sbar S : Type*} [TopologicalSpace Sbar] [TopologicalSpace S]

/-- The representations with trace `-2` at the loops round the centres of the discs. -/
def parabolicReps {p : ℕ} (ι : S → Sbar) (D : Fin p → EuclideanSpace ℝ (Fin 2) → Sbar) (x : S) :
    Set (FundamentalGroup S x →* SL(2, ℂ)) :=
  {r | ∀ k (c : C(Circle, S)), (∀ z, ι (c z) = D k (Surface.circlePlane z)) →
    ∀ w, FundamentalGroup.RepresentsLoop w c → (r w : Matrix (Fin 2) (Fin 2) ℂ).trace = -2}

/-- The trace of a representation at an inverse. -/
theorem trace_map_inv {Γ : Type*} [Group Γ] (r : Γ →* SL(2, ℂ)) (a : Γ) :
    Matrix.trace (r a⁻¹).1 = Matrix.trace (r a).1 := by
  rw [map_inv]
  change Matrix.trace (adjugate (r a).1) = Matrix.trace (r a).1
  rw [adjugate_fin_two, trace_fin_two, trace_fin_two]
  simp [add_comm]

/-- The trace of a representation is a class function. -/
theorem trace_map_eq_of_isConj {Γ : Type*} [Group Γ] (r : Γ →* SL(2, ℂ)) {a b : Γ}
    (h : IsConj a b) : Matrix.trace (r a).1 = Matrix.trace (r b).1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [map_mul, map_mul, map_inv]
  change Matrix.trace (r a).1 = Matrix.trace ((r c).1 * (r a).1 * adjugate (r c).1)
  rw [trace_mul_cycle, adjugate_mul, (r c).2, one_smul, Matrix.one_mul]

variable [T2Space Sbar] {g m : ℕ} {ι : S → Sbar}
  {D : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) → Sbar}

/-- **The parabolic representations in a free basis.** -/
theorem exists_mem_sliceReps_iff (hT : Surface.IsOfType Sbar g 0 0) (hι : IsEmbedding ι)
    (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hιr : range ι = (range fun k => D k 0)ᶜ) (x : S) :
    ∃ ψ : FundamentalGroup S x ≃* FreeGroup (SurfaceGen g m),
      ∀ r, r ∈ sliceReps ψ ↔ r ∈ parabolicReps ι D x := by
  obtain ⟨ψ, hψ⟩ := Surface.exists_mulEquiv_freeGroup_punctured hT hι hD hdisj hιr x
  -- the circles round the centres lie in the surface
  have hmem : ∀ k z, D k (Surface.circlePlane z) ∈ range ι := fun k z => by
    rw [hιr]
    rintro ⟨l, hl⟩
    rcases eq_or_ne l k with rfl | hlk
    · simpa [← (hD l).injective hl] using Surface.norm_circlePlane z
    · exact disjoint_left.1 (hdisj hlk) ⟨0, by simp, hl⟩
        ⟨Surface.circlePlane z, by simp [Surface.norm_circlePlane], rfl⟩
  have hcirc : Continuous Surface.circlePlane := by
    unfold Surface.circlePlane
    fun_prop
  let c : Fin (m + 1) → C(Circle, S) := fun k =>
    ⟨fun z => hι.toHomeomorph.symm ⟨_, hmem k z⟩,
      hι.toHomeomorph.symm.continuous.comp (((hD k).continuous.comp hcirc).subtype_mk _)⟩
  have hc : ∀ k z, ι (c k z) = D k (Surface.circlePlane z) := fun k z =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  have hword : ∀ r : FundamentalGroup S x →* SL(2, ℂ), r ∈ sliceReps ψ ↔
      ∀ k, Matrix.trace (r (ψ.symm (Surface.peripheralWord g m k))).1 = -2 := fun r => by
    rw [sliceReps, mem_ofPred_eq, Fin.forall_fin_succ']
    simp only [Surface.peripheralWord_castSucc, Surface.peripheralWord_last, map_inv ψ.symm,
      trace_map_inv]
  refine ⟨ψ, fun r => (hword r).trans ⟨fun h k d hd w hw => ?_, fun h k => ?_⟩⟩
  all_goals
    obtain ⟨ε, hε⟩ := hψ k
    have htr : Matrix.trace (r (ψ.symm (Surface.peripheralWord g m k ^ (ε : ℤ)))).1 =
        Matrix.trace (r (ψ.symm (Surface.peripheralWord g m k))).1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [Units.val_one, _root_.zpow_one]
      · rw [Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv ψ.symm, trace_map_inv]
  · rw [trace_map_eq_of_isConj r (hw.isConj (hε d hd)), htr, h k]
  · rw [← htr]
    exact h k _ (hc k) _ (hε _ (hc k))

/-- **Functions on the parabolic representations.**  If `f G = 0` on them, `G` is not zero
somewhere on them and is unchanged by signs, then `f` is zero on them. -/
theorem eq_zero_of_mul_eq_zero_of_mem_parabolicReps (hT : Surface.IsOfType Sbar g 0 0)
    (hι : IsEmbedding ι) (hD : ∀ k, IsOpenEmbedding (D k))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hιr : range ι = (range fun k => D k 0)ᶜ) (x : S) (hgm : 1 < 2 * g + m)
    {f G : (FundamentalGroup S x →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ coordinateRing (FundamentalGroup S x))
    (hG : G ∈ coordinateRing (FundamentalGroup S x))
    (heven : ∀ r ∈ parabolicReps ι D x, ∀ r' ∈ parabolicReps ι D x,
      (∀ γ, r' γ = r γ ∨ r' γ = -r γ) → G r' = G r)
    (h : ∀ r ∈ parabolicReps ι D x, f r * G r = 0)
    (hne : ∃ r ∈ parabolicReps ι D x, G r ≠ 0) :
    ∀ r ∈ parabolicReps ι D x, f r = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_mem_sliceReps_iff hT hι hD hdisj hιr x
  rw [← Set.ext hψ] at heven h hne ⊢
  exact eq_zero_of_mul_eq_zero_of_mem_sliceReps ψ hgm hf hG heven h hne

end Skein.RogerYang.RelativeVariety
