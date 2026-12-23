import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Canon.Other.Proofs.Lemmas.Analysis.PolynomialInterpolation
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Chart
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Perturbations of a height

Cubic polynomials of the coordinates of the two level charts, cut off, times polynomials of the
four coordinates of the sphere form a finite dimensional space of smooth functions on the sphere.
Where a cutoff is one its second order jets at three distinct points take all values.

## Main definitions

* `Canon.GordonLuecke.perturbation`, `Canon.GordonLuecke.chartPerturbation`

## Main results

* `Canon.GordonLuecke.exists_chartPerturbation_eventuallyEq`
* `Canon.GordonLuecke.exists_chartPerturbation_vanishes`
* `Canon.GordonLuecke.exists_polyPiece_jet`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

local instance perturbation_fact_four :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The polynomials in time and position of degree at most four. -/
abbrev Pieces := polyFunctions (ℝ × ℂ) 4

/-- The coordinates of a piece in a basis. -/
abbrev Coefficients := Fin (finrank ℝ Pieces) → ℝ

/-- The polynomial with the given coordinates. -/
def polyPiece : Coefficients →ₗ[ℝ] ℝ × ℂ → ℝ :=
  Pieces.subtype.comp (finBasis ℝ Pieces).equivFun.symm.toLinearMap

/-- Every polynomial of degree at most four is a piece. -/
theorem exists_polyPiece_eq {f : ℝ × ℂ → ℝ} (hf : f ∈ Pieces) : ∃ m, polyPiece m = f :=
  ⟨(finBasis ℝ Pieces).equivFun ⟨f, hf⟩, congrArg Subtype.val
    ((finBasis ℝ Pieces).equivFun.symm_apply_apply ⟨f, hf⟩)⟩

/-- The pieces are smooth. -/
theorem contDiff_polyPiece (m : Coefficients) : ContDiff ℝ ∞ (polyPiece m) :=
  polyFunctions.contDiff ((finBasis ℝ Pieces).equivFun.symm m).2

/-- A cubic of the position and one moving linearly in time make a piece. -/
theorem cubic_mem_pieces (q q' : BirthJet.Cubic ℂ) :
    (fun z : ℝ × ℂ => q.eval z.2 + z.1 * q'.eval z.2) ∈ Pieces := by
  let e := finBasis ℝ ℂ
  let σ : ℝ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  have hquad : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (fun z : ℝ × ℂ => B z.2 z.2) ∈ polyFunctions (ℝ × ℂ) 2 := fun B => by
    have h : (fun z : ℝ × ℂ => B z.2 z.2) =
        ∑ i, ⇑((e.coord i).toContinuousLinearMap.comp σ) * ⇑((B (e i)).comp σ) := funext fun z => by
      have key : ∀ w, B w z.2 = ∑ i, e.repr w i * B (e i) z.2 := fun w => by
        conv_lhs => rw [← e.sum_repr w]
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
      simpa [σ] using key z.2
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      polyFunctions.mul_mem (polyFunctions.linear_mem _) (polyFunctions.linear_mem _)
  have hcubic : ∀ q : BirthJet.Cubic ℂ,
      (fun z : ℝ × ℂ => q.eval z.2) ∈ polyFunctions (ℝ × ℂ) 3 := fun q => by
    have h : (fun z : ℝ × ℂ => q.eval z.2) = ⇑(q.1.comp σ) + (fun z : ℝ × ℂ => q.2.1 z.2 z.2) +
        ∑ i, ⇑((e.coord i).toContinuousLinearMap.comp σ) * fun z : ℝ × ℂ => q.2.2 i z.2 z.2 :=
      funext fun z => by simp [BirthJet.Cubic.eval, σ, e]
    rw [h]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (polyFunctions.mono (by norm_num) (polyFunctions.linear_mem _))
      (polyFunctions.mono (by norm_num) (hquad _)))
      (Submodule.sum_mem _ fun i _ =>
        polyFunctions.mul_mem (polyFunctions.linear_mem _) (hquad _))
  exact Submodule.add_mem _ (polyFunctions.mono (by norm_num) (hcubic q))
    (polyFunctions.mul_mem (polyFunctions.linear_mem (ContinuousLinearMap.fst ℝ ℝ ℂ)) (hcubic q'))

/-- The separating polynomials. -/
abbrev Separators := polyFunctions E4 (3 * (3 * 3))

/-- The coefficients of a perturbation: for each chart and each separating polynomial of a basis,
the coefficients of a piece. -/
abbrev Parameters := Bool → Fin (finrank ℝ Separators) → Coefficients

variable (ψ : Bool → SphereThree → ℝ)

/-- The perturbation with the given cutoffs and coefficients. -/
def perturbation : Parameters →ₗ[ℝ] SphereThree → ℝ where
  toFun c x := ∑ b, ψ b x *
    ∑ i, (finBasis ℝ Separators i).1 x.1 * polyPiece (c b i) (levelInv b x)
  map_add' c c' := funext fun x => by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a c := funext fun x => by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

/-- The perturbation read in a level chart. -/
def chartPerturbation (b : Bool) : Parameters →ₗ[ℝ] ℝ × ℂ → ℝ :=
  (LinearMap.funLeft ℝ ℝ (levelPoint b)).comp (perturbation ψ)

@[simp] theorem chartPerturbation_apply (b : Bool) (c : Parameters) (q : ℝ × ℂ) :
    chartPerturbation ψ b c q = perturbation ψ c (levelPoint b q) :=
  rfl

variable {ψ}

/-- Where all cutoffs vanish, so do the perturbations. -/
theorem perturbation_eq_zero {x : SphereThree} (h : ∀ b, ψ b x = 0) (c : Parameters) :
    perturbation ψ c x = 0 := by
  show ∑ b, ψ b x * ∑ i, (finBasis ℝ Separators i).1 x.1 * polyPiece (c b i) (levelInv b x) = 0
  exact Finset.sum_eq_zero fun b _ => by rw [h b, zero_mul]

/-- A cut off piece is smooth on the whole sphere. -/
theorem contMDiff_cutPiece {b : Bool} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
    (hsupp : tsupport (ψ b) ⊆ range (levelPoint b)) (m : Coefficients) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ψ b x * polyPiece m (levelInv b x) := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hx' : x ∈ tsupport (ψ b) := tsupport_mul_subset_left hx
  exact (hψ x).mul ((contDiff_polyPiece m).contMDiff.contMDiffAt.comp x
    ((contMDiffOn_levelInv b).contMDiffAt
      ((isOpenEmbedding_levelPoint b).isOpen_range.mem_nhds (hsupp hx'))))

/-- A perturbation supported in the charts is smooth. -/
theorem contMDiff_perturbation (hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
    (hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b)) (c : Parameters) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (perturbation ψ c) := by
  show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ∑ b, ψ b x *
    ∑ i, (finBasis ℝ Separators i).1 x.1 * polyPiece (c b i) (levelInv b x)
  refine contMDiff_finsetSum fun b _ => ?_
  simp only [Finset.mul_sum]
  refine contMDiff_finsetSum fun i _ => ?_
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : SphereThree => (finBasis ℝ Separators i).1 x.1 :=
    (polyFunctions.contDiff (finBasis ℝ Separators i).2).contMDiff.comp contMDiff_coe_sphere
  exact (h.mul (contMDiff_cutPiece (hψ b) (hsupp b) (c b i))).congr fun x => by
    simp only [Pi.mul_apply]
    ring

/-- The coefficients of a separating polynomial times a piece in one chart. -/
def single (b : Bool) (β : Separators) (m : Coefficients) : Parameters :=
  Pi.single b fun i => (finBasis ℝ Separators).repr β i • m

/-- The perturbation of one separating polynomial times one piece. -/
theorem perturbation_single (b : Bool) (β : Separators) (m : Coefficients) (x : SphereThree) :
    perturbation ψ (single b β m) x = β.1 x.1 * (ψ b x * polyPiece m (levelInv b x)) := by
  have hβ : β.1 x.1 = ∑ i, (finBasis ℝ Separators).repr β i * (finBasis ℝ Separators i).1 x.1 := by
    have h := congrArg (fun z : Separators => (z : E4 → ℝ) x.1)
      ((finBasis ℝ Separators).sum_repr β).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  show ∑ b', ψ b' x * ∑ i, (finBasis ℝ Separators i).1 x.1 *
    polyPiece (single b β m b' i) (levelInv b' x) = _
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [single, Pi.single_eq_of_ne hb])
    (by simp), hβ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [single]
  ring

/-- Where the cutoff of a chart is one, every piece is the germ of a perturbation there. -/
theorem exists_chartPerturbation_eventuallyEq {b : Bool} {q : ℝ × ℂ}
    (h1 : ∀ᶠ x in 𝓝 (levelPoint b q), ψ b x = 1) (m : Coefficients) :
    ∃ c, chartPerturbation ψ b c =ᶠ[𝓝 q] polyPiece m := by
  refine ⟨single b ⟨fun _ => 1, polyFunctions.const_mem 1 _⟩ m, ?_⟩
  filter_upwards [(contMDiff_levelPoint b).continuous.continuousAt.eventually h1] with y hy
  rw [chartPerturbation_apply, perturbation_single, hy, levelInv_levelPoint]
  simp

/-- At three or fewer distinct points where the cutoffs are one, perturbations have the second
order jets of any pieces. -/
theorem exists_chartPerturbation_vanishes (hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
    (hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b)) {k : ℕ} (hk : k ≤ 3)
    {b : Fin k → Bool} {q : Fin k → ℝ × ℂ}
    (hinj : Injective fun l => levelPoint (b l) (q l))
    (h1 : ∀ l, ∀ᶠ x in 𝓝 (levelPoint (b l) (q l)), ψ (b l) x = 1) (m : Fin k → Coefficients) :
    ∃ c, ∀ l, VanishesToOrder 3
      (fun y => chartPerturbation ψ (b l) c y - polyPiece (m l) y) (q l) := by
  classical
  choose β hβm hβl hβj using exists_separating_polynomial (E := E4) (r := 3)
    (p := fun l => (levelPoint (b l) (q l)).1) (Subtype.val_injective.comp hinj)
  have hmem : ∀ l, β l ∈ Separators := fun l =>
    polyFunctions.mono (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 3 hk)) (hβm l)
  refine ⟨∑ j, single (b j) ⟨β j, hmem j⟩ (m j), fun l => ?_⟩
  have hemb : ContDiff ℝ ∞ fun y : ℝ × ℂ => (levelPoint (b l) y).1 :=
    (contMDiff_coe_sphere.comp (contMDiff_levelPoint (b l))).contDiff
  have hpiece : ∀ j, ContDiff ℝ ∞ fun y : ℝ × ℂ =>
      ψ (b j) (levelPoint (b l) y) * polyPiece (m j) (levelInv (b j) (levelPoint (b l) y)) :=
    fun j => ((contMDiff_cutPiece (hψ _) (hsupp _) (m j)).comp
      (contMDiff_levelPoint (b l))).contDiff
  have hmain : VanishesToOrder 3 (fun y => (β l (levelPoint (b l) y).1 - 1) *
      polyPiece (m l) y + ∑ j ∈ Finset.univ.erase l, β j (levelPoint (b l) y).1 *
        (ψ (b j) (levelPoint (b l) y) * polyPiece (m j) (levelInv (b j) (levelPoint (b l) y))))
      (q l) :=
    (((hβl l).comp (u := fun y => (levelPoint (b l) y).1) hemb.contDiffAt).mul_right
      (contDiff_polyPiece _).contDiffAt).add (VanishesToOrder.sum fun j hj =>
        ((hβj j l (Finset.ne_of_mem_erase hj).symm).comp
          (u := fun y => (levelPoint (b l) y).1) hemb.contDiffAt).mul_right
            (hpiece j).contDiffAt)
  suffices e : (fun y => chartPerturbation ψ (b l) (∑ j, single (b j) ⟨β j, hmem j⟩ (m j)) y -
      polyPiece (m l) y) =ᶠ[𝓝 (q l)] _ from
    ⟨hmain.1.congr_of_eventuallyEq e, fun j hj =>
      ((e.iteratedFDeriv ℝ j).eq_of_nhds).trans (hmain.2 j hj)⟩
  filter_upwards [(contMDiff_levelPoint (b l)).continuous.continuousAt.eventually (h1 l)] with y hy
  rw [chartPerturbation_apply, map_sum, Finset.sum_apply]
  simp only [perturbation_single]
  rw [← Finset.add_sum_erase Finset.univ (fun j => β j (levelPoint (b l) y).1 *
    (ψ (b j) (levelPoint (b l) y) * polyPiece (m j) (levelInv (b j) (levelPoint (b l) y))))
    (Finset.mem_univ l), hy, levelInv_levelPoint]
  ring

/-- A family of linear functions of the coefficients, each value of which is continuous, is
jointly continuous. -/
theorem continuous_apply_parameters {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : Y → Parameters →ₗ[ℝ] F) (hL : ∀ c, Continuous fun y => L y c) :
    Continuous fun z : Parameters × Y => L z.2 z.1 := by
  have hA : Continuous fun y => (LinearMap.toContinuousLinearMap (L y) : Parameters →L[ℝ] F) :=
    continuous_clm_apply.2 fun c => hL c
  exact ((hA.comp continuous_snd).clm_apply continuous_fst).congr fun z => rfl

open BirthJet in
/-- The pieces have all values of the height, its differential in space and the second derivative
at a vector. -/
theorem exists_polyPiece_jet (q : ℝ × ℂ) {v : ℂ} (hv : v ≠ 0) (a : ℝ) (ξ η : ℂ →L[ℝ] ℝ) :
    ∃ m, polyPiece m q = a ∧ spaceD (polyPiece m) q = ξ ∧
      spaceD (dir v (polyPiece m)) q = η := by
  obtain ⟨m, hm⟩ := exists_badEquations_eq (U := univ) (Λ := polyPiece) (b := fun _ => (1 : ℝ))
    true contDiff_const (fun z _ p p' => (exists_polyPiece_eq (cubic_mem_pieces p p')).imp
      fun m hm => EventuallyEq.of_eq (hm.trans (funext fun y => (one_mul _).symm)))
    (fun _ _ => one_ne_zero) (mem_univ q) hv (ξ, η, 0)
  simp only [badEquations, Prod.mk.injEq] at hm
  obtain ⟨k, hk⟩ := exists_polyPiece_eq
    (polyFunctions.const_mem (E := ℝ × ℂ) (a - polyPiece m q) 4)
  have he : polyPiece (m + k) = fun y => polyPiece m y + (a - polyPiece m q) := funext fun y => by
    rw [map_add, Pi.add_apply, hk]
  have hs : ∀ y, spaceD (polyPiece (m + k)) y = spaceD (polyPiece m) y := fun y => by
    rw [he, spaceD, spaceD, fderiv_add_const]
  refine ⟨m + k, by rw [he]; ring, (hs q).trans hm.1, ?_⟩
  rw [show dir v (polyPiece (m + k)) = dir v (polyPiece m) from
    funext fun y => by simp only [dir, hs]]
  exact hm.2.1

end Canon.GordonLuecke

end
