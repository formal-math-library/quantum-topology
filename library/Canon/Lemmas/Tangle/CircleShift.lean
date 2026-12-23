/-
Moving the base points of the closed curves of a tangle.
-/
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Tangle.Diagram

/-!
# Moving the base points of the closed curves of a tangle

A closed component of a parametrised tangle is a curve of period `1`, and the point of parameter
`0` on it is an arbitrary base point.  Translating the parameter of each closed curve by a
constant gives a parametrised tangle with the same arcs that is a reparametrisation of the
original one.  It has the same image and the same set of points with velocity vectors, hence the
same plane diagram.

## Main results

* `TangleB.exists_shift`: the tangle whose `j`-th closed curve is `t ↦ T.circle j (t + τ j)`.
* `TangleB.exists_shift_generic`: it is in generic position if `T` is.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A translation of the real line is an increasing diffeomorphism. -/
theorem isIncrDiffeo_add_const (τ : ℝ) : IsIncrDiffeo fun t : ℝ => t + τ := by
  refine ⟨contDiff_id.add contDiff_const, fun t => ?_, fun y => ⟨y - τ, by simp⟩⟩
  have h : HasDerivAt (fun t : ℝ => t + τ) 1 t := (hasDerivAt_id t).add_const τ
  rw [h.deriv]
  exact one_pos

/-- The points with velocity vectors of a closed curve do not change when its parameter is
translated by a constant. -/
theorem range_jet_comp_add_const (f : ℝ → ℝ × ℝ × ℝ) (τ : ℝ) :
    (range fun t : ℝ => ((fun s => f (s + τ)) t, deriv (fun s => f (s + τ)) t)) =
      range fun t : ℝ => (f t, deriv f t) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t + τ, by simp only [deriv_comp_add_const]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t - τ, ?_⟩
    simp only [deriv_comp_add_const, sub_add_cancel]

/-- Moving the base points of the closed curves: for every choice of shifts `τ j` there is a
tangle with the arcs of `T` whose `j`-th closed curve is `t ↦ T.circle j (t + τ j)`.  It is a
reparametrisation of `T`, lies in the same box, and has the same image and the same points with
velocity vectors as `T`. -/
theorem exists_shift (T : TangleB a c) (τ : Fin c → ℝ) :
    ∃ T₀ : TangleB a c, T.IsReparam T₀ ∧ T₀.width = T.width ∧ T₀.height = T.height ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T₀.arc i t = T.arc i t) ∧
      (∀ j t, T₀.circle j t = T.circle j (t + τ j)) ∧
      T₀.carrier = T.carrier ∧ T₀.jets = T.jets := by
  have hT : T.IsReparamOf T.width T.height T.arc fun j t => T.circle j (t + τ j) :=
    ⟨1, 1, fun _ t => t, fun j t => t + τ j, rfl, rfl,
      fun i => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => rfl⟩,
      fun j => ⟨isIncrDiffeo_add_const (τ j), fun t => add_right_comm t 1 (τ j),
        fun t => rfl⟩⟩
  have hrep : T.IsReparam (mkOfReparam T.width T.height T.arc
      (fun j t => T.circle j (t + τ j)) T.arc_contDiff ⟨T, hT⟩) :=
    isReparam_mkOfReparam T.arc_contDiff ⟨T, hT⟩ hT
  refine ⟨mkOfReparam T.width T.height T.arc (fun j t => T.circle j (t + τ j))
    T.arc_contDiff ⟨T, hT⟩, hrep, rfl, rfl, fun i t _ => rfl, fun j t => rfl,
    hrep.carrier_eq.symm, ?_⟩
  ext p
  have hcirc : ∀ k, (∃ t : ℝ, p = ((fun s => T.circle k (s + τ k)) t,
      deriv (fun s => T.circle k (s + τ k)) t)) ↔ ∃ t : ℝ, p = (T.circle k t,
      deriv (T.circle k) t) := by
    intro k
    have h := Set.ext_iff.1 (range_jet_comp_add_const (T.circle k) (τ k)) p
    simp only [mem_range, eq_comm] at h
    simpa only [eq_comm] using h
  simp only [jets, mem_ofPred_eq]
  exact or_congr Iff.rfl (exists_congr hcirc)

/-- Moving the base points of the closed curves of a tangle in generic position: for every
choice of parameters `τ j` there is a reparametrisation of `T` in generic position, with the
same image, whose `j`-th closed curve starts at the point `T.circle j (τ j)`. -/
theorem exists_shift_generic (T : TangleB a c) (hT : T.HasGenericProjection) (τ : Fin c → ℝ) :
    ∃ T₀ : TangleB a c, T.IsReparam T₀ ∧ T₀.width = T.width ∧ T₀.height = T.height ∧
      (∀ j, T₀.circle j 0 = T.circle j (τ j)) ∧
      T₀.carrier = T.carrier ∧ T₀.HasGenericProjection := by
  obtain ⟨T₀, hrep, hw, hh, -, hcirc, hcar, hjets⟩ := T.exists_shift τ
  refine ⟨T₀, hrep, hw, hh, fun j => ?_, hcar, ?_⟩
  · rw [hcirc j 0, zero_add]
  · unfold HasGenericProjection
    rw [hjets, hcar]
    exact hT

end TangleB
