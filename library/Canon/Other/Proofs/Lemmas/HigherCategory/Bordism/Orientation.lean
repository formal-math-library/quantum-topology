import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.HigherCategory.SegalSpace.ObjectSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The orientation of objects of framed bordisms

An object of framed bordisms projects submersively to the times, so the determinant of the time
components of its framing has no zeros. Whether some point over the centre of the box has a
positive determinant is constant on the components of the space of objects.

## Main definitions

* `Canon.Bordism.Framing.timeDet`: the determinant of the time components of a framing.
* `Canon.Bordism.IsPositiveObject`: some point over the centre is positively framed.
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.Bordism

variable {n l : ℕ} {a b : SimplexCategory}

/-- The determinant of the time components of the vectors of a framing. -/
noncomputable def Framing.timeDet {T : Set (Point n a.len)} (φ : Framing T) (p : T) : ℝ :=
  Matrix.det (Matrix.of fun i j ↦ (φ.vec p i).2 j)

/-- The determinant of the time components is continuous. -/
theorem Framing.continuous_timeDet {T : Set (Point n a.len)} (φ : Framing T) :
    Continuous φ.timeDet :=
  (continuous_matrix fun i j ↦ (continuous_apply j).comp
    (continuous_snd.comp ((continuous_apply i).comp φ.continuous_vec))).matrix_det

/-- A change of framing multiplies the determinant by that of the matrix. -/
theorem Framing.timeDet_changeBy {T : Set (Point n a.len)}
    (g : C(TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ)) (φ : Framing T) (p : T) :
    (φ.changeBy g).timeDet p =
      (g p.1.2 : Matrix (Fin n) (Fin n) ℝ).det * φ.timeDet p := by
  rw [Framing.timeDet, Framing.timeDet, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Framing.changeBy, frameSMul, Matrix.mul_apply, Prod.snd_sum]

/-- Where the vertical tangent space surjects onto the times, the determinant is not zero. -/
theorem Framing.timeDet_ne_zero {T : Set (Point n a.len)} (φ : Framing T) (p : T)
    (hsurj : ∀ w : Fin n → ℝ, ∃ v ∈ verticalTangent T p.1, v.2 = w) : φ.timeDet p ≠ 0 := by
  have hli : LinearIndependent ℝ fun i ↦ (φ.vec p i).2 := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun w _ ↦ ?_) (by simp)
    obtain ⟨v, hv, rfl⟩ := hsurj w
    rw [← φ.span_eq p] at hv
    have h := Submodule.mem_map_of_mem
      (f := LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)) hv
    rw [Submodule.map_span, ← range_comp] at h
    exact h
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i j ↦ (φ.vec p i).2 j) |>.1
      hli)).ne_zero

namespace BordismFamily

variable (σ : BordismFamily n 1 (fun _ ↦ 0) l)

/-- With one label the union of the parts is the part. -/
theorem total_one : σ.total = σ.part 0 :=
  subset_antisymm (iUnion_subset fun β ↦ (Subsingleton.elim β 0) ▸ subset_rfl)
    (subset_iUnion _ 0)

/-- The union of the parts of a family with one label is a family of bordisms. -/
theorem isBordismFamily_total_one : IsBordismFamily σ.intervals σ.total :=
  σ.total_one ▸ σ.isBordismFamily 0

/-- With one interval in each direction the vertical tangent spaces surject onto the times. -/
theorem surjects_times {p : Point n l} (hp : p ∈ σ.total) (w : Fin n → ℝ) :
    ∃ v ∈ verticalTangent σ.total p, v.2 = w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  · have h := σ.isBordismFamily_total_one.mem_box p hp ⟨0, hn⟩
    obtain ⟨v, hv, hvw⟩ := σ.isBordismFamily_total_one.submersive p hp ⟨0, hn⟩ 0
        (Ioo_subset_Icc_self h)
      w
    exact ⟨v, hv, funext fun j ↦ hvw j (Nat.zero_le _)⟩

/-- The centre of the box over a parameter. -/
noncomputable def centre (s : TopologicalSimplex l) : Fin n → ℝ :=
  fun i ↦ ((σ.intervals i).lo 0 s + (σ.intervals i).hi 0 s) / 2

/-- The centre depends continuously on the parameter. -/
theorem continuous_centre : Continuous σ.centre :=
  continuous_pi fun i ↦
    (((σ.intervals i).continuous_lo 0).add ((σ.intervals i).continuous_hi 0)).div_const 2

/-- The centre lies in the box. -/
theorem centre_mem_box (s : TopologicalSimplex l) : (σ.centre s, s) ∈ σ.intervals.box := fun i ↦ by
  have h := (σ.intervals i).lo_lt_hi 0 s
  have e : Fin.last 0 = (0 : Fin 1) := rfl
  simp only [centre, mem_Ioo, e]
  constructor <;> linarith

end BordismFamily

/-- Some point of the framed family lies over the centre at the parameter `s` and is positively
framed. -/
def StructuredFamily.HasPositivePointAt
    (σ : StructuredFamily (framingStructure n) 1 (fun _ ↦ 0) a) (s : TopologicalSimplex a.len) :
    Prop :=
  ∃ p : σ.family.total, timeParam p.1 = (σ.family.centre s, s) ∧ 0 < Framing.timeDet σ.str p

/-- Having a positively framed point over the centre does not depend on the parameter. -/
theorem StructuredFamily.hasPositivePointAt_iff
    (σ : StructuredFamily (framingStructure n) 1 (fun _ ↦ 0) a) (s t : TopologicalSimplex a.len) :
    σ.HasPositivePointAt s ↔ σ.HasPositivePointAt t :=
  have h := fun s t (h : σ.HasPositivePointAt s) ↦
    σ.family.isBordismFamily_total_one.exists_pos_over (fun _ hp ↦ σ.family.surjects_times hp)
      (Framing.continuous_timeDet σ.str)
      (fun p ↦ Framing.timeDet_ne_zero σ.str p (σ.family.surjects_times p.2))
      σ.family.continuous_centre σ.family.centre_mem_box h t
  ⟨h s t, h t s⟩

/-- Reindexing in the simplicial direction keeps positively framed points over the centre. -/
theorem StructuredFamily.hasPositivePointAt_reindex
    (σ : StructuredFamily (framingStructure n) 1 (fun _ ↦ 0) b) (f : a ⟶ b)
    (s : TopologicalSimplex a.len) :
    (σ.reindex some (fun _ ↦ OrderHom.id) f).HasPositivePointAt s ↔
      σ.HasPositivePointAt (TopologicalSimplex.map f s) := by
  constructor
  · rintro ⟨p, hp, hpos⟩
    exact ⟨(σ.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f).toBase p,
      congrArg (Prod.map id (TopologicalSimplex.map f)) hp, hpos⟩
  · rintro ⟨⟨⟨e, t⟩, hq⟩, hp, hpos⟩
    obtain ⟨he, rfl⟩ : e.2 = σ.family.centre (TopologicalSimplex.map f s) ∧
        t = TopologicalSimplex.map f s := Prod.ext_iff.1 hp
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    refine ⟨⟨(e, s), mem_iUnion.2 ⟨β, ?_, β, rfl, hβ⟩⟩, Prod.ext he rfl, hpos⟩
    show (e.2, s) ∈ _
    rw [he]
    exact (σ.reindex some (fun _ ↦ OrderHom.id) f).family.centre_mem_box s

/-- An object of framed bordisms has a positively framed point over the centre of its box. -/
def IsPositiveObject (x : GammaSpace.Object (PBordFr n)) : Prop :=
  StructuredFamily.HasPositivePointAt (a := ⦋0⦌) x (stdSimplex.vertex 0)

/-- Positivity agrees at the two ends of an edge of the space of objects. -/
theorem isPositiveObject_iff_of_edge {x y : GammaSpace.Object (PBordFr n)}
    (e : SSet.Edge (X := GammaSpace.objectSpace (PBordFr n)) x y) :
    IsPositiveObject x ↔ IsPositiveObject y := by
  refine Iff.trans (Iff.of_eq (congrArg IsPositiveObject e.src_eq.symm))
    (Iff.trans ?_ (Iff.of_eq (congrArg IsPositiveObject e.tgt_eq)))
  exact ((StructuredFamily.hasPositivePointAt_reindex (a := ⦋0⦌) (b := ⦋1⦌) e.edge
    (SimplexCategory.δ 1) (stdSimplex.vertex 0)).trans (StructuredFamily.hasPositivePointAt_iff _ _ _)).trans
      (StructuredFamily.hasPositivePointAt_reindex (a := ⦋0⦌) (b := ⦋1⦌) e.edge
        (SimplexCategory.δ 0) (stdSimplex.vertex 0)).symm

/-- Positivity is constant on the components of the space of objects. -/
theorem isPositiveObject_iff_of_π₀_eq {x y : GammaSpace.Object (PBordFr n)}
    (h : SSet.π₀.mk (X := GammaSpace.objectSpace (PBordFr n)) x = SSet.π₀.mk y) :
    IsPositiveObject x ↔ IsPositiveObject y :=
  Iff.of_eq (congrArg (SSet.π₀.lift IsPositiveObject
    fun _ _ e ↦ propext (isPositiveObject_iff_of_edge e)) h)

end Canon.Bordism
