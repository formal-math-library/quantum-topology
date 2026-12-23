import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Lines
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ProjectiveLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineBundle

/-!
# The braid without its first letter

The map from the space of a braid word to that of the word without its first letter is closed. Its
fibres are projective lines, and the unit vectors in the line of the first strand of the letter form
spheres over them.
-/

open scoped lp ComplexConjugate
open Soergel InnerProductSpace StatementNotions.WebsterWilliamson Set

noncomputable section

namespace WebsterWilliamson

theorem copy_add_injective {a b a' b' : ℂ} {u v : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : a • copy 0 u + b • copy 1 v = a' • copy 0 u + b' • copy 1 v) : a = a' ∧ b = b' := by
  have h₁ : (a - a') • copy 0 u + (b - b') • copy 1 v = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self]
  have h₂ : (a - a', b - b') = (0 : ℂ × ℂ) := by_contra fun h ↦ copy_add_ne_zero h hu hv h₁
  exact ⟨sub_eq_zero.1 (congrArg Prod.fst h₂), sub_eq_zero.1 (congrArg Prod.snd h₂)⟩

namespace OpenBraid

variable {n : ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

/-- The lines of the strands before the first letter. -/
abbrev firstLine (w : List (Fin (n - 1) × Bool)) (q : Fin n) : C(OpenBraid w, Line) :=
  (Coordinates.isEquivariant_first w q).line

/-- The lines of the strands after the last letter. -/
abbrev lastLine (w : List (Fin (n - 1) × Bool)) (q : Fin n) : C(OpenBraid w, Line) :=
  (Coordinates.isEquivariant_last w q).line

theorem firstLine_eq_iff {x y : Coordinates w} {q : Fin n} :
    firstLine w q (mk x) = firstLine w q (mk y) ↔ ∃ c : ℂˣ, y.first q = (c : ℂ) • x.first q := by
  rw [IsEquivariant.line_mk, IsEquivariant.line_mk]
  exact UnitVector.line_normalize_eq_iff (x.first_ne_zero q) (y.first_ne_zero q)

/-- A point is determined by the braid without its first letter and the line of a strand. -/
theorem ext_tail {y y' : OpenBraid (l :: w)} (h : tail y = tail y')
    (h' : firstLine (l :: w) (hi n l.1) y = firstLine (l :: w) (hi n l.1) y') : y = y' := by
  obtain ⟨x, hx⟩ := isOpenQuotientMap_mk.surjective (tail y)
  obtain ⟨r, rfl⟩ := exists_eq_mk_cons hx.symm
  obtain ⟨r', rfl⟩ := exists_eq_mk_cons (h.symm.trans hx.symm)
  obtain ⟨c, hc⟩ := firstLine_eq_iff.1 h'
  rw [Coordinates.first_hi, Coordinates.first_hi, hiVector, hiVector, smul_add, smul_smul,
    smul_smul] at hc
  obtain ⟨h₁, h₂⟩ := copy_add_injective (x.first_ne_zero _) (x.first_ne_zero _) hc
  exact mk_cons_eq_mk_cons_iff.2 ⟨c, Prod.ext h₁ h₂⟩

/-- Without letters, a point is determined by its lines. -/
theorem ext_nil {y y' : OpenBraid ([] : List (Fin (n - 1) × Bool))}
    (h : ∀ q, firstLine [] q y = firstLine [] q y') : y = y' := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  obtain ⟨x', rfl⟩ := isOpenQuotientMap_mk.surjective y'
  choose c hc using fun q ↦ firstLine_eq_iff.1 (h q)
  exact mk_eq_mk_iff.2 ⟨⟨fun _ ↦ c, fun a ↦ a.elim0⟩,
    Prod.ext (funext fun a ↦ a.elim0) (funext fun q ↦ Subtype.ext (hc q).symm)⟩

instance : T2Space (OpenBraid w) := by
  induction w with
  | nil =>
    exact .of_injective_continuous (f := fun y q ↦ firstLine [] q y)
      (fun y y' h ↦ ext_nil (congrFun h)) (continuous_pi fun q ↦ (firstLine [] q).continuous)
  | cons l w ih =>
    exact .of_injective_continuous (f := fun y ↦ (tail y, firstLine (l :: w) (hi n l.1) y))
      (fun y y' h ↦ ext_tail (congrArg Prod.fst h) (congrArg Prod.snd h))
      (tail.continuous.prodMk (firstLine (l :: w) _).continuous)

/-- The point over given coordinates with a row in the unit sphere. -/
def spherePoint (z : PlaneSphere × Coordinates w) : OpenBraid (l :: w) :=
  mk (.cons l ⟨(z.1.1 0, z.1.1 1), fun h ↦ by
    have h₀ : z.1.1 = 0 := by
      ext i
      fin_cases i
      exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    have := mem_sphere_zero_iff_norm.1 z.1.2
    rw [h₀, norm_zero] at this
    exact zero_ne_one this⟩ z.2)

theorem continuous_spherePoint :
    Continuous (spherePoint : PlaneSphere × Coordinates w → OpenBraid (l :: w)) := by
  refine mk.continuous.comp (Coordinates.continuous_cons.comp (.prodMk (.subtype_mk ?_ _)
    continuous_snd))
  fun_prop

/-- Every row is proportional to one in the unit sphere. -/
theorem exists_spherePoint_eq {y : OpenBraid (l :: w)} {x : Coordinates w} (h : tail y = mk x) :
    ∃ v : PlaneSphere, spherePoint (v, x) = y := by
  obtain ⟨r, rfl⟩ := exists_eq_mk_cons h
  have h₀ : !₂[r.1.1, r.1.2] ≠ 0 := fun h ↦ r.2 (Prod.ext (congrArg (· 0) h) (congrArg (· 1) h))
  have h₁ := norm_ne_zero_iff.2 h₀
  refine ⟨⟨((‖!₂[r.1.1, r.1.2]‖⁻¹ : ℝ) : ℂ) • !₂[r.1.1, r.1.2], ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ h₁]
  · refine mk_cons_eq_mk_cons_iff.2 ⟨Units.mk0 (‖!₂[r.1.1, r.1.2]‖ : ℂ) (by simpa using h₀), ?_⟩
    have h₂ : (‖!₂[r.1.1, r.1.2]‖ : ℂ) ≠ 0 := by simpa using h₀
    refine Prod.ext ?_ ?_ <;> simp [h₂]

theorem isClosedMap_tail : IsClosedMap (tail : OpenBraid (l :: w) → OpenBraid w) := fun Z hZ ↦ by
  refine isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage.1 ?_
  have h : mk ⁻¹' (tail '' Z) = Prod.snd ''
      ((spherePoint : PlaneSphere × Coordinates w → OpenBraid (l :: w)) ⁻¹' Z) := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨_, hz, rfl⟩⟩
    obtain ⟨v, rfl⟩ := exists_spherePoint_eq hyx
    exact ⟨(v, x), hy, rfl⟩
  rw [h]
  exact isClosedMap_snd_of_compactSpace _ (hZ.preimage continuous_spherePoint)

theorem isCompact_tail_fibre (x : OpenBraid w) :
    IsCompact ((tail : OpenBraid (l :: w) → OpenBraid w) ⁻¹' {x}) := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective x
  convert isCompact_range (continuous_spherePoint.comp (.prodMk_left x))
  ext y
  exact ⟨exists_spherePoint_eq, fun ⟨v, hv⟩ ↦ hv ▸ rfl⟩

end OpenBraid

end WebsterWilliamson
