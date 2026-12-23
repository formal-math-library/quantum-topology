/-
The value of `omega` on a good basis.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Bars
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellRecursion

/-!
# The value on a good basis

The two expansions of the symmetric function of a set of cells, along its upper and along its
lower ends, are the recursion of the determinant of hooks on the bars of the diagonal hooks of a
diagram.  The formula of Giambelli makes `omega` the signed Schur function of the diagram.

## Main results

* `SkeinStructure.PlaneCurve.omega_of_isGoodBasis`
-/

open Set Module
open SymmetricFunction (schur)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The two expansions on the bars. -/
theorem sum_shiftHom_barsOmega {d : ℕ} (A b : Fin d → ℕ) (hA : StrictAnti A) (hb : StrictAnti b)
    (hpos : ∀ i, 0 < A i) :
    ∑ T : Finset (Fin d), (-Polynomial.X) ^ T.card * shiftHom (barsOmega (lowerOn A T) b) =
      ∑ S ∈ (Finset.univ.filter fun j => 0 < b j).powerset,
        (-Polynomial.X) ^ S.card * Polynomial.C (barsOmega A (lowerOn b S)) := by
  classical
  have hdisj : Disjoint (topCells (barCells A b)) (freeBottoms (barCells A b)) := by
    rw [topCells_barCells A b hpos, freeBottoms_barCells A b hpos, Finset.disjoint_left]
    intro q h h'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h'
    have h1 : -(b j : ℤ) = (A i : ℤ) - 1 := congrArg Prod.snd hji
    have := hpos i
    have := (Finset.mem_filter.1 hj).2
    omega
  have key := sum_shiftHom_omega_cells (barCells A b) (injOn_snd_topCells A b hA hpos)
    (injOn_snd_bottomCells A b hb hpos) hdisj
  have hup : Function.Injective fun k => (k, (A k : ℤ) - 1) := fun _ _ h => congrArg Prod.fst h
  have hlow : Function.Injective fun k => (k, -(b k : ℤ)) := fun _ _ h => congrArg Prod.fst h
  rw [topCells_barCells A b hpos, freeBottoms_barCells A b hpos, Finset.powerset_image,
    Finset.powerset_image, Finset.sum_image (Finset.image_injective hup).injOn,
    Finset.sum_image (Finset.image_injective hlow).injOn, Finset.powerset_univ] at key
  simp only [Finset.card_image_of_injective _ hup, Finset.card_image_of_injective _ hlow] at key
  have hK : ∀ {K K' : Finset (Fin d × ℤ)}, K = K' →
      omega (shiftOp K) (markDual K) = omega (shiftOp K') (markDual K') := by
    rintro _ _ rfl
    rfl
  refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) (key.trans (Finset.sum_congr rfl
    fun S hS => ?_))
  · rw [barsOmega, hK (barCells_lowerOn_upper A b hpos T)]
  · rw [barsOmega, hK (barCells_lowerOn_lower A b S fun i hi =>
      (Finset.mem_filter.1 (Finset.mem_powerset.1 hS hi)).2)]

/-- **The value on a good basis.** On a good basis of a diagram `omega` is the signed Schur
function of the diagram. -/
theorem omega_of_isGoodBasis {ι : Type} [Fintype ι] [DecidableEq ι] {μ : YoungDiagram}
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {b : Basis μ.cells ℂ (ι → ℂ)}
    (hb : IsGoodBasis μ a η b) : omega a η = schurSign μ • schur ℤ μ := by
  obtain ⟨d, hd⟩ := exists_diagonal_length μ
  rw [omega_eq_barsOmega hd hb, ← hookDet_eq_schur hd]
  exact eq_hookDet_of_recursion (fun _ A c => barsOmega A c) barsOmega_fin_zero
    (fun _ A c _ _ h => constantCoeff_barsOmega A c h)
    (fun _ A c i _ hc he hp => barsOmega_eq_zero_of_tie_upper A c i hc he hp)
    (fun _ A c i hA hp _ he => barsOmega_eq_zero_of_tie_lower A c i hA hp he)
    (fun _ A c _ _ h h' => barsOmega_eq_zero_of_free A c h h')
    (fun _ A c _ _ h h' => barsOmega_drop A c h h')
    (fun _ A c => sum_shiftHom_barsOmega A c) _ _ (strictAnti_rowLen_sub hd)
    (strictAnti_colLen_sub hd) fun i => Nat.sub_pos_of_lt (lt_rowLen_of_lt hd i.2)

end SkeinStructure.PlaneCurve

end
