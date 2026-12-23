/-
The push-forward of the counts along an integral class does not depend on the datum.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# Push-forwards along integral classes

Capping a piece by solid tori along a multiple of an integral class multiplies the series by the
factor of the capping, so the push-forward of the series to the closed manifold is that of any of
its data.  So the push-forward along an integral class is the same for all data of a multiple.

## Main results

* `SeibergWitten.TorsionSide.push_eq_of_capping`: the push-forwards along integral classes.
-/

open GroupRing Module

noncomputable section

namespace SeibergWitten.TorsionSide

variable {K : Comparison} {rank : K.Piece → ℕ}
  {basis : ∀ P : K.Piece, Basis (Fin (rank P)) ℤ P.manifold.H}
  {Datum : K.Piece → Type} {cl : ∀ {P}, Datum P → Fin (rank P) → ℝ}
  {Zero : ∀ {P}, Datum P → Type} {cls : ∀ {P} {d : Datum P}, Zero d → P.manifold.H}
  {sgn : ∀ {P} {d : Datum P}, Zero d → ℤ}

/-- The level of a multiple of an integral class. -/
theorem constr_smul_intClass {E : TorusManifold} {n : ℕ} (b : Basis (Fin n) ℤ E.H) (c : ℝ)
    (α : E.H →+ ℤ) (h : E.H) : b.constr ℤ (c • intClass b α) h = c * α h := by
  have e := constr_intClass b α h
  rw [Basis.constr_apply_fintype] at e ⊢
  rw [← e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_left_comm]

/-- **The push-forward along an integral class does not depend on the datum**, if classes with
data are admissible, admissible classes extend over fillings, and capped pieces have on long
necks the series of the closed manifold. -/
theorem push_eq_of_capping
    (finite_le : ∀ {P} (d : Datum P) (k : ℝ),
      {z : Zero d | (basis P).constr ℤ (cl d) (cls z) ≤ k}.Finite)
    (exists_datum : ∀ P (x : Fin (rank P) → ℝ),
      (∀ i, ∃ g ∈ testClasses P.manifold i, (basis P).constr ℤ x g ≠ 0) →
        ∃ d : Datum P, cl d = x)
    (hfill : ∀ (P : K.Piece) (α : P.manifold.H →+ ℤ), P.manifold.IsAdmissible α →
      0 < P.manifold.numEnds → ∃ (M : K.Piece) (f : K.Fill P M) (β : M.manifold.H →+ ℤ),
        β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0)
    (hadm : ∀ {P} (α : P.manifold.H →+ ℤ) (r : ℝ) (d : Datum P), 0 < r →
      cl d = r • intClass (basis P) α → P.manifold.IsAdmissible α)
    (cap : ∀ {E} (c : K.Capping E) (β : c.closed.manifold.H →+ ℤ) (r : ℝ) (d₀ : Datum E)
      (d : Datum c.closed), 0 < r → E.manifold.IsAdmissible (β.comp c.incl) →
      cl d₀ = r • intClass (basis E) (β.comp c.incl) →
      cl d = r • intClass (basis c.closed) β →
        mapSeries c.incl (mapSeries (cls (d := d₀)) sgn) =
          seriesAction c.factor (mapSeries (cls (d := d)) sgn))
    {P : K.Piece} (n : Fin (rank P) → ℤ) (r : ℝ) (d d' : Datum P) (hr : 0 < r)
    (hd : cl d = r • (fun i => (n i : ℝ))) (hd' : cl d' = cl d) :
    mapSeries ((basis P).constr ℤ n) (mapSeries (cls (d := d)) sgn) =
      mapSeries ((basis P).constr ℤ n) (mapSeries (cls (d := d')) sgn) := by
  set α : P.manifold.H →+ ℤ := ((basis P).constr ℤ n).toAddMonoidHom with hα
  have hn : (fun i => (n i : ℝ)) = intClass (basis P) α :=
    funext fun i => by simp [intClass, hα]
  rw [hn] at hd
  obtain ⟨c, β, hβ⟩ := Comparison.exists_capping hfill P α (hadm α r d hr hd)
  have hc : c.closed.manifold.IsAdmissible β := c.isAdmissible_closed (hβ ▸ hadm α r d hr hd)
  obtain ⟨d₁, hd₁⟩ := exists_datum c.closed (r • intClass (basis c.closed) β) fun i => by
    match i with
    | none =>
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hc.1
      exact ⟨g, Set.mem_univ _, by
        rw [constr_smul_intClass]
        exact mul_ne_zero hr.ne' (by exact_mod_cast hg)⟩
    | some i => exact absurd i.isLt (by have := c.numEnds_closed; omega)
  have key : ∀ d₀ : Datum P, cl d₀ = r • intClass (basis P) α →
      mapSeries ((basis P).constr ℤ n) (mapSeries (cls (d := d₀)) sgn) =
        mapSeries β (seriesAction c.factor (mapSeries (cls (d := d₁)) sgn)) := fun d₀ h₀ => by
    have hf : IsFiniteBelow (fun x => β (c.incl x)) (mapSeries (cls (d := d₀)) sgn) :=
      IsFiniteBelow.mapSeries (π := cls) (ψ := β.comp c.incl) fun k =>
        ((finite_le d₀ (r * k)).subset fun z hz => by
          rw [Set.mem_ofPred_eq, h₀, constr_smul_intClass, ← hβ]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz) hr.le).subset fun z hz => hz.2
    rw [← cap c β r d₀ d₁ hr (hβ ▸ hadm α r d hr hd) (hβ.symm ▸ h₀) hd₁,
      mapSeries_comp fun b => hf.finite_fibre_of_factor
        (π := fun x => β (c.incl x)) (ψ := id) b]
    exact congrArg (mapSeries · _) (funext fun x => (DFunLike.congr_fun hβ x).symm)
  rw [key d hd, key d' (hd'.trans hd)]

end SeibergWitten.TorsionSide
