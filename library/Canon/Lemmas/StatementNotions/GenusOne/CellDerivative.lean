/-
The cell coordinates of a point of the torus along the conjugation by a root vector.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.FurtherNotions.Coroot.Bracket
import Canon.Lemmas.StatementNotions.GenusOne.RootVector

/-!
# Cell coordinates along the conjugation action

Lemmas only.  At a point `s` of the torus the conjugation by the root vector of a lower root `α`
changes, to first order, the coordinate of `α` on the big cell only, by `1 - α(s)`.

## Main results

* `HopfAlgebra.CellDatum.cellPt_single_tor`: a lower root point times a point of the torus.
* `HopfAlgebra.CellDatum.apply_derivation_cell`: the derivatives of the coordinates.
-/

noncomputable section

open HopfAlgebra WithConv DualNumber
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- A lower root point times a point of the torus, in coordinates. -/
theorem cellPt_single_tor [DecidableEq ι] {R : Type*} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) {i : ι} (hi : i ∈ D.lneg) (q : R) :
    D.cellPt t (Pi.single i q) = D.x i q * D.tor t := by
  let a : ι → R := Pi.single i q
  have key (l : List ι) (hl : l.Nodup) :
      (l.map fun j => D.x j (a j)).prod = if i ∈ l then D.x i q else 1 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      obtain rfl | hj := eq_or_ne i j
      · simp [a, hl.1]
      · simp [a, hj, hj.symm, D.x_zero]
  change (D.lneg.map fun j => D.x j (a j)).prod * D.tor t *
    (D.lpos.map fun j => D.x j (a j)).prod = _
  rw [key _ D.lneg_nodup, key _ D.lpos_nodup, if_pos hi, if_neg ((D.mem_lneg_iff i).1 hi), mul_one]

/-- **The cell coordinates of a point of the torus move along the conjugation** by a lower root
vector. -/
theorem apply_derivation_cell [DecidableEq ι] {O : Type u} [CommRing O] [Algebra k O]
    (φ : O →ₐ[k] k) (δ : Derivation k O O) {s : Multiplicative X →* k} {t : Multiplicative X →* O}
    {a : ι → O} {i : ι} (hi : i ∈ D.lneg)
    (h0 : ∀ f, φ ((D.cellPt t a).toAlgHom f) = (D.tor s).toAlgHom f)
    (h1 : ∀ f, φ (δ ((D.cellPt t a).toAlgHom f)) =
      (D.tor s).toAlgHom ((D.rootDerivation i).conjugationField f)) (j : ι) :
    φ (δ (a j)) = if j = i then 1 - s (ofAdd (D.P.root i)) else 0 := by
  let Θ : O →ₐ[k] k[ε] := AlgHom.ofLinearMap (TrivSqZeroExt.inlAlgHom k k k ∘ₗ φ.toLinearMap +
    TrivSqZeroExt.inrHom k k ∘ₗ φ.toLinearMap ∘ₗ δ.toLinearMap)
    (TrivSqZeroExt.ext (by simp) (by simp)) fun x y => TrivSqZeroExt.ext (by simp)
      (by simp [mul_comm])
  have hΘ (x : O) : Θ x = TrivSqZeroExt.inl (φ x) + TrivSqZeroExt.inr (φ (δ x)) := rfl
  let S : Points k H k[ε] := pointsMap k H (Algebra.ofId k k[ε]) (D.tor s)
  let E := FurtherNotions.Coroot.form k[ε] (D.rootDerivation i)
  let P := pointsMap k H Θ (D.cellPt t a)
  have hP : P.toConvForm = S.toConvForm + (ε : k[ε]) • (E * S.toConvForm - S.toConvForm * E) := by
    let χ : H →ₗ[k] k := (D.tor s).toAlgHom.toLinearMap
    let v : H →ₗ[k] k := PointDerivation.toForm k H (D.rootDerivation i)
    have hS : S.toConvForm = toConv ((Algebra.ofId k k[ε]).toLinearMap ∘ₗ χ) := rfl
    have h2 (f g : H →ₗ[k] k) (x : H) :=
      LinearMap.congr_fun (LinearMap.algHom_comp_convMul_distrib (Algebra.ofId k k[ε]) (toConv f)
        (toConv g)) x
    refine ofConv_injective (LinearMap.ext fun f => ?_)
    have h3 : P.toConvForm.ofConv f = Θ ((D.cellPt t a).toAlgHom f) := rfl
    have h4 := congrArg (algebraMap k k[ε])
      (PointDerivation.apply_conjugationField χ (D.rootDerivation i) f)
    rw [ofConv_sub, LinearMap.sub_apply, map_sub] at h4
    have h5 := h4.trans (congrArg₂ (· - ·) (h2 v χ f) (h2 χ v f))
    have h6 (x : k) : TrivSqZeroExt.inr x = ε * algebraMap k k[ε] x := by
      rw [inr_eq_smul_eps, Algebra.smul_def, mul_comm]
    rw [h3, hΘ, h0, h1, hS]
    exact congrArg (_ + ·) ((h6 _).trans (congrArg (ε * ·) h5))
  have hx : (D.x i (ε : k[ε])).toConvForm = 1 + (ε : k[ε]) • E :=
    FurtherNotions.Coroot.toConvForm_rootPoint (D.isRootHom i) (D.toForm_rootDerivation i) eps_mul_eps
  have h : P * D.x i ε = D.x i ε * S := by
    refine Points.toConvForm_injective ?_
    rw [Points.toConvForm_mul, Points.toConvForm_mul, hP, hx]
    have h0 (W : WithConv (H →ₗ[k] k[ε])) : ((ε : k[ε]) • W) * ((ε : k[ε]) • E) = 0 := by
      rw [smul_mul_smul_comm, eps_mul_eps, zero_smul]
    rw [mul_add, mul_one, add_mul, h0, add_zero, mul_smul_comm, add_mul, one_mul, smul_mul_assoc,
      add_assoc, ← smul_add, sub_add_cancel]
  have h2 : P = D.cellPt ((algebraMap k k[ε] : k →* k[ε]).comp s)
      (Pi.single i ((1 - algebraMap k k[ε] (s (ofAdd (D.P.root i)))) * ε)) := by
    have h3 : S = D.tor ((algebraMap k k[ε] : k →* k[ε]).comp s) := D.map_tor _ s
    have h4 := D.tor_x ((algebraMap k k[ε] : k →* k[ε]).comp s) i (-ε)
    rw [D.cellPt_single_tor _ hi, eq_mul_inv_of_mul_eq h, h3, D.x_inv, mul_assoc,
      mul_inv_eq_iff_eq_mul.1 h4, ← mul_assoc, ← D.x_add]
    congr 2
    change ε + algebraMap k k[ε] (s (ofAdd (D.P.root i))) * -ε = _
    ring
  have h3 := congrFun (D.cellPoint_inj ((D.map_cellPt Θ t a).symm.trans h2)).2 j
  have h4 := congrArg TrivSqZeroExt.snd h3
  rw [hΘ, Pi.single_apply] at h4
  simpa [apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.algebraMap_eq_inl] using h4

end HopfAlgebra.CellDatum

end
