/-
The chart of the open locus of a quiver and the moment maps.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartStability

/-!
# The chart of the open locus carries the moment map

`O(M_fr(Q, d)°)` maps to the ring of functions of the classical varieties of the edge algebras of
`D_q(Mat(Q, d))°` by `(X, Y) ↦ (X, -D (1 + X D)⁻¹)` at an arrow between different vertices and by
`(X, Y) ↦ (D⁻¹, D (A - 1))` at a loop.  This carries the moment map to the moment map.

## Main results

* `ShortProofs.QuiverReduction.momentChart`: the chart.
* `ShortProofs.QuiverReduction.map_momentMap`: it carries the moment map to the moment map.
-/

noncomputable section

universe u v

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

/-- The factors of a pair after a homomorphism that inverts them and a second one. -/
theorem map_factor_comp {m n B C : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing B] [CommRing C] {f : B →+* B} {g : B →+* C} {X : Matrix m n B} {Y : Matrix n m B}
    {X' : Matrix m n C} {Y' : Matrix n m C} (h : IsUnit (1 + X * Y).det)
    (hf : (1 + X * Y).map f = (1 + X * Y)⁻¹ ∧ (1 + Y * X)⁻¹.map f = 1 + Y * X)
    (hX : X.map g = X') (hY : Y.map g = Y') :
    (1 + X * Y).map (g.comp f) = (1 + X' * Y')⁻¹ ∧
      (1 + Y * X)⁻¹.map (g.comp f) = 1 + Y' * X' := by
  rw [RingHom.coe_comp, ← Matrix.map_map, hf.1, ← Matrix.map_map, hf.2, map_nonsing_inv g h,
    map_one_add_mul, map_one_add_mul, hX, hY]
  exact ⟨rfl, rfl⟩

/-- A homomorphism on a product of matrices whose factors come in pairs. -/
theorem map_prod_flatMap {ι κ n B C : Type*} [Fintype n] [DecidableEq n] [CommRing B] [CommRing C]
    (χ : B →+* C) {f : κ → Matrix n n B} {a b : ι → κ} {g : ι → Matrix n n C}
    (h : ∀ e, (f (a e)).map χ * (f (b e)).map χ = g e) (l : List ι) :
    ((l.flatMap fun e => [a e, b e]).map f).prod.map χ = (l.map g).prod := by
  change χ.mapMatrix _ = _
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
      List.prod_append, List.prod_nil, mul_one, map_mul, ih]
    exact congrArg (· * _) (h e)

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- At a loop the factors of the chart multiply to the commutator. -/
theorem chart_commutator {B : Type*} [CommRing B] {r c v : Q.I₀} (h : r = c) (hs : r = v)
    (ht : c = v) {A : Matrix (Fin (d r)) (Fin (d c)) B} {D : Matrix (Fin (d c)) (Fin (d r)) B}
    (hA : IsUnit (A.submatrix id (Fin.cast (congrArg d h))).det)
    (hD : IsUnit (D.submatrix id (Fin.cast (congrArg d h.symm))).det) :
    atVertexMatrix ht (1 + chartSnd h A D * chartFst h D) *
        atVertexMatrix hs (1 + chartFst h D * chartSnd h A D)⁻¹ =
      atVertexMatrix ht (D.submatrix id (Fin.cast (congrArg d h.symm))) *
        atVertexMatrix hs (A.submatrix id (Fin.cast (congrArg d h)))⁻¹ *
        atVertexMatrix ht (D.submatrix id (Fin.cast (congrArg d h.symm)))⁻¹ *
        atVertexMatrix hs (A.submatrix id (Fin.cast (congrArg d h))) := by
  subst h ht
  simp only [Fin.cast_refl, Matrix.submatrix_id_id] at hA hD
  have e₁ : 1 + D⁻¹ * (D * (A⁻¹ - 1)) = A⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul, add_sub_cancel]
  have e₂ : 1 + D * (A⁻¹ - 1) * D⁻¹ = D * A⁻¹ * D⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hD, add_sub_cancel]
  change (1 + D * (A⁻¹ - 1) * D⁻¹) * (1 + D⁻¹ * (D * (A⁻¹ - 1)))⁻¹ = D * A⁻¹ * D⁻¹ * A
  rw [e₁, e₂, Matrix.nonsing_inv_nonsing_inv _ hA]

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

variable (Q d) in
/-- **The chart**: that of `LocusChart` after the twist. -/
def momentChart : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  locusChart.comp locusTwist

/-- The values of the chart on the factors of the moment map. -/
theorem map_momentFactor (e : Q.I₁) :
    let G := FramedCoordinateRing.gen ℂ Q d
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := chartFamily G (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := chartFamily G (.inr e)
    (momentFactor ℂ Q d (.inl e)).map (momentChart Q d) = (1 + X * Y)⁻¹ ∧
      (momentFactor ℂ Q d (.inr e)).map (momentChart Q d) = 1 + Y * X := by
  exact map_factor_comp (f := (locusTwist (Q := Q) (d := d)).toRingHom)
    (g := (locusChart (Q := Q) (d := d)).toRingHom) (isUnit_det_locusFactor e).1
    (map_momentFactor_locusTwist e) (map_locusChart_gen (.inl e)) (map_locusChart_gen (.inr e))

/-- The factors of an arrow at a vertex are carried to its part of the moment map. -/
theorem map_arrowMoment (v : Q.I₀) (e : Q.I₁) :
    let G := FramedCoordinateRing.gen ℂ Q d
    let f : Q.I₁ ⊕ Q.I₁ → Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing ℂ Q d) := fun a =>
      if h : Q.doubledSource a = v then atVertexMatrix h (momentFactor ℂ Q d a) else 1
    (f (.inr e)).map (momentChart Q d) * (f (.inl e)).map (momentChart Q d) =
      arrowMoment (1 : ℂ) G (fun e => (sourceFactor (1 : ℂ) G e)⁻¹)
        (fun e => (targetFactor (1 : ℂ) G e)⁻¹) v e := by
  intro G f
  obtain ⟨h₁, h₂⟩ := map_momentFactor (Q := Q) (d := d) e
  have hone : (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing ℂ Q d)).map (momentChart Q d) =
      1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hl : ∀ hs : Q.s e = v, (f (.inl e)).map (momentChart Q d) =
      atVertexMatrix hs ((momentFactor ℂ Q d (.inl e)).map (momentChart Q d)) := fun hs =>
    congrArg (Matrix.map · (momentChart Q d)) (dif_pos hs)
  have hr : ∀ ht : Q.t e = v, (f (.inr e)).map (momentChart Q d) =
      atVertexMatrix ht ((momentFactor ℂ Q d (.inr e)).map (momentChart Q d)) := fun ht =>
    congrArg (Matrix.map · (momentChart Q d)) (dif_pos ht)
  have hl' : Q.s e ≠ v → (f (.inl e)).map (momentChart Q d) = 1 := fun hs =>
    (congrArg (Matrix.map · (momentChart Q d)) (dif_neg hs)).trans hone
  have hr' : Q.t e ≠ v → (f (.inr e)).map (momentChart Q d) = 1 := fun ht =>
    (congrArg (Matrix.map · (momentChart Q d)) (dif_neg ht)).trans hone
  unfold arrowMoment
  by_cases hs : Q.s e = v
  · rw [dif_pos hs, hl hs]
    by_cases ht : Q.t e = v
    · rw [dif_pos ht, hr ht]
      have h : Q.s e = Q.t e := hs.trans ht.symm
      obtain ⟨hA, hD⟩ := isUnit_det_factor_gen (Q := Q) (d := d) e
      rw [h₁, h₂]
      rw [sourceFactor, dif_pos h] at hA
      rw [targetFactor, dif_pos h] at hD
      simp only [sourceFactor, targetFactor, chartFamily, dif_pos h]
      exact chart_commutator h hs ht hA hD
    · rw [dif_neg ht, hr' ht, Matrix.one_mul, h₁]
      have h : Q.s e ≠ Q.t e := fun h => ht (h.symm.trans hs)
      simp only [sourceFactor, chartFamily, dif_neg h, one_smul]
      rfl
  · rw [dif_neg hs, hl' hs, Matrix.mul_one]
    by_cases ht : Q.t e = v
    · rw [dif_pos ht, hr ht, h₂]
      have h : Q.s e ≠ Q.t e := fun h => hs (h.trans ht)
      simp only [targetFactor, chartFamily, dif_neg h, one_smul]
      rfl
    · rw [dif_neg ht, hr' ht]

/-- **The chart carries the moment map to the moment map.** -/
theorem map_momentMap [LinearOrder Q.I₁] (v : Q.I₀) :
    (FramedLocusRing.momentMap ℂ Q d v).map (momentChart Q d) =
      FramedCoordinateRing.momentMap ℂ Q d v := by
  let f : Q.I₁ ⊕ Q.I₁ → Matrix (Fin (d v)) (Fin (d v)) (FramedLocusRing ℂ Q d) := fun a =>
    if h : Q.doubledSource a = v then atVertexMatrix h (momentFactor ℂ Q d a) else 1
  have key := map_prod_flatMap (f := f) (a := Sum.inr) (b := Sum.inl) (momentChart Q d).toRingHom
    (fun e => map_arrowMoment (Q := Q) (d := d) v e) (Finset.univ : Finset Q.I₁).sort.reverse
  unfold FramedLocusRing.momentMap FramedCoordinateRing.momentMap momentProduct
  exact key

/-- The chart is injective. -/
theorem momentChart_injective : Function.Injective (momentChart Q d) := fun a b h => by
  rw [momentChart, AlgHom.comp_apply, AlgHom.comp_apply] at h
  have e := congrArg locusTwist (locusChart_injective h)
  rwa [locusTwist_locusTwist, locusTwist_locusTwist] at e

end ShortProofs.QuiverReduction

end
