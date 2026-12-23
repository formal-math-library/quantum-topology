import Canon.Lemmas.DerivedGeometry.Covectors.Chart
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart

/-!
# The values of covectors on a chart around an affine space

On a chart around an affine space the covectors that are the differential of a linear function on it
are those whose values on the coordinates of positive weight are its coefficients.

## Main results

* `DerivedGeometry.ClassicalPrestack.SliceChart.coordinates_eq`: differentials have these values.
* `DerivedGeometry.ClassicalPrestack.SliceChart.toFun_eq`: covectors with these values are
  differentials.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

section Covector

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {w w' x : Y.obj} {m : w ⟶ w'}
  {g : w' ⟶ x} {g' : w ⟶ x} (h : m ≫ g = g')

include h

/-- Tangent vectors extend along smooth maps. -/
theorem exists_tangentVector_map_eq (hm : (Y.p.map m).hom.toRingHom.FormallySmooth)
    (D : tangentVectors (Y.p.map g').hom) :
    ∃ E : tangentVectors (Y.p.map g).hom, ∀ a, E.1 ((Y.p.map m).hom a) = D.1 a := by
  subst h
  obtain ⟨D, hD⟩ := D
  rw [Functor.map_comp] at hD
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hm (Y.p.map g).hom hD
  exact ⟨⟨E, hE⟩, LinearMap.congr_fun hED⟩

/-- The values of a covector on tangent vectors that extend each other. -/
theorem Covector.toFun_eq_of_forall (ξ : Covector x)
    {D : tangentVectors (Y.p.map g').hom} {E : tangentVectors (Y.p.map g).hom}
    (hE : ∀ a, E.1 ((Y.p.map m).hom a) = D.1 a) : ξ.toFun g' D = ξ.toFun g E := by
  subst h
  exact (congrArg _ (Subtype.ext (LinearMap.ext fun a ↦ (hE a).symm))).trans (ξ.map_comp m g E)

end Covector

namespace SliceChart

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {a z : Y.obj} {n : ℕ}
  (S : SliceChart Y a n) (g : a ⟶ z)

/-- The other coordinates vanish on the affine space. -/
theorem map_coord_eq_zero {l : Fin n} (hl : S.weight l ≤ 0) :
    (Y.p.map (S.slice ≫ g)).hom (S.coordinates.coord l) = 0 := by
  have h : S.coordinates.coord l ∈ RingHom.ker (Y.p.map S.slice).hom :=
    S.ker_slice ▸ Ideal.subset_span ⟨l, hl, rfl⟩
  rw [Functor.map_comp]
  exact (congrArg (Y.p.map g).hom h).trans (map_zero _)

/-- **The coordinates of the differential of a linear function** on the affine space. -/
theorem coordinates_eq {ζ : Covector z} {c : Fin n → k}
    (hζ : ∀ D : tangentVectors (Y.p.map g).hom, ζ.toFun g D =
      D.1 (∑ j, c j • (Y.p.map S.slice).hom (S.coordinates.coord j))) {l : Fin n}
    (hl : 0 < S.weight l) :
    ζ.coordinates S.coordinates (S.slice ≫ g) l = algebraMap k _ (c l) := by
  classical
  let q := (Y.p.map S.slice).hom
  let D₀ := S.coordinates.tangentVector (Y.p.map (S.slice ≫ g)).hom l
  have hq (f : Y.p.obj S.point) : (Y.p.map (S.slice ≫ g)).hom f = (Y.p.map g).hom (q f) := by
    rw [Functor.map_comp]
    rfl
  have hc (j : Fin n) : D₀.1 (S.coordinates.coord j) = if l = j then 1 else 0 := by
    simp [D₀, CoordinateSystem.tangentVector]
  -- the coordinate field is tangent to the affine space
  have h0 (f : Y.p.obj S.point) (hf : q f = 0) : D₀.1 f = 0 := by
    have h1 : f ∈ Ideal.span (S.coordinates.coord '' {i | S.weight i ≤ 0}) := S.ker_slice ▸ hf
    clear hf
    induction h1 using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, hj, rfl⟩ := hf
      rw [hc, if_neg]
      rintro rfl
      exact hl.not_ge hj
    | zero => exact map_zero _
    | add f f' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul r f hf h =>
      have h1 : q f = 0 := (S.ker_slice.symm ▸ hf : f ∈ RingHom.ker q)
      rw [smul_eq_mul, D₀.2 r f, h, hq f, h1, map_zero, mul_zero, zero_mul, add_zero]
  have hs : Function.Surjective q := fun y ↦ by
    obtain ⟨p, rfl⟩ := S.bijective_aeval.2 y
    exact ⟨MvPolynomial.aeval (fun i : {i // 0 < S.weight i} ↦ S.coordinates.coord i) p,
      MvPolynomial.comp_aeval_apply _ q p⟩
  obtain ⟨r, hr⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hr (y : Y.p.obj a) : q (r y) = y := LinearMap.congr_fun hr y
  have hD (f : Y.p.obj S.point) : D₀.1 (r (q f)) = D₀.1 f := by
    rw [← sub_eq_zero, ← map_sub]
    exact h0 _ (by rw [map_sub, hr, sub_self])
  let D : tangentVectors (Y.p.map g).hom := ⟨D₀.1 ∘ₗ r, fun x y ↦ by
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    simp only [LinearMap.comp_apply]
    rw [← map_mul, hD, hD, hD, D₀.2 x y, hq, hq]⟩
  have h1 : ζ.toFun (S.slice ≫ g) D₀ = ζ.toFun g D := by
    rw [← ζ.map_comp S.slice g D]
    exact congrArg _ (Subtype.ext (LinearMap.ext fun f ↦ (hD f).symm))
  refine h1.trans ((hζ D).trans ?_)
  rw [map_sum, Finset.sum_eq_single l]
  · rw [map_smul]
    refine (congrArg (c l • ·) ((hD _).trans ((hc l).trans (if_pos rfl)))).trans ?_
    exact (Algebra.algebraMap_eq_smul_one _).symm
  · intro j _ hj
    rw [map_smul]
    refine (congrArg (c j • ·) ((hD _).trans ((hc j).trans (if_neg hj.symm)))).trans ?_
    exact smul_zero _
  · exact fun h ↦ absurd (Finset.mem_univ l) h

/-- A covector with the values of a linear form on an affine space is its differential on all
points under it. -/
theorem toFun_eq {B : Type*} [Category* B] (Φ : B ⥤ Y.obj) {a : B}
    (S : SliceChart Y (Φ.obj a) n) {c : Fin n → k} {v : ∀ w, Y.p.obj (Φ.obj w)}
    (hv : ∀ ⦃w w'⦄ (m : w ⟶ w'), (Y.p.map (Φ.map m)).hom (v w) = v w')
    (ha : v a = ∑ j, c j • (Y.p.map S.slice).hom (S.coordinates.coord j)) {w b z : B} {m₁ : w ⟶ b}
    (hm₁ : (Y.p.map (Φ.map m₁)).hom.toRingHom.FormallySmooth) {m₀ : a ⟶ b} {t : b ⟶ z} {y : Y.obj}
    {m : Φ.obj z ⟶ y} {ζ : Covector y} (h : ∀ l, 0 < S.weight l → ζ.coordinates S.coordinates
      (S.slice ≫ Φ.map (m₀ ≫ t) ≫ m) l = algebraMap k _ (c l))
    (D : tangentVectors (Y.p.map (Φ.map (m₁ ≫ t) ≫ m)).hom) :
    ζ.toFun (Φ.map (m₁ ≫ t) ≫ m) D = D.1 (v w) := by
  have h₁ : Φ.map m₁ ≫ Φ.map t ≫ m = Φ.map (m₁ ≫ t) ≫ m := by
    rw [Functor.map_comp, Category.assoc]
  have h₀ : (S.slice ≫ Φ.map m₀) ≫ Φ.map t ≫ m = S.slice ≫ Φ.map (m₀ ≫ t) ≫ m := by
    rw [Functor.map_comp, Category.assoc, Category.assoc]
  obtain ⟨E, hE⟩ := exists_tangentVector_map_eq h₁ hm₁ D
  have hl (l) : E.1 ((Y.p.map (S.slice ≫ Φ.map m₀)).hom (S.coordinates.coord l)) *
      ζ.coordinates S.coordinates (S.slice ≫ Φ.map (m₀ ≫ t) ≫ m) l =
        E.1 (c l • (Y.p.map (S.slice ≫ Φ.map m₀)).hom (S.coordinates.coord l)) := by
    by_cases hl : 0 < S.weight l
    · rw [h l hl, map_smul, Algebra.smul_def, mul_comm]
    · rw [S.map_coord_eq_zero _ (not_lt.1 hl), smul_zero, map_zero, zero_mul]
  have hb : v b = ∑ l, c l • (Y.p.map (S.slice ≫ Φ.map m₀)).hom (S.coordinates.coord l) := by
    rw [← hv m₀, ha, map_sum, Functor.map_comp]
    exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _
  rw [ζ.toFun_eq_of_forall h₁ hE, ζ.toFun_eq_sum S.coordinates (S.slice ≫ Φ.map m₀), h₀,
    Finset.sum_congr rfl fun l _ ↦ hl l, ← map_sum, ← hE, hv, hb]

end SliceChart

end DerivedGeometry.ClassicalPrestack

end
