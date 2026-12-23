import Canon.Lemmas.MainEquivalence.Covectors.Functionals
import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal

/-!
# Covectors of charts that descend

A covector of a smooth chart that satisfies a condition which is local for smooth maps comes from
a covector of the prestack.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsSmoothLocal.exists_covector`: the covector of the prestack.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w w' x : X.obj} {n n' : ℕ}

/-- Tangent vectors in coordinates along a map of points. -/
theorem sum_mul_jacobian (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (c' : CoordinateSystem k (X.p.obj w') (Fin n')) (m : w ⟶ w') (g : w' ⟶ x)
    (η : Fin n → X.p.obj x) {E : X.p.obj w' →ₗ[k] X.p.obj x}
    (hE : E ∈ tangentVectors (X.p.map g).hom) :
    ∑ i, E (c'.coord i) *
        ∑ l, (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) * η l =
      ∑ l, E ((X.p.map m).hom (c.coord l)) * η l := by
  have h (l) : E ((X.p.map m).hom (c.coord l)) = ∑ i, E (c'.coord i) *
      (X.p.map g).hom (c'.deriv i ((X.p.map m).hom (c.coord l))) := by
    refine (congrArg (fun F : tangentVectors (X.p.map g).hom =>
      F.1 ((X.p.map m).hom (c.coord l))) (c'.eq_sum_tangentVector (X.p.map g).hom ⟨E, hE⟩)).trans ?_
    simp [LinearMap.sum_apply, CoordinateSystem.tangentVector]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← h]

namespace IsSmoothLocal

variable {P : ∀ ⦃w : X.obj⦄ ⦃n : ℕ⦄,
    CoordinateSystem k (X.p.obj w) (Fin n) → (w ⟶ x) → (Fin n → X.p.obj x) → Prop}
  (hP : IsSmoothLocal P) (c : CoordinateSystem k (X.p.obj w) (Fin n))
  (hx : IsField (X.p.obj x)) [Algebra.Smooth k (X.p.obj w)]

include hP hx

/-- The values of a covector that satisfies the condition on tangent vectors of a fibre product. -/
theorem exists_forall_sum_eq {v : X.obj} {m m' : w ⟶ v} (hm : (X.p.map m).hom.toRingHom.Smooth)
    (hm' : (X.p.map m').hom.toRingHom.Smooth) (t : v ⟶ x) {η : Fin n → X.p.obj x}
    (hη : P c (m ≫ t) η) : ∃ η' : Fin n → X.p.obj x, ∀ E ∈ tangentVectors (X.p.map t).hom,
      ∑ l, E ((X.p.map m).hom (c.coord l)) * η l =
        ∑ l, E ((X.p.map m').hom (c.coord l)) * η' l := by
  have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hm
  obtain ⟨v', j, t', d, e, rfl, hj⟩ := exists_coordinates_near hx t
  have h1 : (X.p.map (m ≫ j)).hom.toRingHom.Smooth := by rw [Functor.map_comp]; exact hm.comp hj
  have h2 : (X.p.map (m' ≫ j)).hom.toRingHom.Smooth := by rw [Functor.map_comp]; exact hm'.comp hj
  have h3 := (hP c e (m ≫ j) t' _ inferInstance h1).2 ⟨η, fun i => rfl, by rwa [Category.assoc]⟩
  obtain ⟨η', h4, -⟩ := (hP c e (m' ≫ j) t' _ inferInstance h2).1 h3
  refine ⟨η', fun E hE => ?_⟩
  obtain ⟨F, hF, rfl⟩ := exists_tangentVector_comp_eq hj.formallySmooth (X.p.map t').hom
    (D := E) (by rwa [Functor.map_comp] at hE)
  have h5 := sum_mul_jacobian c e (m ≫ j) t' η hF
  have h6 := sum_mul_jacobian c e (m' ≫ j) t' η' hF
  simp_rw [h4] at h5
  simp only [Functor.map_comp] at h5 h6
  exact h5.symm.trans h6

/-- A covector that satisfies the condition has the same value on all lifts of a deformation. -/
theorem sum_eq_of_comp_eq (h : HaveSmoothCoproduct w w) {g : w ⟶ x} {η : Fin n → X.p.obj x}
    (hη : P c g η) {t : X.obj} {p : t ⟶ x} {f f' : w ⟶ t} (hf : f ≫ p = g) (hf' : f' ≫ p = g)
    {E : X.p.obj t →ₗ[k] X.p.obj x} (hE : E ∈ tangentVectors (X.p.map p).hom) :
    ∑ l, E ((X.p.map f).hom (c.coord l)) * η l =
      ∑ l, E ((X.p.map f').hom (c.coord l)) * η l := by
  obtain ⟨v, m, m', hv, hm, hm'⟩ := h
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hv f f'
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hv f' f'
  have hup : u ≫ p = r ≫ p := (hv g g).unique
    ⟨by rw [← Category.assoc, hu, hf], by rw [← Category.assoc, hu', hf']⟩
    ⟨by rw [← Category.assoc, hr, hf'], by rw [← Category.assoc, hr', hf']⟩
  obtain ⟨η', h1⟩ := hP.exists_forall_sum_eq c hx hm hm' (u ≫ p)
    (by rwa [← Category.assoc, hu, hf] : P c (m ≫ u ≫ p) η)
  have h2 := h1 _ (comp_mem_tangentVectors u p hE)
  have h3 := h1 _ (hup ▸ comp_mem_tangentVectors r p hE)
  have h4 {a b d : X.obj} {i : a ⟶ b} {i' : b ⟶ d} {i'' : a ⟶ d} (h : i ≫ i' = i'')
      (y : X.p.obj a) : (X.p.map i').hom ((X.p.map i).hom y) = (X.p.map i'').hom y := by
    rw [← h, Functor.map_comp]
    rfl
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h4 hu, h4 hu', h4 hr, h4 hr'] at h2 h3
  exact h2.trans h3.symm

/-- **Covectors of charts descend** if they satisfy a condition that is local for smooth maps. -/
theorem exists_covector (hw : X.HasInfinitesimalLifting w)
    (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (h : HaveSmoothCoproduct w w) {g : w ⟶ x} {η : Fin n → X.p.obj x} (hη : P c g η) :
    ∃ ξ : Covector x, ξ.coordinates c g = η := by
  let φ : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x :=
    { toFun := fun D => ∑ l, D.1 (c.coord l) * η l
      map_add' := fun D E => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a D => by simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨ξ, hξ⟩ := exists_covector_of_functional hw hc (φ := φ) fun t p f f' hf hf' E =>
    hP.sum_eq_of_comp_eq c hx h hη hf hf' E.2
  refine ⟨ξ, funext fun l => ?_⟩
  rw [Covector.coordinates, hξ]
  classical
  simp [φ, CoordinateSystem.tangentVector, apply_ite (X.p.map g).hom]

end IsSmoothLocal

end DerivedGeometry.ClassicalPrestack
