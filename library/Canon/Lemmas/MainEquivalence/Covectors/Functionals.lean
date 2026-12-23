import Canon.Lemmas.MainEquivalence.Covectors.Basic

/-!
# Functionals on the tangent vectors of a chart that descend

A covector of a prestack is determined by its values on the tangent vectors of a smooth chart. A
functional on these comes from a covector exactly if it has the same value on all lifts of a
deformation of the point.

## Main results

* `DerivedGeometry.ClassicalPrestack.Covector.ext_of_chart`: covectors on a chart.
* `DerivedGeometry.ClassicalPrestack.exists_covector_of_functional`: the covector of a functional.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w w' x t v : X.obj}

/-- A linear map that vanishes on the kernel of a surjective one factors through it. -/
private theorem exists_comp_eq {A M N Q : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q] {φ : M →ₗ[A] N} {ψ : M →ₗ[A] Q}
    (hφ : Function.Surjective φ) (h : ∀ a, φ a = 0 → ψ a = 0) : ∃ θ : N →ₗ[A] Q, θ ∘ₗ φ = ψ :=
  ⟨(LinearMap.ker φ).liftQ ψ h ∘ₗ (φ.quotKerEquivOfSurjective hφ).symm.toLinearMap,
    LinearMap.ext fun a => congrArg _ (φ.quotKerEquivOfSurjective_symm_apply hφ a)⟩

/-- The images of tangent vectors under a map of points. -/
def tangentMap {g : w ⟶ x} (m : w ⟶ v) (t : v ⟶ x) (h : m ≫ t = g) :
    tangentVectors (X.p.map t).hom →ₗ[X.p.obj x] tangentVectors (X.p.map g).hom where
  toFun E := ⟨E.1 ∘ₗ (X.p.map m).hom.toLinearMap, h ▸ comp_mem_tangentVectors m t E.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem tangentMap_apply {g : w ⟶ x} (m : w ⟶ v) (t : v ⟶ x) (h : m ≫ t = g)
    (E : tangentVectors (X.p.map t).hom) (a : X.p.obj w) :
    (tangentMap m t h E).1 a = E.1 ((X.p.map m).hom a) := rfl

/-- The values of a covector on images of tangent vectors. -/
theorem Covector.toFun_tangentMap (ξ : Covector x) {g : w ⟶ x} (m : w ⟶ v) (t : v ⟶ x)
    (h : m ≫ t = g) (E : tangentVectors (X.p.map t).hom) :
    ξ.toFun g (tangentMap m t h E) = ξ.toFun t E := by
  subst h
  exact ξ.map_comp m t E

variable {g : w ⟶ x} (hw : X.HasInfinitesimalLifting w)
  (hc : ∀ b : X.obj, ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
    ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include hw hc

/-- Tangent vectors of any point lift to its fibre product with a smooth chart. -/
theorem exists_tangentMap_eq (g : w ⟶ x) (g' : w' ⟶ x) :
    ∃ (v : X.obj) (m : w ⟶ v) (n : w' ⟶ v) (t : v ⟶ x) (_ : m ≫ t = g) (hn : n ≫ t = g'),
      (∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : w' ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) ∧
        Function.Surjective (tangentMap n t hn) := by
  obtain ⟨v, m, n, hv⟩ := hc w'
  obtain ⟨t, ⟨hm, rfl⟩, -⟩ := hv g g'
  have hn := formallySmooth_of_coproduct hw m n fun _ f g => hv f g
  refine ⟨v, m, n, t, hm, rfl, hv, fun ⟨D, hD⟩ => ?_⟩
  obtain ⟨E, hE, hED⟩ := exists_tangentVector_comp_eq hn (X.p.map t).hom (D := D)
    (by rwa [Functor.map_comp] at hD)
  exact ⟨⟨E, hE⟩, Subtype.ext hED⟩

/-- **A covector is determined by its values on a smooth chart.** -/
theorem Covector.ext_of_chart {ξ ξ' : Covector x} (g : w ⟶ x) (h : ξ.toFun g = ξ'.toFun g) :
    ξ = ξ' := by
  have key : ξ.toFun = ξ'.toFun := by
    funext w' g'
    obtain ⟨v, m, n, t, hm, hn, -, hs⟩ := exists_tangentMap_eq hw hc g g'
    refine LinearMap.ext fun D => ?_
    obtain ⟨E, rfl⟩ := hs D
    rw [ξ.toFun_tangentMap, ξ'.toFun_tangentMap, ← ξ.toFun_tangentMap m t hm,
      ← ξ'.toFun_tangentMap m t hm, h]
  rcases ξ with ⟨f, hf⟩
  rcases ξ' with ⟨f', hf'⟩
  obtain rfl : f = f' := key
  rfl

variable {φ : tangentVectors (X.p.map g).hom →ₗ[X.p.obj x] X.p.obj x}
  (hφ : ∀ ⦃t : X.obj⦄ (p : t ⟶ x) (f f' : w ⟶ t) (hf : f ≫ p = g) (hf' : f' ≫ p = g)
    (E : tangentVectors (X.p.map p).hom), φ (tangentMap f p hf E) = φ (tangentMap f' p hf' E))

include hφ

omit hw hc in
/-- A functional with the same value on all lifts of a deformation vanishes on vertical vectors. -/
theorem eq_zero_of_vertical {m : w ⟶ v} {n : w' ⟶ v} {t : v ⟶ x} (hm : m ≫ t = g)
    (E : tangentVectors (X.p.map t).hom) (h0 : ∀ a, E.1 ((X.p.map n).hom a) = 0) :
    φ (tangentMap m t hm E) = 0 := by
  let K := X.p.obj x
  have h1 : E.1 1 = 0 := by simpa using E.2 1 1
  let α : X.p.obj v →ₐ[k] DualNumber K :=
    { toFun := fun a => .inl ((X.p.map t).hom a) + .inr (E.1 a)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by ext <;> simp [E.2 a b, mul_comm (E.1 a)]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
        ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  obtain ⟨s, i, e, hi⟩ := X.exists_lift_iso v (S := .of k (DualNumber K)) (CommAlgCat.ofHom α)
  have he : e.hom ≫ e.inv = 𝟙 _ := e.hom_inv_id
  obtain ⟨p, hp, hip⟩ := X.exists_factor i t
    (e.inv ≫ CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) (by
      rw [hi, Category.assoc, reassoc_of% he]
      ext a
      simp [α])
  obtain ⟨χ, hχ, hnχ⟩ := X.exists_factor (n ≫ t) (n ≫ i)
    (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K) ≫ e.hom) (by
      rw [Functor.map_comp, Functor.map_comp, hi, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ e.hom) (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
      change TrivSqZeroExt.inl ((X.p.map t).hom ((X.p.map n).hom a)) +
        TrivSqZeroExt.inr (E.1 ((X.p.map n).hom a)) = _
      rw [h0, TrivSqZeroExt.inr_zero, add_zero]
      rfl)
  have hχp : χ ≫ p = 𝟙 x := X.hom_ext_of_factor (n ≫ t) (by
    rw [Functor.map_comp, hχ, hp, Category.assoc, reassoc_of% he, CategoryTheory.Functor.map_id]
    rfl) (by rw [← Category.assoc, hnχ, Category.assoc, hip, Category.comp_id])
  let F : tangentVectors (X.p.map p).hom :=
    ⟨((TrivSqZeroExt.sndHom K K).restrictScalars k) ∘ₗ e.inv.hom.toLinearMap, fun a b => by
      rw [hp]
      simp [mul_comm]⟩
  have h2 := hφ p (m ≫ i) (g ≫ χ) (by rw [Category.assoc, hip, hm])
    (by rw [Category.assoc, hχp, Category.comp_id]) F
  have h3 (y : DualNumber K) : F.1 (e.hom.hom y) = y.snd := by
    change (e.inv.hom (e.hom.hom y)).snd = y.snd
    rw [← CommAlgCat.comp_apply, he]
    rfl
  have h4 : tangentMap (m ≫ i) p (by rw [Category.assoc, hip, hm]) F = tangentMap m t hm E := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    rw [tangentMap_apply, tangentMap_apply, Functor.map_comp, hi]
    refine (h3 (.inl ((X.p.map t).hom ((X.p.map m).hom a)) +
      .inr (E.1 ((X.p.map m).hom a)))).trans ?_
    simp
  have h5 : tangentMap (g ≫ χ) p (by rw [Category.assoc, hχp, Category.comp_id]) F = 0 := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    rw [tangentMap_apply, Functor.map_comp, hχ]
    exact (h3 (.inl ((X.p.map g).hom a))).trans (TrivSqZeroExt.snd_inl K _)
  rw [← h4, h2, h5, map_zero]

/-- The functional on the tangent vectors of any point. -/
theorem exists_functional (g' : w' ⟶ x) :
    ∃ θ : tangentVectors (X.p.map g').hom →ₗ[X.p.obj x] X.p.obj x,
      ∀ ⦃t : X.obj⦄ (p : t ⟶ x) (f : w ⟶ t) (f' : w' ⟶ t) (hf : f ≫ p = g) (hf' : f' ≫ p = g')
        (E : tangentVectors (X.p.map p).hom),
          θ (tangentMap f' p hf' E) = φ (tangentMap f p hf E) := by
  obtain ⟨v, m, n, t, hm, hn, hv, hs⟩ := exists_tangentMap_eq hw hc g g'
  have h0 (E : tangentVectors (X.p.map t).hom) (hE : tangentMap n t hn E = 0) :
      (φ ∘ₗ tangentMap m t hm) E = 0 :=
    eq_zero_of_vertical hφ hm E fun a => LinearMap.congr_fun (congrArg Subtype.val hE) a
  obtain ⟨θ, hθ⟩ := exists_comp_eq (A := X.p.obj x) (M := tangentVectors (X.p.map t).hom)
    (N := tangentVectors (X.p.map g').hom) (Q := X.p.obj x) hs h0
  refine ⟨θ, fun t' p f f' hf hf' E => ?_⟩
  obtain ⟨u, ⟨rfl, rfl⟩, -⟩ := hv f f'
  obtain rfl : u ≫ p = t := (hv g g').unique
    ⟨by rw [← Category.assoc, hf], by rw [← Category.assoc, hf']⟩ ⟨hm, hn⟩
  have h1 := LinearMap.congr_fun hθ (tangentMap u p rfl E)
  have h2 {y : X.obj} {q : y ⟶ x} (i : y ⟶ v) (hi : i ≫ u ≫ p = q) (hi' : (i ≫ u) ≫ p = q) :
      tangentMap i (u ≫ p) hi (tangentMap u p rfl E) = tangentMap (i ≫ u) p hi' E :=
    Subtype.ext (LinearMap.ext fun a => by simp)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h2 n hn hf', h2 m hm hf] at h1
  exact h1

/-- **A functional on the tangent vectors of a smooth chart comes from a covector** if it has the
same value on all lifts of a deformation. -/
theorem exists_covector_of_functional : ∃ ξ : Covector x, ξ.toFun g = φ := by
  choose θ hθ using fun (w' : X.obj) (g' : w' ⟶ x) => exists_functional hw hc hφ g'
  refine ⟨⟨fun w' g' => θ w' g', fun w₁ w₂ m g' D => ?_⟩, LinearMap.ext fun D => ?_⟩
  · obtain ⟨v, i, j, t, hi, rfl, -, hs⟩ := exists_tangentMap_eq hw hc g g'
    obtain ⟨E, rfl⟩ := hs D
    rw [hθ _ _ t i j hi rfl E]
    refine Eq.trans (congrArg _ ?_) (hθ _ (m ≫ j ≫ t) t i (m ≫ j) hi (Category.assoc _ _ _) E)
    exact Subtype.ext (LinearMap.ext fun a => by simp)
  · have h : tangentMap (𝟙 w) g (Category.id_comp g) D = D :=
      Subtype.ext (LinearMap.ext fun a => by simp)
    have h1 := hθ w g g (𝟙 w) (𝟙 w) (Category.id_comp g) (Category.id_comp g) D
    rwa [h] at h1

end DerivedGeometry.ClassicalPrestack
