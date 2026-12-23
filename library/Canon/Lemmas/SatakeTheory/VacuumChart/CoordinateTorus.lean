import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling

/-!
# The torus of some coordinates of an affine space

The part of an affine space where some coordinates are invertible is, on functions, a free extension
of the torus where the other coordinates are zero.

## Main results

* `DerivedGeometry.ClassicalPrestack.Scaling.exists_restriction`: actions of the multiplicative
  group pass to epimorphic images.
* `DerivedGeometry.exists_torusPart_of_isLocalization`: the torus, on algebras.
* `DerivedGeometry.ClassicalPrestack.exists_torusPart`: the torus, on points of a prestack.
-/

noncomputable section

universe u

open CategoryTheory BunUnipotent

/-- **Maps out of the part of an affine space** where some coordinates are invertible. -/
theorem MvPolynomial.existsUnique_algHom_of_isLocalization {k A B R σ τ : Type*} [CommRing k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [Fintype τ]
    {x : σ → A} (hx : Function.Bijective (aeval (R := k) x)) {ι : τ → σ} {φ : A →ₐ[k] B}
    (hφ : letI := φ.toRingHom.toAlgebra; IsLocalization.Away (∏ l, x (ι l)) B) {y : σ → R}
    (hy : ∀ l, IsUnit (y (ι l))) : ∃! f : B →ₐ[k] R, ∀ m, f (φ (x m)) = y m := by
  let e : MvPolynomial σ k ≃ₐ[k] A := AlgEquiv.ofBijective _ hx
  let g : A →ₐ[k] R := (aeval y).comp e.symm.toAlgHom
  have hg (m) : g (x m) = y m := by
    have h : e.symm (x m) = X m := e.symm_apply_eq.2 (aeval_X x m).symm
    change aeval y (e.symm (x m)) = _
    rw [h, aeval_X]
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have hu (z : Submonoid.powers (∏ l, x (ι l))) : IsUnit (g z) := by
    obtain ⟨_, n, rfl⟩ := z
    simp only [map_pow, map_prod, hg]
    exact (IsUnit.prod_univ_iff.2 hy).pow n
  let f₀ : B →ₐ[k] R := IsLocalization.liftAlgHom (M := .powers (∏ l, x (ι l))) (f := g) hu
  have hf₀ (z : A) : f₀ (φ z) = g z := IsLocalization.lift_eq hu z
  refine ⟨f₀, fun m => (hf₀ _).trans (hg m), fun f hf => ?_⟩
  have h₁ : (f.comp φ).comp e.toAlgHom = g.comp e.toAlgHom := algHom_ext fun m => by
    have h₂ : e (X m) = x m := aeval_X x m
    change f (φ (e (X m))) = g (e (X m))
    rw [h₂, hf, hg]
  have h₃ : f.toRingHom.comp (algebraMap A B) = f₀.toRingHom.comp (algebraMap A B) := by
    ext z
    obtain ⟨z, rfl⟩ := e.surjective z
    exact (AlgHom.congr_fun h₁ z).trans (hf₀ _).symm
  exact AlgHom.ext fun z =>
    RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (∏ l, x (ι l))) h₃) z

/-- Maps out of a torus. -/
private theorem MvPolynomial.existsUnique_algHom_of_isLocalization_X {k B R τ : Type*} [CommRing k]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] [Fintype τ] {φ : MvPolynomial τ k →ₐ[k] B}
    (hφ : letI := φ.toRingHom.toAlgebra
      IsLocalization.Away (∏ l, X l : MvPolynomial τ k) B) {y : τ → R} (hy : ∀ l, IsUnit (y l)) :
    ∃! f : B →ₐ[k] R, ∀ l, f (φ (X l)) = y l :=
  existsUnique_algHom_of_isLocalization (x := X) (ι := id)
    (by rw [aeval_X_left]; exact Function.bijective_id) hφ hy

/-- A localisation of a smooth algebra is smooth. -/
private theorem smooth_of_away {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra.Smooth k A] {φ : A →ₐ[k] B} {a : A}
    (h : letI := φ.toRingHom.toAlgebra; IsLocalization.Away a B) : Algebra.Smooth k B := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have := Algebra.Smooth.of_isLocalization_Away (A := B) a
  exact .comp k A B

/-- Invertible elements of a localisation. -/
private theorem isUnit_of_away {A B τ : Type*} [CommRing A] [CommRing B] [Fintype τ] {φ : A →+* B}
    {x : τ → A} (h : letI := φ.toAlgebra; IsLocalization.Away (∏ l, x l) B) (l : τ) :
    IsUnit (φ (x l)) := by
  let := φ.toAlgebra
  have h : IsUnit (φ (∏ l, x l)) := IsLocalization.Away.algebraMap_isUnit (S := B) (∏ l, x l)
  rw [map_prod] at h
  exact IsUnit.prod_univ_iff.1 h l

/-- Tori have no zero divisors. -/
private theorem isDomain_of_away {k B τ : Type*} [Field k] [CommRing B] [Fintype τ]
    {φ : MvPolynomial τ k →+* B} (h : letI := φ.toAlgebra
      IsLocalization.Away (∏ l, .X l : MvPolynomial τ k) B) : IsDomain B := by
  let := φ.toAlgebra
  have h : (∏ l, .X l : MvPolynomial τ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => MvPolynomial.X_ne_zero l
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h)

/-- Coordinates of a torus. -/
private theorem exists_coordinateSystem_of_away {k B τ : Type*} [Field k] [CommRing B] [Algebra k B]
    [Fintype τ] {φ : MvPolynomial τ k →ₐ[k] B} (h : letI := φ.toRingHom.toAlgebra
      IsLocalization.Away (∏ l, .X l : MvPolynomial τ k) B) :
    ∃ c : DerivedGeometry.CoordinateSystem k B τ, ∀ l, c.coord l = φ (.X l) :=
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial τ k) B := .of_algebraMap_eq fun r => (φ.commutes r).symm
  ⟨(DerivedGeometry.CoordinateSystem.ofMvPolynomial AlgEquiv.refl).localization
    (.powers (∏ l, .X l)) B, fun _ => rfl⟩

namespace DerivedGeometry

variable {k : Type u} [Field k] {A B T : CommAlgCat.{u} k} {n r : ℕ}
  {c : CoordinateSystem k A (Fin n)} (hc : Function.Bijective (MvPolynomial.aeval (R := k) c.coord))
  {ι : Fin r → Fin n} (hι : Function.Injective ι) {j : A ⟶ B}
  (hB : letI := j.hom.toRingHom.toAlgebra; IsLocalization.Away (∏ l, c.coord (ι l)) B)
  {φ : MvPolynomial (Fin r) k →ₐ[k] T}
  (hT : letI := φ.toRingHom.toAlgebra
    IsLocalization.Away (∏ l, .X l : MvPolynomial (Fin r) k) T)
  {q : B ⟶ T} (hq : ∀ l, q (j (c.coord (ι l))) = φ (.X l))
  (hq' : ∀ l ∉ Set.range ι, q (j (c.coord l)) = 0)

include hc hι hB hT hq hq'

/-- **The torus of some coordinates** of an affine space, on algebras. -/
theorem exists_torusPart_of_isLocalization :
    ∃ (i : T ⟶ B) (c₁ : CoordinateSystem k T (Fin r)) (N : ℕ) (x : Fin N → B),
      Algebra.Smooth k B ∧ Algebra.Smooth k T ∧ IsDomain T ∧
      (MvPolynomial.aeval (R := k) c₁.coord) = φ ∧
      i ≫ q = 𝟙 _ ∧ IsFreeExtension i x ∧
      (∀ l, i (c₁.coord l) = j (c.coord (ι l))) ∧
      ∀ {R : CommAlgCat.{u} k} (f : A ⟶ R), (∀ l ∉ Set.range ι, f (c.coord l) = 0) →
        (∀ l, IsUnit (f (c.coord (ι l)))) → ∃! g, (j ≫ q) ≫ g = f := by
  have U {R : CommAlgCat.{u} k} {y : Fin n → R} (hy : ∀ l, IsUnit (y (ι l))) :
      ∃! f : B ⟶ R, ∀ l, f (j (c.coord l)) = y l := by
    obtain ⟨f, hf, hu⟩ := MvPolynomial.existsUnique_algHom_of_isLocalization hc hB hy
    exact ⟨CommAlgCat.ofHom f, hf, fun g hg => CommAlgCat.hom_ext (hu g.hom hg)⟩
  have U' {R : CommAlgCat.{u} k} {y : Fin r → R} (hy : ∀ l, IsUnit (y l)) :
      ∃! f : T ⟶ R, ∀ l, f (φ (.X l)) = y l := by
    obtain ⟨f, hf, hu⟩ := MvPolynomial.existsUnique_algHom_of_isLocalization_X hT hy
    exact ⟨CommAlgCat.ofHom f, hf, fun g hg => CommAlgCat.hom_ext (hu g.hom hg)⟩
  have hA {R : CommAlgCat.{u} k} (f g : A ⟶ R) (h : ∀ l, f (c.coord l) = g (c.coord l)) :
      f = g := by
    have h₁ : f.hom.comp (MvPolynomial.aeval (R := k) c.coord) =
        g.hom.comp (MvPolynomial.aeval (R := k) c.coord) :=
      MvPolynomial.algHom_ext fun l => by simpa using h l
    ext z
    obtain ⟨z, rfl⟩ := hc.2 z
    exact AlgHom.congr_fun h₁ z
  have hj (l) : IsUnit (j (c.coord (ι l))) := isUnit_of_away hB l
  have hφ (l) : IsUnit (φ (.X l)) := isUnit_of_away hT l
  obtain ⟨i, hi, -⟩ := U' hj
  have hiq : i ≫ q = 𝟙 T := (U' (y := fun l => φ (.X l)) hφ).unique
    (fun l => (congrArg q (hi l)).trans (hq l)) fun l => rfl
  obtain ⟨c₁, hc₁⟩ := exists_coordinateSystem_of_away hT
  have hP (n : ℕ) : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  have hAs : Algebra.Smooth k A := .of_equiv (AlgEquiv.ofBijective _ hc)
  refine ⟨i, c₁, _, fun t => j (c.coord ((Fintype.equivFin {l // l ∉ Set.range ι}).symm t)),
    smooth_of_away hB, smooth_of_away hT, isDomain_of_away hT, MvPolynomial.algHom_ext fun l => by
      rw [MvPolynomial.aeval_X, hc₁], hiq, ?_, fun l => by rw [hc₁, hi], fun {R} f hf hf' => ?_⟩
  · let e := (Fintype.equivFin {l // l ∉ Set.range ι}).symm
    have he : Function.Injective fun t => (e t : Fin n) := Subtype.val_injective.comp e.injective
    intro R i' y
    let y' := Function.extend ι (fun l => i' (φ (.X l))) (Function.extend (fun t => (e t).1) y 0)
    have h₁ (l) : y' (ι l) = i' (φ (.X l)) := hι.extend_apply _ _ l
    have h₂ (t) : y' (e t) = y t := (Function.extend_apply' _ _ _ (e t).2).trans
      (he.extend_apply _ _ t)
    obtain ⟨f, hf, hu⟩ := U (y := y') fun l => by rw [h₁]; exact (hφ l).map i'.hom
    refine ⟨f, ⟨(U' (y := fun l => i' (φ (.X l))) fun l => (hφ l).map i'.hom).unique
      (fun l => (congrArg f (hi l)).trans ((hf _).trans (h₁ l))) fun l => rfl,
      fun t => (hf _).trans (h₂ t)⟩, fun g ⟨hg, hg'⟩ => hu g fun l => ?_⟩
    by_cases hl : l ∈ Set.range ι
    · obtain ⟨l, rfl⟩ := hl
      rw [h₁, ← hg]
      exact congrArg g (hi l).symm
    · obtain ⟨t, rfl⟩ : ∃ t, (e t).1 = l := ⟨e.symm ⟨l, hl⟩, by simp⟩
      exact (hg' t).trans (h₂ t).symm
  · obtain ⟨g, hg, hu⟩ := U' hf'
    refine ⟨g, hA _ _ fun l => ?_, fun g' hg' => hu g' fun l => ?_⟩
    · by_cases hl : l ∈ Set.range ι
      · obtain ⟨l, rfl⟩ := hl
        exact (congrArg g (hq l)).trans (hg l)
      · exact (congrArg g (hq' l hl)).trans ((map_zero g.hom).trans (hf l hl).symm)
    · rw [← hg']
      exact (congrArg g' (hq l)).symm

end DerivedGeometry

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a : X.obj}

/-- **Actions of the multiplicative group pass to epimorphic images** that they preserve. -/
theorem Scaling.exists_restriction (s : Scaling a) {a₁ : X.obj} (m : a ⟶ a₁)
    (hm : ∀ {R : CommAlgCat.{u} k} (f g : X.p.obj a₁ ⟶ R),
      X.p.map m ≫ f = X.p.map m ≫ g → f = g)
    (h : ∀ ⦃y : X.obj⦄ (b : (X.p.obj y)ˣ) (g : a₁ ⟶ y),
      ∃ f, X.p.map m ≫ f = X.p.map (s.smul b (m ≫ g))) :
    ∃ s' : Scaling a₁, ∀ ⦃y : X.obj⦄ (b : (X.p.obj y)ˣ) (g : a₁ ⟶ y),
      m ≫ s'.smul b g = s.smul b (m ≫ g) := by
  have : Epi m := ⟨fun g g' h => X.hom_ext_of_factor m (hm _ _ (by
    rw [← X.p.map_comp, ← X.p.map_comp, h])) h⟩
  have hex ⦃y : X.obj⦄ (b : (X.p.obj y)ˣ) (g : a₁ ⟶ y) : ∃ g', m ≫ g' = s.smul b (m ≫ g) := by
    obtain ⟨f, hf⟩ := h b g
    obtain ⟨g', -, hg'⟩ := X.exists_factor m (s.smul b (m ≫ g)) f hf.symm
    exact ⟨g', hg'⟩
  choose ρ hρ using hex
  refine ⟨⟨ρ, fun y g => (cancel_epi m).1 ?_, fun y a b g => (cancel_epi m).1 ?_,
    fun y z a g h => (cancel_epi m).1 ?_⟩, hρ⟩
  · rw [hρ, s.one_smul]
  · rw [hρ, hρ, hρ, s.mul_smul]
  · rw [hρ, ← Category.assoc, hρ, s.smul_comp, Category.assoc]

/-- **The torus of some coordinates** `ι` of an affine space `a`: the part `a'` where they are
invertible is a free extension of the part `a₁` where the others are 0, on functions. -/
theorem exists_torusPart {n r : ℕ} {c : CoordinateSystem k (X.p.obj a) (Fin n)}
    (hc : Function.Bijective (MvPolynomial.aeval (R := k) c.coord)) {ι : Fin r → Fin n}
    (hι : Function.Injective ι) :
    ∃ (a' a₁ : X.obj) (j : a ⟶ a') (q : a' ⟶ a₁) (i : X.p.obj a₁ ⟶ X.p.obj a')
      (c₁ : CoordinateSystem k (X.p.obj a₁) (Fin r)) (N : ℕ) (x : Fin N → X.p.obj a'),
      Algebra.Smooth k (X.p.obj a') ∧ Algebra.Smooth k (X.p.obj a₁) ∧ IsDomain (X.p.obj a₁) ∧
      (letI := (MvPolynomial.aeval (R := k) c₁.coord).toRingHom.toAlgebra
       IsLocalization.Away (∏ l, MvPolynomial.X l : MvPolynomial (Fin r) k) (X.p.obj a₁)) ∧
      (letI := (X.p.map j).hom.toRingHom.toAlgebra
       IsLocalization.Away (∏ l, c.coord (ι l)) (X.p.obj a')) ∧
      i ≫ X.p.map q = 𝟙 _ ∧ IsFreeExtension i x ∧
      (∀ l, i (c₁.coord l) = X.p.map j (c.coord (ι l))) ∧
      (∀ l, X.p.map (j ≫ q) (c.coord (ι l)) = c₁.coord l) ∧
      (∀ l ∉ Set.range ι, X.p.map (j ≫ q) (c.coord l) = 0) ∧
      ∀ {R : CommAlgCat.{u} k} (f : X.p.obj a ⟶ R), (∀ l ∉ Set.range ι, f (c.coord l) = 0) →
        (∀ l, IsUnit (f (c.coord (ι l)))) → ∃! g, X.p.map (j ≫ q) ≫ g = f := by
  let b₀ := ∏ l, c.coord (ι l)
  let p : MvPolynomial (Fin r) k := ∏ l, .X l
  obtain ⟨a', j, e, hj⟩ := X.exists_lift_iso a (S := .of k (Localization.Away b₀))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) _))
  have hB : (letI := (X.p.map j).hom.toRingHom.toAlgebra
             IsLocalization.Away b₀ (X.p.obj a')) :=
    let _ := (X.p.map j).hom.toRingHom.toAlgebra
    IsLocalization.isLocalization_of_algEquiv (.powers b₀)
      (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hj) r).symm)
  let φ₀ := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away p)
  have hφ₀ (l) : IsUnit (φ₀ (.X l)) := by
    have h : IsUnit (φ₀ (∏ l, .X l)) := IsLocalization.Away.algebraMap_isUnit p
    rw [map_prod] at h
    exact IsUnit.prod_univ_iff.1 h l
  obtain ⟨q₀, hq₀, -⟩ := MvPolynomial.existsUnique_algHom_of_isLocalization hc hB
    (y := Function.extend ι (fun l => φ₀ (.X l)) 0) fun l => by rw [hι.extend_apply]; exact hφ₀ l
  obtain ⟨a₁, q, e₁, hq⟩ := X.exists_lift_iso a' (CommAlgCat.ofHom q₀)
  let φ : MvPolynomial (Fin r) k →ₐ[k] X.p.obj a₁ := (CommAlgCat.algEquivOfIso e₁).toAlgHom.comp φ₀
  have hT : (letI := φ.toRingHom.toAlgebra; IsLocalization.Away p (X.p.obj a₁)) :=
    let _ := φ.toRingHom.toAlgebra
    IsLocalization.isLocalization_of_algEquiv (.powers p)
      (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e₁).toRingEquiv) fun r => rfl)
  have hq' (l) : X.p.map q (X.p.map j (c.coord l)) =
      CommAlgCat.algEquivOfIso e₁ (Function.extend ι (fun l => φ₀ (.X l)) 0 l) := by
    rw [hq]
    exact congrArg (CommAlgCat.algEquivOfIso e₁) (hq₀ l)
  have h₀ (l) (hl : l ∉ Set.range ι) : X.p.map q (X.p.map j (c.coord l)) = 0 := by
    rw [hq', Function.extend_apply' _ _ _ hl]
    exact map_zero _
  obtain ⟨i, c₁, N, x, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_torusPart_of_isLocalization hc hι hB hT (q := X.p.map q) (fun l => by
      rw [hq', hι.extend_apply]
      rfl) h₀
  refine ⟨a', a₁, j, q, i, c₁, N, x, h₁, h₂, h₃, by rw [h₄]; exact hT, hB, h₅, h₆, h₇, ?_⟩
  rw [X.p.map_comp]
  exact ⟨fun l => (congrArg (X.p.map q) (h₇ l)).symm.trans (congrArg (fun f => f (c₁.coord l)) h₅),
    h₀, h₈⟩

end DerivedGeometry.ClassicalPrestack

end
