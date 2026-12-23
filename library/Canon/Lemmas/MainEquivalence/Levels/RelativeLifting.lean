import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting

/-!
# Infinitesimal lifting relative to an algebra of functions

A point of a prestack in groupoids over an algebra `R` is formally smooth over the product of the
prestack with `Spec B`, for a map `B → R`, when its morphisms to the target of a square-zero
thickening lift to the source together with the map of `B`.  A coproduct of such a point with a
point over `S` is formally smooth over `B ⊗ S`.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting`
* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.formallySmooth_of_coproduct`
-/

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k}

/-- **Infinitesimal lifting relative to an algebra of functions** on a point. -/
def HasRelativeLifting {w : W.obj} {B : CommAlgCat.{u} k} (ρ : B ⟶ W.p.obj w) : Prop :=
  ∀ ⦃t t₀ : W.obj⦄ (p : t ⟶ t₀), Function.Surjective (W.p.map p).hom →
    (∀ x y, (W.p.map p).hom x = 0 → (W.p.map p).hom y = 0 → x * y = 0) →
    ∀ (f : w ⟶ t₀) (b : B ⟶ W.p.obj t), b ≫ W.p.map p = ρ ≫ W.p.map f →
      ∃ g : w ⟶ t, g ≫ p = f ∧ ρ ≫ W.p.map g = b

/-- A thickening of algebras under the algebra of a point is one of points. -/
theorem exists_thickening (b : W.obj) {S : CommAlgCat.{u} k} (φ : W.p.obj b ⟶ S) (I : Ideal S)
    (hI : I ^ 2 = ⊥) :
    ∃ (t t₀ : W.obj) (β : b ⟶ t) (p : t ⟶ t₀) (e : S ≅ W.p.obj t)
      (e₀ : CommAlgCat.of k (S ⧸ I) ≅ W.p.obj t₀), W.p.map β = φ ≫ e.hom ∧
        e.hom ≫ W.p.map p = CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) ≫ e₀.hom ∧
        Function.Surjective (W.p.map p).hom ∧
        ∀ x y, (W.p.map p).hom x = 0 → (W.p.map p).hom y = 0 → x * y = 0 := by
  obtain ⟨t, β, e, hβ⟩ := W.exists_lift_iso b φ
  obtain ⟨t₀, p, e₀, hp⟩ := W.exists_lift_iso t
    (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hp' : ∀ z, (W.p.map p).hom z = e₀.hom.hom (Ideal.Quotient.mk I (e.inv.hom z)) := fun z => by
    rw [hp]; rfl
  refine ⟨t, t₀, β, p, e, e₀, hβ, by rw [hp, Category.assoc, Iso.hom_inv_id_assoc], fun z => ?_,
    fun x y hx hy => ?_⟩
  · obtain ⟨y, hy⟩ := (CommAlgCat.algEquivOfIso e₀).surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := (CommAlgCat.algEquivOfIso e).symm.surjective x
    exact ⟨w, (hp' w).trans hy⟩
  · have key : ∀ z, (W.p.map p).hom z = 0 → e.inv.hom z ∈ I := fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.1 ((CommAlgCat.algEquivOfIso e₀).injective
        (((hp' z).symm.trans hz).trans (map_zero _).symm))
    refine (CommAlgCat.algEquivOfIso e).symm.injective ?_
    change e.inv.hom (x * y) = e.inv.hom 0
    rw [map_zero, map_mul]
    have h := Ideal.mul_mem_mul (key x hx) (key y hy)
    rwa [← pow_two, hI] at h

/-- **The algebra of a coproduct** with a point that has relative lifting. -/
theorem HasRelativeLifting.formallySmooth_of_coproduct {a b c : W.obj} {B : CommAlgCat.{u} k}
    {ρ : B ⟶ W.p.obj a} (ha : HasRelativeLifting ρ) (m : a ⟶ c) (n : b ⟶ c)
    (huniv : ∀ (d : W.obj) (f : a ⟶ d) (g : b ⟶ d), ∃! h : c ⟶ d, m ≫ h = f ∧ n ≫ h = g) :
    (Algebra.TensorProduct.productMap (ρ ≫ W.p.map m).hom
      (W.p.map n).hom).toRingHom.FormallySmooth := by
  let P := B ⊗[k] W.p.obj b
  let := (Algebra.TensorProduct.productMap (ρ ≫ W.p.map m).hom (W.p.map n).hom).toRingHom.toAlgebra
  refine Algebra.FormallySmooth.of_comp_surjective fun S _ _ I hI f => ?_
  let _ : Algebra k S := ((algebraMap P S).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let s := IsScalarTower.toAlgHom k P S
  let sB : B ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom (s.comp Algebra.TensorProduct.includeLeft)
  let sb : W.p.obj b ⟶ CommAlgCat.of k S :=
    CommAlgCat.ofHom (s.comp Algebra.TensorProduct.includeRight)
  obtain ⟨t, t₀, β, p, e, e₀, hβ, hp, hs, hz⟩ := W.exists_thickening b sb I hI
  have : IsScalarTower k P (W.p.obj c) := IsScalarTower.of_algebraMap_eq fun r =>
    ((Algebra.TensorProduct.productMap (ρ ≫ W.p.map m).hom (W.p.map n).hom).commutes r).symm
  let fc : W.p.obj c ⟶ CommAlgCat.of k (S ⧸ I) := CommAlgCat.ofHom (f.restrictScalars k)
  have hB : ρ ≫ W.p.map m ≫ fc = sB ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) := by
    ext r
    refine Eq.trans (congrArg f ?_) (f.commutes (r ⊗ₜ 1))
    exact ((Algebra.TensorProduct.productMap_apply_tmul _ _ r 1).trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _))).symm
  have hb : W.p.map n ≫ fc = sb ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) := by
    ext r
    refine Eq.trans (congrArg f ?_) (f.commutes (1 ⊗ₜ r))
    exact ((Algebra.TensorProduct.productMap_apply_tmul _ _ 1 r).trans
      ((congrArg (· * _) (map_one _)).trans (one_mul _))).symm
  obtain ⟨h₀, hh₀, hnh₀⟩ := W.exists_factor n (β ≫ p) (fc ≫ e₀.hom) (by
    rw [Functor.map_comp, hβ, Category.assoc, hp, ← Category.assoc, ← Category.assoc, hb])
  obtain ⟨γ, hγ, hγ'⟩ := ha p hs hz (m ≫ h₀) (sB ≫ e.hom) (by
    rw [Category.assoc, hp, Functor.map_comp, hh₀, ← Category.assoc, ← hB]
    simp only [Category.assoc])
  obtain ⟨h, ⟨hmh, hnh⟩, -⟩ := huniv t γ β
  obtain ⟨_, -, huniq⟩ := huniv t₀ (m ≫ h₀) (n ≫ h₀)
  have heq : h ≫ p = h₀ := (huniq _ ⟨by rw [← Category.assoc, hmh, hγ],
    by rw [← Category.assoc, hnh, hnh₀]⟩).trans (huniq _ ⟨rfl, rfl⟩).symm
  have key : (W.p.map h ≫ e.inv).hom.comp (Algebra.TensorProduct.productMap (ρ ≫ W.p.map m).hom
      (W.p.map n).hom) = s := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, Algebra.TensorProduct.productMap_left]
      refine congrArg CommAlgCat.Hom.hom (?_ : (ρ ≫ W.p.map m) ≫ W.p.map h ≫ e.inv = sB)
      rw [Category.assoc, ← Category.assoc (W.p.map m), ← Functor.map_comp, hmh, ← Category.assoc,
        hγ', Category.assoc, e.hom_inv_id, Category.comp_id]
    · have e₁ : W.p.map n ≫ W.p.map h ≫ e.inv = sb := by
        rw [← Category.assoc, ← Functor.map_comp, hnh, hβ, Category.assoc, e.hom_inv_id,
          Category.comp_id]
      refine AlgHom.ext fun r => Eq.trans (congrArg (W.p.map h ≫ e.inv).hom ?_)
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e₁) r)
      exact (Algebra.TensorProduct.productMap_apply_tmul _ _ 1 r).trans
        ((congrArg (· * _) (map_one _)).trans (one_mul _))
  refine ⟨{ toRingHom := (W.p.map h ≫ e.inv).hom.toRingHom,
            commutes' := fun r => AlgHom.congr_fun key r }, ?_⟩
  refine AlgHom.ext fun r => (CommAlgCat.algEquivOfIso e₀).injective ?_
  have e₁ : (W.p.map h ≫ e.inv) ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) ≫ e₀.hom =
      fc ≫ e₀.hom := by
    rw [← hp, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, heq, hh₀]
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e₁) r

end DerivedGeometry.ClassicalPrestack

end
