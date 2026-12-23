import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints

/-!
# Prestacks with affine diagonal

The diagonal of a prestack is affine if affine schemes over it have affine fibre products.  In terms
of points this means that any two of them have a coproduct.

## Main definition

* `DerivedGeometry.ClassicalPrestack.HasAffineDiagonal`

## Main results

* `DerivedGeometry.ClassicalPrestack.HasAffineDiagonal.prod`: products.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- **Prestacks with affine diagonal**: affine schemes over the prestack have affine fibre products,
of finite type if both are. -/
def HasAffineDiagonal (X : ClassicalPrestack k) : Prop :=
  ∀ a b : X.obj, ∃ (c : X.obj) (m : a ⟶ c) (n : b ⟶ c),
    (∀ {y : X.obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) ∧
      (Algebra.FiniteType k (X.p.obj a) → Algebra.FiniteType k (X.p.obj b) →
        Algebra.FiniteType k (X.p.obj c))

/-- The functions on a fibre product of affine schemes over a third one. -/
theorem exists_pushout {R A B : CommAlgCat.{u} k} (f : R ⟶ A) (g : R ⟶ B) :
    ∃ (C : CommAlgCat.{u} k) (i : A ⟶ C) (j : B ⟶ C), IsPushout f g i j ∧
      (Algebra.FiniteType k A → Algebra.FiniteType k B → Algebra.FiniteType k C) := by
  let _ := f.hom.toRingHom.toAlgebra
  let _ := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : IsScalarTower k R B := .of_algebraMap_eq fun r => (g.hom.commutes r).symm
  let i : A →ₐ[k] A ⊗[R] B := Algebra.TensorProduct.includeLeft
  let j : B →ₐ[k] A ⊗[R] B := Algebra.TensorProduct.includeRight.restrictScalars k
  have w : f ≫ CommAlgCat.ofHom i = g ≫ CommAlgCat.ofHom j :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => by
      change algebraMap R A r ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] algebraMap R B r
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
  refine ⟨.of k (A ⊗[R] B), CommAlgCat.ofHom i, CommAlgCat.ofHom j,
    ⟨⟨w⟩, ⟨Limits.PushoutCocone.IsColimit.mk w (fun s => ?_) (fun s => ?_) (fun s => ?_)
      fun s t ht ht' => ?_⟩⟩, fun _ _ => ?_⟩
  · let _ := (f ≫ s.inl).hom.toRingHom.toAlgebra
    have : IsScalarTower k R s.pt := .of_algebraMap_eq fun r => ((f ≫ s.inl).hom.commutes r).symm
    exact CommAlgCat.ofHom ((Algebra.TensorProduct.lift (S := R)
      { s.inl.hom.toRingHom with commutes' := fun _ => rfl }
      { s.inr.hom.toRingHom with
        commutes' := fun r => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom s.condition.symm) r }
      fun _ _ => .all _ _).restrictScalars k)
  · ext r
    change s.inl.hom r * s.inr.hom 1 = s.inl.hom r
    rw [map_one, mul_one]
  · ext r
    change s.inl.hom 1 * s.inr.hom r = s.inr.hom r
    rw [map_one, one_mul]
  · refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      have h₁ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ht) x
      have h₂ := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ht') y
      have h₃ : x ⊗ₜ[R] y = i x * j y :=
        ((Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (by rw [mul_one, one_mul])).symm
      exact (congrArg t.hom h₃).trans ((map_mul t.hom _ _).trans (congrArg₂ (· * ·) h₁ h₂))
  · have : Algebra.FiniteType R B := .of_restrictScalars_finiteType k R B
    exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

variable {W T : ClassicalPrestack k}

/-- **Products have coproducts of points** if both prestacks do. -/
theorem HasAffineDiagonal.prod (hW : W.HasAffineDiagonal) (hT : T.HasAffineDiagonal) :
    (W.prod T).HasAffineDiagonal := by
  intro a b
  obtain ⟨c₁, m₁, n₁, h₁, hf₁⟩ := hW a.fst b.fst
  obtain ⟨c₂, m₂, n₂, h₂, hf₂⟩ := hT a.snd b.snd
  let f₁ : CommAlgCat.of k (W.p.obj a.fst ⊗[k] W.p.obj b.fst) ⟶ W.p.obj c₁ :=
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap (W.p.map m₁).hom (W.p.map n₁).hom)
  let f₂ : CommAlgCat.of k (W.p.obj a.fst ⊗[k] W.p.obj b.fst) ⟶ T.p.obj c₂ :=
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap (eqToHom a.base_eq.symm ≫ T.p.map m₂).hom
      (eqToHom b.base_eq.symm ≫ T.p.map n₂).hom)
  obtain ⟨S, i, j, hS, hfS⟩ := exists_pushout f₁ f₂
  obtain ⟨c, p, q, e, hp, hq⟩ := exists_lift_pair c₁ c₂ i j
  have hf (r) : f₁.hom (r ⊗ₜ 1) = (W.p.map m₁).hom r := by
    change (W.p.map m₁).hom r * (W.p.map n₁).hom 1 = _
    rw [map_one, mul_one]
  have hf' (r) : f₁.hom (1 ⊗ₜ r) = (W.p.map n₁).hom r := by
    change (W.p.map m₁).hom 1 * (W.p.map n₁).hom r = _
    rw [map_one, one_mul]
  have hg (r) : f₂.hom (r ⊗ₜ 1) = (eqToHom a.base_eq.symm ≫ T.p.map m₂).hom r := by
    change (eqToHom a.base_eq.symm ≫ T.p.map m₂).hom r *
      (eqToHom b.base_eq.symm ≫ T.p.map n₂).hom 1 = _
    rw [map_one, mul_one]
  have hg' (r) : f₂.hom (1 ⊗ₜ r) = (eqToHom b.base_eq.symm ≫ T.p.map n₂).hom r := by
    change (eqToHom a.base_eq.symm ≫ T.p.map m₂).hom 1 *
      (eqToHom b.base_eq.symm ≫ T.p.map n₂).hom r = _
    rw [map_one, one_mul]
  have hm : W.p.map m₁ ≫ i = (eqToHom a.base_eq.symm ≫ T.p.map m₂) ≫ j :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => by
      have := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hS.w) (r ⊗ₜ 1)
      exact (congrArg i.hom (hf r)).symm.trans (this.trans (congrArg j.hom (hg r))))
  have hn : W.p.map n₁ ≫ i = (eqToHom b.base_eq.symm ≫ T.p.map n₂) ≫ j :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => by
      have := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hS.w) (1 ⊗ₜ r)
      exact (congrArg i.hom (hf' r)).symm.trans (this.trans (congrArg j.hom (hg' r))))
  obtain ⟨m, -, hm₁, hm₂⟩ := exists_factor_pair (P := a) (z := c) (𝟙 a.fst) (𝟙 a.snd) (m₁ ≫ p)
    (m₂ ≫ q) (W.p.map (m₁ ≫ p)) (by simp) (by
      rw [T.p.map_comp, Category.assoc, hq, W.p.map_comp, hp, reassoc_of% hm]
      simp)
  obtain ⟨n, -, hn₁, hn₂⟩ := exists_factor_pair (P := b) (z := c) (𝟙 b.fst) (𝟙 b.snd) (n₁ ≫ p)
    (n₂ ≫ q) (W.p.map (n₁ ≫ p)) (by simp) (by
      rw [T.p.map_comp, Category.assoc, hq, W.p.map_comp, hp, reassoc_of% hn]
      simp)
  rw [Category.id_comp] at hm₁ hm₂ hn₁ hn₂
  refine ⟨c, m, n, fun {z} f g => ?_, fun ha hb => ?_⟩
  · obtain ⟨s₁, ⟨hs₁, hs₁'⟩, hu₁⟩ := h₁ f.fst g.fst
    obtain ⟨s₂, ⟨hs₂, hs₂'⟩, hu₂⟩ := h₂ f.snd g.snd
    have w : f₁ ≫ W.p.map s₁ = f₂ ≫ T.p.map s₂ ≫ eqToHom z.base_eq := by
      refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun x y => ?_)
      have e₁ : W.p.map m₁ ≫ W.p.map s₁ =
          (eqToHom a.base_eq.symm ≫ T.p.map m₂) ≫ T.p.map s₂ ≫ eqToHom z.base_eq := by
        rw [← W.p.map_comp, hs₁, Category.assoc, ← T.p.map_comp_assoc, hs₂, map_snd_eqToHom]
        simp
      have e₂ : W.p.map n₁ ≫ W.p.map s₁ =
          (eqToHom b.base_eq.symm ≫ T.p.map n₂) ≫ T.p.map s₂ ≫ eqToHom z.base_eq := by
        rw [← W.p.map_comp, hs₁', Category.assoc, ← T.p.map_comp_assoc, hs₂', map_snd_eqToHom]
        simp
      refine (map_mul (W.p.map s₁).hom _ _).trans (Eq.trans ?_
        (map_mul (T.p.map s₂ ≫ eqToHom z.base_eq).hom _ _).symm)
      exact congrArg₂ (· * ·) (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e₁) x)
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e₂) y)
    obtain ⟨t, ht, ht₁, ht₂⟩ := exists_factor_pair p q s₁ s₂
      (e.inv ≫ hS.desc (W.p.map s₁) (T.p.map s₂ ≫ eqToHom z.base_eq) w) (by
        rw [hp, Category.assoc, Iso.hom_inv_id_assoc, hS.inl_desc]) (by
        rw [hq, Category.assoc, Iso.hom_inv_id_assoc, hS.inr_desc])
    refine ⟨t, ⟨FiberProductPoint.Hom.ext ?_ ?_, FiberProductPoint.Hom.ext ?_ ?_⟩,
      fun t' ⟨h₃, h₄⟩ => ?_⟩
    · change m.fst ≫ t.fst = f.fst
      rw [hm₁, Category.assoc, ht₁, hs₁]
    · change m.snd ≫ t.snd = f.snd
      rw [hm₂, Category.assoc, ht₂, hs₂]
    · change n.fst ≫ t.fst = g.fst
      rw [hn₁, Category.assoc, ht₁, hs₁']
    · change n.snd ≫ t.snd = g.snd
      rw [hn₂, Category.assoc, ht₂, hs₂']
    · have k₁ : p ≫ t'.fst = s₁ := hu₁ _ ⟨by
        rw [← Category.assoc, ← hm₁]
        exact congrArg FiberProductPoint.Hom.fst h₃, by
        rw [← Category.assoc, ← hn₁]
        exact congrArg FiberProductPoint.Hom.fst h₄⟩
      have k₂ : q ≫ t'.snd = s₂ := hu₂ _ ⟨by
        rw [← Category.assoc, ← hm₂]
        exact congrArg FiberProductPoint.Hom.snd h₃, by
        rw [← Category.assoc, ← hn₂]
        exact congrArg FiberProductPoint.Hom.snd h₄⟩
      refine hom_ext_pair p q ((cancel_epi e.hom).1 (hS.hom_ext ?_ ?_)) (k₁.trans ht₁.symm)
        (k₂.trans ht₂.symm)
      · rw [← reassoc_of% hp, ← reassoc_of% hp, ← W.p.map_comp, ← W.p.map_comp, k₁, ht₁]
      · rw [← Category.assoc, ← Category.assoc, ← hq, Category.assoc, Category.assoc,
          ← map_snd_eqToHom, ← map_snd_eqToHom, ← T.p.map_comp_assoc, ← T.p.map_comp_assoc, k₂,
          ht₂]
  · have h₃ : Algebra.FiniteType k (T.p.obj a.snd) := a.base_eq ▸ ha
    have h₄ : Algebra.FiniteType k (T.p.obj b.snd) := b.base_eq ▸ hb
    have := hfS (hf₁ ha hb) (hf₂ h₃ h₄)
    exact .equiv this (CommAlgCat.algEquivOfIso e)

end DerivedGeometry.ClassicalPrestack
