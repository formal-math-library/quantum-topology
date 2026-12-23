import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# The algebra of a coproduct with a point that lifts relatively

Let a point `a` of a prestack in groupoids lift along thickenings relative to a point `y` of
another prestack.  Then the algebra of a coproduct of `a` with a point `b` is formally smooth over
the tensor product of the algebras of `b` and `y`.

## Main result

* `DerivedGeometry.ClassicalPrestack.HasLiftingOver.formallySmooth`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {Y B : ClassicalPrestack k}

/-- A point of a product with a given first component and a map to the second one from a given
point, over a given map of algebras. -/
theorem exists_prod_lift (t : B.obj) {y : Y.obj} (f : Y.p.obj y ⟶ B.p.obj t) :
    ∃ (T : FiberProductPoint B.toFinal Y.toFinal) (h : T.fst = t) (n : y ⟶ T.snd),
      Y.p.map n ≫ eqToHom T.base_eq = f ≫ eqToHom (congrArg B.p.obj h.symm) := by
  obtain ⟨y', n, hn⟩ := Y.exists_lift y f
  have h : Y.p.obj y' = B.p.obj t := IsHomLift.codomain_eq Y.p f n
  refine ⟨⟨t, y', eqToIso h.symm, IsHomLift.of_fac' (𝟭 _) _ _ rfl h (by
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩, rfl, n, ?_⟩
  have := IsHomLift.fac' Y.p f n
  simp [this]

/-- The identification of the algebras of the components of a point of a product. -/
theorem iso_hom_eq (a : FiberProductPoint B.toFinal Y.toFinal) :
    a.iso.hom = eqToHom a.base_eq.symm := by
  have h := @IsHomLift.fac' _ _ _ _ (base k).p _ _ _ _ (𝟙 (B.p.obj a.fst)) a.iso.hom a.isHomLift
  exact h.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

/-- The map of algebras of the second component of a morphism of points of a product. -/
theorem map_snd_eq {a b : FiberProductPoint B.toFinal Y.toFinal} (f : a ⟶ b) :
    Y.p.map f.snd = eqToHom a.base_eq ≫ B.p.map f.fst ≫ eqToHom b.base_eq.symm :=
  have := FiberProductPoint.isHomLift_snd f
  IsHomLift.fac' Y.p (B.p.map f.fst) f.snd

theorem eqToHom_conj {C : Type*} [Category* C] {a a' b b' : C} (p : a' = a) (q : b = b')
    (f : a ⟶ b) : eqToHom p.symm ≫ eqToHom p ≫ f ≫ eqToHom q = f ≫ eqToHom q := by
  subst p q
  simp

/-- The algebra of the second component of a point of a product, in the algebra of the first. -/
def sndAlgebra (a : FiberProductPoint B.toFinal Y.toFinal) {y : Y.obj} (m : y ⟶ a.snd) :
    Y.p.obj y →ₐ[k] B.p.obj a.fst :=
  (Y.p.map m ≫ eqToHom a.base_eq).hom

/-- **The algebra of a coproduct** with a point that lifts relative to a point of another prestack
is formally smooth over the tensor product. -/
theorem HasLiftingOver.formallySmooth {a : FiberProductPoint B.toFinal Y.toFinal} {y : Y.obj}
    {m : y ⟶ a.snd} (ha : HasLiftingOver (fiberProductSnd B.toFinal Y.toFinal) (a := a) m)
    {b c : B.obj} (n₁ : b ⟶ c) (n₂ : a.fst ⟶ c)
    (huniv : ∀ (d : B.obj) (f : b ⟶ d) (g : a.fst ⟶ d), ∃! h : c ⟶ d, n₁ ≫ h = f ∧ n₂ ≫ h = g) :
    (Algebra.TensorProduct.productMap (B.p.map n₁).hom
      ((B.p.map n₂).hom.comp (sndAlgebra a m))).toRingHom.FormallySmooth := by
  let φ := Algebra.TensorProduct.productMap (B.p.map n₁).hom
    ((B.p.map n₂).hom.comp (sndAlgebra a m))
  let _ := φ.toRingHom.toAlgebra
  have hφ : IsScalarTower k (B.p.obj b ⊗[k] Y.p.obj y) (B.p.obj c) :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  refine Algebra.FormallySmooth.of_comp_surjective fun D _ _ I hI f => ?_
  let _ : Algebra k D := ((algebraMap (B.p.obj b ⊗[k] Y.p.obj y) D).comp
    (algebraMap k (B.p.obj b ⊗[k] Y.p.obj y))).toAlgebra
  have : IsScalarTower k (B.p.obj b ⊗[k] Y.p.obj y) D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let δ : B.p.obj b ⊗[k] Y.p.obj y →ₐ[k] D := IsScalarTower.toAlgHom k _ D
  obtain ⟨t, β, e, hβ⟩ := B.exists_lift_iso b
    (CommAlgCat.ofHom (δ.comp Algebra.TensorProduct.includeLeft))
  obtain ⟨T, rfl, n', hn'⟩ := exists_prod_lift t
    (CommAlgCat.ofHom (δ.comp Algebra.TensorProduct.includeRight) ≫ e.hom)
  obtain ⟨T₀, P, e₀, hP⟩ : ∃ (T₀ : FiberProductPoint B.toFinal Y.toFinal) (P : T ⟶ T₀)
      (e₀ : CommAlgCat.of k (D ⧸ I) ≅ B.p.obj T₀.fst), B.p.map P.fst =
        (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)) ≫ e₀.hom :=
    (B.prod Y).exists_lift_iso T (e.inv ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  have hf (z) : f (φ z) = Ideal.Quotient.mk I (δ z) := f.commutes z
  have hφ₁ (r) : φ (r ⊗ₜ 1) = (B.p.map n₁).hom r :=
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _))
  have hφ₂ (s) : φ (1 ⊗ₜ s) = (B.p.map n₂).hom (sndAlgebra a m s) :=
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * _) (map_one _)).trans (one_mul _))
  obtain ⟨h₀, hh₀, hnh₀⟩ := B.exists_factor n₁ (β ≫ P.fst)
    (CommAlgCat.ofHom (f.restrictScalars k) ≫ e₀.hom) (by
      rw [Functor.map_comp, hβ, hP, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      ext r
      exact (congrArg e₀.hom.hom (hf (r ⊗ₜ 1))).symm.trans
        (congrArg (fun z => e₀.hom.hom (f z)) (hφ₁ r)))
  obtain ⟨χ, hχ, hmχ⟩ := Y.exists_factor m (n' ≫ P.snd)
    (eqToHom a.base_eq ≫ B.p.map (n₂ ≫ h₀) ≫ eqToHom T₀.base_eq.symm) (by
      have h1 : CommAlgCat.ofHom (δ.comp Algebra.TensorProduct.includeRight) ≫
          CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) = (Y.p.map m ≫ eqToHom a.base_eq) ≫
            B.p.map n₂ ≫ CommAlgCat.ofHom (f.restrictScalars k) := by
        ext s
        exact (hf (1 ⊗ₜ s)).symm.trans (congrArg f (hφ₂ s))
      rw [Functor.map_comp, map_snd_eq, reassoc_of% hn', hP, Functor.map_comp, hh₀]
      simp only [eqToHom_refl, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h1])
  obtain ⟨g₁, hg₁, hg₁'⟩ := ha P (by
    change IsThickening (B.p.map P.fst)
    rw [hP]
    refine (isThickening_comp_iso_iff _ e₀).2 ((isThickening_iso_comp_iff e.symm _).2
      ⟨Ideal.Quotient.mk_surjective, fun x y hx hy => ?_⟩)
    have h := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx)
      (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    rwa [← pow_two, hI] at h) ⟨n₂ ≫ h₀, χ, by
      change B.p.map _ ≫ T₀.iso.hom = a.iso.hom ≫ Y.p.map χ
      rw [iso_hom_eq, iso_hom_eq, hχ]
      exact (eqToHom_conj _ _ _).symm⟩ n' hmχ.symm
  obtain ⟨g, hg, hg'⟩ : ∃ g : a ⟶ T, g.fst ≫ P.fst = n₂ ≫ h₀ ∧ m ≫ g.snd = n' :=
    ⟨g₁, (congrArg FiberProductPoint.Hom.fst hg₁ :), hg₁'⟩
  obtain ⟨h, ⟨hn₁, hn₂⟩, -⟩ := huniv _ β g.fst
  obtain ⟨_, -, huniq⟩ := huniv _ (n₁ ≫ h₀) (n₂ ≫ h₀)
  have heq : h ≫ P.fst = h₀ := (huniq _ ⟨by rw [← Category.assoc, hn₁, hnh₀],
    by rw [← Category.assoc, hn₂, hg]⟩).trans
      (huniq _ ⟨rfl, rfl⟩).symm
  refine ⟨{ toRingHom := (B.p.map h ≫ e.inv).hom.toRingHom, commutes' := fun r => ?_ }, ?_⟩
  · have key : (B.p.map h ≫ e.inv).hom.comp φ = δ := by
      have he := fun z => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) z
      refine Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) (AlgHom.ext fun s => ?_)
      · refine (congrArg (B.p.map h ≫ e.inv).hom (hφ₁ r)).trans ?_
        have h1 := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
          ((B.p.map_comp n₁ h).symm.trans ((congrArg B.p.map hn₁).trans hβ))) r
        exact (congrArg e.inv.hom h1).trans (he _)
      · refine (congrArg (B.p.map h ≫ e.inv).hom (hφ₂ s)).trans ?_
        have h1 := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
          ((B.p.map_comp n₂ h).symm.trans (congrArg B.p.map hn₂))) (sndAlgebra a m s)
        have h2 : (Y.p.map m ≫ eqToHom a.base_eq) ≫ B.p.map g.fst =
            CommAlgCat.ofHom (δ.comp Algebra.TensorProduct.includeRight) ≫ e.hom := by
          have h3 := congrArg (· ≫ eqToHom T.base_eq) (congrArg Y.p.map hg')
          simp only [hn', Functor.map_comp, map_snd_eq] at h3
          simpa using h3
        exact (congrArg e.inv.hom (h1.trans
          (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h2) s))).trans (he _)
    exact AlgHom.congr_fun key r
  · refine AlgHom.ext fun r => (CommAlgCat.algEquivOfIso e₀).injective ?_
    change e₀.hom.hom (Ideal.Quotient.mk I (e.inv.hom ((B.p.map h).hom r))) = e₀.hom.hom (f r)
    refine Eq.trans (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hP).symm
      ((B.p.map h).hom r)) ?_
    refine Eq.trans ?_ (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hh₀) r)
    rw [← heq, Functor.map_comp]
    rfl

end DerivedGeometry.ClassicalPrestack

end
