import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekRetraction

/-!
# Smooth changes of base from those étale over polynomial algebras

Let sheaves on the prestacks of algebras be pulled back along maps of algebras.  A smooth algebra is
a retract of one étale over a polynomial algebra, so a universal arrow that stays universal along
all of these stays universal along every smooth change of base.

* `SatakeTheory.CoarseFunctor.Frame.isKeptUniversal_of_etale_mvPolynomial`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [CommRing k] [Algebra ℚ k] (D : (CommAlgCat.{u} k)ᵒᵖ ⥤ Prestack k)

/-- The algebra of polynomials over an algebra. -/
abbrev toPolynomials (A : CommAlgCat.{u} k) (n : ℕ) :
    A ⟶ CommAlgCat.of k (MvPolynomial (Fin n) A) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A))

/-- Pullbacks along maps of algebras with the same composite agree. -/
theorem sheafPullback_map_comm {A B B' C : CommAlgCat.{u} k} {a : A ⟶ B} {b : B ⟶ C} {a' : A ⟶ B'}
    {b' : B' ⟶ C} (h : a ≫ b = a' ≫ b') :
    sheafPullback (D.map a.op) ⋙ sheafPullback (D.map b.op) =
      sheafPullback (D.map a'.op) ⋙ sheafPullback (D.map b'.op) := by
  rw [← sheafPullback_comp, ← D.map_comp, ← op_comp, h, op_comp, D.map_comp, sheafPullback_comp]

/-- Pullback along a composite. -/
theorem sheafPullback_map_comp {A B C : CommAlgCat.{u} k} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C}
    (h : a ≫ b = c) :
    sheafPullback (D.map c.op) = sheafPullback (D.map a.op) ⋙ sheafPullback (D.map b.op) := by
  rw [← sheafPullback_comp, ← D.map_comp, ← op_comp, h]

/-- Pullback along a retraction. -/
theorem sheafPullback_map_id {A B : CommAlgCat.{u} k} {a : A ⟶ B} {b : B ⟶ A} (h : a ≫ b = 𝟙 A) :
    sheafPullback (D.map a.op) ⋙ sheafPullback (D.map b.op) = 𝟭 _ := by
  rw [← sheafPullback_map_comp D h, op_id, D.map_id]
  simp [sheafPullback]

/-- **Kept universality along smooth maps** from that along maps étale over polynomials. -/
theorem isKeptUniversal_of_etale_mvPolynomial {A A' C C' : CommAlgCat.{u} k} {f : A ⟶ A'}
    {g : A ⟶ C} {i : A' ⟶ C'} {j : C ⟶ C'} (hP : IsPushout f g i j)
    (hf : f.hom.toRingHom.Smooth)
    (hsq : D.map j.op ≫ D.map g.op = D.map i.op ≫ D.map f.op)
    {M : qcohHo.obj (op (D.obj (op C)))} {N : qcohHo.obj (op (D.obj (op A)))}
    {η : M ⟶ (sheafPullback (D.map g.op)).obj N}
    (hη : (sheafPullback (D.map g.op)).IsUniversalArrowTo η)
    (h : ∀ (n : ℕ) {W W' : CommAlgCat.{u} k} {e : CommAlgCat.of k (MvPolynomial (Fin n) A) ⟶ W}
      {i' : W ⟶ W'} {j' : C ⟶ W'}, e.hom.toRingHom.Etale →
        IsPushout (toPolynomials A n ≫ e) g i' j' →
          ∀ hsq' : D.map j'.op ≫ D.map g.op = D.map i'.op ≫ D.map (toPolynomials A n ≫ e).op,
            IsKeptUniversal hsq' η) :
    IsKeptUniversal hsq η := by
  let _ : Algebra A A' := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun c ↦ (f.hom.commutes c).symm
  have : Algebra.Smooth A A' := RingHom.smooth_algebraMap.1 hf
  obtain ⟨n, W, _, _, _, _, _, s, r, hrs⟩ := Algebra.Smooth.exists_etale_retraction A A'
  let _ : Algebra k W := ((algebraMap A W).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A W := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (MvPolynomial (Fin n) A) W :=
    IsScalarTower.to₁₃₄ k A (MvPolynomial (Fin n) A) W
  let e : CommAlgCat.of k (MvPolynomial (Fin n) A) ⟶ CommAlgCat.of k W :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) A) W)
  let s' : A' ⟶ CommAlgCat.of k W := CommAlgCat.ofHom (s.restrictScalars k)
  let r' : CommAlgCat.of k W ⟶ A' := CommAlgCat.ofHom (r.restrictScalars k)
  have hsr : s' ≫ r' = 𝟙 A' := CommAlgCat.hom_ext (AlgHom.ext fun a ↦ DFunLike.congr_fun hrs a)
  have hs : toPolynomials A n ≫ e = f ≫ s' := CommAlgCat.hom_ext (AlgHom.ext fun a ↦
    (IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) A) W a).symm.trans (s.commutes a).symm)
  have hr : (toPolynomials A n ≫ e) ≫ r' = f := by rw [hs, Category.assoc, hsr, Category.comp_id]
  have hP' := IsPushout.of_hasPushout (toPolynomials A n ≫ e) g
  let i' := pushout.inl (toPolynomials A n ≫ e) g
  let j' := pushout.inr (toPolynomials A n ≫ e) g
  let S := hP.desc (s' ≫ i') j' (by rw [← Category.assoc, ← hs, hP'.w])
  let R := hP'.desc (r' ≫ i) j (by rw [← Category.assoc, hr, hP.w])
  have hiS : i ≫ S = s' ≫ i' := hP.inl_desc _ _ _
  have hjS : j ≫ S = j' := hP.inr_desc _ _ _
  have hiR : i' ≫ R = r' ≫ i := hP'.inl_desc _ _ _
  have hjR : j' ≫ R = j := hP'.inr_desc _ _ _
  have hSR : S ≫ R = 𝟙 C' := hP.hom_ext
    (by rw [← Category.assoc, hiS, Category.assoc, hiR, ← Category.assoc, hsr, Category.id_comp,
      Category.comp_id])
    (by rw [← Category.assoc, hjS, hjR, Category.comp_id])
  have hsq' : D.map j'.op ≫ D.map g.op = D.map i'.op ≫ D.map (toPolynomials A n ≫ e).op := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, hP'.w]
  have he : e.hom.toRingHom.Etale := RingHom.etale_algebraMap.2 ‹_›
  let F := sheafPullback (D.map g.op)
  exact Functor.IsUniversalArrowTo.map_of_retract (f := F) (g := F) (i := 𝟭 _) (p := 𝟭 _)
    (ρ := 𝟭 _) (π := 𝟭 _) (ρ₂ := sheafPullback (D.map s'.op)) (π₂ := sheafPullback (D.map r'.op))
    (i₂ := sheafPullback (D.map S.op)) (p₂ := sheafPullback (D.map R.op)) rfl rfl rfl rfl
    (sheafPullback_map_comm D hiS) (sheafPullback_map_comm D hiR) (sheafPullback_map_id D hSR)
    (sheafPullback_map_id D hsr) (sheafPullback_square hsq) (sheafPullback_square hsq')
    (sheafPullback_map_comp D hjS) (sheafPullback_map_comp D hjR)
    (sheafPullback_map_comp D hs.symm) (sheafPullback_map_comp D hr) hη hη (h n he hP' hsq')

end SatakeTheory.CoarseFunctor.Frame
