import Canon.Lemmas.MatrixFactorization.RankOneRestrict
import Mathlib.Algebra.Homology.Double

/-!
# Complexes of two graded factorizations in which one term splits off

A complex `A ⟶ B` of two graded factorizations, seen through an additive functor `Φ` (in the
applications a restriction of the variables), in which one of the two terms splits off up to
homotopy, is equivalent to the other summand, placed in one degree.  This is the step at the
level of complexes of the invariance of the Khovanov–Rozansky complex under the first
Reidemeister move.

The argument is formal.  In a preadditive category, a complex `K` whose terms vanish outside two
degrees `i₀`, `i₁` joined by the differential `d`, with a morphism `H` from the term of degree
`i₁` to the term of degree `i₀`, is homotopy equivalent to an object `Y` placed in the degree
`i₀` as soon as `Y` is a complement of the image of `H` on which `d` vanishes, and dually for
`i₁`; the homotopy is `H`.  It is applied in the homotopy category of graded factorizations,
where relations up to homotopy of homomorphisms are equalities.

## Main results

* `HomologicalComplex.homotopyOfTwoDegrees`: the homotopy given by a morphism between the two
  terms of a complex in two degrees.
* `HomologicalComplex.homotopyEquivSingleOfSplitFst`,
  `HomologicalComplex.homotopyEquivSingleOfSplitSnd`: the two homotopy equivalences with a
  complex in one degree.
* `MatrixFactorization.ComplexEquiv.double_of_split_fst`,
  `MatrixFactorization.ComplexEquiv.double_of_split_snd`: the two statements for the image under
  a functor of a complex `A ⟶ B` of graded factorizations.
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] {ι : Type*} {c : ComplexShape ι} {i₀ i₁ : ι}
  (K : HomologicalComplex 𝒟 c)

/-- On a complex whose terms vanish outside two degrees `i₀`, `i₁` joined by the differential,
a morphism `H` from the term of degree `i₁` to the term of degree `i₀` is a homotopy between two
endomorphisms `f`, `g` of the complex as soon as `f - g` is `d ≫ H` in degree `i₀` and `H ≫ d` in
degree `i₁`. -/
noncomputable def homotopyOfTwoDegrees (h : c.Rel i₀ i₁) (hne : i₀ ≠ i₁)
    (hK : ∀ k, k ≠ i₀ → k ≠ i₁ → IsZero (K.X k)) (H : K.X i₁ ⟶ K.X i₀) (f g : K ⟶ K)
    (h₀ : f.f i₀ = K.d i₀ i₁ ≫ H + g.f i₀) (h₁ : f.f i₁ = H ≫ K.d i₀ i₁ + g.f i₁) :
    Homotopy f g := by
  classical
  exact
  { hom := fun i j => if hij : i = i₁ ∧ j = i₀ then
      eqToHom (by rw [hij.1]) ≫ H ≫ eqToHom (by rw [hij.2]) else 0
    zero := fun i j hij => dif_neg fun hh => hij (by rw [hh.1, hh.2]; exact h)
    comm := fun i => by
      by_cases hi₀ : i = i₀
      · subst hi₀
        rw [dNext_eq _ h, prevD, AddMonoidHom.mk'_apply]
        beta_reduce
        rw [dif_pos ⟨rfl, rfl⟩, dif_neg (fun hh : i = i₁ ∧ _ => hne hh.1), zero_comp, add_zero, h₀]
        simp
      · by_cases hi₁ : i = i₁
        · subst hi₁
          rw [prevD_eq _ h, dNext, AddMonoidHom.mk'_apply]
          beta_reduce
          rw [dif_neg (fun hh : c.next i = i ∧ i = i₀ => hi₀ hh.2),
            dif_pos (⟨rfl, rfl⟩ : i = i ∧ i₀ = i₀), comp_zero, zero_add, h₁]
          simp
        · exact (hK i hi₀ hi₁).eq_of_src _ _ }

variable [HasZeroObject 𝒟] [DecidableEq ι] [c.HasNoLoop]

/-- A complex whose terms vanish outside two degrees `i₀`, `i₁` joined by the differential, and
whose differential `d` has a section `H` (`H ≫ d = 𝟙`), is homotopy equivalent to the complement
`Y` of the image of `H`, placed in the degree `i₀`: here `F : Y ⟶ K.X i₀` and `G : K.X i₀ ⟶ Y`
satisfy `F ≫ d = 0`, `F ≫ G = 𝟙` and `G ≫ F + d ≫ H = 𝟙`. -/
noncomputable def homotopyEquivSingleOfSplitFst (h : c.Rel i₀ i₁) (h' : ¬c.Rel i₁ i₀)
    (hK : ∀ k, k ≠ i₀ → k ≠ i₁ → IsZero (K.X k)) {Y : 𝒟} (F : Y ⟶ K.X i₀) (G : K.X i₀ ⟶ Y)
    (H : K.X i₁ ⟶ K.X i₀) (h₁ : F ≫ K.d i₀ i₁ = 0) (h₂ : F ≫ G = 𝟙 Y)
    (h₃ : H ≫ K.d i₀ i₁ = 𝟙 (K.X i₁)) (h₄ : G ≫ F + K.d i₀ i₁ ≫ H = 𝟙 (K.X i₀)) :
    HomotopyEquiv K ((single 𝒟 c i₀).obj Y) where
  hom := mkHomToSingle G fun i hi => by
    rw [(hK i (c.not_rel_of_eq · hi) (fun e => h' (e ▸ hi))).eq_of_src (K.d i i₀) 0, zero_comp]
  inv := mkHomFromSingle F fun k hk => by rw [← c.next_eq h hk, h₁]
  homotopyHomInvId := (homotopyOfTwoDegrees K h (c.not_rel_of_eq · h) hK H _ _
    (by simp [← h₄, add_comm])
    (by
      rw [h₃, comp_f, (isZero_single_obj_X c i₀ Y i₁ (fun e => c.not_rel_of_eq e.symm h)).eq_of_tgt
        ((mkHomToSingle G _).f i₁) 0, zero_comp, add_zero, id_f])).symm
  homotopyInvHomId := Homotopy.ofEq <| from_single_hom_ext <| by
    rw [comp_f, mkHomFromSingle_f, mkHomToSingle_f, Category.assoc, reassoc_of% h₂, id_f,
      Iso.hom_inv_id]

/-- A complex whose terms vanish outside two degrees `i₀`, `i₁` joined by the differential, and
whose differential `d` has a retraction `H` (`d ≫ H = 𝟙`), is homotopy equivalent to the
complement `Y` of the image of `d`, placed in the degree `i₁`: here `F : Y ⟶ K.X i₁` and
`G : K.X i₁ ⟶ Y` satisfy `d ≫ G = 0`, `F ≫ G = 𝟙` and `G ≫ F + H ≫ d = 𝟙`. -/
noncomputable def homotopyEquivSingleOfSplitSnd (h : c.Rel i₀ i₁) (h' : ¬c.Rel i₁ i₀)
    (hK : ∀ k, k ≠ i₀ → k ≠ i₁ → IsZero (K.X k)) {Y : 𝒟} (F : Y ⟶ K.X i₁) (G : K.X i₁ ⟶ Y)
    (H : K.X i₁ ⟶ K.X i₀) (h₁ : K.d i₀ i₁ ≫ G = 0) (h₂ : F ≫ G = 𝟙 Y)
    (h₃ : K.d i₀ i₁ ≫ H = 𝟙 (K.X i₀)) (h₄ : G ≫ F + H ≫ K.d i₀ i₁ = 𝟙 (K.X i₁)) :
    HomotopyEquiv K ((single 𝒟 c i₁).obj Y) where
  hom := mkHomToSingle G fun i hi => by rw [c.prev_eq hi h, h₁]
  inv := mkHomFromSingle F fun k hk => by
    rw [(hK k (fun e => h' (e ▸ hk)) (fun e => c.not_rel_of_eq e.symm hk)).eq_of_tgt
      (K.d i₁ k) 0, comp_zero]
  homotopyHomInvId := (homotopyOfTwoDegrees K h (c.not_rel_of_eq · h) hK H _ _
    (by
      rw [h₃, comp_f, (isZero_single_obj_X c i₁ Y i₀ (c.not_rel_of_eq · h)).eq_of_tgt
        ((mkHomToSingle G _).f i₀) 0, zero_comp, add_zero, id_f])
    (by simp [← h₄, add_comm])).symm
  homotopyInvHomId := Homotopy.ofEq <| from_single_hom_ext <| by
    rw [comp_f, mkHomFromSingle_f, mkHomToSingle_f, Category.assoc, reassoc_of% h₂, id_f,
      Iso.hom_inv_id]

end HomologicalComplex

namespace MatrixFactorization

open HomologicalComplex

variable {ι κ : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}

/-- A complex `A ⟶ B` of two graded factorizations whose second term splits off up to homotopy
is equivalent to the complement `Y` of the image of the section `H`, placed in the degree of
`A`. -/
theorem ComplexEquiv.double_of_split_fst
    (Φ : GradedFactorization ι n w ⥤ GradedFactorization κ n w') [Φ.Additive]
    {A B : GradedFactorization ι n w} (φ : A ⟶ B) {i₀ i₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel i₀ i₁) {Y : GradedFactorization κ n w'}
    (F : Y ⟶ Φ.obj A) (G : Φ.obj A ⟶ Y) (H : Φ.obj B ⟶ Φ.obj A)
    (h₁ : GradedFactorization.Homotopic (F ≫ Φ.map φ) 0)
    (h₂ : GradedFactorization.Homotopic (F ≫ G) (𝟙 Y))
    (h₃ : GradedFactorization.Homotopic (H ≫ Φ.map φ) (𝟙 (Φ.obj B)))
    (h₄ : GradedFactorization.Homotopic (G ≫ F + Φ.map φ ≫ H) (𝟙 (Φ.obj A))) :
    ComplexEquiv
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (HomologicalComplex.double φ h))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) i₀).obj Y) := by
  have hne : i₀ ≠ i₁ := ((ComplexShape.up ℤ).not_rel_of_eq · h)
  have h' : ¬(ComplexShape.up ℤ).Rel i₁ i₀ := by
    simp only [ComplexShape.up_Rel] at h ⊢
    omega
  let T := toHmfAll κ n w'
  let e₀ := doubleXIso₀ φ h
  let e₁ := doubleXIso₁ φ h hne
  have hd : (double φ h).d i₀ i₁ = e₀.hom ≫ φ ≫ e₁.inv := double_d φ h hne
  have q₁ : T.map (F ≫ Φ.map e₀.inv) ≫ T.map (Φ.map ((double φ h).d i₀ i₁)) = 0 := by
    rw [hd, ← T.map_comp, ← T.map_zero, toHmfAll_map_eq_iff]
    have e : (F ≫ Φ.map e₀.inv) ≫ Φ.map (e₀.hom ≫ φ ≫ e₁.inv) =
        (F ≫ Φ.map φ) ≫ Φ.map e₁.inv := by simp
    rw [e, ← zero_comp (f := Φ.map e₁.inv)]
    exact h₁.comp_right (Φ.map e₁.inv)
  have q₂ : T.map (F ≫ Φ.map e₀.inv) ≫ T.map (Φ.map e₀.hom ≫ G) = 𝟙 (T.obj Y) := by
    rw [← T.map_comp, ← T.map_id, toHmfAll_map_eq_iff]
    have e : (F ≫ Φ.map e₀.inv) ≫ Φ.map e₀.hom ≫ G = F ≫ G := by simp
    rw [e]
    exact h₂
  have q₃ : T.map (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) ≫ T.map (Φ.map ((double φ h).d i₀ i₁)) =
      𝟙 (T.obj (Φ.obj ((double φ h).X i₁))) := by
    rw [hd, ← T.map_comp, ← T.map_id, toHmfAll_map_eq_iff]
    have e : (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) ≫ Φ.map (e₀.hom ≫ φ ≫ e₁.inv) =
        Φ.map e₁.hom ≫ (H ≫ Φ.map φ) ≫ Φ.map e₁.inv := by simp
    have e' : 𝟙 (Φ.obj ((double φ h).X i₁)) = Φ.map e₁.hom ≫ 𝟙 (Φ.obj B) ≫ Φ.map e₁.inv := by
      simp
    rw [e, e']
    exact (h₃.comp_right (Φ.map e₁.inv)).comp_left (Φ.map e₁.hom)
  have q₄ : T.map (Φ.map e₀.hom ≫ G) ≫ T.map (F ≫ Φ.map e₀.inv) +
      T.map (Φ.map ((double φ h).d i₀ i₁)) ≫ T.map (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) =
      𝟙 (T.obj (Φ.obj ((double φ h).X i₀))) := by
    rw [hd, ← T.map_comp, ← T.map_comp, ← T.map_add, ← T.map_id, toHmfAll_map_eq_iff]
    have e : (Φ.map e₀.hom ≫ G) ≫ F ≫ Φ.map e₀.inv +
        Φ.map (e₀.hom ≫ φ ≫ e₁.inv) ≫ Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv =
        Φ.map e₀.hom ≫ (G ≫ F + Φ.map φ ≫ H) ≫ Φ.map e₀.inv := by simp
    have e' : 𝟙 (Φ.obj ((double φ h).X i₀)) = Φ.map e₀.hom ≫ 𝟙 (Φ.obj A) ≫ Φ.map e₀.inv := by
      simp
    rw [e, e']
    exact (h₄.comp_right (Φ.map e₀.inv)).comp_left (Φ.map e₀.hom)
  exact complexEquiv_iff_nonempty_homotopyEquiv.mpr
    ⟨(homotopyEquivSingleOfSplitFst _ h h'
      (fun k hk₀ hk₁ => T.map_isZero (Φ.map_isZero (isZero_double_X φ h k hk₀ hk₁)))
      _ _ _ q₁ q₂ q₃ q₄).trans
      (HomotopyEquiv.ofIso ((singleMapHomologicalComplex T (ComplexShape.up ℤ) i₀).app Y).symm)⟩

/-- A complex `A ⟶ B` of two graded factorizations whose first term splits off up to homotopy
is equivalent to the complement `Y` of the image of `A`, placed in the degree of `B`. -/
theorem ComplexEquiv.double_of_split_snd
    (Φ : GradedFactorization ι n w ⥤ GradedFactorization κ n w') [Φ.Additive]
    {A B : GradedFactorization ι n w} (φ : A ⟶ B) {i₀ i₁ : ℤ}
    (h : (ComplexShape.up ℤ).Rel i₀ i₁) {Y : GradedFactorization κ n w'}
    (F : Y ⟶ Φ.obj B) (G : Φ.obj B ⟶ Y) (H : Φ.obj B ⟶ Φ.obj A)
    (h₁ : GradedFactorization.Homotopic (Φ.map φ ≫ G) 0)
    (h₂ : GradedFactorization.Homotopic (F ≫ G) (𝟙 Y))
    (h₃ : GradedFactorization.Homotopic (Φ.map φ ≫ H) (𝟙 (Φ.obj A)))
    (h₄ : GradedFactorization.Homotopic (G ≫ F + H ≫ Φ.map φ) (𝟙 (Φ.obj B))) :
    ComplexEquiv
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (HomologicalComplex.double φ h))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) i₁).obj Y) := by
  have hne : i₀ ≠ i₁ := ((ComplexShape.up ℤ).not_rel_of_eq · h)
  have h' : ¬(ComplexShape.up ℤ).Rel i₁ i₀ := by
    simp only [ComplexShape.up_Rel] at h ⊢
    omega
  let T := toHmfAll κ n w'
  let e₀ := doubleXIso₀ φ h
  let e₁ := doubleXIso₁ φ h hne
  have hd : (double φ h).d i₀ i₁ = e₀.hom ≫ φ ≫ e₁.inv := double_d φ h hne
  have q₁ : T.map (Φ.map ((double φ h).d i₀ i₁)) ≫ T.map (Φ.map e₁.hom ≫ G) = 0 := by
    rw [hd, ← T.map_comp, ← T.map_zero, toHmfAll_map_eq_iff]
    have e : Φ.map (e₀.hom ≫ φ ≫ e₁.inv) ≫ Φ.map e₁.hom ≫ G =
        Φ.map e₀.hom ≫ Φ.map φ ≫ G := by simp
    rw [e, ← comp_zero (f := Φ.map e₀.hom)]
    exact h₁.comp_left (Φ.map e₀.hom)
  have q₂ : T.map (F ≫ Φ.map e₁.inv) ≫ T.map (Φ.map e₁.hom ≫ G) = 𝟙 (T.obj Y) := by
    rw [← T.map_comp, ← T.map_id, toHmfAll_map_eq_iff]
    have e : (F ≫ Φ.map e₁.inv) ≫ Φ.map e₁.hom ≫ G = F ≫ G := by simp
    rw [e]
    exact h₂
  have q₃ : T.map (Φ.map ((double φ h).d i₀ i₁)) ≫ T.map (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) =
      𝟙 (T.obj (Φ.obj ((double φ h).X i₀))) := by
    rw [hd, ← T.map_comp, ← T.map_id, toHmfAll_map_eq_iff]
    have e : Φ.map (e₀.hom ≫ φ ≫ e₁.inv) ≫ Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv =
        Φ.map e₀.hom ≫ (Φ.map φ ≫ H) ≫ Φ.map e₀.inv := by simp
    have e' : 𝟙 (Φ.obj ((double φ h).X i₀)) = Φ.map e₀.hom ≫ 𝟙 (Φ.obj A) ≫ Φ.map e₀.inv := by
      simp
    rw [e, e']
    exact (h₃.comp_right (Φ.map e₀.inv)).comp_left (Φ.map e₀.hom)
  have q₄ : T.map (Φ.map e₁.hom ≫ G) ≫ T.map (F ≫ Φ.map e₁.inv) +
      T.map (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) ≫ T.map (Φ.map ((double φ h).d i₀ i₁)) =
      𝟙 (T.obj (Φ.obj ((double φ h).X i₁))) := by
    rw [hd, ← T.map_comp, ← T.map_comp, ← T.map_add, ← T.map_id, toHmfAll_map_eq_iff]
    have e : (Φ.map e₁.hom ≫ G) ≫ F ≫ Φ.map e₁.inv +
        (Φ.map e₁.hom ≫ H ≫ Φ.map e₀.inv) ≫ Φ.map (e₀.hom ≫ φ ≫ e₁.inv) =
        Φ.map e₁.hom ≫ (G ≫ F + H ≫ Φ.map φ) ≫ Φ.map e₁.inv := by simp
    have e' : 𝟙 (Φ.obj ((double φ h).X i₁)) = Φ.map e₁.hom ≫ 𝟙 (Φ.obj B) ≫ Φ.map e₁.inv := by
      simp
    rw [e, e']
    exact (h₄.comp_right (Φ.map e₁.inv)).comp_left (Φ.map e₁.hom)
  exact complexEquiv_iff_nonempty_homotopyEquiv.mpr
    ⟨(homotopyEquivSingleOfSplitSnd _ h h'
      (fun k hk₀ hk₁ => T.map_isZero (Φ.map_isZero (isZero_double_X φ h k hk₀ hk₁)))
      _ _ _ q₁ q₂ q₃ q₄).trans
      (HomotopyEquiv.ofIso ((singleMapHomologicalComplex T (ComplexShape.up ℤ) i₁).app Y).symm)⟩

end MatrixFactorization
