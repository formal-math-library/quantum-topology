import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Gluing an object over two opens in triangulated categories

Let `Φ : 𝒳 ⥤ 𝒟` be a triangulated functor, and let `R` and `R'` be two restrictions of `𝒟` that
detect isomorphisms together.  An object of `𝒟` that is over the first restriction the value of an
object `E`, and over the second that of `E'`, is the value of an object of `𝒳` as soon as the two
have a common restriction `D`: the fibre of `E ⊞ E' ⟶ D`.
-/

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

section Summand

variable {𝒰 : Type*} [Category* 𝒰] [HasZeroObject 𝒰] [Preadditive 𝒰] [HasShift 𝒰 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive] [Pretriangulated 𝒰] {X Y Z : 𝒰} {f : X ⟶ Y} {g : Y ⟶ Z}
  {δ : Z ⟶ X⟦(1 : ℤ)⟧}

/-- In a distinguished triangle the first map is a weak kernel of the second. -/
private theorem exists_lift (hT : Triangle.mk f g δ ∈ distTriang 𝒰) {A : 𝒰} {u : A ⟶ Y}
    (hu : u ≫ g = 0) : ∃ l : A ⟶ X, u = l ≫ f :=
  Triangle.coyoneda_exact₂ _ hT u hu

/-- If the second map of a distinguished triangle is an isomorphism on one summand of the middle
object, then the first map is an isomorphism onto the other summand. -/
private theorem isIso_of_summand (hT : Triangle.mk f g δ ∈ distTriang 𝒰) {A B : 𝒰} {i : A ⟶ Y}
    {j : B ⟶ Y} {p : Y ⟶ A} {q : Y ⟶ B} (hip : i ≫ p = 𝟙 A) (hjp : j ≫ p = 0)
    (hsum : p ≫ i + q ≫ j = 𝟙 Y) (hj : IsIso (j ≫ g)) : IsIso (f ≫ p) := by
  have hepi : Epi g := (SplitEpi.mk (inv (j ≫ g) ≫ j) (by simp)).epi
  have hmono : Mono f :=
    (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).1 ((Triangle.mor₃_eq_zero_iff_epi₂ _ hT).2 hepi)
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨l, hl⟩ := exists_lift hT (u := i - i ≫ g ≫ inv (j ≫ g) ≫ j) (by simp)
  have key : f ≫ p ≫ i ≫ g = -(f ≫ q) ≫ j ≫ g := by
    have := congr(f ≫ $hsum ≫ g)
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      hfg] at this
    simpa using eq_neg_of_add_eq_zero_left this
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono f, Category.assoc, Category.assoc, ← hl, Preadditive.comp_sub,
      Preadditive.comp_sub, reassoc_of% key]
    simpa using congr(f ≫ $hsum)
  · rw [← Category.assoc, ← hl]
    simp [hip, hjp]

end Summand

/-- Let `c` be the fibre of the difference `E ⊞ E' ⟶ D` of two maps.  A triangulated functor that
makes one of the two maps an isomorphism makes also the map from `c` to the other summand one. -/
theorem isIso_of_distinguished_square {𝒳 𝒰 : Type*} [Category* 𝒳] [Category* 𝒰]
    [HasZeroObject 𝒳] [HasZeroObject 𝒰] [Preadditive 𝒳] [Preadditive 𝒰] [HasShift 𝒳 ℤ]
    [HasShift 𝒰 ℤ] [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive]
    [Pretriangulated 𝒳] [Pretriangulated 𝒰] (R : 𝒳 ⥤ 𝒰) [R.CommShift ℤ] [R.IsTriangulated]
    {c E E' D : 𝒳} {e : c ⟶ E} {e' : c ⟶ E'} {d : E ⟶ D} {d' : E' ⟶ D} {δ : D ⟶ c⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift e e') (biprod.desc d (-d')) δ ∈ distTriang 𝒳) :
    (IsIso (R.map d') → IsIso (R.map e)) ∧ (IsIso (R.map d) → IsIso (R.map e')) := by
  have hT : Triangle.mk (R.map (biprod.lift e e')) (R.map (biprod.desc d (-d'))) _ ∈ distTriang 𝒰 :=
    R.map_distinguished _ h
  have hsum : R.map (biprod.fst : E ⊞ E' ⟶ E) ≫ R.map biprod.inl +
      R.map (biprod.snd : E ⊞ E' ⟶ E') ≫ R.map biprod.inr = 𝟙 (R.obj (E ⊞ E')) := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_add, biprod.total, R.map_id]
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have := isIso_of_summand hT (i := R.map biprod.inl) (j := R.map biprod.inr)
      (by simp [← R.map_comp]) (by simp [← R.map_comp]) hsum (by
        rw [← R.map_comp, biprod.inr_desc, R.map_neg]
        exact ⟨-inv (R.map d'), by simp, by simp⟩)
    rwa [← R.map_comp, biprod.lift_fst] at this
  · have := isIso_of_summand hT (i := R.map biprod.inr) (j := R.map biprod.inl)
      (by simp [← R.map_comp]) (by simp [← R.map_comp]) ((add_comm _ _).trans hsum) (by
        rwa [← R.map_comp, biprod.inl_desc])
    rwa [← R.map_comp, biprod.lift_snd] at this

/-- **Gluing an object over two opens.**  Let the restrictions `R` and `R'` detect isomorphisms
together.  If `M` is over the first the value of `E` and over the second the value of `E'`, and both
restrict to `D`, then `M` is the value of the fibre of `E ⊞ E' ⟶ D`. -/
theorem exists_iso_of_locally {𝒳 𝒟 𝒰 𝒰' : Type*} [Category* 𝒳] [Category* 𝒟] [Category* 𝒰]
    [Category* 𝒰'] [HasZeroObject 𝒳] [HasZeroObject 𝒟] [HasZeroObject 𝒰] [HasZeroObject 𝒰']
    [Preadditive 𝒳] [Preadditive 𝒟] [Preadditive 𝒰] [Preadditive 𝒰'] [HasShift 𝒳 ℤ] [HasShift 𝒟 ℤ]
    [HasShift 𝒰 ℤ] [HasShift 𝒰' ℤ] [∀ n : ℤ, (shiftFunctor 𝒳 n).Additive]
    [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive]
    [∀ n : ℤ, (shiftFunctor 𝒰' n).Additive] [Pretriangulated 𝒳] [Pretriangulated 𝒟]
    [Pretriangulated 𝒰] [Pretriangulated 𝒰'] (Φ : 𝒳 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (R : 𝒟 ⥤ 𝒰) [R.CommShift ℤ] [R.IsTriangulated] (R' : 𝒟 ⥤ 𝒰') [R'.CommShift ℤ]
    [R'.IsTriangulated]
    (hR : ∀ {K L : 𝒟} (f : K ⟶ L), IsIso (R.map f) → IsIso (R'.map f) → IsIso f) {M : 𝒟}
    {E E' D : 𝒳} {a : M ⟶ Φ.obj E} {a' : M ⟶ Φ.obj E'} {d : E ⟶ D} {d' : E' ⟶ D}
    (h : a ≫ Φ.map d = a' ≫ Φ.map d') (ha : IsIso (R.map a)) (hd' : IsIso (R.map (Φ.map d')))
    (ha' : IsIso (R'.map a')) (hd : IsIso (R'.map (Φ.map d))) :
    ∃ (c : 𝒳) (e : c ⟶ E) (e' : c ⟶ E') (δ : D ⟶ c⟦(1 : ℤ)⟧), Nonempty (M ≅ Φ.obj c) ∧
      Triangle.mk (biprod.lift e e') (biprod.desc d (-d')) δ ∈ distTriang 𝒳 := by
  obtain ⟨c, f, δ, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc d (-d'))
  obtain ⟨e, e', rfl⟩ : ∃ e e', f = biprod.lift e e' :=
    ⟨f ≫ biprod.fst, f ≫ biprod.snd, by ext <;> simp⟩
  refine ⟨c, e, e', δ, ?_, hT⟩
  have hΦ : Triangle.mk (Φ.map (biprod.lift e e')) (Φ.map (biprod.desc d (-d'))) _ ∈ distTriang 𝒟 :=
    Φ.map_distinguished _ hT
  obtain ⟨g, hg⟩ := exists_lift hΦ (u := a ≫ Φ.map biprod.inl + a' ≫ Φ.map biprod.inr) (by
    simp [← Φ.map_comp, h])
  have he : g ≫ Φ.map e = a := by
    have := congr($hg ≫ Φ.map biprod.fst)
    simpa [← Φ.map_comp] using this.symm
  have he' : g ≫ Φ.map e' = a' := by
    have := congr($hg ≫ Φ.map biprod.snd)
    simpa [← Φ.map_comp] using this.symm
  have h₁ : IsIso (R.map (Φ.map e)) := (isIso_of_distinguished_square (Φ ⋙ R) hT).1 hd'
  have h₂ : IsIso (R'.map (Φ.map e')) := (isIso_of_distinguished_square (Φ ⋙ R') hT).2 hd
  have hg₁ : IsIso (R.map g ≫ R.map (Φ.map e)) := by rwa [← R.map_comp, he]
  have hg₂ : IsIso (R'.map g ≫ R'.map (Φ.map e')) := by rwa [← R'.map_comp, he']
  have := hR g (IsIso.of_isIso_comp_right _ (R.map (Φ.map e)))
    (IsIso.of_isIso_comp_right _ (R'.map (Φ.map e')))
  exact ⟨asIso g⟩

end SatakeTheory
