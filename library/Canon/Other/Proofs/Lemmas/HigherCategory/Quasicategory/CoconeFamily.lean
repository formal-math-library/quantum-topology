import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction

/-!
# Frames of families of cocones

A map into cocones is a map of cone points and a map of the cylinder with these ends. Relative to
a part of the parameters the data live on the frame: both ends and the cylinder over the part.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {K W W' X : SSet.{u}}

/-- The frame of families of cylinders on `W'` relative to `W`: both ends and the cylinder over
`W`. -/
noncomputable def frame (K : SSet.{u}) (i : W ⟶ W') : ((K ⊗ W') ⊗ Δ[1]).Subcomplex :=
  (Subcomplex.range (K ◁ i)).unionProd ∂Δ[1]

namespace frame

variable (K) (i : W ⟶ W')

/-- The start of the frame. -/
noncomputable def start : K ⊗ W' ⟶ (frame K i : SSet.{u}) :=
  Subcomplex.lift ι₀ (by
    rintro m - ⟨d, rfl⟩
    refine Or.inl ⟨trivial, fun hs ↦ ?_⟩
    obtain ⟨j, hj⟩ := hs 1
    exact (by decide : (0 : Fin 2) ≠ 1) hj)

/-- The end of the frame. -/
noncomputable def finish : K ⊗ W' ⟶ (frame K i : SSet.{u}) :=
  Subcomplex.lift ι₁ (by
    rintro m - ⟨d, rfl⟩
    refine Or.inl ⟨trivial, fun hs ↦ ?_⟩
    obtain ⟨j, hj⟩ := hs 0
    exact (by decide : (1 : Fin 2) ≠ 0) hj)

/-- The cylinder in the frame. -/
noncomputable def side : (K ⊗ W) ⊗ Δ[1] ⟶ (frame K i : SSet.{u}) :=
  Subcomplex.lift ((K ◁ i) ▷ _) (by
    rintro m - ⟨d, rfl⟩
    exact Or.inr ⟨⟨d.1, rfl⟩, trivial⟩)

theorem start_ι : start K i ≫ (frame K i).ι = ι₀ := rfl

theorem finish_ι : finish K i ≫ (frame K i).ι = ι₁ := rfl

theorem side_ι : side K i ≫ (frame K i).ι = (K ◁ i) ▷ _ := rfl

variable {K i}

theorem exists_app_eq {m : SimplexCategoryᵒᵖ} (z : (frame K i : SSet.{u}).obj m) :
    (∃ d, (start K i).app m d = z) ∨ (∃ d, (finish K i).app m d = z) ∨
      ∃ d, (side K i).app m d = z := by
  obtain ⟨⟨d, e⟩, h⟩ := z
  rcases h with ⟨-, he⟩ | ⟨⟨d', hd⟩, -⟩
  · rcases eq_or_eq_of_mem_boundary_one he with he | he
    · refine Or.inl ⟨d, Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))⟩
      ext k
      exact congrArg Fin.val (he k).symm
    · refine Or.inr (Or.inl ⟨d, Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))⟩)
      ext k
      exact congrArg Fin.val (he k).symm
  · exact Or.inr (Or.inr ⟨(d', e), Subtype.ext (Prod.ext hd rfl)⟩)

theorem hom_ext {t t' : (frame K i : SSet.{u}) ⟶ X} (h₀ : start K i ≫ t = start K i ≫ t')
    (h₁ : finish K i ≫ t = finish K i ≫ t') (h : side K i ≫ t = side K i ≫ t') : t = t' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rcases exists_app_eq z with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) d
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) d
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) d

variable [Mono i]

/-- Compatible ends and cylinder glue to a map on the frame. -/
theorem exists_desc (F : K ⟶ X) (a : W' ⟶ X) (k : (K ⊗ W) ⊗ Δ[1] ⟶ X)
    (k₀ : ι₀ ≫ k = fst _ _ ≫ F) (k₁ : ι₁ ≫ k = snd _ _ ≫ i ≫ a) :
    ∃ t : (frame K i : SSet.{u}) ⟶ X, start K i ≫ t = fst _ _ ≫ F ∧
      finish K i ≫ t = snd _ _ ≫ a ∧ side K i ≫ t = k := by
  have : Mono (K ◁ i) := by
    have : ∀ m, Mono ((K ◁ i).app m) := fun m ↦ by
      rw [CategoryTheory.mono_iff_injective]
      exact fun x y h ↦ Prod.ext (congrArg (fun z : (K ⊗ W').obj m ↦ z.1) h :)
        ((CategoryTheory.mono_iff_injective _).1 inferInstance
          (congrArg (fun z : (K ⊗ W').obj m ↦ z.2) h :))
    exact NatTrans.mono_of_mono_app _
  have : IsIso (Subfunctor.toRange (K ◁ i)) := by infer_instance
  let D := Subcomplex.range (K ◁ i)
  let e : K ⊗ W ⟶ (D : SSet.{u}) := Subfunctor.toRange (K ◁ i)
  have : IsIso e := ‹_›
  have he : inv e ≫ K ◁ i = D.ι := by
    rw [IsIso.inv_comp_eq]; exact (Subfunctor.toRange_ι (K ◁ i)).symm
  have hC := Subcomplex.unionProd.isPushout D (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have w : D.ι ▷ (∂Δ[1] : SSet.{u}) ≫ coconeEnds F a =
      (D : SSet.{u}) ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ inv e ▷ _ ≫ k := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, x, hx⟩ ↦ ?_
    have hz := (ConcreteCategory.congr_hom (NatTrans.congr_app he m) z).symm
    change (if stdSimplex.asOrderHom x 0 = 0 then F.app m (D.ι.app m z).1
        else a.app m (D.ι.app m z).2) = k.app m ((inv e).app m z, x)
    rw [hz]
    rcases eq_or_eq_of_mem_boundary_one hx with h | h
    · rw [if_pos (h 0), app_end_zero k _ h, k₀]; rfl
    · rw [if_neg (by rw [h 0]; exact one_ne_zero), app_end_one k _ h, k₁]; rfl
  refine ⟨hC.desc (coconeEnds F a) (inv e ▷ _ ≫ k) w, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    let x : ((K ⊗ W') ⊗ (∂Δ[1] : SSet.{u})).obj m :=
      (d, ⟨(ι₀.app m d).2, fun hs ↦ by
        obtain ⟨j, hj⟩ := hs 1
        exact (by decide : (0 : Fin 2) ≠ 1) hj⟩)
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) _ w) m) x).trans ?_
    exact (if_pos rfl : (if stdSimplex.asOrderHom x.2.1 0 = 0 then F.app m d.1
      else a.app m d.2) = F.app m d.1)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_
    let x : ((K ⊗ W') ⊗ (∂Δ[1] : SSet.{u})).obj m :=
      (d, ⟨(ι₁.app m d).2, fun hs ↦ by
        obtain ⟨j, hj⟩ := hs 0
        exact (by decide : (1 : Fin 2) ≠ 0) hj⟩)
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hC.inl_desc (coconeEnds F a) _ w) m) x).trans ?_
    exact (if_neg (by decide : (1 : Fin 2) ≠ 0) : (if stdSimplex.asOrderHom x.2.1 0 = 0 then
      F.app m d.1 else a.app m d.2) = a.app m d.2)
  · refine Eq.trans ?_ ((congrArg (e ▷ _ ≫ ·) (hC.inr_desc (coconeEnds F a) _ w)).trans ?_)
    · rfl
    · rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- Compatible homotopies on the ends and on the cylinder glue to one on the frame. -/
theorem exists_desc_cylinder (F : K ⊗ Δ[1] ⟶ X) (a : W' ⊗ Δ[1] ⟶ X)
    (k : ((K ⊗ W) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (k₀ : ι₀ ▷ _ ≫ k = fst _ _ ▷ _ ≫ F)
    (k₁ : ι₁ ▷ _ ≫ k = snd _ _ ▷ _ ≫ i ▷ _ ≫ a) :
    ∃ t : (frame K i : SSet.{u}) ⊗ Δ[1] ⟶ X, start K i ▷ _ ≫ t = fst _ _ ▷ _ ≫ F ∧
      finish K i ▷ _ ≫ t = snd _ _ ▷ _ ≫ a ∧ side K i ▷ _ ≫ t = k := by
  have key : ∀ {P Q : SSet.{u}} (g : P ⟶ Q) (s : Q ⊗ Δ[1] ⟶ X),
      curry ((β_ _ _).hom ≫ g ▷ _ ≫ s) = g ≫ curry ((β_ _ _).hom ≫ s) := fun g s ↦ by
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]
  obtain ⟨t, h₀, h₁, h⟩ := exists_desc (curry ((β_ _ _).hom ≫ F)) (curry ((β_ _ _).hom ≫ a))
    (curry ((β_ _ _).hom ≫ k)) (by rw [← key, k₀, key]) (by rw [← key, k₁, key, key])
  refine ⟨(β_ _ _).hom ≫ uncurry t, ?_, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, h₀, ← key,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, h₁, ← key,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, h,
      uncurry_curry, SymmetricCategory.symmetry_assoc]

end frame

end SSet
