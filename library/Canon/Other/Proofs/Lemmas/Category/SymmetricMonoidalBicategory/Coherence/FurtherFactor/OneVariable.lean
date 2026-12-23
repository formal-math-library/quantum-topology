import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeChart
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# The associator and the pentagonator in one variable

Tensoring with an identity on the right respects squares, and the squares of the associator at a
1-morphism in its first variable respect 2-cells and composites. The naturality of the pentagonator
is rewritten at a 1-morphism in its first and in its second variable.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory HomFunctor

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' a'' b b' b'' : M}

section
variable {u : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'}
  {g : b ⟶ b'} {f' : a' ⟶ a''} {g' : b' ⟶ b''}

/-- A square tensored with an identity is its image under tensoring on the right. -/
theorem tensor_id_eq_map (s : BicatSquare u v f g) (e : M) :
    BicatSquare.tensor s (BicatSquare.id (𝟙 e)) =
      BicatSquare.mapPseudofunctor (SymmetricMonoidalHomomorphism.rightTensoring e) s := by
  ext
  rw [BicatSquare.mapPseudofunctor_hom]
  change (tensorComp f (𝟙 e) v (𝟙 e)).hom ≫
      tensorHom₂ s.hom ((ρ_ (𝟙 e)).hom ≫ (λ_ (𝟙 e)).inv) ≫ (tensorComp u (𝟙 e) g (𝟙 e)).inv =
    ((tensorComp f (𝟙 e) v (𝟙 e)).hom ≫ tensorHom₂ (𝟙 _) (λ_ (𝟙 e)).hom) ≫
      tensorHom₂ s.hom (𝟙 _) ≫
      (tensorHom₂ (𝟙 _) (λ_ (𝟙 e)).inv ≫ (tensorComp u (𝟙 e) g (𝟙 e)).inv)
  simp only [Category.assoc, unitors_equal]
  erw [← reassoc_of% (tensorHom₂_comp (B := M)), ← reassoc_of% (tensorHom₂_comp (B := M))]
  simp

/-- A composite of squares tensored with an identity. -/
theorem tensor_id_comp (s : BicatSquare u v f g) (t : BicatSquare v w f' g') (e : M) :
    BicatSquare.tensor (BicatSquare.comp s t) (BicatSquare.id (𝟙 e)) =
      BicatSquare.changeSides (compTensorRight f f' e) (compTensorRight g g' e)
        (BicatSquare.comp (BicatSquare.tensor s (BicatSquare.id (𝟙 e)))
          (BicatSquare.tensor t (BicatSquare.id (𝟙 e)))) := by
  simp only [tensor_id_eq_map]
  exact BicatSquare.mapPseudofunctor_comp _ s t

/-- A square with changed sides tensored with an identity. -/
theorem tensor_id_changeSides {f₁ : a ⟶ a'} {g₁ : b ⟶ b'} (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) (e : M) :
    BicatSquare.tensor (BicatSquare.changeSides p q s) (BicatSquare.id (𝟙 e)) =
      BicatSquare.changeSides (tensorIso p (Iso.refl _)) (tensorIso q (Iso.refl _))
        (BicatSquare.tensor s (BicatSquare.id (𝟙 e))) := by
  rw [← BicatSquare.tensor_changeSides, BicatSquare.changeSides_refl]

/-- The square on inverses, tensored with an identity, is the square on the tensored inverses. -/
theorem tensor_id_invert {f₀ : a' ⟶ a} {g₀ : b' ⟶ b} (s : BicatSquare u v f g)
    (i : WeakInverse f f₀) (j : WeakInverse g g₀) (e : M) :
    BicatSquare.tensor (BicatSquare.invert s i j) (BicatSquare.id (𝟙 e)) =
      BicatSquare.invert (BicatSquare.tensor s (BicatSquare.id (𝟙 e))) (i.tensorRight e)
        (j.tensorRight e) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring (M := M) e
  simp only [tensor_id_eq_map]
  ext
  rw [BicatSquare.mapPseudofunctor_hom]
  simp only [WeakInverse.tensorRight, ← rightTensoring_mapId]
  change (F.mapComp f₀ u).inv ≫ F.map₂ (BicatSquare.invert s i j).hom ≫ (F.mapComp v g₀).hom =
    (BicatSquare.invert (BicatSquare.mapPseudofunctor F s)
      ⟨(F.mapId a).symm ≪≫ F.map₂Iso i.unit ≪≫ F.mapComp f f₀,
        (F.mapComp f₀ f).symm ≪≫ F.map₂Iso i.counit ≪≫ F.mapId a'⟩
      ⟨(F.mapId b).symm ≪≫ F.map₂Iso j.unit ≪≫ F.mapComp g g₀,
        (F.mapComp g₀ g).symm ≪≫ F.map₂Iso j.counit ≪≫ F.mapId b'⟩).hom
  simp [BicatSquare.invert, BicatSquare.map₂_rightUnitor_inv, BicatSquare.map₂_associator_inv]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapComp f₀ u).inv ⊗≫ (F.map (f₀ ≫ u) ◁ (F.mapId b).inv ≫
          (F.mapComp f₀ u).hom ▷ F.map (𝟙 b)) ⊗≫
          F.map f₀ ◁ F.map u ◁ F.map₂ j.unit.hom ⊗≫
          F.map f₀ ◁ F.map u ◁ (F.mapComp g g₀).hom ⊗≫
          F.map f₀ ◁ (F.mapComp u g).inv ▷ F.map g₀ ⊗≫
          F.map f₀ ◁ F.map₂ s.inv ▷ F.map g₀ ⊗≫
          F.map f₀ ◁ (F.mapComp f v).hom ▷ F.map g₀ ⊗≫
          (F.mapComp f₀ f).inv ▷ F.map v ▷ F.map g₀ ⊗≫
          F.map₂ i.counit.hom ▷ F.map v ▷ F.map g₀ ⊗≫
          (F.map (𝟙 a') ◁ (F.mapComp v g₀).inv ≫ (F.mapId a').hom ▷ F.map (v ≫ g₀)) ⊗≫
          (F.mapComp v g₀).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((F.mapComp f₀ u).inv ≫ (F.mapComp f₀ u).hom) ▷ 𝟙 _ ⊗≫
          F.map f₀ ◁ F.map u ◁ (F.mapId b).inv ⊗≫
          F.map f₀ ◁ F.map u ◁ F.map₂ j.unit.hom ⊗≫
          F.map f₀ ◁ F.map u ◁ (F.mapComp g g₀).hom ⊗≫
          F.map f₀ ◁ (F.mapComp u g).inv ▷ F.map g₀ ⊗≫
          F.map f₀ ◁ F.map₂ s.inv ▷ F.map g₀ ⊗≫
          F.map f₀ ◁ (F.mapComp f v).hom ▷ F.map g₀ ⊗≫
          (F.mapComp f₀ f).inv ▷ F.map v ▷ F.map g₀ ⊗≫
          F.map₂ i.counit.hom ▷ F.map v ▷ F.map g₀ ⊗≫
          (F.mapId a').hom ▷ (F.map v ≫ F.map g₀) ⊗≫
          ((F.mapComp v g₀).inv ≫ (F.mapComp v g₀).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory

end

/-- The associator square in the first variable as a change of sides. -/
theorem associatorNatFirst_eq {a b : M} (l : a ⟶ b) (c d : M) :
    (associatorNatFirst l c d : BicatSquare (associator a c d).hom (associator b c d).hom _ _) =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl l) (tensorId c d))
        (associatorNat l (𝟙 c) (𝟙 d)) := by
  ext; simp

/-- The associator square in the first variable is natural in 2-cells. -/
theorem associatorNatFirst_natural {a b : M} {l l₁ : a ⟶ b} (η : l ⟶ l₁) (c d : M) :
    BicatSquare.IsNatural (u := (associator a c d).hom) (v := (associator b c d).hom)
      (associatorNatFirst l c d) (associatorNatFirst l₁ c d)
      (tensorHom₂ (tensorHom₂ η (𝟙 _)) (𝟙 _)) (tensorHom₂ η (𝟙 _)) := by
  rw [associatorNatFirst_eq, associatorNatFirst_eq]
  refine BicatSquare.IsNatural.changeSides
    (isTransformation.associatorNat_natural η (𝟙 (𝟙 c)) (𝟙 (𝟙 d))) (by simp) ?_
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  erw [← tensorHom₂_comp, ← tensorHom₂_comp]
  simp [tensorHom₂_id]

/-- The associator square in the first variable respects composites. -/
theorem associatorNatFirst_comp {a b p : M} (l : a ⟶ b) (m : b ⟶ p) (c d : M) :
    BicatSquare.IsNatural (u := (associator a c d).hom) (v := (associator p c d).hom)
      (BicatSquare.comp (u := (associator a c d).hom) (v := (associator b c d).hom)
        (w := (associator p c d).hom) (associatorNatFirst l c d) (associatorNatFirst m c d))
      (associatorNatFirst (l ≫ m) c d)
      ((compTensorRight (tensorHom l (𝟙 c)) (tensorHom m (𝟙 c)) d).hom ≫
        tensorHom₂ (compTensorRight l m c).hom (𝟙 _))
      (compTensorRight l m (tensorObj c d)).hom := by
  rw [associatorNatFirst_eq l, associatorNatFirst_eq m, associatorNatFirst_eq (l ≫ m),
    BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  have h₁ := BicatSquare.isNatural_changeSides
    ((associatorNat l (𝟙 c) (𝟙 d)).comp (associatorNat m (𝟙 c) (𝟙 d)))
    (tensorComp (tensorHom l (𝟙 c)) (𝟙 d) (tensorHom m (𝟙 c)) (𝟙 d) ≪≫
      tensorIso (tensorComp l (𝟙 c) m (𝟙 c)) (Iso.refl _))
    (tensorComp l (tensorHom (𝟙 c) (𝟙 d)) m (tensorHom (𝟙 c) (𝟙 d)) ≪≫
      tensorIso (Iso.refl _) (tensorComp (𝟙 c) (𝟙 d) (𝟙 c) (𝟙 d)))
  rw [← isTransformation.associatorNat_comp'] at h₁
  have h₂ : BicatSquare.IsNatural _ _ _ _ :=
    isTransformation.associatorNat_natural (𝟙 (l ≫ m)) (λ_ (𝟙 c)).hom (λ_ (𝟙 d)).hom
  refine BicatSquare.IsNatural.changeSides (h₁.trans h₂) ?_ ?_
  · simp
    erw [← tensorHom₂_comp, ← tensorHom₂_comp]
    simp
  · simp
    rw [whisker_exchange_assoc]
    erw [reassoc_of% (tensorComp_natural (𝟙 l) (tensorId c d).hom (𝟙 m) (tensorId c d).hom),
      ← tensorHom₂_comp, ← tensorHom₂_comp, ← tensorHom₂_comp]
    congr 2
    · simp
    · simp
      have h := tensor.map₂_right_unitor (Prod.mkHom (𝟙 c) (𝟙 d) : (c, d) ⟶ (c, d))
      change tensorHom₂ (ρ_ (𝟙 c)).hom (ρ_ (𝟙 d)).hom = _ at h
      rw [h]
      simp
      rw [← cancel_mono (tensorId c d).hom]
      simp only [Category.assoc]
      rw [← leftUnitor_naturality, ← rightUnitor_naturality, ← whisker_exchange_assoc,
        unitors_equal]

/-- The pentagonator is natural in a 1-morphism in its first variable, with comparisons of
identities taken out. -/
theorem pentagonator_natural_first {p q : M} (β : p ⟶ q) (c d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (associator p c d).hom (𝟙 e))
          (v := tensorHom (associator q c d).hom (𝟙 e))
        (BicatSquare.tensor (u := (associator p c d).hom) (v := (associator q c d).hom)
          (associatorNatFirst β c d) (BicatSquare.id (𝟙 e)))
        (BicatSquare.paste (u := (associator p (tensorObj c d) e).hom)
            (v := (associator q (tensorObj c d) e).hom)
          (associatorNatFirst β (tensorObj c d) e) (interchange β (associator c d e).hom)))
      (BicatSquare.paste (u := (associator (tensorObj p c) d e).hom)
          (v := (associator (tensorObj q c) d e).hom)
        (associatorNatFirst (tensorHom β (𝟙 c)) d e) (associatorNatFirst β c (tensorObj d e)))
      (pentagonator p c d e) (pentagonator q c d e) := by
  let P := tensorIso (tensorId c d) (Iso.refl (𝟙 e)) ≪≫ tensorId (tensorObj c d) e
  let Q := tensorIso (Iso.refl (𝟙 c)) (tensorId d e) ≪≫ tensorId c (tensorObj d e)
  let A := tensorIso (Iso.refl β) Q
  let A₁ := tensorIso (Iso.refl β) (tensorIso (Iso.refl (𝟙 c)) (tensorId d e))
  let A₂ := tensorIso (Iso.refl β) (tensorId c (tensorObj d e))
  let B := tensorIso (Iso.refl (tensorHom β (𝟙 c))) (tensorId d e)
  let C₁ := tensorIso (tensorIso (Iso.refl β) (tensorId c d)) (Iso.refl (𝟙 e))
  let C₂ := tensorIso (Iso.refl β) P
  have hA : A = A₁ ≪≫ A₂ := by
    ext
    simp [A, A₁, A₂, Q]
    erw [← tensorHom₂_comp]
    simp
  have hC : C₂ = tensorIso (Iso.refl β) (tensorIso (tensorId c d) (Iso.refl (𝟙 e))) ≪≫
      tensorIso (Iso.refl β) (tensorId (tensorObj c d) e) := by
    ext
    simp [C₂, P]
    erw [← tensorHom₂_comp]
    simp
  have h := (isModification.pentagonator_natural β (𝟙 c) (𝟙 d) (𝟙 e)).changeSides (Iso.refl _) A
  have e₁ : BicatSquare.changeSides B A (associatorNat β (𝟙 c) (tensorHom (𝟙 d) (𝟙 e))) =
      (associatorNatFirst β c (tensorObj d e) :
        BicatSquare (associator p c (tensorObj d e)).hom (associator q c (tensorObj d e)).hom
          _ _) := by
    have h₀ : BicatSquare.IsNatural _ _ _ _ := isTransformation.associatorNat_natural
      (𝟙 β) (𝟙 (𝟙 c)) (tensorId d e).hom
    have h₁ : BicatSquare.changeSides B A₁ (associatorNat β (𝟙 c) (tensorHom (𝟙 d) (𝟙 e))) =
        associatorNat β (𝟙 c) (𝟙 (tensorObj d e)) :=
      BicatSquare.IsNatural.changeSides_eq (by simpa [B, A₁, tensorHom₂_id] using h₀)
    rw [associatorNatFirst_eq, ← h₁, BicatSquare.changeSides_changeSides, Iso.trans_refl, hA]
  have e₂ : BicatSquare.changeSides C₁ C₂ (associatorNat β (tensorHom (𝟙 c) (𝟙 d)) (𝟙 e)) =
      (associatorNatFirst β (tensorObj c d) e :
        BicatSquare (associator p (tensorObj c d) e).hom (associator q (tensorObj c d) e).hom
          _ _) := by
    have h₀ : BicatSquare.IsNatural _ _ _ _ := isTransformation.associatorNat_natural
      (𝟙 β) (tensorId c d).hom (𝟙 (𝟙 e))
    have h₁ : BicatSquare.changeSides C₁
        (tensorIso (Iso.refl β) (tensorIso (tensorId c d) (Iso.refl (𝟙 e))))
        (associatorNat β (tensorHom (𝟙 c) (𝟙 d)) (𝟙 e)) =
        associatorNat β (𝟙 (tensorObj c d)) (𝟙 e) :=
      BicatSquare.IsNatural.changeSides_eq (by simpa [C₁, tensorHom₂_id] using h₀)
    rw [associatorNatFirst_eq, ← h₁, BicatSquare.changeSides_changeSides, Iso.trans_refl, hC]
  have e₃ : BicatSquare.changeSides C₂ A (BicatSquare.tensor (BicatSquare.id β)
      (associatorNat (𝟙 c) (𝟙 d) (𝟙 e))) = interchange β (associator c d e).hom := by
    rw [← BicatSquare.changeSides_refl (BicatSquare.id β), ← BicatSquare.tensor_changeSides,
      isTransformation.associatorNat_id']
    simp only [P, Q, BicatSquare.changeSides_changeSides, Iso.symm_self_id,
      BicatSquare.changeSides_refl]
  have e₄ : BicatSquare.changeSides (Iso.refl _) C₁
      (BicatSquare.tensor (associatorNat β (𝟙 c) (𝟙 d)) (BicatSquare.id (𝟙 e))) =
      BicatSquare.tensor (u := (associator p c d).hom) (v := (associator q c d).hom)
        (associatorNatFirst β c d) (BicatSquare.id (𝟙 e)) := by
    rw [associatorNatFirst_eq, tensor_id_changeSides, tensorIso_refl]
  rw [← BicatSquare.paste_changeSides (Iso.refl _) B A, e₁, ← associatorNatFirst_eq,
    ← BicatSquare.paste_changeSides (Iso.refl _) C₁ A, e₄,
    ← BicatSquare.paste_changeSides C₁ C₂ A, e₂, e₃] at h
  exact h

/-- The pentagonator is natural in a 1-morphism in its second variable, with comparisons of
identities taken out. -/
theorem pentagonator_natural_second (a : M) {p q : M} (β : p ⟶ q) (d e : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (associator a p d).hom (𝟙 e))
          (v := tensorHom (associator a q d).hom (𝟙 e))
        (BicatSquare.tensor (u := (associator a p d).hom) (v := (associator a q d).hom)
          (associatorNatSecond a β d) (BicatSquare.id (𝟙 e)))
        (BicatSquare.paste (u := (associator a (tensorObj p d) e).hom)
            (v := (associator a (tensorObj q d) e).hom)
          (associatorNatSecond a (tensorHom β (𝟙 d)) e)
          (BicatSquare.tensor (u' := (associator p d e).hom) (v' := (associator q d e).hom)
            (BicatSquare.id (𝟙 a)) (associatorNatFirst β d e))))
      (BicatSquare.paste (u := (associator (tensorObj a p) d e).hom)
          (v := (associator (tensorObj a q) d e).hom)
        (associatorNatFirst (tensorHom (𝟙 a) β) d e) (associatorNatSecond a β (tensorObj d e)))
      (pentagonator a p d e) (pentagonator a q d e) := by
  let B := tensorIso (Iso.refl (tensorHom (𝟙 a) β)) (tensorId d e)
  let A := tensorIso (Iso.refl (𝟙 a)) (tensorIso (Iso.refl β) (tensorId d e))
  have h := (isModification.pentagonator_natural (𝟙 a) β (𝟙 d) (𝟙 e)).changeSides (Iso.refl _) A
  have e₁ : BicatSquare.changeSides B A (associatorNat (𝟙 a) β (tensorHom (𝟙 d) (𝟙 e))) =
      associatorNatSecond a β (tensorObj d e) :=
    BicatSquare.IsNatural.changeSides_eq (by
      have h₀ : BicatSquare.IsNatural _ _ _ _ := isTransformation.associatorNat_natural
        (𝟙 (𝟙 a)) (𝟙 β) (tensorId d e).hom
      simpa [B, A, tensorHom₂_id] using h₀)
  have e₂ : BicatSquare.changeSides (Iso.refl _) A (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (associatorNat β (𝟙 d) (𝟙 e))) = BicatSquare.tensor (u' := (associator p d e).hom)
        (v' := (associator q d e).hom) (BicatSquare.id (𝟙 a)) (associatorNatFirst β d e) := by
    rw [associatorNatFirst_eq,
      ← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)), BicatSquare.tensor_changeSides,
      tensorIso_refl, BicatSquare.changeSides_refl]
  rw [← BicatSquare.paste_changeSides (Iso.refl _) B A, e₁, ← associatorNatFirst_eq,
    ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) A, BicatSquare.changeSides_refl,
    ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) A, BicatSquare.changeSides_refl,
    e₂] at h
  exact h

end Canon.SymmetricMonoidalBicategoryData
