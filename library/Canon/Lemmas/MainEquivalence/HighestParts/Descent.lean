import Canon.Lemmas.SatakeTheory.Unique.OneLabelTransport

/-!
# Descent of one-label functors along full monoidal functors

A monoidal functor to the objects over one label that depends on maps only through their images
under a full and essentially surjective braided monoidal functor `T` factors through `T`, with its
products.

## Main results

* `SatakeTheory.MainEquivalence.exists_descended`
-/

universe w v v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
  SatakeTheory.OneLabelFunctor Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 : Type u₁} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒞 : Type u₂} [Category.{v₂} 𝒞] [MonoidalCategory 𝒞] {𝒟 : Type u₃} [Category.{v₃} 𝒟]

section Maps

variable {T : 𝒞 ⥤ 𝒟} [T.Full] {G : OneLabelFunctor 𝒞 P}

variable (T G) in
/-- The value of a map between images. -/
def descendHom {X Y : 𝒞} (f : T.obj X ⟶ T.obj Y) : G.toFunctor.obj X ⟶ G.toFunctor.obj Y :=
  G.toFunctor.map (T.preimage f)

instance {X Y : 𝒞} (f : T.obj X ⟶ T.obj Y) : P.IsHomLift (𝟙 (steps 1)) (descendHom T G f) :=
  G.isHomLift_map _

variable (hG : ∀ ⦃V W : 𝒞⦄ (f g : V ⟶ W), T.map f = T.map g →
  G.toFunctor.map f = G.toFunctor.map g)

include hG

/-- The value of the image of a map. -/
theorem descendHom_map {X Y : 𝒞} (f : X ⟶ Y) : descendHom T G (T.map f) = G.toFunctor.map f :=
  hG _ _ (T.map_preimage _)

/-- Values are functorial in maps between images. -/
theorem descendHom_comp {X Y Z : 𝒞} (f : T.obj X ⟶ T.obj Y) (g : T.obj Y ⟶ T.obj Z) :
    descendHom T G (f ≫ g) = descendHom T G f ≫ descendHom T G g :=
  (hG _ _ (by simp)).trans (G.toFunctor.map_comp _ _)

/-- The value of an identity. -/
theorem descendHom_id (X : 𝒞) : descendHom T G (𝟙 (T.obj X)) = 𝟙 _ :=
  (hG _ _ (by simp)).trans (G.toFunctor.map_id X)

/-- The value of an isomorphism between images. -/
def descendIso {X Y : 𝒞} (f : T.obj X ≅ T.obj Y) : G.toFunctor.obj X ≅ G.toFunctor.obj Y where
  hom := descendHom T G f.hom
  inv := descendHom T G f.inv
  hom_inv_id := by rw [← descendHom_comp hG, Iso.hom_inv_id, descendHom_id hG]
  inv_hom_id := by rw [← descendHom_comp hG, Iso.inv_hom_id, descendHom_id hG]

/-- Convolution is natural for maps between images. -/
theorem mul_descendHom [MonoidalCategory 𝒟] [T.Monoidal] {X X' Y Y' : 𝒞} (f : T.obj X ⟶ T.obj X')
    (g : T.obj Y ⟶ T.obj Y') (h : G.pair X Y ⟶ G.pair X' Y') [P.IsHomLift (𝟙 (steps 2)) h]
    (h₁ : h ≫ G.fst X' Y' = G.fst X Y ≫ descendHom T G f)
    (h₂ : h ≫ G.snd X' Y' = G.snd X Y ≫ descendHom T G g) :
    h ≫ G.mul X' Y' = G.mul X Y ≫ descendHom T G (δ T X Y ≫ (f ⊗ₘ g) ≫ μ T X' Y') := by
  rw [G.mul_natural _ _ h h₁ h₂]
  exact congrArg (_ ≫ ·) (hG _ _ (by simp [Functor.Monoidal.map_tensor]))

end Maps

variable [MonoidalCategory 𝒟] (T : 𝒞 ⥤ 𝒟) [T.Full] [T.EssSurj] [T.Monoidal]
  (G : OneLabelFunctor 𝒞 P)

omit [T.Full] [T.EssSurj] [T.Monoidal] in
/-- Associators and isomorphisms of the factors. -/
theorem tensorHom_associator_hom {A B C D E U V W Z : 𝒟} (u : A ≅ U) (v : B ≅ V) (w : C ⟶ W)
    (x : D ⟶ U ⊗ V) (y : E ≅ V ⊗ W) (z : U ⊗ V ⊗ W ⟶ Z) :
    (x ⊗ₘ w) ≫ (α_ U V W).hom ≫ z = x ▷ C ≫ (u.inv ⊗ₘ v.inv) ▷ C ≫ (α_ A B C).hom ≫
      A ◁ (v.hom ⊗ₘ w) ≫ A ◁ y.inv ≫ (u.hom ⊗ₘ y.hom) ≫ z := by
  have h : A ◁ (v.hom ⊗ₘ w) ≫ A ◁ y.inv ≫ (u.hom ⊗ₘ y.hom) = u.hom ⊗ₘ (v.hom ⊗ₘ w) := by
    rw [← whiskerLeft_comp_assoc, ← id_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [reassoc_of% h, ← associator_naturality_assoc, ← comp_whiskerRight_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc]
  simp

/-- The images of lifts of tensor products. -/
def liftTensor (V W : 𝒟) :
    T.obj (T.objPreimage V ⊗ T.objPreimage W) ≅ T.obj (T.objPreimage (V ⊗ W)) :=
  (Functor.Monoidal.μIso T _ _).symm ≪≫ (T.objObjPreimageIso V ⊗ᵢ T.objObjPreimageIso W) ≪≫
    (T.objObjPreimageIso (V ⊗ W)).symm

/-- The functor through which a one-label functor factors: its values are those of lifts. -/
def descended (hP : HasTuples P) (hG : ∀ ⦃V W : 𝒞⦄ (f g : V ⟶ W), T.map f = T.map g →
    G.toFunctor.map f = G.toFunctor.map g) : OneLabelFunctor 𝒟 P where
  toFunctor :=
    { obj V := G.toFunctor.obj (T.objPreimage V)
      map {V W} f := descendHom T G ((T.objObjPreimageIso V).hom ≫ f ≫ (T.objObjPreimageIso W).inv)
      map_id V := by simp [descendHom_id hG]
      map_comp f g := by simp [← descendHom_comp hG] }
  isHomLift_map f := inferInstance
  pair V W := G.pair (T.objPreimage V) (T.objPreimage W)
  fst V W := G.fst _ _
  snd V W := G.snd _ _
  isStronglyCocartesian_fst V W := inferInstance
  isStronglyCocartesian_snd V W := inferInstance
  mul V W := G.mul _ _ ≫ descendHom T G (liftTensor T V W).hom
  isStronglyCocartesian_mul V W := by
    have : IsIso (descendHom T G (liftTensor T V W).hom) :=
      (descendIso hG (liftTensor T V W)).isIso_hom
    rw [← Category.comp_id (convolveSteps 1)]
    infer_instance
  mul_natural f g h _ h₁ h₂ := by
    rw [← Category.assoc, mul_descendHom hG _ _ h h₁ h₂, Category.assoc, Category.assoc,
      ← descendHom_comp hG, ← descendHom_comp hG]
    refine congrArg (fun x => _ ≫ descendHom T G x) ?_
    simp [liftTensor]
  mul_assoc {U V W Z} a b l r _ _ _ _ hab l₁ l₂ r₁ r₂ := by
    obtain ⟨c, _, c₁, c₂⟩ := G.exists_pairMap G hP (descendHom T G (liftTensor T U V).inv)
      (descendHom T G (𝟙 (T.obj (T.objPreimage W))))
    obtain ⟨d, _, d₁, d₂⟩ := G.exists_pairMap G hP (descendHom T G (𝟙 (T.obj (T.objPreimage U))))
      (descendHom T G (liftTensor T V W).inv)
    have h := G.mul_assoc a b (l ≫ c) (r ≫ d) hab
      (by simp [c₁, reassoc_of% l₁, ← descendHom_comp hG, descendHom_id hG])
      (by simp [c₂, l₂, descendHom_id hG])
      (by simp [d₁, r₁, descendHom_id hG])
      (by simp [d₂, reassoc_of% r₂, ← descendHom_comp hG, descendHom_id hG])
    have hc := mul_descendHom hG _ _ c c₁ c₂
    have hd := mul_descendHom hG _ _ d d₁ d₂
    rw [Category.assoc, Category.assoc, reassoc_of% hc, hd, ← descendHom_map hG,
      ← descendHom_comp hG] at h
    have h := congrArg (· ≫ descendHom T G (δ T _ _ ≫ (𝟙 _ ⊗ₘ (liftTensor T V W).hom) ≫ μ T _ _ ≫
      (liftTensor T U (V ⊗ W)).hom)) h
    simp only [Category.assoc, ← descendHom_comp hG] at h ⊢
    refine Eq.trans (congrArg (fun x => l ≫ G.mul _ _ ≫ descendHom T G x) ?_)
      (h.trans (congrArg (fun x => r ≫ G.mul _ _ ≫ descendHom T G x) ?_))
    · simpa [liftTensor] using congrArg (δ T _ _ ≫ ·) (tensorHom_associator_hom
        (T.objObjPreimageIso U) (T.objObjPreimageIso V) (T.objObjPreimageIso W).hom
        (T.objObjPreimageIso (U ⊗ V)).hom (T.objObjPreimageIso (V ⊗ W)) (T.objObjPreimageIso _).inv)
    · simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **One-label functors descendHom along full monoidal functors.** -/
theorem exists_descended [BraidedCategory 𝒞] [BraidedCategory 𝒟] (hP : HasTuples P) (T : 𝒞 ⥤ 𝒟)
    [T.Braided] [T.Full] [T.EssSurj] (G : OneLabelFunctor 𝒞 P)
    (hG : ∀ ⦃V W : 𝒞⦄ (f g : V ⟶ W), T.map f = T.map g → G.toFunctor.map f = G.toFunctor.map g) :
    ∃ (G' : OneLabelFunctor 𝒟 P) (θ : T ⋙ G'.toFunctor ≅ G.toFunctor),
      (∀ V, P.IsHomLift (𝟙 (steps 1)) (θ.hom.app V)) ∧
      IsTensorator θ (Functor.Monoidal.μIso T) ∧
      (G.IsExchanged → G'.IsExchanged) ∧ (G.IsRigid → G'.IsRigid) := by
  refine ⟨descended T G hP hG, NatIso.ofComponents
    (fun V => descendIso hG (T.objObjPreimageIso (T.obj V))) fun f => ?_, fun V => ?_,
    fun V W (h : G.pair (T.objPreimage _) (T.objPreimage _) ⟶ _) hh h₁ h₂ => ?_,
    fun h V W (s : G.pair (T.objPreimage V) _ ⟶ G.pair (T.objPreimage W) _) s₁ s₂ => ?_,
    fun h V W V' W' _ _ _ _ _ => @h _ _ _ _ _ _ _ _ _⟩
  · change descendHom T G _ ≫ descendHom T G _ = descendHom T G _ ≫ _
    rw [← descendHom_map hG, ← descendHom_comp hG, ← descendHom_comp hG]
    simp
  · exact inferInstanceAs (P.IsHomLift _ (descendHom T G _))
  · have : P.IsHomLift (𝟙 (steps 2)) h := hh
    refine (mul_descendHom hG _ _ h h₁ h₂).trans ?_
    change _ = (G.mul _ _ ≫ descendHom T G _) ≫ descendHom T G _ ≫ descendHom T G _
    rw [Category.assoc, ← descendHom_comp hG, ← descendHom_comp hG]
    refine congrArg (fun x => _ ≫ descendHom T G x) ?_
    simp [liftTensor]
  · obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, h₁, h₂, h₃⟩ := h _ _ s s₁ s₂
    refine ⟨J, J', a, a', ρ, δ ≫ descendHom T G (liftTensor T V W).hom, ha, ha', hρ, ?_, h₁, ?_, ?_⟩
    · have : IsIso (descendHom T G (liftTensor T V W).hom) :=
        (descendIso hG (liftTensor T V W)).isIso_hom
      have h : P.IsStronglyCocartesian (mergeLabels 1 ≫ 𝟙 (steps 1))
        (δ ≫ descendHom T G (liftTensor T V W).hom) := inferInstance
      rwa [Category.comp_id] at h
    · exact (Category.assoc ..).symm.trans (congrArg (· ≫ descendHom T G _) h₂)
    · change a' ≫ (δ ≫ descendHom T G _) ≫ descendHom T G _ = s ≫ G.mul _ _ ≫ descendHom T G _
      rw [← reassoc_of% h₃, ← descendHom_map hG, Category.assoc, ← descendHom_comp hG,
        ← descendHom_comp hG]
      refine congrArg (fun x => _ ≫ _ ≫ descendHom T G x) ?_
      simp [liftTensor]

end SatakeTheory.MainEquivalence
