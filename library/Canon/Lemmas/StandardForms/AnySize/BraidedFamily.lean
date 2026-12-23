import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Natural families of functors between homotopy categories are braided

Let `A` and `A'` be symmetric monoidal Segal spaces, possibly in different universes. A functor
between the homotopy categories of their values at every `⟨m⟩`, commuting with the maps of `Γ`, is
braided monoidal at `⟨1⟩` for all symmetric monoidal structures read off `A` and `A'`. For maps of
`Γ`-objects in one universe this is
`HigherCat.InducedComparisons.nonempty_braided_map_of_segalDiagram`.

## Main results

* `StandardForms.AnySize.nonempty_braided_of_natural`
-/

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge

namespace StandardForms.AnySize

variable {n n' : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n' + 1)}

/-- **A natural family of functors between homotopy categories is braided at `⟨1⟩`**, for any two
induced structures: the comparison of tensor products is the one at lifts of pairs to `⟨2⟩`. -/
theorem nonempty_braided_of_natural
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons A)) (hP : SegalDiagram (hoDiagram A))
    [MonoidalCategory (hoCat (A'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A'.obj (1 : ℕ)))]
    (h' : Nonempty (InducedComparisons A'))
    (Z : ∀ m : SegalGamma, hoCat (A.obj m) ⥤ hoCat (A'.obj m))
    (hZ : ∀ {k l : SegalGamma} (f : k ⟶ l),
      hoCat.map (A.map f) ⋙ Z l = Z k ⋙ hoCat.map (A'.map f)) :
    Nonempty (Z (1 : ℕ)).Braided := by
  obtain ⟨⟨-, τ, ε, hα, hβ, hu⟩⟩ := h
  obtain ⟨⟨-, τ', ε', hα', hβ', hu'⟩⟩ := h'
  have hZo : ∀ {k l : SegalGamma} (f : k ⟶ l) (T : hoCat (A.obj k)),
      (Z l).obj ((hoCat.map (A.map f)).obj T) = (hoCat.map (A'.map f)).obj ((Z k).obj T) :=
    fun f T => Functor.congr_obj (hZ f) T
  have := isEquivalence_segalPair_of_segalDiagram hP
  let P := (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)))
  let Φ := Z (1 : ℕ)
  let W := (Functor.whiskeringLeft _ _ (hoCat (A'.obj (1 : ℕ)))).obj P
  -- at lifts of pairs: the comparison of the target, then that of the source backwards
  let η₂ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0)) ⋙ Φ).prod'
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1)) ⋙ Φ) ⋙ tensor _ ≅
      hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) ⋙ Φ :=
    tensorNatIsoOfEq (hZ _) (hZ _) (hZ _) (Functor.isoWhiskerLeft (Z (2 : ℕ)) τ')
  let θ : P ⋙ (Φ.prod Φ ⋙ tensor _) ≅ P ⋙ (tensor _ ⋙ Φ) :=
    η₂ ≪≫ Functor.isoWhiskerRight τ.symm Φ
  let ν : Φ.prod Φ ⋙ tensor _ ≅ tensor _ ⋙ Φ := W.preimageIso θ
  have hν : ∀ S : hoCat (A.obj (2 : ℕ)),
      ν.hom.app (P.obj S) ≫ Φ.map (τ.hom.app S) = η₂.hom.app S := fun S => by
    rw [show ν.hom.app (P.obj S) = θ.hom.app S from
      congrArg (fun t => NatTrans.app t S) (W.map_preimage θ.hom)]
    simp [θ, ← Φ.map_comp]
  let μ : ∀ X Y, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y) := fun X Y => ν.app (X, Y)
  have hμ : ∀ {X X' Y Y' : hoCat (A.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g) := fun f g =>
    ν.hom.naturality (Prod.mkHom f g)
  -- along every morphism into `⟨2⟩` the comparison of the source goes to that of the target
  have K : ∀ {k : SegalGamma} (f : k ⟶ (2 : ℕ)) {a b c : k ⟶ (1 : ℕ)}
      (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
      (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj k)),
      (μ _ _).hom ≫ Φ.map (tensorIsoAt A τ f ha hb hc T).hom =
        (eqToHom (hZo a T) ⊗ₘ eqToHom (hZo b T)) ≫
          (tensorIsoAt A' τ' f ha hb hc ((Z k).obj T)).hom ≫ eqToHom (hZo c T).symm := by
    intro k f a b c ha hb hc T
    simp only [tensorIsoAt, hoGammaCompIso, Iso.trans_hom, tensorIso_hom, eqToIso.hom,
      Iso.app_hom, Iso.symm_hom, eqToIso.inv, Φ.map_comp, Category.assoc, eqToHom_map,
      eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    rw [← Category.assoc (μ _ _).hom, ← hμ, Category.assoc, eqToHom_map, eqToHom_map]
    erw [← Category.assoc (μ _ _).hom, hν]
    simp only [η₂, tensorNatIsoOfEq, NatIso.ofComponents_hom_app, Iso.trans_hom, tensorIso_hom,
      eqToIso.hom, Iso.app_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Category.assoc, eqToHom_trans, tensorHom_comp_tensorHom_assoc]
    exact tensor_app_of_eq τ' (hZo f T) _ _ _ _ _ _
  -- units
  let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
  let p₀ := (hoCat.map (A.map f₀)).obj (𝟙_ (hoCat (A.obj (1 : ℕ))))
  let η : 𝟙_ (hoCat (A'.obj (1 : ℕ))) ≅ Φ.obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) :=
    ε'.app ((Z (0 : ℕ)).obj p₀) ≪≫ eqToIso (hZo (SegalGamma.unitHom (1 : ℕ)) p₀).symm ≪≫
      Φ.mapIso (ε.app p₀).symm
  have hη : ∀ q : hoCat (A.obj (0 : ℕ)), η.hom ≫ Φ.map (ε.hom.app q) =
      ε'.hom.app ((Z (0 : ℕ)).obj q) ≫
        eqToHom (hZo (SegalGamma.unitHom (1 : ℕ)) q).symm := by
    intro q
    let u : p₀ ⟶ q := (hP.zeroIso p₀ q).hom
    have e₁ := ε.hom.naturality u
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₁
    have e₂ := ε'.hom.naturality ((Z (0 : ℕ)).map u)
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at e₂
    have e₃ := Functor.congr_hom (hZ (SegalGamma.unitHom (1 : ℕ))) u
    simp only [Functor.comp_map] at e₃
    simp only [η, Iso.trans_hom, Iso.app_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc, ← Φ.map_comp]
    rw [e₁, Iso.inv_hom_id_app_assoc, e₂, Category.assoc, e₃]
    simp
  refine Functor.nonempty_braided_of_tensorator Φ μ η hμ ?_ ?_ ?_
  · intro X Y X'
    obtain ⟨T, ⟨e⟩⟩ := (hP 3).essSurj.mem_essImage ![X, Y, X']
    refine Functor.tensorator_assoc_of_iso Φ μ hμ (Pi.isoApp e 0).symm (Pi.isoApp e 1).symm
      (Pi.isoApp e 2).symm ?_
    refine Functor.tensorator_assoc_of_comparison Φ μ hμ _ _ _ _ _ _ _ _ (K _ _ _ _ T)
      (K _ _ _ _ T) (K _ _ _ _ T) (K _ _ _ _ T) (hα T) ?_
    exact assoc_of_eq (hZo _ T) (hZo _ T) (hZo _ T) (hZo _ T) (hZo _ T) (hZo _ T) _ _ _ _
      (hα' ((Z (3 : ℕ)).obj T))
  · intro X
    refine Functor.tensorator_leftUnitor_of_comparison Φ μ η hμ _ _ _ _
      ((ε'.hom.app ((hoCat.map (A'.map f₀)).obj (Φ.obj X)) ≫
        (hoGammaCompIso A' f₀ (SegalGamma.unitHom (1 : ℕ)) rfl (Φ.obj X)).inv) ≫
          eqToHom (hZo (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X).symm) _
      ?_ (K _ _ _ _ X) (hu X) ?_
    · rw [Φ.map_comp, ← Category.assoc, hη]
      simp only [hoGammaCompIso, eqToIso.inv, eqToHom_map, Category.assoc, eqToHom_trans]
      exact const_app_of_eq ε' (hZo f₀ X) _ _
    · have key := leftUnitor_expr_of_eq (rfl : Φ.obj X = Φ.obj X)
        (hZo (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X)
        (hZo (𝟙 _) X) (hZo (𝟙 _) X) _ _ _ _ (hu' (Φ.obj X))
      simp only [hoGammaIdIso, eqToIso.inv, eqToIso.hom, eqToHom_map, eqToHom_trans] at key ⊢
      exact key
  · intro X Y
    let T := P.objPreimage (X, Y)
    let e : P.obj T ≅ (X, Y) := P.objObjPreimageIso (X, Y)
    refine Functor.tensorator_braiding_of_iso Φ μ hμ ((CategoryTheory.Prod.fst _ _).mapIso e).symm
      ((CategoryTheory.Prod.snd _ _).mapIso e).symm ?_
    refine Functor.tensorator_braiding_of_comparison Φ μ (τ.hom.app T) _ (η₂.hom.app T) _ (hν T)
      (K _ _ _ _ T) (hβ T) ?_
    exact braiding_of_eq (hZo _ T) (hZo _ T) (hZo _ T) _ _ (hβ' ((Z (2 : ℕ)).obj T))

end StandardForms.AnySize
