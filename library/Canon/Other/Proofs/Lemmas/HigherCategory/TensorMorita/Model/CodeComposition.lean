import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleCode

/-!
# Composition of coded bimodule functors

The code of a composite of bimodule functors is isomorphic to the composite of their codes, by
cancelling a decoding after an encoding; the isomorphisms are associative and natural.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Cancel

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']
  {R : Type u₇} [Category.{v₇} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction D R] [BimoduleCategory k C D R]
  {R' : Type u₈} [Category.{v₈} R'] [Preadditive R'] [Linear k R']
  [MonoidalLeftAction C R'] [MonoidalRightAction D R'] [BimoduleCategory k C D R']

/-- Conjugates compose by cancelling the functors that meet. -/
def BimoduleFunctor.conjugateCompIso (P : BimoduleFunctor k C D M' M)
    (E : BimoduleFunctor k C D N N') (E' : BimoduleFunctor k C D N' N)
    (Q : BimoduleFunctor k C D R R') (ε : E.comp E' ≅ BimoduleFunctor.id k C D N)
    (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N R) :
    ((BimoduleFunctor.conjugate P E).obj F).comp ((BimoduleFunctor.conjugate E' Q).obj G) ≅
      (BimoduleFunctor.conjugate P Q).obj (F.comp G) :=
  BimoduleFunctor.isoOfNatIso
    (NatIso.ofComponents
      (fun x ↦ Q.toFunctor.mapIso (G.toFunctor.mapIso
        { hom := ε.hom.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))
          inv := ε.inv.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))
          hom_inv_id := congrArg (fun η : E.comp E' ⟶ E.comp E' ↦
            η.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))) ε.hom_inv_id
          inv_hom_id := congrArg
            (fun η : BimoduleFunctor.id k C D N ⟶ BimoduleFunctor.id k C D N ↦
              η.toNatTrans.app (F.toFunctor.obj (P.toFunctor.obj x))) ε.inv_hom_id }))
      fun {x y} f ↦ by
        change Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map (E.toFunctor.map
            (F.toFunctor.map (P.toFunctor.map f))))) ≫ Q.toFunctor.map (G.toFunctor.map _) =
          Q.toFunctor.map (G.toFunctor.map _) ≫
            Q.toFunctor.map (G.toFunctor.map (F.toFunctor.map (P.toFunctor.map f)))
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg Q.toFunctor.map ((G.toFunctor.map_comp _ _).symm.trans
          ((congrArg G.toFunctor.map (ε.hom.toNatTrans.naturality
            (F.toFunctor.map (P.toFunctor.map f)))).trans (G.toFunctor.map_comp _ _))))
    (fun c x ↦ by
      let e (y : N) : E'.toFunctor.obj (E.toFunctor.obj y) ⟶ y := ε.hom.toNatTrans.app y
      have hn {y y' : N} (f : y ⟶ y') :
          E'.toFunctor.map (E.toFunctor.map f) ≫ e y' = e y ≫ f :=
        ε.hom.toNatTrans.naturality f
      have hε (y : N) : μₗ E'.toFunctor c (E.toFunctor.obj y) ≫
          E'.toFunctor.map (μₗ E.toFunctor c y) ≫ e (c ⊙ₗ y) = c ⊴ₗ e y :=
        (Category.assoc _ _ _).symm.trans ((ε.hom.left_comm c y).trans (Category.comp_id _))
      change (((μₗ Q.toFunctor c _ ≫ Q.toFunctor.map
              (μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ E'.toFunctor c _))) ≫
            Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map
              (μₗ E.toFunctor c _ ≫ E.toFunctor.map
                (μₗ F.toFunctor c _ ≫ F.toFunctor.map (μₗ P.toFunctor c x))))))) ≫
          Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj (c ⊙ₗ x))))) =
        c ⊴ₗ Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj x)))) ≫
          μₗ Q.toFunctor c _ ≫ Q.toFunctor.map
            ((μₗ G.toFunctor c _ ≫ G.toFunctor.map (μₗ F.toFunctor c _)) ≫
              G.toFunctor.map (F.toFunctor.map (μₗ P.toFunctor c x)))
      simp only [Category.assoc, Functor.map_comp, μₗ_naturality_right_assoc]
      simp only [← Functor.map_comp]
      rw [μₗ_naturality_right_assoc]
      have key : μₗ E'.toFunctor c _ ≫ E'.toFunctor.map (μₗ E.toFunctor c _) ≫
          E'.toFunctor.map (E.toFunctor.map (μₗ F.toFunctor c (P.toFunctor.obj x))) ≫
            E'.toFunctor.map (E.toFunctor.map (F.toFunctor.map (μₗ P.toFunctor c x))) ≫ e _ =
          c ⊴ₗ e _ ≫ μₗ F.toFunctor c (P.toFunctor.obj x) ≫
            F.toFunctor.map (μₗ P.toFunctor c x) := by
        rw [hn, reassoc_of% hn, reassoc_of% hε]
      have key' := congrArg (fun g ↦ Q.toFunctor.map (G.toFunctor.map g)) key
      simp only [Functor.map_comp] at key' ⊢
      rw [key'])
    fun x d ↦ by
      let e (y : N) : E'.toFunctor.obj (E.toFunctor.obj y) ⟶ y := ε.hom.toNatTrans.app y
      have hn {y y' : N} (f : y ⟶ y') :
          E'.toFunctor.map (E.toFunctor.map f) ≫ e y' = e y ≫ f :=
        ε.hom.toNatTrans.naturality f
      have hε (y : N) : μᵣ E'.toFunctor (E.toFunctor.obj y) d ≫
          E'.toFunctor.map (μᵣ E.toFunctor y d) ≫ e (y ⊙ᵣ d) = e y ⊵ᵣ d :=
        (Category.assoc _ _ _).symm.trans ((ε.hom.right_comm y d).trans (Category.comp_id _))
      change (((μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map
              (μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ E'.toFunctor _ d))) ≫
            Q.toFunctor.map (G.toFunctor.map (E'.toFunctor.map
              (μᵣ E.toFunctor _ d ≫ E.toFunctor.map
                (μᵣ F.toFunctor _ d ≫ F.toFunctor.map (μᵣ P.toFunctor x d))))))) ≫
          Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj (x ⊙ᵣ d))))) =
        Q.toFunctor.map (G.toFunctor.map (e (F.toFunctor.obj (P.toFunctor.obj x)))) ⊵ᵣ d ≫
          μᵣ Q.toFunctor _ d ≫ Q.toFunctor.map
            ((μᵣ G.toFunctor _ d ≫ G.toFunctor.map (μᵣ F.toFunctor _ d)) ≫
              G.toFunctor.map (F.toFunctor.map (μᵣ P.toFunctor x d)))
      simp only [Category.assoc, Functor.map_comp, μᵣ_naturality_left_assoc]
      simp only [← Functor.map_comp]
      rw [μᵣ_naturality_left_assoc]
      have key : μᵣ E'.toFunctor _ d ≫ E'.toFunctor.map (μᵣ E.toFunctor _ d) ≫
          E'.toFunctor.map (E.toFunctor.map (μᵣ F.toFunctor (P.toFunctor.obj x) d)) ≫
            E'.toFunctor.map (E.toFunctor.map (F.toFunctor.map (μᵣ P.toFunctor x d))) ≫ e _ =
          e _ ⊵ᵣ d ≫ μᵣ F.toFunctor (P.toFunctor.obj x) d ≫
            F.toFunctor.map (μᵣ P.toFunctor x d) := by
        rw [hn, reassoc_of% hn, reassoc_of% hε]
      have key' := congrArg (fun g ↦ Q.toFunctor.map (G.toFunctor.map g)) key
      simp only [Functor.map_comp] at key' ⊢
      rw [key']

end Cancel

section Assoc

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {R : Type u₅} [Category.{v₅} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction C R] [MonoidalRightAction D R] [BimoduleCategory k C D R]
  {R' : Type u₆} [Category.{v₆} R'] [Preadditive R'] [Linear k R']
  [MonoidalLeftAction C R'] [MonoidalRightAction D R'] [BimoduleCategory k C D R']

/-- Bimodule functors compose associatively, on the nose. -/
theorem BimoduleFunctor.comp_assoc (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N R)
    (H : BimoduleFunctor k C D R R') : (F.comp G).comp H = F.comp (G.comp H) := by
  simp only [BimoduleFunctor.comp]
  congr 1 <;> congr 1 <;> congr 1 <;> funext _ _
  · exact (congrArg (_ ≫ ·) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm
  · exact (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)
  · exact (congrArg (_ ≫ ·) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm
  · exact (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)

end Assoc

namespace FiniteBimoduleCat

variable {k : Type w} [Field k] {S T : FiniteTensorCat.{w, v, u} k}
  (M N R R' : FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier)

/-- Decoding cancels a preceding encoding. -/
def encodeDecodeIso :
    N.encode.comp N.decode ≅ BimoduleFunctor.id k S.code.Obj T.code.Obj N.carrier :=
  BimoduleFunctor.ofEquivalenceCompIso N.codeEquivalence.symm

/-- The code of a composite of bimodule functors is the composite of the codes, up to
isomorphism. -/
def codeMapComp (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) :
    ((M.codeMap N).obj F).comp ((N.codeMap R).obj G) ≅ (M.codeMap R).obj (F.comp G) :=
  BimoduleFunctor.conjugateCompIso M.decode N.encode N.decode R.encode N.encodeDecodeIso
    ((BimoduleFunctor.restrict S.decode T.decode S.isRightExactLinear_decode
      T.isRightExactLinear_decode).obj F)
    ((BimoduleFunctor.restrict S.decode T.decode S.isRightExactLinear_decode
      T.isRightExactLinear_decode).obj G)

theorem codeMapComp_hom_app (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier) (X : M.code.Obj) :
    (M.codeMapComp N R F G).hom.toNatTrans.app X = R.encode.toFunctor.map (G.toFunctor.map
      (N.encodeDecodeIso.hom.toNatTrans.app (F.toFunctor.obj (M.decode.toFunctor.obj X)))) :=
  rfl

/-- The comparisons of codes of composites are associative. -/
theorem codeMapComp_assoc (F : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier)
    (G : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier)
    (H : BimoduleFunctor k S.carrier T.carrier R.carrier R'.carrier) (X : M.code.Obj) :
    ((R.codeMap R').obj H).toFunctor.map ((M.codeMapComp N R F G).hom.toNatTrans.app X) ≫
        (M.codeMapComp R R' (F.comp G) H).hom.toNatTrans.app X =
      (N.codeMapComp R R' G H).hom.toNatTrans.app (((M.codeMap N).obj F).toFunctor.obj X) ≫
        (M.codeMapComp N R' F (G.comp H)).hom.toNatTrans.app X := by
  rw [codeMapComp_hom_app, codeMapComp_hom_app, codeMapComp_hom_app, codeMapComp_hom_app]
  change R'.encode.toFunctor.map (H.toFunctor.map (R.decode.toFunctor.map
      (R.encode.toFunctor.map (G.toFunctor.map _)))) ≫ R'.encode.toFunctor.map _ =
    R'.encode.toFunctor.map _ ≫ R'.encode.toFunctor.map (H.toFunctor.map (G.toFunctor.map _))
  exact (R'.encode.toFunctor.map_comp _ _).symm.trans
    ((congrArg R'.encode.toFunctor.map ((H.toFunctor.map_comp _ _).symm.trans
      ((congrArg H.toFunctor.map (R.encodeDecodeIso.hom.toNatTrans.naturality (G.toFunctor.map
        (N.encodeDecodeIso.hom.toNatTrans.app
          (F.toFunctor.obj (M.decode.toFunctor.obj X)))))).trans
        (H.toFunctor.map_comp _ _)))).trans (R'.encode.toFunctor.map_comp _ _))

/-- The comparisons of codes of composites are natural. -/
theorem codeMapComp_naturality {F F' : BimoduleFunctor k S.carrier T.carrier M.carrier N.carrier}
    {G G' : BimoduleFunctor k S.carrier T.carrier N.carrier R.carrier} (η : F ⟶ F') (θ : G ⟶ G')
    (ζ : F.comp G ⟶ F'.comp G')
    (hζ : ∀ m : M.carrier, ζ.toNatTrans.app m =
      G.toFunctor.map (η.toNatTrans.app m) ≫ θ.toNatTrans.app (F'.toFunctor.obj m))
    (X : M.code.Obj) :
    (M.codeMapComp N R F G).hom.toNatTrans.app X ≫
        ((M.codeMap R).map ζ).toNatTrans.app X =
      (((N.codeMap R).map θ).toNatTrans.app (((M.codeMap N).obj F).toFunctor.obj X) ≫
          ((N.codeMap R).obj G').toFunctor.map (((M.codeMap N).map η).toNatTrans.app X)) ≫
        (M.codeMapComp N R F' G').hom.toNatTrans.app X := by
  rw [codeMapComp_hom_app, codeMapComp_hom_app]
  change _ ≫ R.encode.toFunctor.map (ζ.toNatTrans.app (M.decode.toFunctor.obj X)) =
    (R.encode.toFunctor.map (θ.toNatTrans.app _) ≫ R.encode.toFunctor.map (G'.toFunctor.map
      (N.decode.toFunctor.map (N.encode.toFunctor.map (η.toNatTrans.app _))))) ≫ _
  have hn : N.decode.toFunctor.map (N.encode.toFunctor.map
        (η.toNatTrans.app (M.decode.toFunctor.obj X))) ≫ N.encodeDecodeIso.hom.toNatTrans.app _ =
      N.encodeDecodeIso.hom.toNatTrans.app _ ≫ η.toNatTrans.app (M.decode.toFunctor.obj X) :=
    N.encodeDecodeIso.hom.toNatTrans.naturality _
  have key : G.toFunctor.map (N.encodeDecodeIso.hom.toNatTrans.app _) ≫
        G.toFunctor.map (η.toNatTrans.app (M.decode.toFunctor.obj X)) ≫ θ.toNatTrans.app _ =
      (θ.toNatTrans.app _ ≫ G'.toFunctor.map (N.decode.toFunctor.map (N.encode.toFunctor.map
        (η.toNatTrans.app (M.decode.toFunctor.obj X))))) ≫
          G'.toFunctor.map (N.encodeDecodeIso.hom.toNatTrans.app _) :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((G.toFunctor.map_comp _ _).symm.trans
        (congrArg G.toFunctor.map hn.symm))).trans (θ.toNatTrans.naturality _))).trans
      ((congrArg (_ ≫ ·) (G'.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm)
  rw [hζ]
  exact (R.encode.toFunctor.map_comp _ _).symm.trans ((congrArg R.encode.toFunctor.map key).trans
    ((R.encode.toFunctor.map_comp _ _).trans
      (congrArg (· ≫ _) (R.encode.toFunctor.map_comp _ _))))

end FiniteBimoduleCat

end Canon

end
