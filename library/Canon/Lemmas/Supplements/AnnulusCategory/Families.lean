/-
Families of balanced functors on the category of the annulus.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.Transformations
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Families of balanced functors on the category of the annulus

* `Supplements.IsAnnulusCategory.isIso_of_isIso_disc`: a transformation is invertible if it is so
  at the discs.
* `Supplements.IsAnnulusCategory.exists_bifunctor`: a cocontinuous family of balanced functors on
  `A` comes from a cocontinuous family of functors on the category of the annulus.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

namespace Supplements.IsAnnulusCategory

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I} (h : IsAnnulusCategory k I ν)
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

include h

/-- A transformation of cocontinuous functors is invertible if it is so at the discs. -/
theorem isIso_of_isIso_disc {G H : D ⥤ L} (hG : IsCocontinuousLinear k G)
    (hH : IsCocontinuousLinear k H) (γ : G ⟶ H) (hγ : ∀ X, IsIso (γ.app (I.obj X))) :
    IsIso γ := by
  obtain ⟨γ', hγ'⟩ := h.exists_natIso hG hH (fun X => asIso (γ.app (I.obj X)))
    (fun f => γ.naturality _) (fun X Y => γ.naturality _)
  have : γ = γ'.hom := h.natTrans_ext hG hH fun X => (congrArg Iso.hom (hγ' X)).symm
  rw [this]
  infer_instance

/-- Let `Z p` be balanced functors on `A`, natural and cocontinuous in `p`.  Then they come from
functors on `D` that are so too. -/
theorem exists_bifunctor {Z : P ⥤ A ⥤ L} (hZ : IsCocontinuousBilinear k Z)
    {t : ∀ p X Y, (Z.obj p).obj (X ⊗ Y) ≅ (Z.obj p).obj (Y ⊗ X)}
    (ht : ∀ p, IsAnnulusBalancing (Z.obj p) (t p))
    (ht' : ∀ {p q : P} (f : p ⟶ q) (X Y : A), (t p X Y).hom ≫ (Z.map f).app (Y ⊗ X) =
      (Z.map f).app (X ⊗ Y) ≫ (t q X Y).hom) :
    ∃ (T : P ⥤ D ⥤ L) (v : ∀ p X, (T.obj p).obj (I.obj X) ≅ (Z.obj p).obj X),
      IsCocontinuousBilinear k T ∧
      (∀ {p q : P} (f : p ⟶ q) (X : A),
        (T.map f).app (I.obj X) ≫ (v q X).hom = (v p X).hom ≫ (Z.map f).app X) ∧
      (∀ (p : P) {X Y : A} (g : X ⟶ Y),
        (T.obj p).map (I.map g) ≫ (v p Y).hom = (v p X).hom ≫ (Z.obj p).map g) ∧
      ∀ p X Y, (T.obj p).map (goRound I ν X Y).hom ≫ (v p (Y ⊗ X)).hom =
        (v p (X ⊗ Y)).hom ≫ (t p X Y).hom := by
  choose G hG e he using fun p => h.exists_functor L (hZ.1 p) (ht p)
  let v (p : P) (X : A) : (G p).obj (I.obj X) ≅ (Z.obj p).obj X := (e p).app X
  have hv (p : P) {X Y : A} (g : X ⟶ Y) :
      (G p).map (I.map g) ≫ (v p Y).hom = (v p X).hom ≫ (Z.obj p).map g := (e p).hom.naturality g
  have hv' (p : P) (X Y : A) : (G p).map (goRound I ν X Y).hom ≫ (v p (Y ⊗ X)).hom =
      (v p (X ⊗ Y)).hom ≫ (t p X Y).hom := he p X Y
  have key {p q : P} (f : p ⟶ q) : ∃ τ : G p ⟶ G q, ∀ X, τ.app (I.obj X) =
      (v p X).hom ≫ (Z.map f).app X ≫ (v q X).inv := by
    refine (h.existsUnique_natTrans L (hG p) (hG q) ⟨fun X => (v p X).hom ≫ (Z.map f).app X ≫
      (v q X).inv, fun X Y g => ?_⟩ fun X Y => ?_).exists
    · change (G p).map (I.map g) ≫ (v p Y).hom ≫ _ = _ ≫ (G q).map (I.map g)
      rw [← cancel_mono (v q Y).hom, reassoc_of% hv]
      simp [hv]
    · change (G p).map _ ≫ (v p (Y ⊗ X)).hom ≫ _ = ((v p (X ⊗ Y)).hom ≫ _) ≫ (G q).map _
      rw [← cancel_mono (v q (Y ⊗ X)).hom, reassoc_of% hv', reassoc_of% ht']
      simp [hv']
  choose τ hτ using fun (p q : P) (f : p ⟶ q) => key f
  let T : P ⥤ D ⥤ L :=
    { obj := G
      map := fun {p q} f => τ p q f
      map_id := fun p => h.natTrans_ext (hG p) (hG p) fun X => by simp [hτ]
      map_comp := fun {p q r} f g => h.natTrans_ext (hG p) (hG r) fun X => by simp [hτ] }
  have hT {p q : P} (f : p ⟶ q) (X : A) :
      (T.map f).app (I.obj X) ≫ (v q X).hom = (v p X).hom ≫ (Z.map f).app X := by
    change (τ p q f).app _ ≫ _ = _
    simp [hτ]
  have hev (X : A) : IsCocontinuousLinear k (T ⋙ (evaluation D L).obj (I.obj X)) :=
    (hZ.2 X).of_iso (NatIso.ofComponents (fun p => v p X) fun f => hT f X).symm
  have hmap {p q : P} (σ : T.obj p ⟶ T.obj q) (f : p ⟶ q)
      (hσ : ∀ X, σ.app (I.obj X) = (T.map f).app (I.obj X)) : T.map f = σ :=
    h.natTrans_ext (hG _) (hG _) fun X => (hσ X).symm
  have hadd : T.Additive := ⟨fun {p q f g} => hmap _ _ fun X => by
    have := (hev X).1
    exact ((T ⋙ (evaluation D L).obj (I.obj X)).map_add (f := f) (g := g)).symm⟩
  have hlin : T.Linear k := ⟨fun {p q} f r => hmap _ _ fun X => by
    have := (hev X).2.1
    exact ((T ⋙ (evaluation D L).obj (I.obj X)).map_smul r f).symm⟩
  obtain ⟨κ, hκ, hL⟩ := IsLocallyPresentable.exists_cardinal.{u} L
  have hcolim : HasColimitsOfSize.{u, u} L := inferInstance
  have hpres : PreservesColimitsOfSize.{u, u} T := by
    refine ⟨fun {J} _ => ⟨fun {K} => ⟨fun {t} ht => ?_⟩⟩⟩
    let θ : colimit (K ⋙ T) ⟶ T.obj t.pt := colimit.desc (K ⋙ T) (T.mapCocone t)
    have hθ : IsIso θ := h.isIso_of_isIso_disc
      (PrTensorLemmas.isCocontinuousLinear_colimit _ fun j => hG (K.obj j)) (hG t.pt) θ fun X => by
        have := (hev X).2.2
        have h₁ := isColimitOfPreserves ((evaluation D L).obj (I.obj X))
          (colimit.isColimit (K ⋙ T))
        have h₂ := isColimitOfPreserves (T ⋙ (evaluation D L).obj (I.obj X)) ht
        have e : θ.app (I.obj X) = (h₁.coconePointUniqueUpToIso h₂).hom :=
          h₁.hom_ext fun j => by
            rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
            exact congrArg (fun s => s.app (I.obj X)) (colimit.ι_desc (T.mapCocone t) j)
        rw [e]
        infer_instance
    have : IsIso ((colimit.isColimit (K ⋙ T)).desc (T.mapCocone t)) := hθ
    exact ⟨IsColimit.ofPointIso (colimit.isColimit (K ⋙ T))⟩
  refine ⟨T, v, ⟨hG, fun d => ⟨⟨fun {p q f g} => ?_⟩, ⟨fun {p q} f r => ?_⟩, ?_⟩⟩, hT, hv, hv'⟩
  · exact congrArg (fun s => s.app d) (T.map_add (f := f) (g := g))
  · exact congrArg (fun s => s.app d) (T.map_smul r f)
  · change PreservesColimitsOfSize.{u, u} (T ⋙ (evaluation D L).obj d)
    infer_instance

end Supplements.IsAnnulusCategory
