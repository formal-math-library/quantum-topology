import Canon.Lemmas.SatakeTheory.Unique.Final.CoveredSections

/-!
# Maps of regular objects and the unit of an adjunction

Let `G` be right adjoint to `L` over the operators of the factorisation operad, and let `Φ` and `Ψ`
be functors from the target of `G`.  A transformation from `G ⋙ Φ` to `G ⋙ Ψ` is compatible with the
unit at the values of a section with a regular object at one label, if it is given there by maps
between the values of a functor whose images under `L` are known from their maps to one object.

## Main results

* `SatakeTheory.map_unit_comp_app`: the values of the functor.
* `SatakeTheory.OneLabelFunctor.IsRegularCone.app_comp_map_unit`: the values of the section.
-/

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v' u' t t'

open CategoryTheory Functor Limits Pretriangulated MonoidalCategory Opposite InfinityCat
  LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {𝒴 : Type u₂} [Category.{v₂} 𝒴] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {L : 𝒳 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒳} {Φ Ψ : 𝒳 ⥤ 𝒜} (η : 𝟭 𝒳 ⟶ L ⋙ G) (ε : G ⋙ Φ ⟶ G ⋙ Ψ)

/-- A transformation is compatible with the unit of an adjunction at an object after a map from its
image, if it is so after the map to the right adjoint that comes from this one. -/
theorem map_unit_comp_app {x : 𝒳} {y : 𝒴} {e : Φ.obj x ⟶ Ψ.obj x} {p : L.obj x ⟶ y}
    (h : Φ.map (η.app x ≫ G.map p) ≫ ε.app y = e ≫ Ψ.map (η.app x ≫ G.map p)) :
    (e ≫ Ψ.map (η.app x)) ≫ Ψ.map (G.map p) =
      (Φ.map (η.app x) ≫ ε.app (L.obj x)) ≫ Ψ.map (G.map p) := by
  have hε := ε.naturality p
  dsimp at hε
  rw [Category.assoc, Category.assoc, ← Ψ.map_comp, ← h, ← hε, ← Φ.map_comp_assoc]

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {R : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata R}
  {Q : 𝒜 ⥤ FactorisationOperad.{w}} {M : h.stratification.Realisation Q} {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C Q} (hQ : HasTuples Q)
  {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  (hs : ∀ {Λ : Type t} {E : Λ → 𝒜} {K : 𝒜} (κ : ∀ l, E l ⟶ K),
    (∀ l, Q.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum Q (steps 1) κ → KeepsSums Q κ)
  (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}} {r : X ⟶ U},
    IsUnaryMap r → (∃ c, IsSeparateAt U c) → F.IsCoproductOfJoins.{t} M ((R r).obj N)) → 𝒩 X N)
  (hR : h.stratification.IsRigid 𝒥 𝒩)
  (h𝒥 : ∀ {X : FactorisationOperad.{w}} {J : 𝒯 X}, F.IsCoproductOfJoins.{t} M J → 𝒥 X J)
  {O : FactorisationOperad.{w} ⥤ 𝒴}

include hQ hs h𝒩 hR h𝒥

/-- **A transformation is compatible with the unit of an adjunction** at the values of a section if
it is so at the values of a functor at one label, whose images under the left adjoint are known from
their maps to the value of the section. -/
theorem OneLabelFunctor.IsRegularCone.app_comp_map_unit {P : 𝒳 ⥤ FactorisationOperad.{w}}
    {P' : 𝒴 ⥤ FactorisationOperad.{w}} (hL : L ⋙ P' = P) (hG : G ⋙ P = P') (hΦ : Φ ⋙ Q = P)
    (hΨ : Ψ ⋙ Q = P) (hη : ∀ x, P.IsHomLift (𝟙 (P.obj x)) (η.app x))
    (hε : ∀ y, Q.IsHomLift (𝟙 (P'.obj y)) (ε.app y))
    (hH : F.IsValueSection.{w, v₃, u₃, v₁, u₁, t} h.stratification.restriction (O ⋙ G ⋙ Φ))
    (hm : IsSplitOver Q convolvePair ((O ⋙ G ⋙ Φ).map convolvePair))
    (hH' : F.IsValueSection.{w, v₃, u₃, v₁, u₁, t} h.stratification.restriction
      (O ⋙ G ⋙ L ⋙ G ⋙ Ψ))
    (hP : HasTuples P) (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳),
      KeepsAt P Q Φ f x) {S : OneLabelFunctor C P}
    {D : Cᵒᵖ ⥤ Type t'} {m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W))}
    {κ : ∀ {V : C}, D.obj (op V) → (S.toFunctor.obj V ⟶ G.obj (O.obj (steps 1)))}
    (hκl : ∀ {V : C} (ξ : D.obj (op V)), P.IsHomLift (𝟙 (steps 1)) (κ ξ))
    (hκs : ∀ {V : C} (f : S.toFunctor.obj V ⟶ G.obj (O.obj (steps 1))),
      P.IsHomLift (𝟙 (steps 1)) f → ∃ ξ, κ ξ = f)
    (hκ : (S.map hΦ hk hP hQ).IsRegularCone m (O ⋙ G ⋙ Φ) fun ξ => Φ.map (κ ξ))
    {e : ∀ V : C, Φ.obj (S.toFunctor.obj V) ⟶ Ψ.obj (S.toFunctor.obj V)}
    (he : ∀ V, Q.IsHomLift (𝟙 (steps 1)) (e V))
    (heκ : ∀ {V : C} (ξ : D.obj (op V)),
      Φ.map (κ ξ) ≫ ε.app (O.obj (steps 1)) = e V ≫ Ψ.map (κ ξ))
    (hmono : ∀ (V : C) {z : 𝒜} (f g : z ⟶ Ψ.obj (G.obj (L.obj (S.toFunctor.obj V)))),
      Q.IsHomLift (𝟙 (steps 1)) f → Q.IsHomLift (𝟙 (steps 1)) g →
        (∀ p : L.obj (S.toFunctor.obj V) ⟶ O.obj (steps 1), P'.IsHomLift (𝟙 (steps 1)) p →
          f ≫ Ψ.map (G.map p) = g ≫ Ψ.map (G.map p)) → f = g)
    (X : FactorisationOperad.{w}) :
    ε.app (O.obj X) ≫ Ψ.map (η.app (G.obj (O.obj X))) =
      Φ.map (η.app (G.obj (O.obj X))) ≫ ε.app (L.obj (G.obj (O.obj X))) := by
  have hlΦ : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {x y : 𝒳} (a : x ⟶ y),
      P.IsHomLift f a → Q.IsHomLift f (Φ.map a) := fun f _ _ a ha => by
    subst hΦ
    exact isHomLift_map_of_comp Φ Q f a
  have hlΨ : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {x y : 𝒳} (a : x ⟶ y),
      P.IsHomLift f a → Q.IsHomLift f (Ψ.map a) := fun f _ _ a ha => by
    rw [← hΨ] at ha
    exact isHomLift_map_of_comp Ψ Q f a
  have hlG : ∀ {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {x y : 𝒴} (a : x ⟶ y),
      P'.IsHomLift f a → P.IsHomLift f (G.map a) := fun f _ _ a ha => by
    rw [← hG] at ha
    exact isHomLift_map_of_comp G P f a
  have hO : ∀ X, P'.obj (O.obj X) = X := fun X => by
    have := congrArg (fun T => T.obj X) hH.toIsExteriorSection.comp_eq
    rwa [← hG, ← hΦ]
  have hηO : ∀ X, P.IsHomLift (𝟙 X) (η.app (G.obj (O.obj X))) := fun X => by
    have := hη (G.obj (O.obj X))
    rwa [show P.obj (G.obj (O.obj X)) = X from
      (congrArg (fun T => T.obj (O.obj X)) hG).trans (hO X)] at this
  have hε' : ∀ {X : FactorisationOperad.{w}} (y : 𝒴), P'.obj y = X →
      Q.IsHomLift (𝟙 X) (ε.app y) := fun y hy => hy ▸ hε y
  have hLO : ∀ X, P'.obj (L.obj (G.obj (O.obj X))) = X := fun X =>
    (congrArg (fun T => T.obj (G.obj (O.obj X))) hL).trans
      ((congrArg (fun T => T.obj (O.obj X)) hG).trans (hO X))
  let α : O ⋙ G ⋙ Φ ⟶ O ⋙ G ⋙ L ⋙ G ⋙ Ψ :=
    { app X := ε.app (O.obj X) ≫ Ψ.map (η.app (G.obj (O.obj X)))
      naturality X Y f := by
        have h₁ := ε.naturality (O.map f)
        have h₂ := congrArg Ψ.map (η.naturality (G.map (O.map f)))
        dsimp at h₁ h₂ ⊢
        rw [reassoc_of% h₁, ← Ψ.map_comp, h₂, Ψ.map_comp, Category.assoc] }
  let α' : O ⋙ G ⋙ Φ ⟶ O ⋙ G ⋙ L ⋙ G ⋙ Ψ :=
    { app X := Φ.map (η.app (G.obj (O.obj X))) ≫ ε.app (L.obj (G.obj (O.obj X)))
      naturality X Y f := by
        have h₁ := ε.naturality (L.map (G.map (O.map f)))
        have h₂ := congrArg Φ.map (η.naturality (G.map (O.map f)))
        dsimp at h₁ h₂ ⊢
        rw [Category.assoc, ← h₁, ← Φ.map_comp_assoc, h₂, Φ.map_comp_assoc] }
  suffices α = α' from congrArg (fun t => t.app X) this
  refine hκ.natTrans_ext hQ hs h𝒩 hH hR h𝒥 hm hH' (fun X => ?_) (fun X => ?_) fun {V} ξ => ?_
  · have := hε' (O.obj X) (hO X)
    have := hlΨ _ _ (hηO X)
    exact (inferInstance : Q.IsHomLift (𝟙 X)
      (ε.app (O.obj X) ≫ Ψ.map (η.app (G.obj (O.obj X)))))
  · have := hε' _ (hLO X)
    have := hlΦ _ _ (hηO X)
    exact (inferInstance : Q.IsHomLift (𝟙 X)
      (Φ.map (η.app (G.obj (O.obj X))) ≫ ε.app (L.obj (G.obj (O.obj X)))))
  · have h₁ := ε.naturality (L.map (κ ξ))
    have h₂ := η.naturality (κ ξ)
    have hV : P.obj (S.toFunctor.obj V) = steps 1 := S.obj_toFunctor V
    have hηV : P.IsHomLift (𝟙 (steps 1)) (η.app (S.toFunctor.obj V)) := hV ▸ hη _
    have key : e V ≫ Ψ.map (η.app (S.toFunctor.obj V)) =
        Φ.map (η.app (S.toFunctor.obj V)) ≫ ε.app (L.obj (S.toFunctor.obj V)) := by
      refine hmono V _ _ ?_ ?_ fun p hp => map_unit_comp_app η ε ?_
      · have := he V
        have := hlΨ _ _ hηV
        infer_instance
      · have := hε' (L.obj (S.toFunctor.obj V))
          ((congrArg (fun T => T.obj (S.toFunctor.obj V)) hL).trans hV)
        have := hlΦ _ _ hηV
        infer_instance
      · have := hlG _ _ hp
        obtain ⟨ξ, hξ⟩ := hκs (η.app (S.toFunctor.obj V) ≫ G.map p)
          (inferInstanceAs (P.IsHomLift (𝟙 (steps 1)) (η.app (S.toFunctor.obj V) ≫ G.map p)))
        rw [← hξ, heκ]
    dsimp at h₁ h₂ ⊢
    have h₃ := congrArg Φ.map h₂
    have h₄ := congrArg Ψ.map h₂
    rw [Φ.map_comp, Φ.map_comp] at h₃
    rw [Ψ.map_comp, Ψ.map_comp] at h₄
    change Φ.map (κ ξ) ≫ ε.app (O.obj (steps 1)) ≫ Ψ.map (η.app _) =
      Φ.map (κ ξ) ≫ Φ.map (η.app _) ≫ ε.app _
    rw [reassoc_of% heκ ξ, h₄, reassoc_of% key, reassoc_of% h₃, h₁]

end SatakeTheory
