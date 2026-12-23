import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.FinalSections
import Canon.Lemmas.SatakeTheory.Unique.SumImages

/-!
# Sections with sums of values at one label

Let `F` be a monoidal functor to the objects over one label of a category over the operators of the
factorisation operad.  A section with exterior products as values has a sum of values of `F` as
value at one label.  Let `L` be a functor over the operators that keeps universal arrows and has a
right adjoint `R`, and let the images under `L` of the values of `F` be sums of copies of one object
`O`.  If `R O` is a sum of values of `F`, then `R L` carries such sections to such sections.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsValueSection`: the sections.
* `SatakeTheory.OneLabelFunctor.IsValueSection.isSumSection`: they are sections with sums as values.
* `SatakeTheory.OneLabelFunctor.IsValueSection.induced`: their images under `R L`.
-/

universe w v u v₁ u₁ v₂ u₂ t

open CategoryTheory Functor Limits MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (F : OneLabelFunctor C P)

/-- Sums of values of a functor, one of them at the unit. -/
def OneLabelFunctor.IsValueSum (K : 𝒳) : Prop :=
  ∃ (Λ : Type t) (V : Λ → C) (κ : ∀ l, F.toFunctor.obj (V l) ⟶ K),
    (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) ∧ IsFiberSum P (steps 1) κ ∧ ∃ o, Nonempty (V o ≅ 𝟙_ C)

/-- A section with exterior products as values at separate labels that is universal over some
restrictions, and whose value at one label is a sum of values of a functor, one of them at the
unit. -/
structure OneLabelFunctor.IsValueSection (𝓡 : MorphismProperty FactorisationOperad.{w})
    (H : FactorisationOperad.{w} ⥤ 𝒳) : Prop extends IsExteriorSection P H where
  isStronglyCocartesian {X U : FactorisationOperad.{w}} (r : X ⟶ U) (hr : 𝓡 r)
    (hU : IsSeparate U) : P.IsStronglyCocartesian r (H.map r)
  isValueSum : IsValueSum.{w, v, u, v₁, u₁, t} F (H.obj (steps 1))

variable {F} {𝓡 : MorphismProperty FactorisationOperad.{w}} {H : FactorisationOperad.{w} ⥤ 𝒳}

namespace OneLabelFunctor.IsValueSection

/-- **Sections with sums of values at one label** have sums as values, if these sums are kept in the
members of tuples. -/
theorem isSumSection [HasZeroMorphisms C] (hP : HasTuples P)
    (hH : F.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 H)
    (hs : ∀ {Λ : Type t} {E : Λ → 𝒳} (κ : ∀ l, E l ⟶ H.obj (steps 1)),
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ → KeepsSums P κ) :
    IsSumSection.{w, v, u, t} P 𝓡 (fun D => ∃ V, D = F.toFunctor.obj V) H := by
  classical
  obtain ⟨Λ, V, κ, hκ, hsum, o, ⟨i⟩⟩ := hH.isValueSum
  have hk := hs κ hκ hsum
  refine { hH.toIsExteriorSection with
    isStronglyCocartesian := hH.isStronglyCocartesian
    exists_split := ?_
    exists_sum := ⟨Λ, _, κ, ⟨o⟩, fun l => ⟨V l, rfl⟩, hκ, hk⟩ }
  let f (l : Λ) : V l ⟶ 𝟙_ C := if h : l = o then eqToHom (congrArg V h) ≫ i.hom else 0
  have : IsIso (f o) := by
    simp only [f, dif_pos]
    infer_instance
  exact F.exists_isSplitOver hP hκ hk f o (fun a => H.map (singleStep a))
    fun a => hH.isStronglyCocartesian_step a

/-- **Sections with sums of values of a functor** have sums of values of isomorphic functors. -/
theorem of_iso {F' : OneLabelFunctor C P} (hH : F.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 H)
    (e : ∀ V, F.toFunctor.obj V ≅ F'.toFunctor.obj V)
    (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e V).hom) :
    F'.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 H where
  toIsExteriorSection := hH.toIsExteriorSection
  isStronglyCocartesian := hH.isStronglyCocartesian
  isValueSum := by
    obtain ⟨Λ, V, κ, hκ, hs, ho⟩ := hH.isValueSum
    have he' : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e V).inv := fun V =>
      have := he V
      IsHomLift.lift_id_inv P (steps 1) (e V)
    have hH₁ := hH.isHomLift_map (𝟙 (steps 1))
    refine ⟨Λ, V, fun l => (e (V l)).inv ≫ κ l, fun l => ?_, hs.of_iso (fun l => e (V l))
      (Iso.refl _) (fun l => he _) (IsHomLift.id (IsHomLift.domain_eq P (𝟙 (steps 1))
        (H.map (𝟙 (steps 1))))) fun l => by simp, ho⟩
    have := he' (V l)
    have := hκ l
    infer_instance

/-- **Images of sections** with sums of values of a functor, under functors that keep universal
arrows and sums over one label. -/
theorem map {𝒴 : Type u₂} [Category.{v₂} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}} {T : 𝒳 ⥤ 𝒴}
    (hH : F.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 H) (hT : T ⋙ Q = P)
    (hk : ∀ ⦃R S : FactorisationOperad.{w}⦄ (f : R ⟶ S) (x : 𝒳), KeepsAt P Q T f x)
    (hP : HasTuples P) (hQ : HasTuples Q)
    (hs : ∀ {Λ : Type t} {E : Λ → 𝒳} {K : 𝒳} (κ : ∀ l, E l ⟶ K), P.obj K = steps 1 →
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ →
        IsFiberSum Q (steps 1) fun l => T.map (κ l)) :
    (F.map hT hk hP hQ).IsValueSection.{w, v₂, u₂, v₁, u₁, t} 𝓡 (H ⋙ T) where
  toIsExteriorSection := hH.toIsExteriorSection.map hT hk
  isStronglyCocartesian r hr hU := hk _ _ _ (hH.isStronglyCocartesian r hr hU)
  isValueSum := by
    obtain ⟨Λ, V, κ, hκ, h, ho⟩ := hH.isValueSum
    have hH₁ := hH.isHomLift_map (𝟙 (steps 1))
    refine ⟨Λ, V, fun l => T.map (κ l), fun l => ?_,
      hs κ (IsHomLift.domain_eq P (𝟙 (steps 1)) (H.map (𝟙 (steps 1)))) hκ h, ho⟩
    have := hκ l
    subst hT
    exact isHomLift_map_of_comp T Q _ (κ l)

end OneLabelFunctor.IsValueSection

/-- A section lies over the operators. -/
theorem IsExteriorSection.comp_eq (hH : IsExteriorSection P H) : H ⋙ P = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun X =>
      have := hH.isHomLift_map (𝟙 X)
      IsHomLift.domain_eq P (𝟙 X) (H.map (𝟙 X)))
    fun _ _ f =>
      have := hH.isHomLift_map f
      IsHomLift.fac' P f (H.map f)

variable {ℳ : Type u₂} [Category.{v₂} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}} {L : 𝒳 ⥤ ℳ} {R : ℳ ⥤ 𝒳}
  (hL : L ⋙ M = P) (hk : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt P M L f a)
  (hR : R ⋙ P = M) (c : R ⋙ L ⟶ 𝟭 ℳ) (hc : ∀ y, IsFinalFrom P M L (M.obj y) (c.app y))
  (hP : HasTuples P)

include hL hk hR c hc hP

/-- **Universal maps of the image of a section** along maps along which final arrows are
transported. -/
theorem isStronglyCocartesian_map_induced (hH : H ⋙ P = 𝟭 _) {X Y : FactorisationOperad.{w}}
    {f : X ⟶ Y} (hf : TransportsFinal P M L f) (hHf : P.IsStronglyCocartesian f (H.map f)) :
    P.IsStronglyCocartesian f ((H ⋙ L ⋙ R).map f) := by
  have hLR : (H ⋙ L ⋙ R) ⋙ P = 𝟭 _ := by
    change H ⋙ L ⋙ R ⋙ P = 𝟭 _
    rw [hR, hL, hH]
  have hM : ∀ Z, M.obj (L.obj (H.obj Z)) = Z := fun Z => by
    subst hL
    exact congrArg (fun G => G.obj Z) hH
  refine KeepsAt.of_transportsFinal (P := 𝟭 _) (T := H ⋙ L) hL hk
    (fun X Y f x hx => hP.hasImages f x hx) hLR (Functor.whiskerLeft (H ⋙ L) c) (fun Z => ?_)
    (hasLifts_id _) hf rfl (fun Z φ hφ => ?_) f (isStronglyCocartesian_id_map f)
  · have := hc (L.obj (H.obj Z))
    rwa [hM] at this
  · have := hφ.toIsHomLift
    subst_hom_lift (𝟭 FactorisationOperad.{w}) f φ
    exact hk _ _ _ hHf

/-- **Images of sections** with exterior products as values, if final arrows are transported along
the joining of separate labels. -/
theorem IsExteriorSection.induced (hM : HasTuples M) (hH : IsExteriorSection P H)
    (hj : ∀ ⦃X : FactorisationOperad.{w}⦄, IsSeparate X → TransportsFinal P M L (joinLabels X)) :
    IsExteriorSection P (H ⋙ L ⋙ R) where
  isHomLift_map f := by
    have := hH.isHomLift_map f
    have : M.IsHomLift f (L.map (H.map f)) := by
      subst hL
      exact isHomLift_map_of_comp L M f (H.map f)
    subst hR
    exact isHomLift_map_of_comp R P f (L.map (H.map f))
  isStronglyCocartesian_step {p} i := by
    have hLR : (H ⋙ L ⋙ R) ⋙ P = 𝟭 _ := by
      change H ⋙ L ⋙ R ⋙ P = 𝟭 _
      rw [hR, hL, hH.comp_eq]
    have hHL : (H ⋙ L) ⋙ M = 𝟭 _ := by
      change H ⋙ L ⋙ M = 𝟭 _
      rw [hL, hH.comp_eq]
    have h := keepsAt_positionMap_of_final (P := 𝟭 _) (T := H ⋙ L) (X := steps p) (x := steps p) hP
      hM hL hk hLR hHL (Functor.whiskerLeft (H ⋙ L) c) (fun Z => by
        have := hc (L.obj (H.obj Z))
        rwa [show M.obj (L.obj (H.obj Z)) = Z from congrArg (fun G => G.obj Z) hHL] at this)
      (hasLifts_id _) (fun b Z φ hφ => ?_) (fun b z ρ hρ => ⟨R.obj z, c.app z,
        IsHomLift.codomain_eq M (positionMap (steps p) b) ρ ▸ hc z⟩) i (positionMap _ i)
      (isStronglyCocartesian_id_map _)
    · exact positionMap_steps i ▸ h
    · have := hφ.toIsHomLift
      have hs : P.IsStronglyCocartesian (positionMap (steps p) b) (H.map (positionMap _ b)) :=
        (positionMap_steps b).symm ▸ hH.isStronglyCocartesian_step b
      subst_hom_lift (𝟭 FactorisationOperad.{w}) (positionMap (steps p) b) φ
      exact hk _ _ _ hs
  isStronglyCocartesian_join hX := isStronglyCocartesian_map_induced hL hk hR c hc hP hH.comp_eq
    (hj hX) (hH.isStronglyCocartesian_join hX)

/-- **Images of sections** with sums of values at one label, if the images of the values under the
left adjoint are sums of copies of one object. -/
theorem OneLabelFunctor.IsValueSection.induced (hM : HasTuples M)
    (hH : F.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 H)
    (hj : ∀ ⦃X : FactorisationOperad.{w}⦄, IsSeparate X → TransportsFinal P M L (joinLabels X))
    (hr : ∀ ⦃X U : FactorisationOperad.{w}⦄ (r : X ⟶ U), 𝓡 r → IsSeparate U →
      TransportsFinal P M L r)
    (hLs : ∀ {Λ : Type t} {E : Λ → 𝒳} {K : 𝒳} (κ : ∀ l, E l ⟶ K), P.obj K = steps 1 →
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ →
        IsFiberSum M (steps 1) fun l => L.map (κ l))
    (hRs : ∀ {Λ : Type t} {E : Λ → ℳ} {K : ℳ} (κ : ∀ l, E l ⟶ K), M.obj K = steps 1 →
      (∀ l, M.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum M (steps 1) κ →
        IsFiberSum P (steps 1) fun l => R.map (κ l))
    {O : ℳ} (hO : IsValueSum.{w, v, u, v₁, u₁, t} F (R.obj O))
    (hF : ∀ V : C, ∃ (J : Type t) (i : J → (O ⟶ L.obj (F.toFunctor.obj V))),
      (∀ j, M.IsHomLift (𝟙 (steps 1)) (i j)) ∧ IsFiberSum M (steps 1) i ∧
        (Nonempty (V ≅ 𝟙_ C) → Nonempty J)) :
    F.IsValueSection.{w, v, u, v₁, u₁, t} 𝓡 (H ⋙ L ⋙ R) where
  toIsExteriorSection := hH.toIsExteriorSection.induced hL hk hR c hc hP hM hj
  isStronglyCocartesian r h𝓡 hU := isStronglyCocartesian_map_induced hL hk hR c hc hP
    hH.toIsExteriorSection.comp_eq (hr r h𝓡 hU) (hH.isStronglyCocartesian r h𝓡 hU)
  isValueSum := by
    obtain ⟨Λ, V, κ, hκ, hs, o, ho⟩ := hH.isValueSum
    obtain ⟨Λ', V', κ', hκ', hs', o', ho'⟩ := hO
    choose J i hi his hJ using hF
    obtain ⟨j⟩ := hJ _ ho
    have hMl : ∀ {A : 𝒳}, P.obj A = steps 1 → M.obj (L.obj A) = steps 1 := fun h => by
      subst hL
      exact h
    have hH₁ : P.obj (H.obj (steps 1)) = steps 1 :=
      congrArg (fun G => G.obj (steps 1)) hH.toIsExteriorSection.comp_eq
    have hLκ : ∀ l, M.IsHomLift (𝟙 (steps 1)) (L.map (κ l)) := fun l => by
      have := hκ l
      subst hL
      exact isHomLift_map_of_comp L M _ (κ l)
    have hRl : ∀ {A B : ℳ} (φ : A ⟶ B), M.IsHomLift (𝟙 (steps 1)) φ →
        P.IsHomLift (𝟙 (steps 1)) (R.map φ) := fun φ h => by
      subst hR
      exact isHomLift_map_of_comp R P _ φ
    refine ⟨Σ l, Σ _ : J (V l), Λ', fun x => V' x.2.2,
      fun x => (κ' x.2.2 ≫ R.map (i _ x.2.1)) ≫ R.map (L.map (κ x.1)), fun x => ?_,
      (hRs _ (hMl hH₁) hLκ (hLs _ hH₁ hκ hs)).sigma (fun l => hRl _ (hLκ l)) fun l =>
        (hRs _ (hMl (F.obj_toFunctor _)) (hi _) (his (V l))).sigma (fun j => hRl _ (hi _ j))
          fun _ => hs',
      ⟨o, j, o'⟩, ho'⟩
    have := hκ' x.2.2
    have := hRl _ (hi _ x.2.1)
    have := hRl _ (hLκ x.1)
    infer_instance

end SatakeTheory

end
