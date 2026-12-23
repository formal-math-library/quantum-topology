import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DegreePart

/-!
# Parts of the functions in squares

The pullback of functions in two squares beside each other depends on the outer square alone, and
the base of a part of the functions can be replaced by an equivalent one.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main results

* `MainEquivalence.IsDegreePart.of_isEquivalence`: equivalent bases.
* `MainEquivalence.exists_pullFunctions_eq`: squares beside each other.
* `MainEquivalence.keepsCounits_of_isPullback`: strict base changes keep pushforwards.
* `MainEquivalence.bijective_pullbackClass_of_isEquivalence`: classes along equivalences.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

section Functors

variable {𝓐 𝓑 𝓒 𝓐' : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓒] [Category* 𝓐']

/-- Universal arrows from the values of a functor that starts with an equivalence. -/
theorem exists_bijective_of_comp {S : 𝓐 ⥤ 𝓐'} [S.IsEquivalence] {P : 𝓐' ⥤ 𝓑} {L : 𝓑 ⥤ 𝓑}
    {G : 𝓑 ⥤ 𝓒} {F : 𝓐 ⥤ 𝓑} (e : F = S ⋙ P) {c : 𝓑} {V : 𝓒} {w : G.obj c ⟶ V} {M : 𝓐}
    (i : (F ⋙ L).obj M ≅ c)
    (hi : ∀ N, Function.Bijective fun x : N ⟶ M => G.map ((F ⋙ L).map x ≫ i.hom) ≫ w) :
    ∃ (M' : 𝓐') (i' : (P ⋙ L).obj M' ≅ c), ∀ N, Function.Bijective fun x : N ⟶ M' =>
      G.map ((P ⋙ L).map x ≫ i'.hom) ≫ w := by
  subst e
  refine ⟨S.obj M, i, fun N => ?_⟩
  let j := S.objObjPreimageIso N
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_))
    ((G.mapIso ((P ⋙ L).mapIso j)).homFromEquiv.bijective.comp ((hi (S.objPreimage N)).comp
      ((Functor.FullyFaithful.ofFullyFaithful S).homEquiv.symm.bijective.comp
        (j.homFromEquiv (Z := S.obj M)).symm.bijective)))
  simp [Functor.FullyFaithful.homEquiv]

/-- The image of an arrow `F c ⟶ V` in a strict square of functors. -/
def acrossSquare {𝓨 𝓨' 𝓨₁ 𝓨₁' : Type*} [Category* 𝓨] [Category* 𝓨'] [Category* 𝓨₁] [Category* 𝓨₁']
    {F : 𝓨 ⥤ 𝓨'} {F₁ : 𝓨₁ ⥤ 𝓨₁'} {T : 𝓨 ⥤ 𝓨₁} {T' : 𝓨' ⥤ 𝓨₁'} (e : F ⋙ T' = T ⋙ F₁) {c : 𝓨}
    {V : 𝓨'} {V₁ : 𝓨₁'} (v : T'.obj V = V₁) (w : F.obj c ⟶ V) : F₁.obj (T.obj c) ⟶ V₁ :=
  eqToHom (Functor.congr_obj e c).symm ≫ T'.map w ≫ eqToHom v

/-- Images of arrows in strict squares beside each other. -/
theorem exists_acrossSquare_eq {𝓨 𝓨' 𝓨₀ 𝓨₀' 𝓨₁ 𝓨₁' 𝓨₂ 𝓨₂' : Type*} [Category* 𝓨] [Category* 𝓨']
    [Category* 𝓨₀] [Category* 𝓨₀'] [Category* 𝓨₁] [Category* 𝓨₁'] [Category* 𝓨₂] [Category* 𝓨₂']
    {G : 𝓨 ⥤ 𝓨'} {G₀ : 𝓨₀ ⥤ 𝓨₀'} {G₁ : 𝓨₁ ⥤ 𝓨₁'} {G₂ : 𝓨₂ ⥤ 𝓨₂'} {T : 𝓨 ⥤ 𝓨₁} {T' : 𝓨' ⥤ 𝓨₁'}
    {S : 𝓨₁ ⥤ 𝓨₀} {S' : 𝓨₁' ⥤ 𝓨₀'} {T₁ : 𝓨 ⥤ 𝓨₂} {T₁' : 𝓨' ⥤ 𝓨₂'} {S₁ : 𝓨₂ ⥤ 𝓨₀} {S₁' : 𝓨₂' ⥤ 𝓨₀'}
    (e : G ⋙ T' = T ⋙ G₁) (e' : G₁ ⋙ S' = S ⋙ G₀) (e₁ : G ⋙ T₁' = T₁ ⋙ G₂)
    (e₁' : G₂ ⋙ S₁' = S₁ ⋙ G₀) (h' : T' ⋙ S' = T₁' ⋙ S₁') (h : T ⋙ S = T₁ ⋙ S₁) {c : 𝓨} {V : 𝓨'}
    (w : G.obj c ⟶ V) {V₁ : 𝓨₁'} (v : T'.obj V = V₁) {V₀ : 𝓨₀'} (v' : S'.obj V₁ = V₀) {V₂ : 𝓨₂'}
    (v₁ : T₁'.obj V = V₂) (v₁' : S₁'.obj V₂ = V₀) :
    ∃ j : S.obj (T.obj c) ≅ S₁.obj (T₁.obj c), acrossSquare e' v' (acrossSquare e v w) =
      G₀.map j.hom ≫ acrossSquare e₁' v₁' (acrossSquare e₁ v₁ w) := by
  have key := Functor.congr_hom h' w
  simp only [Functor.comp_map] at key
  exact ⟨eqToIso (Functor.congr_obj h c), by simp [acrossSquare, eqToHom_map, key]⟩

end Functors

variable {k : Type u} [Field k] [CharZero k] {Y' Y D D₀ Y₀' Y₀ Y₁' Y₁ Y₂' Y₂ : Prestack k}
  {f : Y' ⟶ Y} {f₀ : Y₀' ⟶ Y₀} {f₁ : Y₁' ⟶ Y₁} {f₂ : Y₂' ⟶ Y₂} {c : qcohHo.obj (op Y)}

/-- **The base of a part** can be replaced by an equivalent one. -/
theorem IsDegreePart.of_isEquivalence {ℓ : SheafClasses Y}
    {w : (sheafPullback f).obj c ⟶ unitSheaf Y'} {p : Y ⟶ D₀} {s : D₀ ⟶ D}
    [(sheafPullback s).IsEquivalence] (hw : IsDegreePart f (p ≫ s) ℓ w) : IsDegreePart f p ℓ w := by
  obtain ⟨M, i, hi⟩ := hw
  exact exists_bijective_of_comp (sheafPullback_comp p s) i hi

/-- **Pullbacks of functions in squares beside each other** depend on the outer square alone. -/
theorem exists_pullFunctions_eq {t' : Y₁' ⟶ Y'} {t : Y₁ ⟶ Y} {s' : Y₀' ⟶ Y₁'} {s : Y₀ ⟶ Y₁}
    {t₁' : Y₂' ⟶ Y'} {t₁ : Y₂ ⟶ Y} {s₁' : Y₀' ⟶ Y₂'} {s₁ : Y₀ ⟶ Y₂} (e : t' ≫ f = f₁ ≫ t)
    (e' : s' ≫ f₁ = f₀ ≫ s) (e₁ : t₁' ≫ f = f₂ ≫ t₁) (e₁' : s₁' ≫ f₂ = f₀ ≫ s₁)
    (h' : s' ≫ t' = s₁' ≫ t₁') (h : s ≫ t = s₁ ≫ t₁) (w : (sheafPullback f).obj c ⟶ unitSheaf Y') :
    ∃ j : (sheafPullback s).obj ((sheafPullback t).obj c) ≅
        (sheafPullback s₁).obj ((sheafPullback t₁).obj c),
      pullFunctions e' (pullFunctions e w) =
        (sheafPullback f₀).map j.hom ≫ pullFunctions e₁' (pullFunctions e₁ w) := by
  have h₀ {A' A B' B : Prestack k} {a : A' ⟶ A} {b : B' ⟶ B} {r' : B' ⟶ A'} {r : B ⟶ A}
      (e : r' ≫ a = b ≫ r) {c : qcohHo.obj (op A)} (w : (sheafPullback a).obj c ⟶ unitSheaf A') :
      pullFunctions e w = acrossSquare (sheafPullback_square e) (sheafPullback_unitSheaf r') w := by
    rw [pullFunctions, acrossSquare]
  simp only [h₀]
  exact exists_acrossSquare_eq _ _ _ _ (sheafPullback_square h') (sheafPullback_square h) w _ _ _ _

/-- **Strict base changes of maps with perfect fibres** keep pushforwards. -/
theorem keepsCounits_of_isPullback (hf : HasPerfectFibres f) {s : Y₁ ⟶ Y}
    (hs : SSet.leftFibrations (Hom.points s)) {t : Y₁' ⟶ Y'}
    (h : IsPullback (Hom.points f₁) (Hom.points t) (Hom.points s) (Hom.points f))
    (w : t ≫ f = f₁ ≫ s) (V : qcohHo.obj (op Y')) :
    KeepsCounits (eqToIso (sheafPullback_square w)) V :=
  keepsCouniversal_eqToIso _ fun _ η hη => couniversal_of_isPullback hf hs h w.symm rfl rfl
    (sheafPullback_square w) η hη

/-- Pullback of classes along an equivalence is bijective. -/
theorem bijective_pullbackClass_of_isEquivalence (f : Y' ⟶ Y) [(sheafPullback f).IsEquivalence] :
    Function.Bijective (pullbackClass f) := by
  refine ⟨fun c d h => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq d
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at h
    exact sheafClass_eq_iff.2 ⟨(sheafPullback f).preimageIso (sheafClass_eq_iff.1 h).some⟩
  · obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    exact ⟨sheafClass ((sheafPullback f).objPreimage (SSet.hoObj x)).as.as,
      (pullbackClass_sheafClass _ _).trans
        (sheafClass_eq_iff.2 ⟨(sheafPullback f).objObjPreimageIso (SSet.hoObj x)⟩)⟩

end MainEquivalence
