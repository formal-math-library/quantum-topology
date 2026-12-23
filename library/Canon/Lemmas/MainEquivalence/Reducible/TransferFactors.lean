import Canon.Lemmas.MainEquivalence.Reducible.WordTransfers

/-!
# Transfers of words with a fixed factor

## Main results

* `SatakeTheory.MainEquivalence.LeviTransfer.comap`: transfers for other sheaves of words.
* `SatakeTheory.MainEquivalence.LeviTransfer.exists_of_factor`: a fixed factor of all words.
* `SatakeTheory.MainEquivalence.WordMaps.IsoAlong.exists_leviTransfer`: transfers from maps that begin
  at other objects.
* `CategoryTheory.Adjunction.map_unit_comp_map`: actions on the values of a left adjoint.
-/

open CategoryTheory Function MonoidalCategory

namespace SatakeTheory.MainEquivalence.LeviTransfer

variable {𝔚 𝒞 𝒮 𝒩 𝒮' : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒮] [Category* 𝒩] [Category* 𝒮']
  {e : 𝒮 ⥤ 𝒞} {G : 𝔚 ⥤q 𝒮} {e' : 𝒮' ⥤ 𝒩} {G' : 𝔚 ⥤q 𝒮'} {v : 𝔚 → 𝔚} {W W' : 𝒞 ⥤ 𝒞} {adjW : W ⊣ W'}
  {μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a))} {Λ : 𝒩 ⥤ 𝒩}
  {μ' : ∀ a, Λ.obj (e'.obj (G'.obj a)) ⟶ e'.obj (G'.obj (v a))} {𝒪 : ℕ → ObjectProperty 𝒞}
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)] {P : ∀ d, 𝒞 ⥤ ℰ d} {E : ℕ → 𝔚 → Prop}

/-- **Transfers for other sheaves of words**, from isomorphisms of their values with the values of a
functor `C`. -/
def comap {𝒩₁ 𝒮₁ : Type*} [Category* 𝒩₁] [Category* 𝒮₁] {e₁ : 𝒮₁ ⥤ 𝒩₁} {G₁ : 𝔚 ⥤q 𝒮₁} {Λ₁ : 𝒩₁ ⥤ 𝒩₁}
    {μ₁ : ∀ a, Λ₁.obj (e₁.obj (G₁.obj a)) ⟶ e₁.obj (G₁.obj (v a))}
    (T : LeviTransfer e G e' G' adjW μ μ' 𝒪 P E) (C : 𝒩₁ ⥤ 𝒩) (γ : Λ₁ ⋙ C ≅ C ⋙ Λ)
    (i : ∀ a, C.obj (e₁.obj (G₁.obj a)) ≅ e'.obj (G'.obj a))
    (hi : ∀ {a b} (f : a ⟶ b), C.map (e₁.map (G₁.map f)) ≫ (i b).hom =
      (i a).hom ≫ e'.map (G'.map f))
    (hi' : ∀ a, C.map (μ₁ a) ≫ (i (v a)).hom = γ.hom.app _ ≫ Λ.map (i a).hom ≫ μ' a) :
    LeviTransfer e G e₁ G₁ adjW μ μ₁ 𝒪 P E where
  functor d := C ⋙ T.functor d
  step d {Y _} r := T.step d (Y := C.obj Y) ((T.functor (d + 1)).map (γ.inv.app Y) ≫ r)
  step_comp d {Y Y' _} hT f r := by
    have h : Λ.map (C.map f) ≫ γ.inv.app Y' = γ.inv.app Y ≫ C.map (Λ₁.map f) := γ.inv.naturality f
    change T.step d ((T.functor (d + 1)).map (γ.inv.app Y) ≫
      (T.functor (d + 1)).map (C.map (Λ₁.map f)) ≫ r) = (T.functor d).map (C.map f) ≫ _
    rw [← T.step_comp d hT, ← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc]
  value d a {_} r := (T.functor d).map (i a).hom ≫ T.value d a r
  isDualPair {d a} h := by
    refine ⟨fun {Y} hY => ?_, fun hT hT' r f => ?_⟩
    · exact (((T.functor d).mapIso (i a)).symm.homFromEquiv (Z := (P d).obj Y)).bijective.comp
        ((T.isDualPair h).bijective hY)
    · exact (congrArg (_ ≫ ·) ((T.isDualPair h).map_comp hT hT' r f)).trans
        (Category.assoc _ _ _).symm
  value_map {d a b} h h' f {_} hT r := by
    change _ = (T.functor d).map (C.map _) ≫ _
    rw [T.value_map h h' f hT r, ← Functor.map_comp_assoc, ← hi, Functor.map_comp_assoc]
  value_step {d a} h h' {_} hT r := by
    change _ = T.step d (_ ≫ (T.functor (d + 1)).map (C.map _) ≫ _)
    rw [T.value_step h h' hT r, ← T.step_comp d hT, ← Functor.map_comp_assoc _ (C.map _), hi',
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]

variable [MonoidalCategory 𝒮'] {K : 𝔚 ⥤q 𝒮'} {l D D' : 𝒮'} {τ : ∀ a, l ⊗ K.obj a ⟶ K.obj (v a)}

/-- **A fixed factor of all words**: if products with `D'` act on the values of `e'`, the words with
the factor `D ⊗ D'` have transfers if and only if those with the factor `D` do. -/
theorem exists_of_factor (s : tensorLeft l ⋙ e' ≅ e' ⋙ Λ) (C : 𝒩 ≌ 𝒩)
    (h : tensorRight D' ⋙ e' ≅ e' ⋙ C.functor)
    (T : LeviTransfer e G e' (K ⋙q (tensorRight (D ⊗ D')).toPrefunctor) adjW μ
      (fun a => s.inv.app _ ≫ e'.map ((α_ _ _ _).inv ≫ τ a ▷ _)) 𝒪 P E) :
    ∃ (Λ₁ : 𝒩 ⥤ 𝒩) (s' : tensorLeft l ⋙ e' ≅ e' ⋙ Λ₁)
      (T' : LeviTransfer e G e' (K ⋙q (tensorRight D).toPrefunctor) adjW μ
        (fun a => s'.inv.app _ ≫ e'.map ((α_ _ _ _).inv ≫ τ a ▷ _)) 𝒪 P E),
      Λ₁ = C.functor ⋙ Λ ⋙ C.inverse ∧ T'.functor = fun d => C.functor ⋙ T.functor d := by
  let Λ₁ := C.functor ⋙ Λ ⋙ C.inverse
  let γ : Λ₁ ⋙ C.functor ≅ C.functor ⋙ Λ := Functor.isoWhiskerLeft (C.functor ⋙ Λ) C.counitIso
  let p : tensorLeft l ⋙ tensorRight D' ⋙ e' ≅ (tensorRight D' ⋙ e') ⋙ Λ :=
    NatIso.ofComponents (fun Z => e'.mapIso (α_ l Z D') ≪≫ s.app (Z ⊗ D')) fun {Z Z'} f => by
      have h : e'.map (l ◁ f ▷ D') ≫ s.hom.app _ = s.hom.app _ ≫ Λ.map (e'.map (f ▷ D')) :=
        s.hom.naturality (f ▷ D')
      change e'.map ((l ◁ f) ▷ D') ≫ e'.map _ ≫ s.hom.app _ = (e'.map _ ≫ s.hom.app _) ≫ Λ.map _
      rw [Category.assoc]
      erw [← h]
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, associator_naturality_middle]
  let s₁ : (tensorLeft l ⋙ e') ⋙ C.functor ≅ (e' ⋙ Λ₁) ⋙ C.functor :=
    (Functor.isoWhiskerLeft (tensorLeft l) h.symm :) ≪≫ p ≪≫ (Functor.isoWhiskerRight h Λ :) ≪≫
      (Functor.isoWhiskerLeft e' γ.symm :)
  let s' : tensorLeft l ⋙ e' ≅ e' ⋙ Λ₁ := Functor.fullyFaithfulCancelRight C.functor s₁
  have hs' (Z) : C.functor.map (s'.inv.app Z) = s₁.inv.app Z := by
    simp [s']
  have key {A B : 𝒮'} (t : l ⊗ A ⟶ B) :
      C.functor.map (s'.inv.app (A ⊗ D) ≫ e'.map ((α_ l A D).inv ≫ t ▷ D)) ≫
        h.inv.app (B ⊗ D) ≫ e'.map (α_ B D D').hom =
      γ.hom.app (e'.obj (A ⊗ D)) ≫ Λ.map (h.inv.app (A ⊗ D) ≫ e'.map (α_ A D D').hom) ≫
        s.inv.app (A ⊗ D ⊗ D') ≫ e'.map ((α_ l A (D ⊗ D')).inv ≫ t ▷ (D ⊗ D')) := by
    have h₁ {Z Z' : 𝒮'} (f : Z ⟶ Z') : C.functor.map (e'.map f) ≫ h.inv.app Z' =
        h.inv.app Z ≫ e'.map (f ▷ D') := h.inv.naturality f
    have h₂ {Z Z' : 𝒮'} (f : Z ⟶ Z') : Λ.map (e'.map f) ≫ s.inv.app Z' =
        s.inv.app Z ≫ e'.map (l ◁ f) := s.inv.naturality f
    have h₃ (Z : 𝒮') : s₁.inv.app Z = γ.hom.app (e'.obj Z) ≫ Λ.map (h.inv.app Z) ≫
        s.inv.app (Z ⊗ D') ≫ e'.map (α_ l Z D').inv ≫ h.hom.app (l ⊗ Z) := by
      simp [s₁, p]
    rw [Functor.map_comp, hs', h₃]
    simp only [Category.assoc, reassoc_of% h₁, Functor.map_comp Λ, reassoc_of% h₂]
    simp only [← Functor.map_comp]
    congr 4
    simp
  refine ⟨Λ₁, s', T.comap C.functor γ (fun a => (h.app _).symm ≪≫ e'.mapIso (α_ (K.obj a) D D'))
    (fun {a b} f => ?_) fun a => ?_, rfl, rfl⟩
  · have h₁ : C.functor.map (e'.map (K.map f ▷ D)) ≫ h.inv.app _ =
        h.inv.app _ ≫ e'.map ((K.map f ▷ D) ▷ D') := h.inv.naturality (K.map f ▷ D)
    change C.functor.map (e'.map (K.map f ▷ D)) ≫ h.inv.app _ ≫ e'.map _ =
      (h.inv.app _ ≫ e'.map _) ≫ e'.map (K.map f ▷ (D ⊗ D'))
    rw [reassoc_of% h₁, ← Functor.map_comp, Category.assoc, ← Functor.map_comp]
    simp
  · exact key (τ a)

end SatakeTheory.MainEquivalence.LeviTransfer

namespace SatakeTheory.MainEquivalence.WordMaps.IsoAlong

variable {𝔚 𝒞 𝒩 𝒮 𝒮' : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] [Category* 𝒮] [Category* 𝒮']
  [MonoidalCategory 𝒮'] {v : 𝔚 → 𝔚} {W W' : 𝒞 ⥤ 𝒞} {Λ Λ' : 𝒩 ⥤ 𝒩} {A : WordMaps 𝔚 v W'}
  {B : WordMaps 𝔚 v Λ'} {J : ℕ → 𝒞 ⥤ 𝒩} {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d}
  {𝒪 : ℕ → ObjectProperty 𝒞} {E E' : ℕ → 𝔚 → Prop} {e : 𝒮 ⥤ 𝒞} {G : 𝔚 ⥤q 𝒮} {adjW : W ⊣ W'}
  {μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a))} {e' : 𝒮' ⥤ 𝒩} {K : 𝔚 ⥤q 𝒮'}
  {adjΛ : Λ ⊣ Λ'} {l D D' : 𝒮'} {t : ∀ a, l ⊗ K.obj a ⟶ K.obj (v a)}
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)]

/-- **Transfers from maps that begin at other objects**: let the maps from words be those of `A` and
those of `B`, the second ones for a sheaf with a further factor `D'` that acts on the values. -/
theorem exists_leviTransfer [Preadditive 𝒩] [Limits.HasBinaryProducts 𝒩] [Λ'.IsEquivalence]
    [∀ d, Preadditive (ℰ d)] (θ : IsoAlong A B J τ 𝒪 E)
    (φ : A.Map (ofSheaves e G adjW μ)) (hφ : ∀ a T, Bijective (φ.app (a := a) (T := T)))
    (s : tensorLeft l ⋙ e' ≅ e' ⋙ Λ)
    (ψ : B.Map (ofSheaves e' (K ⋙q (tensorRight (D ⊗ D')).toPrefunctor) adjΛ
      fun a => s.inv.app _ ≫ e'.map ((α_ _ _ _).inv ≫ t a ▷ _)))
    (hψ : ∀ a T, Bijective (ψ.app (a := a) (T := T))) (C : 𝒩 ≌ 𝒩)
    (h : tensorRight D' ⋙ e' ≅ e' ⋙ C.functor) (hW : ∀ {d T}, 𝒪 (d + 1) T → 𝒪 d (W'.obj T))
    (R : ∀ d, 𝒩 ⥤ ℰ d) [∀ d, (R d).Additive] (S : ∀ d, ℰ (d + 1) ⥤ ℰ d)
    (σ : ∀ d, Λ' ⋙ R d ≅ R (d + 1) ⋙ S d) (hE : ∀ {d a}, E' d a → E d a)
    (hR : ∀ {d a}, E' d a → ∀ Y, Bijective ((R d).map : (e'.obj (K.obj a ⊗ D ⊗ D') ⟶ Y) → _)) :
    ∃ (Λ₁ : 𝒩 ⥤ 𝒩) (s' : tensorLeft l ⋙ e' ≅ e' ⋙ Λ₁)
      (T : LeviTransfer e G e' (K ⋙q (tensorRight D).toPrefunctor) adjW μ
        (fun a => s'.inv.app _ ≫ e'.map ((α_ _ _ _).inv ≫ t a ▷ _)) 𝒪 (fun d => J d ⋙ R d) E'),
      Λ₁.Additive ∧ Λ₁.IsEquivalence ∧ (∀ d, (T.functor d).Additive) ∧
        ∀ {d a}, E' d a → ∀ Y, Bijective ((T.functor d).map : (e'.obj (K.obj a ⊗ D) ⟶ Y) → _) := by
  obtain ⟨Λ₁, s', T, hΛ, hT⟩ := LeviTransfer.exists_of_factor s C h (((θ.mono hE).trans
    (φ.toIso fun _ _ _ => hφ _ _).symm (ψ.toIso fun _ _ _ => hψ _ _)).leviTransfer hW R hR S σ)
  have : Λ.IsEquivalence := adjΛ.isEquivalence_left_of_isEquivalence_right
  have : Λ₁.IsEquivalence := by rw [hΛ]; infer_instance
  have := C.functor.additive_of_preserves_binary_products
  refine ⟨Λ₁, s', T, Λ₁.additive_of_preserves_binary_products, inferInstance,
    fun d => (congrFun hT d).symm ▸ inferInstanceAs (C.functor ⋙ R d).Additive,
    fun {d a} ha Y => ?_⟩
  let i : C.functor.obj (e'.obj (K.obj a ⊗ D)) ≅ e'.obj (K.obj a ⊗ D ⊗ D') :=
    (h.app _).symm ≪≫ e'.mapIso (α_ _ _ _)
  have key : ((R d).map : (C.functor.obj (e'.obj (K.obj a ⊗ D)) ⟶ C.functor.obj Y) → _) =
      ((R d).mapIso i).homFromEquiv.symm ∘ (R d).map ∘ i.homFromEquiv :=
    funext fun f => by simp [← Functor.map_comp]
  have h₁ : Bijective ((R d).map : (C.functor.obj (e'.obj (K.obj a ⊗ D)) ⟶ C.functor.obj Y) → _) :=
    key ▸ (Equiv.bijective _).comp ((hR ha _).comp (Equiv.bijective _))
  rw [hT]
  exact h₁.comp (C.fullyFaithfulFunctor.map_bijective _ _)

end SatakeTheory.MainEquivalence.WordMaps.IsoAlong

/-- Actions on the values of a left adjoint that agree with the unit also do so for the maps to
further objects. -/
theorem CategoryTheory.Adjunction.map_unit_comp_map {𝒮 𝒞 : Type*} [Category* 𝒮] [Category* 𝒞]
    {e : 𝒮 ⥤ 𝒞} {S : 𝒞 ⥤ 𝒮} (adj : e ⊣ S) {T : 𝒮 ⥤ 𝒮} {W : 𝒞 ⥤ 𝒞} (w : W ⋙ S ≅ S ⋙ T)
    (s : T ⋙ e ≅ e ⋙ W)
    (h : ∀ Z, T.map (adj.unit.app Z) ≫ w.inv.app _ = adj.unit.app _ ≫ S.map (s.hom.app Z))
    {Z Z' : 𝒮} (a : T.obj Z ⟶ Z') :
    T.map (adj.unit.app Z) ≫ w.inv.app _ ≫ S.map (s.inv.app Z ≫ e.map a) =
      a ≫ adj.unit.app Z' := by
  rw [← Category.assoc, h, Category.assoc, ← S.map_comp, Iso.hom_inv_id_app_assoc]
  exact (adj.unit.naturality a).symm
