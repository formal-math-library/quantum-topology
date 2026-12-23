import Canon.Lemmas.MainEquivalence.Reducible.TransferredValues

/-!
# Values of transfers up to invertible objects

Let `l` be an object with `e' (l ⊗ Y) ≅ Λ (e' Y)` for a functor `Λ`, and `χ 0, χ 1, ..` invertible
objects with `χ (d + 1) ⊗ l ≅ χ d`.  If the products of `χ d` with the sheaves of the words of
degree `d` of a sequence are one object `N`, then the values of transfers at the words are those at
`N`.

## Main definitions and result

* `SatakeTheory.MainEquivalence.endoPowIso`: functors that commute with the powers of an endofunctor.
* `SatakeTheory.MainEquivalence.linePowIso`: powers of `l` cancel in the objects `χ d`.
* `SatakeTheory.MainEquivalence.exists_addEquiv_of_twists`: the values.
-/

universe t w

open CategoryTheory Filter Function Limits MonoidalCategory Opposite Pretriangulated Triangulated
open Triangulated.CompactThick (telescopeMap)

namespace SatakeTheory.MainEquivalence

section Powers

variable {𝒩 𝒮' : Type*} [Category* 𝒩] [Category* 𝒮'] {e' : 𝒮' ⥤ 𝒩} {Λ : 𝒩 ⥤ 𝒩}
  {Λ' : 𝒮' ⥤ 𝒮'}

/-- A functor that commutes with endofunctors commutes with their powers. -/
def endoPowIso (t : Λ' ⋙ e' ≅ e' ⋙ Λ) : ∀ d, endoPow Λ' d ⋙ e' ≅ e' ⋙ endoPow Λ d
  | 0 => Iso.refl _
  | d + 1 => Functor.isoWhiskerLeft (endoPow Λ' d) t ≪≫
      Functor.isoWhiskerRight (endoPowIso t d) Λ

instance instFullEndoPow [Λ.Full] : ∀ d, (endoPow Λ d).Full
  | 0 => inferInstanceAs (𝟭 𝒩).Full
  | n + 1 => have := instFullEndoPow n; inferInstanceAs (endoPow Λ n ⋙ Λ).Full

instance instFaithfulEndoPow [Λ.Faithful] : ∀ d, (endoPow Λ d).Faithful
  | 0 => inferInstanceAs (𝟭 𝒩).Faithful
  | n + 1 => have := instFaithfulEndoPow n; inferInstanceAs (endoPow Λ n ⋙ Λ).Faithful

private theorem map_bijective_of_isos {F : 𝒮' ⥤ 𝒩} {X X' Y Y' : 𝒮'} (i : X ≅ X') (j : Y ≅ Y')
    (h : Bijective (F.map : (X' ⟶ Y') → _)) : Bijective (F.map : (X ⟶ Y) → _) := by
  have h' : (F.map : (X ⟶ Y) → _) =
      (((F.mapIso i).homCongr (F.mapIso j)).symm ∘ F.map) ∘ i.homCongr j := by
    funext f
    simp
  rw [h']
  exact ((Equiv.bijective _).comp h).comp (Equiv.bijective _)

variable [MonoidalCategory 𝒮'] {l : 𝒮'} {χ : ℕ → 𝒮'} (p : ∀ d, χ (d + 1) ⊗ l ≅ χ d)

/-- Powers of `l` cancel in the objects `χ d`. -/
def linePowIso (Y : 𝒮') : ∀ d, χ d ⊗ (endoPow (tensorLeft l) d).obj Y ≅ χ 0 ⊗ Y
  | 0 => Iso.refl _
  | d + 1 => (α_ (χ (d + 1)) l ((endoPow (tensorLeft l) d).obj Y)).symm ≪≫
      whiskerRightIso (p d) _ ≪≫ linePowIso Y d

/-- This is natural. -/
theorem linePowIso_naturality {Y Y' : 𝒮'} (f : Y ⟶ Y') : ∀ d,
    χ d ◁ (endoPow (tensorLeft l) d).map f ≫ (linePowIso p Y' d).hom =
      (linePowIso p Y d).hom ≫ χ 0 ◁ f
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | d + 1 => by
    have h := linePowIso_naturality f d
    change χ (d + 1) ◁ l ◁ (endoPow (tensorLeft l) d).map f ≫ (α_ _ _ _).inv ≫ (p d).hom ▷ _ ≫ _ =
      ((α_ _ _ _).inv ≫ (p d).hom ▷ _ ≫ _) ≫ _
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, h]
    simp

end Powers

variable {𝒥 𝒞 : Type*} [Category.{w} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] {s : TStructure 𝒞}
  {𝒪 : ℕ → ObjectProperty 𝒞} [∀ d, (𝒪 d).IsStableUnderShift ℤ]
  (h𝒪 : ∀ᶠ d in atTop, ∀ F, ∃ (A T : 𝒞) (a : A ⟶ F) (r : F ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk a r δ ∈ distTriang 𝒞 ∧ 𝒪 d T ∧ (𝒪 d).leftOrthogonal A)
  (h𝒪' : ∀ d b T, 𝒪 d T → 𝒪 d ((s.truncGT b).obj T))
  -- the functor to sheaves, its left adjoint, and the Hecke functor
  {𝒮 : Type*} [Category.{w} 𝒮] [Preadditive 𝒮] [HasZeroObject 𝒮] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive] [Pretriangulated 𝒮] [MonoidalCategory 𝒮]
  [HasCoproducts.{t} 𝒮]
  {S : 𝒞 ⥤ 𝒮} [S.CommShift ℤ] [S.IsTriangulated] {e : 𝒮 ⥤ 𝒞} [e.Additive] (adj : e ⊣ S)
  {I V A : 𝒮} [(tensorRight A ⋙ preadditiveCoyoneda.obj (op I)).IsHomological]
  [PreservesColimitsOfShape (Discrete (ULift.{t} ℕ))
    (tensorRight A ⋙ preadditiveCoyoneda.obj (op I))]
  (ν : e ⋙ S ≅ tensorRight A) {W W' : 𝒞 ⥤ 𝒞} {adjW : W ⊣ W'}
  (hW : ∀ᶠ d in atTop, ∀ T, 𝒪 (d + 1) T → 𝒪 d (W'.obj T)) (w : W ⋙ S ≅ S ⋙ tensorLeft V)
  -- words
  {𝔚 : Type*} [Quiver 𝔚] {G : 𝔚 ⥤q 𝒮} {v : 𝔚 → 𝔚} {τ : ∀ a, V ⊗ G.obj a ⟶ G.obj (v a)}
  {μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a))} (hμ : ∀ a, V ◁ adj.unit.app (G.obj a) ≫
    w.inv.app _ ≫ S.map (μ a) = τ a ≫ adj.unit.app (G.obj (v a)))
  {ω : ∀ a, S.obj (e.obj (G.obj a)) ≅ G.obj a ⊗ A}
  (hω : ∀ {a b} (i : a ⟶ b), S.map (e.map (G.map i)) ≫ (ω b).hom = (ω a).hom ≫ G.map i ▷ A)
  (hω' : ∀ a, S.map (μ a) ≫ (ω (v a)).hom =
    w.hom.app _ ≫ V ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫ τ a ▷ A)
  -- the restrictions
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)] [∀ d, Preadditive (ℰ d)] {P : ∀ d, 𝒞 ⥤ ℰ d}
  [∀ d, (P d).Additive] (hP : ∀ᶠ d in atTop, ∀ Y, ∃ T, 𝒪 d T ∧ Nonempty ((P d).obj T ≅ Y) ∧
    ∀ S, 𝒪 d S → ∀ f : (P d).obj S ⟶ (P d).obj T, ∃ g, (P d).map g = f)
  -- the other functor to sheaves
  {𝒩 𝒮' : Type*} [Category* 𝒩] [Preadditive 𝒩] [Category* 𝒮'] [MonoidalCategory 𝒮']
  {e' : 𝒮' ⥤ 𝒩} {G' : 𝔚 ⥤q 𝒮'} {Λ : 𝒩 ⥤ 𝒩} [Λ.Additive] [Λ.Full] [Λ.Faithful] {l : 𝒮'}
  (t : tensorLeft l ⋙ e' ≅ e' ⋙ Λ) {τ' : ∀ a, l ⊗ G'.obj a ⟶ G'.obj (v a)} {E : ℕ → 𝔚 → Prop}
  (T : LeviTransfer e G e' G' adjW μ (fun a => t.inv.app (G'.obj a) ≫ e'.map (τ' a)) 𝒪 P E)
  [∀ d, (T.functor d).Additive]
  -- sequences of words of degree `wt j + n`
  {a : 𝒥 → ℕ → 𝔚} (b : ∀ j n, v (a j n) ⟶ a j (n + 1)) {wt : 𝒥 → ℕ}
  (hE : ∀ j, ∀ᶠ n in atTop, E (wt j + n) (a j n))
  (hE' : ∀ j, ∀ᶠ n in atTop, E (wt j + n + 1) (v (a j n))) {j₀ : 𝒥} (hj₀ : wt j₀ = 0)
  -- they are the objects `N j` up to the lines `χ`
  {χ : ℕ → 𝒮'} [∀ d, (tensorLeft (χ d)).IsEquivalence] (p : ∀ d, χ (d + 1) ⊗ l ≅ χ d)
  {N : 𝒥 → 𝒮'} (u : ∀ j {n d}, wt j + n = d → (χ d ⊗ G'.obj (a j n) ≅ N j))
  (hu : ∀ j {n d} (h : wt j + n = d), χ (d + 1) ◁ (τ' (a j n) ≫ G'.map (b j n)) ≫
    (u j (n := n + 1) (d := d + 1) (congrArg (· + 1) h)).hom =
      (α_ _ _ _).inv ≫ (p d).hom ▷ _ ≫ (u j h).hom)
  {Λ₀ : 𝒩 ⥤ 𝒩} [Λ₀.Additive] [Λ₀.Full] [Λ₀.Faithful]
  (t₀ : tensorLeft (χ 0) ⋙ e' ≅ e' ⋙ Λ₀)
  -- lines of degree `d`
  {Q : ℕ → 𝒮} [∀ d, (tensorLeft (Q d)).CommShift ℤ] [∀ d, (tensorLeft (Q d)).IsTriangulated]
  (κ : ∀ d, Q d ⟶ Q (d + 1) ⊗ V) {q : ∀ d, I ⟶ Q d ⊗ G.obj (a j₀ d)}
  (hq : ∀ d, q d ≫ κ d ▷ _ ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ (τ _ ≫ G.map (b j₀ d)) = q (d + 1))
  (hS : ∀ b, ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A →
    ∀ f : I ⟶ Q d ⊗ S.obj A, f = 0)
  (hS' : ∀ b, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T →
    Bijective fun f : G.obj (a j₀ d) ⟶ S.obj T => q d ≫ Q d ◁ f)
  -- direct images
  {F : 𝒮 ⥤ 𝒮'} [F.Monoidal] {R : 𝒮' ⥤ 𝒮} (aR : F ⊣ R) {ε : ∀ d, F.obj (Q d) ⟶ χ d}
  {Φ : ∀ a, F.obj (G.obj a) ⟶ G'.obj a}
  (hΦ : ∀ {a b} (i : a ⟶ b), F.map (G.map i) ≫ Φ b = Φ a ≫ G'.map i)
  (hM : ∀ j, ∃ (Y : 𝒮) (y : _ ⟶ Y) (δ : _) (φ : Y ⟶ R.obj (N j)),
    Triangle.mk (telescopeMap.{t} (fun n => Q (wt j + n) ⊗ G.obj (a j n)) fun n =>
      κ (wt j + n) ▷ G.obj (a j n) ≫ (α_ _ _ _).hom ≫ Q (wt j + n + 1) ◁ (τ _ ≫ G.map (b j n)))
        y δ ∈ distTriang 𝒮 ∧
    (∀ n, Sigma.ι (fun n : ULift.{t} ℕ => Q (wt j + n.down) ⊗ G.obj (a j n.down)) ⟨n⟩ ≫ y ≫ φ =
      aR.homEquiv _ _ (Functor.OplaxMonoidal.δ F _ _ ≫ (ε (wt j + n) ⊗ₘ Φ (a j n)) ≫
        (u j (Eq.refl (wt j + n))).hom)) ∧ Bijective fun v : I ⟶ Y ⊗ A => v ≫ φ ▷ A)

include h𝒪 h𝒪' ν hW hμ hω hω' hP hE hE' hj₀ hu t₀ hq hS hS' hΦ hM in
/-- **Values of twisted words.** -/
theorem exists_addEquiv_of_twists
    (h : ∀ j, ∃ b' : ℤ, ∀ᶠ n in atTop, s.le b' (e.obj (G.obj (a j n))))
    (h' : ∀ j, ∀ᶠ d in atTop, ∀ n, wt j + n = d → Bijective
      ((T.functor d).map : (e'.obj (G'.obj (a j₀ d)) ⟶ e'.obj (G'.obj (a j n))) → _)) :
    ∃ θ : ∀ j, (e'.obj (N j₀) ⟶ e'.obj (N j)) ≃+ (e.obj I ⟶ e.obj (R.obj (N j))),
      ∀ {j j' : 𝒥} (f : N j ⟶ N j'), (∃ᶠ d in atTop,
        ∀ n n' (h : wt j + n = d) (h' : wt j' + n' = d), ∃ i : a j n ⟶ a j' n',
          χ d ◁ G'.map i ≫ (u j' h').hom = (u j h).hom ≫ f) →
        ∀ x, θ j' (x ≫ e'.map f) = θ j x ≫ e.map (R.map f) := by
  let Z (j : 𝒥) : 𝒮' := (tensorLeft (χ 0)).objPreimage (N j)
  let z (j : 𝒥) : χ 0 ⊗ Z j ≅ N j := (tensorLeft (χ 0)).objObjPreimageIso (N j)
  let ψ₀ (j : 𝒥) {n d : ℕ} (h : wt j + n = d) :
      (endoPow (tensorLeft l) d).obj (Z j) ≅ G'.obj (a j n) :=
    (tensorLeft (χ d)).preimageIso (linePowIso p (Z j) d ≪≫ z j ≪≫ (u j h).symm)
  have hψ₀ (j : 𝒥) {n d : ℕ} (h : wt j + n = d) :
      χ d ◁ (ψ₀ j h).hom = (linePowIso p (Z j) d).hom ≫ (z j).hom ≫ (u j h).inv :=
    (tensorLeft (χ d)).map_preimage _
  have key (j : 𝒥) {n d : ℕ} (h : wt j + n = d) :
      (ψ₀ j (n := n + 1) (d := d + 1) (congrArg (· + 1) h)).hom =
        l ◁ (ψ₀ j h).hom ≫ τ' (a j n) ≫ G'.map (b j n) := by
    refine (tensorLeft (χ (d + 1))).map_injective ((hψ₀ j _).trans ?_)
    rw [← Category.assoc, Iso.comp_inv_eq]
    change _ = χ (d + 1) ◁ (l ◁ (ψ₀ j h).hom ≫ _) ≫ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hu j h,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, reassoc_of% hψ₀ j h]
    rw [Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  let ψ (j : 𝒥) {n d : ℕ} (h : wt j + n = d) :
      (endoPow Λ d).obj (e'.obj (Z j)) ≅ e'.obj (G'.obj (a j n)) :=
    ((endoPowIso t d).app (Z j)).symm ≪≫ e'.mapIso (ψ₀ j h)
  have hψ (j : 𝒥) {n d : ℕ} (h : wt j + n = d) :
      (ψ j (n := n + 1) (d := d + 1) (congrArg (· + 1) h)).hom = Λ.map (ψ j h).hom ≫
        (t.inv.app (G'.obj (a j n)) ≫ e'.map (τ' (a j n))) ≫ e'.map (G'.map (b j n)) := by
    have ht : Λ.map (e'.map (ψ₀ j h).hom) ≫ t.inv.app _ = t.inv.app _ ≫ e'.map (l ◁ _) :=
      t.inv.naturality (ψ₀ j h).hom
    change (Λ.map _ ≫ t.inv.app _) ≫ e'.map _ = Λ.map (_ ≫ e'.map _) ≫ _
    rw [key j h, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, Category.assoc, reassoc_of% ht]
    rfl
  have hψ' (j : 𝒥) : ∀ᶠ d in atTop, Bijective
      ((endoPow Λ d ⋙ T.functor d).map : (e'.obj (Z j₀) ⟶ e'.obj (Z j)) → _) := by
    refine ((h' j).and (eventually_ge_atTop (wt j))).mono fun d ⟨hd, hd'⟩ => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd'
    exact (map_bijective_of_isos (ψ j₀ (n := wt j + n) (d := wt j + n) (by rw [hj₀, zero_add]))
      (ψ j rfl) (hd n rfl)).comp ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _)
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_transfer h𝒪 h𝒪' adj ν hW w hμ hω hω' hP T b
    (Z := fun j => e'.obj (Z j)) ψ hψ hE hE' hj₀ κ hq hS hS'
    (ρ := fun j {n d} h => aR.homEquiv _ _ (Functor.OplaxMonoidal.δ F _ _ ≫
      (ε d ⊗ₘ Φ (a j n)) ≫ (u j h).hom)) hM h hψ'
  -- the line `χ 0`
  let r (j : 𝒥) : Λ₀.obj (e'.obj (Z j)) ≅ e'.obj (N j) := (t₀.app (Z j)).symm ≪≫ e'.mapIso (z j)
  let c (j : 𝒥) : (e'.obj (Z j₀) ⟶ e'.obj (Z j)) ≃+ (e'.obj (N j₀) ⟶ e'.obj (N j)) :=
    { (Functor.FullyFaithful.ofFullyFaithful Λ₀).homEquiv.trans ((r j₀).homCongr (r j)) with
      map_add' := fun f g => by
        simp [Functor.FullyFaithful.homEquiv] }
  refine ⟨fun j => (c j).symm.trans (θ j), fun {j j'} f hf x => ?_⟩
  obtain ⟨g, rfl⟩ := (c j).surjective x
  obtain ⟨f₀, hf₀⟩ := (tensorLeft (χ 0)).map_surjective ((z j).hom ≫ f ≫ (z j').inv)
  replace hf₀ : χ 0 ◁ f₀ ≫ (z j').hom = (z j).hom ≫ f := by
    rw [show χ 0 ◁ f₀ = _ from hf₀]
    simp
  have h₁ : c j g ≫ e'.map f = c j' (g ≫ e'.map f₀) := by
    have h₂ : Λ₀.map (e'.map f₀) ≫ t₀.inv.app _ = t₀.inv.app _ ≫ e'.map (χ 0 ◁ f₀) :=
      t₀.inv.naturality f₀
    change ((r j₀).inv ≫ Λ₀.map g ≫ t₀.inv.app _ ≫ e'.map (z j).hom) ≫ _ =
      (r j₀).inv ≫ Λ₀.map (g ≫ _) ≫ t₀.inv.app _ ≫ e'.map (z j').hom
    simp only [Functor.map_comp, Category.assoc, reassoc_of% h₂]
    rw [← Functor.map_comp, ← Functor.map_comp, hf₀]
  rw [h₁]
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  refine hθ (e'.map f₀) (R.map f) (hf.mono fun d hd n n' h₂ h₃ => ?_) g
  obtain ⟨i, hi⟩ := hd n n' h₂ h₃
  refine ⟨i, ?_, ?_⟩
  · have h₄ : (ψ₀ j h₂).hom ≫ G'.map i =
        (endoPow (tensorLeft l) d).map f₀ ≫ (ψ₀ j' h₃).hom := by
      refine (tensorLeft (χ d)).map_injective ?_
      change χ d ◁ (_ ≫ _) = χ d ◁ (_ ≫ _)
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, hψ₀, hψ₀,
        reassoc_of% linePowIso_naturality p f₀, reassoc_of% hf₀, ← cancel_mono (u j' h₃).hom]
      simp [hi]
    have h₅ : (endoPow Λ d).map (e'.map f₀) ≫ (endoPowIso t d).inv.app _ =
      (endoPowIso t d).inv.app _ ≫ e'.map ((endoPow (tensorLeft l) d).map f₀) :=
        (endoPowIso t d).inv.naturality f₀
    change (_ ≫ e'.map _) ≫ _ = _ ≫ (endoPowIso t d).inv.app _ ≫ _
    rw [reassoc_of% h₅, Category.assoc, ← Functor.map_comp, h₄]
    simp
  · rw [← aR.homEquiv_naturality_left, ← aR.homEquiv_naturality_right]
    refine congrArg _ ?_
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, Category.assoc, Category.assoc, ← hi,
      tensorHom_def', tensorHom_def', Category.assoc, Category.assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hΦ]

end SatakeTheory.MainEquivalence
