import Canon.Lemmas.MainEquivalence.Reducible.WeightedTelescopes
import Canon.MainEquivalence.LeviTransfer

/-!
# Values of transfers

Let `e ⊣ S` be functors and `M` an object whose value is that at the colimit of a sequence of
products `Q (w + n) ⊗ G (a n)` with the sheaves of words.  If the maps from `e (G (a n))` to deep
objects are, by a transfer, those from restrictions of one object `Z`, then the maps from `e I` to
`e M` are the maps from an object `z` to `Z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_addEquiv_of_transfer`: the values.
-/

universe t w

open CategoryTheory Filter Function Limits MonoidalCategory Opposite Pretriangulated Triangulated
open Triangulated.CompactThick (telescopeMap)

namespace SatakeTheory.MainEquivalence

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
  {𝒩 𝒮' : Type*} [Category* 𝒩] [Preadditive 𝒩] [Category* 𝒮'] {e' : 𝒮' ⥤ 𝒩} {G' : 𝔚 ⥤q 𝒮'}
  {Λ : 𝒩 ⥤ 𝒩} [Λ.Additive] {μ' : ∀ a, Λ.obj (e'.obj (G'.obj a)) ⟶ e'.obj (G'.obj (v a))}
  {E : ℕ → 𝔚 → Prop} (T : LeviTransfer e G e' G' adjW μ μ' 𝒪 P E) [∀ d, (T.functor d).Additive]
  -- sequences of words of degree `wt j + n`
  {a : 𝒥 → ℕ → 𝔚} (b : ∀ j n, v (a j n) ⟶ a j (n + 1)) {wt : 𝒥 → ℕ} {Z : 𝒥 → 𝒩}
  (ψ : ∀ j {n d}, wt j + n = d → ((endoPow Λ d).obj (Z j) ≅ e'.obj (G'.obj (a j n))))
  (hψ : ∀ j {n d} (h : wt j + n = d), (ψ j (n := n + 1) (d := d + 1) (congrArg (· + 1) h)).hom =
    Λ.map (ψ j h).hom ≫ μ' (a j n) ≫ e'.map (G'.map (b j n)))
  (hE : ∀ j, ∀ᶠ n in atTop, E (wt j + n) (a j n))
  (hE' : ∀ j, ∀ᶠ n in atTop, E (wt j + n + 1) (v (a j n))) {j₀ : 𝒥} (hj₀ : wt j₀ = 0)
  -- lines of degree `d`
  {Q : ℕ → 𝒮} [∀ d, (tensorLeft (Q d)).CommShift ℤ] [∀ d, (tensorLeft (Q d)).IsTriangulated]
  (κ : ∀ d, Q d ⟶ Q (d + 1) ⊗ V) {q : ∀ d, I ⟶ Q d ⊗ G.obj (a j₀ d)}
  (hq : ∀ d, q d ≫ κ d ▷ _ ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ (τ _ ≫ G.map (b j₀ d)) = q (d + 1))
  (hS : ∀ b, ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A →
    ∀ f : I ⟶ Q d ⊗ S.obj A, f = 0)
  (hS' : ∀ b, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T →
    Bijective fun f : G.obj (a j₀ d) ⟶ S.obj T => q d ≫ Q d ◁ f)
  {M : 𝒥 → 𝒮} {ρ : ∀ j {n d}, wt j + n = d → (Q d ⊗ G.obj (a j n) ⟶ M j)}
  (hM : ∀ j, ∃ (Y : 𝒮) (y : _ ⟶ Y) (δ : _) (φ : Y ⟶ M j),
    Triangle.mk (telescopeMap.{t} (fun n => Q (wt j + n) ⊗ G.obj (a j n)) fun n =>
      κ (wt j + n) ▷ G.obj (a j n) ≫ (α_ _ _ _).hom ≫ Q (wt j + n + 1) ◁ (τ _ ≫ G.map (b j n)))
        y δ ∈ distTriang 𝒮 ∧
    (∀ n, Sigma.ι (fun n : ULift.{t} ℕ => Q (wt j + n.down) ⊗ G.obj (a j n.down)) ⟨n⟩ ≫ y ≫ φ =
      ρ j (Eq.refl (wt j + n))) ∧ Bijective fun v : I ⟶ Y ⊗ A => v ≫ φ ▷ A)

include h𝒪 h𝒪' ν hW hμ hω hω' hP hψ hE hE' hj₀ hq hS hS' hM in
/-- **Values of transfers.** -/
theorem exists_addEquiv_of_transfer
    (h : ∀ j, ∃ b' : ℤ, ∀ᶠ n in atTop, s.le b' (e.obj (G.obj (a j n))))
    (h' : ∀ j, ∀ᶠ d in atTop, Bijective ((endoPow Λ d ⋙ T.functor d).map : (Z j₀ ⟶ Z j) → _)) :
    ∃ θ : ∀ j, (Z j₀ ⟶ Z j) ≃+ (e.obj I ⟶ e.obj (M j)),
      ∀ {j j' : 𝒥} (f : Z j ⟶ Z j') (f' : M j ⟶ M j'), (∃ᶠ d in atTop,
        ∀ n n' (h : wt j + n = d) (h' : wt j' + n' = d), ∃ i : a j n ⟶ a j' n',
          (ψ j h).hom ≫ e'.map (G'.map i) = (endoPow Λ d).map f ≫ (ψ j' h').hom ∧
            Q d ◁ G.map i ≫ ρ j' h' = ρ j h ≫ f') → ∀ x, θ j' (x ≫ f) = θ j x ≫ e.map f' := by
  have hE (j) : ∀ᶠ d in atTop, ∀ n, wt j + n = d → E d (a j n) ∧ E (d + 1) (v (a j n)) ∧
      E (d + 1) (a j (n + 1)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hE j).and (hE' j))
    refine eventually_atTop.2 ⟨wt j + N, fun d hd n hn => ?_⟩
    subst hn
    exact ⟨(hN n (by omega)).1, (hN n (by omega)).2, (hN (n + 1) (by omega)).1⟩
  let c (j : 𝒥) {n d : ℕ} (h : wt j + n = d) {Y : 𝒞} (r : e.obj (G.obj (a j n)) ⟶ Y) :
      (endoPow Λ d ⋙ T.functor d).obj (Z j) ⟶ (P d).obj Y :=
    (T.functor d).map (ψ j h).hom ≫ T.value d (a j n) r
  have hc (j : 𝒥) {n d : ℕ} (h : wt j + n = d) (h₁ : E d (a j n)) :
      IsDualPair (𝒪 d) (P d) (c j h) := by
    refine ⟨fun {Y} hY => ?_, fun hT hT' r f => ?_⟩
    · exact (((T.functor d).mapIso (ψ j h)).symm.homFromEquiv (Z := (P d).obj Y)).bijective.comp
        ((T.isDualPair h₁).bijective hY)
    · exact (congrArg (_ ≫ ·) ((T.isDualPair h₁).map_comp hT hT' r f)).trans
        (Category.assoc _ _ _).symm
  have hc' (j : 𝒥) {n d : ℕ} (h : wt j + n = d) (h₁ : E d (a j n)) (h₂ : E (d + 1) (v (a j n)))
      (h₃ : E (d + 1) (a j (n + 1))) {Y : 𝒞} (hY : 𝒪 (d + 1) Y)
      (r : e.obj (G.obj (a j (n + 1))) ⟶ Y) :
      c j h (adjW.homEquiv _ _ ((μ (a j n) ≫ e.map (G.map (b j n))) ≫ r)) =
        T.step d (Y := (endoPow Λ d).obj (Z j)) (c j (n := n + 1) (congrArg (· + 1) h) r) := by
    have e₁ : T.value d (a j n) (adjW.homEquiv _ _ ((μ (a j n) ≫ e.map (G.map (b j n))) ≫ r)) =
        T.step d ((T.functor (d + 1)).map (μ' (a j n) ≫ e'.map (G'.map (b j n))) ≫
          T.value (d + 1) (a j (n + 1)) r) := by
      rw [Category.assoc, Functor.map_comp, Category.assoc, ← T.value_map h₂ h₃ (b j n) hY r]
      exact T.value_step h₁ h₂ hY _
    refine (congrArg (_ ≫ ·) e₁).trans ((T.step_comp d hY _ _).symm.trans ?_)
    rw [← Category.assoc, ← Functor.map_comp, ← hψ]
    rfl
  have hj (d : ℕ) : wt j₀ + d = d := by rw [hj₀, zero_add]
  have key₁ (d : ℕ) (h : ∀ n, wt j₀ + n = d → E d (a j₀ n) ∧ E (d + 1) (v (a j₀ n)) ∧
      E (d + 1) (a j₀ (n + 1))) : IsDualPair (𝒪 d) (P d) (c j₀ (hj d)) ∧
        ∀ {Y} (r : e.obj (G.obj (a j₀ (d + 1))) ⟶ Y), 𝒪 (d + 1) Y →
          c j₀ (hj d) (adjW.homEquiv _ _ ((μ _ ≫ e.map (G.map (b j₀ d))) ≫ r)) =
            T.step d (Y := (endoPow Λ d).obj (Z j₀)) (c j₀ (hj (d + 1)) r) := by
    obtain ⟨h₁, h₂, h₃⟩ := h d (hj d)
    exact ⟨hc j₀ (hj d) h₁, fun {Y} r hY => hc' j₀ (hj d) h₁ h₂ h₃ hY r⟩
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_telescopes h𝒪 h𝒪' adj ν adjW hW w κ hq
    (m := fun d => μ _ ≫ e.map (G.map (b j₀ d))) (fun d => by
      rw [S.map_comp, reassoc_of% hμ]
      simp) hS hS' hP (R := fun d => endoPow Λ d ⋙ T.functor d)
    (fun d {Y _} r => T.step d (Y := (endoPow Λ d).obj Y) r)
    (Eventually.of_forall fun d _ _ _ f t hT => T.step_comp d hT ((endoPow Λ d).map f) t)
    (z := Z j₀) (fun d => c j₀ (hj d)) ((hE j₀).mono key₁) (B := fun j n => G.obj (a j n))
    (b := fun j n => τ _ ≫ G.map (b j n)) (g := fun j n => μ _ ≫ e.map (G.map (b j n)))
    (ω := fun j n => ω _) (fun j n => by
      rw [S.map_comp, Category.assoc, hω, reassoc_of% hω']
      simp) hM c fun j => by
      obtain ⟨b', hb⟩ := h j
      obtain ⟨N, hN⟩ := eventually_atTop.1 hb
      refine ⟨b', ((hE j).and ((h' j).and (eventually_ge_atTop (wt j + N)))).mono
        fun d ⟨h₁, h₂, h₃⟩ n h₄ => ⟨hN n (by omega), ?_, h₂⟩⟩
      obtain ⟨h₅, h₆, h₇⟩ := h₁ n h₄
      exact ⟨hc j h₄ h₅, fun {Y} r hY => hc' j h₄ h₅ h₆ h₇ hY r⟩
  refine ⟨θ, fun {j j'} f f' hf => hθ f f' ?_⟩
  refine (hf.and_eventually ((hE j).and (hE j'))).mono fun d ⟨h, h₁, h₂⟩ n n' h₃ h₄ => ?_
  obtain ⟨i, h₅, h₆⟩ := h n n' h₃ h₄
  refine ⟨G.map i, fun {Y} r hY => ?_, hω i, h₆⟩
  change _ ≫ T.value d _ _ = (T.functor d).map ((endoPow Λ d).map f) ≫ _ ≫ _
  rw [T.value_map (h₁ n h₃).1 (h₂ n' h₄).1 i hY r, ← Functor.map_comp_assoc, h₅,
    Functor.map_comp_assoc]

end SatakeTheory.MainEquivalence
