/-
Comparisons of systems of pieces from comparisons at the generators.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearSystem

/-!
# Comparisons of words from comparisons at generators

Over a field, two systems of pieces whose spaces at the structure symbols are lines spanned by
their vectors, or zero, are compared at every word as soon as they are compared at the
generators.  The system of values in linear categories has these lines.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_wordIso`: the comparison.
* `ShortProofs.TuraevViroExtended.Pieces.symVec_linearSystem_ne_zero`,
  `symInvVec_linearSystem_ne_zero`: the vectors of the linear system are nonzero.
-/

open CategoryTheory Bicategory
open CategoryTheory.FinSemisimpleLinCat
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k]

section General

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {S : PieceSystem.{v} I k G₂} {T : PieceSystem.{v'} I k G₂}

/-- Two lines spanned by vectors are isomorphic by an isomorphism carrying one to the other. -/
theorem exists_linearEquiv_of_span {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {a : M} {b : N} (ha : a ≠ 0) (hb : b ≠ 0) (hM : ∀ v : M, ∃ c : k, v = c • a)
    (hN : ∀ v : N, ∃ c : k, v = c • b) : ∃ e : M ≃ₗ[k] N, e a = b := by
  let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k M a)
    ⟨smul_left_injective k ha, fun v => (hM v).imp fun _ h => h.symm⟩
  let g := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k N b)
    ⟨smul_left_injective k hb, fun v => (hN v).imp fun _ h => h.symm⟩
  have hf : f 1 = a := one_smul k a
  refine ⟨f.symm ≪≫ₗ g, ?_⟩
  rw [LinearEquiv.trans_apply, ← hf, LinearEquiv.symm_apply_apply]
  exact one_smul k b

/-- **A comparison of words** from comparisons at the generators. -/
theorem exists_wordIso (hS : S.IsSpanned) (hT : T.IsSpanned)
    (hS₀ : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a),
      S.symVec x X ≠ 0)
    (hS₀' : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (Y : WordColour I b),
      S.symInvVec x Y ≠ 0)
    (hT₀ : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a),
      T.symVec x X ≠ 0)
    (hT₀' : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) (Y : WordColour I b),
      T.symInvVec x Y ≠ 0)
    (e : ∀ {a b : FreeMonoidalCategory G₀} (g : G₁ a b) (X : WordColour I a) (Y : WordColour I b),
      S.space (.word (.gen g)) X Y ≃ₗ[k] T.space (.word (.gen g)) X Y) :
    ∃ φ : WordIso S T, ∀ {a b : FreeMonoidalCategory G₀} (g : G₁ a b) (X : WordColour I a)
      (Y : WordColour I b), φ.iso (.gen g) X Y = e g X Y := by
  have h₁ : ∀ (a b : FreeMonoidalCategory G₀) (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a)
      (Y : WordColour I b), ∃ f : S.space (.word (.sym x)) X Y ≃ₗ[k] T.space (.word (.sym x)) X Y,
        ∀ h : symbolPerm x X = Y, f (h ▸ S.symVec x X) = h ▸ T.symVec x X := fun a b x X Y => by
    by_cases hY : symbolPerm x X = Y
    · subst hY
      obtain ⟨f, hf⟩ := exists_linearEquiv_of_span (hS₀ x X) (hT₀ x X) (hS.sym_eq_smul x X)
        (hT.sym_eq_smul x X)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨{ (0 : S.space (.word (.sym x)) X Y →ₗ[k] T.space (.word (.sym x)) X Y) with
        invFun := fun _ => 0
        left_inv := fun v => (hS.sym_eq_zero x X Y v hY).symm
        right_inv := fun v => (hT.sym_eq_zero x X Y v hY).symm }, fun h => absurd h hY⟩
  have h₂ : ∀ (a b : FreeMonoidalCategory G₀) (x : BinaryWord₁.Symbol G₀ a b) (Y : WordColour I b)
      (X : WordColour I a),
      ∃ f : S.space (.word (.symInv x)) Y X ≃ₗ[k] T.space (.word (.symInv x)) Y X,
        ∀ h : (symbolPerm x).symm Y = X, f (h ▸ S.symInvVec x Y) = h ▸ T.symInvVec x Y :=
    fun a b x Y X => by
    by_cases hX : (symbolPerm x).symm Y = X
    · subst hX
      obtain ⟨f, hf⟩ := exists_linearEquiv_of_span (hS₀' x Y) (hT₀' x Y) (hS.symInv_eq_smul x Y)
        (hT.symInv_eq_smul x Y)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨{ (0 : S.space (.word (.symInv x)) Y X →ₗ[k] T.space (.word (.symInv x)) Y X) with
        invFun := fun _ => 0
        left_inv := fun v => (hS.symInv_eq_zero x Y X v hX).symm
        right_inv := fun v => (hT.symInv_eq_zero x Y X v hX).symm }, fun h => absurd h hX⟩
  choose f₁ hf₁ using h₁
  choose f₂ hf₂ using h₂
  exact ⟨{
    iso := fun
      | .gen g => e g
      | .sym x => f₁ _ _ x
      | .symInv x => f₂ _ _ x
    iso_symVec := fun x X => hf₁ _ _ x X _ rfl
    iso_symInvVec := fun x Y => hf₂ _ _ x Y _ rfl }, fun _ _ _ => rfl⟩

end General

section Linear

variable (V : DeligneSymMonBicat.{w, v, u'} k) {G₀ : Type u}
  (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordCat V o a ⟶ wordCat V o b))
  {I : Type u} (c : ∀ g, I → o g)
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (t₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (sentenceMap V o m f ⟶ sentenceMap V o m g))
  (hc : ∀ g, IsSimpleFamily k (c g))

include hc in
/-- An isomorphism into a member of a simple family of colours is nonzero. -/
theorem iso_inv_colourPure_ne_zero {a : FreeMonoidalCategory G₀} (X : WordColour I a)
    {P : wordCat V o a} (e : P ≅ colourPure V o c a X) : e.inv ≠ 0 := fun h => by
  have h1 : (1 : k) • 𝟙 (colourPure V o c a X) = (0 : k) • 𝟙 (colourPure V o c a X) := by
    rw [one_smul, zero_smul, ← e.inv_hom_id, h, Limits.zero_comp]
  exact one_ne_zero (((isSimpleFamily_colourPure V o hc a).bijective_smul X).1 h1)

/-- The vectors of the structure symbols in the linear system are nonzero. -/
theorem symVec_linearSystem_ne_zero {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) (X : WordColour I a) :
    (linearSystem V o m c t₂ hc).symVec x X ≠ 0 :=
  iso_inv_colourPure_ne_zero V o c hc _ (symPure V o c x X)

/-- The vectors of the inverse structure symbols in the linear system are nonzero. -/
theorem symInvVec_linearSystem_ne_zero {a b : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) (Y : WordColour I b) :
    (linearSystem V o m c t₂ hc).symInvVec x Y ≠ 0 :=
  iso_inv_colourPure_ne_zero V o c hc _ (symInvPure V o c x Y)

end Linear

end ShortProofs.TuraevViroExtended.Pieces

end
