/-
The shuffle of one past three with the braidings solved, over plain cells.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.MateSquare

/-!
# The shuffle of one past three with the braidings solved

* `FarTopology.Fusion.core_solvedHexagon`: a solved hexagonator, unsolved.
* `FarTopology.Fusion.core_mapSolved`: the same under a pseudofunctor.
* `FarTopology.Fusion.core_shuffleSolved`: the two sides of a shuffle, read on solved braidings.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- A hexagonator solved for its middle, between the two associators again. -/
theorem core_solvedHexagon {o p r s n k : B} {a : o ⟶ p} {ai : p ⟶ o} {b : p ⟶ r} {a' : r ⟶ s}
    {i' : s ⟶ r} {f : o ⟶ n} {h : n ⟶ k} {g : k ⟶ s} (εa : ai ≫ a ≅ 𝟙 p) (ua : 𝟙 o ≅ a ≫ ai)
    (hta : ua.hom ▷ a ⊗≫ a ◁ εa.hom = (λ_ a).hom ≫ (ρ_ a).inv) (u' : 𝟙 r ≅ a' ≫ i')
    (ε' : i' ≫ a' ≅ 𝟙 s) (ht' : u'.hom ▷ a' ⊗≫ a' ◁ ε'.hom = (λ_ a').hom ≫ (ρ_ a').inv)
    (R : a ≫ b ≫ a' ≅ f ≫ h ≫ g) (H : b ⟶ ((ai ≫ f ≫ h) ≫ g) ≫ i')
    (hH : H = 𝟙 b ⊗≫ εa.inv ▷ b ⊗≫ (ai ≫ a ≫ b) ◁ u'.hom ⊗≫ ai ◁ R.hom ▷ i' ⊗≫
      𝟙 (((ai ≫ f ≫ h) ≫ g) ≫ i')) :
    𝟙 (a ≫ b ≫ a') ⊗≫ a ◁ H ▷ a' ⊗≫ (a ≫ (ai ≫ f ≫ h) ≫ g) ◁ ε'.hom ⊗≫
        𝟙 (a ≫ (ai ≫ f ≫ h) ≫ g) =
      𝟙 (a ≫ b ≫ a') ⊗≫ R.hom ⊗≫ ua.hom ▷ (f ≫ h ≫ g) ⊗≫
        𝟙 (a ≫ (ai ≫ f ≫ h) ≫ g) := by
  have hta' : a ◁ εa.inv = 𝟙 (a ≫ 𝟙 p) ⊗≫ ua.hom ▷ a ⊗≫ 𝟙 (a ≫ ai ≫ a) := by
    calc
      _ = 𝟙 (a ≫ 𝟙 p) ⊗≫ ((λ_ a).hom ≫ (ρ_ a).inv) ⊗≫ a ◁ εa.inv := by bicategory
      _ = 𝟙 (a ≫ 𝟙 p) ⊗≫ ua.hom ▷ a ⊗≫ a ◁ (εa.hom ≫ εa.inv) := by rw [← hta]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  rw [hH]
  let Z : (a ≫ ai) ≫ a ≫ b ≫ a' ⟶ (a ≫ ai) ≫ f ≫ h ≫ g := (a ≫ ai) ◁ R.hom
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ εa.inv) ▷ (b ≫ a') ⊗≫ (a ≫ ai ≫ a ≫ b) ◁ u'.hom ▷ a' ⊗≫
          (((a ≫ ai) ◁ R.hom) ▷ (i' ≫ a') ≫ ((a ≫ ai) ≫ f ≫ h ≫ g) ◁ ε'.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ua.hom ▷ (a ≫ b ≫ a') ⊗≫
          (a ≫ ai ≫ a ≫ b) ◁ (u'.hom ▷ a' ⊗≫ a' ◁ ε'.hom) ⊗≫ Z ⊗≫ 𝟙 _ := by
      rw [hta', ← whisker_exchange]; dsimp only [Z]; bicategory
    _ = 𝟙 _ ⊗≫ (ua.hom ▷ (a ≫ b ≫ a') ≫ (a ≫ ai) ◁ R.hom) ⊗≫ 𝟙 _ := by
      rw [ht']; dsimp only [Z]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

section Shuffle

variable {T₀ U₁ U₂ S₀ N₁ K₀ K₃ K₄ K₅ E V F G L₁ L₂ L₃ : B} {q₁ : T₀ ⟶ U₁} {q₂ : U₁ ⟶ U₂}
  {ru : U₂ ⟶ U₁} {ca : U₂ ⟶ S₀} {Bx : S₀ ⟶ E} {BV : U₂ ⟶ V} {ac : V ⟶ E} {A₁ : V ⟶ F}
  {A₂ : F ⟶ G} {n₁ : T₀ ⟶ N₁} {n₂ : N₁ ⟶ S₀} {ic : S₀ ⟶ N₁} {bx : N₁ ⟶ K₀} {ax : K₀ ⟶ K₄}
  {g₂ : K₄ ⟶ K₅} {ax' : E ⟶ K₅} {ix : K₅ ⟶ E} {q₆ : K₅ ⟶ G} {Ri : G ⟶ K₅} {q₅ : K₃ ⟶ K₄}
  {S : T₀ ⟶ K₃} {Gy : K₄ ⟶ L₃} {gz' : L₃ ⟶ G} {bG : U₁ ⟶ L₁} {aM : L₁ ⟶ L₂} {gz : L₂ ⟶ F}
  {i₃ : F ⟶ V} {a₂ : L₂ ⟶ L₃} {G₅ : K₃ ⟶ L₃}

/-- **The two sides of a shuffle, read on the solved braidings.** -/
theorem core_shuffleSolved (π : ac ≫ ax' ≫ q₆ ≅ A₁ ≫ A₂) (s : ca ≫ Bx ≅ BV ≫ ac)
    (π₁ : q₁ ≫ q₂ ≫ ca ⟶ n₁ ≫ n₂) (R₁ : n₂ ≫ Bx ≫ ax' ⟶ bx ≫ ax ≫ g₂)
    (V' : n₁ ≫ bx ≫ ax ⟶ S ≫ q₅) (t₂ : 𝟙 N₁ ≅ n₂ ≫ ic) (εx : ix ≫ ax' ⟶ 𝟙 K₅)
    (H₁ : Bx ⟶ ((ic ≫ bx ≫ ax) ≫ g₂) ≫ ix)
    (hH₁ : 𝟙 (n₂ ≫ Bx ≫ ax') ⊗≫ n₂ ◁ H₁ ▷ ax' ⊗≫ (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂) ◁ εx ⊗≫
        𝟙 (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂) =
      𝟙 (n₂ ≫ Bx ≫ ax') ⊗≫ R₁ ⊗≫ t₂.hom ▷ (bx ≫ ax ≫ g₂) ⊗≫
        𝟙 (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂))
    (U : g₂ ⟶ (Gy ≫ gz') ≫ Ri) (εR : Ri ≫ q₆ ⟶ 𝟙 G)
    (R₂ : q₂ ≫ BV ≫ A₁ ⟶ bG ≫ aM ≫ gz) (e₁ : i₃ ≫ A₁ ⟶ 𝟙 F) (e₂ : 𝟙 U₁ ≅ q₂ ≫ ru)
    (H₂ : BV ⟶ ((ru ≫ bG ≫ aM) ≫ gz) ≫ i₃)
    (hH₂ : 𝟙 (q₂ ≫ BV ≫ A₁) ⊗≫ q₂ ◁ H₂ ▷ A₁ ⊗≫ (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz) ◁ e₁ ⊗≫
        𝟙 (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz) =
      𝟙 (q₂ ≫ BV ≫ A₁) ⊗≫ R₂ ⊗≫ e₂.hom ▷ (bG ≫ aM ≫ gz) ⊗≫
        𝟙 (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz))
    (nz : gz ≫ A₂ ⟶ a₂ ≫ gz') (Θ₀ : q₁ ≫ bG ≫ aM ≫ a₂ ⟶ S ≫ G₅)
    (R₃ : G₅ ≫ gz' ⟶ q₅ ≫ g₂ ≫ q₆) (J : G₅ ⟶ q₅ ≫ Gy)
    (hR₃ : 𝟙 (G₅ ≫ gz') ⊗≫ R₃ ⊗≫ q₅ ◁ U ▷ q₆ ⊗≫ (q₅ ≫ Gy ≫ gz') ◁ εR ⊗≫
        𝟙 (q₅ ≫ Gy ≫ gz') =
      𝟙 (G₅ ≫ gz') ⊗≫ J ▷ gz' ⊗≫ 𝟙 (q₅ ≫ Gy ≫ gz'))
    (hshuffle : 𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫
        (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫
        n₁ ◁ R₁ ▷ q₆ ⊗≫ V' ▷ (g₂ ≫ q₆) ⊗≫ 𝟙 (S ≫ q₅ ≫ g₂ ≫ q₆) =
      𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫ (q₁ ≫ bG ≫ aM) ◁ nz ⊗≫
        Θ₀ ▷ gz' ⊗≫ S ◁ R₃ ⊗≫ 𝟙 (S ≫ q₅ ≫ g₂ ≫ q₆)) :
    𝟙 ((q₁ ≫ q₂) ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫
        (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫
        (q₁ ≫ q₂ ≫ ca) ◁ H₁ ▷ (ax' ≫ q₆) ⊗≫
        (q₁ ≫ q₂ ≫ ca ≫ ic ≫ bx ≫ ax) ◁ U ▷ (ix ≫ ax' ≫ q₆) ⊗≫
        (q₁ ≫ q₂ ≫ ca ≫ ic ≫ bx ≫ ax ≫ Gy ≫ gz') ◁ (Ri ◁ εx ▷ q₆ ⊗≫ εR) ⊗≫
        π₁ ▷ (ic ≫ bx ≫ ax ≫ Gy ≫ gz') ⊗≫ (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Gy ≫ gz') ⊗≫
        V' ▷ (Gy ≫ gz') ⊗≫ 𝟙 (((S ≫ q₅) ≫ Gy) ≫ gz') =
      𝟙 ((q₁ ≫ q₂) ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂) ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
        (q₁ ≫ q₂ ≫ ru ≫ bG ≫ aM ≫ gz) ◁ e₁ ▷ A₂ ⊗≫
        (q₁ ≫ q₂ ≫ ru ≫ bG ≫ aM) ◁ nz ⊗≫ q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂ ≫ gz') ⊗≫
        (𝟙 (q₁ ≫ bG ≫ aM ≫ a₂) ⊗≫ Θ₀ ⊗≫ S ◁ J ⊗≫ 𝟙 ((S ≫ q₅) ≫ Gy)) ▷ gz' := by
  let ψ : g₂ ≫ q₆ ⟶ Gy ≫ gz' := 𝟙 _ ⊗≫ U ▷ q₆ ⊗≫ (Gy ≫ gz') ◁ εR ⊗≫ 𝟙 _
  let head : (q₁ ≫ q₂) ≫ BV ≫ A₁ ≫ A₂ ⟶ (q₁ ≫ q₂ ≫ ca) ≫ Bx ≫ ax' ≫ q₆ :=
    𝟙 _ ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫ (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫ 𝟙 _
  let Vt : n₁ ≫ n₂ ≫ ic ≫ bx ≫ ax ⟶ S ≫ q₅ :=
    𝟙 _ ⊗≫ (n₁ ◁ t₂.inv) ▷ (bx ≫ ax) ⊗≫ V'
  let X : Bx ≫ ax' ≫ q₆ ⟶ (ic ≫ bx ≫ ax) ≫ g₂ ≫ q₆ :=
    𝟙 _ ⊗≫ H₁ ▷ (ax' ≫ q₆) ⊗≫ ((ic ≫ bx ≫ ax) ≫ g₂) ◁ εx ▷ q₆ ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ head ⊗≫ (q₁ ≫ q₂ ≫ ca) ◁ H₁ ▷ (ax' ≫ q₆) ⊗≫
          (q₁ ≫ q₂ ≫ ca ≫ ic ≫ bx ≫ ax) ◁
            (U ▷ (ix ≫ ax') ≫ ((Gy ≫ gz') ≫ Ri) ◁ εx) ▷ q₆ ⊗≫
          (q₁ ≫ q₂ ≫ ca ≫ ic ≫ bx ≫ ax ≫ Gy ≫ gz') ◁ εR ⊗≫
          π₁ ▷ (ic ≫ bx ≫ ax ≫ Gy ≫ gz') ⊗≫ Vt ▷ (Gy ≫ gz') ⊗≫ 𝟙 _ := by
      dsimp only [head, Vt]; bicategory
    _ = 𝟙 _ ⊗≫ head ⊗≫ (q₁ ≫ q₂ ≫ ca) ◁ X ⊗≫
          ((q₁ ≫ q₂ ≫ ca) ◁ ((ic ≫ bx ≫ ax) ◁ ψ) ≫
            π₁ ▷ ((ic ≫ bx ≫ ax) ≫ Gy ≫ gz')) ⊗≫ Vt ▷ (Gy ≫ gz') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange U]; dsimp only [X, ψ]; bicategory
    _ = 𝟙 _ ⊗≫ head ⊗≫
          ((q₁ ≫ q₂ ≫ ca) ◁ X ≫ π₁ ▷ ((ic ≫ bx ≫ ax) ≫ g₂ ≫ q₆)) ⊗≫
          ((n₁ ≫ n₂ ≫ ic ≫ bx ≫ ax) ◁ ψ ≫ Vt ▷ (Gy ≫ gz')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange π₁]; bicategory
    _ = 𝟙 _ ⊗≫ head ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫
          n₁ ◁ (𝟙 (n₂ ≫ Bx ≫ ax') ⊗≫ n₂ ◁ H₁ ▷ ax' ⊗≫
            (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂) ◁ εx ⊗≫ 𝟙 (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂)) ▷ q₆ ⊗≫
          Vt ▷ (g₂ ≫ q₆) ⊗≫ (S ≫ q₅) ◁ ψ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange π₁, whisker_exchange Vt]; dsimp only [X]; bicategory
    _ = 𝟙 _ ⊗≫ head ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫ n₁ ◁ R₁ ▷ q₆ ⊗≫
          (n₁ ◁ (t₂.hom ≫ t₂.inv)) ▷ (bx ≫ ax ≫ g₂ ≫ q₆) ⊗≫
          V' ▷ (g₂ ≫ q₆) ⊗≫ (S ≫ q₅) ◁ ψ ⊗≫ 𝟙 _ := by
      rw [hH₁]; dsimp only [Vt]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫
          (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫
          n₁ ◁ R₁ ▷ q₆ ⊗≫ V' ▷ (g₂ ≫ q₆) ⊗≫ 𝟙 (S ≫ q₅ ≫ g₂ ≫ q₆)) ⊗≫
          (S ≫ q₅) ◁ ψ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; dsimp only [head]; bicategory
    _ = 𝟙 _ ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫ (q₁ ≫ bG ≫ aM) ◁ nz ⊗≫
          Θ₀ ▷ gz' ⊗≫ S ◁ (𝟙 (G₅ ≫ gz') ⊗≫ R₃ ⊗≫ q₅ ◁ U ▷ q₆ ⊗≫
            (q₅ ≫ Gy ≫ gz') ◁ εR ⊗≫ 𝟙 (q₅ ≫ Gy ≫ gz')) ⊗≫ 𝟙 _ := by
      rw [hshuffle]; dsimp only [ψ]; bicategory
    _ = 𝟙 _ ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫ (q₁ ≫ bG ≫ aM) ◁ nz ⊗≫
          (q₁ ◁ (e₂.hom ≫ e₂.inv)) ▷ (bG ≫ aM ≫ a₂ ≫ gz') ⊗≫
          (𝟙 (q₁ ≫ bG ≫ aM ≫ a₂) ⊗≫ Θ₀ ⊗≫ S ◁ J ⊗≫ 𝟙 ((S ≫ q₅) ≫ Gy)) ▷ gz' ⊗≫ 𝟙 _ := by
      rw [hR₃, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫
          q₁ ◁ (𝟙 U₁ ◁ ((bG ≫ aM) ◁ nz) ≫ e₂.hom ▷ ((bG ≫ aM) ≫ a₂ ≫ gz')) ⊗≫
          q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂ ≫ gz') ⊗≫
          (𝟙 (q₁ ≫ bG ≫ aM ≫ a₂) ⊗≫ Θ₀ ⊗≫ S ◁ J ⊗≫ 𝟙 ((S ≫ q₅) ≫ Gy)) ▷ gz' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ q₁ ◁ (𝟙 (q₂ ≫ BV ≫ A₁) ⊗≫ R₂ ⊗≫ e₂.hom ▷ (bG ≫ aM ≫ gz) ⊗≫
            𝟙 (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz)) ▷ A₂ ⊗≫
          (q₁ ≫ q₂ ≫ ru ≫ bG ≫ aM) ◁ nz ⊗≫
          q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂ ≫ gz') ⊗≫
          (𝟙 (q₁ ≫ bG ≫ aM ≫ a₂) ⊗≫ Θ₀ ⊗≫ S ◁ J ⊗≫ 𝟙 ((S ≫ q₅) ≫ Gy)) ▷ gz' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← hH₂]; bicategory

end Shuffle

section Map

variable {D : Type*} [Bicategory D]

/-- A cell into a composite followed by a cancellation, under a pseudofunctor. -/
theorem core_mapCancel (F : B ⥤ᵖ D) {p r s : B} {b : p ⟶ r} {a' : r ⟶ s} {i' : s ⟶ r}
    {n : p ⟶ s} (ε' : i' ≫ a' ≅ 𝟙 s) (H : b ⟶ n ≫ i') :
    (F.mapComp b a').inv ≫ F.map₂ (H ▷ a' ≫ (α_ n i' a').hom ≫ n ◁ ε'.hom ≫ (ρ_ n).hom) =
      (F.map₂ H ≫ (F.mapComp n i').hom) ▷ F.map a' ≫ (α_ _ _ _).hom ≫
        F.map n ◁ (F.mapUnitIso ε'.symm).inv ≫ (ρ_ (F.map n)).hom := by
  simp only [Pseudofunctor.mapUnitIso, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_inv, Category.assoc]
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Pseudofunctor.map₂_right_unitor]

/-- A unit before a composite, under a pseudofunctor. -/
theorem core_mapUnitFirst (F : B ⥤ᵖ D) {o p n : B} {a : o ⟶ p} {ai : p ⟶ o} {P : o ⟶ n}
    (ua : 𝟙 o ≅ a ≫ ai) :
    F.map₂ ((λ_ P).inv ≫ ua.hom ▷ P ≫ (α_ a ai P).hom) =
      (λ_ (F.map P)).inv ≫ (F.mapUnitIso ua).hom ▷ F.map P ≫ (α_ _ _ _).hom ≫
        F.map a ◁ (F.mapComp ai P).inv ≫ (F.mapComp a (ai ≫ P)).inv := by
  have hl : F.map₂ (λ_ P).inv = (λ_ (F.map P)).inv ≫ (F.mapId o).inv ▷ F.map P ≫
      (F.mapComp (𝟙 o) P).inv := by
    rw [← cancel_mono (F.map₂ (λ_ P).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
      F.map₂_left_unitor]
    simp
  simp [hl, Pseudofunctor.mapUnitIso, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator]

/-- A solved hexagonator unsolved, under a pseudofunctor. -/
theorem core_mapSolved (F : B ⥤ᵖ D) {o p r s n k : B} {a : o ⟶ p} {ai : p ⟶ o} {b : p ⟶ r}
    {a' : r ⟶ s} {i' : s ⟶ r} {f : o ⟶ n} {h : n ⟶ k} {g : k ⟶ s} (ua : 𝟙 o ≅ a ≫ ai)
    (ε' : i' ≫ a' ≅ 𝟙 s) (R : a ≫ b ≫ a' ≅ f ≫ h ≫ g) (H : b ⟶ ((ai ≫ f ≫ h) ≫ g) ≫ i')
    (hH : 𝟙 (a ≫ b ≫ a') ⊗≫ a ◁ H ▷ a' ⊗≫ (a ≫ (ai ≫ f ≫ h) ≫ g) ◁ ε'.hom ⊗≫
        𝟙 (a ≫ (ai ≫ f ≫ h) ≫ g) =
      𝟙 (a ≫ b ≫ a') ⊗≫ R.hom ⊗≫ ua.hom ▷ (f ≫ h ≫ g) ⊗≫
        𝟙 (a ≫ (ai ≫ f ≫ h) ≫ g)) :
    𝟙 ((F.map f ≫ F.map h) ≫ F.map g) ⊗≫
        ((F.mapComp₃ f h g).inv ≫ F.map₂ R.inv ≫ (F.mapComp₃ a b a').hom) ⊗≫
        F.map a ◁ (F.map₂ H ≫ (F.mapComp ((ai ≫ f ≫ h) ≫ g) i').hom ≫
            (F.mapComp (ai ≫ f ≫ h) g).hom ▷ F.map i') ▷ F.map a' ⊗≫
        (F.map a ≫ F.map (ai ≫ f ≫ h) ≫ F.map g) ◁ (F.mapUnitIso ε'.symm).inv ⊗≫
        𝟙 (F.map a ≫ F.map (ai ≫ f ≫ h) ≫ F.map g) =
      𝟙 ((F.map f ≫ F.map h) ≫ F.map g) ⊗≫
        (F.mapUnitIso ua).hom ▷ ((F.map f ≫ F.map h) ≫ F.map g) ⊗≫
        F.map a ◁ (F.mapComp₃ ai f h).inv ▷ F.map g ⊗≫
        𝟙 (F.map a ≫ F.map (ai ≫ f ≫ h) ≫ F.map g) := by
  have h' : (a ◁ H ▷ a') ≫ a ◁ ((α_ ((ai ≫ f ≫ h) ≫ g) i' a').hom ≫
        ((ai ≫ f ≫ h) ≫ g) ◁ ε'.hom ≫ (ρ_ _).hom) =
      R.hom ≫ (λ_ _).inv ≫ ua.hom ▷ (f ≫ h ≫ g) ≫ (α_ a ai _).hom ≫
        a ◁ (ai ◁ (α_ f h g).inv ≫ (α_ ai (f ≫ h) g).inv) := by
    calc
      _ = 𝟙 (a ≫ b ≫ a') ⊗≫ a ◁ H ▷ a' ⊗≫ (a ≫ (ai ≫ f ≫ h) ≫ g) ◁ ε'.hom ⊗≫
            𝟙 (a ≫ (ai ≫ f ≫ h) ≫ g) := by bicategory
      _ = _ := by rw [hH]; bicategory
  let m := ai ≫ f ≫ h
  let X : ai ≫ f ≫ h ≫ g ⟶ m ≫ g := ai ◁ (α_ f h g).inv ≫ (α_ ai (f ≫ h) g).inv
  have hX : F.map₂ X = (F.mapComp ai (f ≫ h ≫ g)).hom ≫ F.map ai ◁ (F.mapComp₃ f h g).hom ≫
      F.map ai ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _ ≫
      ((α_ _ _ _).hom ≫ F.map ai ◁ (F.mapComp f h).inv) ▷ F.map g ≫
      (F.mapComp ai (f ≫ h)).inv ▷ F.map g ≫ (F.mapComp m g).inv := by
    simp [X, m, Pseudofunctor.mapComp₃, Pseudofunctor.map₂_whisker_left,
      SymBicatComp.core_map₂_associator_inv]
  have e := congrArg (fun t => (α_ (F.map f) (F.map h) (F.map g)).hom ≫
    (F.mapComp₃ f h g).inv ≫ F.map₂ (R.inv ≫ t) ≫
      (F.mapComp a (m ≫ g)).hom ≫ F.map a ◁ (F.mapComp m g).hom) h'
  refine Eq.trans ?_ (e.trans ?_)
  · have hc := core_mapCancel F ε' H
    rw [Iso.inv_comp_eq] at hc
    rw [← whiskerLeft_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, hc]
    simp only [Pseudofunctor.mapComp₃, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, m]
    calc
      _ = 𝟙 _ ⊗≫ F.map f ◁ (F.mapComp h g).inv ⊗≫ (F.mapComp f (h ≫ g)).inv ⊗≫
            F.map₂ R.inv ⊗≫ (F.mapComp a (b ≫ a')).hom ⊗≫ F.map a ◁ (F.mapComp b a').hom ⊗≫
            F.map a ◁ (F.map₂ H ≫ (F.mapComp ((ai ≫ f ≫ h) ≫ g) i').hom) ▷ F.map a' ⊗≫
            F.map a ◁ ((F.mapComp (ai ≫ f ≫ h) g).hom ▷ (F.map i' ≫ F.map a') ≫
              (F.map (ai ≫ f ≫ h) ≫ F.map g) ◁ (F.mapUnitIso ε'.symm).inv) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        simp only [Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp]
        bicategory
  · have hu := core_mapUnitFirst F (P := f ≫ h ≫ g) ua
    rw [Iso.inv_hom_id_assoc, ← Category.assoc (ua.hom ▷ _), ← Category.assoc (λ_ _).inv,
      PrelaxFunctor.map₂_comp, hu, F.map₂_whisker_left, hX]
    simp only [Category.assoc, whiskerLeft_comp, Iso.inv_hom_id_assoc, m]
    calc
      _ = 𝟙 _ ⊗≫ ((F.mapComp₃ f h g).inv ⊗≫ (F.mapUnitIso ua).hom ▷ F.map (f ≫ h ≫ g)) ⊗≫
            (F.map a ≫ F.map ai) ◁ (F.mapComp₃ f h g).hom ⊗≫
            F.map a ◁ F.map ai ◁ (F.mapComp f h).inv ▷ F.map g ⊗≫
            F.map a ◁ (F.mapComp ai (f ≫ h)).inv ▷ F.map g ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp]
      _ = 𝟙 _ ⊗≫ (F.mapUnitIso ua).hom ▷ ((F.map f ≫ F.map h) ≫ F.map g) ⊗≫
            (F.map a ≫ F.map ai) ◁ ((F.mapComp₃ f h g).inv ≫ (F.mapComp₃ f h g).hom) ⊗≫
            F.map a ◁ F.map ai ◁ (F.mapComp f h).inv ▷ F.map g ⊗≫
            F.map a ◁ (F.mapComp ai (f ≫ h)).inv ▷ F.map g ⊗≫ 𝟙 _ := by
        trans 𝟙 _ ⊗≫ (𝟙 _ ◁ (F.mapComp₃ f h g).inv ≫ (F.mapUnitIso ua).hom ▷ F.map (f ≫ h ≫ g))
            ⊗≫ (F.map a ≫ F.map ai) ◁ (F.mapComp₃ f h g).hom ⊗≫
            F.map a ◁ F.map ai ◁ (F.mapComp f h).inv ▷ F.map g ⊗≫
            F.map a ◁ (F.mapComp ai (f ≫ h)).inv ▷ F.map g ⊗≫ 𝟙 _
        · bicategory
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        simp only [Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv]
        bicategory

end Map

end FarTopology.Fusion
