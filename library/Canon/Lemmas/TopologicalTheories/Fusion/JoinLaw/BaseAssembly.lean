/-
A shuffle of one past three gives the law of joining three below, over plain cells.
-/
import Canon.Lemmas.Bicategory.WhiskerInverse
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.BaseCore
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.ShuffleCore

/-!
# The law of joining three below from a shuffle

* `FarTopology.Fusion.core_baseAssembly`: the law, from the shuffle, the hexagonators solved and
  the comparison as the hexagonator between pentagons.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]
  {T₀ U₁ U₂ S₀ N₁ K₀ K₁ K₂ K₃ K₄ K₅ K₆ E V F G L₁ L₂ L₃ L₄ L₅ : B}
  {q₁ : T₀ ⟶ U₁} {q₂ : U₁ ⟶ U₂} {ru : U₂ ⟶ U₁} {ca : U₂ ⟶ S₀} {ci : S₀ ⟶ U₂} {Bx : S₀ ⟶ E}
  {BV : U₂ ⟶ V} {ac : V ⟶ E} {A₁ : V ⟶ F} {A₂ : F ⟶ G} {n₁ : T₀ ⟶ N₁} {n₂ : N₁ ⟶ S₀}
  {ic : S₀ ⟶ N₁} {bx : N₁ ⟶ K₀} {ax : K₀ ⟶ K₄} {g₂ : K₄ ⟶ K₅} {ax' : E ⟶ K₅} {ix : K₅ ⟶ E}
  {q₆ : K₅ ⟶ G} {Ri : G ⟶ K₅} {g₁ : T₀ ⟶ K₁} {k₁ : K₁ ⟶ K₀} {q₃ : K₁ ⟶ K₂} {F₅ : K₂ ⟶ K₆}
  {q₄ : K₂ ⟶ K₃} {q₅ : K₃ ⟶ K₄} {Qc : K₄ ⟶ K₃} {q₇ : K₆ ⟶ L₄} {g₅ : K₃ ⟶ L₄} {ay : L₄ ⟶ L₃}
  {Gy : K₄ ⟶ L₃} {gz' : L₃ ⟶ G} {bG : U₁ ⟶ L₁} {aM : L₁ ⟶ L₂} {gz : L₂ ⟶ F} {i₃ : F ⟶ V}
  {aP : L₁ ⟶ K₆} {a₂ : L₂ ⟶ L₃} {jc : L₃ ⟶ L₂} {jz : G ⟶ F}

/-- **A shuffle of one past three gives the law of joining three below.** -/
theorem core_baseAssembly (π : ac ≫ ax' ≫ q₆ ≅ A₁ ≫ A₂) (s : ca ≫ Bx ≅ BV ≫ ac)
    (π₁ : q₁ ≫ q₂ ≫ ca ⟶ n₁ ≫ n₂) (R₁ : n₂ ≫ Bx ≫ ax' ⟶ bx ≫ ax ≫ g₂)
    (nb : n₁ ≫ bx ⟶ g₁ ≫ k₁) (π₂ : k₁ ≫ ax ⟶ q₃ ≫ q₄ ≫ q₅) (t₂ : 𝟙 N₁ ≅ n₂ ≫ ic)
    (εx : ix ≫ ax' ≅ 𝟙 K₅) (H₁ : Bx ⟶ ((ic ≫ bx ≫ ax) ≫ g₂) ≫ ix)
    (hH₁ : 𝟙 (n₂ ≫ Bx ≫ ax') ⊗≫ n₂ ◁ H₁ ▷ ax' ⊗≫ (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂) ◁ εx.hom ⊗≫
        𝟙 (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂) =
      𝟙 (n₂ ≫ Bx ≫ ax') ⊗≫ R₁ ⊗≫ t₂.hom ▷ (bx ≫ ax ≫ g₂) ⊗≫
        𝟙 (n₂ ≫ (ic ≫ bx ≫ ax) ≫ g₂))
    (U : g₂ ⟶ (Gy ≫ gz') ≫ Ri) (εR : Ri ≫ q₆ ≅ 𝟙 G)
    (R₂ : q₂ ≫ BV ≫ A₁ ⟶ bG ≫ aM ≫ gz) (e₁ : i₃ ≫ A₁ ⟶ 𝟙 F) (e₂ : 𝟙 U₁ ≅ q₂ ≫ ru)
    (H₂ : BV ⟶ ((ru ≫ bG ≫ aM) ≫ gz) ≫ i₃)
    (hH₂ : 𝟙 (q₂ ≫ BV ≫ A₁) ⊗≫ q₂ ◁ H₂ ▷ A₁ ⊗≫ (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz) ◁ e₁ ⊗≫
        𝟙 (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz) =
      𝟙 (q₂ ≫ BV ≫ A₁) ⊗≫ R₂ ⊗≫ e₂.hom ▷ (bG ≫ aM ≫ gz) ⊗≫
        𝟙 (q₂ ≫ (ru ≫ bG ≫ aM) ≫ gz))
    (nz : gz ≫ A₂ ⟶ a₂ ≫ gz') (π₃ : aM ≫ a₂ ⟶ aP ≫ q₇ ≫ ay)
    (hR : q₁ ≫ bG ≫ aP ⟶ g₁ ≫ q₃ ≫ F₅) (nm : F₅ ≫ q₇ ⟶ q₄ ≫ g₅) (u₅ : 𝟙 K₃ ⟶ q₅ ≫ Qc)
    (spl : Qc ≫ g₅ ≫ ay ⟶ Gy) (R₃ : g₅ ≫ ay ≫ gz' ⟶ q₅ ≫ g₂ ≫ q₆)
    (hR₃ : 𝟙 ((g₅ ≫ ay) ≫ gz') ⊗≫ R₃ ⊗≫ q₅ ◁ U ▷ q₆ ⊗≫ (q₅ ≫ Gy ≫ gz') ◁ εR.hom ⊗≫
        𝟙 (q₅ ≫ Gy ≫ gz') =
      𝟙 ((g₅ ≫ ay) ≫ gz') ⊗≫ u₅ ▷ (g₅ ≫ ay ≫ gz') ⊗≫ q₅ ◁ spl ▷ gz' ⊗≫
        𝟙 (q₅ ≫ Gy ≫ gz'))
    (hshuffle : 𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫
        (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫
        n₁ ◁ R₁ ▷ q₆ ⊗≫ nb ▷ (ax ≫ g₂ ≫ q₆) ⊗≫ g₁ ◁ π₂ ▷ (g₂ ≫ q₆) ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅ ≫ g₂ ≫ q₆) =
      𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫ (q₁ ≫ bG ≫ aM) ◁ nz ⊗≫
        (q₁ ≫ bG) ◁ π₃ ▷ gz' ⊗≫ hR ▷ (q₇ ≫ ay ≫ gz') ⊗≫
        (g₁ ≫ q₃) ◁ nm ▷ (ay ≫ gz') ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ R₃ ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅ ≫ g₂ ≫ q₆))
    (P : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc ≅ ci ≫ ru ≫ bG ≫ aM) (e₃ : 𝟙 U₂ ≅ ca ≫ ci)
    (εc : ci ≫ ca ≅ 𝟙 S₀)
    (htc : ci ◁ e₃.hom ⊗≫ εc.hom ▷ ci = (ρ_ ci).hom ≫ (λ_ ci).inv)
    (n : jc ≫ gz ⟶ gz' ≫ jz) (J : jz ≫ i₃ ≫ ac ⟶ Ri ≫ ix) (e₄ : jz ≫ A₂ ≅ 𝟙 G)
    (hJ : 𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫ J ▷ (ax' ≫ q₆) ⊗≫
        Ri ◁ εx.hom ▷ q₆ ⊗≫ εR.hom =
      𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ jz ◁ e₁ ▷ A₂ ⊗≫ e₄.hom)
    (K : jc ≫ a₂ ≅ 𝟙 L₃)
    (hn : 𝟙 (jc ≫ gz ≫ A₂) ⊗≫ n ▷ A₂ ⊗≫ gz' ◁ e₄.hom ⊗≫ 𝟙 gz' =
      𝟙 (jc ≫ gz ≫ A₂) ⊗≫ jc ◁ nz ⊗≫ K.hom ▷ gz' ⊗≫ 𝟙 gz')
    (Θ : (q₁ ≫ q₂) ≫ (ru ≫ bG ≫ aM) ≫ a₂ ⟶ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy)
    (hΘ : Θ = 𝟙 _ ⊗≫ q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃ ⊗≫
      hR ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅ ▷ (g₅ ≫ ay) ⊗≫
      (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ◁ spl ⊗≫ 𝟙 _)
    (Λ : ((q₁ ≫ q₂) ≫ ca) ≫ (ic ≫ bx ≫ ax) ≫ Gy ≅ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy)
    (hΛ : Λ.hom = 𝟙 _ ⊗≫ π₁ ▷ (ic ≫ bx ≫ ax ≫ Gy) ⊗≫ (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Gy) ⊗≫
      nb ▷ (ax ≫ Gy) ⊗≫ g₁ ◁ π₂ ▷ Gy ⊗≫ 𝟙 _)
    (hkey : 𝟙 (((q₁ ≫ q₂) ≫ ca) ≫ (((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc) ≫ a₂) ⊗≫
        ((q₁ ≫ q₂) ≫ ca) ◁ P.hom ▷ a₂ ⊗≫
        (q₁ ≫ q₂) ◁ e₃.inv ▷ ((ru ≫ bG ≫ aM) ≫ a₂) ⊗≫ Θ =
      𝟙 (((q₁ ≫ q₂) ≫ ca) ≫ (((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc) ≫ a₂) ⊗≫
        (((q₁ ≫ q₂) ≫ ca) ≫ (ic ≫ bx ≫ ax) ≫ Gy) ◁ K.hom ⊗≫ Λ.hom)
    {rq : U₂ ⟶ T₀} (iq : rq ≫ q₁ ≫ q₂ ≅ 𝟙 U₂) (iC : (ax' ≫ q₆) ≫ Ri ≫ ix ≅ 𝟙 E) :
    𝟙 (ci ≫ ca ≫ Bx) ⊗≫ εc.hom ▷ Bx ⊗≫ H₁ ⊗≫ (ic ≫ bx ≫ ax) ◁ U ▷ ix ⊗≫
        𝟙 (((ic ≫ bx ≫ ax) ≫ Gy) ≫ gz' ≫ Ri ≫ ix) =
      𝟙 (ci ≫ ca ≫ Bx) ⊗≫ ci ◁ (s.hom ≫ H₂ ▷ ac) ⊗≫ P.inv ▷ (gz ≫ i₃ ≫ ac) ⊗≫
        ((ic ≫ bx ≫ ax) ≫ Gy) ◁ n ▷ (i₃ ≫ ac) ⊗≫
        (((ic ≫ bx ≫ ax) ≫ Gy) ≫ gz') ◁ J ⊗≫
        𝟙 (((ic ≫ bx ≫ ax) ≫ Gy) ≫ gz' ≫ Ri ≫ ix) := by
  let eC : (Ri ≫ ix) ≫ ax' ≫ q₆ ≅ 𝟙 G :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso Ri (whiskerRightIso εx q₆) ≪⊗≫ εR
  have heC : eC.hom = 𝟙 _ ⊗≫ Ri ◁ εx.hom ▷ q₆ ⊗≫ εR.hom := by
    simp only [eC, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom]
    bicategory
  have hsolved := core_shuffleSolved π s π₁ R₁
    (𝟙 (n₁ ≫ bx ≫ ax) ⊗≫ nb ▷ ax ⊗≫ g₁ ◁ π₂ ⊗≫ 𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅))
    t₂ εx.hom H₁ hH₁ U εR.hom R₂ e₁ e₂ H₂ hH₂ nz
    (𝟙 (q₁ ≫ bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃ ⊗≫ hR ▷ (q₇ ≫ ay) ⊗≫
      (g₁ ≫ q₃) ◁ nm ▷ ay ⊗≫ 𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ g₅ ≫ ay))
    ((α_ g₅ ay gz').hom ≫ R₃)
    (𝟙 (g₅ ≫ ay) ⊗≫ u₅ ▷ (g₅ ≫ ay) ⊗≫ q₅ ◁ spl ⊗≫ 𝟙 (q₅ ≫ Gy))
    (Eq.trans (by bicategory) (hR₃.trans (by bicategory)))
    (Eq.trans (by bicategory) (hshuffle.trans (by bicategory)))
  have hcore := core_baseEquation εc e₃ htc s (H₂ ≫ (α_ (ru ≫ bG ≫ aM) gz i₃).hom) π
    (𝟙 Bx ⊗≫ H₁ ⊗≫ (ic ≫ bx ≫ ax) ◁ U ▷ ix ⊗≫ 𝟙 (((ic ≫ bx ≫ ax) ≫ Gy) ≫ gz' ≫ Ri ≫ ix))
    P n J nz K e₁ e₄ eC (Eq.trans (by rw [heC]; bicategory) (hJ.trans (by bicategory)))
    (Eq.trans (by bicategory) (hn.trans (by bicategory))) Θ Λ
    (Eq.trans (by bicategory) (hkey.trans (by bicategory))) ?_
    (fun h => eq_of_whiskerRight_eq iC (eq_of_whiskerLeft_eq iq h))
  · exact Eq.trans (by bicategory) (hcore.symm.trans (by bicategory))
  · rw [heC, hΛ, hΘ]
    refine Eq.trans ?_ ((congrArg
      (fun k => k ⊗≫ 𝟙 (((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy) ≫ gz')) hsolved).trans ?_) <;> bicategory

end FarTopology.Fusion
