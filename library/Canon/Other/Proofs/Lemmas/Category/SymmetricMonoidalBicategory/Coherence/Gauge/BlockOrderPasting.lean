import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# An equation of two pastings with common ends cancelled

A pasting lemma about abstract atoms: of an equation between two chains of cells, the common
first and last cells and the common first 1-morphism are cancelled.

## Main results

* `BicatSquare.pasting_cancel_ends`: the cancelled equation.
* `BicatSquare.isNatural_of_pasting`: it gives an equation of composite squares.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

section

variable {B : Type u} [Bicategory.{w, v} B]
variable {n₀ n₁ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ o j e₁ e₂ e₃ : B}
    {l₁ : n₀ ⟶ k₁} {l₂ : k₁ ⟶ k₂} {l₃ : k₂ ⟶ k₃} {l₄ : k₃ ⟶ k₄} {l₅ : k₄ ⟶ o}
    {αA : k₂ ⟶ k₅} {αA' : k₅ ⟶ k₂} (ηA : 𝟙 k₂ ≅ αA ≫ αA')
    {m₁ : n₀ ⟶ n₁} {m₁' : n₁ ⟶ n₀} (εm : m₁' ≫ m₁ ≅ 𝟙 n₁)
    {A₁ : n₁ ⟶ k₅} (πm : l₁ ≫ l₂ ≫ αA ≅ m₁ ≫ A₁) {b : k₅ ⟶ j} {AC : j ⟶ o}
    {m₂ : n₁ ⟶ e₁} {m₃ : e₁ ⟶ e₂} {m₄ : e₂ ⟶ e₃} {ac : e₃ ⟶ j} {ac' : j ⟶ e₃}
    (εc : ac' ≫ ac ≅ 𝟙 j) {m : e₃ ⟶ o} (π : m ≅ ac ≫ AC) (S : A₁ ≫ b ≫ ac' ≅ m₂ ≫ m₃ ≫ m₄)
    {r : k₁ ⟶ k₃} (X₁ : l₂ ≫ l₃ ⟶ r) {A : k₄ ⟶ k₆} {s₁ : k₆ ⟶ k₇} {q Q : k₇ ⟶ o}
    (X₂ : l₅ ⟶ A ≫ s₁ ≫ q) {p : n₀ ⟶ k₈} {u : k₈ ⟶ k₆} (f : l₁ ≫ r ≫ l₄ ≫ A ⟶ p ≫ u)
    {TS : n₁ ⟶ k₈} (J : p ≅ m₁ ≫ TS) (pp : TS ≫ u ≅ A₁ ≫ (αA' ≫ l₃ ≫ l₄) ≫ A)
    {T₃ : k₈ ⟶ k₉} {u' : k₉ ⟶ k₇} (N : T₃ ≫ u' ≅ u ≫ s₁) {a₅ : e₁ ⟶ k₉}
    (hx' : TS ≫ T₃ ⟶ m₂ ≫ a₅) (X₁₀ : p ≫ T₃ ⟶ m₁ ≫ m₂ ≫ a₅) (c₃ : q ⟶ Q)
    (spf : a₅ ≫ u' ≫ Q ⟶ m₃ ≫ m₄ ≫ ac ≫ AC) (T : a₅ ≫ u' ≫ q ⟶ m₃ ≫ m₄ ≫ m)
    (hr : l₃ ≫ l₄ ≫ l₅ ⟶ αA ≫ b ≫ AC) (hx : (αA' ≫ l₃ ≫ l₄) ≫ l₅ ⟶ b ≫ AC)

include ηA εm πm εc π S X₁ X₂ f J pp N hx' X₁₀ c₃ spf T hr hx

/-- Two chains with common first and last cells agree between these. -/
theorem BicatSquare.pasting_cancel_ends
    (hR : hr = 𝟙 (l₃ ≫ l₄ ≫ l₅) ⊗≫ ηA.hom ▷ (l₃ ≫ l₄ ≫ l₅) ⊗≫ αA ◁ hx ⊗≫ 𝟙 _)
    (hf : 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ l₁ ◁ X₁ ▷ (l₄ ≫ A) ⊗≫ f =
      𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ l₁ ◁ l₂ ◁ ηA.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
        πm.hom ▷ (αA' ≫ l₃ ≫ l₄ ≫ A) ⊗≫
        m₁ ◁ pp.inv ⊗≫ J.inv ▷ u ⊗≫ 𝟙 (p ≫ u))
    (h₁₀ : X₁₀ = J.hom ▷ T₃ ⊗≫ m₁ ◁ hx')
    (hT : T = 𝟙 (a₅ ≫ u' ≫ q) ⊗≫ a₅ ◁ u' ◁ c₃ ⊗≫ spf ⊗≫ m₃ ◁ m₄ ◁ π.inv)
    (h : 𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ l₁ ◁ l₂ ◁ hr ⊗≫ πm.hom ▷ (b ≫ AC) ⊗≫
          m₁ ◁ A₁ ◁ b ◁ ((λ_ AC).inv ≫ εc.inv ▷ AC ≫ (α_ _ _ _).hom ≫ ac' ◁ π.inv) ⊗≫
          m₁ ◁ S.hom ▷ m ⊗≫ 𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m) =
        𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅) ⊗≫ l₁ ◁ X₁ ▷ (l₄ ≫ l₅) ⊗≫ l₁ ◁ r ◁ l₄ ◁ X₂ ⊗≫
          f ▷ (s₁ ≫ q) ⊗≫ p ◁ N.inv ▷ q ⊗≫ X₁₀ ▷ (u' ≫ q) ⊗≫ m₁ ◁ m₂ ◁ T ⊗≫
          𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m)) :
    𝟙 (A₁ ≫ (αA' ≫ l₃ ≫ l₄) ≫ l₅) ⊗≫ A₁ ◁ hx ⊗≫ A₁ ◁ b ◁ εc.inv ▷ AC ⊗≫
        S.hom ▷ (ac ≫ AC) ⊗≫ 𝟙 (m₂ ≫ m₃ ≫ m₄ ≫ ac ≫ AC) =
      𝟙 (A₁ ≫ (αA' ≫ l₃ ≫ l₄) ≫ l₅) ⊗≫ A₁ ◁ (αA' ≫ l₃ ≫ l₄) ◁ X₂ ⊗≫
        pp.inv ▷ (s₁ ≫ q) ⊗≫ TS ◁ N.inv ▷ q ⊗≫ hx' ▷ (u' ≫ q) ⊗≫ m₂ ◁ a₅ ◁ u' ◁ c₃ ⊗≫
        m₂ ◁ spf ⊗≫ 𝟙 (m₂ ≫ m₃ ≫ m₄ ≫ ac ≫ AC) := by
  let Z := (αA' ≫ l₃ ≫ l₄) ≫ l₅
  let P : l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ l₅ ≅ m₁ ≫ A₁ ≫ Z :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso l₁ (whiskerLeftIso l₂
      (whiskerRightIso ηA (l₃ ≫ l₄ ≫ l₅))) ≪⊗≫
      whiskerRightIso πm (αA' ≫ l₃ ≫ l₄ ≫ l₅) ≪⊗≫ Iso.refl _
  let U := 𝟙 (A₁ ≫ Z) ⊗≫ A₁ ◁ hx ⊗≫ A₁ ◁ b ◁ εc.inv ▷ AC ⊗≫
    S.hom ▷ (ac ≫ AC) ⊗≫ 𝟙 (m₂ ≫ m₃ ≫ m₄ ≫ ac ≫ AC)
  let V := 𝟙 (A₁ ≫ Z) ⊗≫ A₁ ◁ (αA' ≫ l₃ ≫ l₄) ◁ X₂ ⊗≫
    pp.inv ▷ (s₁ ≫ q) ⊗≫ TS ◁ N.inv ▷ q ⊗≫ hx' ▷ (u' ≫ q) ⊗≫ m₂ ◁ a₅ ◁ u' ◁ c₃ ⊗≫
    m₂ ◁ spf ⊗≫ 𝟙 (m₂ ≫ m₃ ≫ m₄ ≫ ac ≫ AC)
  let E : m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ ac ≫ AC ≅ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m :=
    whiskerLeftIso m₁ (whiskerLeftIso m₂ (whiskerLeftIso m₃ (whiskerLeftIso m₄ π.symm)))
  refine whiskerLeft_injective_of_iso εm ?_
  change m₁ ◁ U = m₁ ◁ V
  rw [← cancel_epi P.hom, ← cancel_mono E.hom]
  refine Eq.trans ?_ (h.trans ?_)
  · rw [hR]
    calc
      _ = 𝟙 _ ⊗≫ l₁ ◁ l₂ ◁ ηA.hom ▷ (l₃ ≫ l₄ ≫ l₅) ⊗≫
            (πm.hom ▷ Z ≫ (m₁ ≫ A₁) ◁ hx) ⊗≫ m₁ ◁ A₁ ◁ b ◁ εc.inv ▷ AC ⊗≫
            m₁ ◁ (S.hom ▷ (ac ≫ AC) ≫ (m₂ ≫ m₃ ≫ m₄) ◁ π.inv) ⊗≫
            𝟙 (m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m) := by
        dsimp [P, U, E, Z, bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso,
          whiskerRightIso]
        bicategory
      _ = _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        bicategory
  · rw [h₁₀, hT]
    let L := l₁ ≫ l₂ ≫ l₃ ≫ l₄
    let P₀ : L ⟶ m₁ ≫ A₁ ≫ αA' ≫ l₃ ≫ l₄ :=
      𝟙 _ ⊗≫ l₁ ◁ l₂ ◁ ηA.hom ▷ (l₃ ≫ l₄) ⊗≫ πm.hom ▷ (αA' ≫ l₃ ≫ l₄) ⊗≫ 𝟙 _
    let N' := 𝟙 (u ≫ s₁ ≫ q) ⊗≫ N.inv ▷ q ⊗≫ 𝟙 (T₃ ≫ u' ≫ q)
    let rest : m₁ ≫ TS ≫ T₃ ≫ u' ≫ q ⟶ m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m :=
      𝟙 _ ⊗≫ m₁ ◁ hx' ▷ (u' ≫ q) ⊗≫ m₁ ◁ m₂ ◁ a₅ ◁ u' ◁ c₃ ⊗≫ m₁ ◁ m₂ ◁ spf ⊗≫
        m₁ ◁ m₂ ◁ m₃ ◁ m₄ ◁ π.inv ⊗≫ 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ l₁ ◁ (X₁ ▷ (l₄ ≫ l₅) ≫ r ◁ (𝟙 _ ⊗≫ l₄ ◁ X₂ ⊗≫ 𝟙 (l₄ ≫ A ≫ s₁ ≫ q))) ⊗≫
            f ▷ (s₁ ≫ q) ⊗≫ p ◁ N' ⊗≫ J.hom ▷ (T₃ ≫ u' ≫ q) ⊗≫ rest := by
        dsimp only [rest, N']; bicategory
      _ = 𝟙 _ ⊗≫ L ◁ X₂ ⊗≫
            (𝟙 (l₁ ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ l₁ ◁ X₁ ▷ (l₄ ≫ A) ⊗≫ f) ▷ (s₁ ≫ q) ⊗≫
            p ◁ N' ⊗≫ J.hom ▷ (T₃ ≫ u' ≫ q) ⊗≫ rest := by
        rw [← whisker_exchange]; dsimp only [L]; bicategory
      _ = 𝟙 _ ⊗≫ (L ◁ X₂ ≫ P₀ ▷ (A ≫ s₁ ≫ q)) ⊗≫ m₁ ◁ pp.inv ▷ (s₁ ≫ q) ⊗≫
            (J.inv ▷ (u ≫ s₁ ≫ q) ≫ p ◁ N') ⊗≫ J.hom ▷ (T₃ ≫ u' ≫ q) ⊗≫ rest := by
        rw [hf]; dsimp only [L, P₀]; bicategory
      _ = 𝟙 _ ⊗≫ P₀ ▷ l₅ ⊗≫ (m₁ ≫ A₁ ≫ αA' ≫ l₃ ≫ l₄) ◁ X₂ ⊗≫ m₁ ◁ pp.inv ▷ (s₁ ≫ q) ⊗≫
            (m₁ ≫ TS) ◁ N' ⊗≫ (J.inv ≫ J.hom) ▷ (T₃ ≫ u' ≫ q) ⊗≫ rest := by
        rw [whisker_exchange, ← whisker_exchange (θ := N')]; bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        dsimp [P, V, E, Z, L, P₀, N', rest, bicategoricalIsoComp, BicategoricalCoherence.iso,
          whiskerLeftIso, whiskerRightIso]
        bicategory

end

variable {B : Type u} [Bicategory.{w, v} B]
variable {k₅ n₁ k₄ k₆ k₇ k₈ k₉ o j e₁ : B}
    {α : k₅ ⟶ n₁} {A₁ : n₁ ⟶ k₅} (η : 𝟙 k₅ ≅ α ≫ A₁) (ε : A₁ ≫ α ≅ 𝟙 n₁)
    {K : k₅ ⟶ k₄} {l₅ : k₄ ⟶ o} {b : k₅ ⟶ j} {AC : j ⟶ o} (hx : K ≫ l₅ ≅ b ≫ AC)
    {m₂ : n₁ ⟶ e₁} {sh : e₁ ⟶ j} (σ : m₂ ≫ sh ≅ A₁ ≫ b)
    {TS : n₁ ⟶ k₈} {u : k₈ ⟶ k₆} {A : k₄ ⟶ k₆} (bp : α ≫ TS ≫ u ≅ K ≫ A)
    {T₃ : k₈ ⟶ k₉} {s₁ : k₆ ⟶ k₇} {u' : k₉ ⟶ k₇} (N : T₃ ≫ u' ≅ u ≫ s₁)
    {q Q : k₇ ⟶ o} (c₃ : q ⟶ Q) {Q₁ : k₆ ⟶ o} (cT : s₁ ≫ Q ≅ Q₁) {H : n₁ ⟶ k₉}
    (cTa : TS ≫ T₃ ≅ H) {a₅ : e₁ ⟶ k₉} (HX : H ≅ m₂ ≫ a₅)
    (spf : a₅ ≫ u' ≫ Q ≅ sh ≫ AC) {Ia : n₁ ⟶ n₁} (tA : Ia ≅ 𝟙 n₁) {Ic : o ⟶ o}
    (tI : Ic ≅ 𝟙 o) (tsq : A ≫ Q₁ ≅ l₅ ≫ Ic) (X₂ : l₅ ⟶ A ≫ s₁ ≫ q)

include η ε hx σ bp N c₃ cT cTa HX spf tA tI tsq X₂

/-- Two squares composed of pastings agree when their chains of cells agree behind an inverse. -/
theorem BicatSquare.isNatural_of_pasting
    (z : α ◁ ε.inv ≫ (α_ α A₁ α).inv ≫ η.inv ▷ α = (ρ_ α).hom ≫ (λ_ α).inv)
    (hX : X₂ ≫ A ◁ (s₁ ◁ c₃ ≫ cT.hom) = (ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv)
    (h : 𝟙 (A₁ ≫ K ≫ l₅) ⊗≫ A₁ ◁ hx.hom ⊗≫ σ.inv ▷ AC ⊗≫ 𝟙 (m₂ ≫ sh ≫ AC) =
      𝟙 (A₁ ≫ K ≫ l₅) ⊗≫ A₁ ◁ K ◁ X₂ ⊗≫ A₁ ◁ bp.inv ▷ (s₁ ≫ q) ⊗≫
        ε.hom ▷ (TS ≫ u ≫ s₁ ≫ q) ⊗≫ TS ◁ N.inv ▷ q ⊗≫
        (cTa.hom ≫ HX.hom) ▷ (u' ≫ q) ⊗≫ m₂ ◁ a₅ ◁ u' ◁ c₃ ⊗≫ m₂ ◁ spf.hom ⊗≫
        𝟙 (m₂ ≫ sh ≫ AC)) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (λ_ _ ≪≫ hx : BicatSquare b (K ≫ l₅) (𝟙 k₅) AC)
        (BicatSquare.changeEnds (Iso.refl (K ≫ l₅))
          (α_ TS u Q₁ ≪≫ whiskerLeftIso TS (whiskerLeftIso u cT.symm ≪≫ (α_ u s₁ Q).symm ≪≫
            whiskerRightIso N.symm Q ≪≫ α_ T₃ u' Q) ≪≫ (α_ TS T₃ (u' ≫ Q)).symm ≪≫
            whiskerRightIso cTa (u' ≫ Q))
          (BicatSquare.paste (bp : BicatSquare K (TS ≫ u) α A) tsq)))
      (BicatSquare.comp
        (whiskerLeftIso α σ ≪≫ (α_ α A₁ b).symm ≪≫ whiskerRightIso η.symm b ≪≫ λ_ b ≪≫
          (ρ_ b).symm : BicatSquare b (m₂ ≫ sh) α (𝟙 j))
        (BicatSquare.paste (whiskerRightIso tA H ≪≫ λ_ H ≪≫ HX : BicatSquare m₂ H Ia a₅) spf))
      (λ_ α ≪≫ (ρ_ α).symm ≪≫ whiskerLeftIso α tA.symm).hom
      (whiskerLeftIso AC tI ≪≫ ρ_ AC ≪≫ (λ_ AC).symm).hom := by
  let G : TS ≫ u ≫ Q₁ ⟶ A₁ ≫ b ≫ AC :=
    𝟙 _ ⊗≫ TS ◁ u ◁ cT.inv ⊗≫ TS ◁ N.inv ▷ Q ⊗≫ (cTa.hom ≫ HX.hom) ▷ (u' ≫ Q) ⊗≫
      m₂ ◁ spf.hom ⊗≫ σ.hom ▷ AC ⊗≫ 𝟙 _
  let Y : α ≫ TS ≫ u ≫ Q₁ ⟶ K ≫ l₅ :=
    𝟙 _ ⊗≫ bp.hom ▷ Q₁ ⊗≫ K ◁ (tsq.hom ≫ l₅ ◁ tI.hom ≫ (ρ_ l₅).hom)
  have hX' : X₂ ⊗≫ A ◁ s₁ ◁ c₃ ⊗≫ 𝟙 (A ≫ s₁ ≫ Q) =
      ((ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv) ≫ A ◁ cT.inv := by
    rw [← hX]
    simp [bicategoricalComp]
  have hG : A₁ ◁ hx.hom = 𝟙 _ ⊗≫ A₁ ◁ K ◁ ((ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv) ⊗≫
      A₁ ◁ bp.inv ▷ Q₁ ⊗≫ ε.hom ▷ (TS ≫ u ≫ Q₁) ⊗≫ G := by
    let D : A₁ ≫ K ≫ A ≫ s₁ ⟶ m₂ ≫ a₅ ≫ u' :=
      𝟙 _ ⊗≫ A₁ ◁ bp.inv ▷ s₁ ⊗≫ ε.hom ▷ (TS ≫ u ≫ s₁) ⊗≫ TS ◁ N.inv ⊗≫
        (cTa.hom ≫ HX.hom) ▷ u' ⊗≫ 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ A₁ ◁ hx.hom ⊗≫ (σ.inv ≫ σ.hom) ▷ AC ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (A₁ ≫ K ≫ l₅) ⊗≫ A₁ ◁ hx.hom ⊗≫ σ.inv ▷ AC ⊗≫ 𝟙 (m₂ ≫ sh ≫ AC)) ⊗≫
            σ.hom ▷ AC ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ A₁ ◁ K ◁ X₂ ⊗≫ (D ▷ q ≫ (m₂ ≫ a₅ ≫ u') ◁ c₃) ⊗≫ m₂ ◁ spf.hom ⊗≫
            σ.hom ▷ AC ⊗≫ 𝟙 _ := by rw [h]; dsimp only [D]; bicategory
      _ = 𝟙 _ ⊗≫ A₁ ◁ K ◁ (X₂ ⊗≫ A ◁ s₁ ◁ c₃ ⊗≫ 𝟙 (A ≫ s₁ ≫ Q)) ⊗≫ D ▷ Q ⊗≫
            m₂ ◁ spf.hom ⊗≫ σ.hom ▷ AC ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ A₁ ◁ K ◁ ((ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv) ⊗≫
            ((A₁ ≫ K ≫ A) ◁ cT.inv ≫ (𝟙 _ ⊗≫ A₁ ◁ bp.inv ⊗≫ ε.hom ▷ (TS ≫ u) ⊗≫ 𝟙 (TS ≫ u)) ▷
              (s₁ ≫ Q)) ⊗≫
            TS ◁ N.inv ▷ Q ⊗≫ (cTa.hom ≫ HX.hom) ▷ (u' ≫ Q) ⊗≫ m₂ ◁ spf.hom ⊗≫
            σ.hom ▷ AC ⊗≫ 𝟙 _ := by rw [hX']; dsimp only [D]; bicategory
      _ = _ := by rw [whisker_exchange]; dsimp only [G]; bicategory
  have hY : α ◁ G ≫ (α_ α A₁ _).inv ≫ η.inv ▷ (b ≫ AC) ≫ (λ_ _).hom = Y ≫ hx.hom := by
    let W := TS ≫ u ≫ Q₁
    have ht : (tsq.hom ≫ l₅ ◁ tI.hom ≫ (ρ_ l₅).hom) ≫
        ((ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv) = 𝟙 _ := by simp
    have k : A₁ ◁ (Y ≫ hx.hom) = 𝟙 _ ⊗≫ ε.hom ▷ W ⊗≫ G := by
      rw [whiskerLeft_comp, hG]
      calc
        _ = 𝟙 _ ⊗≫ A₁ ◁ bp.hom ▷ Q₁ ⊗≫
              A₁ ◁ K ◁ ((tsq.hom ≫ l₅ ◁ tI.hom ≫ (ρ_ l₅).hom) ≫
                ((ρ_ l₅).inv ≫ l₅ ◁ tI.inv ≫ tsq.inv)) ⊗≫
              A₁ ◁ bp.inv ▷ Q₁ ⊗≫ ε.hom ▷ W ⊗≫ G := by
          dsimp only [Y, W]; bicategory
        _ = 𝟙 _ ⊗≫ A₁ ◁ (bp.hom ≫ bp.inv) ▷ Q₁ ⊗≫ ε.hom ▷ W ⊗≫ G := by
          rw [ht]; dsimp only [W]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; dsimp only [W]; bicategory
    calc
      _ = 𝟙 (α ≫ W) ⊗≫ α ◁ (ε.inv ≫ ε.hom) ▷ W ⊗≫ α ◁ G ⊗≫ η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; dsimp only [W]; bicategory
      _ = 𝟙 (α ≫ W) ⊗≫ α ◁ ε.inv ▷ W ⊗≫ α ◁ (𝟙 (A₁ ≫ α ≫ W) ⊗≫ ε.hom ▷ W ⊗≫ G) ⊗≫
            η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by dsimp only [W]; bicategory
      _ = 𝟙 _ ⊗≫ α ◁ ε.inv ▷ W ⊗≫
            ((α ≫ A₁) ◁ (Y ≫ hx.hom) ≫ η.inv ▷ (b ≫ AC)) ⊗≫ 𝟙 _ := by
        rw [← k]; bicategory
      _ = 𝟙 _ ⊗≫ (α ◁ ε.inv ≫ (α_ α A₁ α).inv ≫ η.inv ▷ α) ▷ W ⊗≫ (Y ≫ hx.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp only [W]; bicategory
      _ = _ := by rw [z]; dsimp only [W]; bicategory
  simp only [BicatSquare.IsNatural]
  let V := 𝟙 (α ≫ H ≫ u' ≫ Q) ⊗≫ α ◁ cTa.inv ▷ (u' ≫ Q) ⊗≫ α ◁ TS ◁ N.hom ▷ Q ⊗≫
    α ◁ TS ◁ u ◁ cT.hom ⊗≫ 𝟙 (α ≫ TS ≫ u ≫ Q₁)
  refine Eq.trans ?_ ((congrArg (fun η => 𝟙 _ ⊗≫ V ⊗≫ η ⊗≫ 𝟙 _) hY).trans ?_)
  · calc
      _ = 𝟙 _ ⊗≫ α ◁ (tA.inv ≫ tA.hom) ▷ (H ≫ u' ≫ Q) ⊗≫ α ◁ HX.hom ▷ (u' ≫ Q) ⊗≫
            α ◁ m₂ ◁ spf.hom ⊗≫ α ◁ σ.hom ▷ AC ⊗≫ η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        calc
          _ = 𝟙 _ ⊗≫ α ◁ (cTa.inv ≫ cTa.hom) ▷ (u' ≫ Q) ⊗≫ α ◁ HX.hom ▷ (u' ≫ Q) ⊗≫
                α ◁ m₂ ◁ spf.hom ⊗≫ α ◁ σ.hom ▷ AC ⊗≫ η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by
            rw [Iso.inv_hom_id]; bicategory
          _ = 𝟙 _ ⊗≫ α ◁ cTa.inv ▷ (u' ≫ Q) ⊗≫ α ◁ TS ◁ (N.hom ≫ N.inv) ▷ Q ⊗≫
                α ◁ cTa.hom ▷ (u' ≫ Q) ⊗≫ α ◁ HX.hom ▷ (u' ≫ Q) ⊗≫ α ◁ m₂ ◁ spf.hom ⊗≫
                α ◁ σ.hom ▷ AC ⊗≫ η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by
            rw [Iso.hom_inv_id N]; bicategory
          _ = 𝟙 _ ⊗≫ α ◁ cTa.inv ▷ (u' ≫ Q) ⊗≫ α ◁ TS ◁ N.hom ▷ Q ⊗≫
                α ◁ TS ◁ u ◁ (cT.hom ≫ cT.inv) ⊗≫ α ◁ TS ◁ N.inv ▷ Q ⊗≫
                α ◁ cTa.hom ▷ (u' ≫ Q) ⊗≫ α ◁ HX.hom ▷ (u' ≫ Q) ⊗≫ α ◁ m₂ ◁ spf.hom ⊗≫
                α ◁ σ.hom ▷ AC ⊗≫ η.inv ▷ (b ≫ AC) ⊗≫ 𝟙 _ := by
            rw [Iso.hom_inv_id cT]; bicategory
          _ = _ := by dsimp only [V, G]; bicategory
  · calc
      _ = 𝟙 _ ⊗≫ α ◁ cTa.inv ▷ (u' ≫ Q) ⊗≫ α ◁ TS ◁ N.hom ▷ Q ⊗≫ α ◁ TS ◁ u ◁ cT.hom ⊗≫
            bp.hom ▷ Q₁ ⊗≫ K ◁ tsq.hom ⊗≫
            ((K ≫ l₅) ◁ tI.hom ≫ hx.hom ▷ 𝟙 o) ⊗≫ 𝟙 _ := by
        dsimp only [V, Y]; bicategory
      _ = _ := by
        rw [whisker_exchange]
        dsimp [BicatSquare.changeEnds, whiskerLeftIso, whiskerRightIso]
        bicategory

end Canon
