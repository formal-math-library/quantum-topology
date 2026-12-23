/-
The comparison of two successive actions against forward associators, over plain cells.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The comparison of two successive actions in forward associators

* `FarTopology.Fusion.core_mateTransport`: a join defined as a mate undoes it.
* `FarTopology.Fusion.core_cancelConj`: a conjugate after the first of three associators.
* `FarTopology.Fusion.core_pairKey`: a cell given after an equivalence is the hexagonator between
  two pentagons.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- A join defined as a mate, after the cell it comes from. -/
theorem core_mateTransport {o p w : B} {j : o ⟶ p} {a : p ⟶ o} {Y : p ⟶ w} {R : o ⟶ w}
    {Rb : w ⟶ o} (K : j ≫ a ≅ 𝟙 o) (εR : R ≫ Rb ≅ 𝟙 o) (κ : Rb ≫ R ⟶ 𝟙 w)
    (htri : Rb ◁ εR.inv ⊗≫ κ ▷ Rb = (ρ_ Rb).hom ≫ (λ_ Rb).inv) (σ : a ⟶ Y ≫ Rb)
    (J : j ≫ Y ≅ R)
    (hJ : J.inv = 𝟙 R ⊗≫ K.inv ▷ R ⊗≫ j ◁ σ ▷ R ⊗≫ (j ≫ Y) ◁ κ ⊗≫ 𝟙 (j ≫ Y)) :
    j ◁ σ ⊗≫ J.hom ▷ Rb = K.hom ≫ εR.inv := by
  have h : εR.inv ≫ J.inv ▷ Rb = K.inv ≫ j ◁ σ ≫ (α_ j Y Rb).inv := by
    rw [hJ]
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 o ◁ εR.inv ≫ (K.inv ≫ j ◁ σ) ▷ (R ≫ Rb)) ⊗≫
            (j ≫ Y) ◁ κ ▷ Rb ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (K.inv ≫ j ◁ σ) ⊗≫ (j ≫ Y) ◁ (Rb ◁ εR.inv ⊗≫ κ ▷ Rb) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [htri]; bicategory
  calc
    _ = 𝟙 (j ≫ a) ⊗≫ (K.hom ≫ K.inv) ⊗≫ j ◁ σ ⊗≫ J.hom ▷ Rb := by
      rw [Iso.hom_inv_id]; bicategory
    _ = K.hom ⊗≫ (K.inv ≫ j ◁ σ ≫ (α_ j Y Rb).inv) ⊗≫ J.hom ▷ Rb := by bicategory
    _ = K.hom ≫ εR.inv ⊗≫ (J.inv ≫ J.hom) ▷ Rb ⊗≫ 𝟙 _ := by rw [← h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The conjugate of a pentagon after its first composite, with the first factor cancelled. -/
theorem core_cancelConj {T₀ U₁ U₂ S₀ N₁ : B} {q₁ : T₀ ⟶ U₁} {q₂ : U₁ ⟶ U₂} {ca : U₂ ⟶ S₀}
    {n₁ : T₀ ⟶ N₁} {n₂ : N₁ ⟶ S₀} {ci : S₀ ⟶ U₂} {ru : U₂ ⟶ U₁} {a₀ : U₁ ⟶ T₀}
    {ic : S₀ ⟶ N₁} {i₇ : N₁ ⟶ T₀} (π : q₁ ≫ q₂ ≫ ca ≅ n₁ ≫ n₂)
    (e₁ : 𝟙 T₀ ≅ q₁ ≫ a₀) (κ₁ : a₀ ≫ q₁ ⟶ 𝟙 U₁)
    (htri : e₁.hom ▷ q₁ ⊗≫ q₁ ◁ κ₁ = (λ_ q₁).hom ≫ (ρ_ q₁).inv)
    (e₂ : 𝟙 U₁ ≅ q₂ ≫ ru) (e₃ : 𝟙 U₂ ≅ ca ≫ ci) (t₁ : 𝟙 T₀ ≅ n₁ ≫ i₇)
    (t₂ : 𝟙 N₁ ≅ n₂ ≫ ic) (c : (ci ≫ ru) ≫ a₀ ≅ ic ≫ i₇)
    (h : (e₁.hom ⊗≫ q₁ ◁ (e₂.hom ⊗≫ q₂ ◁ e₃.hom ▷ ru ⊗≫ 𝟙 ((q₂ ≫ ca) ≫ ci ≫ ru)) ▷ a₀ ⊗≫
          𝟙 ((q₁ ≫ q₂ ≫ ca) ≫ (ci ≫ ru) ≫ a₀)) ≫ π.hom ▷ _ ≫ _ ◁ c.hom =
      t₁.hom ⊗≫ n₁ ◁ t₂.hom ▷ i₇ ⊗≫ 𝟙 ((n₁ ≫ n₂) ≫ ic ≫ i₇)) :
    𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c.inv) ▷ q₁ ⊗≫
        (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
        q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁ =
      𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ π.hom ▷ (ic ≫ i₇ ≫ q₁) ⊗≫
        (n₁ ◁ t₂.inv) ▷ (i₇ ≫ q₁) ⊗≫ t₁.inv ▷ q₁ ⊗≫ 𝟙 q₁ := by
  let sI : T₀ ⟶ T₀ := (q₁ ≫ q₂ ≫ ca) ≫ (ci ≫ ru) ≫ a₀
  let sU : 𝟙 T₀ ⟶ sI :=
    e₁.hom ⊗≫ q₁ ◁ (e₂.hom ⊗≫ q₂ ◁ e₃.hom ▷ ru ⊗≫ 𝟙 ((q₂ ≫ ca) ≫ ci ≫ ru)) ▷ a₀ ⊗≫ 𝟙 sI
  let sV : sI ⟶ 𝟙 T₀ := 𝟙 sI ⊗≫ (q₁ ≫ q₂) ◁ e₃.inv ▷ (ru ≫ a₀) ⊗≫
    q₁ ◁ e₂.inv ▷ a₀ ⊗≫ e₁.inv
  have hVU : sV ≫ sU = 𝟙 sI := by
    calc
      _ = 𝟙 sI ⊗≫ (q₁ ≫ q₂) ◁ e₃.inv ▷ (ru ≫ a₀) ⊗≫ q₁ ◁ e₂.inv ▷ a₀ ⊗≫
            (e₁.inv ≫ e₁.hom) ⊗≫ q₁ ◁ e₂.hom ▷ a₀ ⊗≫ (q₁ ≫ q₂) ◁ e₃.hom ▷ (ru ≫ a₀) ⊗≫
            𝟙 sI := by dsimp only [sV, sU, sI]; bicategory
      _ = 𝟙 sI ⊗≫ (q₁ ≫ q₂) ◁ e₃.inv ▷ (ru ≫ a₀) ⊗≫ (q₁ ◁ (e₂.inv ≫ e₂.hom)) ▷ a₀ ⊗≫
            (q₁ ≫ q₂) ◁ e₃.hom ▷ (ru ≫ a₀) ⊗≫ 𝟙 sI := by rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 sI ⊗≫ ((q₁ ≫ q₂) ◁ (e₃.inv ≫ e₃.hom)) ▷ (ru ≫ a₀) ⊗≫ 𝟙 sI := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  let tV : (n₁ ≫ n₂) ≫ ic ≫ i₇ ⟶ 𝟙 T₀ := 𝟙 _ ⊗≫ (n₁ ◁ t₂.inv) ▷ i₇ ⊗≫ t₁.inv
  have hUV : (t₁.hom ⊗≫ n₁ ◁ t₂.hom ▷ i₇ ⊗≫ 𝟙 ((n₁ ≫ n₂) ≫ ic ≫ i₇)) ≫ tV = 𝟙 (𝟙 T₀) := by
    calc
      _ = t₁.hom ⊗≫ (n₁ ◁ (t₂.hom ≫ t₂.inv)) ▷ i₇ ⊗≫ t₁.inv := by
        dsimp only [tV]; bicategory
      _ = t₁.hom ≫ t₁.inv := by rw [Iso.hom_inv_id]; bicategory
      _ = _ := Iso.hom_inv_id _
  have key : (q₁ ≫ q₂ ≫ ca) ◁ c.inv ≫ sV = π.hom ▷ (ic ≫ i₇) ≫ tV := by
    have h₁ : sU ≫ π.hom ▷ _ ≫ _ ◁ c.hom ≫ tV = 𝟙 (𝟙 T₀) := by
      rw [← reassoc_of% whisker_exchange, ← hUV, ← h]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc]
    calc
      _ = (q₁ ≫ q₂ ≫ ca) ◁ c.inv ≫ sV ≫ sU ≫ π.hom ▷ _ ≫ _ ◁ c.hom ≫ tV := by
        rw [h₁, Category.comp_id]
      _ = (q₁ ≫ q₂ ≫ ca) ◁ c.inv ≫ π.hom ▷ _ ≫ _ ◁ c.hom ≫ tV := by rw [reassoc_of% hVU]
      _ = _ := by
        rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          Bicategory.whiskerLeft_id, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c.inv) ▷ q₁ ⊗≫
          (((q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁) ≫
            (𝟙 (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
              q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁) ▷ 𝟙 U₁) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c.inv) ▷ q₁ ⊗≫
          (𝟙 (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
            q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁) ▷ (a₀ ≫ q₁) ⊗≫
          (e₁.inv ▷ q₁ ⊗≫ (e₁.hom ▷ q₁ ⊗≫ q₁ ◁ κ₁)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c.inv) ▷ q₁ ⊗≫
            (𝟙 (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
              q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁) ▷ (a₀ ≫ q₁) ⊗≫
            (e₁.inv ≫ e₁.hom) ▷ q₁ ⊗≫ q₁ ◁ κ₁ ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c.inv ≫ sV) ▷ q₁ ⊗≫ 𝟙 _ := by
      rw [htri]; dsimp only [sV, sI]; bicategory
    _ = _ := by rw [key]; dsimp only [tV]; bicategory

section Key

variable {T₀ U₁ U₂ S₀ N₁ K₀ K₁ K₂ K₃ K₄ L₁ L₂ L₃ L₄ L₅ : B}
  {q₁ : T₀ ⟶ U₁} {q₂ : U₁ ⟶ U₂} {ca : U₂ ⟶ S₀} {ci : S₀ ⟶ U₂} {ru : U₂ ⟶ U₁} {a₀ : U₁ ⟶ T₀}
  {n₁ : T₀ ⟶ N₁} {n₂ : N₁ ⟶ S₀} {ic : S₀ ⟶ N₁} {i₇ : N₁ ⟶ T₀} {bx : N₁ ⟶ K₀} {g₁ : T₀ ⟶ K₁}
  {k₁ : K₁ ⟶ K₀} {i₆ : K₀ ⟶ K₁} {ax : K₀ ⟶ K₄} {jx : K₄ ⟶ K₀} {q₃ : K₁ ⟶ K₂} {q₄ : K₂ ⟶ K₃}
  {r₈ : K₃ ⟶ K₂} {q₅ : K₃ ⟶ K₄} {Qc : K₄ ⟶ K₃} {g₅ : K₃ ⟶ L₅} {F₅ : K₂ ⟶ L₄} {q₇ : L₄ ⟶ L₅}
  {r₉ : L₅ ⟶ L₄} {ay : L₅ ⟶ L₃} {Rx : L₃ ⟶ L₅} {bG : U₁ ⟶ L₁} {aM : L₁ ⟶ L₂} {jP : L₂ ⟶ L₁}
  {aP : L₁ ⟶ L₄} {a₂ : L₂ ⟶ L₃} {jc : L₃ ⟶ L₂}

/-- Joining after a pentagon is cancelling and inserting. -/
theorem core_joinTransport (K : jc ≫ a₂ ≅ 𝟙 L₃) (εy : Rx ≫ ay ≅ 𝟙 L₃) (uy : 𝟙 L₅ ≅ ay ≫ Rx)
    (hty : ay ◁ εy.inv ⊗≫ uy.inv ▷ ay = (ρ_ ay).hom ≫ (λ_ ay).inv)
    (ε₉ : r₉ ≫ q₇ ≅ 𝟙 L₅) (u₉ : 𝟙 L₄ ≅ q₇ ≫ r₉)
    (ht₉ : q₇ ◁ ε₉.inv ⊗≫ u₉.inv ▷ q₇ = (ρ_ q₇).hom ≫ (λ_ q₇).inv)
    (J₃ : jc ≫ jP ≫ aP ≅ Rx ≫ r₉) (σ : a₂ ⟶ (jP ≫ aP ≫ q₇) ≫ ay)
    (hJ₃ : J₃.inv = 𝟙 (Rx ≫ r₉) ⊗≫ K.inv ▷ (Rx ≫ r₉) ⊗≫ jc ◁ σ ▷ (Rx ≫ r₉) ⊗≫
      (jc ≫ jP ≫ aP ≫ q₇) ◁ uy.inv ▷ r₉ ⊗≫ (jc ≫ jP ≫ aP) ◁ u₉.inv ⊗≫
      𝟙 (jc ≫ jP ≫ aP)) :
    jc ◁ σ ⊗≫ J₃.hom ▷ (q₇ ≫ ay) =
      K.hom ⊗≫ εy.inv ⊗≫ Rx ◁ ε₉.inv ▷ ay ⊗≫ 𝟙 ((Rx ≫ r₉) ≫ q₇ ≫ ay) := by
  obtain ⟨εR, e⟩ : ∃ εR : (Rx ≫ r₉) ≫ q₇ ≫ ay ≅ 𝟙 L₃,
      εR.inv = εy.inv ⊗≫ Rx ◁ ε₉.inv ▷ ay ⊗≫ 𝟙 _ := by
    refine ⟨Iso.refl _ ≪⊗≫ whiskerLeftIso Rx (whiskerRightIso ε₉ ay) ≪⊗≫ εy, ?_⟩
    simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.refl_inv]
    bicategory
  have ht : (q₇ ≫ ay) ◁ εR.inv ⊗≫
      (𝟙 ((q₇ ≫ ay) ≫ Rx ≫ r₉) ⊗≫ q₇ ◁ uy.inv ▷ r₉ ⊗≫ u₉.inv) ▷ (q₇ ≫ ay) =
      (ρ_ (q₇ ≫ ay)).hom ≫ (λ_ (q₇ ≫ ay)).inv := by
    rw [e]
    calc
      _ = 𝟙 _ ⊗≫ q₇ ◁ ay ◁ εy.inv ⊗≫
            q₇ ◁ ((ay ≫ Rx) ◁ ε₉.inv ≫ uy.inv ▷ (r₉ ≫ q₇)) ▷ ay ⊗≫
            (u₉.inv ▷ q₇) ▷ ay ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ q₇ ◁ (ay ◁ εy.inv ⊗≫ uy.inv ▷ ay) ⊗≫
            (q₇ ◁ ε₉.inv ⊗≫ u₉.inv ▷ q₇) ▷ ay ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [hty, ht₉]; bicategory
  have h := core_mateTransport (Y := jP ≫ aP) K εR
    (𝟙 ((q₇ ≫ ay) ≫ Rx ≫ r₉) ⊗≫ q₇ ◁ uy.inv ▷ r₉ ⊗≫ u₉.inv)
    (Eq.trans (by bicategory) ht)
    (σ ⊗≫ 𝟙 ((jP ≫ aP) ≫ q₇ ≫ ay)) J₃ ?_
  · calc
      _ = jc ◁ (σ ⊗≫ 𝟙 ((jP ≫ aP) ≫ q₇ ≫ ay)) ⊗≫ J₃.hom ▷ (q₇ ≫ ay) := by bicategory
      _ = K.hom ≫ εR.inv := h
      _ = _ := by rw [e]; bicategory
  · rw [hJ₃]; bicategory

/-- An unjoined square and the pentagon after it. -/
theorem core_pairKeyTail (π₂ : q₃ ≫ q₄ ≫ q₅ ≅ k₁ ≫ ax) (nb : g₁ ≫ k₁ ≅ n₁ ≫ bx)
    (nm : F₅ ≫ q₇ ≅ q₄ ≫ g₅) (ε₉ : r₉ ≫ q₇ ≅ 𝟙 L₅) (u₉ : 𝟙 L₄ ≅ q₇ ≫ r₉)
    (ht₉ : q₇ ◁ ε₉.inv ⊗≫ u₉.inv ▷ q₇ = (ρ_ q₇).hom ≫ (λ_ q₇).inv)
    (ε₆ : i₆ ≫ k₁ ≅ 𝟙 K₀) (u₅ : 𝟙 K₃ ≅ q₅ ≫ Qc) (t₁ : 𝟙 T₀ ≅ n₁ ≫ i₇)
    (N : bx ≫ i₆ ⟶ i₇ ≫ g₁)
    (hN : 𝟙 (n₁ ≫ bx) ⊗≫ (n₁ ≫ bx) ◁ ε₆.inv ⊗≫ n₁ ◁ N ▷ k₁ ⊗≫ t₁.inv ▷ (g₁ ≫ k₁) ⊗≫
        𝟙 (g₁ ≫ k₁) = nb.inv) :
    𝟙 (n₁ ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        n₁ ◁ (bx ◁ (ax ≫ Qc ≫ g₅) ◁ ε₉.inv ⊗≫
          bx ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
            i₆ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ r₉) ⊗≫
            (i₆ ≫ q₃) ◁ nm.inv ▷ r₉ ⊗≫ (i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ⊗≫
            𝟙 (i₆ ≫ q₃ ≫ F₅)) ▷ q₇ ⊗≫
          N ▷ (q₃ ≫ F₅ ≫ q₇)) ▷ ay ⊗≫
        t₁.inv ▷ (g₁ ≫ q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
        (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay) =
      𝟙 (n₁ ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫ nb.inv ▷ (ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        g₁ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ ay) ⊗≫ 𝟙 ((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay) := by
  let V : ax ≫ Qc ≫ g₅ ⟶ i₆ ≫ q₃ ≫ F₅ ≫ q₇ :=
    𝟙 _ ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅) ⊗≫ i₆ ◁ π₂.inv ▷ (Qc ≫ g₅) ⊗≫
      (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ g₅ ⊗≫ (i₆ ≫ q₃) ◁ nm.inv ⊗≫ 𝟙 _
  let W : n₁ ≫ bx ≫ i₆ ⟶ g₁ := 𝟙 _ ⊗≫ n₁ ◁ N ⊗≫ t₁.inv ▷ g₁ ⊗≫ 𝟙 _
  let V' : k₁ ≫ ax ≫ Qc ≫ g₅ ≫ ay ⟶ q₃ ≫ F₅ ≫ q₇ ≫ ay :=
    𝟙 _ ⊗≫ π₂.inv ▷ (Qc ≫ g₅ ≫ ay) ⊗≫ (q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ ay) ⊗≫
      q₃ ◁ nm.inv ▷ ay ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (n₁ ≫ bx) ◁ ((ax ≫ Qc ≫ g₅) ◁ ε₉.inv ≫ V ▷ (r₉ ≫ q₇)) ▷ ay ⊗≫
          (n₁ ≫ bx ≫ i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ▷ (q₇ ≫ ay) ⊗≫
          W ▷ (q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      dsimp only [V, W]; bicategory
    _ = 𝟙 _ ⊗≫ (n₁ ≫ bx) ◁ V ▷ ay ⊗≫
          (n₁ ≫ bx ≫ i₆ ≫ q₃ ≫ F₅) ◁ (q₇ ◁ ε₉.inv ⊗≫ u₉.inv ▷ q₇) ▷ ay ⊗≫
          W ▷ (q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((n₁ ≫ bx) ◁ ε₆.inv) ▷ (ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
          ((n₁ ≫ bx ≫ i₆) ◁ V' ≫ W ▷ (q₃ ≫ F₅ ≫ q₇ ≫ ay)) ⊗≫
          (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [ht₉]; dsimp only [V, V']; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (n₁ ≫ bx) ⊗≫ (n₁ ≫ bx) ◁ ε₆.inv ⊗≫ n₁ ◁ N ▷ k₁ ⊗≫
            t₁.inv ▷ (g₁ ≫ k₁) ⊗≫ 𝟙 (g₁ ≫ k₁)) ▷ (ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
          g₁ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ ay) ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ (nm.inv ≫ nm.hom) ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [V', W]; bicategory
    _ = 𝟙 _ ⊗≫ nb.inv ▷ (ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫ g₁ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ ay) ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ (u₅.inv ≫ u₅.hom) ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [hN, Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **A cell given after an equivalence is the hexagonator between two pentagons.** -/
theorem core_pairKey (π₁ : q₁ ≫ q₂ ≫ ca ≅ n₁ ≫ n₂) (π₂ : q₃ ≫ q₄ ≫ q₅ ≅ k₁ ≫ ax)
    (π₃ : aP ≫ q₇ ≫ ay ≅ aM ≫ a₂) (nb : g₁ ≫ k₁ ≅ n₁ ≫ bx) (nm : F₅ ≫ q₇ ≅ q₄ ≫ g₅)
    (hR : q₁ ≫ bG ≫ aP ≅ g₁ ≫ q₃ ≫ F₅) (e₂ : 𝟙 U₁ ≅ q₂ ≫ ru) (e₃ : 𝟙 U₂ ≅ ca ≫ ci)
    (κ₁ : a₀ ≫ q₁ ⟶ 𝟙 U₁) (t₁ : 𝟙 T₀ ≅ n₁ ≫ i₇) (t₂ : 𝟙 N₁ ≅ n₂ ≫ ic)
    (εM : jP ≫ aM ≅ 𝟙 L₂) (uM : 𝟙 L₁ ≅ aM ≫ jP)
    (htM : uM.hom ▷ aM ⊗≫ aM ◁ εM.hom = (λ_ aM).hom ≫ (ρ_ aM).inv)
    (K : jc ≫ a₂ ≅ 𝟙 L₃) (εy : Rx ≫ ay ≅ 𝟙 L₃) (uy : 𝟙 L₅ ≅ ay ≫ Rx)
    (hty : ay ◁ εy.inv ⊗≫ uy.inv ▷ ay = (ρ_ ay).hom ≫ (λ_ ay).inv)
    (ε₉ : r₉ ≫ q₇ ≅ 𝟙 L₅) (u₉ : 𝟙 L₄ ≅ q₇ ≫ r₉)
    (ht₉ : q₇ ◁ ε₉.inv ⊗≫ u₉.inv ▷ q₇ = (ρ_ q₇).hom ≫ (λ_ q₇).inv)
    (ε₆ : i₆ ≫ k₁ ≅ 𝟙 K₀) (u₅ : 𝟙 K₃ ≅ q₅ ≫ Qc) (εx : ax ≫ jx ⟶ 𝟙 K₀)
    (J₃ : jc ≫ jP ≫ aP ≅ Rx ≫ r₉)
    (hJ₃ : J₃.inv = 𝟙 (Rx ≫ r₉) ⊗≫ K.inv ▷ (Rx ≫ r₉) ⊗≫
      jc ◁ (𝟙 a₂ ⊗≫ εM.inv ▷ a₂ ⊗≫ jP ◁ π₃.inv ⊗≫ 𝟙 ((jP ≫ aP ≫ q₇) ≫ ay)) ▷ (Rx ≫ r₉) ⊗≫
      (jc ≫ jP ≫ aP ≫ q₇) ◁ uy.inv ▷ r₉ ⊗≫ (jc ≫ jP ≫ aP) ◁ u₉.inv ⊗≫ 𝟙 (jc ≫ jP ≫ aP))
    (Z : g₅ ≫ r₉ ⟶ r₈ ≫ F₅) (Ji : Qc ≫ r₈ ⟶ jx ≫ i₆ ≫ q₃)
    (hjoin : 𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫ ax ◁ Ji ▷ F₅ ⊗≫
        εx ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ q₃ ≫ F₅) =
      𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
        i₆ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ r₉) ⊗≫
        (i₆ ≫ q₃) ◁ nm.inv ▷ r₉ ⊗≫ (i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ⊗≫ 𝟙 (i₆ ≫ q₃ ≫ F₅))
    (N : bx ≫ i₆ ⟶ i₇ ≫ g₁)
    (hN : 𝟙 (n₁ ≫ bx) ⊗≫ (n₁ ≫ bx) ◁ ε₆.inv ⊗≫ n₁ ◁ N ▷ k₁ ⊗≫ t₁.inv ▷ (g₁ ≫ k₁) ⊗≫
        𝟙 (g₁ ≫ k₁) = nb.inv)
    (c : ic ≫ i₇ ⟶ (ci ≫ ru) ≫ a₀)
    (hc : 𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ ((q₁ ≫ q₂ ≫ ca) ◁ c) ▷ q₁ ⊗≫
        (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
        q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁ =
      𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ π₁.hom ▷ (ic ≫ i₇ ≫ q₁) ⊗≫
        (n₁ ◁ t₂.inv) ▷ (i₇ ≫ q₁) ⊗≫ t₁.inv ▷ q₁ ⊗≫ 𝟙 q₁)
    (P : (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc ⟶ ci ≫ ru ≫ bG ≫ aM)
    (hP : P ▷ (jP ≫ aP) =
      𝟙 (((ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ jP ≫ aP) ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₃.hom ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ uy.inv) ▷ r₉ ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc) ◁ Z ⊗≫ ((ic ≫ bx ≫ ax) ◁ Ji) ▷ F₅ ⊗≫
        ((ic ≫ bx) ◁ εx) ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫ (ic ◁ N) ▷ (q₃ ≫ F₅) ⊗≫
        (ic ≫ i₇) ◁ hR.inv ⊗≫ c ▷ (q₁ ≫ bG ≫ aP) ⊗≫
        ((ci ≫ ru) ◁ κ₁) ▷ (bG ≫ aP) ⊗≫ ((ci ≫ ru ≫ bG) ◁ uM.hom) ▷ aP ⊗≫
        𝟙 ((ci ≫ ru ≫ bG ≫ aM) ≫ jP ≫ aP)) :
    𝟙 ((q₁ ≫ q₂ ≫ ca) ≫ ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ a₂) ⊗≫
        (q₁ ≫ q₂ ≫ ca) ◁ P ▷ a₂ ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ (ru ≫ bG ≫ aM ≫ a₂) ⊗≫
        q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃.inv ⊗≫
        hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
        (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay) =
      𝟙 ((q₁ ≫ q₂ ≫ ca) ≫ ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ a₂) ⊗≫
        (q₁ ≫ q₂ ≫ ca ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ K.hom ⊗≫
        π₁.hom ▷ (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫ nb.inv ▷ (ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        g₁ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ ay) ⊗≫ 𝟙 ((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay) := by
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : a₂ ≅ (jP ≫ aP ≫ q₇) ≫ ay,
      σ.hom = 𝟙 a₂ ⊗≫ εM.inv ▷ a₂ ⊗≫ jP ◁ π₃.inv ⊗≫ 𝟙 ((jP ≫ aP ≫ q₇) ≫ ay) ∧
        σ.inv = 𝟙 _ ⊗≫ jP ◁ π₃.hom ⊗≫ εM.hom ▷ a₂ ⊗≫ 𝟙 a₂ := by
    refine ⟨(λ_ a₂).symm ≪≫ whiskerRightIso εM.symm a₂ ≪⊗≫ whiskerLeftIso jP π₃.symm ≪⊗≫
      Iso.refl _, ?_, ?_⟩
    · simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.refl_hom]
      bicategory
    · simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv, Iso.refl_inv]
      bicategory
  -- the comparison after the last associator
  have hPa : P ▷ a₂ = ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ◁ σ.hom ⊗≫
      (P ▷ (jP ≫ aP)) ▷ (q₇ ≫ ay) ⊗≫ (ci ≫ ru ≫ bG ≫ aM) ◁ σ.inv := by
    calc
      _ = P ▷ a₂ ⊗≫ (ci ≫ ru ≫ bG ≫ aM) ◁ (σ.hom ≫ σ.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (P ▷ a₂ ≫ (ci ≫ ru ≫ bG ≫ aM) ◁ σ.hom) ⊗≫
            (ci ≫ ru ≫ bG ≫ aM) ◁ σ.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  -- joining after the pentagon
  have hJ := core_joinTransport K εy uy hty ε₉ u₉ ht₉ J₃ σ.hom (hσ ▸ hJ₃)
  rw [hPa, hP, hσ']
  let X := ic ≫ bx ≫ ax ≫ Qc ≫ g₅
  let mid : (X ≫ r₉) ≫ q₇ ≫ ay ⟶ (ic ≫ i₇ ≫ q₁ ≫ bG ≫ aP) ≫ q₇ ≫ ay :=
    𝟙 _ ⊗≫ ((ic ≫ bx) ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫ ax ◁ Ji ▷ F₅ ⊗≫
      εx ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ q₃ ≫ F₅))) ▷ (q₇ ≫ ay) ⊗≫
      (ic ◁ N) ▷ (q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ (ic ≫ i₇) ◁ hR.inv ▷ (q₇ ≫ ay) ⊗≫ 𝟙 _
  let Q := q₁ ≫ q₂ ≫ ca
  calc
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ (jc ◁ σ.hom ⊗≫ J₃.hom ▷ (q₇ ≫ ay)) ⊗≫
          (Q ≫ X) ◁ uy.inv ▷ (r₉ ≫ q₇ ≫ ay) ⊗≫ Q ◁ mid ⊗≫
          (Q ◁ c) ▷ (q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ▷ (bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          (Q ≫ ci ≫ ru ≫ bG) ◁ ((uM.hom ▷ (aP ≫ q₇ ≫ ay) ≫ (aM ≫ jP) ◁ π₃.hom) ⊗≫
            aM ◁ εM.hom ▷ a₂) ⊗≫
          ((q₁ ≫ q₂) ◁ e₃.inv) ▷ (ru ≫ bG ≫ aM ≫ a₂) ⊗≫
          q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃.inv ⊗≫
          hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      dsimp only [X, mid, Q]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫
          (Q ≫ X) ◁ ((ay ◁ εy.inv) ⊗≫ ((ay ≫ Rx) ◁ ε₉.inv ▷ ay ≫
            uy.inv ▷ ((r₉ ≫ q₇) ≫ ay))) ⊗≫ Q ◁ mid ⊗≫
          (Q ◁ c) ▷ (q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ▷ (bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          (Q ≫ ci ≫ ru ≫ bG) ◁ (𝟙 (aP ≫ q₇ ≫ ay) ⊗≫ π₃.hom ⊗≫
            (uM.hom ▷ aM ⊗≫ aM ◁ εM.hom) ▷ a₂ ⊗≫ 𝟙 (aM ≫ a₂)) ⊗≫
          ((q₁ ≫ q₂) ◁ e₃.inv) ▷ (ru ≫ bG ≫ aM ≫ a₂) ⊗≫
          q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃.inv ⊗≫
          hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [hJ, ← whisker_exchange uM.hom π₃.hom]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ (Q ≫ X) ◁ ε₉.inv ▷ ay ⊗≫ Q ◁ mid ⊗≫
          (𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ (Q ◁ c) ▷ q₁ ⊗≫
            (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ⊗≫ 𝟙 (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru)) ▷
              (bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          ((q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ (bG ◁ π₃.hom) ≫
            (𝟙 (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫ q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁) ▷
              (bG ≫ aM ≫ a₂)) ⊗≫
          (q₁ ≫ bG) ◁ π₃.inv ⊗≫
          hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange uy.inv, htM]
      calc
        _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫
              (Q ≫ X) ◁ (ay ◁ εy.inv ⊗≫ uy.inv ▷ ay) ⊗≫ (Q ≫ X) ◁ ε₉.inv ▷ ay ⊗≫ Q ◁ mid ⊗≫
              (Q ◁ c) ▷ (q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
              (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ▷ (bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
              (Q ≫ ci ≫ ru ≫ bG) ◁ π₃.hom ⊗≫
              ((q₁ ≫ q₂) ◁ e₃.inv) ▷ (ru ≫ bG ≫ aM ≫ a₂) ⊗≫
              q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃.inv ⊗≫
              hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
              (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [hty]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ (Q ≫ X) ◁ ε₉.inv ▷ ay ⊗≫ Q ◁ mid ⊗≫
          (𝟙 ((q₁ ≫ q₂ ≫ ca ≫ ic ≫ i₇) ≫ q₁) ⊗≫ (Q ◁ c) ▷ q₁ ⊗≫
            (q₁ ≫ q₂ ≫ ca ≫ ci ≫ ru) ◁ κ₁ ⊗≫ ((q₁ ≫ q₂) ◁ e₃.inv) ▷ ru ⊗≫
            q₁ ◁ e₂.inv ⊗≫ 𝟙 q₁) ▷ (bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          (q₁ ≫ bG) ◁ (π₃.hom ≫ π₃.inv) ⊗≫
          hR.hom ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
          (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ (Q ≫ X) ◁ ε₉.inv ▷ ay ⊗≫ Q ◁ mid ⊗≫
          (π₁.hom ▷ (ic ≫ i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay)) ⊗≫
          (n₁ ◁ t₂.inv) ▷ (i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫
          t₁.inv ▷ (q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫ hR.hom ▷ (q₇ ≫ ay) ⊗≫
          (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [hc, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ π₁.hom ▷ (X ≫ ay) ⊗≫
          (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
          n₁ ◁ (bx ◁ (ax ≫ Qc ≫ g₅) ◁ ε₉.inv ⊗≫
            bx ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
              i₆ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ r₉) ⊗≫
              (i₆ ≫ q₃) ◁ nm.inv ▷ r₉ ⊗≫ (i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ⊗≫ 𝟙 (i₆ ≫ q₃ ≫ F₅)) ▷ q₇ ⊗≫
            N ▷ (q₃ ≫ F₅ ≫ q₇)) ▷ ay ⊗≫
          (((n₁ ≫ i₇) ◁ hR.inv) ≫ t₁.inv ▷ (q₁ ≫ bG ≫ aP)) ▷ (q₇ ≫ ay) ⊗≫
          hR.hom ▷ (q₇ ≫ ay) ⊗≫
          (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
      rw [← hjoin]
      let M' : (X ≫ ay) ⟶ ic ≫ i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay :=
        𝟙 _ ⊗≫ X ◁ ε₉.inv ▷ ay ⊗≫ mid ⊗≫ 𝟙 _
      let M'' : bx ≫ ax ≫ Qc ≫ g₅ ≫ ay ⟶ i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay :=
        𝟙 _ ⊗≫ (bx ≫ ax ≫ Qc ≫ g₅) ◁ ε₉.inv ▷ ay ⊗≫
          (bx ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫ ax ◁ Ji ▷ F₅ ⊗≫
            εx ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ q₃ ≫ F₅))) ▷ (q₇ ≫ ay) ⊗≫
          N ▷ (q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ i₇ ◁ hR.inv ▷ (q₇ ≫ ay) ⊗≫ 𝟙 _
      let post : n₁ ≫ i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay ⟶
          (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay :=
        𝟙 _ ⊗≫ t₁.inv ▷ (q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫ hR.hom ▷ (q₇ ≫ ay) ⊗≫
          (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _
      calc
        _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫
              (Q ◁ M' ≫ π₁.hom ▷ (ic ≫ i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay)) ⊗≫
              (n₁ ◁ t₂.inv) ▷ (i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay) ⊗≫ post := by
          dsimp only [M', post]; bicategory
        _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ π₁.hom ▷ (X ≫ ay) ⊗≫
              n₁ ◁ ((n₂ ≫ ic) ◁ M'' ≫ t₂.inv ▷ (i₇ ≫ q₁ ≫ bG ≫ aP ≫ q₇ ≫ ay)) ⊗≫ post := by
          rw [whisker_exchange π₁.hom M']
          dsimp only [M', M'', mid, X]; bicategory
        _ = _ := by
          rw [whisker_exchange]
          dsimp only [M'', post, X]; bicategory
    _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ π₁.hom ▷ (X ≫ ay) ⊗≫
          (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
          (𝟙 (n₁ ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
            n₁ ◁ (bx ◁ (ax ≫ Qc ≫ g₅) ◁ ε₉.inv ⊗≫
              bx ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
                i₆ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ r₉) ⊗≫
                (i₆ ≫ q₃) ◁ nm.inv ▷ r₉ ⊗≫ (i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ⊗≫
                𝟙 (i₆ ≫ q₃ ≫ F₅)) ▷ q₇ ⊗≫
              N ▷ (q₃ ≫ F₅ ≫ q₇)) ▷ ay ⊗≫
            t₁.inv ▷ (g₁ ≫ q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫
            (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫
            𝟙 ((g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Qc ≫ g₅ ≫ ay)) := by
      rw [whisker_exchange]
      calc
        _ = 𝟙 _ ⊗≫ (Q ≫ X ≫ ay) ◁ K.hom ⊗≫ π₁.hom ▷ (X ≫ ay) ⊗≫
              (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ⊗≫
              n₁ ◁ (bx ◁ (ax ≫ Qc ≫ g₅) ◁ ε₉.inv ⊗≫
                bx ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ ε₆.inv ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
                  i₆ ◁ π₂.inv ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ (i₆ ≫ q₃ ≫ q₄) ◁ u₅.inv ▷ (g₅ ≫ r₉) ⊗≫
                  (i₆ ≫ q₃) ◁ nm.inv ▷ r₉ ⊗≫ (i₆ ≫ q₃ ≫ F₅) ◁ u₉.inv ⊗≫
                  𝟙 (i₆ ≫ q₃ ≫ F₅)) ▷ q₇ ⊗≫
                N ▷ (q₃ ≫ F₅ ≫ q₇)) ▷ ay ⊗≫
              t₁.inv ▷ (g₁ ≫ q₃ ≫ F₅ ≫ q₇ ≫ ay) ⊗≫
              (hR.inv ≫ hR.hom) ▷ (q₇ ≫ ay) ⊗≫
              (g₁ ≫ q₃) ◁ nm.hom ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅.hom ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _ := by
          bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by
      rw [core_pairKeyTail π₂ nb nm ε₉ u₉ ht₉ ε₆ u₅ t₁ N hN]
      dsimp only [Q, X]; bicategory

end Key

end FarTopology.Fusion
