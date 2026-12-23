/-
The module law of joining three below, over plain cells.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The law of joining three below

* `FarTopology.Fusion.core_baseEquation`: a shuffle of one past three gives the law, once the
  comparison is known to be the hexagonator between pentagons.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- An equation after the inverse of an equivalence and a cancellation. -/
theorem core_fromCancel {o p r : B} {ci : o ⟶ p} {ca : p ⟶ o} {f g : o ⟶ r}
    (εc : ci ≫ ca ≅ 𝟙 o) (T : f ⟶ g) (R : ca ≫ f ⟶ ca ≫ g) (h : R = ca ◁ T) :
    𝟙 (ci ≫ ca ≫ f) ⊗≫ ci ◁ R ⊗≫ εc.hom ▷ g ⊗≫ 𝟙 g =
      𝟙 (ci ≫ ca ≫ f) ⊗≫ εc.hom ▷ f ⊗≫ T ⊗≫ 𝟙 g := by
  subst h
  calc
    _ = 𝟙 _ ⊗≫ ((ci ≫ ca) ◁ T ≫ εc.hom ▷ g) ⊗≫ 𝟙 g := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {T₀ U₂ S₀ E V F G L₂ L₃ : B} {q : T₀ ⟶ U₂} {ca : U₂ ⟶ S₀} {ci : S₀ ⟶ U₂}
  {Bx : S₀ ⟶ E} {BV : U₂ ⟶ V} {ac : V ⟶ E} {M : U₂ ⟶ L₂} {gz : L₂ ⟶ F} {i₃ : F ⟶ V}
  {A₁ : V ⟶ F} {A₂ : F ⟶ G} {X₀ : S₀ ⟶ L₃} {jc : L₃ ⟶ L₂} {a₂ : L₂ ⟶ L₃} {gz' : L₃ ⟶ G}
  {jz : G ⟶ F} {C₂ : E ⟶ G} {C₂i : G ⟶ E} {W : T₀ ⟶ L₃}

/-- **A shuffle of one past three gives the law of joining three below.** -/
theorem core_baseEquation (εc : ci ≫ ca ≅ 𝟙 S₀) (e₃ : 𝟙 U₂ ≅ ca ≫ ci)
    (htc : ci ◁ e₃.hom ⊗≫ εc.hom ▷ ci = (ρ_ ci).hom ≫ (λ_ ci).inv)
    (s : ca ≫ Bx ≅ BV ≫ ac) (H₂ : BV ⟶ M ≫ gz ≫ i₃) (π : ac ≫ C₂ ≅ A₁ ≫ A₂)
    (T : Bx ⟶ X₀ ≫ gz' ≫ C₂i) (P : X₀ ≫ jc ≅ ci ≫ M) (n : jc ≫ gz ⟶ gz' ≫ jz)
    (J : jz ≫ i₃ ≫ ac ⟶ C₂i) (nz : gz ≫ A₂ ⟶ a₂ ≫ gz') (K : jc ≫ a₂ ≅ 𝟙 L₃)
    (e₁ : i₃ ≫ A₁ ⟶ 𝟙 F) (e₄ : jz ≫ A₂ ≅ 𝟙 G) (eC : C₂i ≫ C₂ ≅ 𝟙 G)
    (hJ : 𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫ J ▷ C₂ ⊗≫ eC.hom =
      𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ jz ◁ e₁ ▷ A₂ ⊗≫ e₄.hom)
    (hn : 𝟙 (jc ≫ gz ≫ A₂) ⊗≫ n ▷ A₂ ⊗≫ gz' ◁ e₄.hom ⊗≫ 𝟙 gz' =
      𝟙 (jc ≫ gz ≫ A₂) ⊗≫ jc ◁ nz ⊗≫ K.hom ▷ gz' ⊗≫ 𝟙 gz')
    (Θ : q ≫ M ≫ a₂ ⟶ W) (Λ : (q ≫ ca) ≫ X₀ ≅ W)
    (hkey : 𝟙 ((q ≫ ca) ≫ (X₀ ≫ jc) ≫ a₂) ⊗≫ (q ≫ ca) ◁ P.hom ▷ a₂ ⊗≫
        q ◁ e₃.inv ▷ (M ≫ a₂) ⊗≫ Θ =
      𝟙 ((q ≫ ca) ≫ (X₀ ≫ jc) ≫ a₂) ⊗≫ ((q ≫ ca) ≫ X₀) ◁ K.hom ⊗≫ Λ.hom)
    (hsh : 𝟙 (q ≫ BV ≫ A₁ ≫ A₂) ⊗≫
        q ◁ (BV ◁ π.inv ⊗≫ s.inv ▷ C₂ ⊗≫ ca ◁ T ▷ C₂ ⊗≫ (ca ≫ X₀ ≫ gz') ◁ eC.hom) ⊗≫
        Λ.hom ▷ gz' ⊗≫ 𝟙 (W ≫ gz') =
      𝟙 (q ≫ BV ≫ A₁ ≫ A₂) ⊗≫
        q ◁ (H₂ ▷ (A₁ ≫ A₂) ⊗≫ (M ≫ gz) ◁ e₁ ▷ A₂ ⊗≫ M ◁ nz) ⊗≫
        Θ ▷ gz' ⊗≫ 𝟙 (W ≫ gz'))
    (hinj : ∀ {φ ψ : ca ≫ Bx ⟶ ca ≫ X₀ ≫ gz' ≫ C₂i},
      q ◁ φ ▷ C₂ = q ◁ ψ ▷ C₂ → φ = ψ) :
    𝟙 (ci ≫ ca ≫ Bx) ⊗≫ ci ◁ (s.hom ≫ H₂ ▷ ac) ⊗≫ P.inv ▷ (gz ≫ i₃ ≫ ac) ⊗≫
        X₀ ◁ n ▷ (i₃ ≫ ac) ⊗≫ (X₀ ≫ gz') ◁ J ⊗≫ 𝟙 (X₀ ≫ gz' ≫ C₂i) =
      𝟙 (ci ≫ ca ≫ Bx) ⊗≫ εc.hom ▷ Bx ⊗≫ T ⊗≫ 𝟙 (X₀ ≫ gz' ≫ C₂i) := by
  let R : ca ≫ Bx ⟶ ca ≫ X₀ ≫ gz' ≫ C₂i :=
    𝟙 _ ⊗≫ (s.hom ≫ H₂ ▷ ac) ⊗≫ e₃.hom ▷ (M ≫ gz ≫ i₃ ≫ ac) ⊗≫
      ca ◁ (P.inv ▷ (gz ≫ i₃ ≫ ac)) ⊗≫ (ca ≫ X₀) ◁ n ▷ (i₃ ≫ ac) ⊗≫
      (ca ≫ X₀ ≫ gz') ◁ J ⊗≫ 𝟙 _
  have hR : R = ca ◁ T := by
    apply hinj
    -- compared after the pentagon
    let pre : q ≫ BV ≫ A₁ ≫ A₂ ⟶ q ≫ (ca ≫ Bx) ≫ C₂ :=
      q ◁ (BV ◁ π.inv ⊗≫ s.inv ▷ C₂ ⊗≫ 𝟙 ((ca ≫ Bx) ≫ C₂))
    let post : q ≫ (ca ≫ X₀ ≫ gz' ≫ C₂i) ≫ C₂ ⟶ W ≫ gz' :=
      𝟙 _ ⊗≫ (q ≫ ca ≫ X₀ ≫ gz') ◁ eC.hom ⊗≫ Λ.hom ▷ gz' ⊗≫ 𝟙 _
    have main : pre ≫ q ◁ R ▷ C₂ ≫ post = pre ≫ q ◁ (ca ◁ T) ▷ C₂ ≫ post := by
      refine Eq.trans ?_ (Eq.trans hsh.symm (by dsimp only [pre, post]; bicategory))
      let H : BV ≫ A₁ ≫ A₂ ⟶ M ≫ gz ≫ A₂ := H₂ ▷ (A₁ ≫ A₂) ⊗≫ (M ≫ gz) ◁ e₁ ▷ A₂ ⊗≫ 𝟙 _
      let P' : q ≫ M ≫ gz ≫ A₂ ⟶ (q ≫ ca ≫ X₀ ≫ jc) ≫ gz ≫ A₂ :=
        𝟙 _ ⊗≫ q ◁ e₃.hom ▷ (M ≫ gz ≫ A₂) ⊗≫ (q ≫ ca) ◁ P.inv ▷ (gz ≫ A₂) ⊗≫ 𝟙 _
      calc
        _ = 𝟙 _ ⊗≫ q ◁ (BV ◁ π.inv ⊗≫ (s.inv ≫ s.hom) ▷ C₂ ⊗≫ H₂ ▷ (ac ≫ C₂)) ⊗≫
              q ◁ e₃.hom ▷ (M ≫ gz ≫ i₃ ≫ ac ≫ C₂) ⊗≫
              (q ≫ ca) ◁ P.inv ▷ (gz ≫ i₃ ≫ ac ≫ C₂) ⊗≫
              (q ≫ ca ≫ X₀) ◁ n ▷ (i₃ ≫ ac ≫ C₂) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ (J ▷ C₂ ⊗≫ eC.hom) ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by dsimp only [pre, R, post]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ (BV ◁ π.inv ≫ H₂ ▷ (ac ≫ C₂)) ⊗≫
              ((𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫ 𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷
                (gz ≫ i₃ ≫ ac ≫ C₂)) ⊗≫
              (q ≫ ca ≫ X₀) ◁ n ▷ (i₃ ≫ ac ≫ C₂) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ (J ▷ C₂ ⊗≫ eC.hom) ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
              ((q ≫ M) ◁ ((gz ≫ i₃) ◁ π.inv) ≫
                (𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ ((gz ≫ i₃) ≫ ac ≫ C₂)) ⊗≫
              (q ≫ ca ≫ X₀) ◁ n ▷ (i₃ ≫ ac ≫ C₂) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ (J ▷ C₂ ⊗≫ eC.hom) ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
              (𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ ((gz ≫ i₃) ≫ A₁ ≫ A₂) ⊗≫
              (q ≫ ca ≫ X₀) ◁ ((jc ≫ gz) ◁ (i₃ ◁ π.inv) ≫ n ▷ (i₃ ≫ ac ≫ C₂)) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ (J ▷ C₂ ⊗≫ eC.hom) ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
              (𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ ((gz ≫ i₃) ≫ A₁ ≫ A₂) ⊗≫
              (q ≫ ca ≫ X₀) ◁ n ▷ (i₃ ≫ A₁ ≫ A₂) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ (𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫
                J ▷ C₂ ⊗≫ eC.hom) ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
              (𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ ((gz ≫ i₃) ≫ A₁ ≫ A₂) ⊗≫
              (q ≫ ca ≫ X₀) ◁ (n ▷ ((i₃ ≫ A₁) ≫ A₂) ≫ (gz' ≫ jz) ◁ (e₁ ▷ A₂)) ⊗≫
              (q ≫ ca ≫ X₀ ≫ gz') ◁ e₄.hom ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [hJ]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H₂ ▷ (A₁ ≫ A₂) ⊗≫
              ((𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ (gz ≫ (i₃ ≫ A₁) ≫ A₂) ≫
                (q ≫ ca ≫ X₀ ≫ jc) ◁ (gz ◁ e₁ ▷ A₂)) ⊗≫
              (q ≫ ca ≫ X₀) ◁ (𝟙 (jc ≫ gz ≫ A₂) ⊗≫ n ▷ A₂ ⊗≫ gz' ◁ e₄.hom ⊗≫ 𝟙 gz') ⊗≫
              Λ.hom ▷ gz' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ H ⊗≫
              ((𝟙 (q ≫ M) ⊗≫ q ◁ e₃.hom ▷ M ⊗≫ (q ≫ ca) ◁ P.inv ⊗≫
                  𝟙 (q ≫ ca ≫ X₀ ≫ jc)) ▷ (gz ≫ A₂) ≫
                (q ≫ ca ≫ X₀ ≫ jc) ◁ nz) ⊗≫
              (((q ≫ ca) ≫ X₀) ◁ K.hom ⊗≫ Λ.hom) ▷ gz' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, hn]; dsimp only [H]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ (H ⊗≫ M ◁ nz) ⊗≫
              q ◁ e₃.hom ▷ (M ≫ a₂ ≫ gz') ⊗≫ (q ≫ ca) ◁ P.inv ▷ (a₂ ≫ gz') ⊗≫
              (𝟙 ((q ≫ ca) ≫ (X₀ ≫ jc) ≫ a₂) ⊗≫
                ((q ≫ ca) ≫ X₀) ◁ K.hom ⊗≫ Λ.hom) ▷ gz' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ (H ⊗≫ M ◁ nz) ⊗≫
              q ◁ e₃.hom ▷ (M ≫ a₂ ≫ gz') ⊗≫ (q ≫ ca) ◁ (P.inv ≫ P.hom) ▷ (a₂ ≫ gz') ⊗≫
              q ◁ e₃.inv ▷ (M ≫ a₂ ≫ gz') ⊗≫ Θ ▷ gz' ⊗≫ 𝟙 _ := by
          rw [← hkey]; bicategory
        _ = 𝟙 _ ⊗≫ q ◁ (H ⊗≫ M ◁ nz) ⊗≫
              q ◁ (e₃.hom ≫ e₃.inv) ▷ (M ≫ a₂ ≫ gz') ⊗≫ Θ ▷ gz' ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; dsimp only [H]; bicategory
    have h₁ : IsIso pre := by dsimp only [pre, bicategoricalComp]; infer_instance
    have h₂ : IsIso post := by dsimp only [post, bicategoricalComp]; infer_instance
    exact (cancel_mono post).mp ((cancel_epi pre).mp main)
  refine Eq.trans ?_ ((core_fromCancel εc T R hR).trans (by bicategory))
  let S : ci ≫ ca ≫ Bx ⟶ ci ≫ M ≫ gz ≫ i₃ ≫ ac :=
    𝟙 _ ⊗≫ ci ◁ (s.hom ≫ H₂ ▷ ac) ⊗≫ 𝟙 _
  let Y : ci ≫ M ≫ gz ≫ i₃ ≫ ac ⟶ X₀ ≫ gz' ≫ C₂i :=
    𝟙 _ ⊗≫ P.inv ▷ (gz ≫ i₃ ≫ ac) ⊗≫ X₀ ◁ n ▷ (i₃ ≫ ac) ⊗≫ (X₀ ≫ gz') ◁ J ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ S ⊗≫ ((ρ_ ci).hom ≫ (λ_ ci).inv) ▷ (M ≫ gz ≫ i₃ ≫ ac) ⊗≫ Y ⊗≫ 𝟙 _ := by
      dsimp only [S, Y]; bicategory
    _ = 𝟙 _ ⊗≫ S ⊗≫ ci ◁ e₃.hom ▷ (M ≫ gz ≫ i₃ ≫ ac) ⊗≫
          (εc.hom ▷ (ci ≫ M ≫ gz ≫ i₃ ≫ ac) ≫ 𝟙 S₀ ◁ Y) ⊗≫ 𝟙 _ := by
      rw [← htc]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp only [S, Y, R]; bicategory

end FarTopology.Fusion
