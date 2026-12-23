/-
Networks of trivalent vertices between modules of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumSl2.WeylVertex
import Canon.Lemmas.Semisimple.TensorPowAssociator

/-!
# Networks of trivalent vertices of modules of quantum `sl₂`

A tetrahedral network, cut open at one edge, is an endomorphism of the module `V_d` of quantum `sl₂`
on this edge.  It is the restriction of a morphism of the Temperley–Lieb category.

* `Published3.QuantumSl2.weylNetwork_eq`
-/

universe v u

namespace Published3.QuantumSl2

open CategoryTheory TemperleyLiebB Recoupling
open CategoryTheory.MonoidalCategory hiding tensorHom tensorHom_comp_tensorHom
open CategoryTheory.Semisimple (tensorPowAddIso tensorPowAddIso_assoc)
open _root_.QuantumSl2 (TiltingCat)
open QuantumGroup (qInt)

section Abstract

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Four morphisms between objects with inclusions into others, on which they are restrictions. -/
private theorem network_aux {A B D N M X X' TA TB TD TN TM TX TX' Tan Tbc Tab Tmc T T' : C}
    {v₁ : X ⟶ A ⊗ N} {v₂ : N ⟶ B ⊗ D} {w₁ : A ⊗ B ⟶ M} {w₂ : M ⊗ D ⟶ X'}
    {iA : A ⟶ TA} {iB : B ⟶ TB} {iD : D ⟶ TD} {iN : N ⟶ TN} {iM : M ⟶ TM} {iX : X ⟶ TX}
    {r : TX' ⟶ X'} {p₁ : Tan ≅ TA ⊗ TN} {p₂ : Tbc ≅ TB ⊗ TD} {p₃ : T ≅ TA ⊗ Tbc}
    {p₄ : Tab ≅ TA ⊗ TB} {p₅ : T' ≅ Tab ⊗ TD} {p₆ : Tmc ≅ TM ⊗ TD} {e : T ⟶ T'}
    {f₁ : TX ⟶ Tan} {f₂ : TN ⟶ Tbc} {g₁ : Tab ⟶ TM} {g₂ : Tmc ⟶ TX'} {F : Tan ⟶ T} {G : T' ⟶ Tmc}
    (h₁ : v₁ ≫ (iA ⊗ₘ iN) = iX ≫ f₁ ≫ p₁.hom) (h₂ : v₂ ≫ (iB ⊗ₘ iD) = iN ≫ f₂ ≫ p₂.hom)
    (h₃ : w₁ ≫ iM = (iA ⊗ₘ iB) ≫ p₄.inv ≫ g₁) (h₄ : w₂ = (iM ⊗ₘ iD) ≫ p₆.inv ≫ g₂ ≫ r)
    (h₅ : F ≫ p₃.hom = p₁.hom ≫ (𝟙 TA ⊗ₘ f₂)) (h₆ : G ≫ p₆.hom = p₅.hom ≫ (g₁ ⊗ₘ 𝟙 TD))
    (h₇ : p₃.hom ≫ TA ◁ p₂.hom = e ≫ p₅.hom ≫ p₄.hom ▷ TD ≫ (α_ _ _ _).hom) :
    v₁ ≫ A ◁ v₂ ≫ (α_ _ _ _).inv ≫ w₁ ▷ D ≫ w₂ = iX ≫ (f₁ ≫ F ≫ e ≫ G ≫ g₂) ≫ r := by
  have h₈ : g₁ ▷ TD ≫ p₆.inv = p₅.inv ≫ G := by
    rw [Iso.comp_inv_eq, Category.assoc, h₆, Iso.inv_hom_id_assoc, tensorHom_id]
  have h₉ : w₁ ▷ D ≫ (iM ⊗ₘ iD) = ((iA ⊗ₘ iB) ⊗ₘ iD) ≫ p₄.inv ▷ TD ≫ g₁ ▷ TD := by
    rw [← comp_whiskerRight, ← tensorHom_id, ← tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, h₃,
      Category.id_comp, Category.comp_id]
  have h₁₀ : A ◁ v₂ ≫ (iA ⊗ₘ (iB ⊗ₘ iD)) = (iA ⊗ₘ iN) ≫ TA ◁ f₂ ≫ TA ◁ p₂.hom := by
    rw [← whiskerLeft_comp, ← id_tensorHom, ← id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, h₂,
      Category.id_comp, Category.comp_id]
  rw [id_tensorHom] at h₅
  rw [h₄, reassoc_of% h₉, reassoc_of% h₈, ← associator_inv_naturality_assoc, reassoc_of% h₁₀,
    reassoc_of% h₁, ← reassoc_of% h₅, reassoc_of% h₇]
  simp

end Abstract

variable {k : Type u} [Field k] {q : kˣ} {a b c m n d : ℕ}
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → qInt q (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → qInt q (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → qInt q (j : ℤ) ≠ 0}
  {hm : ∀ j : ℕ, 1 ≤ j → j ≤ m → qInt q (j : ℤ) ≠ 0}
  {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → qInt q (j : ℤ) ≠ 0}
  {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → qInt q (j : ℤ) ≠ 0}

/-- The vertex absorbs the Jones–Wenzl element of its lower leg. -/
theorem jonesWenzl_comp_vertex {δ : k}
    (hΔc : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) ≫ vertex k δ a b c =
      vertex k δ a b c := by
  by_cases h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]
  · have key : ∀ {A B : TLCat k δ} (w : A ⟶ A) (u : A ⟶ B), w ≫ w = w → w ≫ w ≫ u = w ≫ u :=
      fun w u hw => by rw [← Category.assoc, hw]
    rw [vertex, dif_pos h]
    exact key _ _ (jonesWenzl_mul_self hΔc)
  · rw [vertex, dif_neg h]
    exact Limits.comp_zero

/-- The reflected vertex absorbs the Jones–Wenzl element of its upper leg. -/
theorem covertex_comp_jonesWenzl {δ : k}
    (hΔc : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    covertex k δ a b c ≫ (jonesWenzl k δ c : TLCat.obj k δ c ⟶ TLCat.obj k δ c) =
      covertex k δ a b c := by
  refine Eq.trans ?_ (congrArg flipLin (jonesWenzl_comp_vertex (a := a) (b := b) hΔc))
  refine Eq.trans ?_ (flipLin_compose δ (jonesWenzl k δ c) (vertex k δ a b c)).symm
  exact congrArg (compose δ (covertex k δ a b c)) (flip_jonesWenzl hΔc).symm

/-- The projection of the upper leg does not change the reflected vertex. -/
theorem weylCovertex_comp_i :
    weylCovertex q ha hb hc ≫ (weylSummand q c hc).i =
      ((weylSummand q a ha).i ⊗ₘ (weylSummand q b hb).i) ≫
        (tensorPowAddIso (TiltingCat.fundamental q) a b).inv ≫
          (diagramFunctor q).map (covertex k _ a b c) := by
  have key : ∀ {A B C D E : TiltingCat q} (f : A ⟶ B) (g : B ⟶ C) (x : C ⟶ D) (r : D ⟶ E)
      (i : E ⟶ D), x ≫ r ≫ i = x → (f ≫ g ≫ x ≫ r) ≫ i = f ≫ g ≫ x := fun f g x r i h => by
    simp only [Category.assoc, h]
  refine key _ _ _ _ _ ((congrArg (_ ≫ ·) diagramHom_jonesWenzl.symm).trans ?_)
  refine ((diagramFunctor q).map_comp _ _).symm.trans ?_
  exact congrArg _ (covertex_comp_jonesWenzl (isUnit_eval_S hc))

/-- A tetrahedral network of modules of quantum `sl₂`, cut open at the edge `d`, is the restriction
of the network of vertices of recoupling theory. -/
theorem weylNetwork_eq :
    weylVertex q ha hn hd ≫ tiltingWeyl q a ha ◁ weylVertex q hb hc hn ≫ (α_ _ _ _).inv ≫
        weylCovertex q ha hb hm ▷ tiltingWeyl q c hc ≫ weylCovertex q hm hc hd =
      (weylSummand q d hd).i ≫ (diagramFunctor q).map (vertex k _ a n d ≫
        TemperleyLiebB.tensorHom (𝟙 _) (vertex k _ b c n) ≫
          eqToHom (congrArg (TLCat.obj k _) (Nat.add_assoc a b c).symm) ≫
            TemperleyLiebB.tensorHom (covertex k _ a b m) (𝟙 _) ≫ covertex k _ m c d) ≫
        (weylSummand q d hd).r := by
  have key : ∀ {A B D E F G : TLCat k (-(q : k) - (q : k)⁻¹)} (f₁ : A ⟶ B) (f₂ : B ⟶ D)
      (e : D = E) (f₃ : E ⟶ F) (f₄ : F ⟶ G), (diagramFunctor q).map f₁ ≫
        (diagramFunctor q).map f₂ ≫ eqToHom (congrArg _ e) ≫ (diagramFunctor q).map f₃ ≫
          (diagramFunctor q).map f₄ = (diagramFunctor q).map (f₁ ≫ f₂ ≫ eqToHom e ≫ f₃ ≫ f₄) := by
    intro A B D E F G f₁ f₂ e f₃ f₄
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map]
  refine (network_aux (weylVertex_comp_i (ha := ha) (hb := hn) (hc := hd))
    (weylVertex_comp_i (ha := hb) (hb := hc) (hc := hn))
    (weylCovertex_comp_i (ha := ha) (hb := hb) (hc := hm)) (w₂ := weylCovertex q hm hc hd) rfl
    (F := (diagramFunctor q).map (TemperleyLiebB.tensorHom (𝟙 _) (vertex k _ b c n)))
    (G := (diagramFunctor q).map (TemperleyLiebB.tensorHom (covertex k _ a b m) (𝟙 _)))
    ((diagramHom_tensorLin _ _).trans ?_) ((diagramHom_tensorLin _ _).trans ?_)
    (tensorPowAddIso_assoc _ a b c)).trans ?_
  · exact congrArg (fun z => _ ≫ (z ⊗ₘ _)) (diagramHom_id q a)
  · exact congrArg (fun z => _ ≫ (_ ⊗ₘ z)) (diagramHom_id q c)
  · exact congrArg (fun z => (weylSummand q d hd).i ≫ z ≫ (weylSummand q d hd).r) (key _ _ _ _ _)

end Published3.QuantumSl2
