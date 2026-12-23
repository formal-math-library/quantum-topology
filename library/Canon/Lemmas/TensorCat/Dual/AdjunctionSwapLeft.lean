/-
An adjunction of finite bimodule categories can be turned around when its unit and its
counit have left adjoints.
-/
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap

/-!
# Turning an adjunction of bimodule categories around with left adjoints

In the 3-category of finite tensor categories let `F ⊣ G` be an adjunction of 1-morphisms
(`TensorCat.FinBimodCat.Adjunction`), with unit `η : A ⟶ GF` and counit `ε : FG ⟶ B`. If
`η` and `ε` have left adjoints `ηᴸ : GF ⟶ A` and `εᴸ : B ⟶ FG`, then `εᴸ` and `ηᴸ` are the
unit and the counit of an adjunction `G ⊣ F`. No semisimplicity is needed: the four
2-morphisms that `η` and `ε` induce in the zigzag composites have left adjoints, induced by
`ηᴸ` and `εᴸ`, so each zigzag composite of the new adjunction is the left adjoint of a
zigzag composite of the old one, and a left adjoint of a 2-morphism isomorphic to an
identity is isomorphic to an identity. This is the mirror image of
`TensorCat.FinBimodCat.Adjunction.exists_swap`, which uses right adjoints.

## Main results

* `CategoryTheory.Bicategory.nonempty_iso_id_of_leftAdjunction`: if a composite of three
  1-morphisms with left adjoints is isomorphic to an identity, so is the composite of the
  left adjoints.
* `TensorCat.FinBimodCat.Composite.IsInduced.exists_leftAdjoint`: a 2-morphism induced on
  composites by 2-morphisms with left adjoints has a left adjoint, induced by the left
  adjoints.
* `TensorCat.FinBimodCat.Adjunction.exists_swap_of_leftAdjoint`: an adjunction `F ⊣ G` whose
  unit and counit have left adjoints gives an adjunction `G ⊣ F` with the same two
  composites.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- If a composite `f₁ ≫ f₂ ≫ f₃` of three 1-morphisms of a bicategory is isomorphic to an
identity and `g₁ ⊣ f₁`, `g₂ ⊣ f₂`, `g₃ ⊣ f₃`, then the composite `g₃ ≫ g₂ ≫ g₁` of the left
adjoints is isomorphic to an identity: it is left adjoint to `f₁ ≫ f₂ ≫ f₃`, the identity
is left adjoint to itself, and isomorphic 1-morphisms have isomorphic left adjoints. -/
theorem nonempty_iso_id_of_leftAdjunction {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {f₃ : c ⟶ a} {g₃ : a ⟶ c} (adj₁ : Adjunction g₁ f₁) (adj₂ : Adjunction g₂ f₂)
    (adj₃ : Adjunction g₃ f₃) (φ : f₁ ≫ f₂ ≫ f₃ ≅ 𝟙 a) : Nonempty (g₃ ≫ g₂ ≫ g₁ ≅ 𝟙 a) :=
  ⟨(conjugateIsoEquiv (Adjunction.id a) (adj₃.comp (adj₂.comp adj₁))).symm
    (φ.symm ≪≫ (α_ f₁ f₂ f₃).symm)⟩

end CategoryTheory.Bicategory

namespace TensorCat

open CategoryTheory

universe u

namespace FinBimodCat

section LeftAdjoint

variable {k : Type u} [Field k] {A B C : FinTensorCat.{u, u, u + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'} {H : P ⟶ P'}
  {F' : M' ⟶ M} {G' : N' ⟶ N}

/-- Taking left adjoints commutes with the composition of 2-morphisms along an object: if
the 2-morphism `H : P ⟶ P'` between composites of finite bimodule categories is induced by
`F : M ⟶ M'` and `G : N ⟶ N'`, and `F' ⊣ F` and `G' ⊣ G` in the bicategories of finite
bimodule categories, then `H` has a left adjoint `H' : P' ⟶ P` induced by `F'` and `G'`.
Indeed `F'` and `G'` induce some 2-morphism `P' ⟶ P`, and 2-morphisms induced by adjoint
2-morphisms are adjoint (`Composite.IsInducedIso.nonempty_adjunction`). -/
theorem Composite.IsInduced.exists_leftAdjoint (h : c.IsInduced c' F G H)
    (aF : Bicategory.Adjunction F' F) (aG : Bicategory.Adjunction G' G) :
    ∃ H' : P' ⟶ P, c'.IsInduced c F' G' H' ∧ Nonempty (Bicategory.Adjunction H' H) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨K, e', he'⟩ := c'.isRelativeDeligneProduct.exists_isInducedFunctor
    P.isFiniteAbelian.abelian c'.isBimoduleBalanced c.isBimoduleBalanced
    (fun a => P'.leftAction_bilinear.1 a) (fun x => P'.rightAction_bilinear.1 x)
    (fun a => P.leftAction_bilinear.1 a) (fun x => P.rightAction_bilinear.1 x) F' G'
  exact ⟨K, ⟨e', he'⟩, Composite.IsInducedIso.nonempty_adjunction he' he aF aG⟩

end LeftAdjoint

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

/-- An adjunction of finite bimodule categories whose unit and counit have left adjoints can
be turned around. Let `F ⊣ G` be an adjunction of 1-morphisms `F : A → B` and `G : B → A` of
the 3-category of finite tensor categories, with composites `GF` and `FG`, and let the
2-morphisms `u : GF ⟶ A` and `c : B ⟶ FG` be left adjoints of its unit and of its counit.
Then there is an adjunction `G ⊣ F` with the same composites, now `FG` in the role of `GF`
and conversely: its unit is `c`, its counit is `u`, and its zigzag composites are left
adjoints of those of `F ⊣ G`. -/
theorem Adjunction.exists_swap_of_leftAdjoint (adj : Adjunction F G)
    {u : adj.GF ⟶ regular A} (hu : Nonempty (Bicategory.Adjunction u adj.unit))
    {c : regular B ⟶ adj.FG} (hc : Nonempty (Bicategory.Adjunction c adj.counit)) :
    ∃ adj' : Adjunction G F, adj'.GF = adj.FG ∧ adj'.FG = adj.GF := by
  obtain ⟨au⟩ := hu
  obtain ⟨ac⟩ := hc
  obtain ⟨X₁, Y₁, cX₁, cY₁, h₁, a, h₂, hh₁, ha, hh₂, ⟨φ⟩⟩ := adj.left_zigzag
  obtain ⟨X₂, Y₂, cX₂, cY₂, k₁, b, b', k₂, hk₁, hb, ⟨ψ₁⟩, ⟨ψ₂⟩, hk₂, ⟨ψ⟩⟩ := adj.right_zigzag
  obtain ⟨h₁', hh₁', ⟨ah₁⟩⟩ := hh₁.exists_leftAdjoint au (Bicategory.Adjunction.id F)
  obtain ⟨h₂', hh₂', ⟨ah₂⟩⟩ := hh₂.exists_leftAdjoint (Bicategory.Adjunction.id F) ac
  obtain ⟨k₁', hk₁', ⟨ak₁⟩⟩ := hk₁.exists_leftAdjoint (Bicategory.Adjunction.id G) au
  obtain ⟨k₂', hk₂', ⟨ak₂⟩⟩ := hk₂.exists_leftAdjoint ac (Bicategory.Adjunction.id G)
  -- the associator `a` of the first zigzag has an inverse
  obtain ⟨a₀, a₀', ha₀, ⟨θ₁⟩, ⟨θ₂⟩⟩ :=
    Composite.exists_isAssociator adj.compGF cX₁ adj.compFG cY₁
  obtain ⟨θ⟩ : Nonempty (a ≅ a₀) :=
    IsAssociator.nonempty_iso adj.compGF.isRelativeDeligneProduct cX₁.isRelativeDeligneProduct
      Y₁.isFiniteAbelian.abelian (fun γ => adj.GF.rightAction_bilinear.1 γ)
      (fun α => X₁.leftAction_bilinear.1 α) (fun d => X₁.rightAction_bilinear.1 d)
      (fun α => Y₁.leftAction_bilinear.1 α) (fun d => Y₁.rightAction_bilinear.1 d) ha ha₀
  let κ₁ : a ≫ a₀' ≅ 𝟙 X₁ := Bicategory.whiskerRightIso θ a₀' ≪≫ θ₁
  let κ₂ : a₀' ≫ a ≅ 𝟙 Y₁ := Bicategory.whiskerLeftIso a₀' θ ≪≫ θ₂
  refine ⟨⟨adj.FG, adj.compFG, adj.GF, adj.compGF, c, u, ?_, ?_⟩, rfl, rfl⟩
  · exact ⟨Y₂, X₂, cY₂, cX₂, k₂', b, k₁', hk₂', hb, hk₁',
      Bicategory.nonempty_iso_id_of_leftAdjunction ak₁ (Bicategory.adjunctionOfIso ψ₂.symm ψ₁)
        ak₂ ψ⟩
  · exact ⟨Y₁, X₁, cY₁, cX₁, h₂', a, a₀', h₁', hh₂', ha, ⟨κ₂⟩, ⟨κ₁⟩, hh₁',
      Bicategory.nonempty_iso_id_of_leftAdjunction ah₁ (Bicategory.adjunctionOfIso κ₂.symm κ₁)
        ah₂ φ⟩

end FinBimodCat

end TensorCat
