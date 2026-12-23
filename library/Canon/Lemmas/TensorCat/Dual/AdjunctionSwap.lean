/-
An adjunction of semisimple finite bimodule categories can be turned around: the right
adjoints of its unit and counit are the counit and unit of an adjunction in the other
direction.
-/
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjunctionChain

/-!
# Turning an adjunction of bimodule categories around

In the 3-category of finite tensor categories let `F ⊣ G` be an adjunction of 1-morphisms
(`TensorCat.FinBimodCat.Adjunction`), with unit `η : A ⟶ GF` and counit `ε : FG ⟶ B`. When
the 2-morphisms in sight have right adjoints, the right adjoints `εᴿ : B ⟶ FG` and
`ηᴿ : GF ⟶ A` are the unit and the counit of an adjunction `G ⊣ F`: each zigzag composite of
the new adjunction is the right adjoint of a zigzag composite of the old one, because taking
right adjoints commutes with the composition of 2-morphisms along an object
(`Composite.IsInduced.of_adjunction`), and a right adjoint of a 2-morphism isomorphic to an
identity is isomorphic to an identity.

## Main results

* `CategoryTheory.Bicategory.adjunctionOfIso`: mutually inverse 1-morphisms of a bicategory
  are adjoint.
* `CategoryTheory.Bicategory.nonempty_iso_id_of_adjunction`: if a composite of three
  1-morphisms with right adjoints is isomorphic to an identity, so is the composite of the
  right adjoints.
* `TensorCat.FinBimodCat.Adjunction.exists_swap`: an adjunction `F ⊣ G` of finite semisimple
  bimodule categories, with semisimple composites, gives an adjunction `G ⊣ F` with the same
  two composites.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Mutually inverse 1-morphisms of a bicategory are adjoint: isomorphisms `𝟙 a ≅ f ≫ g` and
`g ≫ f ≅ 𝟙 b` give an adjunction `f ⊣ g`, whose unit is the first isomorphism and whose
counit is the second one corrected so that the triangle identities hold. -/
def adjunctionOfIso {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    Adjunction f g where
  unit := η.hom
  counit := (adjointifyCounit η ε).hom
  left_triangle := congrArg Iso.hom (adjointifyCounit_left_triangle η ε)
  right_triangle := right_triangle_of_left_triangle η (adjointifyCounit η ε)
    (congrArg Iso.hom (adjointifyCounit_left_triangle η ε))

/-- If a composite `f₁ ≫ f₂ ≫ f₃` of three 1-morphisms of a bicategory is isomorphic to an
identity and `f₁ ⊣ g₁`, `f₂ ⊣ g₂`, `f₃ ⊣ g₃`, then the composite `g₃ ≫ g₂ ≫ g₁` of the right
adjoints is isomorphic to an identity: it is right adjoint to `f₁ ≫ f₂ ≫ f₃`, the identity
is right adjoint to itself, and isomorphic 1-morphisms have isomorphic right adjoints. -/
theorem nonempty_iso_id_of_adjunction {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    {f₃ : c ⟶ a} {g₃ : a ⟶ c} (adj₁ : Adjunction f₁ g₁) (adj₂ : Adjunction f₂ g₂)
    (adj₃ : Adjunction f₃ g₃) (φ : f₁ ≫ f₂ ≫ f₃ ≅ 𝟙 a) : Nonempty (g₃ ≫ g₂ ≫ g₁ ≅ 𝟙 a) :=
  ⟨(α_ g₃ g₂ g₁).symm ≪≫
    conjugateIsoEquiv (adj₁.comp (adj₂.comp adj₃)) (Adjunction.id a) φ.symm⟩

end CategoryTheory.Bicategory

namespace TensorCat

open CategoryTheory

universe u

namespace FinBimodCat

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A}

/-- An adjunction of finite semisimple bimodule categories can be turned around. Let `F ⊣ G`
be an adjunction of 1-morphisms `F : A → B` and `G : B → A` of the 3-category of finite
tensor categories, with composites `GF` and `FG`, and assume that `B`, `F`, `G`, `GF` and
every composite of `GF` with `F` on either side are semisimple. Then there is an adjunction
`G ⊣ F` with the same composites, now `FG` in the role of `GF` and conversely: its unit is a
right adjoint of the counit of `F ⊣ G`, its counit is a right adjoint of the unit, and its
zigzag composites are right adjoints of those of `F ⊣ G`. The semisimplicity is used only to
have right adjoints of the unit, of the counit and of the four 2-morphisms that they induce
in the zigzag composites (`FinBimodCat.exists_rightAdjoint_of_isSemisimple`). -/
theorem Adjunction.exists_swap (adj : Adjunction F G) [IsSemisimple B.carrier]
    [IsSemisimple F.carrier] [IsSemisimple G.carrier] [IsSemisimple adj.GF.carrier]
    (hX : ∀ X : FinBimodCat k A B, Nonempty (Composite adj.GF F X) → IsSemisimple X.carrier)
    (hY : ∀ X : FinBimodCat k B A, Nonempty (Composite G adj.GF X) → IsSemisimple X.carrier) :
    ∃ adj' : Adjunction G F, adj'.GF = adj.FG ∧ adj'.FG = adj.GF := by
  have : IsSemisimple (regular B).carrier := ‹IsSemisimple B.carrier›
  obtain ⟨unit', ⟨aε⟩⟩ := exists_rightAdjoint_of_isSemisimple adj.counit
  obtain ⟨counit', ⟨aη⟩⟩ := exists_rightAdjoint_of_isSemisimple adj.unit
  obtain ⟨X₁, Y₁, cX₁, cY₁, h₁, a, h₂, hh₁, ha, hh₂, ⟨φ⟩⟩ := adj.left_zigzag
  obtain ⟨X₂, Y₂, cX₂, cY₂, k₁, b, b', k₂, hk₁, hb, ⟨ψ₁⟩, ⟨ψ₂⟩, hk₂, ⟨ψ⟩⟩ := adj.right_zigzag
  have := hX X₁ ⟨cX₁⟩
  have := hY X₂ ⟨cX₂⟩
  obtain ⟨h₁', ⟨ah₁⟩⟩ := exists_rightAdjoint_of_isSemisimple h₁
  obtain ⟨h₂', ⟨ah₂⟩⟩ := exists_rightAdjoint_of_isSemisimple h₂
  obtain ⟨k₁', ⟨ak₁⟩⟩ := exists_rightAdjoint_of_isSemisimple k₁
  obtain ⟨k₂', ⟨ak₂⟩⟩ := exists_rightAdjoint_of_isSemisimple k₂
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
  refine ⟨⟨adj.FG, adj.compFG, adj.GF, adj.compGF, unit', counit', ?_, ?_⟩, rfl, rfl⟩
  · exact ⟨Y₂, X₂, cY₂, cX₂, k₂', b, k₁',
      hk₂.of_adjunction aε (Bicategory.Adjunction.id G) ak₂, hb,
      hk₁.of_adjunction (Bicategory.Adjunction.id G) aη ak₁,
      Bicategory.nonempty_iso_id_of_adjunction ak₁ (Bicategory.adjunctionOfIso ψ₁.symm ψ₂) ak₂
        ψ⟩
  · exact ⟨Y₁, X₁, cY₁, cX₁, h₂', a, a₀', h₁',
      hh₂.of_adjunction (Bicategory.Adjunction.id F) aε ah₂, ha, ⟨κ₂⟩, ⟨κ₁⟩,
      hh₁.of_adjunction aη (Bicategory.Adjunction.id F) ah₁,
      Bicategory.nonempty_iso_id_of_adjunction ah₁ (Bicategory.adjunctionOfIso κ₁.symm κ₂) ah₂
        φ⟩

end FinBimodCat

end TensorCat
