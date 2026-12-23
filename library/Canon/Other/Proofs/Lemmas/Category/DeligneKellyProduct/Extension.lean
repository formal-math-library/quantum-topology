import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Functors and transformations out of a Deligne–Kelly product

The universal property of a Deligne–Kelly product is an equivalence of groupoids. As the targets
have biproducts, it also holds for all natural transformations: a transformation `τ : G ⟶ G'` is
recovered from the automorphism `𝟙 + τ` of `G ⊞ G'`. So cocontinuous linear functors out of a
product, and natural transformations between them, are given on pairs.
-/

open CategoryTheory Limits

namespace Canon

universe w v u₁ u₂ u u'

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

section Biproduct

variable [HasBinaryBiproducts (P ⥤ L)] {G G' : P ⥤ L}

/-- The biproduct of two cocontinuous linear functors is cocontinuous and linear. -/
theorem IsCocontinuousLinear.biprod (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') : IsCocontinuousLinear k (G ⊞ G') := by
  have := hG.additive; have := hG.linear; have := hG.preservesColimits
  have := hG'.additive; have := hG'.linear; have := hG'.preservesColimits
  let i₁ : G ⟶ G ⊞ G' := biprod.inl
  let i₂ : G' ⟶ G ⊞ G' := biprod.inr
  have ext : ∀ {X : P} {Z : L} {f g : (G ⊞ G').obj X ⟶ Z},
      i₁.app X ≫ f = i₁.app X ≫ g → i₂.app X ≫ f = i₂.app X ≫ g → f = g :=
    fun {X Z f g} h₁ h₂ ↦ by
      have h : (biprod.fst : G ⊞ G' ⟶ G).app X ≫ i₁.app X +
          (biprod.snd : G ⊞ G' ⟶ G').app X ≫ i₂.app X = 𝟙 _ :=
        congr_app (biprod.total (X := G) (Y := G')) X
      rw [← Category.id_comp f, ← Category.id_comp g, ← h]
      simp [h₁, h₂]
  have n₁ : ∀ {X Y : P} (f : X ⟶ Y), i₁.app X ≫ (G ⊞ G').map f = G.map f ≫ i₁.app Y :=
    fun f ↦ (i₁.naturality f).symm
  have n₂ : ∀ {X Y : P} (f : X ⟶ Y), i₂.app X ≫ (G ⊞ G').map f = G'.map f ≫ i₂.app Y :=
    fun f ↦ (i₂.naturality f).symm
  refine ⟨⟨fun {X Y f g} ↦ ext
      (by rw [Preadditive.comp_add, n₁, n₁, n₁, G.map_add, Preadditive.add_comp])
      (by rw [Preadditive.comp_add, n₂, n₂, n₂, G'.map_add, Preadditive.add_comp])⟩,
    ⟨fun {X Y} f r ↦ ext (by rw [Linear.comp_smul, n₁, n₁, G.map_smul, Linear.smul_comp])
      (by rw [Linear.comp_smul, n₂, n₂, G'.map_smul, Linear.smul_comp])⟩,
    ⟨fun {J _} ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩⟩
  have hc₁ := isColimitOfPreserves G hc
  have hc₂ := isColimitOfPreserves G' hc
  refine ⟨{
    desc := fun s ↦
      (biprod.fst : G ⊞ G' ⟶ G).app _ ≫ hc₁.desc ⟨s.pt, ?_⟩ +
        (biprod.snd : G ⊞ G' ⟶ G').app _ ≫ hc₂.desc ⟨s.pt, ?_⟩
    fac := fun s j ↦ ?_
    uniq := fun s m hm ↦ ?_ }⟩
  · exact
      { app := fun j ↦ i₁.app (K.obj j) ≫ s.ι.app j
        naturality := fun j j' f ↦ by
          have := s.w f
          dsimp at this ⊢
          rw [Category.comp_id, ← reassoc_of% n₁, this] }
  · exact
      { app := fun j ↦ i₂.app (K.obj j) ≫ s.ι.app j
        naturality := fun j j' f ↦ by
          have := s.w f
          dsimp at this ⊢
          rw [Category.comp_id, ← reassoc_of% n₂, this] }
  · have e₁₁ : ∀ X, i₁.app X ≫ (biprod.fst : G ⊞ G' ⟶ G).app X = 𝟙 _ :=
      congr_app (biprod.inl_fst (X := G) (Y := G'))
    have e₁₂ : ∀ X, i₁.app X ≫ (biprod.snd : G ⊞ G' ⟶ G').app X = 0 :=
      congr_app (biprod.inl_snd (X := G) (Y := G'))
    have e₂₁ : ∀ X, i₂.app X ≫ (biprod.fst : G ⊞ G' ⟶ G).app X = 0 :=
      congr_app (biprod.inr_fst (X := G) (Y := G'))
    have e₂₂ : ∀ X, i₂.app X ≫ (biprod.snd : G ⊞ G' ⟶ G').app X = 𝟙 _ :=
      congr_app (biprod.inr_snd (X := G) (Y := G'))
    dsimp
    refine ext ?_ ?_
    · rw [reassoc_of% n₁, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% e₁₁,
        reassoc_of% e₁₂, zero_comp, comp_zero, add_zero]
      exact hc₁.fac _ j
    · rw [reassoc_of% n₂, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% e₂₁,
        reassoc_of% e₂₂, zero_comp, comp_zero, zero_add]
      exact hc₂.fac _ j
  · have e₁₁ : i₁.app c.pt ≫ (biprod.fst : G ⊞ G' ⟶ G).app c.pt = 𝟙 _ :=
      congr_app (biprod.inl_fst (X := G) (Y := G')) _
    have e₁₂ : i₁.app c.pt ≫ (biprod.snd : G ⊞ G' ⟶ G').app c.pt = 0 :=
      congr_app (biprod.inl_snd (X := G) (Y := G')) _
    have e₂₁ : i₂.app c.pt ≫ (biprod.fst : G ⊞ G' ⟶ G).app c.pt = 0 :=
      congr_app (biprod.inr_fst (X := G) (Y := G')) _
    have e₂₂ : i₂.app c.pt ≫ (biprod.snd : G ⊞ G' ⟶ G').app c.pt = 𝟙 _ :=
      congr_app (biprod.inr_snd (X := G) (Y := G')) _
    refine ext ?_ ?_
    · rw [Preadditive.comp_add]
      dsimp
      rw [reassoc_of% e₁₁, reassoc_of% e₁₂, zero_comp, add_zero]
      refine hc₁.uniq ⟨s.pt, _⟩ _ fun j ↦ ?_
      have := hm j
      dsimp at this ⊢
      rw [← reassoc_of% n₁, this]
    · rw [Preadditive.comp_add]
      dsimp
      rw [reassoc_of% e₂₁, reassoc_of% e₂₂, zero_comp, zero_add]
      refine hc₂.uniq ⟨s.pt, _⟩ _ fun j ↦ ?_
      have := hm j
      dsimp at this ⊢
      rw [← reassoc_of% n₂, this]

end Biproduct

namespace IsDeligneKellyProduct

variable {B : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k B) [IsLocallyPresentable.{v} L]
  [Small.{max u (v + 1)} L]
  {G G' : P ⥤ L}

include h

/-- A bifunctor cocontinuous in each variable factors through the product by a cocontinuous
linear functor. -/
theorem exists_functor (F : C ⥤ D ⥤ L) (hF : IsCocontinuousBilinear k F) :
    ∃ G : P ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (B ⋙ (Functor.whiskeringRight D P L).obj G ≅ F) := by
  have := h.isEquivalence_small L
  obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (h.isCocontinuousBilinear.postcomp k L).core) ⟨⟨F, hF⟩⟩
  exact ⟨G.of.obj, G.of.property, ⟨(ObjectProperty.ι _).mapIso e.hom.iso⟩⟩

/-- An isomorphism on pairs between cocontinuous linear functors extends uniquely to the
product. -/
theorem existsUnique_natIso (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ : B ⋙ (Functor.whiskeringRight D P L).obj G ≅ B ⋙ (Functor.whiskeringRight D P L).obj G') :
    ∃! η : G ≅ G', ∀ X Y, η.hom.app ((B.obj X).obj Y) = (θ.hom.app X).app Y := by
  have := h.isEquivalence_small L
  let Φ := (h.isCocontinuousBilinear.postcomp k L).core
  let g : Core (CocontinuousLinearFunctor k P L) := ⟨⟨G, hG⟩⟩
  let g' : Core (CocontinuousLinearFunctor k P L) := ⟨⟨G', hG'⟩⟩
  obtain ⟨e, he⟩ := Φ.map_surjective (X := g) (Y := g') ⟨ObjectProperty.isoMk _ θ⟩
  refine ⟨(ObjectProperty.ι _).mapIso e.iso, fun X Y ↦ ?_, fun η hη ↦ ?_⟩
  · exact congr_app (congr_app (congrArg (fun z ↦ z.iso.hom.hom) he) X) Y
  · have he' : (⟨ObjectProperty.isoMk _ η⟩ : g ⟶ g') = e := Φ.map_injective (by
      rw [he]
      ext X Y
      exact hη X Y)
    ext1
    exact (congrArg (fun z ↦ z.iso.hom.hom) he' :)

/-- Transformations between cocontinuous linear functors which agree on pairs are equal. -/
theorem natTrans_ext (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    {α β : G ⟶ G'} (hαβ : ∀ X Y, α.app ((B.obj X).obj Y) = β.app ((B.obj X).obj Y)) : α = β := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
  have : HasBinaryCoproducts L :=
    hasColimitsOfShape_of_equivalence (equivShrink.{v} WalkingPair |> Discrete.equivalence).symm
  have : HasBinaryBiproducts (P ⥤ L) := HasBinaryBiproducts.of_hasBinaryCoproducts
  have hH := hG.biprod hG'
  let shear : (G ⟶ G') → (G ⊞ G' ≅ G ⊞ G') := fun τ ↦
    { hom := 𝟙 _ + biprod.fst ≫ τ ≫ biprod.inr
      inv := 𝟙 _ - biprod.fst ≫ τ ≫ biprod.inr
      hom_inv_id := by simp
      inv_hom_id := by simp }
  have : shear α = shear β :=
    (h.existsUnique_natIso hH hH
      (NatIso.ofComponents (fun X ↦ Functor.isoWhiskerLeft (B.obj X) (shear β))
        fun f ↦ by ext Y; exact (shear β).hom.naturality _)).unique
      (fun X Y ↦ by simp [shear, hαβ]) fun _ _ ↦ rfl
  simpa [shear] using congrArg (fun e : G ⊞ G' ≅ G ⊞ G' ↦ biprod.inl ≫ e.hom ≫ biprod.snd) this

/-- A transformation on pairs between cocontinuous linear functors extends to the product. -/
theorem exists_natTrans (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ : B ⋙ (Functor.whiskeringRight D P L).obj G ⟶ B ⋙ (Functor.whiskeringRight D P L).obj G') :
    ∃ η : G ⟶ G', ∀ X Y, η.app ((B.obj X).obj Y) = (θ.app X).app Y := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} L
  have : HasBinaryCoproducts L :=
    hasColimitsOfShape_of_equivalence (equivShrink.{v} WalkingPair |> Discrete.equivalence).symm
  have : HasBinaryBiproducts (P ⥤ L) := HasBinaryBiproducts.of_hasBinaryCoproducts
  let Ψ := Functor.whiskeringRight D P L
  let p : B ⋙ Ψ.obj (G ⊞ G') ⟶ B ⋙ Ψ.obj G := Functor.whiskerLeft B (Ψ.map biprod.fst)
  let q : B ⋙ Ψ.obj G' ⟶ B ⋙ Ψ.obj (G ⊞ G') := Functor.whiskerLeft B (Ψ.map biprod.inr)
  have hqp : q ≫ p = 0 := by
    ext X Y
    exact congr_app (biprod.inr_fst (X := G) (Y := G')) _
  let e : B ⋙ Ψ.obj (G ⊞ G') ≅ B ⋙ Ψ.obj (G ⊞ G') :=
    { hom := 𝟙 _ + p ≫ θ ≫ q
      inv := 𝟙 _ - p ≫ θ ≫ q
      hom_inv_id := by simp [reassoc_of% hqp]
      inv_hom_id := by simp [reassoc_of% hqp] }
  obtain ⟨η, hη, -⟩ := h.existsUnique_natIso (hG.biprod hG') (hG.biprod hG') e
  refine ⟨biprod.inl ≫ η.hom ≫ biprod.snd, fun X Y ↦ ?_⟩
  have h₁ : (biprod.inl : G ⟶ G ⊞ G').app ((B.obj X).obj Y) ≫
      (biprod.fst : G ⊞ G' ⟶ G).app _ = 𝟙 _ := congr_app (biprod.inl_fst (X := G) (Y := G')) _
  have h₂ : (biprod.inr : G' ⟶ G ⊞ G').app ((B.obj X).obj Y) ≫
      (biprod.snd : G ⊞ G' ⟶ G').app _ = 𝟙 _ := congr_app (biprod.inr_snd (X := G) (Y := G')) _
  have h₃ : (biprod.inl : G ⟶ G ⊞ G').app ((B.obj X).obj Y) ≫
      (biprod.snd : G ⊞ G' ⟶ G').app _ = 0 := congr_app (biprod.inl_snd (X := G) (Y := G')) _
  simp [hη, e, p, q, Ψ, reassoc_of% h₁, h₂, h₃]

end IsDeligneKellyProduct

section Pairs

variable {box : C × D ⥤ P} (h : IsDeligneKellyProduct k (Functor.curry.obj box))
  [IsLocallyPresentable.{v} L] [Small.{max u (v + 1)} L] {G G' : P ⥤ L}

include h

/-- An isomorphism over a functor of pairs which is a product extends to the product. -/
theorem IsDeligneKellyProduct.exists_natIso_pairs (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ : box ⋙ G ≅ box ⋙ G') :
    ∃ η : G ≅ G', ∀ x, η.hom.app (box.obj x) = θ.hom.app x := by
  obtain ⟨η, hη, -⟩ := h.existsUnique_natIso hG hG' (Functor.curry.mapIso θ)
  exact ⟨η, fun x ↦ hη x.1 x.2⟩

/-- A transformation over a functor of pairs which is a product extends to the product. -/
theorem IsDeligneKellyProduct.exists_natTrans_pairs (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ : box ⋙ G ⟶ box ⋙ G') :
    ∃ η : G ⟶ G', ∀ x, η.app (box.obj x) = θ.app x := by
  obtain ⟨η, hη⟩ := h.exists_natTrans hG hG' (Functor.curry.map θ)
  exact ⟨η, fun x ↦ hη x.1 x.2⟩

/-- Natural families on a product which agree on pairs are equal. -/
theorem IsDeligneKellyProduct.app_eq (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ f p' = f p ≫ G'.map u)
    (hg : ∀ {p p'} (u : p ⟶ p'), G.map u ≫ g p' = g p ≫ G'.map u)
    (hfg : ∀ x, f (box.obj x) = g (box.obj x)) (p : P) : f p = g p :=
  congr_app (h.natTrans_ext hG hG' (α := { app := f, naturality := fun _ _ u ↦ hf u })
    (β := { app := g, naturality := fun _ _ u ↦ hg u }) fun X Y ↦ hfg (X, Y)) p

/-- A functor of pairs cocontinuous in each variable factors through the product. -/
theorem IsDeligneKellyProduct.exists_functor_pairs (F : C × D ⥤ L)
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) :
    ∃ G : P ⥤ L, IsCocontinuousLinear k G ∧ Nonempty (box ⋙ G ≅ F) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor (Functor.curry.obj F) hF
  exact ⟨G, hG, ⟨NatIso.ofComponents (fun x ↦ (e.app x.1).app x.2) fun {x y} f ↦ by
    let m : x ⟶ (y.1, x.2) := (f.1, 𝟙 x.2)
    let n : (y.1, x.2) ⟶ y := (𝟙 y.1, f.2)
    have hm : G.map (box.map m) ≫ (e.hom.app y.1).app x.2 = (e.hom.app x.1).app x.2 ≫ F.map m :=
      congr_app (e.hom.naturality f.1) x.2
    have hn : G.map (box.map n) ≫ (e.hom.app y.1).app y.2 = (e.hom.app y.1).app x.2 ≫ F.map n :=
      (e.hom.app y.1).naturality f.2
    have hf : f = m ≫ n := Prod.ext (Category.comp_id f.1).symm (Category.id_comp f.2).symm
    change G.map (box.map f) ≫ (e.hom.app y.1).app y.2 = (e.hom.app x.1).app x.2 ≫ F.map f
    rw [hf, box.map_comp, G.map_comp, F.map_comp, Category.assoc, hn, reassoc_of% hm]⟩⟩

end Pairs

end Canon
