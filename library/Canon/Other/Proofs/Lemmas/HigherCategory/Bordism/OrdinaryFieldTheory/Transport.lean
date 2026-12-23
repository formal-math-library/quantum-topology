import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSum

/-!
# Transporting comparisons of bordisms to other targets

A comparison out of `nCob` follows along any map of targets. A comparison to loops out of `h₁` of
bordisms in one direction gives one out of `h₁` of a target along a map whose functor has a
monoidal left inverse, such as a completion.

## Main results

* `Canon.Bordism.IsBordismCompatible.comp_homotopyMap`, `Canon.Bordism.IsBordismCompatible.of_id`.
* `Canon.Bordism.IsLoopingCompatible.of_id`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

section

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- A commuting square, pasted before the image of another one. -/
private theorem map_comp_comp_eq (K : D ⥤ E) {x x' y y' : D} {q : x' ⟶ y'} {p₀ : x' ⟶ x}
    {p₁ : y' ⟶ y} {f : x ⟶ y} (hf : q ≫ p₁ = p₀ ≫ f) {z z' : E} {a₀ : K.obj x ⟶ z}
    {a₁ : K.obj y ⟶ z'} {g : z ⟶ z'} (hg : K.map f ≫ a₁ = a₀ ≫ g) :
    K.map q ≫ (K.map p₁ ≫ a₁) = (K.map p₀ ≫ a₀) ≫ g := by
  rw [← K.map_comp_assoc, hf, K.map_comp_assoc, hg, Category.assoc]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

/-- A compatibility with tensorators, pasted before the image of another one. -/
private theorem μ_map_comp_comp_eq (K : D ⥤ E) [K.LaxMonoidal] {a b z a' b' t z' : D}
    {p : a' ⟶ a} {q : b' ⟶ b} {S : a ⊗ b ⟶ z} {m : a' ⊗ b' ⟶ t} {n : t ⟶ z'} {r : z' ⟶ z}
    (hS : m ≫ n ≫ r = (p ⊗ₘ q) ≫ S) {A A' Z : E} {θ₀ : K.obj a ⟶ A} {θ₁ : K.obj b ⟶ A'}
    {θ : K.obj z ⟶ Z} {T : A ⊗ A' ⟶ Z}
    (h : Functor.LaxMonoidal.μ K a b ≫ K.map S ≫ θ = (θ₀ ⊗ₘ θ₁) ≫ T) :
    (Functor.LaxMonoidal.μ K a' b' ≫ K.map m) ≫ K.map n ≫ (K.map r ≫ θ) =
      ((K.map p ≫ θ₀) ⊗ₘ (K.map q ≫ θ₁)) ≫ T := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, ← h, ← K.map_comp_assoc,
    ← K.map_comp_assoc, Category.assoc, hS, K.map_comp_assoc, Functor.LaxMonoidal.μ_natural_assoc]

/-- A monoidal retraction takes a morphism, prolonged by the tensorator, back. -/
private theorem μ_map_hom_app {Φ : C ⥤ D} [Φ.LaxMonoidal] {I : D ⥤ C} [I.LaxMonoidal]
    (u : Φ ⋙ I ≅ 𝟭 C) [NatTrans.IsMonoidal u.hom] (a b : C) {z : C} {S : a ⊗ b ⟶ z}
    {S' : Φ.obj a ⊗ Φ.obj b ⟶ Φ.obj z}
    (hS : Functor.LaxMonoidal.μ Φ a b ≫ Φ.map S = S') :
    Functor.LaxMonoidal.μ I _ _ ≫ I.map S' ≫ u.hom.app z =
      (u.hom.app a ⊗ₘ u.hom.app b) ≫ S := by
  have hu := NatTrans.IsMonoidal.tensor (τ := u.hom) a b
  rw [← hS, I.map_comp_assoc]
  erw [u.hom.naturality S]
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.comp_id,
    Category.assoc] at hu
  rw [reassoc_of% hu]
  rfl

end

namespace Bordism

open GammaSpace SimplicialSpace

variable {d : ℕ} {B₁ : GammaSpace.{0} 1} {η₁ : PBordOfDim (d + 1) 1 ⟶ B₁}
  {h₁ : B₁.IsSymmetricMonoidalNFoldSegalSpace}

/-- A comparison out of `nCob` followed by the functor of a map of targets is one along the
composite. -/
theorem IsBordismCompatible.comp_homotopyMap {C : GammaSpace.{0} 1}
    {hC : C.IsSymmetricMonoidalNFoldSegalSpace} (f : B₁ ⟶ C)
    {G : UnorientedBord d ⥤ B₁.HomotopyCategory h₁} [G.Braided] (hG : IsBordismCompatible η₁ G) :
    IsBordismCompatible (h₁ := hC) (η₁ ≫ f) (G ⋙ homotopyMap (hA := h₁) (hB := hC) f) := by
  obtain ⟨φ, hφ, hμ⟩ := hG
  let Φ := homotopyMap (hA := h₁) (hB := hC) f
  refine ⟨fun M v a t ↦ Φ.mapIso (φ M v a t),
    fun M N W v a₀ a₁ t₀ t₁ hW ↦ ?_, fun M N v a b t₀ t₁ t ↦ ?_⟩
  · exact ((Φ.map_comp _ _).symm.trans (congrArg Φ.map (hφ M N W v a₀ a₁ t₀ t₁ hW))).trans
      ((Φ.map_comp _ _).trans (congrArg (_ ≫ ·) (HomotopyCategory.map_imageEdge_eq _ _ v)))
  · change (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (Functor.LaxMonoidal.μ G M N)) ≫
      Φ.map (φ (M ⊗ N) _ _ t).hom = (Φ.map (φ M _ a t₀).hom ⊗ₘ Φ.map (φ N _ b t₁).hom) ≫ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map (hμ M N v a b t₀ t₁ t)).trans (Φ.map_comp _ _)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Functor.LaxMonoidal.μ_natural Φ _ _).symm).trans (Category.assoc _ _ _))).trans ?_
    exact congrArg (_ ≫ ·) (μ_map_imageSumIso η₁ f v)

variable {h : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace}

/-- A comparison with the bordisms in one direction themselves gives one with any target, in
particular with their completion. -/
theorem IsBordismCompatible.of_id
    {G : UnorientedBord d ⥤ (PBordOfDim (d + 1) 1).HomotopyCategory h}
    [G.Braided] (hG : IsBordismCompatible (𝟙 _) G) :
    IsBordismCompatible η₁ (G ⋙ homotopyMap (hA := h) (hB := h₁) η₁) :=
  Category.id_comp η₁ ▸ hG.comp_homotopyMap (hC := h₁) η₁

variable {B : GammaSpace.{0} (d + 1)} {η : PBord (d + 1) ⟶ B}
  {e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
  {hB : (symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).IsSymmetricMonoidalNFoldSegalSpace}

/-- A comparison to loops out of the bordisms in one direction themselves, preceded by a monoidal
left inverse `I` of the functor of a map `η₁` from them, is a comparison along `η₁`. -/
theorem IsLoopingCompatible.of_id
    {K : (PBordOfDim (d + 1) 1).HomotopyCategory h ⥤ (symmetricMonoidalLoops (k := d) (n := 1) B
      ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).HomotopyCategory hB}
    [K.Braided] (hK : IsLoopingCompatible (𝟙 _) η e K)
    {I : B₁.HomotopyCategory h₁ ⥤ (PBordOfDim (d + 1) 1).HomotopyCategory h} [I.Braided]
    (u : homotopyMap (hA := h) (hB := h₁) η₁ ⋙ I ≅ 𝟭 _) [NatTrans.IsMonoidal u.hom] :
    IsLoopingCompatible η₁ η e (I ⋙ K) := by
  obtain ⟨θ, hθ, hμ⟩ := hK
  let Φ := homotopyMap (hA := h) (hB := h₁) η₁
  refine ⟨fun v w σ H l s ↦ K.mapIso (u.app _) ≪≫ θ v w σ H l s,
    fun v w σ H l₀ l₁ s₀ s₁ l s ↦ ?_, fun v w σ H l₀ s₀ l₁ s₁ l s l' s' ↦ ?_⟩
  · have hf : I.map (Φ.map (HomotopyCategory.imageEdge
        (h.isSegalSpace_segalSpaces (SegalGamma.mk 1))
        ((segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)) v)) ≫ u.hom.app _ =
        u.hom.app _ ≫ _ := u.hom.naturality _
    rw [show Φ.map _ = _ from HomotopyCategory.map_imageEdge_eq _ _ v] at hf
    exact map_comp_comp_eq K hf (hθ v w σ H l₀ l₁ s₀ s₁ l s)
  · refine μ_map_comp_comp_eq K ?_ (hμ v w σ H l₀ s₀ l₁ s₁ l s l' s')
    have key : ∀ f : PBordOfDim (d + 1) 1 ⟶ B₁, f = η₁ →
        HEq (imageSumIso (hB := h₁) f v).hom (imageSumIso (hB := h₁) η₁ v).hom := by
      rintro f rfl; rfl
    have hs := (μ_map_imageSumIso (hB := h) (hC := h₁) (𝟙 (PBordOfDim (d + 1) 1)) η₁ v).trans
      (eq_of_heq (key _ (Category.id_comp η₁)))
    exact μ_map_hom_app u _ _ hs

end Bordism

end Canon
