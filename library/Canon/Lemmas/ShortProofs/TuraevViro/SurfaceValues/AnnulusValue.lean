/-
The values of a triangulated annulus.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnularReduction
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.StateNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeNatural

/-!
# The values of a triangulated annulus

A connected triangulated surface with two circles which, closed by two discs, has Euler
characteristic two has as its space the morphisms of the centre from the unit to `Y b ⊗ Y a`,
naturally in the colours of the discs, whatever the numbers and the order of the vertices on the
two circles and off them.

## Main results

* `ShortProofs.TuraevViroExtended.isAnnularMap_toMap`: the closure is an annular map.
* `ShortProofs.TuraevViroExtended.exists_annulusValue`: the natural isomorphism.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Leaf

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F ι : Type}

/-- The colour of a leaf at the 2-cell `x`, in the Drinfeld centre. -/
def leafObject (Y : ι → DrinfeldCenter C) (x : F ⊕ ι) : DrinfeldCenter C :=
  treeColour (netColours Y x)

/-- The colour of a leaf at the disc `j` is the colour of the disc. -/
def leafIso (Y : ι → DrinfeldCenter C) {x : F ⊕ ι} {j : ι} (h : x = Sum.inr j) :
    leafObject Y x ≅ Y j :=
  eqToIso (congrArg (leafObject Y) h) ≪≫ (show leafObject Y (Sum.inr j : F ⊕ ι) ≅ Y j from
    doubleDual (Y j))

/-- The dual of a morphism of colours at a leaf. -/
def leafMap {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) (x : F ⊕ ι) :
    leafObject Y x ⟶ leafObject Y' x :=
  treeColourMap (netColourMap g x) (isDiscHom_netColourMap g x)

/-- The leaves are natural in the colours. -/
theorem leafMap_comp_leafIso {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j)
    {x : F ⊕ ι} {j : ι} (h : x = Sum.inr j) :
    leafMap g x ≫ (leafIso Y' h).hom = (leafIso Y h).hom ≫ g j := by
  subst h
  have h := @doubleDualIso_hom_naturality (DrinfeldCenter C) _ _ _ _ _ _
    (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual _) (g j)
  show leafMap g (Sum.inr j) ≫ 𝟙 _ ≫ (doubleDual (Y' j)).hom =
    (𝟙 _ ≫ (doubleDual (Y j)).hom) ≫ g j
  erw [Category.id_comp, Category.id_comp]
  exact h

end Leaf

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A connected closure by two discs of Euler characteristic two is an annular map. -/
theorem isAnnularMap_toMap {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) {a b : ι} (hne : a ≠ b)
    (hS : S.toMap.HasGenus 0) :
    IsAnnularMap S.toMap (Sum.inr a) (Sum.inr b) := by
  have hdisc : ∀ z, S.toMap.face z = Sum.inr a ∨ S.toMap.face z = Sum.inr b →
      ∃ j, S.face z = Sum.inr j := fun z hz => hz.elim (fun e => ⟨a, e⟩) fun e => ⟨b, e⟩
  refine ⟨hS, fun e => hne (Sum.inr_injective e), fun z hz => ?_, fun z z' hz hz' hv => ?_,
    fun z => z.2.1⟩
  · obtain ⟨j, hj⟩ := hdisc z hz
    obtain ⟨t, ht⟩ := S.disc_opposite z j hj
    exact ⟨fun e => Sum.inl_ne_inr (ht.symm.trans e), fun e => Sum.inl_ne_inr (ht.symm.trans e)⟩
  · obtain ⟨j, hj⟩ := hdisc z hz
    obtain ⟨j', hj'⟩ := hdisc z' hz'
    exact S.disc_vertex_inj z z' j j' hj hj' hv

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **The value of a triangulated annulus.**  When the closure of a surface by two discs is a
sphere, its space is that of the morphisms of the centre from the unit to the product of the two
colours, naturally in them. -/
theorem exists_annulusValue
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} (S : DiscClosure K P v) {a b : ι} (hne : a ≠ b)
    (hab : ∀ j, j = a ∨ j = b) (hS : S.toMap.HasGenus 0) :
    ∃ Φ : ∀ Y : ι → DrinfeldCenter C,
        LinearMap.range (S.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ Y b ⊗ Y a),
      ∀ (Y Y' : ι → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (x : LinearMap.range (S.projector k (fun j => (Y j : Center C)) r))
        (x' : LinearMap.range (S.projector k (fun j => (Y' j : Center C)) r)),
        x'.1 = S.colourMap k (fun j => g j) x.1 → Φ Y' x' = Φ Y x ≫ (g b ⊗ₘ g a) := by
  obtain ⟨T₀, hT₀⟩ := exists_range_equiv_fixedNets k S hdim r
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, φ, g₀, hga, hgb, hlb, hla, hT, T₁, hT₁⟩ :=
    (isAnnularMap_toMap S hne hS).hasTreeSphereNets (C := C) hdim S.base.2 S.orientation
  have hdisc : ∀ Y : ι → DrinfeldCenter C, ∀ f : K.OrdTriangle ⊕ ι,
      netColours Y f = none ↔ f ∈ {f | f ≠ Sum.inr a ∧ f ≠ Sum.inr b} := fun Y f => by
    rw [netColours_eq_none_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · intro hf
      rcases f with t | j
      · exact ⟨t, rfl⟩
      · rcases hab j with rfl | rfl
        exacts [absurd rfl hf.1, absurd rfl hf.2]
  have hts := fun Y : ι → DrinfeldCenter C => hT (netColours Y) (hdisc Y)
  let s := ⇑(M₂.rot⁻¹ * M₂.flip)
  let z := fun (Y : ι → DrinfeldCenter C) (i : D₂) => leafObject Y (φ (M₂.face (M₂.flip i)))
  have hlast : s (s (base₂ g₀)) = M₂.flip (base₂ g₀) := (hts fun _ => 𝟙_ _).paired.2.2
  have hla' : φ (M₂.face (M₂.flip (s (s (s (base₂ g₀)))))) = Sum.inr a := by
    rw [hlast]
    exact hla
  let ω := fun Y : ι → DrinfeldCenter C =>
    (MonoidalCategory.tensorIso ((ρ_ (z Y (s (base₂ g₀)))) ≪≫ leafIso Y hlb)
      ((ρ_ (z Y (s (s (s (base₂ g₀)))))) ≪≫ leafIso Y hla'))
  refine ⟨fun Y => ((T₀ Y).trans (T₁ (netColours Y) (hdisc Y))).trans
    ((treeNetEquiv k o₂ (hts Y) hdim).trans (Linear.homCongr k (Iso.refl _) (ω Y))),
    fun Y Y' g x x' hx => ?_⟩
  have hγ : ∀ (f : K.OrdTriangle ⊕ ι) (e₁ : netColours Y f = none) (e₂ : netColours Y' f = none),
      netColourMap g f = eqToHom (congrArg discSource (e₂.trans e₁.symm))
    | .inl _, _, _ => rfl
    | .inr _, e, _ => absurd e (Option.some_ne_none _)
  have h₂ := hT₁ (netColours Y) (netColours Y') (hdisc Y) (hdisc Y') (netColourMap g)
    (isDiscHom_netColourMap g) hγ (T₀ Y x)
  rw [show (⟨_, extendedPrecomp_mem_fixedNets k (isDiscHom_netColourMap g) (T₀ Y x).2⟩ :
      fixedNets k S.toMap S.orientation S.base.1 (netColours Y')) = T₀ Y' x' from
    Subtype.ext (hT₀ Y Y' g x x' hx).symm] at h₂
  have h₃ := treeNetEquiv_comp_treeObjectMap (hts Y) (hts Y') (o := o₂) hdim
    (fun f => netColourMap g (φ f)) (fun f => isDiscHom_netColourMap g (φ f)) (hγ _ (hts Y).ordinary (hts Y').ordinary)
    (T₁ _ (hdisc Y) (T₀ Y x)) (T₁ _ (hdisc Y') (T₀ Y' x')) h₂
  have key : ∀ (i : D₂) (j : ι) (hi : φ (M₂.face (M₂.flip i)) = Sum.inr j),
      (leafMap g (φ (M₂.face (M₂.flip i))) ⊗ₘ 𝟙 (𝟙_ (DrinfeldCenter C))) ≫
          ((ρ_ (z Y' i)) ≪≫ leafIso Y' hi).hom =
        ((ρ_ (z Y i)) ≪≫ leafIso Y hi).hom ≫ g j := fun i j hi => by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← leafMap_comp_leafIso g hi, tensorHom_id,
      rightUnitor_naturality_assoc]
  have hω : treeObjectMap M₂ base₂ g₀ (.spike (.leaf .nil) (.leaf .nil))
      (fun f => netColourMap g (φ f)) (fun f => isDiscHom_netColourMap g (φ f)) ≫ (ω Y').hom =
        (ω Y).hom ≫ (g b ⊗ₘ g a) :=
    ((tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (key _ _ hlb) (key _ _ hla'))).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm
  refine Eq.trans (congrArg (Linear.homCongr k (Iso.refl _) (ω Y')) h₃) ?_
  show (𝟙 _ ≫ (_ ≫ _)) ≫ (ω Y').hom = ((𝟙 _ ≫ _) ≫ (ω Y).hom) ≫ _
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans
    (Eq.trans ?_ (congrArg (fun m => (m ≫ _) ≫ _) (Category.id_comp _).symm))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hω).trans (Category.assoc _ _ _).symm)

end ShortProofs.TuraevViroExtended
