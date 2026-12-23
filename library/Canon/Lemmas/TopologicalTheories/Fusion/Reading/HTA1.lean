/-
The first axiom of a monoidal homomorphism into the endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HTA1Core
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Threefold

/-!
# The first axiom of a homomorphism into the endofunctors, read at an object

For a pseudofunctor into the linear endofunctors of a module 2-category with the opposite tensor
product, the components of both sides of (HTA1) read as pastings in the module 2-category, in
which the associators of the endofunctors and the pentagonator have disappeared.

* `FarTopology.Fusion.OppEnd.chiComp`, `FarTopology.Fusion.OppEnd.mapAt`: the components of the
  comparison and of the image of a 1-morphism.
* `FarTopology.Fusion.OppEnd.hta1_of_readings`: the axiom from the equation in which also the
  components of the comparison are read, as given 1-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₀ v₀ u₀

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {P : Type u₁} [Bicategory.{w₁, v₁} P]

/-- The image of a read cell between threefold composites with an identity in front, next to a
further reading. -/
theorem core_readsMap (G : P ⥤ᵖ Q) {p q r s p₁ : P} {x₁ x₁' : p ⟶ q} {x₂ x₂' : q ⟶ r}
    {x₃ : r ⟶ s} {y₂ y₂' : p ⟶ p₁} {y₃ y₃' : p₁ ⟶ s} {η : x₁ ≫ x₂ ≫ x₃ ⟶ 𝟙 p ≫ y₂ ≫ y₃}
    {e₁ : x₁ ≅ x₁'} {e₂ : x₂ ≅ x₂'} {d₂ : y₂ ≅ y₂'} {d₃ : y₃ ≅ y₃'}
    {η' : x₁' ≫ x₂' ≫ x₃ ⟶ y₂' ≫ y₃'}
    (h : Reads η (readComp e₁ (readComp e₂ (Iso.refl x₃)))
      (readComp (Iso.refl (𝟙 p)) (readComp d₂ d₃)) (η' ≫ (λ_ (y₂' ≫ y₃')).inv))
    {X₁ : G.obj p ⟶ G.obj q} {X₂ : G.obj q ⟶ G.obj r} {X₃ : G.obj r ⟶ G.obj s}
    {Y₁ : G.obj p ⟶ G.obj p} {Y₂ : G.obj p ⟶ G.obj p₁} {Y₃ : G.obj p₁ ⟶ G.obj s}
    {η₀ : X₁ ≫ X₂ ≫ X₃ ⟶ Y₁ ≫ Y₂ ≫ Y₃} {a₁ : X₁ ≅ G.map x₁} {a₂ : X₂ ≅ G.map x₂}
    {a₃ : X₃ ≅ G.map x₃} {b₁ : Y₁ ≅ G.map (𝟙 p)} {b₂ : Y₂ ≅ G.map y₂} {b₃ : Y₃ ≅ G.map y₃}
    (k : Reads η₀ (readComp a₁ (readComp a₂ a₃)) (readComp b₁ (readComp b₂ b₃))
      (G.map x₁ ◁ (G.mapComp x₂ x₃).inv ≫ (G.mapComp x₁ (x₂ ≫ x₃)).inv ≫ G.map₂ η ≫
        (G.mapComp (𝟙 p) (y₂ ≫ y₃)).hom ≫ G.map (𝟙 p) ◁ (G.mapComp y₂ y₃).hom)) :
    Reads η₀ (readComp (a₁ ≪≫ G.map₂Iso e₁) (readComp (a₂ ≪≫ G.map₂Iso e₂) a₃))
      (readComp (b₁ ≪≫ G.mapId p) (readComp (b₂ ≪≫ G.map₂Iso d₂) (b₃ ≪≫ G.map₂Iso d₃)))
      (((G.mapComp₃ x₁' x₂' x₃).inv ≫ G.map₂ η' ≫ (G.mapComp y₂' y₃').hom) ≫
        (λ_ (G.map y₂' ≫ G.map y₃')).inv) := by
  let E₁ := readComp e₁ (readComp e₂ (Iso.refl x₃))
  let E₂ := readComp d₂ d₃
  let F₁ := readComp (G.map₂Iso e₁) (readComp (G.map₂Iso e₂) (Iso.refl (G.map x₃)))
  let F₂ := readComp (G.map₂Iso d₂) (G.map₂Iso d₃)
  have hη : η = (E₁.hom ≫ η' ≫ E₂.inv) ≫ (λ_ (y₂ ≫ y₃)).inv := by
    have hd : (readComp (Iso.refl (𝟙 p)) (readComp d₂ d₃)).hom = 𝟙 p ◁ E₂.hom := by
      simp [readComp, E₂]
    unfold Reads at h
    rw [hd] at h
    rw [← cancel_mono (𝟙 p ◁ E₂.hom), h, Category.assoc, Category.assoc, Category.assoc,
      ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  have hl : ∀ {p q : P} (f : p ⟶ q), G.map₂ (λ_ f).inv ≫ (G.mapComp (𝟙 p) f).hom =
      (λ_ (G.map f)).inv ≫ (G.mapId p).inv ▷ G.map f := by
    intro p q f
    rw [← cancel_epi (G.map₂ (λ_ f).hom), ← PrelaxFunctor.map₂_comp_assoc]
    simp [Pseudofunctor.map₂_left_unitor]
  have h₁ : G.map x₁ ◁ (G.mapComp x₂ x₃).inv ≫ (G.mapComp x₁ (x₂ ≫ x₃)).inv ≫ G.map₂ E₁.hom =
      F₁.hom ≫ (G.mapComp₃ x₁' x₂' x₃).inv := by
    have hr : ∀ {a b c : P} {f f' : a ⟶ b} (θ : f ⟶ f') (g : b ⟶ c), G.map₂ (θ ▷ g) =
        (G.mapComp f g).hom ≫ G.map₂ θ ▷ G.map g ≫ (G.mapComp f' g).inv :=
      fun θ g => G.map₂_whisker_right θ g
    have hE₁ : E₁.hom = e₁.hom ▷ (x₂ ≫ x₃) ≫ x₁' ◁ e₂.hom ▷ x₃ := by simp [E₁, readComp]
    have hF₁ : F₁.hom = G.map₂ e₁.hom ▷ (G.map x₂ ≫ G.map x₃) ≫
        G.map x₁' ◁ G.map₂ e₂.hom ▷ G.map x₃ := by simp [F₁, readComp]
    rw [hE₁, hF₁, G.map₂_comp, hr, G.map₂_whisker_left, hr]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Pseudofunctor.mapComp₃, Iso.trans_inv,
      whiskerLeftIso_inv, Bicategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  have h₂ : (G.mapComp y₂' y₃').inv ≫ G.map₂ E₂.inv ≫ (G.mapComp y₂ y₃).hom = F₂.inv := by
    simp [E₂, F₂, readComp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]
  have hE : G.map x₁ ◁ (G.mapComp x₂ x₃).inv ≫ (G.mapComp x₁ (x₂ ≫ x₃)).inv ≫ G.map₂ η ≫
        (G.mapComp (𝟙 p) (y₂ ≫ y₃)).hom ≫ G.map (𝟙 p) ◁ (G.mapComp y₂ y₃).hom =
      F₁.hom ≫ ((G.mapComp₃ x₁' x₂' x₃).inv ≫ G.map₂ η' ≫ (G.mapComp y₂' y₃').hom) ≫
        F₂.inv ≫ (λ_ (G.map y₂ ≫ G.map y₃)).inv ≫
          (G.mapId p).inv ▷ (G.map y₂ ≫ G.map y₃) := by
    rw [hη, G.map₂_comp, G.map₂_comp, G.map₂_comp]
    simp only [Category.assoc, reassoc_of% h₁]
    rw [reassoc_of% hl, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc, ← h₂]
    simp
  rw [hE] at k
  have e : readComp (a₁ ≪≫ G.map₂Iso e₁) (readComp (a₂ ≪≫ G.map₂Iso e₂) a₃) =
      readComp a₁ (readComp a₂ a₃) ≪≫ F₁ := by
    rw [← readComp_trans, ← readComp_trans, Iso.trans_refl]
  have e' : readComp (b₁ ≪≫ G.mapId p) (readComp (b₂ ≪≫ G.map₂Iso d₂) (b₃ ≪≫ G.map₂Iso d₃)) =
      readComp b₁ (readComp b₂ b₃) ≪≫ readComp (G.mapId p) F₂ := by
    rw [← readComp_trans, ← readComp_trans]
  rw [e, e']
  refine k.trans ?_
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  have hc : (G.mapId p).inv ▷ (G.map y₂ ≫ G.map y₃) ≫ (G.mapId p).hom ▷ (G.map y₂ ≫ G.map y₃) =
      𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  rw [reassoc_of% hc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]

/-- A reading as a square of unitors along a further change of its side. -/
theorem core_readsUnitSquare {a b : Q} {f f' : a ⟶ b} {A₀ : a ⟶ a} {A₁ : b ⟶ b} {g g' : a ⟶ b}
    {η : g ≫ A₁ ⟶ A₀ ≫ g'} {eg : g ≅ f} {eg' : g' ≅ f} {r₀ : A₀ ≅ 𝟙 a} {r₁ : A₁ ≅ 𝟙 b}
    (h : Reads η (readComp eg r₁) (readComp r₀ eg') ((ρ_ f).hom ≫ (λ_ f).inv)) (e : f ≅ f') :
    Reads η (readComp (eg ≪≫ e) r₁) (readComp r₀ (eg' ≪≫ e))
      ((ρ_ f').hom ≫ (λ_ f').inv) := by
  have h' := h.transComp (e₁' := e) (e₂' := Iso.refl (𝟙 b)) (d₁' := Iso.refl (𝟙 a)) (d₂' := e)
    (η'' := (ρ_ f').hom ≫ (λ_ f').inv) (by simp [Reads, readComp])
  simpa only [Iso.trans_refl] using h'

/-- The image of a composite isomorphism. -/
theorem core_map₂Iso_trans (G : P ⥤ᵖ Q) {p q : P} {f g h : p ⟶ q} (e : f ≅ g) (e' : g ≅ h) :
    G.map₂Iso (e ≪≫ e') = G.map₂Iso e ≪≫ G.map₂Iso e' :=
  Iso.ext (G.map₂_comp e.hom e'.hom)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X Y : LinearModuleEnd k A}

variable {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {S : TensorAssociator Z}
  {F : Z ⥤ᵖ LinearModuleEnd k A}
  (χ : (F.prod F).comp (tensorAssociator k A).tensor ⟶ S.tensor.comp F)

/-- The comparison at an object. -/
abbrev chiComp (x y : Z) (n : M) :
    (F.obj x).1.obj ((F.obj y).1.obj n) ⟶ (F.obj (S.tensorObj x y)).1.obj n :=
  (χ.app (x, y)).hom.trans.app n

variable (F) in
/-- The image of a 1-morphism at an object. -/
abbrev mapAt {x y : Z} (f : x ⟶ y) (n : M) : (F.obj x).1.obj n ⟶ (F.obj y).1.obj n :=
  (F.map f).hom.trans.app n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **(HTA1) from the read equation.** -/
theorem hta1_of_readings (π : Pentagonator S) (ω : ∀ x y z, TensorComparison.AssocCell χ x y z)
    (P : ∀ x y (n : M),
      (F.obj x).1.obj ((F.obj y).1.obj n) ⟶ (F.obj (S.tensorObj x y)).1.obj n)
    (eP : ∀ x y n, chiComp k A χ x y n ≅ P x y n)
    (ω' : ∀ x y z (n : M),
      P x y ((F.obj z).1.obj n) ≫ P (S.tensorObj x y) z n ≫
          mapAt k A F (S.assocApp x y z) n ≅
        (F.obj x).1.map (P y z n) ≫ P x (S.tensorObj y z) n)
    (hω : ∀ x y z (n : M), Reads (cellApp k A (ω x y z).hom n)
      (readComp (readRight k A (χ.app (x, y)) (F.obj z) n ≪≫ eP x y ((F.obj z).1.obj n))
        (readComp (eP (S.tensorObj x y) z n)
          (Iso.refl (mapAt k A F (S.assocApp x y z) n))))
      (readComp (readAssoc k A (F.obj x) (F.obj y) (F.obj z) n)
        (readComp (readLeft k A (F.obj x) (χ.app (y, z)) n ≪≫
            (F.obj x).1.toPseudofunctor.map₂Iso (eP y z n))
          (eP x (S.tensorObj y z) n)))
      ((ω' x y z n).hom ≫ (λ_ _).inv))
    (a b c d : Z)
    (N₁ : ∀ m : M,
      P (S.tensorObj (S.tensorObj a b) c) d m ≫
          mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m ⟶
        mapAt k A F (S.assocApp a b c) ((F.obj d).1.obj m) ≫
          P (S.tensorObj a (S.tensorObj b c)) d m)
    (hN₁ : ∀ m : M, Reads (cellApp k A
        ((TensorComparison.χNat χ (S.assocApp a b c) (𝟙 d)).inv ≫
          ((tensorAssociator k A).tensorHomIso (Iso.refl _) (F.mapId d)).hom ▷
            TensorComparison.χApp χ (S.tensorObj a (S.tensorObj b c)) d) m)
      (readComp (eP (S.tensorObj (S.tensorObj a b) c) d m)
        (Iso.refl (mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m)))
      (readComp (readRight k A (F.map (S.assocApp a b c)) (F.obj d) m)
        (eP (S.tensorObj a (S.tensorObj b c)) d m)) (N₁ m))
    (N₂ : ∀ m : M,
      P a (S.tensorObj (S.tensorObj b c) d) m ≫
          mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m ⟶
        (F.obj a).1.map (mapAt k A F (S.assocApp b c d) m) ≫
          P a (S.tensorObj b (S.tensorObj c d)) m)
    (hN₂ : ∀ m : M, Reads (cellApp k A
        ((TensorComparison.χNat χ (𝟙 a) (S.assocApp b c d)).inv ≫
          ((tensorAssociator k A).tensorHomIso (F.mapId a) (Iso.refl _)).hom ▷
            TensorComparison.χApp χ a (S.tensorObj b (S.tensorObj c d))) m)
      (readComp (eP a (S.tensorObj (S.tensorObj b c) d) m)
        (Iso.refl (mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m)))
      (readComp (readLeft k A (F.obj a) (F.map (S.assocApp b c d)) m)
        (eP a (S.tensorObj b (S.tensorObj c d)) m)) (N₂ m))
    (P' : ∀ m : M,
      mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m ≫
          mapAt k A F (S.assocApp a (S.tensorObj b c) d) m ≫
          mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m ⟶
        mapAt k A F (S.assocApp (S.tensorObj a b) c d) m ≫
          mapAt k A F (S.assocApp a b (S.tensorObj c d)) m)
    (hP : ∀ m : M, Reads (cellApp k A ((F.mapComp₃ _ _ _).inv ≫
        F.map₂ (π.app a b c d).hom ≫ (F.mapComp _ _).hom) m)
      (readComp (Iso.refl (mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m))
        (readComp (Iso.refl (mapAt k A F (S.assocApp a (S.tensorObj b c) d) m))
          (Iso.refl (mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m))))
      (readComp (Iso.refl (mapAt k A F (S.assocApp (S.tensorObj a b) c d) m))
        (Iso.refl (mapAt k A F (S.assocApp a b (S.tensorObj c d)) m))) (P' m))
    (nI : ∀ m : M,
      P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ≫ (F.obj (S.tensorObj a b)).1.map (P c d m) ⟶
        (F.obj a).1.map ((F.obj b).1.map (P c d m)) ≫
          P a b ((F.obj (S.tensorObj c d)).1.obj m))
    (hI : ∀ m : M, Reads ((χ.app (a, b)).hom.trans.naturality (chiComp k A χ c d m)).inv
      (readComp (eP a b ((F.obj c).1.obj ((F.obj d).1.obj m)))
        ((F.obj (S.tensorObj a b)).1.toPseudofunctor.map₂Iso (eP c d m)))
      (readComp ((F.obj a).1.toPseudofunctor.map₂Iso
          ((F.obj b).1.toPseudofunctor.map₂Iso (eP c d m)))
        (eP a b ((F.obj (S.tensorObj c d)).1.obj m))) (nI m))
    (heq : ∀ m : M,
      𝟙 (P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ≫
          P (S.tensorObj a b) c ((F.obj d).1.obj m) ≫
          P (S.tensorObj (S.tensorObj a b) c) d m ≫
          mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m ≫
          mapAt k A F (S.assocApp a (S.tensorObj b c) d) m ≫
          mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m) ⊗≫
        (P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ≫
            P (S.tensorObj a b) c ((F.obj d).1.obj m)) ◁ N₁ m ▷
          (mapAt k A F (S.assocApp a (S.tensorObj b c) d) m ≫
            mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m) ⊗≫
        (ω' a b c ((F.obj d).1.obj m)).hom ▷
          (P (S.tensorObj a (S.tensorObj b c)) d m ≫
            mapAt k A F (S.assocApp a (S.tensorObj b c) d) m ≫
            mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m) ⊗≫
        (F.obj a).1.map (P b c ((F.obj d).1.obj m)) ◁
          (ω' a (S.tensorObj b c) d m).hom ▷
          mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m ⊗≫
        ((F.obj a).1.map (P b c ((F.obj d).1.obj m)) ≫
            (F.obj a).1.map (P (S.tensorObj b c) d m)) ◁ N₂ m ⊗≫
        (((F.obj a).1.mapComp₃ (P b c ((F.obj d).1.obj m))
              (P (S.tensorObj b c) d m) (mapAt k A F (S.assocApp b c d) m)).inv ≫
            (F.obj a).1.map₂ (ω' b c d m).hom ≫
            ((F.obj a).1.mapComp ((F.obj b).1.map (P c d m))
              (P b (S.tensorObj c d) m)).hom) ▷
          P a (S.tensorObj b (S.tensorObj c d)) m ⊗≫
        𝟙 ((F.obj a).1.map ((F.obj b).1.map (P c d m)) ≫
          (F.obj a).1.map (P b (S.tensorObj c d) m) ≫
          P a (S.tensorObj b (S.tensorObj c d)) m) =
      𝟙 (P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ≫
          P (S.tensorObj a b) c ((F.obj d).1.obj m) ≫
          P (S.tensorObj (S.tensorObj a b) c) d m ≫
          mapAt k A F (S.tensorHom (S.assocApp a b c) (𝟙 d)) m ≫
          mapAt k A F (S.assocApp a (S.tensorObj b c) d) m ≫
          mapAt k A F (S.tensorHom (𝟙 a) (S.assocApp b c d)) m) ⊗≫
        (P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ≫
            P (S.tensorObj a b) c ((F.obj d).1.obj m) ≫
            P (S.tensorObj (S.tensorObj a b) c) d m) ◁ P' m ⊗≫
        P a b ((F.obj c).1.obj ((F.obj d).1.obj m)) ◁
          (ω' (S.tensorObj a b) c d m).hom ▷
          mapAt k A F (S.assocApp a b (S.tensorObj c d)) m ⊗≫
        nI m ▷
          (P (S.tensorObj a b) (S.tensorObj c d) m ≫
            mapAt k A F (S.assocApp a b (S.tensorObj c d)) m) ⊗≫
        (F.obj a).1.map ((F.obj b).1.map (P c d m)) ◁
          (ω' a b (S.tensorObj c d) m).hom ⊗≫
        𝟙 ((F.obj a).1.map ((F.obj b).1.map (P c d m)) ≫
          (F.obj a).1.map (P b (S.tensorObj c d) m) ≫
          P a (S.tensorObj b (S.tensorObj c d)) m)) :
    TensorComparison.hta1Left χ ω (pentagonator k A) a b c d =
      TensorComparison.hta1Right χ ω π a b c d := by
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  change cellApp k A _ m = cellApp k A _ m
  let T := tensorAssociator k A
  let X := F.obj a
  let n := (F.obj d).1.obj m
  -- the three cells `ω` of the first side and the two of the second
  have k₂ := (reads_tensorRightIso3 k A (ω a b c) (F.obj d) m).trans (hω a b c n)
  rw [← readComp_trans, ← readComp_trans, ← readComp_trans, ← readComp_trans, Iso.trans_refl]
    at k₂
  have k₆ := core_readsMap X.1.toPseudofunctor (hω b c d m)
    (reads_tensorLeftIso3 k A X (ω b c d) m)
  simp only [core_map₂Iso_trans] at k₆
  have k₄ := core_readsUnitSquare (reads_assocNat_middle k A X (χ.app (b, c)) (F.obj d) m)
    (X.1.toPseudofunctor.map₂Iso (eP b c n))
  simp only [Iso.trans_assoc] at k₄
  have k₇ := reads_pentagonator k A m X (F.obj b) (F.obj c) (F.obj d)
  have k₃ : Reads (cellApp k A (T.tensorHomIso (Iso.refl (χ.app (a, b)))
        (T.tensorIdIso (F.obj c) (F.obj d))).hom m)
      (readRightPair k A (χ.app (a, b)) (F.obj c) (F.obj d) m)
      (readRight k A (χ.app (a, b)) (T.tensorObj (F.obj c) (F.obj d)) m) (𝟙 _) :=
    (Category.comp_id _).symm
  have k₈ : Reads (cellApp k A (T.tensorHomIso (T.tensorIdIso X (F.obj b)).symm
        (Iso.refl (χ.app (c, d)))).hom m)
      (readLeft k A (T.tensorObj X (F.obj b)) (χ.app (c, d)) m)
      (readLeftPair k A X (F.obj b) (χ.app (c, d)) m) (𝟙 _) :=
    ((Iso.inv_hom_id_assoc (cellIso k A (T.tensorHomIso (T.tensorIdIso X (F.obj b))
      (Iso.refl (χ.app (c, d)))) m) _).trans (Category.comp_id _).symm)
  have k₅ : Reads (cellApp k A (T.tensorNat (idNat (χ.app (a, b)))
        (idNat (χ.app (c, d))).symm).hom m)
      (readComp (readRight k A (χ.app (a, b)) (T.tensorObj (F.obj c) (F.obj d)) m)
        (readLeft k A (F.obj (S.tensorObj a b)) (χ.app (c, d)) m))
      (readComp (readLeft k A (T.tensorObj X (F.obj b)) (χ.app (c, d)) m)
        (readRight k A (χ.app (a, b)) (F.obj (S.tensorObj c d)) m))
      ((χ.app (a, b)).hom.trans.naturality (chiComp k A χ c d m)).inv :=
    reads_tensorInterchange k A (χ.app (a, b)) (χ.app (c, d)) m
  have k₅' := k₅.transComp (hI m)
  have hn₃ := ((reads_assocNat_right k A (χ.app (a, b)) (F.obj c) (F.obj d) m).comp
      k₃.whiskerLeft).of_eq rfl
    ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
  have hn₆ := (k₈.whiskerRight.comp
      (reads_assocNat_left k A X (F.obj b) (χ.app (c, d)) m)).of_eq rfl
    ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _))
  have hn₃' := core_readsUnitSquare hn₃ (eP a b ((F.obj c).1.obj ((F.obj d).1.obj m)))
  have hn₆' := core_readsUnitSquare hn₆
    (X.1.toPseudofunctor.map₂Iso ((F.obj b).1.toPseudofunctor.map₂Iso (eP c d m)))
  simp only [Iso.trans_assoc] at hn₃' hn₆'
  exact core_hta1_reads (hN₁ m) k₂ (hω a (S.tensorObj b c) d m) k₄ (hN₂ m) k₆ k₇ (hP m)
    (hω (S.tensorObj a b) c d m) hn₃' k₅' (hω a b (S.tensorObj c d) m) hn₆' (heq m)

end FarTopology.Fusion.OppEnd

end
