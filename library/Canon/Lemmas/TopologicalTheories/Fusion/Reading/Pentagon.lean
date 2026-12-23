/-
Readings of the pentagonator of the opposite tensor product.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OmegaStar

/-!
# Readings of pentagons

At an object the associators of the opposite tensor product are identities, so the pentagonator and
the two comparisons derived from it read as coherence.

* `FarTopology.Fusion.OppEnd.reads_pentagonator`: the pentagonator.
* `FarTopology.Fusion.OppEnd.reads_pentagonRightIso`,
  `FarTopology.Fusion.OppEnd.reads_pentagonLeftIso`: the derived comparisons.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q}

/-- The coherence between three identities and two. -/
abbrev cohThreeTwo (o : Q) : 𝟙 o ≫ 𝟙 o ≫ 𝟙 o ⟶ 𝟙 o ≫ 𝟙 o :=
  𝟙 (𝟙 o ≫ 𝟙 o ≫ 𝟙 o) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o)

/-- The coherence between two identities and three. -/
abbrev cohTwoThree (o : Q) : 𝟙 o ≫ 𝟙 o ⟶ 𝟙 o ≫ 𝟙 o ≫ 𝟙 o :=
  𝟙 (𝟙 o ≫ 𝟙 o) ⊗≫ 𝟙 (𝟙 o ≫ 𝟙 o ≫ 𝟙 o)

/-- A trivialised 2-morphism between a composite of two and one of three reads as coherence. -/
theorem reads_of_isTriv {f₀ f₁ g₀ g₁ g₂ : o ⟶ o} {η : f₀ ≫ f₁ ⟶ g₀ ≫ g₁ ≫ g₂} (a₀ : f₀ ≅ 𝟙 o)
    (a₁ : f₁ ≅ 𝟙 o) (b₀ : g₀ ≅ 𝟙 o) (b₁ : g₁ ≅ 𝟙 o) (b₂ : g₂ ≅ 𝟙 o)
    (h : IsTriv η (trivComp a₀ a₁) (trivComp b₀ (trivComp b₁ b₂))) :
    Reads η (readComp a₀ a₁) (readComp b₀ (readComp b₁ b₂))
      (cohTwoThree o) := by
  unfold IsTriv at h
  rw [show η = (trivComp a₀ a₁).hom ≫ (trivComp b₀ (trivComp b₁ b₂)).inv by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
  simp only [Reads, readComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ f₁ ⊗≫ a₁.hom ⊗≫ (b₂.inv ≫ (λ_ g₂).inv ≫ b₁.inv ▷ g₂) ⊗≫
          ((b₀.inv ≫ b₀.hom) ▷ (g₁ ≫ g₂)) ⊗≫ b₁.hom ▷ g₂ ⊗≫ b₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ f₁ ⊗≫ a₁.hom ⊗≫ b₂.inv ⊗≫ (b₁.inv ≫ b₁.hom) ▷ g₂ ⊗≫
          b₂.hom ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id b₀]; bicategory
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ f₁ ⊗≫ a₁.hom ⊗≫ (b₂.inv ≫ b₂.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id b₁]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A trivialised 2-morphism between a composite of three and one of two reads as coherence. -/
theorem reads_of_isTriv' {f₀ f₁ f₂ g₀ g₁ : o ⟶ o} {η : f₀ ≫ f₁ ≫ f₂ ⟶ g₀ ≫ g₁} (a₀ : f₀ ≅ 𝟙 o)
    (a₁ : f₁ ≅ 𝟙 o) (a₂ : f₂ ≅ 𝟙 o) (b₀ : g₀ ≅ 𝟙 o) (b₁ : g₁ ≅ 𝟙 o)
    (h : IsTriv η (trivComp a₀ (trivComp a₁ a₂)) (trivComp b₀ b₁)) :
    Reads η (readComp a₀ (readComp a₁ a₂)) (readComp b₀ b₁)
      (cohThreeTwo o) := by
  unfold IsTriv at h
  rw [show η = (trivComp a₀ (trivComp a₁ a₂)).hom ≫ (trivComp b₀ b₁).inv by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
  simp only [Reads, readComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ (f₁ ≫ f₂) ⊗≫ a₁.hom ▷ f₂ ⊗≫ a₂.hom ⊗≫ b₁.inv ⊗≫
          (b₀.inv ≫ b₀.hom) ▷ g₁ ⊗≫ b₁.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ a₀.hom ▷ (f₁ ≫ f₂) ⊗≫ a₁.hom ▷ f₂ ⊗≫ a₂.hom ⊗≫
          (b₁.inv ≫ b₁.hom) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id b₀]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- An identity 2-morphism before a trivialisation of the first factor. -/
theorem core_trivFirst {f g : o ⟶ o} {ι : f ⟶ f} (hι : ι = 𝟙 f) (i : f ≅ 𝟙 o) (e : g ≅ 𝟙 o) :
    (i.hom ▷ g ≫ (λ_ g).hom) ≫ e.hom = (ι ≫ i.hom) ▷ g ≫ (λ_ g).hom ≫ e.hom := by
  rw [hι, Category.id_comp, Category.assoc]

/-- A trivialisation followed by an identity factor. -/
theorem core_trivSecond {z : o ⟶ o} {t : z ⟶ 𝟙 o} {t' : z ⟶ 𝟙 o} (h : t' = t) :
    (ρ_ z).hom ≫ t = t' ▷ 𝟙 o ≫ (λ_ (𝟙 o)).hom ≫ 𝟙 (𝟙 o) := by
  rw [h, Category.comp_id, unitors_equal, rightUnitor_naturality]

/-- An identity 2-morphism before a 2-morphism. -/
theorem core_id_comp {f g : o ⟶ o} {ι : f ⟶ f} (hι : ι = 𝟙 f) (i : f ⟶ g) : ι ≫ i = i := by
  rw [hι, Category.id_comp]

/-- Trivialisation along equal trivialisations. -/
theorem core_isTriv_congr {f g : o ⟶ o} {η : f ⟶ g} {a a' : f ≅ 𝟙 o} {b b' : g ≅ 𝟙 o}
    (h : IsTriv η a b) (ha : a = a') (hb : b = b') : IsTriv η a' b' := ha ▸ hb ▸ h

/-- The mate of a pentagon with a cancelled associator is trivialised. -/
theorem core_isTriv_pentagonMate {D Ai T Bc P₁ Q₁ L' : o ⟶ o} {eD : D ≅ 𝟙 o}
    {eAi : Ai ≅ 𝟙 o} {eT : T ≅ 𝟙 o} {eB : Bc ≅ 𝟙 o} {eP : P₁ ≅ 𝟙 o} {eQ : Q₁ ≅ 𝟙 o}
    {eL : L' ≅ 𝟙 o} {c : Ai ≫ T ≅ 𝟙 o} {p : Bc ≫ P₁ ≫ Q₁ ≅ T ≫ D} {u : 𝟙 o ≅ Q₁ ≫ L'}
    (hc : IsTriv c.hom (trivComp eAi eT) (Iso.refl _))
    (hp : IsTriv p.hom (trivComp eB (trivComp eP eQ)) (trivComp eT eD))
    (hu : IsTriv u.hom (Iso.refl _) (trivComp eQ eL)) :
    IsTriv (Iso.refl (D ≫ L') ≪⊗≫ whiskerRightIso c.symm (D ≫ L') ≪⊗≫
        whiskerRightIso (whiskerLeftIso Ai p.symm) L' ≪⊗≫
        whiskerLeftIso (Ai ≫ Bc ≫ P₁) u.symm ≪⊗≫ Iso.refl (Ai ≫ Bc ≫ P₁)).hom
      (trivComp eD eL) (trivComp eAi (trivComp eB eP)) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  repeat' first
    | exact hc.inv
    | exact hp.inv
    | exact hu.inv
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- Trivialisation of an equal 2-morphism. -/
theorem core_isTriv_hom {f g : o ⟶ o} {η η' : f ⟶ g} {a : f ≅ 𝟙 o} {b : g ≅ 𝟙 o}
    (e : η' = η) (h : IsTriv η a b) : IsTriv η' a b := e ▸ h

/-- A comparison of trivialisations is trivialised. -/
theorem core_isTriv_of_eq {f g : o ⟶ o} {η : f ⟶ g} {a : f ≅ 𝟙 o} {b : g ≅ 𝟙 o}
    (h : η = (a ≪≫ b.symm).hom) : IsTriv η a b := h ▸ IsTriv.of_iso a b

/-- An image of a trivialised 2-morphism between constraints of an identity is trivialised. -/
theorem core_isTriv_whisker {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p : P}
    {x x' : p ⟶ p} {ex : x ≅ 𝟙 p} {ex' : x' ≅ 𝟙 p} {u : 𝟙 p ⟶ x ≫ x'}
    {R : G.obj p ⟶ G.obj p} {eR : R ≅ 𝟙 (G.obj p)}
    (ι : G.map (𝟙 p) ≫ 𝟙 (G.obj p) ≅ 𝟙 (G.obj p))
    (hι : IsTriv ι.hom (trivComp (trivMap G (Iso.refl (𝟙 p))) (Iso.refl _)) (Iso.refl _))
    (hu : IsTriv u (Iso.refl _) (trivComp ex ex'))
    {φ : G.map (𝟙 p) ≫ 𝟙 (G.obj p) ⟶ G.map (x ≫ x') ≫ (𝟙 (G.obj p) ≫ 𝟙 (G.obj p))}
    (hφ : φ = G.map₂ u ▷ 𝟙 (G.obj p) ≫ G.map (x ≫ x') ◁ (λ_ (𝟙 (G.obj p))).inv)
    {μ : G.map (x ≫ x') ≫ (𝟙 (G.obj p) ≫ 𝟙 (G.obj p)) ⟶ R}
    (hμ : IsTriv μ (trivComp (trivMap G (trivComp ex ex'))
      (trivComp (Iso.refl _) (Iso.refl _))) eR) :
    IsTriv (ι.inv ≫ φ ≫ μ) (Iso.refl _) eR := by
  subst hφ
  exact hι.inv.comp (((IsTriv.map₂ G hu).whiskerRight.comp
    (IsTriv.leftUnitor_inv.whiskerLeft)).comp hμ)

/-- An identity of an image next to a trivialised 2-morphism is trivialised. -/
theorem core_isTriv_whiskerImage {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {p : P}
    {z z' R : G.obj p ⟶ G.obj p} {ez : z ≅ 𝟙 _} {ez' : z' ≅ 𝟙 _} {eR : R ≅ 𝟙 _}
    {v : 𝟙 (G.obj p) ⟶ z ≫ z'} (ι : G.map (𝟙 p) ≫ 𝟙 (G.obj p) ≅ 𝟙 (G.obj p))
    (hι : IsTriv ι.hom (trivComp (trivMap G (Iso.refl (𝟙 p))) (Iso.refl _)) (Iso.refl _))
    (hv : IsTriv v (Iso.refl _) (trivComp ez ez'))
    {φ : G.map (𝟙 p) ≫ 𝟙 (G.obj p) ⟶ G.map (𝟙 p ≫ 𝟙 p) ≫ (z ≫ z')}
    (hφ : φ = G.map₂ (λ_ (𝟙 p)).inv ▷ 𝟙 (G.obj p) ≫ G.map (𝟙 p ≫ 𝟙 p) ◁ v)
    {μ : G.map (𝟙 p ≫ 𝟙 p) ≫ (z ≫ z') ⟶ R}
    (hμ : IsTriv μ (trivComp (trivMap G (trivComp (Iso.refl _) (Iso.refl _)))
      (trivComp ez ez')) eR) :
    IsTriv (ι.inv ≫ φ ≫ μ) (Iso.refl _) eR := by
  subst hφ
  exact hι.inv.comp (((IsTriv.map₂ G IsTriv.leftUnitor_inv).whiskerRight.comp hv.whiskerLeft).comp
    hμ)

/-- The mate of a pentagon with a cancelled associator on the left is trivialised. -/
theorem core_isTriv_pentagonMate' {Q₁ Bc T D P₁ R₁ L : o ⟶ o} {eQ : Q₁ ≅ 𝟙 o} {eB : Bc ≅ 𝟙 o}
    {eT : T ≅ 𝟙 o} {eD : D ≅ 𝟙 o} {eP : P₁ ≅ 𝟙 o} {eR : R₁ ≅ 𝟙 o} {eL : L ≅ 𝟙 o}
    {u : 𝟙 o ≅ D ≫ L} {p : T ≫ P₁ ≫ R₁ ≅ Bc ≫ D} {c : 𝟙 o ≅ Q₁ ≫ T}
    (hu : IsTriv u.hom (Iso.refl _) (trivComp eD eL))
    (hp : IsTriv p.hom (trivComp eT (trivComp eP eR)) (trivComp eB eD))
    (hc : IsTriv c.hom (Iso.refl _) (trivComp eQ eT)) :
    IsTriv (Iso.refl (Q₁ ≫ Bc) ≪⊗≫ whiskerLeftIso (Q₁ ≫ Bc) u ≪⊗≫
        whiskerRightIso (whiskerLeftIso Q₁ p.symm) L ≪⊗≫
        whiskerRightIso c.symm (P₁ ≫ R₁ ≫ L) ≪⊗≫ Iso.refl (P₁ ≫ R₁ ≫ L)).hom
      (trivComp eQ eB) (trivComp eP (trivComp eR eL)) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Category.id_comp,
    Category.comp_id]
  repeat' first
    | exact hc.inv
    | exact hp.inv
    | exact hu
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- A 2-morphism that reads as an inverse unitor is trivialised. -/
theorem core_isTriv_unit {f g : o ⟶ o} {η : 𝟙 o ⟶ f ≫ g} {a : f ≅ 𝟙 o} {b : g ≅ 𝟙 o}
    (h : Reads η (Iso.refl (𝟙 o)) (readComp a b) (λ_ (𝟙 o)).inv) :
    IsTriv η (Iso.refl (𝟙 o)) (trivComp a b) := by
  unfold Reads at h
  unfold IsTriv
  have h' := h =≫ (λ_ (𝟙 o)).hom
  simpa [readComp] using h'

/-- A 2-morphism that reads as a unitor is trivialised. -/
theorem core_isTriv_counit {f g : o ⟶ o} {η : f ≫ g ⟶ 𝟙 o} {a : f ≅ 𝟙 o} {b : g ≅ 𝟙 o}
    (h : Reads η (readComp a b) (Iso.refl (𝟙 o)) (λ_ (𝟙 o)).hom) :
    IsTriv η (trivComp a b) (Iso.refl (𝟙 o)) := by
  unfold Reads at h
  unfold IsTriv
  simpa [readComp] using h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  (m : M)

/-- The trivialisation of an image of an identity tensored on the right. -/
theorem readRight_assoc_eq (E F G H : LinearModuleEnd k A) :
    readRight k A ((tensorAssociator k A).assocApp E F G) H m ≪≫
        readAssoc k A E F G (H.1.obj m) =
      trivComp (trivMap ((tensorAssociator k A).tensorObj
          ((tensorAssociator k A).tensorObj E F) G).1.toPseudofunctor
        (Iso.refl (𝟙 (H.1.obj m)))) (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))) := by
  exact Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
    (((tensorAssociator k A).tensorObj
      ((tensorAssociator k A).tensorObj E F) G).1.mapId (H.1.obj m))
    (readAssoc k A E F G (H.1.obj m)))

/-- The trivialisation of an image of an associator. -/
theorem readLeft_assoc_eq (E F G H : LinearModuleEnd k A) :
    readLeft k A E ((tensorAssociator k A).assocApp F G H) m ≪≫ E.1.mapId _ =
      trivComp (trivMap E.1.toPseudofunctor (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
        (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))) := by
  exact Iso.ext (core_trivSecond (Q := M)
    (core_id_comp (Q := M) (PrelaxFunctor.map₂_id _ _) _))

/-- The unit of the associators is trivialised. -/
theorem isTriv_assocUnitIso (E F G : LinearModuleEnd k A) :
    IsTriv (cellApp k A ((tensorAssociator k A).assocUnitIso E F G).hom m) (Iso.refl (𝟙 _))
      (trivComp (readAssoc k A E F G m) (readAssocInv k A E F G m)) := by
  exact core_isTriv_unit (Q := M) (reads_assocUnitIso k A E F G m)

/-- The counit of the associators is trivialised. -/
theorem isTriv_assocCounitIso (E F G : LinearModuleEnd k A) :
    IsTriv (cellApp k A ((tensorAssociator k A).assocCounitIso E F G).hom m)
      (trivComp (readAssocInv k A E F G m) (readAssoc k A E F G m)) (Iso.refl (𝟙 _)) := by
  exact core_isTriv_counit (Q := M) (reads_assocCounitIso k A E F G m)

/-- The trivialisation of an image of an inverse associator. -/
abbrev trivLeftInv (E F G H : LinearModuleEnd k A) :=
  trivComp (trivMap E.1.toPseudofunctor (readAssocInv k A F G H m))
    (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))))

/-- The trivialisation of an image of an inverse associator, as a reading. -/
theorem readLeft_assocInv_eq (E F G H : LinearModuleEnd k A) :
    readLeft k A E ((tensorAssociator k A).assocInvApp F G H) m ≪≫
        E.1.map₂Iso (readAssocInv k A F G H m) ≪≫ E.1.mapId _ = trivLeftInv k A m E F G H := by
  exact Iso.ext (core_trivSecond (Q := M) rfl)

/-- The trivialisation of an inverse associator tensored on the right. -/
theorem readRight_assocInv_eq (E F G H : LinearModuleEnd k A) :
    readRight k A ((tensorAssociator k A).assocInvApp E F G) H m ≪≫
        readAssocInv k A E F G (H.1.obj m) =
      trivComp (trivMap ((tensorAssociator k A).tensorObj E
          ((tensorAssociator k A).tensorObj F G)).1.toPseudofunctor
        (Iso.refl (𝟙 (H.1.obj m)))) (readAssocInv k A E F G (H.1.obj m)) := by
  exact Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
    (((tensorAssociator k A).tensorObj E
      ((tensorAssociator k A).tensorObj F G)).1.mapId (H.1.obj m))
    (readAssocInv k A E F G (H.1.obj m)))

/-- The component of the pentagonator is trivialised. -/
theorem isTriv_pentagonator (E F G H : LinearModuleEnd k A) :
    IsTriv (cellApp k A ((monoidal k A).pentagonator.app E F G H).hom m)
      (trivComp (trivComp (trivMap ((tensorAssociator k A).tensorObj
          ((tensorAssociator k A).tensorObj E F) G).1.toPseudofunctor
            (Iso.refl (𝟙 (H.1.obj m)))) (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))))
        (trivComp (readAssoc k A E ((tensorAssociator k A).tensorObj F G) H m)
          (trivComp (trivMap E.1.toPseudofunctor
            (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
              (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))))))
      (trivComp (readAssoc k A ((tensorAssociator k A).tensorObj E F) G H m)
        (readAssoc k A E F ((tensorAssociator k A).tensorObj G H) m)) :=
  core_isTriv_of_eq (Q := M) (pentagonator_cellApp k A E F G H m)

/-- The component of the pentagonator reads as coherence. -/
theorem reads_pentagonator (E F G H : LinearModuleEnd k A) :
    Reads (cellApp k A ((monoidal k A).pentagonator.app E F G H).hom m)
      (readComp (readRight k A ((tensorAssociator k A).assocApp E F G) H m ≪≫
          readAssoc k A E F G (H.1.obj m))
        (readComp (readAssoc k A E ((tensorAssociator k A).tensorObj F G) H m)
          (readLeft k A E ((tensorAssociator k A).assocApp F G H) m ≪≫ E.1.mapId _)))
      (readComp (readAssoc k A ((tensorAssociator k A).tensorObj E F) G H m)
        (readAssoc k A E F ((tensorAssociator k A).tensorObj G H) m))
      (cohThreeTwo (Q := M) (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))) := by
  refine reads_of_isTriv' (Q := M) _ _ _ _ _ ?_
  exact core_isTriv_congr (Q := M) (isTriv_pentagonator k A m E F G H)
    (congrArg₂ (fun x y => trivComp x (trivComp (Iso.refl _) y))
      (readRight_assoc_eq k A m E F G H).symm (readLeft_assoc_eq k A m E F G H).symm) rfl

/-- The image of a unit of the associators is trivialised. -/
theorem isTriv_whiskerTensorLeft (E F G H : LinearModuleEnd k A) :
    IsTriv (cellApp k A ((tensorAssociator k A).whiskerTensorLeft E
        ((tensorAssociator k A).assocUnitIso F G H)).hom m) (Iso.refl (𝟙 _))
      (trivComp (trivComp (trivMap E.1.toPseudofunctor
          (Iso.refl (𝟙 (F.1.obj (G.1.obj (H.1.obj m))))))
            (Iso.refl (𝟙 (E.1.obj (F.1.obj (G.1.obj (H.1.obj m)))))))
        (trivLeftInv k A m E F G H)) := by
  refine core_isTriv_whisker (Q := M) (P := M) E.1.toPseudofunctor
    (cellIso k A ((tensorAssociator k A).tensorIdIso E _) m) ?_
    (isTriv_assocUnitIso k A m F G H)
    (φ := cellApp k A ((tensorAssociator k A).tensorHomIso (λ_ (𝟙 E)).symm
      ((tensorAssociator k A).assocUnitIso F G H)).hom m) rfl
    (core_isTriv_hom (Q := M)
      (hcompComp_hom_app ((tensorAssociator k A).assocApp F G H).hom.trans
        ((tensorAssociator k A).assocInvApp F G H).hom.trans
        (𝟙 E : E ⟶ E).hom.trans (𝟙 E : E ⟶ E).hom.trans m)
      (isTriv_hcompComp (Q := M) (P := M) E.1.toPseudofunctor
        (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))))
  exact core_isTriv_hom (Q := M) (cellApp_tensorIdIso k A E _ m)
    (isTriv_hcompId (Q := M) (P := M) E.1.toPseudofunctor _)

/-- The comparison at a right pentagon reads as coherence. -/
theorem reads_pentagonRightIso (E F G H : LinearModuleEnd k A) :
    Reads (cellApp k A (pentagonRightIso (monoidal k A).pentagonator E F G H).hom m)
      (readComp (readAssoc k A E F ((tensorAssociator k A).tensorObj G H) m)
        (readLeft k A E ((tensorAssociator k A).assocInvApp F G H) m ≪≫
          E.1.map₂Iso (readAssocInv k A F G H m) ≪≫ E.1.mapId _))
      (readComp (readAssocInv k A ((tensorAssociator k A).tensorObj E F) G H m)
        (readComp (readRight k A ((tensorAssociator k A).assocApp E F G) H m ≪≫
            readAssoc k A E F G (H.1.obj m))
          (readAssoc k A E ((tensorAssociator k A).tensorObj F G) H m)))
      (cohTwoThree (Q := M) (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))) := by
  refine reads_of_isTriv (Q := M) _ _ _ _ _ ?_
  refine core_isTriv_congr (Q := M) (core_isTriv_pentagonMate (Q := M)
    (c := cellIso k A ((tensorAssociator k A).assocCounitIso
      ((tensorAssociator k A).tensorObj E F) G H) m)
    (p := cellIso k A ((monoidal k A).pentagonator.app E F G H) m)
    (u := cellIso k A ((tensorAssociator k A).whiskerTensorLeft E
      ((tensorAssociator k A).assocUnitIso F G H)) m)
    (isTriv_assocCounitIso k A m _ _ _)
    (isTriv_pentagonator k A m E F G H)
    (isTriv_whiskerTensorLeft k A m E F G H))
    (congrArg₂ trivComp rfl (readLeft_assocInv_eq k A m E F G H).symm)
    (congrArg₂ trivComp rfl (congrArg₂ trivComp (readRight_assoc_eq k A m E F G H).symm rfl))

/-- The image of an inverse counit of the associators is trivialised. -/
theorem isTriv_whiskerTensorRight (E F G H : LinearModuleEnd k A) :
    IsTriv (cellApp k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso E F G).symm H).hom m) (Iso.refl (𝟙 _))
      (trivComp
        (trivComp (trivMap ((tensorAssociator k A).tensorObj E
            ((tensorAssociator k A).tensorObj F G)).1.toPseudofunctor
              (Iso.refl (𝟙 (H.1.obj m)))) (readAssocInv k A E F G (H.1.obj m)))
        (trivComp (trivMap ((tensorAssociator k A).tensorObj
            ((tensorAssociator k A).tensorObj E F) G).1.toPseudofunctor
              (Iso.refl (𝟙 (H.1.obj m))))
          (readAssoc k A E F G (H.1.obj m)))) := by
  exact core_isTriv_whiskerImage (Q := M) (P := M)
    ((tensorAssociator k A).tensorObj E
      ((tensorAssociator k A).tensorObj F G)).1.toPseudofunctor
    (cellIso k A ((tensorAssociator k A).tensorIdIso
      ((tensorAssociator k A).tensorObj E ((tensorAssociator k A).tensorObj F G)) H) m)
    (core_isTriv_hom (Q := M) (cellApp_tensorIdIso k A _ H m)
      (isTriv_hcompId (Q := M) (P := M) _ _))
    (φ := cellApp k A ((tensorAssociator k A).tensorHomIso
      ((tensorAssociator k A).assocCounitIso E F G).symm (λ_ (𝟙 H)).symm).hom m)
    (IsTriv.inv (η := cellIso k A ((tensorAssociator k A).assocCounitIso E F G) (H.1.obj m))
      (isTriv_assocCounitIso k A (H.1.obj m) E F G)) rfl
    (core_isTriv_hom (Q := M)
      (hcompComp_hom_app (𝟙 H : H ⟶ H).hom.trans (𝟙 H : H ⟶ H).hom.trans
        ((tensorAssociator k A).assocInvApp E F G).hom.trans
        ((tensorAssociator k A).assocApp E F G).hom.trans m)
      (isTriv_hcompComp (Q := M) (P := M) _
        (IsTriv.square (naturality_trivMap (Q := M) (P := M) _ _))))

/-- The comparison at a left pentagon reads as coherence. -/
theorem reads_pentagonLeftIso (E F G H : LinearModuleEnd k A) :
    Reads (cellApp k A (pentagonLeftIso (monoidal k A).pentagonator E F G H).inv m)
      (readComp (readAssoc k A E ((tensorAssociator k A).tensorObj F G) H m)
        (readComp (readLeft k A E ((tensorAssociator k A).assocApp F G H) m ≪≫ E.1.mapId _)
          (readAssocInv k A E F ((tensorAssociator k A).tensorObj G H) m)))
      (readComp (readRight k A ((tensorAssociator k A).assocInvApp E F G) H m ≪≫
          readAssocInv k A E F G (H.1.obj m))
        (readAssoc k A ((tensorAssociator k A).tensorObj E F) G H m))
      (cohThreeTwo (Q := M) (E.1.obj (F.1.obj (G.1.obj (H.1.obj m))))) := by
  refine reads_of_isTriv' (Q := M) _ _ _ _ _ ?_
  exact core_isTriv_congr (Q := M) (IsTriv.inv
    (η := cellIso k A (pentagonLeftIso (monoidal k A).pentagonator E F G H) m)
    (core_isTriv_pentagonMate' (Q := M)
      (u := cellIso k A ((tensorAssociator k A).assocUnitIso E F
        ((tensorAssociator k A).tensorObj G H)) m)
      (p := cellIso k A ((monoidal k A).pentagonator.app E F G H) m)
      (c := cellIso k A ((tensorAssociator k A).whiskerTensorRight
        ((tensorAssociator k A).assocCounitIso E F G).symm H) m)
      (isTriv_assocUnitIso k A m _ _ _) (isTriv_pentagonator k A m E F G H)
      (isTriv_whiskerTensorRight k A m E F G H)))
    (congrArg₂ trivComp rfl (congrArg₂ trivComp (readLeft_assoc_eq k A m E F G H).symm rfl))
    (congrArg₂ trivComp (readRight_assocInv_eq k A m E F G H).symm rfl)

end FarTopology.Fusion.OppEnd
