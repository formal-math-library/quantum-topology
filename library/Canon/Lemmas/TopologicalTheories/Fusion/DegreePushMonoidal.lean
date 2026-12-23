/-
Twisted graded 2-vector spaces along a homomorphism of groups.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.TopologicalTheories.Fusion.DegreePush

/-!
# Restriction of a twisted grading along a homomorphism

A homomorphism `φ : G →* Γ` gives a monoidal homomorphism from `2Vect_G^(ω ∘ φ)` to
`2Vect_Γ^ω` on the pushforward of degrees, with comparisons that relabel summands.

## Main definitions

* `FarTopology.Fusion.degreePushData`: the data.
* `FarTopology.Fusion.degreePushHomomorphism`: the monoidal homomorphism.
-/

universe u v v'

open CategoryTheory Bicategory HigherFusion GradedTwoVect
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

variable {k : Type u} [Field k] {G : Type v} [Group G] {Γ : Type v'} [Group Γ] (φ : G →* Γ)

/-- The tensor product of pushforwards and the pushforward of the tensor product differ by a
reindexing. -/
theorem isReindexing_degreePush :
    IsReindexing (((degreePush (k := k) φ).prod (degreePush φ)).comp
        (tensorAssociator k Γ).tensor)
      ((tensorAssociator k G).tensor.comp (degreePush φ))
      (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) := by
  refine ⟨fun P x => map_mul φ _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro P p x
    change ((degreePush φ).map₂ ((tensor k G).mapId P).hom ≫
        ((degreePush φ).mapId (tensorObj P.1 P.2)).hom).mat _ _ =
      (tensorMap₂ ((degreePush φ).mapId P.1).hom ((degreePush φ).mapId P.2).hom ≫
        ((tensor k Γ).mapId (degObj φ P.1, degObj φ P.2)).hom).mat _ _
    simp only [degreePush_mapId_eq, tensor, monoIso_hom, Units.val_one, degreePush_map₂_monoHom,
      tensorMap₂_monoHom]
    repeat erw [monoHom_comp]
    exact monoHom_mat_congr Iff.rfl (by simp)
  · intro _ _ _ f g p q h
    change ((degreePush φ).map₂ ((tensor k G).mapComp f g).hom ≫
        ((degreePush φ).mapComp (tensorMap f.1 f.2) (tensorMap g.1 g.2)).hom).mat _ _ =
      (tensorMap₂ ((degreePush φ).mapComp f.1 g.1).hom ((degreePush φ).mapComp f.2 g.2).hom ≫
        ((tensor k Γ).mapComp ((degreePush φ).map f.1 ×ₘ (degreePush φ).map f.2)
          ((degreePush φ).map g.1 ×ₘ (degreePush φ).map g.2)).hom).mat _ _
    simp only [degreePush_mapComp_eq, tensor, monoIso_hom, Units.val_one, degreePush_map₂_monoHom,
      tensorMap₂_monoHom, monoHom_comp]
    repeat erw [monoHom_comp]
    exact monoHom_mat_congr Iff.rfl (by simp)

/-- The tensor comparison. -/
def degChi : Bicategory.Equivalence
    (((degreePush (k := k) φ).prod (degreePush φ)).comp (tensorAssociator k Γ).tensor)
    ((tensorAssociator k G).tensor.comp (degreePush φ)) :=
  IsReindexing.toEquivalence (e := fun _ => Equiv.refl _) (φ := fun _ => Equiv.refl _)
    (isReindexing_degreePush φ)

/-- The bijection of bases of a square of the tensor comparison. -/
def chiNatEquiv {A A' B B' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B') :
    ((tensorAssociator k Γ).tensorHom ((degreePush φ).map f) ((degreePush φ).map g) ≫
        (degChi φ).hom.app (A', B')).basis ≃
      ((degChi φ).hom.app (A, B) ≫
        (degreePush φ).map ((tensorAssociator k G).tensorHom f g)).basis :=
  (isReindexing_degreePush φ).squareEquiv (f ×ₘ g)

/-- The relabelling of the tensor comparison keeps sources. -/
theorem chiNatEquiv_src {A A' B B' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B') :
    ∀ p, ((degChi φ).hom.app (A, B) ≫
        (degreePush φ).map ((tensorAssociator k G).tensorHom f g)).src (chiNatEquiv φ f g p) =
      ((tensorAssociator k Γ).tensorHom ((degreePush φ).map f) ((degreePush φ).map g) ≫
        (degChi φ).hom.app (A', B')).src p :=
  fun _ => rfl

/-- The relabelling of the tensor comparison keeps targets. -/
theorem chiNatEquiv_tgt {A A' B B' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B') :
    ∀ p, ((degChi φ).hom.app (A, B) ≫
        (degreePush φ).map ((tensorAssociator k G).tensorHom f g)).tgt (chiNatEquiv φ f g p) =
      ((tensorAssociator k Γ).tensorHom ((degreePush φ).map f) ((degreePush φ).map g) ≫
        (degChi φ).hom.app (A', B')).tgt p :=
  (isReindexing_degreePush φ).squareEquiv_tgt (f ×ₘ g)

/-- The cell of the tensor comparison at two 1-morphisms relabels summands. -/
theorem tensorComparisonNat_degChi {A A' B B' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B') :
    tensorComparisonNat (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
        (degChi φ).hom f g =
      relabel (chiNatEquiv φ f g) (chiNatEquiv_src φ f g) (chiNatEquiv_tgt φ f g) :=
  rfl

variable (k) in
/-- The unit comparison. -/
def degUnit : Bicategory.Equivalence (tensorUnit k Γ).unit
    ((degreePush φ).obj (tensorUnit k G).unit) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := reindex (Equiv.refl Unit) fun _ => map_one φ)
    (g := reindex (Equiv.refl Unit) fun _ => (map_one φ).symm)
    (relabel
      { toFun := fun x => Meet.mk x x rfl
        invFun := fun p => p.fst
        left_inv := fun _ => rfl
        right_inv := fun p => Meet.ext rfl p.meet } (fun _ => rfl) fun _ => rfl)
    (relabel
      { toFun := fun p => p.fst
        invFun := fun x => Meet.mk x x rfl
        left_inv := fun p => Meet.ext rfl p.meet
        right_inv := fun _ => rfl } (fun _ => rfl) fun p => p.meet)

/-! ### The cells -/

section Cells

variable (A B C : GradedTwoVect k G)

/-- The bijection of bases of the associativity cell. -/
def degOmegaEquiv :
    ((tensorAssociator k Γ).tensorHom ((degChi φ).hom.app (A, B)) (𝟙 ((degreePush φ).obj C)) ≫
        (degChi φ).hom.app ((tensorAssociator k G).tensorObj A B, C) ≫
        (degreePush φ).map ((tensorAssociator k G).assocApp A B C)).basis ≃
      ((tensorAssociator k Γ).assocApp ((degreePush φ).obj A) ((degreePush φ).obj B)
          ((degreePush φ).obj C) ≫
        (tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) ((degChi φ).hom.app (B, C)) ≫
        (degChi φ).hom.app (A, (tensorAssociator k G).tensorObj B C)).basis where
  toFun p := Meet.mk p.fst
    (Meet.mk (Equiv.prodAssoc _ _ _ p.fst) (Equiv.prodAssoc _ _ _ p.fst) rfl) rfl
  invFun q := Meet.mk q.fst (Meet.mk q.fst q.fst rfl) rfl
  left_inv p := Meet.ext rfl (Meet.ext p.meet (p.meet.trans p.snd.meet))
  right_inv q := Meet.ext rfl (Meet.ext q.meet (q.meet.trans q.snd.meet))

/-- The relabelling of the associativity comparison keeps sources. -/
theorem degOmegaEquiv_src :
    ∀ p, ((tensorAssociator k Γ).assocApp ((degreePush φ).obj A) ((degreePush φ).obj B)
          ((degreePush φ).obj C) ≫
        (tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) ((degChi φ).hom.app (B, C)) ≫
        (degChi φ).hom.app (A, (tensorAssociator k G).tensorObj B C)).src
          (degOmegaEquiv φ A B C p) =
      ((tensorAssociator k Γ).tensorHom ((degChi φ).hom.app (A, B)) (𝟙 ((degreePush φ).obj C)) ≫
        (degChi φ).hom.app ((tensorAssociator k G).tensorObj A B, C) ≫
        (degreePush φ).map ((tensorAssociator k G).assocApp A B C)).src p :=
  fun _ => rfl

/-- The relabelling of the associativity comparison keeps targets. -/
theorem degOmegaEquiv_tgt :
    ∀ p, ((tensorAssociator k Γ).assocApp ((degreePush φ).obj A) ((degreePush φ).obj B)
          ((degreePush φ).obj C) ≫
        (tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) ((degChi φ).hom.app (B, C)) ≫
        (degChi φ).hom.app (A, (tensorAssociator k G).tensorObj B C)).tgt
          (degOmegaEquiv φ A B C p) =
      ((tensorAssociator k Γ).tensorHom ((degChi φ).hom.app (A, B)) (𝟙 ((degreePush φ).obj C)) ≫
        (degChi φ).hom.app ((tensorAssociator k G).tensorObj A B, C) ≫
        (degreePush φ).map ((tensorAssociator k G).assocApp A B C)).tgt p :=
  fun p => congrArg (Equiv.prodAssoc A.ι B.ι C.ι) (p.meet.trans p.snd.meet)

/-- The bijection of bases of the left unit cell. -/
def degGammaEquiv :
    ((tensorUnit k Γ).lApp ((degreePush φ).obj A)).basis ≃
      ((tensorAssociator k Γ).tensorHom (degUnit k φ).hom (𝟙 ((degreePush φ).obj A)) ≫
        (degChi φ).hom.app ((tensorUnit k G).unit, A) ≫
        (degreePush φ).map ((tensorUnit k G).lApp A)).basis where
  toFun p := Meet.mk p (Meet.mk p p rfl) rfl
  invFun q := q.fst
  left_inv _ := rfl
  right_inv q := Meet.ext rfl (Meet.ext q.meet (q.meet.trans q.snd.meet))

/-- The relabelling of the left unit comparison keeps sources. -/
theorem degGammaEquiv_src :
    ∀ p, ((tensorAssociator k Γ).tensorHom (degUnit k φ).hom (𝟙 ((degreePush φ).obj A)) ≫
        (degChi φ).hom.app ((tensorUnit k G).unit, A) ≫
        (degreePush φ).map ((tensorUnit k G).lApp A)).src (degGammaEquiv φ A p) =
      ((tensorUnit k Γ).lApp ((degreePush φ).obj A)).src p :=
  fun _ => rfl

/-- The relabelling of the left unit comparison keeps targets. -/
theorem degGammaEquiv_tgt :
    ∀ p, ((tensorAssociator k Γ).tensorHom (degUnit k φ).hom (𝟙 ((degreePush φ).obj A)) ≫
        (degChi φ).hom.app ((tensorUnit k G).unit, A) ≫
        (degreePush φ).map ((tensorUnit k G).lApp A)).tgt (degGammaEquiv φ A p) =
      ((tensorUnit k Γ).lApp ((degreePush φ).obj A)).tgt p :=
  fun _ => rfl

/-- The bijection of bases of the right unit cell. -/
def degDeltaEquiv :
    ((tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) (degUnit k φ).hom ≫
        (degChi φ).hom.app (A, (tensorUnit k G).unit) ≫
        (degreePush φ).map ((tensorUnit k G).rApp A)).basis ≃
      ((tensorUnit k Γ).rApp ((degreePush φ).obj A)).basis where
  toFun q := q.fst
  invFun p := Meet.mk p (Meet.mk p p rfl) rfl
  left_inv q := Meet.ext rfl (Meet.ext q.meet (q.meet.trans q.snd.meet))
  right_inv _ := rfl

/-- The relabelling of the right unit comparison keeps sources. -/
theorem degDeltaEquiv_src :
    ∀ p, ((tensorUnit k Γ).rApp ((degreePush φ).obj A)).src (degDeltaEquiv φ A p) =
      ((tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) (degUnit k φ).hom ≫
        (degChi φ).hom.app (A, (tensorUnit k G).unit) ≫
        (degreePush φ).map ((tensorUnit k G).rApp A)).src p :=
  fun _ => rfl

/-- The relabelling of the right unit comparison keeps targets. -/
theorem degDeltaEquiv_tgt :
    ∀ p, ((tensorUnit k Γ).rApp ((degreePush φ).obj A)).tgt (degDeltaEquiv φ A p) =
      ((tensorAssociator k Γ).tensorHom (𝟙 ((degreePush φ).obj A)) (degUnit k φ).hom ≫
        (degChi φ).hom.app (A, (tensorUnit k G).unit) ≫
        (degreePush φ).map ((tensorUnit k G).rApp A)).tgt p :=
  fun p => congrArg (Equiv.prodPUnit A.ι) (p.meet.trans p.snd.meet)

end Cells

variable (k) in
/-- The associativity cell. -/
def degOmega (A B C : GradedTwoVect k G) :
    TensorComparison.AssocCell (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (degChi φ).hom A B C :=
  relabel (degOmegaEquiv φ A B C) (degOmegaEquiv_src φ A B C) (degOmegaEquiv_tgt φ A B C)

set_option backward.isDefEq.respectTransparency false in
/-- The associativity cells are natural. -/
theorem degOmega_naturality :
    TensorComparison.AssocCellNatural (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (degChi φ).hom (degOmega k φ) := by
  intro A B C A' B' C' f g h
  simp only [degOmega, pasteNat, TensorAssociator.tensorNat, idNat, Pseudofunctor.mapSquare,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    PrelaxFunctor.map₂Iso_hom, tensorComparisonNat_degChi, tensorator_eq, assocNat_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, degreePush_mapComp_eq,
    degreePush_map₂_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight,
    tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

variable (k) in
/-- The left unit cell. -/
def degGamma (A : GradedTwoVect k G) :
    TensorComparison.LeftUnitCell (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (U := tensorUnit k G) (U' := tensorUnit k Γ) (degChi φ).hom (degUnit k φ).hom A :=
  relabel (degGammaEquiv φ A) (degGammaEquiv_src φ A) (degGammaEquiv_tgt φ A)

set_option backward.isDefEq.respectTransparency false in
/-- The left unit cells are natural. -/
theorem degGamma_naturality :
    TensorComparison.LeftUnitCellNatural (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (U := tensorUnit k G) (U' := tensorUnit k Γ) (degChi φ).hom (degUnit k φ).hom
      (degGamma k φ) := by
  intro A A' f
  simp only [degGamma, pasteNat, TensorAssociator.tensorNat, idNat, Pseudofunctor.mapSquare,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    PrelaxFunctor.map₂Iso_hom, tensorComparisonNat_degChi, tensorator_eq, lNat_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, degreePush_mapId_eq,
    degreePush_mapComp_eq, degreePush_map₂_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight,
        tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

variable (k) in
/-- The right unit cell. -/
def degDelta (A : GradedTwoVect k G) :
    TensorComparison.RightUnitCell (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (U := tensorUnit k G) (U' := tensorUnit k Γ) (degChi φ).hom (degUnit k φ).hom A :=
  relabel (degDeltaEquiv φ A) (degDeltaEquiv_src φ A) (degDeltaEquiv_tgt φ A)

set_option backward.isDefEq.respectTransparency false in
/-- The right unit cells are natural. -/
theorem degDelta_naturality :
    TensorComparison.RightUnitCellNatural (S := tensorAssociator k G) (S' := tensorAssociator k Γ)
      (U := tensorUnit k G) (U' := tensorUnit k Γ) (degChi φ).hom (degUnit k φ).hom
      (degDelta k φ) := by
  intro A A' f
  simp only [degDelta, pasteNat, TensorAssociator.tensorNat, idNat, Pseudofunctor.mapSquare,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom,
    PrelaxFunctor.map₂Iso_hom, tensorComparisonNat_degChi, tensorator_eq, rNat_eq,
    monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq, degreePush_mapId_eq,
    degreePush_mapComp_eq, degreePush_map₂_monoHom, whiskerLeft_monoHom, monoHom_whiskerRight,
        tensor₂_monoHom, monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-! ### The homomorphism -/

variable {θ : (Fin 4 → G) → kˣ} {ω : (Fin 4 → Γ) → kˣ} (hθ : IsNormalizedCocycle θ)
  (hω : IsNormalizedCocycle ω)

/-- The data of the homomorphism. -/
def degreePushData :
    MonoidalHomomorphismData (monoidal θ hθ).tensorUnit (monoidal ω hω).tensorUnit where
  toPseudofunctor := degreePush φ
  χ := degChi φ
  ι := degUnit k φ
  ω := degOmega k φ
  ω_naturality := degOmega_naturality φ
  γ := degGamma k φ
  γ_naturality := degGamma_naturality φ
  δ := degDelta k φ
  δ_naturality := degDelta_naturality φ

end FarTopology.Fusion

end
