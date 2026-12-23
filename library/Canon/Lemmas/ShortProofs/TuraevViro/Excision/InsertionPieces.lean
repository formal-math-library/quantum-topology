/-
An insertion of a surface into another, with the colours of the two surfaces given apart.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionUnion

/-!
# Insertion of a surface into a piece

A surface `S` with discs `Q` and a piece `R` with the outer discs `ι` and inner discs `Q` make,
after an insertion along the pairs, a surface `T` with the discs `ι`.  Given colours of the discs
of both and pairings of those of every pair, states in the images of the operators of the
cylinders of `S` and `R` make one of `T`, naturally, and bijectively over all paired colours.

## Main definitions

* `TuraevViro.Excision.sumHom`: morphisms of colours on two sets of discs as one family.
* `TuraevViro.Excision.IsInsertion.insertPiece`: the bilinear map.

## Main results

* `TuraevViro.Excision.IsInsertion.insertPiece_natural`: naturality in all colours.
* `TuraevViro.Excision.IsInsertion.bijective_sum_insertPiece`: all paired colours.
-/

universe s w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct DirectSum

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι₀ ι₁ ι₂ : Type} {j₁ : ι₁ → ι₀}
  {j₂ : ι₂ → ι₀}

/-- Morphisms of colours on two sets of discs as one family. -/
def sumHom {X X' : ι₁ → Center C} {W W' : ι₂ → Center C} (f : ∀ c, X c ⟶ X' c)
    (g : ∀ c, W c ⟶ W' c) : ∀ c, Sum.elim X W c ⟶ Sum.elim X' W' c
  | .inl c => f c
  | .inr c => g c

variable (hj : Function.Bijective (Sum.elim j₁ j₂))

/-- The colours of the discs of a union from those of the parts. -/
def unionColours (X : ι₁ → Center C) (W : ι₂ → Center C) (d : ι₀) : Center C :=
  Sum.elim X W ((Equiv.ofBijective _ hj).symm d)

omit [Category.{v} C] [MonoidalCategory C] in
/-- The discs of the first part. -/
theorem symm_apply_left (c : ι₁) : (Equiv.ofBijective _ hj).symm (j₁ c) = Sum.inl c :=
  (Equiv.ofBijective _ hj).symm_apply_apply (Sum.inl c)

omit [Category.{v} C] [MonoidalCategory C] in
/-- The discs of the second part. -/
theorem symm_apply_right (c : ι₂) : (Equiv.ofBijective _ hj).symm (j₂ c) = Sum.inr c :=
  (Equiv.ofBijective _ hj).symm_apply_apply (Sum.inr c)

/-- The colours of the first part. -/
theorem unionColours_left (X : ι₁ → Center C) (W : ι₂ → Center C) :
    unionColours hj X W ∘ j₁ = X :=
  funext fun c => congrArg (Sum.elim X W) (symm_apply_left hj c)

/-- The colours of the second part. -/
theorem unionColours_right (X : ι₁ → Center C) (W : ι₂ → Center C) :
    unionColours hj X W ∘ j₂ = W :=
  funext fun c => congrArg (Sum.elim X W) (symm_apply_right hj c)

/-- Morphisms at equal discs. -/
theorem hom_comp_eqToHom {ι : Type} {F G : ι → Center C} (h : ∀ x, F x ⟶ G x) {x y : ι}
    (e : x = y) : h x ≫ eqToHom (congrArg G e) = eqToHom (congrArg F e) ≫ h y := by
  subst e
  simp

end Colours

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Identities of the colours act as the identity. -/
theorem colourMap_id {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (T : DiscClosure K P v) (Y : ι → Center C) :
    T.colourMap k (fun c => 𝟙 (Y c)) = LinearMap.id := by
  classical
  rw [colourMap_eq]
  refine StringNet.discLabelIncl_hom_ext k T.toMap T.orientation T.base _ fun l y => ?_
  rw [StringNet.extendedStateSpaceMap_discLabelIncl, LinearMap.id_apply]
  refine congrArg _ ((LinearMap.congr_fun ((congrArg PiTensorProduct.map (funext fun f => ?_)).trans
    PiTensorProduct.map_id) y).trans rfl)
  refine LinearMap.ext fun ψ => ?_
  cases f with
  | inl t => exact Category.comp_id ψ
  | inr c => exact (congrArg (ψ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id ψ)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- Morphisms of colours at equal colours. -/
theorem colourMap_spaceCast {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (T : DiscClosure K P v) {Y Y' Z Z' : ι → Center C}
    (hY : Y = Z) (hY' : Y' = Z') (g : ∀ c, Y c ⟶ Y' c) (g' : ∀ c, Z c ⟶ Z' c)
    (hg : ∀ c, g c ≫ eqToHom (congrFun hY' c) = eqToHom (congrFun hY c) ≫ g' c)
    (x : T.space k Y) :
    T.colourMap k g' (spaceCast k T hY x) = spaceCast k T hY' (T.colourMap k g x) := by
  subst hY hY'
  obtain rfl : g = g' := funext fun c => by simpa using hg c
  rfl

/-- Equal colours give a bijection of the images. -/
theorem bijective_restrict_spaceCast {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (T : DiscClosure K P v) {Y Y' : ι → Center C} (h : Y = Y') :
    Function.Bijective ((spaceCast k T h).restrict
      fun _ hx => (bijOn_spaceCast k r T h).mapsTo hx) := by
  subst h
  exact Function.bijective_id

variable {n₀ n n₁ n₂ : ℕ} {ι₀ ι Q : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : Q → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}
  {v₂ : ι ⊕ Q → Fin n₂}
  {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {S : DiscClosure K₁ P₁ v₁}
  {R : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin n₂ → Fin n₀} {j₁ : Q → ι₀}
  {j₂ : ι ⊕ Q → ι₀}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (j₂ (Sum.inr q)) ⊗ Y (j₁ q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ fun c => j₂ (Sum.inl c)))}
  (h : IsInsertion.{s} k r U T j₁ (fun q => j₂ (Sum.inr q)) (fun c => j₂ (Sum.inl c)) ins)
  (hU : IsDisjointUnion U S R i₁ i₂ j₁ j₂)

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The colours of the joined surface. -/
theorem unionColours_outer (X : Q → Center C) (Y : ι → Center C) (W : Q → Center C) :
    unionColours hU.discs X (Sum.elim Y W) ∘ (fun c => j₂ (Sum.inl c)) = Y :=
  funext fun c => congrFun (unionColours_right hU.discs X (Sum.elim Y W)) (Sum.inl c)

variable {X X' : Q → Center C} {Y Y' : ι → Center C} {W W' : Q → Center C}

/-- The pairings on the discs of the union. -/
def unionPairing (π : ∀ q, W q ⊗ X q ⟶ 𝟙_ (Center C)) (q : Q) :
    unionColours hU.discs X (Sum.elim Y W) (j₂ (Sum.inr q)) ⊗
      unionColours hU.discs X (Sum.elim Y W) (j₁ q) ⟶ 𝟙_ (Center C) :=
  castPairing (congrFun (unionColours_left hU.discs X (Sum.elim Y W)) q)
    (congrFun (unionColours_right hU.discs X (Sum.elim Y W)) (Sum.inr q)) (π q)

/-- States of a surface and a piece in the images as one state of the joined surface. -/
def IsInsertion.insertPiece (π : ∀ q, W q ⊗ X q ⟶ 𝟙_ (Center C)) :
    LinearMap.range (S.projector k X r) →ₗ[k]
      LinearMap.range (R.projector k (Sum.elim Y W) r) →ₗ[k]
        LinearMap.range (T.projector k Y r) :=
  let Z := unionColours hU.discs X (Sum.elim Y W)
  ((h.union k r hU Z (unionPairing hU π)).compl₁₂
      ((spaceCast k S (unionColours_left hU.discs X (Sum.elim Y W)).symm).restrict
        fun _ hx => (bijOn_spaceCast k r S _).mapsTo hx)
      ((spaceCast k R (unionColours_right hU.discs X (Sum.elim Y W)).symm).restrict
        fun _ hx => (bijOn_spaceCast k r R _).mapsTo hx)).compr₂
    ((spaceCast k T (unionColours_outer hU X Y W)).restrict
      fun _ hx => (bijOn_spaceCast k r T _).mapsTo hx)

/-- **Naturality in all colours**, for morphisms that keep the pairings. -/
theorem IsInsertion.insertPiece_natural (f : ∀ c, Y c ⟶ Y' c) (g : ∀ q, X q ⟶ X' q)
    (g' : ∀ q, W q ⟶ W' q) (π : ∀ q, W q ⊗ X q ⟶ 𝟙_ (Center C))
    (π' : ∀ q, W' q ⊗ X' q ⟶ 𝟙_ (Center C))
    (hπ : ∀ q, ((g' q).f ⊗ₘ (g q).f) ≫ (π' q).f = (π q).f)
    {a : LinearMap.range (S.projector k X r)} {a' : LinearMap.range (S.projector k X' r)}
    (ha' : a'.1 = S.colourMap k g a.1)
    {b : LinearMap.range (R.projector k (Sum.elim Y W) r)}
    {b' : LinearMap.range (R.projector k (Sum.elim Y' W') r)}
    (hb' : b'.1 = R.colourMap k (sumHom f g') b.1) :
    T.colourMap k f (h.insertPiece k r hU π a b).1 = (h.insertPiece k r hU π' a' b').1 := by
  let Z := unionColours hU.discs X (Sum.elim Y W)
  let Z' := unionColours hU.discs X' (Sum.elim Y' W')
  let gU : ∀ d, Z d ⟶ Z' d := fun d =>
    sumHom g (sumHom f g') ((Equiv.ofBijective _ hU.discs).symm d)
  have hleft : ∀ q, gU (j₁ q) ≫
      eqToHom (congrFun (unionColours_left hU.discs X' (Sum.elim Y' W')) q) =
      eqToHom (congrFun (unionColours_left hU.discs X (Sum.elim Y W)) q) ≫ g q := fun q =>
    hom_comp_eqToHom (sumHom g (sumHom f g')) (symm_apply_left hU.discs q)
  have hright : ∀ c, gU (j₂ c) ≫
      eqToHom (congrFun (unionColours_right hU.discs X' (Sum.elim Y' W')) c) =
      eqToHom (congrFun (unionColours_right hU.discs X (Sum.elim Y W)) c) ≫ sumHom f g' c :=
    fun c => hom_comp_eqToHom (sumHom g (sumHom f g')) (symm_apply_right hU.discs c)
  have hpair : ∀ q, ((gU (j₂ (Sum.inr q))).f ⊗ₘ (gU (j₁ q)).f) ≫
      (unionPairing (Y := Y') hU π' q).f = (unionPairing (Y := Y) hU π q).f := by
    intro q
    suffices key : ∀ {y₁ y₂ y₁' y₂' : Center C} (h₁ : y₁ = X q) (h₂ : y₂ = W q) (h₁' : y₁' = X' q)
        (h₂' : y₂' = W' q) (u₁ : y₁ ⟶ y₁') (u₂ : y₂ ⟶ y₂'),
        u₁ ≫ eqToHom h₁' = eqToHom h₁ ≫ g q → u₂ ≫ eqToHom h₂' = eqToHom h₂ ≫ g' q →
        (u₂.f ⊗ₘ u₁.f) ≫ (castPairing h₁' h₂' (π' q)).f = (castPairing h₁ h₂ (π q)).f from
      key _ _ _ _ _ _ (hleft q) (hright (Sum.inr q))
    intro y₁ y₂ y₁' y₂' h₁ h₂ h₁' h₂' u₁ u₂ e₁ e₂
    subst h₁ h₂ h₁' h₂'
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e₁ e₂
    subst e₁ e₂
    simpa [castPairing] using hπ q
  have ha := colourMap_spaceCast k S (unionColours_left hU.discs X (Sum.elim Y W)).symm
    (unionColours_left hU.discs X' (Sum.elim Y' W')).symm g (fun q => gU (j₁ q)) (fun q => by
      rw [← cancel_epi (eqToHom (congrFun (unionColours_left hU.discs X (Sum.elim Y W)) q)),
        ← Category.assoc, ← hleft q]
      simp) a.1
  have hb := colourMap_spaceCast k R (unionColours_right hU.discs X (Sum.elim Y W)).symm
    (unionColours_right hU.discs X' (Sum.elim Y' W')).symm (sumHom f g') (fun c => gU (j₂ c))
    (fun c => by
      rw [← cancel_epi (eqToHom (congrFun (unionColours_right hU.discs X (Sum.elim Y W)) c)),
        ← Category.assoc, ← hright c]
      simp) b.1
  refine (colourMap_spaceCast k T (unionColours_outer hU X Y W) (unionColours_outer hU X' Y' W')
    (fun c => gU (j₂ (Sum.inl c))) f (fun c => hright (Sum.inl c)) _).trans ?_
  refine congrArg (spaceCast k T _) ((h.union_natural k r hU gU (unionPairing hU π)
    (unionPairing hU π') hpair _ _).trans ?_)
  simp only [IsInsertion.coe_union]
  exact congrArg (ins Z' _) (congrArg (hU.spaceUnion k Z') (congrArg₂ (· ⊗ₜ[k] ·)
    (ha.trans (congrArg (spaceCast k S _) ha'.symm))
    (hb.trans (congrArg (spaceCast k R _) hb'.symm))))

open Classical in
/-- **All paired colours:** the sum over a family that glues circles bijectively is bijective. -/
theorem IsInsertion.bijective_sum_insertPiece {I : Type s} [Finite I] [Fintype (Q → I)]
    (z₁ z₂ : I → Center C) (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C))
    (hglue : ∀ A' B' : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A' B'))
    (Y : ι → Center C) :
    Function.Bijective (DirectSum.toModule k (Q → I) (LinearMap.range (T.projector k Y r)) fun l =>
      TensorProduct.lift (h.insertPiece k r hU (X := fun q => z₁ (l q)) (Y := Y)
        (W := fun q => z₂ (l q)) fun q => π (l q))) := by
  let e := fun l : Q → I => TensorProduct.congr
    (LinearEquiv.ofBijective ((spaceCast k S (unionColours_left hU.discs (fun q => z₁ (l q))
        (Sum.elim Y fun q => z₂ (l q))).symm).restrict
      fun _ hx => (bijOn_spaceCast k r S _).mapsTo hx) (bijective_restrict_spaceCast k r S _))
    (LinearEquiv.ofBijective ((spaceCast k R (unionColours_right hU.discs (fun q => z₁ (l q))
        (Sum.elim Y fun q => z₂ (l q))).symm).restrict
      fun _ hx => (bijOn_spaceCast k r R _).mapsTo hx) (bijective_restrict_spaceCast k r R _))
  have hbig := h.bijective_sum_union k r hU z₁ z₂ π hglue
    (fun l => unionColours hU.discs (fun q => z₁ (l q)) (Sum.elim Y fun q => z₂ (l q))) Y
    (fun l q => congrFun (unionColours_left hU.discs _ _) q)
    (fun l q => congrFun (unionColours_right hU.discs _ _) (Sum.inr q))
    (fun l => unionColours_outer hU _ _ _)
  exact bijective_toModule_comp_equiv hbig e fun l => TensorProduct.ext' fun _ _ => rfl

end TuraevViro.Excision
