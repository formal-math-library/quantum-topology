/-
A triangulated surface with an annular band between two former boundary circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.PartSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapTube

/-!
# A band between two discs of a triangulated surface

A surface closed by discs `T` is `U` with a band between the circles of the discs `a` and `b`
when a plan merges the band into the tube between the two discs, with every other 2-cell and the
orientations kept.  Two such gluings correspond along a replacement when the band is kept and the
2-cells of the replaced part lie in the old surfaces.

## Main definitions

* `TuraevViro.Excision.IsBandGluing`: one banded surface.
* `TuraevViro.Excision.IsBandSquare`: corresponding banded surfaces of two replacements.

## Main results

* `TuraevViro.Excision.coordinate_congr`: coordinates at triangles with the same labels agree.
* `TuraevViro.Excision.IsBandGluing.colours_keep`: the colours of the 2-cells kept.
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open StringNet (boundaryWord)
open ShortProofs.TuraevViroExtended

section Gluing

variable {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}

/-- The surface `T` is `U` with a band of the triangles `cell` between the circles of the discs
`a` and `b`: the plan merges the band into the tube between the two discs. -/
structure IsBandGluing (Pl : MergePlan word L) (U : DiscClosure K₀ P₀ v₀) (T : DiscClosure K P v)
    (a b : ι₀) (j : ι → ι₀) (emb : α → K.Dart) (cell : J → K.OrdTriangle)
    (ιD : K₀.Dart ⊕ Bool → K.Dart)
    (keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι)
    (em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge) : Prop where
  ne : (Sum.inr a : K₀.OrdTriangle ⊕ ι₀) ≠ Sum.inr b
  isBand : Pl.IsBand T.toMap T.base.1 emb fun x => Sum.inl (cell x)
  isMerged : Pl.IsMerged T.toMap T.base.1 emb (fun x => Sum.inl (cell x))
    (tubeMap U.toMap U.base ne) (tubeBase U.toMap U.base ne).1 ιD ⟨Sum.inr a, ne⟩ keep em
  orientation_eq : ∀ x, (tubeOrientation U.base U.orientation ne).1 x = T.orientation.1 (ιD x)
  keep_triangle : ∀ t, ∃ t', keep ⟨Sum.inl t, Sum.inl_ne_inr⟩ = Sum.inl t'
  disc_ne : ∀ c, j c ≠ a ∧ j c ≠ b
  keep_disc : ∀ c, keep ⟨Sum.inr (j c), fun he => (disc_ne c).2 (Sum.inr_injective he)⟩ = Sum.inr c
  disc_cases : ∀ d, d = a ∨ d = b ∨ ∃ c, j c = d

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Pl : MergePlan word L}
  {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀} {j : ι → ι₀} {emb : α → K.Dart}
  {cell : J → K.OrdTriangle} {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}

/-- A 2-cell kept has the colour it had. -/
theorem IsBandGluing.colours_keep (hT : IsBandGluing Pl U T a b j emb cell ιD keep em)
    (Y₀ : ι₀ → Center C) (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b})
    (hf : f ≠ ⟨Sum.inr a, hT.ne⟩) :
    tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀) f = T.colours (Y₀ ∘ j) (keep f) := by
  classical
  have hfa : f.1 ≠ Sum.inr a := fun he => hf (Subtype.ext he)
  rw [tubeColours, if_neg hfa]
  obtain ⟨f | d, hd⟩ := f
  · obtain ⟨t', ht'⟩ := hT.keep_triangle f
    rw [ht']
    rfl
  · rcases hT.disc_cases d with rfl | rfl | ⟨c, rfl⟩
    · exact absurd rfl hfa
    · exact absurd rfl hd
    · rw [hT.keep_disc c]
      rfl

end Gluing

section Square

variable {n₀ n₀' n n' nS nS' nR₀ nR mW mM₀ mM : ℕ} {ι₀ ι ι' α J : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₀' : PreAbstractSimplicialComplex (Fin n₀')} {P₀' : Set (Fin 3 → Fin n₀')}
  {v₀' : ι₀ → Fin n₀'}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'} {KR₀ : PreAbstractSimplicialComplex (Fin nR₀)}
  {KR : PreAbstractSimplicialComplex (Fin nR)}
  {U : DiscClosure K₀ P₀ v₀} {U' : DiscClosure K₀' P₀' v₀'}
  {T : DiscClosure K P v} {T' : DiscClosure K' P' v'}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex S S' LW QW}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {e₀ : Fin nS → Fin n₀} {e₀' : Fin nS' → Fin n₀'} {q₀ : Fin n₀ → Fin mM₀}
  {q₀' : Fin n₀' → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {iR₀ : Fin nR₀ → Fin n₀} {iR₀' : Fin nR₀ → Fin n₀'}
  {iR : Fin nR → Fin n} {iR' : Fin nR → Fin n'} {word : J → List α} {L : List α}

/-- Two replacements of the same relative complex correspond along bands with the same plan: the
band is kept by the second, the 2-cells kept by the first are kept by the second, and `pE` takes
the edges of the first complex to those of the second. -/
structure IsBandSquare (h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀)
    (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀') (h : IsReplacement W T T' M e e' q q' g)
    (hk : IsKeptPart h KR iR iR') (Pl : MergePlan word L) (a b : ι₀) (j : ι → ι₀)
    (emb : α → K.Dart) (emb' : α → K'.Dart) (cellR : J → KR.OrdTriangle)
    (ιD : K₀.Dart ⊕ Bool → K.Dart) (ιD' : K₀'.Dart ⊕ Bool → K'.Dart)
    (keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι)
    (keep' : {f : K₀'.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι)
    (em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge) (em' : K₀'.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge)
    (pE : M₀.OrdEdge → M.OrdEdge) : Prop where
  left : IsBandGluing Pl U T a b j emb
    (fun x => mapTriangle iR hk.strictMono_left hk.image_left_mem (cellR x)) ιD keep em
  right : IsBandGluing Pl U' T' a b j emb'
    (fun x => mapTriangle iR' hk.strictMono_right hk.image_right_mem (cellR x)) ιD' keep' em'
  injective : Function.Injective pE
  edge_inner : ∀ s, pE (h₀.source_pushout.inrEdge s) = h.source_pushout.inrEdge s
  edge_left : ∀ s, h.source_pushout.inlEdge (em (Sum.inl s)) = pE (h₀.source_pushout.inlEdge s)
  edge_right : ∀ s,
    h.target_pushout.inlEdge (em' (Sum.inl s)) = pE (h₀.target_pushout.inlEdge s)
  edge_cut : h.source_pushout.inlEdge (em (Sum.inr PUnit.unit)) =
    h.target_pushout.inlEdge (em' (Sum.inr PUnit.unit))
  edge_band : ∀ x, h.source_pushout.inlEdge (T.toMap.edge (emb x)) =
    h.target_pushout.inlEdge (T'.toMap.edge (emb' x))
  mem_range_edge : ∀ s, s ∈ Set.range pE ∨ s ∈ Set.range h.source_pushout.inlEdge
  orientation_band : ∀ x, T.orientation.1 (emb x) = T'.orientation.1 (emb' x)
  keep_kept : ∀ t, ∃ t₁,
    keep ⟨Sum.inl (mapTriangle iR₀ hk₀.strictMono_left hk₀.image_left_mem t), Sum.inl_ne_inr⟩ =
        Sum.inl (mapTriangle iR hk.strictMono_left hk.image_left_mem t₁) ∧
      keep' ⟨Sum.inl (mapTriangle iR₀' hk₀.strictMono_right hk₀.image_right_mem t),
          Sum.inl_ne_inr⟩ =
        Sum.inl (mapTriangle iR' hk.strictMono_right hk.image_right_mem t₁)
  keep_part : ∀ t, keep ⟨Sum.inl (mapTriangle e₀ h₀.source_pushout.strictMono_left
      h₀.source_pushout.image_left_mem t), Sum.inl_ne_inr⟩ =
    Sum.inl (mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem t)
  keep_part' : ∀ t, keep' ⟨Sum.inl (mapTriangle e₀' h₀.target_pushout.strictMono_left
      h₀.target_pushout.image_left_mem t), Sum.inl_ne_inr⟩ =
    Sum.inl (mapTriangle e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem t)
  orientation_part : ∀ t : KS.OrdTriangle,
    ![e t.1.1, e t.1.2.1, e t.1.2.2] ∈ P ↔ ![e₀ t.1.1, e₀ t.1.2.1, e₀ t.1.2.2] ∈ P₀
  orientation_part' : ∀ t : KS'.OrdTriangle,
    ![e' t.1.1, e' t.1.2.1, e' t.1.2.2] ∈ P' ↔ ![e₀' t.1.1, e₀' t.1.2.1, e₀' t.1.2.2] ∈ P₀'

end Square

section Coordinates

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n m : ℕ} {ια ιβ : Type}
  {A : PreAbstractSimplicialComplex (Fin n)} {PA : Set (Fin 3 → Fin n)} {vA : ια → Fin n}
  {B : PreAbstractSimplicialComplex (Fin m)} {PB : Set (Fin 3 → Fin m)} {vB : ιβ → Fin m}

/-- The coordinates at triangles with the same labels and orientation agree. -/
theorem coordinate_congr (SA : DiscClosure A PA vA) (SB : DiscClosure B PB vB)
    {l : A.OrdEdge → SimpleClass C} {l' : B.OrdEdge → SimpleClass C} {t : A.OrdTriangle}
    {t' : B.OrdTriangle} (h₀ : l t.edge0 = l' t'.edge0) (h₁ : l t.edge1 = l' t'.edge1)
    (h₂ : l t.edge2 = l' t'.edge2)
    (hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ PA ↔ ![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ PB)
    {i : DiscClosure.State k l t} {i' : DiscClosure.State k l' t'} (hi : i.val = i'.val)
    (hw : boundaryWord SA.toMap SA.orientation SA.base.1 (fun e => (l e).out) (Sum.inl t) =
      boundaryWord SB.toMap SB.orientation SB.base.1 (fun e => (l' e).out) (Sum.inl t'))
    (χ : 𝟙_ C ⟶ boundaryWord SA.toMap SA.orientation SA.base.1 (fun e => (l e).out) (Sum.inl t)) :
    (LinearMap.proj i' ∘ₗ SB.triangleCoordinates k l' t') (χ ≫ eqToHom hw) =
      (LinearMap.proj i ∘ₗ SA.triangleCoordinates k l t) χ := by
  classical
  obtain ⟨c, rfl⟩ := (SA.bijective_linearCombination_triangleStateVector k l t).2 χ
  simp only [Fintype.linearCombination_apply, Preadditive.sum_comp, Linear.smul_comp, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun s _ => congrArg (c s • ·) ?_
  rw [triangleStateVector_congr k SA SB h₀ h₁ h₂ hP
    (i' := Fin.cast (by rw [h₀, h₁, h₂]) s) (Fin.val_cast _ _).symm hw]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply,
    DiscClosure.triangleCoordinates_triangleStateVector, Pi.single_apply]
  exact if_congr ⟨fun he => Fin.ext (hi.trans ((congrArg Fin.val he).trans (Fin.val_cast _ _))),
    fun he => Fin.ext (hi.symm.trans ((congrArg Fin.val he).trans (Fin.val_cast _ _).symm))⟩ rfl rfl

end Coordinates

end TuraevViro.Excision
