/-
The map of a replacement as a sum of trades of the triangles of the replaced part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.FaceSwap

/-!
# The map of a replacement keeps the triangles off the part

The part of the map of a replacement that belongs to one labelled state of the relative complex is
the sum, over the labellings of the union that extend it, of the map that keeps the triangles off
the part and the discs and trades the triangles of the part by the coordinates and the vectors of
the states.

## Main definitions

* `TuraevViro.Excision.IsKeptPart`: the triangles off the part are the same on both surfaces.
* `TuraevViro.Excision.IsReplacement.partSum`: the part of one labelled state.

## Main results

* `TuraevViro.Excision.IsReplacement.partialMap_eq_sum`: the map is the weighted sum of the parts.
* `TuraevViro.Excision.IsReplacement.partSum_eq_sum_faceSwap`: a part as a sum of trades.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open StringNet (boundaryWord discLabelIncl)
open scoped TensorProduct

variable {n₁ n₂ nS nS' nR mW mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'} {KR : PreAbstractSimplicialComplex (Fin nR)}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {M : PreAbstractSimplicialComplex (Fin mM)}
  {W : RelativeComplex S S' LW QW} {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂}
  {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}

/-- Off the replaced part the two surfaces have the same triangles, embedded by `iR` and `iR'`,
with the same orientations. -/
structure IsKeptPart (h : IsReplacement W T T' M e e' q q' g)
    (KR : PreAbstractSimplicialComplex (Fin nR)) (iR : Fin nR → Fin n₁) (iR' : Fin nR → Fin n₂) :
    Prop where
  strictMono_left : StrictMono iR
  strictMono_right : StrictMono iR'
  image_left_mem : ∀ s ∈ KR.faces, s.image iR ∈ K₁.faces
  image_right_mem : ∀ s ∈ KR.faces, s.image iR' ∈ K₂.faces
  comp_eq : ∀ x, q (iR x) = q' (iR' x)
  bijective_left : Function.Bijective (Sum.elim
    (mapTriangle iR strictMono_left image_left_mem : KR.OrdTriangle → K₁.OrdTriangle)
    (mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem))
  bijective_right : Function.Bijective (Sum.elim
    (mapTriangle iR' strictMono_right image_right_mem : KR.OrdTriangle → K₂.OrdTriangle)
    (mapTriangle e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem))
  orientation_eq : ∀ t : KR.OrdTriangle,
    (![iR t.1.1, iR t.1.2.1, iR t.1.2.2] ∈ P₁ ↔ ![iR' t.1.1, iR' t.1.2.1, iR' t.1.2.2] ∈ P₂)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A state of a triangle read at a triangle with the same labels. -/
def stateCast {n m : ℕ} {A : PreAbstractSimplicialComplex (Fin n)}
    {B : PreAbstractSimplicialComplex (Fin m)} {l : A.OrdEdge → SimpleClass C}
    {l' : B.OrdEdge → SimpleClass C} {t : A.OrdTriangle} {t' : B.OrdTriangle}
    (h₀ : l t.edge0 = l' t'.edge0) (h₁ : l t.edge1 = l' t'.edge1) (h₂ : l t.edge2 = l' t'.edge2)
    (i : DiscClosure.State k l t) : DiscClosure.State k l' t' :=
  Fin.cast (by rw [h₀, h₁, h₂]) i

/-- The vectors of a state at triangles with the same labels and orientation. -/
theorem triangleStateVector_congr {n m : ℕ} {ια ιβ : Type}
    {A : PreAbstractSimplicialComplex (Fin n)} {PA : Set (Fin 3 → Fin n)} {vA : ια → Fin n}
    {B : PreAbstractSimplicialComplex (Fin m)} {PB : Set (Fin 3 → Fin m)} {vB : ιβ → Fin m}
    (SA : DiscClosure A PA vA) (SB : DiscClosure B PB vB) {l : A.OrdEdge → SimpleClass C}
    {l' : B.OrdEdge → SimpleClass C} {t : A.OrdTriangle} {t' : B.OrdTriangle}
    (h₀ : l t.edge0 = l' t'.edge0) (h₁ : l t.edge1 = l' t'.edge1) (h₂ : l t.edge2 = l' t'.edge2)
    (hP : ![t.1.1, t.1.2.1, t.1.2.2] ∈ PA ↔ ![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ PB)
    {i : DiscClosure.State k l t} {i' : DiscClosure.State k l' t'} (hi : i.val = i'.val)
    (hw : boundaryWord SA.toMap SA.orientation SA.base.1 (fun e => (l e).out) (Sum.inl t) =
      boundaryWord SB.toMap SB.orientation SB.base.1 (fun e => (l' e).out) (Sum.inl t')) :
    SA.triangleStateVector k l t i ≫ eqToHom hw = SB.triangleStateVector k l' t' i' := by
  unfold DiscClosure.triangleStateVector
  by_cases h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ PA
  · have key : ∀ {a a' b b' c c' : SimpleClass C}, a = a' → b = b' → c = c' →
        ∀ (i : Fin (Module.finrank k ((StateSum.categoryModel k C).H (label k a) (label k b)
          (label k c))))
          (i' : Fin (Module.finrank k ((StateSum.categoryModel k C).H (label k a') (label k b')
          (label k c')))), i.val = i'.val →
        ∀ (e : ((c.out)ᘁ ⊗ (a.out)ᘁ ⊗ b.out ⊗ 𝟙_ C : C) =
          (c'.out)ᘁ ⊗ (a'.out)ᘁ ⊗ b'.out ⊗ 𝟙_ C),
        (StringNet.pivotalCoevaluation c.out ≫ (c.outᘁ : C) ◁ ((λ_ c.out).inv ≫
          StringNet.pivotalCoevaluation a.out ▷ c.out ≫
          (α_ (a.outᘁ : C) a.out c.out).hom ≫ (a.outᘁ : C) ◁ modelDualBasis k _ _ _ i ≫
          (a.outᘁ : C) ◁ (ρ_ b.out).inv)) ≫ eqToHom e =
        StringNet.pivotalCoevaluation c'.out ≫ (c'.outᘁ : C) ◁ ((λ_ c'.out).inv ≫
          StringNet.pivotalCoevaluation a'.out ▷ c'.out ≫
          (α_ (a'.outᘁ : C) a'.out c'.out).hom ≫ (a'.outᘁ : C) ◁ modelDualBasis k _ _ _ i' ≫
          (a'.outᘁ : C) ◁ (ρ_ b'.out).inv) := by
      intro a a' b b' c c' ha hb hc i i' hi e
      subst ha hb hc
      rw [Fin.ext hi, eqToHom_refl, Category.comp_id]
    rw [dif_pos h, dif_pos (hP.1 h), ← key h₀ h₁ h₂ i i' hi (by rw [h₀, h₁, h₂])]
    simp
  · have key : ∀ {a a' b b' c c' : SimpleClass C}, a = a' → b = b' → c = c' →
        ∀ (i : Fin (Module.finrank k ((StateSum.categoryModel k C).H (label k a) (label k b)
          (label k c))))
          (i' : Fin (Module.finrank k ((StateSum.categoryModel k C).H (label k a') (label k b')
          (label k c')))), i.val = i'.val →
        ∀ (e : (a.out ⊗ c.out ⊗ (b.out)ᘁ ⊗ 𝟙_ C : C) =
          a'.out ⊗ c'.out ⊗ (b'.out)ᘁ ⊗ 𝟙_ C),
        (η_ b.out (b.outᘁ) ≫ modelBasis k _ _ _ i ▷ (b.outᘁ : C) ≫
          (α_ a.out c.out (b.outᘁ : C)).hom ≫ a.out ◁ c.out ◁ (ρ_ (b.outᘁ : C)).inv) ≫
            eqToHom e =
        η_ b'.out (b'.outᘁ) ≫ modelBasis k _ _ _ i' ▷ (b'.outᘁ : C) ≫
          (α_ a'.out c'.out (b'.outᘁ : C)).hom ≫ a'.out ◁ c'.out ◁ (ρ_ (b'.outᘁ : C)).inv := by
      intro a a' b b' c c' ha hb hc i i' hi e
      subst ha hb hc
      rw [Fin.ext hi, eqToHom_refl, Category.comp_id]
    rw [dif_neg h, dif_neg (fun h' => h (hP.2 h')), ← key h₀ h₁ h₂ i i' hi (by rw [h₀, h₁, h₂])]
    simp

open Classical in
/-- The coordinate at a state of the vector of a state of an equal labelling. -/
theorem coordinate_stateVector {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {vK : ι → Fin n} (U : DiscClosure K P vK)
    {l l' : K.OrdEdge → SimpleClass C} (hl : l = l') {t : K.OrdTriangle}
    (i : DiscClosure.State k l' t) (j : DiscClosure.State k l t)
    (he : boundaryWord U.toMap U.orientation U.base.1 (fun e => (l e).out) (Sum.inl t) =
      boundaryWord U.toMap U.orientation U.base.1 (fun e => (l' e).out) (Sum.inl t)) :
    (LinearMap.proj i ∘ₗ U.triangleCoordinates k l' t) (U.triangleStateVector k l t j ≫ eqToHom he) =
      if j.val = i.val then 1 else 0 := by
  subst hl
  rw [eqToHom_refl, Category.comp_id, LinearMap.comp_apply, LinearMap.proj_apply,
    U.triangleCoordinates_triangleStateVector (k := k), Pi.single_apply]
  exact if_congr ⟨fun he => (congrArg Fin.val he).symm, fun he => Fin.ext he.symm⟩ rfl rfl

section Coordinates

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {vK : ι → Fin n} (U : DiscClosure K P vK) (Y : ι → Center C)

/-- The vectors of the triangles of a labelled state, with given vectors on the discs. -/
def stateFamily (x : LabelledState k C K) (u : ∀ j, 𝟙_ C ⟶ U.discSides Y x.1 j) :
    ∀ f, 𝟙_ C ⟶ cellWord U.toMap U.orientation U.base (U.colours Y) x.1 f
  | .inl t => U.triangleStateVector k x.1 t (x.2 t)
  | .inr j => u j

open Classical in
/-- The vector at a labelled state with pure vectors on the discs. -/
theorem insertAt_tprod (x : LabelledState k C K)
    (u : ∀ j, 𝟙_ C ⟶ U.discSides Y x.1 j) :
    insertAt k U Y x (PiTensorProduct.tprod k u) =
      discLabelIncl k U.toMap U.orientation U.base (U.colours Y) x.1
        (PiTensorProduct.tprod k (stateFamily k U Y x u)) :=
  (congrArg (discLabelIncl k U.toMap U.orientation U.base (U.colours Y) x.1)
    (PiTensorProduct.tmulEquivDep_apply _ _ _ _)).trans
    (congrArg (fun ψ => discLabelIncl k U.toMap U.orientation U.base (U.colours Y) x.1
      (PiTensorProduct.tprod k ψ)) (funext fun f => by cases f <;> rfl))

open Classical in
/-- Maps out of a state space that agree on the vectors of all labelled states are equal. -/
theorem ext_insertAt {V : Type*} [AddCommGroup V] [Module k V] {F G : U.space k Y →ₗ[k] V}
    (h : ∀ x : LabelledState k C K, F ∘ₗ insertAt k U Y x = G ∘ₗ insertAt k U Y x) : F = G := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C K) := Fintype.ofFinite _
  refine LinearMap.ext fun a => ?_
  have ha : a = ∑ y, insertAt k U Y y (extractAt k U Y y a) :=
    eq_of_extractAt_eq k U Y fun x => by
      rw [map_sum, Finset.sum_eq_single x]
      · exact ((LinearMap.congr_fun (extractAt_comp_insertAt k U Y rfl) _).trans
          (LinearMap.congr_fun (discTransport_refl k _) _)).symm
      · exact fun y _ hy => LinearMap.congr_fun (extractAt_comp_insertAt_of_ne k U Y hy) _
      · exact fun hx => absurd (Finset.mem_univ x) hx
  rw [ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun y _ => LinearMap.congr_fun (h y) _

end Coordinates

namespace IsReplacement

variable (h : IsReplacement W T T' M e e' q q' g) (Y : ι → Center C)

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The discs of the two surfaces have the same words under a labelling of the union. -/
theorem first_second_discSides (ℓ : M.OrdEdge → SimpleClass C) (j : ι) :
    T.discSides Y (ℓ ∘ mapEdge q h.source_pushout.strictMono_inl h.source_pushout.image_inl_mem) j =
      T'.discSides Y
        (ℓ ∘ mapEdge q' h.target_pushout.strictMono_inl h.target_pushout.image_inl_mem) j :=
  discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
    h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y h.disc_sides ℓ j

/-- The part of the map of the replacement at a labelled state of the relative complex. -/
def partSum (x : LabelledState k C LW) : T.space k Y →ₗ[k] T'.space k Y :=
  ∑ᶠ z : {z : LabelledState k C M // h.inner k z = x},
    transfer k T T' h.source_pushout.strictMono_inl h.target_pushout.strictMono_inl
      h.source_pushout.image_inl_mem h.target_pushout.image_inl_mem Y
      (h.first_second_discSides Y) z.1

open Classical in
/-- **The map of a replacement is the weighted sum of its parts.** -/
theorem partialMap_eq_sum [Fintype (LabelledState k C LW)]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    h.partialMap k Y r D =
      ∑ x, W.stateWeight k ⟨r.1, r.2.1⟩ D x • h.partSum k Y x := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C M) := Fintype.ofFinite _
  rw [IsReplacement.partialMap, finsum_eq_sum_of_fintype,
    ← Fintype.sum_fiberwise (fun z => h.inner k z)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [partSum, finsum_eq_sum_of_fintype, Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [z.2]

variable {iR : Fin nR → Fin n₁} {iR' : Fin nR → Fin n₂} (hk : IsKeptPart h KR iR iR')

/-- The kept 2-cells in the first surface. -/
def keptCell : KR.OrdTriangle ⊕ ι → K₁.OrdTriangle ⊕ ι :=
  Sum.map (mapTriangle iR hk.strictMono_left hk.image_left_mem) id

/-- The kept 2-cells in the second surface. -/
def keptCell' : KR.OrdTriangle ⊕ ι → K₂.OrdTriangle ⊕ ι :=
  Sum.map (mapTriangle iR' hk.strictMono_right hk.image_right_mem) id

/-- The 2-cells of the part in the first surface. -/
def partCell (t : KS.OrdTriangle) : K₁.OrdTriangle ⊕ ι :=
  Sum.inl (mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem t)

/-- The 2-cells of the part in the second surface. -/
def partCell' (t : KS'.OrdTriangle) : K₂.OrdTriangle ⊕ ι :=
  Sum.inl (mapTriangle e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem t)

/-- The kept 2-cells and those of the part are all 2-cells of the first surface. -/
theorem bijective_cell : Function.Bijective (Sum.elim (h.keptCell hk) h.partCell) := by
  refine ⟨?_, ?_⟩
  · rintro ((a | a) | a) ((b | b) | b) he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, keptCell, partCell, Sum.map_inl, Sum.map_inr,
        id_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
    · rw [Sum.inl.inj (hk.bijective_left.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) he)]
    · exact absurd (hk.bijective_left.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) he) Sum.inl_ne_inr
    · rw [he]
    · exact absurd (hk.bijective_left.1 (a₁ := Sum.inr a) (a₂ := Sum.inl b) he) Sum.inr_ne_inl
    · rw [Sum.inr.inj (hk.bijective_left.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) he)]
  · rintro (t | j)
    · obtain ⟨(a | a), rfl⟩ := hk.bijective_left.2 t
      exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inr a, rfl⟩]
    · exact ⟨Sum.inl (Sum.inr j), rfl⟩

/-- The kept 2-cells and those of the part are all 2-cells of the second surface. -/
theorem bijective_cell' : Function.Bijective (Sum.elim (h.keptCell' hk) h.partCell') := by
  refine ⟨?_, ?_⟩
  · rintro ((a | a) | a) ((b | b) | b) he <;>
      simp only [Sum.elim_inl, Sum.elim_inr, keptCell', partCell', Sum.map_inl, Sum.map_inr,
        id_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
    · rw [Sum.inl.inj (hk.bijective_right.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) he)]
    · exact absurd (hk.bijective_right.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) he) Sum.inl_ne_inr
    · rw [he]
    · exact absurd (hk.bijective_right.1 (a₁ := Sum.inr a) (a₂ := Sum.inl b) he) Sum.inr_ne_inl
    · rw [Sum.inr.inj (hk.bijective_right.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) he)]
  · rintro (t | j)
    · obtain ⟨(a | a), rfl⟩ := hk.bijective_right.2 t
      exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inr a, rfl⟩]
    · exact ⟨Sum.inl (Sum.inr j), rfl⟩

/-- The labels of a labelling of the union on the first surface. -/
abbrev firstLabels (ℓ : M.OrdEdge → SimpleClass C) : K₁.OrdEdge → SimpleClass C :=
  ℓ ∘ mapEdge q h.source_pushout.strictMono_inl h.source_pushout.image_inl_mem

/-- The labels of a labelling of the union on the second surface. -/
abbrev secondLabels (ℓ : M.OrdEdge → SimpleClass C) : K₂.OrdEdge → SimpleClass C :=
  ℓ ∘ mapEdge q' h.target_pushout.strictMono_inl h.target_pushout.image_inl_mem

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The kept 2-cells have the same words. -/
theorem cellWord_keptCell (ℓ : M.OrdEdge → SimpleClass C) (c : KR.OrdTriangle ⊕ ι) :
    cellWord T.toMap T.orientation T.base (T.colours Y) (h.firstLabels ℓ) (h.keptCell hk c) =
      cellWord T'.toMap T'.orientation T'.base (T'.colours Y) (h.secondLabels ℓ)
        (h.keptCell' hk c) := by
  rcases c with t | j
  · show boundaryWord T.toMap T.orientation T.base.1 (fun s => (h.firstLabels ℓ s).out)
        (Sum.inl _) = boundaryWord T'.toMap T'.orientation T'.base.1
          (fun s => (h.secondLabels ℓ s).out) (Sum.inl _)
    have h₀ : h.firstLabels ℓ (mapTriangle iR hk.strictMono_left hk.image_left_mem t).edge0 =
        h.secondLabels ℓ (mapTriangle iR' hk.strictMono_right hk.image_right_mem t).edge0 :=
      congrArg ℓ (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _)))
    have h₁ : h.firstLabels ℓ (mapTriangle iR hk.strictMono_left hk.image_left_mem t).edge1 =
        h.secondLabels ℓ (mapTriangle iR' hk.strictMono_right hk.image_right_mem t).edge1 :=
      congrArg ℓ (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _)))
    have h₂ : h.firstLabels ℓ (mapTriangle iR hk.strictMono_left hk.image_left_mem t).edge2 =
        h.secondLabels ℓ (mapTriangle iR' hk.strictMono_right hk.image_right_mem t).edge2 :=
      congrArg ℓ (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _)))
    by_cases hp : ![iR t.1.1, iR t.1.2.1, iR t.1.2.2] ∈ P₁
    · rw [T.boundaryWord_of_mem _ _ hp, T'.boundaryWord_of_mem _ _ ((hk.orientation_eq t).1 hp)]
      exact Prod.ext (x := (_, _, _)) (y := (_, _, _)) h₀ (Prod.ext (x := (_, _)) (y := (_, _)) h₁ h₂) |>
        congrArg (fun p : SimpleClass C × SimpleClass C × SimpleClass C =>
          ((p.2.2.out)ᘁ ⊗ (p.1.out)ᘁ ⊗ p.2.1.out ⊗ 𝟙_ C : C))
    · rw [T.boundaryWord_of_notMem _ _ hp,
        T'.boundaryWord_of_notMem _ _ fun hp' => hp ((hk.orientation_eq t).2 hp')]
      exact Prod.ext (x := (_, _, _)) (y := (_, _, _)) h₀ (Prod.ext (x := (_, _)) (y := (_, _)) h₁ h₂) |>
        congrArg (fun p : SimpleClass C × SimpleClass C × SimpleClass C =>
          (p.1.out ⊗ p.2.2.out ⊗ (p.2.1.out)ᘁ ⊗ 𝟙_ C : C))
  · exact discSides_mapEdge_eq T T' h.source_pushout.strictMono_inl
      h.target_pushout.strictMono_inl h.source_pushout.image_inl_mem
      h.target_pushout.image_inl_mem Y h.disc_sides ℓ j

variable (x : LabelledState k C LW)

/-- The state of a triangle of the part in the first surface. -/
def partState {ℓ : M.OrdEdge → SimpleClass C}
    (hℓ : ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s) (t : KS.OrdTriangle) :
    DiscClosure.State k (h.firstLabels ℓ)
      (mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem t) :=
  stateCast k (l := x.1 ∘ W.sourceEdge)
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _).symm
      (h.source_pushout.comp_eq _).symm))))
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _).symm
      (h.source_pushout.comp_eq _).symm))))
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _).symm
      (h.source_pushout.comp_eq _).symm))))
    (W.sourceState k x t)

/-- The state of a triangle of the part in the second surface. -/
def partState' {ℓ : M.OrdEdge → SimpleClass C}
    (hℓ : ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s) (t : KS'.OrdTriangle) :
    DiscClosure.State k (h.secondLabels ℓ)
      (mapTriangle e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem t) :=
  stateCast k (l := x.1 ∘ W.targetEdge)
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.target_pushout.comp_eq _).symm
      (h.target_pushout.comp_eq _).symm))))
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.target_pushout.comp_eq _).symm
      (h.target_pushout.comp_eq _).symm))))
    ((hℓ _).symm.trans (congrArg ℓ (Subtype.ext (Prod.ext (h.target_pushout.comp_eq _).symm
      (h.target_pushout.comp_eq _).symm))))
    (W.targetState k x t)

variable [Fintype KS.OrdTriangle]

/-- The trade at one labelling of the union that extends a labelled state of the relative
complex. -/
def partFaceSwap (ℓ : {ℓ : M.OrdEdge → SimpleClass C //
    ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s}) : T.space k Y →ₗ[k] T'.space k Y :=
  faceSwap k T.toMap T.orientation T.base T'.toMap T'.orientation T'.base
    (h.bijective_cell hk) (h.bijective_cell' hk) (T.colours Y) (T'.colours Y)
    (h.firstLabels ℓ.1) (h.secondLabels ℓ.1) (h.cellWord_keptCell Y hk ℓ.1)
    (fun t => LinearMap.proj (h.partState k x ℓ.2 t) ∘ₗ
      T.triangleCoordinates k (h.firstLabels ℓ.1) _)
    (fun t => T'.triangleStateVector k (h.secondLabels ℓ.1) _ (h.partState' k x ℓ.2 t))

variable (ℓ : {ℓ : M.OrdEdge → SimpleClass C // ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s})

/-- A trade kills the vectors of other labellings. -/
theorem partFaceSwap_insertAt_of_ne {y : LabelledState k C K₁} (hl : y.1 ≠ h.firstLabels ℓ.1)
    (u : ∀ j, 𝟙_ C ⟶ T.discSides Y y.1 j) :
    h.partFaceSwap k Y hk x ℓ (insertAt k T Y y (PiTensorProduct.tprod k u)) = 0 := by
  rw [insertAt_tprod]
  exact faceSwap_tprod_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _

omit [Fintype KS.OrdTriangle] in
open Classical in
/-- The coordinate on a triangle of the part at the vector of a state of the first surface. -/
theorem partPair_stateVector (t : KS.OrdTriangle)
    (j : DiscClosure.State k (h.firstLabels ℓ.1)
      (mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem t)) :
    (LinearMap.proj (h.partState k x ℓ.2 t) ∘ₗ T.triangleCoordinates k (h.firstLabels ℓ.1) _)
        (T.triangleStateVector k (h.firstLabels ℓ.1) _ j) =
      if j.val = (W.sourceState k x t).val then 1 else 0 :=
  (congrArg _ (Category.comp_id _).symm).trans (coordinate_stateVector k T rfl _ j rfl)

/-- A trade kills the vectors of states that differ from that of the part. -/
theorem partFaceSwap_insertAt_eq_zero {y : LabelledState k C K₁}
    (hy : y.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k ≠
      x.restrict W.source W.source_strictMono W.image_source_mem k)
    (u : ∀ j, 𝟙_ C ⟶ T.discSides Y y.1 j) :
    h.partFaceSwap k Y hk x ℓ (insertAt k T Y y (PiTensorProduct.tprod k u)) = 0 := by
  by_cases hl : y.1 = h.firstLabels ℓ.1
  swap
  · exact h.partFaceSwap_insertAt_of_ne k Y hk x ℓ hl u
  obtain ⟨l, σ⟩ := y
  subst hl
  obtain ⟨ψ', hG, hA⟩ := exists_swap_family (h.bijective_cell' hk)
    (N := fun f => (𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours Y)
      (h.firstLabels ℓ.1) f))
    (N' := fun f => (𝟙_ C ⟶ cellWord T'.toMap T'.orientation T'.base (T'.colours Y)
      (h.secondLabels ℓ.1) f))
    (fun c => Linear.rightComp k (𝟙_ C) (eqToHom (h.cellWord_keptCell Y hk ℓ.1 c)))
    (fun t => T'.triangleStateVector k (h.secondLabels ℓ.1) _ (h.partState' k x ℓ.2 t))
    (stateFamily k T Y ⟨_, σ⟩ u)
  obtain ⟨t, ht⟩ : ∃ t : KS.OrdTriangle, (σ (mapTriangle e h.source_pushout.strictMono_left
      h.source_pushout.image_left_mem t)).val ≠ (W.sourceState k x t).val := by
    by_contra! hc
    refine hy (LabelledState.ext' k (funext fun s => ?_) hc)
    exact (congrArg ℓ.1 (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _)
      (h.source_pushout.comp_eq _)))).trans (ℓ.2 _)
  rw [insertAt_tprod, partFaceSwap, faceSwap_tprod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ψ' hG hA,
    Finset.prod_eq_zero (Finset.mem_univ t), zero_smul]
  exact (h.partPair_stateVector k x ℓ t _).trans (if_neg ht)

/-- A trade on the vectors of the restriction of a labelled state of the union. -/
theorem partFaceSwap_insertAt (z : LabelledState k C M) (hz : h.inner k z = x)
    (hzℓ : z.1 = ℓ.1) (u : ∀ j, 𝟙_ C ⟶ T.discSides Y (h.first k z).1 j) :
    h.partFaceSwap k Y hk x ℓ (insertAt k T Y (h.first k z) (PiTensorProduct.tprod k u)) =
      insertAt k T' Y (h.second k z) (PiTensorProduct.tprod k fun j =>
        u j ≫ eqToHom (h.first_second_discSides Y z.1 j)) := by
  obtain ⟨ℓ, hℓ⟩ := ℓ
  subst hzℓ
  rw [insertAt_tprod, insertAt_tprod, partFaceSwap]
  refine (faceSwap_tprod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (stateFamily k T' Y (h.second k z) fun j => u j ≫ eqToHom (h.first_second_discSides Y z.1 j))
    ?_ ?_).trans ?_
  · rintro (t | j)
    · have hv : ((h.first k z).2 (mapTriangle iR hk.strictMono_left hk.image_left_mem t)).val =
          ((h.second k z).2 (mapTriangle iR' hk.strictMono_right hk.image_right_mem t)).val :=
        congrArg (fun s => (z.2 s).val) (Subtype.ext (Prod.ext (hk.comp_eq _)
          (Prod.ext (hk.comp_eq _) (hk.comp_eq _))))
      show stateFamily k T' Y (h.second k z) _
          (Sum.inl (mapTriangle iR' hk.strictMono_right hk.image_right_mem t)) =
        stateFamily k T Y (h.first k z) u
          (Sum.inl (mapTriangle iR hk.strictMono_left hk.image_left_mem t)) ≫ eqToHom _
      exact (triangleStateVector_congr k T T' (l := (h.first k z).1) (l' := (h.second k z).1)
        (t := mapTriangle iR hk.strictMono_left hk.image_left_mem t)
        (t' := mapTriangle iR' hk.strictMono_right hk.image_right_mem t)
        (congrArg z.1 (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _))))
        (congrArg z.1 (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _))))
        (congrArg z.1 (Subtype.ext (Prod.ext (hk.comp_eq _) (hk.comp_eq _))))
        (hk.orientation_eq t) hv (h.cellWord_keptCell Y hk z.1 (Sum.inl t))).symm
    · rfl
  · intro t
    refine congrArg (T'.triangleStateVector k _ _) (Fin.ext ?_)
    refine Eq.trans ?_ (congrArg (fun w : LabelledState k C LW => (w.2 (mapTriangle W.target
      W.target_strictMono W.image_target_mem t)).val) hz)
    exact congrArg (fun s => (z.2 s).val) (Subtype.ext (Prod.ext (h.target_pushout.comp_eq _)
      (Prod.ext (h.target_pushout.comp_eq _) (h.target_pushout.comp_eq _))))
  · rw [Finset.prod_eq_one fun t _ => ?_, one_smul]
    refine (h.partPair_stateVector k x ⟨z.1, hℓ⟩ t _).trans (if_pos ?_)
    refine Eq.trans ?_ (congrArg (fun w : LabelledState k C LW => (w.2 (mapTriangle W.source
      W.source_strictMono W.image_source_mem t)).val) hz)
    exact congrArg (fun s => (z.2 s).val) (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _)
      (Prod.ext (h.source_pushout.comp_eq _) (h.source_pushout.comp_eq _))))

open Classical in
omit ℓ in
/-- **A part of the map of a replacement trades the triangles of the part and keeps the others
and the discs.** -/
theorem partSum_eq_sum_faceSwap
    [Fintype {ℓ : M.OrdEdge → SimpleClass C // ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s}] :
    h.partSum k Y x = ∑ ℓ, h.partFaceSwap k Y hk x ℓ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  have : Finite M.OrdTriangle := Subtype.finite
  let _ : Fintype {z : LabelledState k C M // h.inner k z = x} := Fintype.ofFinite _
  refine ext_insertAt k T Y fun y => ?_
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, partSum,
    finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  by_cases hy : y.restrict e h.source_pushout.strictMono_left h.source_pushout.image_left_mem k =
      x.restrict W.source W.source_strictMono W.image_source_mem k
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · exact fun ℓ _ => h.partFaceSwap_insertAt_eq_zero k Y hk x ℓ hy u
    · rintro ⟨z, hz⟩ -
      refine LinearMap.congr_fun (transfer_comp_insertAt_of_ne k T T' _ _ _ _ Y
        (h.first_second_discSides Y) z (fun he => hy ?_)) _
      rw [he, h.source_pushout.restrict_restrict_eq z]
      exact congrArg (fun w : LabelledState k C LW =>
        w.restrict W.source W.source_strictMono W.image_source_mem k) hz
  obtain ⟨z, hz, hz'⟩ := h.source_pushout.exists_restrict_eq y x hy
  have hzx : ∀ s, z.1 (h.source_pushout.inrEdge s) = x.1 s := fun s =>
    congrArg (fun w : LabelledState k C LW => w.1 s) hz'
  rw [Finset.sum_eq_single ⟨z, hz'⟩ ?_ (fun hn => absurd (Finset.mem_univ _) hn),
    Finset.sum_eq_single ⟨z.1, hzx⟩ ?_ (fun hn => absurd (Finset.mem_univ _) hn)]
  · refine (LinearMap.congr_fun (transfer_comp_insertAt k T T' _ _ _ _ Y
      (h.first_second_discSides Y) z hz.symm) _).trans ?_
    subst hz
    refine Eq.trans ?_ (h.partFaceSwap_insertAt k Y hk x ⟨z.1, hzx⟩ z hz' rfl u).symm
    rw [LinearMap.comp_apply, discTransport, PiTensorProduct.map_tprod]
    rfl
  · rintro ⟨ℓ, hℓ⟩ - hne
    refine h.partFaceSwap_insertAt_of_ne k Y hk x ⟨ℓ, hℓ⟩ (fun hl => hne ?_) u
    refine Subtype.ext (funext fun s => ?_)
    rcases h.source_pushout.mem_range_edge s with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (congrFun hl a).symm.trans (congrArg (fun w : LabelledState k C K₁ => w.1 a) hz).symm
    · exact (hℓ a).trans (hzx a).symm
  · rintro ⟨z₁, hz₁⟩ - hne
    refine LinearMap.congr_fun (transfer_comp_insertAt_of_ne k T T' _ _ _ _ Y
      (h.first_second_discSides Y) z₁
      (fun he => hne (Subtype.ext (h.source_pushout.restrict_ext (he.symm.trans hz.symm)
        (hz₁.trans hz'.symm))))) _

end IsReplacement

end TuraevViro.Excision
