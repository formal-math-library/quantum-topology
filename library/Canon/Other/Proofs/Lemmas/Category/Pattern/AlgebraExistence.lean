import Canon.Other.Proofs.Lemmas.Category.Pattern.CrossingProduct
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots

/-!
# Existence of the algebra of a gluing pattern

The crossings that a pattern prescribes for the coend algebra are, on components, the maps by which
pairs placed at the ends of two handles pass each other in the slot product of all places. So they
are compatible with the product of the coend algebra and satisfy the braid relation, and the
crossing product of the copies is the algebra of the pattern.

## Main statements

* `Canon.exists_isPatternAlgebra`: the algebra of every pattern exists.
-/

open CategoryTheory MonoidalCategory
open Canon.SlotTensor
open scoped MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ} {P : GluingPattern n}

namespace GluingPattern

/-- `X` acts on components as the passing of the pairs placed at the two handles. -/
def ActsBySwaps (P : GluingPattern n) (F : CoendAlgebra C) (i j : Fin n)
    (X : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) : Prop :=
  ∀ (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'],
    ∃ K, Swaps (P.handleMap j W' W) (P.handleMap i V' V) K ∧
      (F.ιPair W W' ⊗ₘ F.ιPair V V') ≫ X = K ≫ (F.ιPair V V' ⊗ₘ F.ιPair W W')

/-- The crossing of two handles exists and acts by their passing. -/
theorem exists_crossing (P : GluingPattern n) (F : CoendAlgebra C) {i j : Fin n} (h : i ≠ j) :
    ∃ X, P.IsCrossing F i j X ∧ P.ActsBySwaps F i j X := by
  obtain ⟨L, hL⟩ := exists_isLinkedCrossing F
  obtain ⟨N, hN⟩ := exists_isNestedCrossing F
  rcases P.isLinked_or_isNested_or_isUnlinked h with hp | hp | hp | hp | hp | hp
  · exact ⟨L.hom, Or.inl ⟨hp, L, hL, rfl⟩, fun V V' W W' _ _ =>
      ⟨_, P.swaps_linked hp V' V W' W, @hL V W ⟨V'⟩ ⟨W'⟩⟩⟩
  · refine ⟨L.inv, Or.inr <| Or.inl ⟨hp, L, hL, rfl⟩, fun V V' W W' _ _ => ⟨_,
      (P.swaps_linked hp W' W V' V).symm (fun q => P.handleSlots_braiding h V' V W' W q), ?_⟩⟩
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg _ (@hL W V ⟨W'⟩ ⟨V'⟩)).trans (Iso.inv_hom_id_assoc _ _)).symm
  · exact ⟨N.hom, Or.inr <| Or.inr <| Or.inl ⟨hp, N, hN, rfl⟩, fun V V' W W' _ _ =>
      ⟨_, P.swaps_nested hp V' V W' W, @hN V W ⟨V'⟩ ⟨W'⟩⟩⟩
  · refine ⟨N.inv, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hp, N, hN, rfl⟩,
      fun V V' W W' _ _ => ⟨_,
        (P.swaps_nested hp W' W V' V).symm (fun q => P.handleSlots_braiding h V' V W' W q), ?_⟩⟩
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg _ (@hN W V ⟨W'⟩ ⟨V'⟩)).trans (Iso.inv_hom_id_assoc _ _)).symm
  · exact ⟨(β_ F.pt F.pt).hom, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hp, rfl⟩,
      fun V V' W W' _ _ => ⟨_, P.swaps_unlinked hp V' V W' W,
        BraidedCategory.braiding_naturality _ _⟩⟩
  · exact ⟨(β_ F.pt F.pt).inv, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hp, rfl⟩,
      fun V V' W W' _ _ => ⟨_, (P.swaps_unlinked hp W' W V' V).symm
        (fun q => P.handleSlots_braiding h V' V W' W q),
        BraidedCategory.braiding_inv_naturality _ _⟩⟩

end GluingPattern

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The product of two components at chosen duals. -/
theorem CoendAlgebra.ιPair_mul (V V' W W' : C) [ExactPairing V V'] [ExactPairing W W'] :
    (F.ιPair V V' ⊗ₘ F.ιPair W W') ≫ F.monObj.mul = CoendCowedge.crossing V' V W' W ≫
      @CoendCowedge.ιPair C _ _ F.toCoendCowedge (V ⊗ W) (W' ⊗ V') ExactPairing.tensor :=
  @CoendAlgebra.mul_ι C _ _ _ F V W ⟨V'⟩ ⟨W'⟩

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The unit is the component of the unit object with itself as dual. -/
theorem CoendAlgebra.one_eq_ιPair :
    F.monObj.one = (λ_ (𝟙_ C)).inv ≫ F.ιPair (𝟙_ C) (𝟙_ C) :=
  F.one_ι

namespace GluingPattern.ActsBySwaps

variable {i j : Fin n} {c : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt}

/-- A map acting by the passing of two handles is compatible with the algebra. -/
theorem isMonCrossing (hc : P.ActsBySwaps F i j c) (h : i ≠ j) : IsMonCrossing F.toMon c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine F.isUniversal.whiskerLeft_hom_ext _ fun V _ => ?_
    obtain ⟨K, hK, e⟩ := hc V (Vᘁ : C) (𝟙_ C) (𝟙_ C)
    obtain ⟨v, hv⟩ := P.exists_handleMap_unit (C := C) j
    obtain rfl : K = (β_ _ _).hom := hK.unique (hv ▸ (commutes_units v _).comp_left _)
    show _ ◁ F.ιPair V (Vᘁ : C) ≫ F.monObj.one ▷ _ ≫ c =
      _ ◁ F.ιPair V (Vᘁ : C) ≫ _ ≫ _ ≫ _ ◁ F.monObj.one
    rw [CoendAlgebra.one_eq_ιPair, whisker_exchange_assoc, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc, e, BraidedCategory.braiding_naturality_left_assoc,
      braiding_tensorUnit_left, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
      Category.assoc]
    simp only [tensorHom_def, whiskerLeft_comp]
    monoidal
  · refine F.isUniversal.whiskerRight_hom_ext _ fun W _ => ?_
    obtain ⟨K, hK, e⟩ := hc (𝟙_ C) (𝟙_ C) W (Wᘁ : C)
    obtain ⟨v, hv⟩ := P.exists_handleMap_unit (C := C) i
    obtain rfl : K = (β_ _ _).inv := hK.unique (Swaps.symm (c := β_ _ _)
      (hv ▸ (commutes_units v _).comp_left _) fun q => P.handleSlots_braiding h _ _ _ _ q)
    show F.ιPair W (Wᘁ : C) ▷ _ ≫ _ ◁ F.monObj.one ≫ c =
      F.ιPair W (Wᘁ : C) ▷ _ ≫ _ ≫ _ ≫ F.monObj.one ▷ _
    rw [CoendAlgebra.one_eq_ιPair, ← whisker_exchange_assoc, whiskerLeft_comp_assoc,
      ← tensorHom_def'_assoc, e, BraidedCategory.braiding_inv_naturality_right_assoc,
      braiding_inv_tensorUnit_left, rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc,
      Category.assoc]
    simp [tensorHom_def']
  · refine F.isUniversal.tensor₃_hom_ext F.tensor_hom_ext _ _ fun U V W hU hV hW => ?_
    let _ : ExactPairing (U ⊗ V) ((Vᘁ : C) ⊗ (Uᘁ : C)) := ExactPairing.tensor
    obtain ⟨K₁, hK₁, e₁⟩ := hc W (Wᘁ : C) U (Uᘁ : C)
    obtain ⟨K₂, hK₂, e₂⟩ := hc W (Wᘁ : C) V (Vᘁ : C)
    obtain ⟨K, hK, e⟩ := hc W (Wᘁ : C) (U ⊗ V) ((Vᘁ : C) ⊗ (Uᘁ : C))
    obtain ⟨ψ, hψ⟩ := P.exists_handleMap_mul j (Uᘁ : C) U (Vᘁ : C) V
    have hm : IsIso (mul (P.handleMap j (Uᘁ : C) U) (P.handleMap j (Vᘁ : C) V)) := isIso_mul
    have key := (Swaps.mul_left hK₁ hK₂).comp_left hψ hK
    show ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫ _ ≫ c =
      ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫ _
    rw [tensorHom_comp_whiskerRight_assoc, CoendAlgebra.ιPair_mul,
      ← whiskerRight_comp_tensorHom_assoc, e, reassoc_of% key, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, e₂, ← whiskerLeft_comp_tensorHom_assoc,
      associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, e₁,
      ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft, CoendAlgebra.ιPair_mul, ← whiskerLeft_comp_tensorHom]
  · rw [← cancel_epi (α_ F.pt F.pt F.pt).hom]
    refine F.isUniversal.tensor₃_hom_ext F.tensor_hom_ext _ _ fun U V W hU hV hW => ?_
    let _ : ExactPairing (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) := ExactPairing.tensor
    obtain ⟨K₁, hK₁, e₁⟩ := hc V (Vᘁ : C) U (Uᘁ : C)
    obtain ⟨K₂, hK₂, e₂⟩ := hc W (Wᘁ : C) U (Uᘁ : C)
    obtain ⟨K, hK, e⟩ := hc (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) U (Uᘁ : C)
    obtain ⟨ψ, hψ⟩ := P.exists_handleMap_mul i (Vᘁ : C) V (Wᘁ : C) W
    have hm : IsIso (mul (P.handleMap i (Vᘁ : C) V) (P.handleMap i (Wᘁ : C) W)) := isIso_mul
    have key := (Swaps.mul_right hK₁ hK₂).comp_right hψ hK
    show ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫
        (α_ _ _ _).hom ≫ _ ≫ c =
      ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫ (α_ _ _ _).hom ≫ _
    rw [associator_naturality_assoc, associator_naturality_assoc]
    congr 1
    rw [tensorHom_comp_whiskerLeft_assoc, CoendAlgebra.ιPair_mul,
      ← whiskerLeft_comp_tensorHom_assoc, e, reassoc_of% key, associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight_assoc, e₁, ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, e₂,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight, CoendAlgebra.ιPair_mul, ← whiskerRight_comp_tensorHom]

/-- Maps acting by passings of three handles satisfy the braid relation. -/
theorem braid {l : Fin n} {cjl cil cij : F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt}
    (hjl : P.ActsBySwaps F j l cjl) (hil : P.ActsBySwaps F i l cil)
    (hij : P.ActsBySwaps F i j cij) :
    cjl ▷ F.pt ≫ (α_ _ _ _).hom ≫ F.pt ◁ cil ≫ (α_ _ _ _).inv ≫ cij ▷ F.pt ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ F.pt ◁ cij ≫ (α_ _ _ _).inv ≫ cil ▷ F.pt ≫ (α_ _ _ _).hom ≫
        F.pt ◁ cjl := by
  refine F.isUniversal.tensor₃_hom_ext F.tensor_hom_ext _ _ fun U V W hU hV hW => ?_
  obtain ⟨K₁, hK₁, e₁⟩ := hjl V (Vᘁ : C) U (Uᘁ : C)
  obtain ⟨K₂, hK₂, e₂⟩ := hil W (Wᘁ : C) U (Uᘁ : C)
  obtain ⟨K₃, hK₃, e₃⟩ := hij W (Wᘁ : C) V (Vᘁ : C)
  show ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫ _ =
    ((F.ιPair U (Uᘁ : C) ⊗ₘ F.ιPair V (Vᘁ : C)) ⊗ₘ F.ιPair W (Wᘁ : C)) ≫ _
  rw [tensorHom_comp_whiskerRight_assoc, e₁, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, e₂,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, e₃, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality]
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, e₃,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, e₂, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft, e₁, ← whiskerLeft_comp_tensorHom]
  simp only [reassoc_of% (hK₁.braid hK₂ hK₃)]

end GluingPattern.ActsBySwaps

/-- The algebra of every gluing pattern exists. -/
theorem exists_isPatternAlgebra (P : GluingPattern n) (F : CoendAlgebra C) :
    ∃ (a : Mon C) (e : Fin n → (F.toMon ⟶ a)), IsPatternAlgebra P F a e := by
  choose X hX using fun (i j : Fin n) (h : i ≠ j) => P.exists_crossing F h
  let c : Fin n → Fin n → (F.pt ⊗ F.pt ⟶ F.pt ⊗ F.pt) :=
    fun i j => if h : i = j then 𝟙 _ else X i j h
  have hc {i j : Fin n} (h : i < j) : P.IsCrossing F i j (c i j) ∧ P.ActsBySwaps F i j (c i j) := by
    simp only [c, dif_neg h.ne]
    exact hX i j h.ne
  obtain ⟨a, e, ha, he⟩ := CrossingProduct.exists_algebra (F := F.toMon) (c := c)
    ⟨fun i j h => (hc h).2.isMonCrossing h.ne,
      fun i j l h h' => GluingPattern.ActsBySwaps.braid (hc h').2 (hc (h.trans h')).2 (hc h).2⟩
  exact ⟨a, e, ha, fun i j h => ⟨_, (hc h).1, he i j h⟩⟩

end Canon

end
