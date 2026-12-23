import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeToEnd
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.FurtherFactor.Block
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# The exchange with a pair as a square on the associators

The exchange with a pair is read as a square from the exchange with its product to the two
exchanges, along the associators of the pair. Pushing the exchanged factor to the right end turns
it into the braiding at the associator and the pentagonator.

## Main definitions

* `swapPairForward`: the square.

## Main results

* `isCompatible_swapPairForward_hex`: the square pushed to the right end.
* `isNatural_swapPairForward_further`: the square past two further factors.
* `isNatural_swapPairForward_last`: the square is natural in the last factor.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The exchanges with two factors and with their product, along the bracketings of the pair. -/
abbrev swapPairForward (x a b z : M) :
    BicatSquare (swapHead x (tensorObj a b) z) (swapPair x a b z)
      (tensorHom (𝟙 x) (associator a b z).hom) (associator a b (tensorObj x z)).hom :=
  whiskerLeftIso _ (blockExchange x a b z) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm _ ≪≫
    λ_ _

/-- A cell replacing a composite behind an inverse, carried forward along the inverse. -/
theorem forward_pasting {B : Type u} [Bicategory.{w, v} B] {n₀ n₁ m q m' q' r r' : B}
    {F : n₀ ⟶ n₁} {K : n₁ ⟶ n₀} {V : n₁ ⟶ m} {S : n₀ ⟶ q} {A : q ⟶ m} {X : m ⟶ m'}
    {C : q ⟶ q'} {A' : q' ⟶ m'} {U₀ : n₀ ⟶ r} {R : r ⟶ q'} {U : n₁ ⟶ r'} {G : r ⟶ r'}
    {T : r' ⟶ m'} (W : WeakInverse F K) (hz : IsZigzag W.unit.symm W.counit)
    (c : V ≅ K ≫ S ≫ A) (N : C ≫ A' ≅ A ≫ X) (H : S ≫ C ≅ U₀ ≫ R) (β : F ≫ U ≅ U₀ ≫ G)
    (P : G ≫ T ≅ R ≫ A') :
    F ◁ (c.hom ▷ X ≫ (Iso.refl ((K ≫ S ≫ A) ≫ X) ≪⊗≫ whiskerLeftIso (K ≫ S) N.symm ≪⊗≫
          whiskerLeftIso K (whiskerRightIso H A') ≪⊗≫ whiskerLeftIso (K ≫ U₀) P.symm ≪⊗≫
          whiskerLeftIso K (whiskerRightIso β.symm T) ≪⊗≫ whiskerRightIso W.counit (U ≫ T) ≪⊗≫
          Iso.refl (U ≫ T)).hom) ≫
        (BicatSquare.paste (u := U₀) (v := U) (f := F) (g := G) (u' := R) (v' := T) (h := A')
          β P).hom =
      (BicatSquare.paste (u := S) (v := V) (f := F) (g := A) (u' := C) (v' := X) (h := A')
        (whiskerLeftIso F c ≪≫ (α_ F K (S ≫ A)).symm ≪≫ whiskerRightIso W.unit.symm _ ≪≫ λ_ _)
        N.symm).hom ≫ H.hom ▷ A' := by
  obtain ⟨η, ε⟩ := W
  simp only [IsZigzag, Iso.symm_hom] at hz
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  have hz' : F ◁ ε.hom ≫ (ρ_ F).hom = (α_ F K F).inv ≫ η.inv ▷ F ≫ (λ_ F).hom := by
    rw [hz, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ F ◁ c.hom ▷ X ⊗≫
          (F ≫ K) ◁ (𝟙 (S ≫ A ≫ X) ⊗≫ S ◁ N.inv ⊗≫ H.hom ▷ A' ⊗≫ U₀ ◁ P.inv ⊗≫
            β.inv ▷ T ⊗≫ 𝟙 (F ≫ U ≫ T)) ⊗≫
          (F ◁ ε.hom ≫ (ρ_ F).hom) ▷ (U ≫ T) ⊗≫ β.hom ▷ T ⊗≫ U₀ ◁ P.hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ F ◁ c.hom ▷ X ⊗≫
          ((F ≫ K) ◁ (𝟙 (S ≫ A ≫ X) ⊗≫ S ◁ N.inv ⊗≫ H.hom ▷ A' ⊗≫ U₀ ◁ P.inv ⊗≫
            β.inv ▷ T ⊗≫ 𝟙 (F ≫ U ≫ T)) ≫ η.inv ▷ (F ≫ U ≫ T)) ⊗≫
          β.hom ▷ T ⊗≫ U₀ ◁ P.hom ⊗≫ 𝟙 _ := by
      rw [hz']; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ c.hom ▷ X ⊗≫ η.inv ▷ (S ≫ A ≫ X) ⊗≫ S ◁ N.inv ⊗≫ H.hom ▷ A' ⊗≫
          U₀ ◁ P.inv ⊗≫ (β.inv ≫ β.hom) ▷ T ⊗≫ U₀ ◁ P.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ c.hom ▷ X ⊗≫ η.inv ▷ (S ≫ A ≫ X) ⊗≫ S ◁ N.inv ⊗≫ H.hom ▷ A' ⊗≫
          U₀ ◁ (P.inv ≫ P.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The exchange with a pair, pushed to the right end, is the braiding at the associator followed
by the pentagonator. -/
theorem isCompatible_swapPairForward_hex (x a b z : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapPairForward x a b z)
        (Iso.symm (associatorNatThird a b (braiding x z)) :
          BicatSquare (tensorHom (𝟙 (tensorObj a b)) (braiding x z))
            (tensorHom (𝟙 a) (tensorHom (𝟙 b) (braiding x z))) _ _))
      (BicatSquare.paste (braidingNat (𝟙 x) (associator a b z).hom)
        (pentagonator a b z x : BicatSquare (associator (tensorObj a b) z x).hom
          (chartTriple a b z x) _ _))
      (hexagonExchange x (tensorObj a b) z) (twiceExchangeHex x a b z) := by
  have h := blockExchange_hex x a b z
  have hz : IsZigzag (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).counit := by
    simpa [IsZigzag] using isZigzag_tensorLeft x (associator a b z)
  simp only [BicatSquare.IsCompatible]
  rw [← h]
  rw [blockExchangeHex]
  unfold swapPairForward
  refine Eq.trans ?_ (forward_pasting
    (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))) hz
    (blockExchange x a b z) (associatorNatThird a b (braiding x z))
    (hexagonExchange x (tensorObj a b) z) (braidingNat (𝟙 x) (associator a b z).hom)
    (pentagonator a b z x))
  generalize blockExchange x a b z = c
  generalize (braidingNat (𝟙 x) (associator a b z).hom :
    BicatSquare (braiding x (tensorObj (tensorObj a b) z))
      (braiding x (tensorObj a (tensorObj b z)))
      (tensorHom (𝟙 x) (associator a b z).hom) (tensorHom (associator a b z).hom (𝟙 x))) = β
  generalize (pentagonator a b z x : BicatSquare (associator (tensorObj a b) z x).hom
    (chartTriple a b z x) _ _) = P
  generalize WeakInverse.tensorLeft x (.ofEquivalence (associator a b z)) = W
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A pseudofunctor carries a cell with a cancelled pair of inverses in front to the same. -/
theorem map₂_cancel_front {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
    {p q r t : B} {f : p ⟶ q} {k : q ⟶ p} {V : q ⟶ t} {S : p ⟶ r} {A : r ⟶ t}
    (η : 𝟙 p ≅ f ≫ k) (c : V ≅ k ≫ S ≫ A) :
    (F.mapComp f V).symm ≪≫ F.map₂Iso (whiskerLeftIso f c ≪≫ (α_ f k (S ≫ A)).symm ≪≫
        whiskerRightIso η.symm _ ≪≫ λ_ _) ≪≫ F.mapComp S A =
      whiskerLeftIso _ (F.map₂Iso c ≪≫ F.mapComp k (S ≫ A) ≪≫
          whiskerLeftIso _ (F.mapComp S A)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((F.mapId p).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp f k).symm _ ≪≫ λ_ _ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp [BicatSquare.map₂_associator_inv, ← whisker_exchange_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id]
  simp

/-- The exchange with a pair as a square is natural between the bracketings of five factors. -/
theorem isNatural_swapPairForward_further (y a b z x : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (f := tensorHom (tensorHom (𝟙 y) (associator a b z).hom) (𝟙 x))
        (g := tensorHom (𝟙 y) (associator a b (tensorObj z x)).hom)
        (furtherFaceTail y a b z x).symm (furtherBlockLeft y a b z x))
      (BicatSquare.comp (chartTripleHead y (tensorObj a b) z x)
        (f' := tensorHom (associator a b (tensorObj y z)).hom (𝟙 x))
        (g' := (associator a b (tensorObj y (tensorObj z x))).hom)
        (furtherFacePair a b y z x).symm)
      (compTensorRight (tensorHom (𝟙 y) (associator a b z).hom) (swapPair y a b z) x ≪≫
        tensorIso (swapPairForward y a b z) (Iso.refl (𝟙 x)) ≪≫
        (compTensorRight (swapHead y (tensorObj a b) z)
          (associator a b (tensorObj y z)).hom x).symm).hom
      (swapPairForward y a b (tensorObj z x)).hom := by
  let W := WeakInverse.tensorLeft y (.ofEquivalence (associator a b z))
  have hc := (BicatSquare.isCompatible_paste_invertSides (furtherFaceTail y a b z x)
    (W.tensorRight x)
    (WeakInverse.tensorLeft y (.ofEquivalence (associator a b (tensorObj z x))))).isNatural_symm
  rw [BicatSquare.paste_symm] at hc
  let m : BicatSquare (chartTriple y (tensorObj a b) z x) (furtherChart y a b z x)
      (tensorHom (tensorHom (𝟙 y) (associator a b z).hom) (𝟙 x))
      (tensorHom (𝟙 y) (associator a b (tensorObj z x)).hom) := (furtherFaceTail y a b z x).symm
  have hB : BicatSquare.IsNatural (furtherBlockLeft y a b z x) _ _ _ :=
    (isNatural_blockExchange_further y a b z x).trans
      (BicatSquare.IsNatural.inv_cells (q := Iso.refl _) (BicatSquare.isNatural_changeSides _ _ _))
  have k := ((BicatSquare.isNatural_refl m).comp hB).trans
    ((BicatSquare.isNatural_comp_assoc _ _ _).inv_cells.trans
      ((hc.comp (BicatSquare.isNatural_refl _)).trans (BicatSquare.isNatural_idSides_comp _)))
  refine Eq.mp ?_ k
  congr 1
  · have h := map₂_cancel_front (SymmetricMonoidalHomomorphism.rightTensoring x)
      (S := swapHead y (tensorObj a b) z) (A := (associator a b (tensorObj y z)).hom) W.unit
      (blockExchange y a b z)
    have h' : compTensorRight (tensorHom (𝟙 y) (associator a b z).hom) (swapPair y a b z) x ≪≫
          tensorIso (swapPairForward y a b z) (Iso.refl (𝟙 x)) ≪≫
          (compTensorRight (swapHead y (tensorObj a b) z)
            (associator a b (tensorObj y z)).hom x).symm =
        whiskerLeftIso _ (tensorIso (blockExchange y a b z) (Iso.refl (𝟙 x)) ≪≫
            (comp₃TensorRight _ _ _ x).symm) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (W.tensorRight x).unit.symm _ ≪≫ λ_ _ := by
      simp only [← rightTensoring_mapId, comp₃TensorRight,
        SymmetricMonoidalHomomorphism.compTensorRight_eq]
      exact h
    rw [h']
    simp
  · simp

/-- The associator square and inverse associator square in the third variable cancel. -/
theorem isCompatible_associatorNatThird (a b : M) {c c' : M} (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom (𝟙 (tensorObj a b)) h))
      (BicatSquare.paste (u := (associator a b c).hom) (v := (associator a b c').hom)
        (associatorNatThird a b h) (associatorInvNatThird a b h))
      (associator a b c).unit (associator a b c').unit := by
  let T := tensorIso (tensorId a b) (Iso.refl h)
  have k := (BicatSquare.isCompatible_paste_mate
    (associatorNat (𝟙 a) (𝟙 b) h)).symm.changeSides T T
  rw [BicatSquare.IsNatural.changeSides_eq (BicatSquare.isNatural_id T.hom),
    ← BicatSquare.paste_changeSides T (Iso.refl _) T] at k
  convert k using 1
  · congr 1 <;> (ext; simp [T])
  · ext; simp
  · ext; simp

/-- The exchange with a pair as a square is natural in the last factor. -/
theorem isNatural_swapPairForward_last (y a b : M) {d d' : M} (t : d ⟶ d') :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.tensor (u := 𝟙 y) (v := 𝟙 y) (f := 𝟙 y) (g := 𝟙 y)
          (u' := tensorHom (𝟙 (tensorObj a b)) t) (v' := tensorHom (𝟙 a) (tensorHom (𝟙 b) t))
          (f' := (associator a b d).hom) (g' := (associator a b d').hom)
          (BicatSquare.id (𝟙 y)) (associatorNatThird a b t).symm)
        (BicatSquare.comp (swapHeadNat (𝟙 y) (𝟙 a) (tensorHom (𝟙 b) t)).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            (swapHeadNat (𝟙 y) (𝟙 b) t).symm)))
      (BicatSquare.comp
        (u := tensorHom (𝟙 y) (tensorHom (𝟙 (tensorObj a b)) t))
        (v := tensorHom (𝟙 (tensorObj a b)) (tensorHom (𝟙 y) t))
        (w := tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom (𝟙 y) t)))
        (swapHeadNat (𝟙 y) (𝟙 (tensorObj a b)) t).symm
        (associatorNatThird a b (tensorHom (𝟙 y) t)).symm)
      (swapPairForward y a b d).hom (swapPairForward y a b d').hom := by
  let τ := tensorIso (Iso.refl (𝟙 y)) (tensorIso (tensorId a b) (Iso.refl t))
  let σ := tensorIso (tensorId a b) (Iso.refl (tensorHom (𝟙 y) t))
  have e₁ : BicatSquare.changeSides (Iso.refl _) τ
      (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (associatorInvNat (𝟙 a) (𝟙 b) t)) =
      BicatSquare.tensor (u' := (associator a b d).inv) (v' := (associator a b d').inv)
        (BicatSquare.id (𝟙 y)) (associatorInvNatThird a b t) := by
    rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 y))]
    rw [← tensorIso_refl, ← BicatSquare.tensor_changeSides, BicatSquare.changeSides_refl]
    congr 1
    ext; simp
  have e₂ : BicatSquare.changeSides τ σ (swapHeadNat (𝟙 y) (tensorHom (𝟙 a) (𝟙 b)) t) =
      swapHeadNat (𝟙 y) (𝟙 (tensorObj a b)) t :=
    BicatSquare.IsNatural.changeSides_eq (by
      have h₀ := swapHeadNat_natural (𝟙 (𝟙 y)) (tensorId a b).hom (𝟙 t)
      simpa [τ, σ, HomFunctor.tensorHom₂_id] using h₀)
  have e₃ : BicatSquare.changeSides σ (Iso.refl _)
      (associatorNat (𝟙 a) (𝟙 b) (tensorHom (𝟙 y) t)) =
      (associatorNatThird a b (tensorHom (𝟙 y) t) :
        BicatSquare (associator a b (tensorObj y d)).hom (associator a b (tensorObj y d')).hom
          _ _) := by
    ext; simp [σ]
  have h := blockExchange_natural (𝟙 y) (𝟙 a) (𝟙 b) t
  rw [← BicatSquare.changeSides_refl
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 y))
        (associatorInvNat (𝟙 a) (𝟙 b) t)) _),
    ← BicatSquare.paste_changeSides (Iso.refl _) τ (Iso.refl _),
    ← BicatSquare.paste_changeSides τ σ (Iso.refl _), e₁, e₂, e₃] at h
  have hB := h.isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, BicatSquare.paste_symm,
    tensor_id_left_symm, tensor_id_left_symm] at hB
  let W := WeakInverse.tensorLeft y (.ofEquivalence (associator a b d))
  let W' := WeakInverse.tensorLeft y (.ofEquivalence (associator a b d'))
  have hj : BicatSquare.IsCompatible (BicatSquare.id _) _ W.unit W'.unit :=
    (BicatSquare.isCompatible_tensor_id (𝟙 y) (tensorHom (𝟙 (tensorObj a b)) t)).symm.trans
      (((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 y))).tensor
          (isCompatible_associatorNatThird a b t)).trans
        (isCompatible_compTensorLeft (𝟙 y)
          (associatorNatThird a b t :
            BicatSquare (associator a b d).hom (associator a b d').hom _ _)
          (associatorInvNatThird a b t)).symm)
  have hc := hj.symm.isNatural_symm
  rw [BicatSquare.paste_symm, tensor_id_left_symm, tensor_id_left_symm] at hc
  have k := ((BicatSquare.isNatural_refl _).comp hB).trans
    ((BicatSquare.isNatural_comp_assoc _ _ _).inv_cells.trans
      ((hc.comp (BicatSquare.isNatural_refl _)).trans (BicatSquare.isNatural_idSides_comp _)))
  refine Eq.mp ?_ k
  congr 1 <;> simp [W, W']

end Canon.SymmetricMonoidalBicategoryData
