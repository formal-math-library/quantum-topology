/-
The tree value of a band on a tube from the values of the two bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeBent
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeReads

/-!
# Bent values across a tube

When the pairing of a tube is the evaluation of a colour moved along two morphisms and the two
bands have their tree values in the centre, the band on the tube has the second value followed at
the leaf of the tube by the mate of the first one, times the dimension of the category and the
weights of the vertices on the two circles.

## Main results

* `IsBandIn.exists_bandTreeValue_tube_bent`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm] [Finite Rm₁] [Finite Rm₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {pair : Rm → Rm} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₀ : Rm} {b₁ : Rm₁} {b₂ : Rm₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂}
  {sgn : Rm → Bool} {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool} {l : List Rm}
  {U₁ K₁ T₁ : List Rm₁} {U₂ K₂ T₂ : List Rm₂} {TP TQ : TreeShape} {σ p : Rm → Rm}
  {σ₁ p₁ : Rm₁ → Rm₁} {σ₂ p₂ : Rm₂ → Rm₂} {d : Rm → κ} {d₁ : Rm₁ → κ₁} {d₂ : Rm₂ → κ₂}
  {i₁ : κ₁} {i₂ : κ₂} {a₂ : Rm₂}

open Classical in
/-- **The tree value of a band on a tube, in the centre.** -/
theorem IsBandIn.exists_bandTreeValue_tube_bent
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {w : k} (hw : w ≠ 0)
    (h₁ : IsOneCellBand k S₁ pair₁ b₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b)
    (hS₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ (U₁ ++ K₁ ++ T₁) b₁
      (TreeShape.leaf TP) σ₁ p₁ d₁)
    (hi₁ : ∀ b, b ∈ S₁.side i₁ ↔ b = b₁ ∨ b ∈ K₁) (hK₁ : ∀ b ∈ K₁, S₁.next b ∈ S₁.side i₁)
    (hoff₁ : ∀ b ∈ U₁ ++ T₁, b ∉ S₁.side i₁ ∧ S₁.next b ∉ S₁.side i₁) (hd₁ : d₁ b₁ = i₁)
    (h₂ : IsOneCellBand k S₂ pair₂ b₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ (U₂ ++ K₂ ++ T₂) b₂ TQ σ₂ p₂ d₂)
    (ha₂ : a₂ ∈ TQ.leaves σ₂ b₂) (hi₂ : ∀ b, b ∈ S₂.side i₂ ↔ b = a₂ ∨ b ∈ K₂)
    (hK₂ : ∀ b ∈ K₂, S₂.next b ∈ S₂.side i₂)
    (hoff₂ : ∀ b ∈ U₂ ++ T₂, b ∉ S₂.side i₂ ∧ S₂.next b ∉ S₂.side i₂) (hd₂ : d₂ a₂ = i₂)
    (hT₂ : T₂ ≠ []) (π : S₂.colour i₂ ⊗ S₁.colour i₁ ⟶ 𝟙_ (Center C)) {x : DrinfeldCenter C}
    (c₂ : S₂.colour i₂ ⟶ (xᘁ : DrinfeldCenter C)) (c₁ : S₁.colour i₁ ⟶ x)
    (hπ : π = (c₂ ⊗ₘ c₁) ≫ ε_ x (xᘁ : DrinfeldCenter C))
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hs : h.cutRim.IsCutSphere k C _ _)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ)
    (hp : ∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
      (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b)
    (hl : l.map j = (((U₁ ++ T₁).map j₁).map Sum.inl ++
      ((U₂ ++ T₂).map j₂).map Sum.inr).map Sum.inl)
    (hj₀ : j b₀ = if b₂ = a₂ then Sum.inr true else Sum.inl (Sum.inr (j₂ b₂)))
    (hpair : ∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b))
    (hpair' : ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂))
      (Sum.elim Y₁ Y₂) ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
          (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none)
    (hroot : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q')
    (hT : IsTreePathShape { S with sign := sgn } pair l b₀ (TQ.graft σ₂ a₂ TP b₂) σ p d) :
    let w₁ : Rm₁ → DrinfeldCenter C := fun b =>
      treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
    let w₂ : Rm₂ → DrinfeldCenter C := fun b =>
      treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
    let B₁ : DrinfeldCenter C := TP.block σ₁ w₁ (σ₁ b₁)
    let z : Rm₂ → DrinfeldCenter C := Function.update w₂ a₂ B₁
    let BG : DrinfeldCenter C := (TQ.graft σ₂ a₂ TP b₂).block σ
      (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀
    ∃ hb : (TQ.block σ₂ z b₂ : DrinfeldCenter C) = BG,
      ∀ x₁ ∈ fixedNets k M₁ o₁ base₁.1 (leftDualColours Y₁),
      ∀ x₂ ∈ fixedNets k M₂ o₂ base₂.1 (leftDualColours Y₂),
      ∀ (φ : 𝟙_ (DrinfeldCenter C) ⟶ w₁ b₁ ⊗ B₁),
        IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ (U₁ ++ K₁ ++ T₁) (TreeShape.leaf TP)
          (fun g θ => h₁.band.bandNet h₁.sphere g θ r w x₁) (w₁ b₁ ⊗ B₁)
          ((DrinfeldCenter.forget C).map φ) →
      ∀ (f' : 𝟙_ (DrinfeldCenter C) ⟶ TQ.block σ₂ w₂ b₂),
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ (U₂ ++ K₂ ++ T₂) TQ
          (fun g θ => h₂.band.bandNet h₂.sphere g θ r w x₂) _
          ((DrinfeldCenter.forget C).map f') →
      ∃ η : ∀ b, w₂ b ⟶ z b,
        η a₂ = contractLeg (((eqToHom (treeColour_leftDualColours (fun i => some (S₂.colour i))
              (a := d₂ a₂) (congrArg (fun i => some (S₂.colour i)) hd₂)) ≫
              (leafColourIso (S₂.colour i₂)).hom ≫ c₂) ⊗ₘ
            (eqToHom (treeColour_leftDualColours (fun i => some (S₁.colour i))
              (a := d₁ b₁) (congrArg (fun i => some (S₁.colour i)) hd₁)) ≫
              (leafColourIso (S₁.colour i₁)).hom ≫ c₁)) ≫
          ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ eqToHom (Function.update_self a₂ B₁ w₂).symm ∧
        (∀ b (hb' : b ≠ a₂), η b = eqToHom (Function.update_of_ne hb' B₁ w₂).symm) ∧
        IsBandTreeValue k r w S pair b₀ sgn l (TQ.graft σ₂ a₂ TP b₂)
          (fun g θ => h.bandNet hs g θ r w
            (tubeNet (sumOrientation o₁ o₂) Sum.inl_ne_inr (Sum.elim Y₁ Y₂) k
              (f := Sum.inl (disc₁ i₁)) (g := Sum.inr (disc₂ i₂)) (h₁.band.colour_eq i₁)
              (h₂.band.colour_eq i₂) π r
              (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1)
                (Y := leftDualColours (Sum.elim Y₁ Y₂)) (fun _ => rfl) (fun _ => rfl) k x₁ x₂)))
          BG ((DrinfeldCenter.forget C).map
            ((w ^ (K₂.length + K₁.length) *
                PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
              (f' ≫ TreeShape.blockMap σ₂ η TQ b₂ ≫ eqToHom hb :
                𝟙_ (DrinfeldCenter C) ⟶ BG))) := by
  intro w₁ w₂ B₁ z BG
  have hz₀ : z a₂ = B₁ := Function.update_self ..
  have hz : ∀ b, b ≠ a₂ → z b = w₂ b := fun b hb => Function.update_of_ne hb ..
  obtain ⟨hb, hval⟩ := h.exists_bandTreeValue_tube hdim r hw h₁ hq₁ hS₁ hi₁ hK₁ hoff₁ hd₁ h₂ hq₂
    hS₂ ha₂ hi₂ hK₂ hoff₂ hd₂ hT₂ π hs hΓ₁ hΓ₂ hΓt hp hl hj₀ hpair hpair' hroot hT (z := z) hz₀ hz
  refine ⟨hb, fun x₁ hx₁ x₂ hx₂ φ hφ f' hf' => ?_⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hG⟩ := hval x₁ hx₁ x₂ hx₂
  obtain rfl := hf₁.unique hdim hr hw hφ
  obtain rfl := hf₂.unique hdim hr hw hf'
  let b : w₁ b₁ ⟶ S₁.colour i₁ := eqToHom (treeColour_leftDualColours
    (fun i => some (S₁.colour i)) (a := d₁ b₁) (congrArg (fun i => some (S₁.colour i)) hd₁)) ≫
      (leafColourIso (S₁.colour i₁)).hom
  let a : w₂ a₂ ⟶ S₂.colour i₂ := eqToHom (treeColour_leftDualColours
    (fun i => some (S₂.colour i)) (a := d₂ a₂) (congrArg (fun i => some (S₂.colour i)) hd₂)) ≫
      (leafColourIso (S₂.colour i₂)).hom
  let m : (S₂.colour i₂ : DrinfeldCenter C) ⟶ B₁ := contractLeg π (φ ≫ b ▷ B₁)
  let η : ∀ y, w₂ y ⟶ z y := fun y => if hy : y = a₂ then
      eqToHom (congrArg w₂ hy) ≫ (a ≫ m) ≫ eqToHom ((congrArg z hy).trans hz₀).symm
    else eqToHom (hz y hy).symm
  have hη₀ : η a₂ = (a ≫ m) ≫ eqToHom hz₀.symm := (dif_pos rfl).trans (Category.id_comp _)
  have hη : ∀ y (hy : y ≠ a₂), η y = eqToHom (hz y hy).symm := fun y hy => dif_neg hy
  refine ⟨η, ?_, hη, ?_⟩
  · rw [hη₀]
    refine congrArg (fun q => q ≫ eqToHom hz₀.symm) ?_
    simp only [m, hπ]
    refine (comp_contractLeg_tensorHom a c₂ b c₁ _ φ).trans (congrArg (contractLeg · φ) ?_)
    exact congrArg₂ (fun p q => (p ⊗ₘ q) ≫ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
  let F := DrinfeldCenter.forget C
  refine (congrArg (IsBandTreeValue k r w S pair b₀ sgn l _ _ _) ?_).mp
    (hG m ?_ η ?_ fun y hy => (congrArg Center.Hom.f (hη y hy)).trans (eqToHom_map F _))
  · show _ = (w ^ (K₂.length + K₁.length) *
      PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out)) •
        (F.map f' ≫ (TreeShape.blockMap σ₂ η TQ b₂).f ≫ F.map (eqToHom hb))
    exact congrArg (_ • ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_map F hb).symm))
  · refine (forget_map_contractLeg π (φ ≫ b ▷ B₁)).trans (congrArg (contractLeg π.f) ?_)
    refine (F.map_comp φ (b ▷ B₁)).trans (congrArg (F.map φ ≫ ·) ?_)
    refine (DrinfeldCenter.forget_map_whiskerRight b B₁).trans ?_
    exact congrArg (fun q => q ▷ _)
      ((F.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map F _)))
  · rw [hη₀]
    show F.map ((a ≫ m) ≫ eqToHom hz₀.symm) = _
    refine (F.map_comp _ _).trans ((congrArg₂ (· ≫ ·) ((F.map_comp a m).trans
      (congrArg (· ≫ F.map m) ((F.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map F _)))))
      (eqToHom_map F _)).trans ?_)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end ShortProofs.TuraevViroExtended

end
