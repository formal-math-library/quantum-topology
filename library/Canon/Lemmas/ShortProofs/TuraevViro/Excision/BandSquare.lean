/-
The band and the tube commute with the maps of replacements.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandGluing

/-!
# The square of a band

Along corresponding bands of two replacements, the insertion of the tube between the two discs
followed by the inverse of merging the band intertwines the maps of the two replacements.

## Main definitions

* `TuraevViro.Excision.IsBandSquare.tubeSwap`: a part of the map at the tubes.

## Main results

* `TuraevViro.Excision.IsBandSquare.tubeInsertion_comp_partSum`: the tube on a part of the map.
* `TuraevViro.Excision.IsBandSquare.merge_comp_partSum`: the merging of the band on a part.
* `TuraevViro.Excision.IsBandSquare.partialMap_comp_eq`: **the square of a band.**
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open StringNet (boundaryWord discLabelIncl walk leg)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

/-- Two injections that cover, with one point of the first left out, cover the rest. -/
theorem bijective_elim_subtype {G A F : Type*} {eG : G → F} {eA : A → F}
    (hb : Function.Bijective (Sum.elim eG eA)) {c₀ : G} {x : F} (hx : eG c₀ = x)
    {f₁ : {c // c ≠ c₀} → {f // f ≠ x}} {f₂ : A → {f // f ≠ x}} (h₁ : ∀ c, (f₁ c).1 = eG c.1)
    (h₂ : ∀ i, (f₂ i).1 = eA i) : Function.Bijective (Sum.elim f₁ f₂) := by
  refine ⟨?_, fun f => ?_⟩
  · rintro (c | i) (d | i') he
    · have := hb.1 (a₁ := Sum.inl c.1) (a₂ := Sum.inl d.1)
        ((h₁ c).symm.trans ((congrArg Subtype.val he).trans (h₁ d)))
      exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective this))
    · exact absurd (hb.1 (a₁ := Sum.inl c.1) (a₂ := Sum.inr i')
        ((h₁ c).symm.trans ((congrArg Subtype.val he).trans (h₂ i')))) Sum.inl_ne_inr
    · exact absurd (hb.1 (a₁ := Sum.inr i) (a₂ := Sum.inl d.1)
        ((h₂ i).symm.trans ((congrArg Subtype.val he).trans (h₁ d)))) Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective (hb.1 (a₁ := Sum.inr i) (a₂ := Sum.inr i')
        ((h₂ i).symm.trans ((congrArg Subtype.val he).trans (h₂ i')))))
  · obtain ⟨c | i, hc⟩ := hb.2 f.1
    · exact ⟨Sum.inl ⟨c, fun he => f.2 (hc.symm.trans ((congrArg eG he).trans hx))⟩,
        Subtype.ext ((h₁ _).trans hc)⟩
    · exact ⟨Sum.inr i, Subtype.ext ((h₂ i).trans hc)⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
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
  {h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀} {hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀'}
  {h : IsReplacement W T T' M e e' q q' g} {hk : IsKeptPart h KR iR iR'}
  {Pl : MergePlan word L} {a b : ι₀} {j : ι → ι₀} {emb : α → K.Dart} {emb' : α → K'.Dart}
  {cellR : J → KR.OrdTriangle} {ιD : K₀.Dart ⊕ Bool → K.Dart} {ιD' : K₀'.Dart ⊕ Bool → K'.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {keep' : {f : K₀'.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge} {em' : K₀'.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge}
  {pE : M₀.OrdEdge → M.OrdEdge}

namespace IsBandSquare

variable (hsq : IsBandSquare h₀ hk₀ h hk Pl a b j emb emb' cellR ιD ιD' keep keep' em em' pE)
  (Y₀ : ι₀ → Center C)

/-- A 2-cell kept at the tubes, in the first surface. -/
def tubeKept (b : ι₀) (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀')
    (c : {c : KR₀.OrdTriangle ⊕ ι₀ // c ≠ Sum.inr b}) :
    {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} :=
  ⟨h₀.keptCell hk₀ c.1, by
    obtain ⟨c | d, hc⟩ := c
    exacts [Sum.inl_ne_inr, fun he => hc (congrArg Sum.inr (Sum.inr_injective he))]⟩

/-- A 2-cell kept at the tubes, in the second surface. -/
def tubeKept' (b : ι₀) (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀')
    (c : {c : KR₀.OrdTriangle ⊕ ι₀ // c ≠ Sum.inr b}) :
    {f : K₀'.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} :=
  ⟨h₀.keptCell' hk₀ c.1, by
    obtain ⟨c | d, hc⟩ := c
    exacts [Sum.inl_ne_inr, fun he => hc (congrArg Sum.inr (Sum.inr_injective he))]⟩

/-- A 2-cell of the part at the tubes, in the first surface. -/
def tubePart (b : ι₀) (h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀) (t : KS.OrdTriangle) :
    {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} :=
  ⟨h₀.partCell t, Sum.inl_ne_inr⟩

/-- A 2-cell of the part at the tubes, in the second surface. -/
def tubePart' (b : ι₀) (h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀) (t : KS'.OrdTriangle) :
    {f : K₀'.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} :=
  ⟨h₀.partCell' t, Sum.inl_ne_inr⟩

/-- The 2-cells at the tube are the kept ones and those of the part, in the first surface. -/
theorem bijective_tube (b : ι₀) (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀') :
    Function.Bijective (Sum.elim (tubeKept b hk₀) (tubePart b h₀)) :=
  bijective_elim_subtype (h₀.bijective_cell hk₀) (c₀ := Sum.inr b) rfl (fun _ => rfl) fun _ => rfl

/-- The 2-cells at the tube are the kept ones and those of the part, in the second surface. -/
theorem bijective_tube' (b : ι₀) (hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀') :
    Function.Bijective (Sum.elim (tubeKept' b hk₀) (tubePart' b h₀)) :=
  bijective_elim_subtype (h₀.bijective_cell' hk₀) (c₀ := Sum.inr b) rfl (fun _ => rfl) fun _ => rfl

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- A disc has the same legs in the two surfaces. -/
theorem legs_disc (ℓ : M₀.OrdEdge → SimpleClass C) (d : ι₀) :
    (walk U.toMap (U.base.1 (Sum.inr d))).map
        (leg U.toMap U.orientation fun e => (h₀.firstLabels ℓ e).out) =
      (walk U'.toMap (U'.base.1 (Sum.inr d))).map
        (leg U'.toMap U'.orientation fun e => (h₀.secondLabels ℓ e).out) := by
  rw [show (fun e => (h₀.firstLabels ℓ e).out) = (fun e => (ℓ e).out) ∘
      mapEdge q₀ h₀.source_pushout.strictMono_inl h₀.source_pushout.image_inl_mem from rfl,
    show (fun e => (h₀.secondLabels ℓ e).out) = (fun e => (ℓ e).out) ∘
      mapEdge q₀' h₀.target_pushout.strictMono_inl h₀.target_pushout.image_inl_mem from rfl,
    funext (leg_eq_pairColour U q₀ h₀.source_pushout.strictMono_inl
      h₀.source_pushout.image_inl_mem (fun e => (ℓ e).out)),
    funext (leg_eq_pairColour U' q₀' h₀.target_pushout.strictMono_inl
      h₀.target_pushout.image_inl_mem (fun e => (ℓ e).out))]
  exact (List.map_map (g := pairColour fun e => (ℓ e).out)
      (f := fun d : K₀.Dart => (q₀ d.1.1, q₀ d.1.2))).symm.trans
    ((congrArg (List.map _) (h₀.disc_sides d)).trans List.map_map)

variable (x : LabelledState k C LW)

/-- The labellings of the union that extend a labelled state of the relative complex. -/
abbrev Extension (h : IsReplacement W T T' M e e' q q' g) (x : LabelledState k C LW) : Type u :=
  {ℓ : M.OrdEdge → SimpleClass C // ∀ s, ℓ (h.source_pushout.inrEdge s) = x.1 s}

include hsq in
/-- The kept 2-cells at the tubes have the same words. -/
theorem cellWord_tubeKept (p : Extension k h₀ x × SimpleClass C)
    (c : {c : KR₀.OrdTriangle ⊕ ι₀ // c ≠ Sum.inr b}) :
    cellWord (tubeMap U.toMap U.base hsq.left.ne) (tubeOrientation U.base U.orientation hsq.left.ne)
        (tubeBase U.toMap U.base hsq.left.ne)
        (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀))
        (Sum.elim (h₀.firstLabels p.1.1) fun _ => p.2) (tubeKept b hk₀ c) =
      cellWord (tubeMap U'.toMap U'.base hsq.right.ne)
        (tubeOrientation U'.base U'.orientation hsq.right.ne)
        (tubeBase U'.toMap U'.base hsq.right.ne)
        (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀))
        (Sum.elim (h₀.secondLabels p.1.1) fun _ => p.2) (tubeKept' b hk₀ c) := by
  obtain ⟨⟨ℓ, hℓ⟩, κ⟩ := p
  obtain ⟨c, hc⟩ := c
  by_cases hca : c = Sum.inr a
  · subst hca
    exact (discWord_tubeColours hsq.left.ne (U.colours Y₀) _).trans
      ((tubeWord_congr U.orientation hsq.left.ne U'.orientation hsq.right.ne _ _
        (legs_disc (h₀ := h₀) ℓ a) (legs_disc (h₀ := h₀) ℓ b) rfl).trans
        (discWord_tubeColours hsq.right.ne (U'.colours Y₀) _).symm)
  have hne : (tubeKept b hk₀ ⟨c, hc⟩).1 ≠ Sum.inr a := by
    rcases c with t | d
    exacts [Sum.inl_ne_inr, fun he => hca (congrArg Sum.inr (Sum.inr_injective he))]
  have hne' : (tubeKept' b hk₀ ⟨c, hc⟩).1 ≠ Sum.inr a := by
    rcases c with t | d
    exacts [Sum.inl_ne_inr, fun he => hca (congrArg Sum.inr (Sum.inr_injective he))]
  exact (discWord_tubeMap_of_ne U.orientation hsq.left.ne (U.colours Y₀)
      (fun e => (Sum.elim (h₀.firstLabels ℓ) (fun _ => κ) e).out) _ hne).symm.trans
    ((h₀.cellWord_keptCell Y₀ hk₀ ℓ c).trans
      (discWord_tubeMap_of_ne U'.orientation hsq.right.ne (U'.colours Y₀)
        (fun e => (Sum.elim (h₀.secondLabels ℓ) (fun _ => κ) e).out) _ hne'))

include hsq in
/-- The word of a 2-cell of the part at the tube is the old one, in the first surface. -/
theorem cellWord_tubePart (p : Extension k h₀ x × SimpleClass C) (t : KS.OrdTriangle) :
    cellWord (tubeMap U.toMap U.base hsq.left.ne) (tubeOrientation U.base U.orientation hsq.left.ne)
        (tubeBase U.toMap U.base hsq.left.ne)
        (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀))
        (Sum.elim (h₀.firstLabels p.1.1) fun _ => p.2) (tubePart b h₀ t) =
      cellWord U.toMap U.orientation U.base (U.colours Y₀) (h₀.firstLabels p.1.1)
        (h₀.partCell t) :=
  (discWord_tubeMap_of_ne U.orientation hsq.left.ne (U.colours Y₀)
    (fun e => (Sum.elim (h₀.firstLabels p.1.1) (fun _ => p.2) e).out) (tubePart b h₀ t)
    Sum.inl_ne_inr).symm

include hsq in
/-- The word of a 2-cell of the part at the tube is the old one, in the second surface. -/
theorem cellWord_tubePart' (p : Extension k h₀ x × SimpleClass C) (t : KS'.OrdTriangle) :
    cellWord U'.toMap U'.orientation U'.base (U'.colours Y₀) (h₀.secondLabels p.1.1)
        (h₀.partCell' t) =
      cellWord (tubeMap U'.toMap U'.base hsq.right.ne)
        (tubeOrientation U'.base U'.orientation hsq.right.ne)
        (tubeBase U'.toMap U'.base hsq.right.ne)
        (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀))
        (Sum.elim (h₀.secondLabels p.1.1) fun _ => p.2) (tubePart' b h₀ t) :=
  discWord_tubeMap_of_ne U'.orientation hsq.right.ne (U'.colours Y₀)
    (fun e => (Sum.elim (h₀.secondLabels p.1.1) (fun _ => p.2) e).out) (tubePart' b h₀ t)
    Sum.inl_ne_inr

/-- The labels of the part in the first surface are those of the relative complex. -/
theorem firstLabels_part (ℓ : Extension k h x) (s : KS.OrdEdge) :
    h.firstLabels ℓ.1 (mapEdge e h.source_pushout.strictMono_left h.source_pushout.image_left_mem
      s) = x.1 (W.sourceEdge s) :=
  (congrArg ℓ.1 (Subtype.ext (Prod.ext (h.source_pushout.comp_eq _)
    (h.source_pushout.comp_eq _)))).trans (ℓ.2 (W.sourceEdge s))

/-- The labels of the part in the second surface are those of the relative complex. -/
theorem secondLabels_part (ℓ : Extension k h x) (s : KS'.OrdEdge) :
    h.secondLabels ℓ.1 (mapEdge e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem
      s) = x.1 (W.targetEdge s) :=
  (congrArg ℓ.1 (Subtype.ext (Prod.ext (h.target_pushout.comp_eq _)
    (h.target_pushout.comp_eq _)))).trans (ℓ.2 (W.targetEdge s))

include hsq in
/-- The coordinates of the part agree in the two first surfaces. -/
theorem coordinate_part (ℓ : Extension k h x) (ℓ₀ : Extension k h₀ x) (t : KS.OrdTriangle)
    (hw : cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) (h.firstLabels ℓ.1)
        (h.partCell t) =
      cellWord U.toMap U.orientation U.base (U.colours Y₀) (h₀.firstLabels ℓ₀.1) (h₀.partCell t))
    (χ : 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) (h.firstLabels ℓ.1)
      (h.partCell t)) :
    (LinearMap.proj (h₀.partState k x ℓ₀.2 t) ∘ₗ U.triangleCoordinates k (h₀.firstLabels ℓ₀.1) _)
        (χ ≫ eqToHom hw) =
      (LinearMap.proj (h.partState k x ℓ.2 t) ∘ₗ T.triangleCoordinates k (h.firstLabels ℓ.1) _)
        χ :=
  coordinate_congr k T U (l := h.firstLabels ℓ.1) (l' := h₀.firstLabels ℓ₀.1)
    (t := mapTriangle e h.source_pushout.strictMono_left h.source_pushout.image_left_mem t)
    (t' := mapTriangle e₀ h₀.source_pushout.strictMono_left h₀.source_pushout.image_left_mem t)
    ((firstLabels_part k x ℓ t.edge0).trans (firstLabels_part k x ℓ₀ t.edge0).symm)
    ((firstLabels_part k x ℓ t.edge1).trans (firstLabels_part k x ℓ₀ t.edge1).symm)
    ((firstLabels_part k x ℓ t.edge2).trans (firstLabels_part k x ℓ₀ t.edge2).symm)
    (hsq.orientation_part t) rfl hw χ

include hsq in
/-- The vectors of the part agree in the two second surfaces. -/
theorem stateVector_part (ℓ : Extension k h x) (ℓ₀ : Extension k h₀ x) (t : KS'.OrdTriangle)
    (hw : cellWord T'.toMap T'.orientation T'.base (T'.colours (Y₀ ∘ j)) (h.secondLabels ℓ.1)
        (h.partCell' t) =
      cellWord U'.toMap U'.orientation U'.base (U'.colours Y₀) (h₀.secondLabels ℓ₀.1)
        (h₀.partCell' t)) :
    T'.triangleStateVector k (h.secondLabels ℓ.1) _ (h.partState' k x ℓ.2 t) ≫ eqToHom hw =
      U'.triangleStateVector k (h₀.secondLabels ℓ₀.1) _ (h₀.partState' k x ℓ₀.2 t) :=
  triangleStateVector_congr k T' U' (l := h.secondLabels ℓ.1) (l' := h₀.secondLabels ℓ₀.1)
    (t := mapTriangle e' h.target_pushout.strictMono_left h.target_pushout.image_left_mem t)
    (t' := mapTriangle e₀' h₀.target_pushout.strictMono_left h₀.target_pushout.image_left_mem t)
    ((secondLabels_part k x ℓ t.edge0).trans (secondLabels_part k x ℓ₀ t.edge0).symm)
    ((secondLabels_part k x ℓ t.edge1).trans (secondLabels_part k x ℓ₀ t.edge1).symm)
    ((secondLabels_part k x ℓ t.edge2).trans (secondLabels_part k x ℓ₀ t.edge2).symm)
    (hsq.orientation_part' t) rfl hw

variable [Fintype KS.OrdTriangle]

/-- The trade at the tubes at one labelling and one colour of the new edge. -/
def tubeSwap (p : Extension k h₀ x × SimpleClass C) :=
  faceSwap k (tubeMap U.toMap U.base hsq.left.ne)
    (tubeOrientation U.base U.orientation hsq.left.ne) (tubeBase U.toMap U.base hsq.left.ne)
    (tubeMap U'.toMap U'.base hsq.right.ne) (tubeOrientation U'.base U'.orientation hsq.right.ne)
    (tubeBase U'.toMap U'.base hsq.right.ne) (bijective_tube b hk₀) (bijective_tube' b hk₀)
    (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀))
    (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀))
    (Sum.elim (h₀.firstLabels p.1.1) fun _ => p.2) (Sum.elim (h₀.secondLabels p.1.1) fun _ => p.2)
    (hsq.cellWord_tubeKept k Y₀ x p)
    (fun t => (LinearMap.proj (h₀.partState k x p.1.2 t) ∘ₗ
      U.triangleCoordinates k (h₀.firstLabels p.1.1) _) ∘ₗ
        Linear.rightComp k (𝟙_ C) (eqToHom (hsq.cellWord_tubePart k Y₀ x p t)))
    (fun t => U'.triangleStateVector k (h₀.secondLabels p.1.1) _ (h₀.partState' k x p.1.2 t) ≫
      eqToHom (hsq.cellWord_tubePart' k Y₀ x p t))

variable (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) (ρ : SimpleClass C → k)

open Classical in
/-- **The tube on a part of the map of the first replacement.** -/
theorem tubeInsertion_comp_partSum [Fintype (Extension k h₀ x × SimpleClass C)] :
    tubeInsertion k U'.orientation hsq.right.ne (U'.colours Y₀) rfl rfl π ρ ∘ₗ
        h₀.partSum k Y₀ x =
      (∑ p, hsq.tubeSwap k Y₀ x p) ∘ₗ
        tubeInsertion k U.orientation hsq.left.ne (U.colours Y₀) rfl rfl π ρ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M₀.OrdEdge := Subtype.finite
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (Extension k h₀ x) := Fintype.ofFinite _
  rw [h₀.partSum_eq_sum_faceSwap k Y₀ hk₀ x]
  refine Eq.trans ?_ ((tubeInsertion_comp_sum_faceSwap k U.orientation hsq.left.ne U'.orientation
    hsq.right.ne rfl rfl rfl rfl π ρ (h₀.bijective_cell hk₀) (h₀.bijective_cell' hk₀)
    (bijective_tube b hk₀) (bijective_tube' b hk₀)
    ⟨Sum.inr a, rfl, rfl⟩ ⟨Sum.inr b, rfl, rfl⟩ (fun c => ⟨c.1, rfl, rfl⟩) (fun _ => rfl)
    (fun _ => rfl) (fun ℓ : Extension k h₀ x => h₀.firstLabels ℓ.1)
    (fun ℓ => h₀.secondLabels ℓ.1) (fun ℓ ℓ' he => Subtype.ext (funext fun s => by
      rcases h₀.source_pushout.mem_range_edge s with ⟨u, rfl⟩ | ⟨u, rfl⟩
      exacts [congrFun he u, (ℓ.2 u).trans (ℓ'.2 u).symm]))
    (fun ℓ => legs_disc (h₀ := h₀) ℓ.1 a) (fun ℓ => legs_disc (h₀ := h₀) ℓ.1 b)
    (fun ℓ => h₀.cellWord_keptCell Y₀ hk₀ ℓ.1) (hsq.cellWord_tubeKept k Y₀ x)
    (fun ℓ t => LinearMap.proj (h₀.partState k x ℓ.2 t) ∘ₗ
      U.triangleCoordinates k (h₀.firstLabels ℓ.1) _)
    (fun ℓ t => U'.triangleStateVector k (h₀.secondLabels ℓ.1) _ (h₀.partState' k x ℓ.2 t))
    (fun p t => (LinearMap.proj (h₀.partState k x p.1.2 t) ∘ₗ
      U.triangleCoordinates k (h₀.firstLabels p.1.1) _) ∘ₗ
        Linear.rightComp k (𝟙_ C) (eqToHom (hsq.cellWord_tubePart k Y₀ x p t)))
    (fun p t => U'.triangleStateVector k (h₀.secondLabels p.1.1) _ (h₀.partState' k x p.1.2 t) ≫
      eqToHom (hsq.cellWord_tubePart' k Y₀ x p t))
    (fun p t _ χ => congrArg (⇑(LinearMap.proj (h₀.partState k x p.1.2 t) ∘ₗ
      U.triangleCoordinates k (h₀.firstLabels p.1.1) _)) ((Category.assoc _ _ _).trans
      ((congrArg (χ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id χ))))
    (fun _ _ _ => rfl)).trans ?_)
  · congr! 2
  · congr! 2
    exact Finset.ext fun _ => by simp

omit [Fintype KS.OrdTriangle] in
include hsq in
/-- An edge of the second surface that lies in the first complex is kept by the band. -/
theorem eq_em_of_mem_range {s : K.OrdEdge} {s₀ : M₀.OrdEdge}
    (hs : h.source_pushout.inlEdge s = pE s₀) :
    ∃ s', s = em (Sum.inl s') ∧ h₀.source_pushout.inlEdge s' = s₀ := by
  rcases h₀.source_pushout.mem_range_edge s₀ with ⟨s', rfl⟩ | ⟨u, rfl⟩
  · exact ⟨s', mapEdge_injective _ _ _ (hs.trans (hsq.edge_left s').symm), rfl⟩
  · obtain ⟨z, hz, hz'⟩ := h.source_pushout.exists_eq_of_edge (hs.trans (hsq.edge_inner u))
    have hu : h₀.source_pushout.inlEdge (mapEdge e₀ h₀.source_pushout.strictMono_left
        h₀.source_pushout.image_left_mem z) = h₀.source_pushout.inrEdge u := by
      rw [← hz']
      exact Subtype.ext (Prod.ext (h₀.source_pushout.comp_eq _) (h₀.source_pushout.comp_eq _))
    exact ⟨_, mapEdge_injective _ _ _ ((hs.trans (congrArg pE hu.symm)).trans
      (hsq.edge_left _).symm), hu⟩

open Classical in
/-- **Merging the band on a part of the map of the second replacement.** -/
theorem merge_comp_partSum [Fintype (Extension k h₀ x × SimpleClass C)]
    (Θ : T.space k (Y₀ ∘ j) →ₗ[k] StringNet.extendedStateSpace k C
      (tubeMap U.toMap U.base hsq.left.ne) (tubeOrientation U.base U.orientation hsq.left.ne)
      (tubeBase U.toMap U.base hsq.left.ne) (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)))
    (Θ' : T'.space k (Y₀ ∘ j) →ₗ[k] StringNet.extendedStateSpace k C
      (tubeMap U'.toMap U'.base hsq.right.ne)
      (tubeOrientation U'.base U'.orientation hsq.right.ne)
      (tubeBase U'.toMap U'.base hsq.right.ne)
      (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀)))
    (hΘ : ∀ m ψ, Θ (discLabelIncl k T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) m
        (PiTensorProduct.tprod k ψ)) =
      (Pl.spokes.map fun p => ρ (m (T.toMap.edge (emb p.1)))).prod •
        discLabelIncl k (tubeMap U.toMap U.base hsq.left.ne)
          (tubeOrientation U.base U.orientation hsq.left.ne) (tubeBase U.toMap U.base hsq.left.ne)
          (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) (fun e => m (em e))
          (PiTensorProduct.tprod k (MergePlan.mergedVertices hsq.left.orientation_eq
            hsq.left.isBand hsq.left.isMerged (T.colours (Y₀ ∘ j)) (if_pos rfl)
            (hsq.left.colours_keep Y₀) (fun e => (m e).out) ψ)))
    (hΘ' : ∀ m ψ, Θ' (discLabelIncl k T'.toMap T'.orientation T'.base (T'.colours (Y₀ ∘ j)) m
        (PiTensorProduct.tprod k ψ)) =
      (Pl.spokes.map fun p => ρ (m (T'.toMap.edge (emb' p.1)))).prod •
        discLabelIncl k (tubeMap U'.toMap U'.base hsq.right.ne)
          (tubeOrientation U'.base U'.orientation hsq.right.ne)
          (tubeBase U'.toMap U'.base hsq.right.ne)
          (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀)) (fun e => m (em' e))
          (PiTensorProduct.tprod k (MergePlan.mergedVertices hsq.right.orientation_eq
            hsq.right.isBand hsq.right.isMerged (T'.colours (Y₀ ∘ j)) (if_pos rfl)
            (hsq.right.colours_keep Y₀) (fun e => (m e).out) ψ))) :
    Θ' ∘ₗ h.partSum k (Y₀ ∘ j) x = (∑ p, hsq.tubeSwap k Y₀ x p) ∘ₗ Θ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M.OrdEdge := Subtype.finite
  let _ : Fintype (Extension k h x) := Fintype.ofFinite _
  let pr : Extension k h x → Extension k h₀ x × SimpleClass C := fun ℓ =>
    (⟨fun s => ℓ.1 (pE s), fun s => (congrArg ℓ.1 (hsq.edge_inner s)).trans (ℓ.2 s)⟩,
      h.firstLabels ℓ.1 (em (Sum.inr PUnit.unit)))
  rw [h.partSum_eq_sum_faceSwap k (Y₀ ∘ j) hk x, ← Fintype.sum_fiberwise pr]
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (comp_sum_faceSwap_eq k (P := Pl)
    hsq.left.isBand hsq.right.isBand hsq.left.isMerged
    hsq.right.isMerged hsq.left.orientation_eq hsq.right.orientation_eq
    (G := KR.OrdTriangle ⊕ ι) (G₁ := {c : KR₀.OrdTriangle ⊕ ι₀ // c ≠ Sum.inr b})
    (eG := h.keptCell hk) (eA := h.partCell) (eG₁ := tubeKept b hk₀)
    (eA₁ := tubePart b h₀) (eG' := h.keptCell' hk) (eA' := h.partCell')
    (eG₁' := tubeKept' b hk₀) (eA₁' := tubePart' b h₀)
    ⟨fun i => ⟨Sum.inl (cellR i), rfl, rfl⟩, fun c => ?_,
      fun t => ⟨fun he => Sum.inl_ne_inr (congrArg Subtype.val he), hsq.keep_part t⟩,
      fun t => ⟨fun he => Sum.inl_ne_inr (congrArg Subtype.val he), hsq.keep_part' t⟩⟩
    (h.bijective_cell hk) (h.bijective_cell' hk) (bijective_tube b hk₀) (bijective_tube' b hk₀)
    (if_pos rfl) (if_pos rfl) (hsq.left.colours_keep Y₀) (hsq.right.colours_keep Y₀)
    (fun _ => rfl) (fun _ => rfl) hsq.orientation_band Θ Θ' _ _ hΘ hΘ'
    (fun ℓ : {ℓ : Extension k h x // pr ℓ = p} => h.firstLabels ℓ.1.1)
    (fun ℓ => h.secondLabels ℓ.1.1)
    (Sum.elim (h₀.firstLabels p.1.1) fun _ => p.2) (Sum.elim (h₀.secondLabels p.1.1) fun _ => p.2)
    (fun ℓ s => ?_) (fun ℓ s => ?_) (fun ℓ ℓ' he => ?_) (fun m hm => ?_) (fun ℓ => ?_)
    (fun ℓ y => congrArg ℓ.1.1 (hsq.edge_band y))
    (fun ℓ => h.cellWord_keptCell (Y₀ ∘ j) hk ℓ.1.1) (hsq.cellWord_tubeKept k Y₀ x p)
    (fun ℓ t => LinearMap.proj (h.partState k x ℓ.1.2 t) ∘ₗ
      T.triangleCoordinates k (h.firstLabels ℓ.1.1) _)
    (fun ℓ t => T'.triangleStateVector k (h.secondLabels ℓ.1.1) _ (h.partState' k x ℓ.1.2 t))
    _ _ (fun ℓ t he χ => ?_) (fun ℓ t he => ?_)) u)
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    rfl
  · obtain ⟨c | d, hc⟩ := c
    · obtain ⟨t₁, ht, ht'⟩ := hsq.keep_kept c
      exact Or.inr ⟨fun he => Sum.inl_ne_inr (congrArg Subtype.val he),
        fun he => Sum.inl_ne_inr (congrArg Subtype.val he), Sum.inl t₁, ht.symm, ht'.symm⟩
    · rcases hsq.left.disc_cases d with rfl | rfl | ⟨c, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl hc
      · exact Or.inr
          ⟨fun he => (hsq.left.disc_ne c).1 (Sum.inr_injective (congrArg Subtype.val he)),
          fun he => (hsq.left.disc_ne c).1 (Sum.inr_injective (congrArg Subtype.val he)),
          Sum.inr c, (hsq.left.keep_disc c).symm, (hsq.right.keep_disc c).symm⟩
  · obtain ⟨ℓ, rfl⟩ := ℓ
    rcases s with s | ⟨⟩
    exacts [congrArg ℓ.1 (hsq.edge_left s), rfl]
  · obtain ⟨ℓ, rfl⟩ := ℓ
    rcases s with s | ⟨⟩
    exacts [congrArg ℓ.1 (hsq.edge_right s), congrArg ℓ.1 hsq.edge_cut.symm]
  · refine Subtype.ext (Subtype.ext (funext fun s => ?_))
    rcases h.source_pushout.mem_range_edge s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    exacts [congrFun he u, (ℓ.1.2 u).trans (ℓ'.1.2 u).symm]
  · let ℓ : M.OrdEdge → SimpleClass C := fun s =>
      if hs : s ∈ Set.range pE then p.1.1 hs.choose
      else m ((hsq.mem_range_edge s).resolve_left hs).choose
    have hℓ₀ : ∀ s, ℓ (pE s) = p.1.1 s := fun s => by
      show dite _ _ _ = _
      rw [dif_pos ⟨s, rfl⟩]
      exact congrArg p.1.1 (hsq.injective (Exists.choose_spec (⟨s, rfl⟩ : pE s ∈ Set.range pE)))
    have hm₀ : ∀ u, ℓ (h.source_pushout.inlEdge u) = m u := fun u => by
      by_cases hu : h.source_pushout.inlEdge u ∈ Set.range pE
      · obtain ⟨s₀, hs₀⟩ := hu
        obtain ⟨s', rfl, hs'⟩ := hsq.eq_em_of_mem_range hs₀.symm
        rw [← hs₀, hℓ₀, hm (Sum.inl s'), ← hs']
        rfl
      · show dite _ _ _ = _
        rw [dif_neg hu]
        exact congrArg m (mapEdge_injective _ _ _
          ((hsq.mem_range_edge (h.source_pushout.inlEdge u)).resolve_left hu).choose_spec)
    exact ⟨⟨⟨ℓ, fun s => by rw [← hsq.edge_inner, hℓ₀]; exact p.1.2 s⟩,
      Prod.ext (Subtype.ext (funext hℓ₀)) ((hm₀ _).trans (hm (Sum.inr PUnit.unit)))⟩,
      funext hm₀⟩
  · exact congrArg List.prod (List.map_congr_left fun q _ =>
      congrArg (fun s => ρ (ℓ.1.1 s)) (hsq.edge_band q.1))
  · obtain ⟨ℓ, rfl⟩ := ℓ
    refine Eq.trans ?_ (hsq.coordinate_part k Y₀ x ℓ (pr ℓ).1 t
      (he.trans (hsq.cellWord_tubePart k Y₀ x (pr ℓ) t)) χ)
    exact congrArg (⇑(LinearMap.proj (h₀.partState k x (pr ℓ).1.2 t) ∘ₗ
      U.triangleCoordinates k (h₀.firstLabels (pr ℓ).1.1) _))
      ((Category.assoc _ _ _).trans (congrArg (χ ≫ ·) (eqToHom_trans _ _)))
  · obtain ⟨ℓ, rfl⟩ := ℓ
    rw [← hsq.stateVector_part k Y₀ x ℓ (pr ℓ).1 t
      (he.trans (hsq.cellWord_tubePart' k Y₀ x (pr ℓ) t).symm)]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm

omit [Fintype KS.OrdTriangle] x in
open Classical in
/-- **The square of a band:** maps that the merging of the band takes to the tube intertwine the
maps of the two replacements. -/
theorem partialMap_comp_eq
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (Θ : T.space k (Y₀ ∘ j) →ₗ[k] StringNet.extendedStateSpace k C
      (tubeMap U.toMap U.base hsq.left.ne) (tubeOrientation U.base U.orientation hsq.left.ne)
      (tubeBase U.toMap U.base hsq.left.ne) (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)))
    (Θ' : T'.space k (Y₀ ∘ j) →ₗ[k] StringNet.extendedStateSpace k C
      (tubeMap U'.toMap U'.base hsq.right.ne)
      (tubeOrientation U'.base U'.orientation hsq.right.ne)
      (tubeBase U'.toMap U'.base hsq.right.ne)
      (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀)))
    (hΘ : ∀ m ψ, Θ (discLabelIncl k T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) m
        (PiTensorProduct.tprod k ψ)) =
      (Pl.spokes.map fun p => ρ (m (T.toMap.edge (emb p.1)))).prod •
        discLabelIncl k (tubeMap U.toMap U.base hsq.left.ne)
          (tubeOrientation U.base U.orientation hsq.left.ne) (tubeBase U.toMap U.base hsq.left.ne)
          (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) (fun e => m (em e))
          (PiTensorProduct.tprod k (MergePlan.mergedVertices hsq.left.orientation_eq
            hsq.left.isBand hsq.left.isMerged (T.colours (Y₀ ∘ j)) (if_pos rfl)
            (hsq.left.colours_keep Y₀) (fun e => (m e).out) ψ)))
    (hΘ' : ∀ m ψ, Θ' (discLabelIncl k T'.toMap T'.orientation T'.base (T'.colours (Y₀ ∘ j)) m
        (PiTensorProduct.tprod k ψ)) =
      (Pl.spokes.map fun p => ρ (m (T'.toMap.edge (emb' p.1)))).prod •
        discLabelIncl k (tubeMap U'.toMap U'.base hsq.right.ne)
          (tubeOrientation U'.base U'.orientation hsq.right.ne)
          (tubeBase U'.toMap U'.base hsq.right.ne)
          (tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀)) (fun e => m (em' e))
          (PiTensorProduct.tprod k (MergePlan.mergedVertices hsq.right.orientation_eq
            hsq.right.isBand hsq.right.isMerged (T'.colours (Y₀ ∘ j)) (if_pos rfl)
            (hsq.right.colours_keep Y₀) (fun e => (m e).out) ψ)))
    (hinj : Function.Injective Θ')
    (G : U.space k Y₀ →ₗ[k] T.space k (Y₀ ∘ j)) (G' : U'.space k Y₀ →ₗ[k] T'.space k (Y₀ ∘ j))
    (hG : Θ ∘ₗ G = tubeInsertion k U.orientation hsq.left.ne (U.colours Y₀) rfl rfl π ρ)
    (hG' : Θ' ∘ₗ G' = tubeInsertion k U'.orientation hsq.right.ne (U'.colours Y₀) rfl rfl π ρ) :
    h.partialMap k (Y₀ ∘ j) r D ∘ₗ G = G' ∘ₗ h₀.partialMap k Y₀ r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite M₀.OrdEdge := Subtype.finite
  have : Finite LW.OrdEdge := Subtype.finite
  have : Finite LW.OrdTriangle := Subtype.finite
  have : Finite KS.OrdTriangle := Subtype.finite
  let _ : Fintype KS.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C LW) := Fintype.ofFinite _
  let _ : ∀ x : LabelledState k C LW, Fintype (Extension k h₀ x × SimpleClass C) := fun _ =>
    Fintype.ofFinite _
  refine LinearMap.ext fun u => hinj ?_
  simp only [LinearMap.comp_apply, h.partialMap_eq_sum k (Y₀ ∘ j) r D,
    h₀.partialMap_eq_sum k Y₀ r D, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ • ·) ?_
  refine (LinearMap.congr_fun (hsq.merge_comp_partSum k Y₀ x ρ Θ Θ' hΘ hΘ') (G u)).trans ?_
  refine ((congrArg _ (LinearMap.congr_fun hG u)).trans
    (LinearMap.congr_fun (hsq.tubeInsertion_comp_partSum k Y₀ x π ρ) u).symm).trans ?_
  exact (LinearMap.congr_fun hG' _).symm

end IsBandSquare

end TuraevViro.Excision
