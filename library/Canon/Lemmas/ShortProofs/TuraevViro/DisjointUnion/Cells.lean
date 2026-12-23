/-
A cell decomposition inside a larger one.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Dressing
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The cells of a part of a surface

A closed surface which is a union of components contains the cell decomposition of each part:
injective maps of darts, vertices, edges and 2-cells that commute with the structure of the
combinatorial maps, with the orientations of the edges and with the first sides.  The words of
the 2-cells of a part, its loop colours and the dressed vertices are those of the whole.

## Main definitions

* `ShortProofs.TuraevViro.CellEmbedding`: the maps of a part into the whole.
* `ShortProofs.TuraevViro.CellEmbedding.factorMap`: the identification of the spaces of a
  2-cell.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.loopColour_eq`: loop colours agree.
* `ShortProofs.TuraevViro.CellEmbedding.discCornerVertex_map`: dressed vertices agree.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {D₁ V₁ E₁ F₁ D V E F : Type t} [Finite D₁] [Finite D]

/-- The cell decomposition `M₁` as a part of `M`, orientations of edges and first sides
included. -/
structure CellEmbedding (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (o₁ : Orientation M₁)
    (base₁ : F₁ → D₁) (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D) where
  /-- The darts of the part. -/
  dart : D₁ → D
  /-- The vertices of the part. -/
  vert : V₁ → V
  /-- The edges of the part. -/
  edge : E₁ → E
  /-- The 2-cells of the part. -/
  face : F₁ → F
  dart_injective : Function.Injective dart
  map_rot : ∀ d, dart (M₁.rot d) = M.rot (dart d)
  map_flip : ∀ d, dart (M₁.flip d) = M.flip (dart d)
  map_vert : ∀ d, vert (M₁.vert d) = M.vert (dart d)
  map_edge : ∀ d, edge (M₁.edge d) = M.edge (dart d)
  map_base : ∀ f, dart (base₁ f) = base (face f)
  map_orientation : ∀ d, o₁.1 d = o.1 (dart d)

namespace CellEmbedding

variable {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
  {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
  (ι : CellEmbedding M₁ o₁ base₁ M o base)

/-- The next side of a 2-cell of the part is the next side in the whole. -/
theorem map_next (d : D₁) :
    ι.dart ((M₁.rot⁻¹ * M₁.flip) d) = (M.rot⁻¹ * M.flip) (ι.dart d) := by
  apply M.rot.injective
  rw [← ι.map_rot]
  simp [ι.map_flip]

/-- A dart of the part comes back after as many steps as in the whole. -/
theorem minimalPeriod_eq (d : D₁) {d' : D} (h : ι.dart d = d') :
    Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) d =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d' := by
  subst h
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  show (⇑(M₁.rot⁻¹ * M₁.flip))^[n] d = d ↔ (⇑(M.rot⁻¹ * M.flip))^[n] (ι.dart d) = ι.dart d
  rw [← iterate_eq (φ := ι.dart) ι.map_next n d _ rfl]
  exact ι.dart_injective.eq_iff.symm

/-- The sides of a 2-cell of the part are its sides in the whole. -/
theorem walk_map (f : F₁) : (walk M₁ (base₁ f)).map ι.dart = walk M (base (ι.face f)) := by
  show List.map ι.dart (List.iterate _ _ _) = List.iterate _ _ _
  rw [map_iterate_eq (φ := ι.dart) ι.map_next _ _ _ (ι.map_base f),
    ι.minimalPeriod_eq _ (ι.map_base f)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X₁ : E₁ → C} {X : E → C} (hX : ∀ e, X₁ e = X (ι.edge e))

include hX in
/-- The strand across a dart of the part has the colour of its image. -/
theorem leg_eq (d : D₁) : leg M₁ o₁ X₁ d = leg M o X (ι.dart d) := by
  simp only [leg, hX, ι.map_edge, ι.map_orientation]

include hX in
/-- A 2-cell of the part has the word of its image. -/
theorem boundaryWord_eq (f : F₁) :
    boundaryWord M₁ o₁ base₁ X₁ f = boundaryWord M o base X (ι.face f) :=
  listObj_eq_of_map (ι.leg_eq hX) (ι.walk_map f)

variable {Y₁ : F₁ → Option (Center C)} {Y : F → Option (Center C)}
  (hY : ∀ f, Y₁ f = Y (ι.face f))

include hX hY in
/-- A coloured 2-cell of the part has the word of its image. -/
theorem discWord_eq (f : F₁) :
    discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f) =
      discWord (Y (ι.face f)) (boundaryWord M o base X (ι.face f)) := by
  rw [hY, ι.boundaryWord_eq hX]

/-- The vectors of a 2-cell of the part as vectors of its image. -/
def factorMap (k : Type w) [Field k] [Preadditive C] [Linear k C] (f : F₁) :
    (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f)) →ₗ[k]
      (𝟙_ C ⟶ discWord (Y (ι.face f)) (boundaryWord M o base X (ι.face f))) :=
  Linear.rightComp k (𝟙_ C) (eqToHom (ι.discWord_eq hX hY f))

/-- The identification of the spaces of a 2-cell is bijective. -/
theorem bijective_factorMap (k : Type w) [Field k] [Preadditive C] [Linear k C] (f : F₁) :
    Function.Bijective (ι.factorMap hX hY k f) :=
  (eqToIso (ι.discWord_eq hX hY f)).homToEquiv.bijective

/-- The positive dart of an edge of the part is that of its image. -/
theorem posDart_map (e : E₁) : posDart M o (ι.edge e) = ι.dart (posDart M₁ o₁ e) := by
  obtain ⟨d, rfl⟩ := M₁.edge_surjective e
  rw [ι.map_edge]
  rcases Bool.eq_false_or_eq_true (o₁.1 d) with h | h
  · rw [posDart_edge_of_pos M₁ o₁ h,
      posDart_edge_of_pos M o ((ι.map_orientation d).symm.trans h)]
  · rw [posDart_edge_of_neg M₁ o₁ h,
      posDart_edge_of_neg M o ((ι.map_orientation d).symm.trans h), ι.map_flip]

/-- A morphism of words respects equalities of the words, behind the leg of a disc. -/
theorem discMap_congr {C : Type u} [Category.{v} C] [MonoidalCategory C] :
    ∀ (y : Option (Center C)) {W₀ W W'₀ W' : C} (hW : W₀ = W) (hW' : W'₀ = W')
      (g₀ : W₀ ⟶ W'₀) (g : W ⟶ W'), g₀ ≫ eqToHom hW' = eqToHom hW ≫ g →
      discMap y g₀ ≫ eqToHom (congrArg (discWord y) hW') =
        eqToHom (congrArg (discWord y) hW) ≫ discMap y g := by
  intro y W₀ W W'₀ W' hW hW' g₀ g hg
  subst hW hW'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg ⊢
  rw [hg]

variable [PivotalCategoryB C] {a₁ : V₁ → C} {a : V → C} (ha : ∀ v, a₁ v = a (ι.vert v))

include hX ha in
omit [PivotalCategoryB C] in
/-- The colour of a strand with its loops is that of its image. -/
theorem loopColour_eq (e : E₁) :
    loopColour o₁ a₁ X₁ e = loopColour o a X (ι.edge e) := by
  rw [loopColour, loopColour, ι.posDart_map, ha, ha, hX, ι.map_vert, ι.map_vert, ι.map_next]

include hX ha in
omit [PivotalCategoryB C] in
/-- A leg of the part between its two loops is that of its image. -/
theorem dressedLeg_map_eq (d : D₁) :
    (((a₁ (M₁.vert d))ᘁ ⊗ leg M₁ o₁ X₁ d) ⊗ a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)) : C) =
      ((a (M.vert (ι.dart d)))ᘁ ⊗ leg M o X (ι.dart d)) ⊗
        a (M.vert ((M.rot⁻¹ * M.flip) (ι.dart d))) := by
  rw [ι.leg_eq hX, ha, ha, ι.map_vert, ι.map_vert, ι.map_next]

include hX ha in
/-- A leg with loops becomes the leg of the graph with loops as in the whole. -/
theorem loopConv_map (d : D₁) :
    loopConv o₁ a₁ X₁ d ≫ eqToHom (ι.leg_eq (ι.loopColour_eq hX ha) d) =
      eqToHom (ι.dressedLeg_map_eq hX ha d) ≫ loopConv o a X (ι.dart d) := by
  have hZ : X₁ (M₁.edge d) = X (M.edge (ι.dart d)) := by rw [hX, ι.map_edge]
  have hT : a₁ (M₁.vert d) = a (M.vert (ι.dart d)) := by rw [ha, ι.map_vert]
  have hH : a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)) =
      a (M.vert ((M.rot⁻¹ * M.flip) (ι.dart d))) := by rw [ha, ι.map_vert, ι.map_next]
  have hneg : ∀ {T₀ T Z₀ Z H₀ H : C} (_ : T₀ = T) (_ : Z₀ = Z) (_ : H₀ = H)
      (h' : ((((H₀ᘁ : C) ⊗ Z₀) ⊗ T₀)ᘁ : C) = (((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ)
      (h : (((T₀ᘁ : C) ⊗ (Z₀ᘁ : C)) ⊗ H₀ : C) = ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H),
      negConv T₀ Z₀ H₀ ≫ eqToHom h' = eqToHom h ≫ negConv T Z H := by
    rintro T₀ T Z₀ Z H₀ H rfl rfl rfl h' h
    simp
  have key : ∀ (b₁ b : Bool), b₁ = b → ∀ (h₁ : o₁.1 d = b₁) (h : o.1 (ι.dart d) = b)
      (hP : (((a₁ (M₁.vert d))ᘁ ⊗ signed b₁ (X₁ (M₁.edge d))) ⊗
          a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)) : C) =
        ((a (M.vert (ι.dart d)))ᘁ ⊗ signed b (X (M.edge (ι.dart d)))) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (ι.dart d))))
      (hQ : signed b₁ (loopColour o₁ a₁ X₁ (M₁.edge d)) =
        signed b (loopColour o a X (M.edge (ι.dart d)))),
      loopConvAux o₁ a₁ X₁ d b₁ h₁ ≫ eqToHom hQ =
        eqToHom hP ≫ loopConvAux o a X (ι.dart d) b h := by
    rintro b₁ b rfl h₁ h hP hQ
    cases b₁ with
    | true =>
      simp only [loopConvAux]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    | false =>
      have hmove : ∀ {P₀ Q₀ P Q R₀ R : C} (f : P₀ ⟶ Q₀) (g : P ⟶ Q) (hPP : P₀ = P)
          (hQQ : Q₀ = Q) (h₁ : Q₀ = R₀) (hR : R₀ = R) (h₂ : Q = R),
          f ≫ eqToHom hQQ = eqToHom hPP ≫ g →
            (f ≫ eqToHom h₁) ≫ eqToHom hR = eqToHom hPP ≫ g ≫ eqToHom h₂ := by
        intro P₀ Q₀ P Q R₀ R f g hPP hQQ h₁ hR h₂ hfg
        subst hPP hQQ h₁ hR
        simpa using hfg
      exact hmove _ _ hP _ _ hQ _ (hneg hT hZ hH (by rw [hT, hZ, hH]) hP)
  exact key _ _ (ι.map_orientation d) rfl rfl _ _

include hX ha in
/-- **The dressed vertex of a 2-cell of the part is that of its image.** -/
theorem discCornerVertex_map (f : F₁) (y : Option (Center C))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M₁ o₁ base₁ X₁ f)) :
    discCornerVertex o₁ base₁ a₁ X₁ f y ψ ≫
        eqToHom (congrArg (discWord y) (ι.boundaryWord_eq (ι.loopColour_eq hX ha) f)) =
      discCornerVertex o base a X (ι.face f) y
        (ψ ≫ eqToHom (congrArg (discWord y) (ι.boundaryWord_eq hX f))) := by
  have hA : ∀ d, leg M₁ o₁ X₁ d = leg M o X (ι.dart d) := ι.leg_eq hX
  have hP : ∀ d, ((a₁ (M₁.vert d))ᘁ : C) = (a (M.vert (ι.dart d)))ᘁ := fun d => by
    rw [ha, ι.map_vert]
  have hS : ∀ d, a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)) =
      a (M.vert ((M.rot⁻¹ * M.flip) (ι.dart d))) := fun d => by
    rw [ha, ι.map_vert, ι.map_next]
  have hη : ∀ {G₀ G : C}, G₀ = G → ∀ h : (G₀ ⊗ (G₀ᘁ : C)) = G ⊗ (Gᘁ : C),
      η_ G₀ (G₀ᘁ : C) ≫ eqToHom h = η_ G (Gᘁ : C) := by
    rintro G₀ G rfl h
    simp
  have key : ∀ (n : ℕ) (i : D₁) (hi : (⇑(M₁.rot⁻¹ * M₁.flip))^[n] i = i) (j : D)
      (hij : ι.dart i = j) (m : ℕ) (_ : n = m) (hj : (⇑(M.rot⁻¹ * M.flip))^[m] j = j)
      (hw : (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) i n).map ι.dart =
        List.iterate (⇑(M.rot⁻¹ * M.flip)) j m)
      (φ : 𝟙_ C ⟶ discWord y (listObj (leg M₁ o₁ X₁)
        (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) i n))),
      (discDressWord (A := leg M₁ o₁ X₁) (P := fun d => (a₁ (M₁.vert d))ᘁ)
          (S := fun d => a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) (⇑(M₁.rot⁻¹ * M₁.flip))
          (fun d => η_ (a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) _) n i
          (pivotalCoevaluation (a₁ (M₁.vert i)))
          (eqToHom (congrArg (fun x => (a₁ (M₁.vert x))ᘁ ⊗ a₁ (M₁.vert i)) hi) ≫
            ε_ (a₁ (M₁.vert i)) ((a₁ (M₁.vert i))ᘁ)) y φ ≫
        discMap y (listMap (loopConv o₁ a₁ X₁) _)) ≫
          eqToHom (congrArg (discWord y)
            (listObj_eq_of_map (ι.leg_eq (ι.loopColour_eq hX ha)) hw)) =
      discDressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
          (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) m j
          (pivotalCoevaluation (a (M.vert j)))
          (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert j)) hj) ≫
            ε_ (a (M.vert j)) ((a (M.vert j))ᘁ)) y
          (φ ≫ eqToHom (congrArg (discWord y) (listObj_eq_of_map hA hw))) ≫
        discMap y (listMap (loopConv o a X) _) := by
    intro n i hi j hij m hnm hj hw φ
    subst hij hnm
    have hG : a₁ (M₁.vert i) = a (M.vert (ι.dart i)) := by rw [ha, ι.map_vert]
    have hcl : ∀ {G₀ G : C}, G₀ = G → ∀ h : ((G₀ᘁ : C) ⊗ G₀) = (Gᘁ : C) ⊗ G,
        pivotalCoevaluation G₀ ≫ eqToHom h = pivotalCoevaluation G := by
      rintro G₀ G rfl h
      simp
    have hε : ∀ {G₀ G : C}, G₀ = G → ∀ h : ((G₀ᘁ : C) ⊗ G₀) = (Gᘁ : C) ⊗ G,
        ε_ G₀ (G₀ᘁ : C) = eqToHom h ≫ ε_ G (Gᘁ : C) := by
      rintro G₀ G rfl h
      simp
    rw [Category.assoc, discMap_congr y (listObj_eq_of_map
        (P := fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
        (ι.dressedLeg_map_eq hX ha) hw) _ _ _
      (listMap_comp_eqToHom (ι.dressedLeg_map_eq hX ha) (ι.leg_eq (ι.loopColour_eq hX ha)) _ _
        (ι.loopConv_map hX ha) hw), ← Category.assoc]
    refine congrArg (· ≫ _) (discDressWord_map (φ := ι.dart) ι.map_next hA hP hS
      (fun d => hη (hS d) _) n i (ι.dart i) rfl hG _ _ (hcl hG _) _ _ ?_ y φ)
    rw [hε hG (by rw [hG]), eqToHom_trans_assoc, eqToHom_trans_assoc]
  exact key _ (base₁ f) Function.iterate_minimalPeriod (base (ι.face f)) (ι.map_base f) _
    (ι.minimalPeriod_eq _ (ι.map_base f)) Function.iterate_minimalPeriod (ι.walk_map f) ψ

end CellEmbedding

end ShortProofs.TuraevViro
