import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.ConnectionOfTransport

/-!
# Morphisms of local systems of rank one are horizontal maps of lines

A map of torsors of the multiplicative group over `X ◁ h` commutes with connections along `X` if
and only if the map of lines is horizontal for the connections on the lines.

## Main results

* `AlgebraicGeometry.SchemeTorsor.commutes_iff_transport`: commuting through the transports.
* `AlgebraicGeometry.SchemeTorsor.commutes_iff_isHorizontal`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  DerivedGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- A map of torsors commutes with connections if and only if it carries the one transport to
the other. -/
theorem commutes_iff_transport {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S T : Over B}
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)} {Q : SchemeTorsor G (X ⊗ T)} {h : T ⟶ S}
    (m : MapOver (X ◁ h) Q P) (c : P.ConnectionAlongFst) (c' : Q.ConnectionAlongFst) :
    m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) c'.iso c.iso ↔
      (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
        (whisker_exchange (firstFst X) h)).hom ≫ c.transport.hom = c'.transport.hom ≫ m.hom := by
  rw [transport_hom_eq, transport_hom_eq, MapOver.Commutes, Category.assoc]
  have hinv : ∀ {Z : Over B} {A A' : SchemeTorsor G Z} (i : A ≅ A'),
      i.hom.hom ≫ i.inv.hom = 𝟙 _ ∧ i.inv.hom ≫ i.hom.hom = 𝟙 _ := fun i =>
    ⟨by rw [← comp_hom, i.hom_inv_id, id_hom], by rw [← comp_hom, i.inv_hom_id, id_hom]⟩
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [← MapOver.pulledBack_fst m (firstSnd X ▷ T) (firstSnd X ▷ S) _
      (whisker_exchange (firstSnd X) h)]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine (Category.id_comp _).symm.trans ?_
    rw [← (hinv c'.iso).2, Category.assoc, reassoc_of% e, (hinv c.iso).1, Category.comp_id]
  · have key : (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
          (whisker_exchange (firstFst X) h)).hom ≫ c.iso.inv.hom =
        c'.iso.inv.hom ≫ (m.pulledBack (firstSnd X ▷ T) (firstSnd X ▷ S) (firstOver X ◁ h)
          (whisker_exchange (firstSnd X) h)).hom := by
      refine (P.isPullback_pullbackFst (firstSnd X ▷ S)).hom_ext ?_ ?_
      · simp only [Category.assoc, MapOver.pulledBack_fst]
        exact e
      · simp only [Category.assoc, SchemeTorsor.Hom.hom_proj, MapOver.pulledBack_proj,
          SchemeTorsor.Hom.hom_proj_assoc]
    refine (Category.comp_id _).symm.trans ?_
    rw [← (hinv c.iso).2, Category.assoc, reassoc_of% key, ← Category.assoc,
      (hinv c'.iso).1, Category.id_comp]

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k] {X S T : Over (Spec (CommRingCat.of k))} {h : T ⟶ S}

/-- The base change of the part over a domain in `X` lies over it. -/
theorem preimage_whiskerLeft_le {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U) :
    (X ◁ h).left ⁻¹ᵁ W ≤ (SemiCartesianMonoidalCategory.fst X T).left ⁻¹ᵁ U := by
  rw [← whiskerLeft_fst X h]
  exact (X ◁ h).left.preimage_mono hW

variable [IsSeparated X.hom] {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T)} (m : MapOver (X ◁ h) Q P)

omit [IsSeparated X.hom] in
/-- The inverse image on the whole preimage is the comparison of lines. -/
theorem pullLine_eq_app {W : (X ⊗ S).left.Opens} (s : Γ(P.characterLine, W)) :
    pullLine m le_rfl s = (bundleComparison m (FDComod.character k (1 : ℤ))).app W s :=
  Scheme.Modules.res_self (M := Q.characterLine) _

omit [IsSeparated X.hom] in
/-- The neighbourhood of the base change lies over that of the base. -/
theorem preimage_firstFst_whiskerLeft (W : (X ⊗ S).left.Opens) :
    (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ W ≤
      (firstOver X ◁ h).left ⁻¹ᵁ (firstFst X ▷ S).left ⁻¹ᵁ W := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left,
    ← Over.comp_left, whisker_exchange]

omit [IsSeparated X.hom] in
/-- Base change of a plain inverse image. -/
theorem pullLine_pulledBack_plainSection {W : (X ⊗ S).left.Opens} (s : Γ(P.characterLine, W)) :
    pullLine (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
        (whisker_exchange (firstFst X) h)) (preimage_firstFst_whiskerLeft W) (plainSection s) =
      plainSection (pullLine m le_rfl s) := by
  rw [← pullLine_compOver (MapOver.ofPullback Q (firstFst X ▷ T)) m
      (f' := firstOver X ◁ h ≫ firstFst X ▷ S) (whisker_exchange (firstFst X) h).symm le_rfl
      le_rfl (preimage_firstFst_whiskerLeft W),
    ← pullLine_compOver _ (MapOver.ofPullback P (firstFst X ▷ S))
      (f' := firstOver X ◁ h ≫ firstFst X ▷ S) rfl le_rfl (preimage_firstFst_whiskerLeft W)
      (preimage_firstFst_whiskerLeft W)]
  exact pullLine_congr (MapOver.pulledBack_fst m _ _ _ _) _ _ s

variable {V : X.left.Opens} (b : CoordinateSystem k Γ(X.left, V) (Fin 1))

/-- **The forms of a chart are compatible with base change.** -/
theorem pullSection_chartForm {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) :
    ClassicalLanglands.pullSection (firstOver X ◁ h) (preimage_firstFst_whiskerLeft W)
        (chartForm b hW) =
      chartForm b (preimage_whiskerLeft_le (h := h) hW) := by
  have e : ∀ (q : firstOver X ⊗ S ⟶ X ⊗ S) (q' : firstOver X ⊗ T ⟶ X ⊗ T)
      (_ : firstOver X ◁ h ≫ q = q' ≫ X ◁ h)
      (h₁ : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ W)
      (h₂ : (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ W ≤ q'.left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ W),
      ClassicalLanglands.pullSection (firstOver X ◁ h) (preimage_firstFst_whiskerLeft W)
          (ClassicalLanglands.pullSection q h₁
            (ClassicalLanglands.pullSection (SemiCartesianMonoidalCategory.fst X S) hW (b.coord 0)))
            =
        ClassicalLanglands.pullSection q' h₂ (ClassicalLanglands.pullSection
          (SemiCartesianMonoidalCategory.fst X T)
          (preimage_whiskerLeft_le (h := h) hW) (b.coord 0)) := by
    intro q q' hq h₁ h₂
    have h₃ : (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ W ≤
        (q' ≫ X ◁ h).left ⁻¹ᵁ W := by
      rw [Over.comp_left, Scheme.Hom.comp_preimage]
      exact h₂
    rw [ClassicalLanglands.pullSection_comp (firstOver X ◁ h) q hq h₁ _ h₃,
      ← ClassicalLanglands.pullSection_comp q' (X ◁ h) rfl le_rfl h₂ h₃,
      ClassicalLanglands.pullSection_comp (X ◁ h) (SemiCartesianMonoidalCategory.fst X S)
        (whiskerLeft_fst X h) hW le_rfl
        (preimage_whiskerLeft_le (h := h) hW)]
  rw [chartForm, chartForm, map_sub,
    e _ _ (whisker_exchange (firstSnd X) h) (preimage_firstSnd_whisker W)
      (preimage_firstSnd_whisker _),
    e _ _ (whisker_exchange (firstFst X) h) le_rfl le_rfl]

omit [IsSeparated X.hom] in
/-- The values on a coordinate are compatible with base change. -/
theorem pullSection_coordinateValue {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
    (hU : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) (θ : vectorFields X U) :
    ClassicalLanglands.pullSection (X ◁ h) le_rfl (coordinateValue b hU hW θ) =
      coordinateValue b (preimage_whiskerLeft_le (h := h) hU) (preimage_whiskerLeft_le hW) θ := by
  rw [coordinateValue_apply, coordinateValue_apply]
  exact ClassicalLanglands.pullSection_comp (X ◁ h) (SemiCartesianMonoidalCategory.fst X S)
    (whiskerLeft_fst X h) _ le_rfl _ _

variable [CharZero k]
    {C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
       (SemiCartesianMonoidalCategory.snd X S) P.characterLine}
  {C' : ConnectionAlong (SemiCartesianMonoidalCategory.fst X T)
     (SemiCartesianMonoidalCategory.snd X T) Q.characterLine} {c : P.ConnectionAlongFst}
  {c' : Q.ConnectionAlongFst} (hC : IsTransportConnection C c.transport)
  (hC' : IsTransportConnection C' c'.transport) (hV : IsAffineOpen V)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hC hC' in
/-- The two transports agree on a section over a chart if and only if the derivatives do. -/
theorem pullLine_transport_eq_iff {W : (X ⊗ S).left.Opens}
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V)
    (s : Γ(P.characterLine, W)) :
    pullLine (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
          (whisker_exchange (firstFst X) h)) (preimage_firstFst_whiskerLeft W)
        (movedSection c.transport s) = movedSection c'.transport (pullLine m le_rfl s) ↔
      pullLine m le_rfl (C.act hW (coordinateField hV b le_rfl 0) s) =
        C'.act (preimage_whiskerLeft_le (h := h) hW) (coordinateField hV b le_rfl 0)
          (pullLine m le_rfl s) := by
  rw [hC V hV b W hW s, hC' V hV b _ (preimage_whiskerLeft_le (h := h) hW) (pullLine m le_rfl s),
    connectionSection, connectionSection, map_add, pullLine_smul, pullSection_chartForm,
    pullLine_pulledBack_plainSection, pullLine_pulledBack_plainSection, add_right_inj]
  exact ⟨eq_of_chartForm_smul_plainSection_eq hV b (preimage_whiskerLeft_le hW),
    fun e => by rw [e]⟩

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hC hC' hV in
/-- A map commuting with the connections carries the one action to the other over a chart. -/
theorem pullLine_act_of_comp_eq
    (e : (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
      (whisker_exchange (firstFst X) h)).hom ≫ c.transport.hom = c'.transport.hom ≫ m.hom)
    (b : CoordinateSystem k Γ(X.left, V) (Fin 1))
    {U : X.left.Opens} {W : (X ⊗ S).left.Opens}
    (hU : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ V) (θ : vectorFields X U)
    (s : Γ(P.characterLine, W)) :
    pullLine m le_rfl (C.act hU θ s) =
      C'.act (preimage_whiskerLeft_le (h := h) hU) θ (pullLine m le_rfl s) := by
  rw [act_eq_coordinateValue_smul b hV C hU hW, pullLine_smul,
    act_eq_coordinateValue_smul b hV C' (preimage_whiskerLeft_le (h := h) hU)
      (preimage_whiskerLeft_le hW), pullSection_coordinateValue]
  refine congrArg (_ • ·) ((pullLine_transport_eq_iff m b hC hC' hV hW s).1 ?_)
  have hle : (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ W ≤
      (firstOver X ◁ h ≫ firstSnd X ▷ S).left ⁻¹ᵁ W :=
    (preimage_firstFst_whiskerLeft W).trans
      ((firstOver X ◁ h).left.preimage_mono (preimage_firstSnd_whisker W))
  rw [← pullLine_compOver _ c.transport (f' := firstOver X ◁ h ≫ firstSnd X ▷ S) rfl
      (preimage_firstSnd_whisker W) (preimage_firstFst_whiskerLeft W) hle,
    ← pullLine_compOver c'.transport m (f' := firstOver X ◁ h ≫ firstSnd X ▷ S)
      (whisker_exchange (firstSnd X) h).symm le_rfl (preimage_firstSnd_whisker _) hle]
  exact pullLine_congr e _ _ s

variable [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hC hC' in
/-- **A map of torsors commutes with connections if and only if the map of lines is
horizontal.** -/
theorem commutes_iff_isHorizontal :
    m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) c'.iso c.iso ↔
      IsHorizontal C C' (X ◁ h) (whiskerLeft_fst X h)
        (bundleComparison m (FDComod.character k (1 : ℤ))) := by
  rw [commutes_iff_transport]
  obtain ⟨O, V, hV, b, hOV, e, hO, he⟩ := exists_chartCover P
  refine ⟨fun hm => ⟨⟨h, whiskerLeft_snd X h⟩, fun U W hU θ s => ?_⟩, fun hh => ?_⟩
  · refine (pullLine_eq_app m _).symm.trans (Eq.trans ?_ (congrArg _ (pullLine_eq_app m s)))
    refine eq_of_res_eq_cover (M := Q.characterLine) (fun z => (X ◁ h).left ⁻¹ᵁ O z)
      (fun y => ⟨_, hO ((X ◁ h).left y)⟩) fun z W' l hi => ?_
    have l₂ : W' ≤ (X ◁ h).left ⁻¹ᵁ (W ⊓ O z) := fun y hy => ⟨l hy, hi hy⟩
    have key := congrArg (Q.characterLine.res l₂)
      (pullLine_act_of_comp_eq m hC hC' (hV z) hm (b z) (inf_le_left.trans hU)
        (inf_le_right.trans (hOV z)) θ (P.characterLine.res (inf_le_left : W ⊓ O z ≤ W) s))
    rw [map_pullLine] at key
    refine (map_pullLine m le_rfl l _).trans ?_
    refine Eq.trans ?_ ((key.trans (C'.act_map _ l₂ θ _)).trans (Eq.trans ?_
      (C'.act_map _ l θ _).symm))
    · exact (pullLine_map m l₂ inf_le_left _).symm.trans
        (congrArg (pullLine m l₂) (C.act_map hU inf_le_left θ s))
    · exact congrArg _ ((map_pullLine m _ _ _).trans ((pullLine_map m l₂ inf_le_left s).trans
        (map_pullLine m le_rfl l s).symm))
  · suffices H : (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
        (whisker_exchange (firstFst X) h)).compOver c.transport
          (f' := firstOver X ◁ h ≫ firstSnd X ▷ S) rfl =
        c'.transport.compOver m (whisker_exchange (firstSnd X) h).symm from
      congrArg MapOver.hom H
    have hcov : IsOpenCover O := top_le_iff.1 fun z _ => Opens.mem_iSup.2 ⟨z, hO z⟩
    refine mapOver_ext_pullLine hcov he fun z => ?_
    have hle : (firstOver X ◁ h ≫ firstSnd X ▷ S).left ⁻¹ᵁ O z ≤
        (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ O z := by
      rw [whisker_exchange, Over.comp_left, Scheme.Hom.comp_preimage]
      exact preimage_firstFst_whisker _
    have hle' : (firstFst X ▷ T).left ⁻¹ᵁ (X ◁ h).left ⁻¹ᵁ O z ≤
        (firstOver X ◁ h ≫ firstSnd X ▷ S).left ⁻¹ᵁ O z :=
      (preimage_firstFst_whiskerLeft (O z)).trans
        ((firstOver X ◁ h).left.preimage_mono (preimage_firstSnd_whisker (O z)))
    rw [← map_pullLine _ hle' hle, ← map_pullLine (c'.transport.compOver m _) hle' hle,
      pullLine_compOver _ c.transport rfl (preimage_firstSnd_whisker (O z))
        (preimage_firstFst_whiskerLeft (O z)) hle',
      pullLine_compOver c'.transport m (whisker_exchange (firstSnd X) h).symm le_rfl
        (preimage_firstSnd_whisker _) hle']
    refine congrArg _ ((pullLine_transport_eq_iff m (b z) hC hC' (hV z) (hOV z) (e z)).2 ?_)
    exact (pullLine_eq_app m _).trans ((hh.2 (V z) (O z) (hOV z) _ (e z)).trans
      (congrArg _ (pullLine_eq_app m (e z)).symm))

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
