/-
The value of a closed ribbon diagram in the category of finite matrices is a state sum.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.Supplements.StateSum.Feet
import Canon.Lemmas.Supplements.StateSum.Plug
import Canon.Lemmas.RibbonGraph.EvalLaws.CutAnnular
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal

/-!
# State sums in the category of finite matrices

The value of a closed ribbon diagram in the category of finite matrices is a sum over the choices of
an index for every ribbon.  A summand is the product, over the coupons, of the entries of their
plugs at the indices of the ribbons there.

## Main results

* `Supplements.StateSum.val_eq`.
-/

open CategoryTheory MonoidalCategory Autonomous SLnSkein RibbonGraphB.Diagram
open DefectTQFT.RelationModel TangleB TangleB.RibbonCat RibbonGraphB FurtherNotions.KirbyPair

noncomputable section

namespace Supplements.StateSum

attribute [local instance] braided rightRigid

open Classical in
/-- A tangle without upper end points after a morphism from the unit object. -/
theorem closed_apply {v w : List Bool} {f : FramedHom v w} (hc : f.NoCircles)
    {W W' F : List (HMat × Bool)} (hW : W = []) (hW' : W' = [])
    (hA : f.Admits ((W ++ F).map Prod.fst) (W'.map Prod.fst)) (hv : (W ++ F).map Prod.snd = v)
    (hw : W'.map Prod.snd = w) (P : 𝟙_ HMat ⟶ listObj signedObj F)
    (i : (listObj signedObj W).ι) (j : (listObj signedObj W').ι) :
    ((ρ_ (listObj signedObj W)).inv ≫ listObj signedObj W ◁ P ≫ (appIso signedObj W F).inv ≫
      f.cval isRibbon_refl (W ++ F) W') i j =
      ∑ k, if f.Admits (labels F k) [] then P PUnit.unit k else 0 := by
  subst hW hW'
  have h : (ρ_ (𝟙_ HMat)).inv ≫ 𝟙_ HMat ◁ P ≫ (λ_ (listObj signedObj F)).hom = P := by
    rw [leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  change ((ρ_ (𝟙_ HMat)).inv ≫ 𝟙_ HMat ◁ P ≫ (λ_ (listObj signedObj F)).hom ≫
    f.cval isRibbon_refl F []) i j = _
  rw [← Category.assoc, ← Category.assoc, Category.assoc (ρ_ (𝟙_ HMat)).inv, h, RMat.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (congrArg (P i k * ·) (hasValue_apply hc (vb := F) (vt := [])
    (FramedHom.hasValue_cval isRibbon_refl hc hA hv hw) k j)).trans ?_
  rw [mul_ite, mul_one, mul_zero]
  rfl

/-- The entry of a morphism from the unit object at a list of labels. -/
def entryAt {w : List (HMat × Bool)} (p : 𝟙_ HMat ⟶ listObj signedObj w) (α : List Label) : ℂ :=
  open Classical in ∑ i, if labels w i = α then p PUnit.unit i else 0

theorem entryAt_labels {w : List (HMat × Bool)} (p : 𝟙_ HMat ⟶ listObj signedObj w)
    (i : (listObj signedObj w).ι) : entryAt p (labels w i) = p PUnit.unit i := by
  unfold entryAt
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (labels_injective w h))
    fun hi => absurd (Finset.mem_univ _) hi, if_pos rfl]

variable {A B : Boundary HMat} (D : Diagram A B)

/-- The entry of a row of plugs. -/
theorem plugs_apply (p : ∀ c, 𝟙_ HMat ⟶ listObj signedObj (D.footWord c))
    {F : Fin D.graph.coupons → List Label} (hF : ∀ c, (F c).length = (D.footWord c).length) :
    ∀ (σ : List (Fin D.graph.coupons)) (i : (𝟙_ HMat).ι)
      (k : (listObj signedObj (D.footWords σ)).ι), labels (D.footWords σ) k = σ.flatMap F →
      D.plugs p σ i k = (σ.map fun c => entryAt (p c) (F c)).prod
  | [], _, _, _ => RMat.id_apply _ _ _
  | c :: σ, i, k, hk => by
    have h := (labels_append (D.footWord c) (D.footWords σ) k).symm.trans hk
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_labels, hF])
    rw [List.map_cons, List.prod_cons, ← h1, entryAt_labels, ← plugs_apply p hF σ i _ h2]
    have e : D.plugs p (c :: σ) = ((λ_ (𝟙_ HMat)).inv ≫ (p c ⊗ₘ D.plugs p σ)) ≫
        (appIso signedObj (D.footWord c) (D.footWords σ)).inv := (Category.assoc _ _ _).symm
    rw [e]
    refine (comp_inv_apply _ (appIso_hom_eq _ _) _ _ _).trans ?_
    rw [RMat.leftUnitor_inv, RMat.perm_comp_apply]
    rfl

/-- The label of a ribbon. -/
def ribbonLabel (l : ∀ r, (D.colouring.ribbon r).ι) (b : Fin D.graph.ribbons × Bool) : Label :=
  ⟨D.colouring.ribbon b.1, l b.1⟩

theorem map_fst_footWords (σ : List (Fin D.graph.coupons)) : (D.footWords σ).map Prod.fst =
    (σ.flatMap (feet D.graph)).map fun b => D.colouring.ribbon b.1 := by
  rw [D.footWords_eq_flatten, ← List.flatMap_def, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  rw [feet, footWord, List.map_append, List.map_append, List.map_reverse, List.map_reverse,
    baseWord, baseWord, List.map_map, List.map_map]
  rfl

/-- **The value of a closed ribbon diagram is a state sum.** -/
theorem val_eq {D : Diagram (Boundary.empty : Boundary HMat) Boundary.empty}
    (hann : ∀ r, D.graph.annular r = false) :
    D.val isRibbon_refl Boundary.isCentred_empty Boundary.isCentred_empty =
      (∑ l : ∀ r, (D.colouring.ribbon r).ι, ∏ c, entryAt (D.plug (Iso.refl _) c)
        ((feet D.graph c).map (ribbonLabel D l))) • 𝟙 _ := by
  classical
  obtain ⟨X⟩ := D.nonempty_cutting
  have hE : (Boundary.empty : Boundary HMat).IsCentred := Boundary.isCentred_empty
  have hW : (Boundary.empty : Boundary HMat).colWord = [] := Boundary.colWord_empty
  let f := X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hE) hE
  have hc : f.NoCircles := X.diagram.noCircles_tangleClass _ _ _ (X.annular_diagram hann)
  have hA := X.diagram.admits_tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hE) hE
  have hs := (X.isCut.isCentred hE).signs_eq
  rw [X.colWord_bottom] at hA hs
  have hfoot : ∀ l : ∀ r, (D.colouring.ribbon r).ι, ∃ k, labels (D.footWords X.order) k =
      X.order.flatMap fun c => (feet D.graph c).map (ribbonLabel D l) := fun l =>
    exists_labels_eq _ (by rw [← List.map_flatMap, List.map_map, map_fst_footWords]; rfl)
  choose k hk using hfoot
  have hsum : (∑ i, if f.Admits (labels (D.footWords X.order) i) [] then
      D.plugs (D.plug (Iso.refl _)) X.order PUnit.unit i else 0) =
      ∑ l : ∀ r, (D.colouring.ribbon r).ι, ∏ c, entryAt (D.plug (Iso.refl _) c)
        ((feet D.graph c).map (ribbonLabel D l)) := by
    rw [← Finset.sum_filter]
    have hlab : Nonempty Label := ⟨𝟙_ HMat, PUnit.unit⟩
    have hmem : ∀ r, ∃ e, (r, e) ∈ X.order.flatMap (feet D.graph) := fun r => by
      by_contra! hr
      have h : ∀ c top, (r, false) ∉ D.graph.legs c top := fun c top h => by
        refine hr false (List.mem_flatMap.2 ⟨c, X.isFootOrder.1 c, ?_⟩)
        cases top
        · exact List.mem_append_left _ (List.mem_reverse.2 h)
        · exact List.mem_append_right _ h
      obtain ⟨top, a, ha, -⟩ := D.free_end (r, false) ⟨hann r, h⟩
      cases top <;> exact ha.elim
    refine (Finset.sum_nbij k (fun l _ => ?_) (fun l _ l' _ h => ?_) (fun i hi => ?_)
      fun l _ => ?_).symm
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (admits_tangleClass_iff hann X).2
        ⟨fun r => ⟨D.colouring.ribbon r, l r⟩, ?_⟩⟩
      rw [hk, ← List.map_flatMap]
      rfl
    · have h' := congrArg (labels _) h
      rw [hk, hk, ← List.map_flatMap, ← List.map_flatMap, List.map_inj_left] at h'
      funext r
      obtain ⟨e, he⟩ := hmem r
      exact eq_of_heq (Sigma.mk.inj (h' _ he)).2
    · obtain ⟨m, hm⟩ := (admits_tangleClass_iff hann X).1 (Finset.mem_filter.1 hi).2
      have h1 := congrArg (List.map Sigma.fst) hm
      rw [map_fst_labels, map_fst_footWords, List.map_map, List.map_inj_left] at h1
      have h2 : ∀ r, ∃ x, m r = ⟨D.colouring.ribbon r, x⟩ := fun r => by
        obtain ⟨e, he⟩ := hmem r
        have h3 : (m r).1 = D.colouring.ribbon r := h1 _ he
        rw [← h3]
        exact ⟨_, rfl⟩
      choose l hl using h2
      refine ⟨l, Finset.mem_coe.2 (Finset.mem_univ l), labels_injective _ ?_⟩
      rw [hk, ← hm, ← List.map_flatMap]
      exact List.map_congr_left fun b _ => (hl b.1).symm
    · refine Eq.trans ?_ (plugs_apply D _ (F := fun c => (feet D.graph c).map (ribbonLabel D l))
        (fun c => ?_) _ _ _ (hk l)).symm
      · rw [← List.prod_toFinset _ X.order_nodup]
        exact Finset.prod_congr (Finset.eq_univ_iff_forall.2 fun c =>
          List.mem_toFinset.2 (X.isFootOrder.1 c)).symm fun _ _ => rfl
      · rw [List.length_map, feet, footWord, List.length_append, List.length_append,
          List.length_reverse, List.length_reverse, baseWord, baseWord, List.length_map,
          List.length_map]
  have key : (ρ_ (listObj signedObj (Boundary.empty : Boundary HMat).colWord)).inv ≫
      listObj signedObj (Boundary.empty : Boundary HMat).colWord ◁
        D.plugs (D.plug (Iso.refl _)) X.order ≫ (appIso signedObj _ _).inv ≫
          f.cval isRibbon_refl _ (Boundary.empty : Boundary HMat).colWord =
      (∑ l : ∀ r, (D.colouring.ribbon r).ι, ∏ c, entryAt (D.plug (Iso.refl _) c)
        ((feet D.graph c).map (ribbonLabel D l))) • 𝟙 _ := by
    ext i j
    rw [closed_apply hc hW hW hA hs.symm hE.signs_eq.symm, hsum, RMat.smul_apply, RMat.id_apply,
      if_pos, mul_one]
    have h0 : ∀ i, labels (Boundary.empty : Boundary HMat).colWord i = [] := fun i =>
      List.eq_nil_of_length_eq_zero (by rw [length_labels, hW, List.length_nil])
    exact labels_injective _ ((h0 i).trans (h0 j).symm)
  rw [Diagram.val_eq_cutting_val isRibbon_refl hann _ _ X, X.val_eq_cval]
  have h := congrArg (fun g => (Boundary.empty : Boundary HMat).evalObjIso.hom ≫ g ≫
    (Boundary.empty : Boundary HMat).evalObjIso.inv) key
  simpa only [Category.assoc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id] using h

end Supplements.StateSum

end
