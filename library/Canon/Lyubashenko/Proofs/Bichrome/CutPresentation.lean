import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lyubashenko.Proofs.Bichrome.CutColours
import Canon.Lyubashenko.Proofs.Bichrome.LegsFactor
import Canon.Lyubashenko.Proofs.Bichrome.MappedReading

/-!
# Cuts exist

The word of a cut, with the colours of the components filled in, is dinatural in each of them, as
each pair of ends at the bottom is joined by the lowered normal form.  So its values factor
through the legs of the bottom row by one morphism: every projective colour of a closed diagram
with marked annuli has a cut value.

## Main results

* `Lyubashenko.Bichrome.exists_bottomLegs_comp`: the values of the expressions factor.
* `Lyubashenko.Bichrome.exists_isCutValueAt`: cuts exist at every projective colour of the rest.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- A morphism to an upward end, closed with a downward end on the right. -/
def closeEnd {V : C} {s : List (TangleEnd C)}
    (f : lineObj s ⟶ lineObj [((V, true) : TangleEnd C)]) :
    lineObj (s ++ [(V, false)]) ⟶ 𝟙_ C :=
  padRight id f [(V, false)] ≫ (Generator.cap (Coupon := Box C) (V, true)).eval id boxMap

omit [Preadditive C] in
theorem closeEnd_comp {V : C} {s t : List (TangleEnd C)} (g : lineObj s ⟶ lineObj t)
    (f : lineObj t ⟶ lineObj [((V, true) : TangleEnd C)]) :
    closeEnd (g ≫ f) = padRight id g [(V, false)] ≫ closeEnd f := by
  rw [closeEnd, closeEnd, padRight_comp]
  exact Category.assoc _ _ _

omit [Preadditive C] in
/-- Closing an end is a bijection. -/
theorem bijective_closeEnd {V : C} (s : List (TangleEnd C)) :
    Function.Bijective (closeEnd (V := V) (s := s)) := by
  let : ExactPairing (Vᘁ : C) V := leftExactPairing V
  let e : lineObj (s ++ [(V, false)]) ≅ lineObj s ⊗ (Vᘁ : C) :=
    tensorListAppendIso (endObject id) s [(V, false)] ≪≫ whiskerLeftIso _ (ρ_ (Vᘁ : C))
  let Ψ := (Iso.homCongr (Iso.refl (lineObj s)) (ρ_ V ≪≫ (λ_ V).symm)).trans
    ((tensorRightHomEquiv (lineObj s) (Vᘁ : C) V (𝟙_ C)).symm.trans
      (Iso.homCongr e.symm (Iso.refl (𝟙_ C))))
  have key : ∀ {L P D : C} (a : L ⟶ P ⊗ (D ⊗ 𝟙_ C)) (g : P ⟶ V ⊗ 𝟙_ C) (ev : V ⊗ D ⟶ 𝟙_ C),
      (a ≫ g ▷ (D ⊗ 𝟙_ C) ≫ (α_ V (𝟙_ C) (D ⊗ 𝟙_ C)).hom ≫ V ◁ (λ_ (D ⊗ 𝟙_ C)).hom) ≫
          V ◁ (ρ_ D).hom ≫ ev =
        (a ≫ P ◁ (ρ_ D).hom) ≫ (g ≫ (ρ_ V).hom ≫ (λ_ V).inv) ▷ D ≫ (α_ (𝟙_ C) V D).hom ≫
          𝟙_ C ◁ ev ≫ (ρ_ (𝟙_ C)).hom := by
    intros
    monoidal
  have h : closeEnd (V := V) (s := s) = ⇑Ψ := by
    funext f
    refine (key (tensorListAppendIso (endObject id) s [(V, false)]).hom f (leftEvaluation V)).trans
      ?_
    change _ = e.hom ≫ (tensorRightHomEquiv (lineObj s) (Vᘁ : C) V (𝟙_ C)).symm
      (𝟙 _ ≫ f ≫ (ρ_ V ≪≫ (λ_ V).symm).hom) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp, ← leftExactPairing_evaluation]
    rfl
  rw [h]
  exact Ψ.bijective

omit [Preadditive C] in
theorem map_whisker_legsWord (S R : List (TangleEnd C)) : ∀ (cs : List C) (l : List (TangleEnd C)),
    (legsWord j cs l S).map (Slice.whisker · [] R) = legsWord j cs l (S ++ R)
  | [], _ => rfl
  | c :: cs, l => by simp [legsWord, legS, Slice.whisker, ← map_whisker_legsWord S R cs]

/-- **Values on closed lines that are dinatural in every pair factor through the legs.** -/
theorem exists_legsLine_comp (hj : IsRightDualCoend F j) {n : ℕ} {V : C} {K : Val C}
    (hK : IsPairsDinatural n [] [(V, true), (V, false)] K)
    (E : ∀ X : Fin n → C,
      lineObj (redPairs (List.ofFn X) ++ [(V, true)]) ⟶ lineObj [((V, true) : TangleEnd C)])
    (hE : ∀ X : Fin n → C,
      K ((redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)]) = closeEnd (E X)) :
    ∃ f : BraidRep.tensorPow F n ⊗ V ⟶ V, ∀ X : Fin n → C,
      legsLine j (List.ofFn X) [(V, true)] ≫
          (eqToHom (congrArg (BraidRep.tensorPow F) List.length_ofFn) ⊗ₘ (ρ_ V).hom) ≫ f =
        E X ≫ (ρ_ V).hom := by
  obtain ⟨K', hK'⟩ := exists_pullW_legsWord hj n [] [(V, true), (V, false)] K hK
  obtain ⟨f₀, hf₀⟩ := (bijective_closeEnd (V := V) (List.replicate n (F, true) ++ [(V, true)])).2
    (K' ((List.replicate n (F, true) ++ [(V, true)]) ++ [(V, false)]))
  refine ⟨BraidRep.tensorPow F n ◁ (ρ_ V).inv ≫ (powLineIso F n [(V, true)]).inv ≫ f₀ ≫
    (ρ_ V).hom, fun X => ?_⟩
  suffices key : ∀ (cs : List C) (hl : cs.length = n)
      (E' : lineObj (redPairs cs ++ [(V, true)]) ⟶ lineObj [((V, true) : TangleEnd C)]),
      K ((redPairs cs ++ [(V, true)]) ++ [(V, false)]) = closeEnd E' →
      legsLine j cs [(V, true)] ≫
          (eqToHom (congrArg (BraidRep.tensorPow F) hl) ⊗ₘ (ρ_ V).hom) ≫
            BraidRep.tensorPow F n ◁ (ρ_ V).inv ≫ (powLineIso F n [(V, true)]).inv ≫ f₀ ≫
              (ρ_ V).hom =
        E' ≫ (ρ_ V).hom from key _ List.length_ofFn (E X) (hE X)
  intro cs hl
  subst hl
  intro E' hE'
  let d : SlicedTangle C (Box C) _ _ := ⟨_, isPath_legsWord (j := j) cs [] [(V, true)]⟩
  have hd : evalPath id boxMap _ d.isPath ≫ f₀ = E' := by
    refine (bijective_closeEnd (redPairs cs ++ [(V, true)])).1 ?_
    rw [← hE', closeEnd_comp]
    erw [hf₀]
    refine Eq.trans (congrArg (· ≫ _) (eval_whiskerRight id boxMap d [(V, false)]).symm) ?_
    refine (pullW_of_isPath (d.whiskerRight [(V, false)]).isPath (K := K')).symm.trans ?_
    refine eq_of_line_eq (L' := [] ++ (redPairs cs ++ [(V, true), (V, false)])) (by simp) ?_
    rw [show (d.whiskerRight [((V, false) : TangleEnd C)]).slices =
      legsWord j cs [] [(V, true), (V, false)] from map_whisker_legsWord _ _ cs []]
    exact hK' cs rfl
  rw [← hd, ← evalPath_legsWord cs [(V, true)] d.isPath]
  simp only [eqToHom_refl, Category.assoc]
  erw [id_tensorHom, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm

variable {n : ℕ}

/-- The lowered normal form of an uncut word is dinatural in every pair. -/
theorem isPairsDinatural_nf (hj : IsRightDualCoend F j) {α : 𝟙_ C ⟶ F} {V : C}
    {U : List (Slice (C ⊕ Fin n) (UncutColour C n))}
    (hU : IsPath (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
      [(.inl V, true), (.inl V, false)]) U []) :
    IsPairsDinatural n [] [(V, true), (V, false)] fun L =>
      pullW (((nf (IsNewColour C n) U).vec.map (Slice.mapColours
          (Sum.elim _root_.id fun _ => 𝟙_ C) (fillCoupon fun _ => 𝟙_ C))).map
          (Slice.whisker · L []))
        (zv j α (evs (nf (IsNewColour C n) U).word)) L := by
  set σ : C ⊕ Fin n → C := Sum.elim _root_.id fun _ => 𝟙_ C
  set N := nf (IsNewColour C n) U
  set Φ := N.vec.map (Slice.mapColours σ (fillCoupon fun _ => 𝟙_ C))
  set B := N.ends.map (Prod.map σ _root_.id)
  have rU := reads_nf hU (isSeparated_uncut U)
  have hΦ : IsPath [] Φ B := rU.vec.mapColours σ _
  intro cs cs' hlen A B' g
  set rest : List (TangleEnd C) := redPairs cs' ++ [(V, true), (V, false)]
  simp only [List.nil_append]
  set M : List (TangleEnd C) := redPairs cs ++ (B', false) :: (A, true) :: rest
  -- the slice passes the creation of the lowered ends
  have comm : ∀ (x : Sl C) {T : List (TangleEnd C)}, IsPath M [x] T →
      pullW [x] (fun L => pullW (Φ.map (Slice.whisker · L [])) (zv j α (evs N.word)) L) M =
        pullW (Φ.map (Slice.whisker · M [])) (pullW [x.whisker [] B] (zv j α (evs N.word))) M := by
    intro x T hx
    refine Eq.trans (pullW_congr
      (K' := pullW (Φ.map (Slice.whisker · T [])) (zv j α (evs N.word))) hx rfl) ?_
    refine eq_of_line_eq (List.append_nil M).symm ?_
    simpa using pullW_comm hx hΦ (zv j α (evs N.word))
  rw [comm _ (T := redPairs cs ++ (B', false) :: (B', true) :: rest),
    comm _ (T := redPairs cs ++ (A, false) :: (A, true) :: rest)]
  rotate_left
  · simp [M, rest, IsPath, downS, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  · simp [M, rest, IsPath, upS, arrowS, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine pullW_congr (t := M ++ B) (by simpa using hΦ.whisker M []) ?_
  -- the two ends of the pair are joined
  set Lc := redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
    [(.inl V, true), (.inl V, false)]
  have hsnd : ∀ {κ κ' : Type u} (l : List κ) (l' : List κ'), l.length = l'.length →
      (redPairs l).map Prod.snd = (redPairs l').map Prod.snd := by
    intro κ κ' l
    induction l with
    | nil => intro l' h; obtain rfl := List.length_eq_zero_iff.1 h.symm; rfl
    | cons a l ih =>
      intro l' h
      match l', h with
      | b :: l', h => simp [redPairs, ih l' (by simpa using h)]
  have hline : (M ++ B).map Prod.snd = (Lc ++ N.ends).map Prod.snd := by
    have e' : (redPairs (cs ++ B' :: cs')).map Prod.snd =
        (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n))).map Prod.snd :=
      hsnd _ _ (by simp; omega)
    simp only [M, Lc, List.map_append]
    rw [← e']
    simp [B, rest, redPairs_append, redPairs, Function.comp_def]
  have hV : Valid (evs N.word) ((M ++ B).map Prod.snd) := hline ▸ valid_evs rU.word
  have hlen₂ : ∀ l : List C, (redPairs l).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [redPairs, ih]; omega
  have hm : mate (evs N.word) (2 * cs.length + 1) = 2 * cs.length := by
    have h := mate_redPairs (cs := List.ofFn (Sum.inr : Fin n → C ⊕ Fin n))
      (List.nodup_ofFn.2 Sum.inr_injective)
      (L := [(.inl V, true), (.inl V, false)] ++ N.ends) (fun b hb hcs => by
        obtain ⟨k, hk⟩ := List.mem_ofFn.1 hcs
        rcases List.mem_append.1 hb with hb | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> simp at hk
        · exact rU.blue b hb (by simp [IsNewColour, ← hk]))
      (by simpa [Lc] using valid_evs rU.word) (by simpa [Lc] using fit_evs rU.word)
      cs.length (by simp; omega)
    rw [← h, hV.mate.inv _ (by simp [M, hlen₂])]
  have hp : (M ++ B)[2 * cs.length + 1]? = some (A, true) := by
    simp [M, hlen₂]
  have hq : (M ++ B)[2 * cs.length]? = some (B', false) := by
    simp [M, hlen₂]
  have h := slide (j := j) (α := α) hj hV g rfl hp hq hm
  unfold upV downV at h
  rw [show 2 * cs.length + 1 = (redPairs cs ++ [((B', false) : TangleEnd C)]).length by
      simp [hlen₂],
    show M ++ B = (redPairs cs ++ [((B', false) : TangleEnd C)]) ++ (A, true) :: (rest ++ B) by
      simp [M]] at h
  erw [arrV_append] at h
  rw [show 2 * cs.length = (redPairs cs).length by simp [hlen₂],
    show (redPairs cs ++ [((B', false) : TangleEnd C)]) ++ (A, true) :: (rest ++ B) =
      redPairs cs ++ (B', false) :: ((A, true) :: (rest ++ B)) by simp] at h
  erw [arrV_append] at h
  refine eq_of_line_eq (show M ++ B = redPairs cs ++ (B', false) :: (A, true) :: (rest ++ B) by
    simp [M]) ?_
  simpa [upS, downS, arrowS, Slice.whisker] using h

open RibbonDiagramB.OtherBridge in
/-- **The values of the expressions of a cut word factor through the legs of the bottom row.** -/
theorem exists_bottomLegs_comp (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)])
    (hc : NoClose (IsNewColour C n) (cappedWord V W)) :
    ∃ f : BraidRep.tensorPow F n ⊗ V ⟶ V, ∀ X : Fin n → C,
      bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ (cutExpression (fillWord X V W)) := by
  have hj := isRightDualCoend_toRightCoendLeg hF
  set U := cappedWord V W
  have hU := isPath_cappedWord V W
  obtain ⟨f, hf⟩ := exists_legsLine_comp hj (isPairsDinatural_nf hj (α := 0) hU)
    (fun X => (forgetWord (fillWord X V W)).eval id boxMap) fun X => by
      set σ : C ⊕ Fin n → C := Sum.elim _root_.id X
      have hL : (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
            [(Sum.inl V, true), (Sum.inl V, false)]).map (Prod.map σ _root_.id) =
          (redPairs (List.ofFn X) ++ [(V, true)]) ++ [(V, false)] := by
        rw [List.map_append, map_redPairs, List.map_ofFn]
        simp [σ, Function.comp_def]
      have e := zv_nf_map_of_noClose σ (fillCoupon X) (j := toRightCoendLeg i) (α := 0) hU
        (isSeparated_uncut U) hc
      rw [map_vec_fill X (fun _ => 𝟙_ C) hU, hL] at e
      refine e.trans ?_
      let d : SlicedTangle C (Box C) _ _ := forgetWord (fillWord X V W)
      let c : SlicedTangle C (Box C) [(V, true), (V, false)] [] :=
        ofGenerator (.cap (V, true))
      have hs : U.map (Slice.mapColours σ (fillCoupon X)) =
          ((d.whiskerRight [(V, false)]).comp c).slices := by
        have hd : d.slices = W.slices.map (Slice.mapColours σ (fillCoupon X)) :=
          slices_forget_bracketWord (W.mapColours σ (fillCoupon X))
        simp only [U, cappedWord, List.map_append, map_mapColours_whisker]
        simp [c, SlicedTangle.comp, SlicedTangle.whiskerRight, hd, ofGenerator, Slice.mapColours,
          Generator.mapColours, σ]
      rw [hs, pullW_of_isPath ((d.whiskerRight [(V, false)]).comp c).isPath]
      erw [single_self, Category.comp_id]
      refine (eval_comp id boxMap (d.whiskerRight [(V, false)]) c).trans ?_
      rw [eval_whiskerRight]
      exact congrArg (padRight id (d.eval id boxMap) [(V, false)] ≫ ·)
        (evalPath_cap (V, true) c.isPath)
  refine ⟨f, fun X => ?_⟩
  refine (cancel_epi (lineIso (bottomRow n X V)).hom).1 ?_
  refine Eq.trans ?_ (eval_cutExpression θ hθ _).symm
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (hf X))
  rw [← Category.assoc (legsLine _ _ _), ← lineIso_comp_bottomLegs i n X V]
  erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

section Statement

variable (k : Type w) [Field k] [Linear k C]

/-- **Cuts exist at every projective colour of the rest.** -/
theorem exists_isCutValueAt_of_twist (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom)
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    (hκ : Function.Injective κ) (hann : ∀ l, G.graph.annular (κ l) = true)
    {r : Fin G.graph.ribbons} (hr : r ∉ Set.range κ) (hV : isProjective C (G.colouring.ribbon r))
    (hI : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) :
    ∃ x, IsCutValueAt k θ hF Λ t G κ (G.colouring.ribbon r) x := by
  obtain ⟨W, hW, hG⟩ := exists_uncutWord hκ hann hr
  obtain ⟨f, hf⟩ := exists_bottomLegs_comp θ hθ hF _ W (noClose_cappedWord _ W hW)
  exact ⟨_, ht, hI, hV, _, f, hG, hf, rfl⟩

end Statement

end Ribbon

/-- **Cuts exist**: every projective colour of a ribbon that is no component of the link has a
cut value, with the ribbon structure given by the twist. -/
theorem exists_isCutValueAt {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [Preadditive C] [BraidedCategory C] (k : Type w) [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
    {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} {n : ℕ} {κ : Fin n → Fin G.graph.ribbons}
    (hκ : Function.Injective κ) (hann : ∀ l, G.graph.annular (κ l) = true)
    {r : Fin G.graph.ribbons} (hr : r ∉ Set.range κ) (hV : isProjective C (G.colouring.ribbon r))
    (hI : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) :
    ∃ x, IsCutValueAt k θ hF Λ t G κ (G.colouring.ribbon r) x :=
  letI := TensorCat.toOtherRibbonCategory θ hθ
  exists_isCutValueAt_of_twist k θ (fun _ => rfl) hF Λ t hκ hann hr hV hI ht

end Lyubashenko.Bichrome

end
