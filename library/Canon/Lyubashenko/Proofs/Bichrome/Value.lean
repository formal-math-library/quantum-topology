import Canon.Lyubashenko.Proofs.Bichrome.Related
import Canon.ModifiedTrace

/-!
# The value of a closed word with red and blue colours

The contraction of what is left after lowering is composed with the vector of the lowered ends
and a cyclic family of functions on an ideal is applied to this endomorphism of the lowered ends.

## Main definitions

* `Lyubashenko.Bichrome.value`: the value of a word.

## Main results

* `Lyubashenko.Bichrome.prop_lineObj`: a line with an end in an ideal is in the ideal.
* `Lyubashenko.Bichrome.value_append_eq`: the value read at the ends of the parts round a middle.
* `Lyubashenko.Bichrome.value_eq_of_related`: related middles give one value.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of an object of an ideal is in the ideal. -/
theorem prop_rightDual {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) {X : C} (h : I X) :
    I (Xᘁ : C) := by
  have := hI.1
  have r : Retract (Xᘁ : C) ((Xᘁ : C) ⊗ (X ⊗ (Xᘁ : C))) :=
    { i := (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ η_ X Xᘁ
      r := (α_ _ _ _).inv ≫ ε_ X Xᘁ ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom
      retract := by
        calc
          _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ η_ X Xᘁ ⊗≫ ε_ X Xᘁ ▷ (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [coevaluation_evaluation'']; monoidal }
  exact I.prop_of_retract r (hI.2 _ _ (hI.2 X Xᘁ h).1).2

/-- A line with an end whose colour is in an ideal is in the ideal. -/
theorem prop_lineObj {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) :
    ∀ {L : List (TangleEnd C)} {a : TangleEnd C}, a ∈ L → I a.1 → I (lineObj L)
  | b :: L, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · refine (hI.2 _ (lineObj L) ?_).1
      obtain ⟨X, _ | _⟩ := a
      · exact prop_rightDual hI h
      · exact h
    · exact (hI.2 _ (endObject id b) (prop_lineObj hI ha h)).2

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (red : C → Prop)
  {I : ObjectProperty C} {k : Type w} [Zero k] (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k)

open Classical in
/-- The value of a word from no points to no points. -/
def value (W : List (Sl C)) : k :=
  if h : IsPath [] (nf red W).vec (nf red W).ends ∧ I (lineObj (nf red W).ends) then
    t ⟨lineObj (nf red W).ends, h.2⟩
      (zv j α (evs (nf red W).word) (nf red W).ends ≫ evalPath id boxMap (nf red W).vec h.1)
  else 0

variable {j α red t}

theorem isSeparated_append {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {red : κ → Prop} {W W' : List (Slice κ Coupon)} :
    IsSeparated red (W ++ W') ↔ IsSeparated red W ∧ IsSeparated red W' := by
  simp only [IsSeparated, List.mem_append, or_imp, forall_and]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The upper part of a word cut at two lines. -/
theorem isUpper_nf {S T : List (TangleEnd C)} {u a : List (Sl C)} (hu : IsPath S u T)
    (ha : IsPath T a []) (su : IsSeparated red u) (sa : IsSeparated red a) :
    IsUpper red S (nf red a).ends (nf red (u ++ a)).ends
      ((nf red u).vec.map (Slice.whisker · [] (nf red a).ends)) (nf red (u ++ a)).word := by
  have ru := reads_nf hu su
  have r := reads_nf (hu.append ha) (isSeparated_append.2 ⟨su, sa⟩)
  exact ⟨by simpa [nf_append, Normal.below] using ru.vec.whisker [] (nf red a).ends, r.word,
    r.blue⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The ends created by a part in the middle and the parts below and above it. -/
theorem isPath_vec_append {b a : List (Sl C)} {S T : List (TangleEnd C)} (hb : IsPath [] b S)
    (ha : IsPath T a []) (sb : IsSeparated red b) (sa : IsSeparated red a) :
    IsPath [] ((nf red a).vec ++ (nf red b).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red b).ends ++ (nf red a).ends) :=
  (reads_nf ha sa).vec.append
    (by simpa using (reads_nf hb sb).vec.whisker [] (nf red a).ends)

/-- The value of a word read at the ends of the parts below and above its middle. -/
theorem value_append_eq
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b u a : List (Sl C)} {S T : List (TangleEnd C)} (hb : IsPath [] b S) (hu : IsPath S u T)
    (ha : IsPath T a []) (sb : IsSeparated red b) (su : IsSeparated red u)
    (sa : IsSeparated red a) (hbase : I (lineObj ((nf red b).ends ++ (nf red a).ends)))
    (hB' : I (lineObj ((nf red b).ends ++ (nf red (u ++ a)).ends))) :
    value j α red t (b ++ (u ++ a)) = t ⟨_, hbase⟩
      (pullW (((nf red u).vec.map (Slice.whisker · [] (nf red a).ends)).map
          (Slice.whisker · (nf red b).ends []))
        (zv j α (evs ((nf red b).word.map (Slice.whisker · [] (nf red (u ++ a)).ends) ++
          (nf red (u ++ a)).word))) ((nf red b).ends ++ (nf red a).ends) ≫
        evalPath id boxMap _ (isPath_vec_append hb ha sb sa)) := by
  have rb := reads_nf hb sb
  have ra := reads_nf ha sa
  have px := isPath_vec_append hb ha sb sa
  have r := reads_nf (hb.append (hu.append ha))
    (isSeparated_append.2 ⟨sb, isSeparated_append.2 ⟨su, sa⟩⟩)
  have up := isUpper_nf hu ha su sa
  set R := (nf red a).ends with hR
  set Φ := (nf red u).vec.map (Slice.whisker · [] R) with hΦ
  set B := (nf red (u ++ a)).ends with hB
  have hends : (nf red (b ++ (u ++ a))).ends = (nf red b).ends ++ B := by
    simp [nf_append, Normal.below, B]
  have hword : (nf red (b ++ (u ++ a))).word =
      (nf red b).word.map (Slice.whisker · [] B) ++ (nf red (u ++ a)).word := by
    rw [nf_append]; rfl
  have hvec : (nf red (b ++ (u ++ a))).vec =
      (nf red a).vec ++ (Φ ++ (nf red b).vec.map (Slice.whisker · [] B)) := by
    simp [nf_append, Normal.below, Φ, R, B, List.append_assoc]
  have pΦ : IsPath ((nf red b).ends ++ R) (Φ.map (Slice.whisker · (nf red b).ends []))
      ((nf red b).ends ++ B) := by
    simpa using up.create.whisker (nf red b).ends []
  have iso : WordIsotopic [] ((nf red b).ends ++ B)
      ((nf red a).vec ++ (Φ ++ (nf red b).vec.map (Slice.whisker · [] B)))
      (((nf red a).vec ++ (nf red b).vec.map (Slice.whisker · [] R)) ++
        Φ.map (Slice.whisker · (nf red b).ends [])) := by
    have e := (wordIsotopic_comm rb.vec up.create []).symm
    simp only [List.nil_append, List.append_nil, map_whisker_nil] at e
    simpa [List.append_assoc] using e.appendLeft ra.vec
  have hd : IsPath [] (nf red (b ++ (u ++ a))).vec (nf red (b ++ (u ++ a))).ends ∧
      I (lineObj (nf red (b ++ (u ++ a))).ends) := ⟨r.vec, hends ▸ hB'⟩
  have gen : ∀ (E : List (TangleEnd C)) (V : List (Sl C)) (G : List (Slice C (NoCoupon C)))
      (p : IsPath [] V E) (q : I (lineObj E)), E = (nf red b).ends ++ B →
      V = (nf red a).vec ++ (Φ ++ (nf red b).vec.map (Slice.whisker · [] B)) →
      t ⟨lineObj E, q⟩ (zv j α (evs G) E ≫ evalPath id boxMap V p) =
        t ⟨_, hbase⟩ (pullW (Φ.map (Slice.whisker · (nf red b).ends [])) (zv j α (evs G))
          ((nf red b).ends ++ R) ≫ evalPath id boxMap _ px) := by
    rintro _ _ G p q rfl rfl
    obtain ⟨p', p'', e⟩ := iso
    have e' : evalPath id boxMap _ p' = evalPath id boxMap _ p'' :=
      eval_eq_of_equivalent (respectsCouponMoves (id : C → C) boxMap) e
    rw [show evalPath id boxMap _ p = evalPath id boxMap _ p' from rfl, e',
      evalPath_append id boxMap px pΦ p'', pullW_of_isPath pΦ]
    refine Eq.trans (congrArg (t _) (Category.assoc _ _ _).symm) ?_
    refine (ht ⟨_, q⟩ ⟨_, hbase⟩ _ _).trans ?_
    exact congrArg (t _) (Category.assoc _ _ _).symm
  rw [value, dif_pos hd]
  exact (gen _ _ _ hd.1 hd.2 hends hvec).trans (by rw [hword])

/-- **Related middles give one value**, when a colour in the ideal is among the ends of the
parts below and above them. -/
theorem value_eq_of_related (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b u₁ u₂ a : List (Sl C)} {S T : List (TangleEnd C)} (hb : IsPath [] b S)
    (hu₁ : IsPath S u₁ T) (hu₂ : IsPath S u₂ T) (ha : IsPath T a [])
    (sb : IsSeparated red b) (su₁ : IsSeparated red u₁) (su₂ : IsSeparated red u₂)
    (sa : IsSeparated red a)
    (h : Related j α red S (nf red a).ends (nf red (u₁ ++ a)).ends (nf red (u₂ ++ a)).ends
      ((nf red u₁).vec.map (Slice.whisker · [] (nf red a).ends))
      ((nf red u₂).vec.map (Slice.whisker · [] (nf red a).ends))
      (nf red (u₁ ++ a)).word (nf red (u₂ ++ a)).word)
    {c : TangleEnd C} (hc : c ∈ (nf red b).ends ++ (nf red a).ends) (hcI : I c.1) :
    value j α red t (b ++ (u₁ ++ a)) = value j α red t (b ++ (u₂ ++ a)) := by
  have hZ : ¬ red c.1 := by
    rcases List.mem_append.1 hc with h' | h'
    exacts [(reads_nf hb sb).blue c h', (reads_nf ha sa).blue c h']
  have hmem : ∀ u : List (Sl C), c ∈ (nf red b).ends ++ (nf red (u ++ a)).ends := fun u => by
    rcases List.mem_append.1 hc with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (by simp [nf_append, Normal.below, h'])
  have h₀ := prop_lineObj hI hc hcI
  have rb := reads_nf hb sb
  have h' := h.prepend hj hZ (u := (nf red b).word) (by simpa using rb.word) rb.cups
  rw [value_append_eq ht hb hu₁ ha sb su₁ sa h₀ (prop_lineObj hI (hmem u₁) hcI),
    value_append_eq ht hb hu₂ ha sb su₂ sa h₀ (prop_lineObj hI (hmem u₂) hcI)]
  exact congrArg (fun z => t ⟨_, h₀⟩ (z ≫ evalPath id boxMap _ (isPath_vec_append hb ha sb sa)))
    (h'.value _ (Recoloured.refl _) (fit_evs h'.fst.word))

end Lyubashenko.Bichrome
