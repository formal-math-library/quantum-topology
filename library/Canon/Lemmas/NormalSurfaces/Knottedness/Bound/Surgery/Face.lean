/-
The band disc in a negative component of the surface folded at inward gaps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Colour

/-!
# Band discs in negative components

A component of the folded surface with a negative number is oriented by the signs and has Euler
characteristic one or two, so it is simply connected: its curves have two colours that change
exactly at the folds.  Cutting at the folds leaves a face with at most one arc in the lakes and at
most one mark inside it.  Its curves, with the sides that are not folded, are a cut band disc whose
frontier gaps are inward, and they cannot all have a parallel above, as the component lies over no
product cell.

## Main results

* `PatternedComplex.Pattern.exists_isCutBandDisc`: the band disc.
* `PatternedComplex.Pattern.IsBestSurface.exists_isCutBandDisc`: one for every component of inward
  gaps at which the surgery saves nothing.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles FlagSurface FlagMove

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {K : Place P.count → Prop} (h : P.IsSurgeryGaps s K) (hs : P.IsCoorientation s)

include h hs in
/-- A negative component has a face of the change of colour: a disc with little in the lakes. -/
private theorem exists_colour_face (hA : IsArcSystem P.arc) (hconn : P.IsConnected)
    (hne : ∃ g, K g) {x : Point P.count} (hneg : classKey h hs x < 0)
    {κ : Component P.arc P.flipPoint (surgeryGlue h hs) x → Bool}
    (hκ₀ : ∀ u, κ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u)
    (hκ₁ : ∀ u, κ (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u)
    (hκ₂ : ∀ u, κ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) ≠ κ u ↔
      K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)) :
    ∃ (c L : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤ)
      (φ₀ : Component P.arc P.flipPoint (surgeryGlue h hs) x),
      IsFlowOn (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
        (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
        (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x) c L ∧
      (∀ u, c u ≠ 0 ↔ K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)) ∧
      IsSignedFace (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
        (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
        (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)
        (fun u => Subtype.ext ((h.isFolding_surgery hs hA).glue_glue u.1)) c
        (fun u => surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true) φ₀ := by
  classical
  unfold classKey at hneg
  have hF := h.isFolding_surgery hs hA
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let fold : Point P.count → Prop := fun p => K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  set r₀ := componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₂ := componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  have hB : IsBorderedSurface r₀ r₁ r₂ :=
    (⟨hF.arc_arc, hF.flip_flip, hF.glue_glue, hF.arc_ne, hF.flip_ne, hF.arc_glue,
      hF.arc_ne_glue⟩ : IsBorderedSurface P.arc P.flipPoint (surgeryGlue h hs)).component x
  have hC : FlagSurface.IsConnected r₀ r₁ r₂ := FlagMove.isConnected_component _ _ _ x
  let L : Φ → ℤ := fun u => if κ u then 1 else 0
  let c : Φ → ℤ := fun u => L (r₂ u) - L u
  have hc : ∀ u, c u ≠ 0 ↔ fold u.1 := fun u => by
    refine Iff.trans ?_ (hκ₂ u)
    simp only [c, L, sub_ne_zero]
    cases κ (r₂ u) <;> cases κ u <;> simp
  have hf : IsFlowOn r₀ r₁ r₂ c L :=
    { apply₀ := fun u => by simp only [c, L, ← hB.comm u, hκ₀]
      corner := fun u => by simp only [L, hκ₁]
      jump := fun u _ => rfl
      nonneg := fun u hu => by simp [c, hu] }
  -- a fold is there
  obtain ⟨z₀, hz₀, hz⟩ := exists_fold_of_isConnected h hs hconn hne x
  let z : Φ := ⟨z₀, hz₀⟩
  -- the marks
  let M : Set Φ := {u | surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true}
  have hmarks : 2 * Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      ∃ u, Quotient.mk _ u = v ∧ r₂ u = u ∧ c u = 0 ∧ u ∈ M} ≤
      Nat.card {y // S x y ∧ surgeryPair h y = y ∧ C.mark y.1 = true ∧ C.kind y.1 = .lake} :=
    two_mul_card_marked_le h hs hA x c
  have h2χ := hB.eulerChar_le_two_mul
  rw [show Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) = 1 from Nat.card_eq_one_iff_unique.2
    ⟨⟨fun u v => by
      induction u using Quotient.inductionOn
      induction v using Quotient.inductionOn
      exact Quotient.sound (hC _ _)⟩, ⟨Quotient.mk _ z⟩⟩] at h2χ
  have hM3 : Nat.card {v : Quotient (circleSetoid r₁ r₂) //
      ∃ u, Quotient.mk _ u = v ∧ r₂ u = u ∧ c u = 0 ∧ u ∈ M} ≤ 3 := by
    by_cases hbd : ∃ u, r₂ u = u
    · obtain ⟨u, hu⟩ := hbd
      have := hB.eulerChar_le_one hC hu
      omega
    · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun v => hbd ?_⟩)]
      · omega
      · obtain ⟨u, -, hu, -⟩ := v.2
        exact ⟨u, hu⟩
  obtain ⟨φ₀, hface⟩ := hf.exists_isSignedFace hB hC ⟨z, (hc z).2 hz⟩ (m := (· ∈ M)) (e := 0)
    (M := 3) (le_of_eq (Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨_, _, y, _, hy, hy'⟩ =>
      hy' (by simp [c, hy])⟩))) hM3 (Or.inr ⟨by push_cast; omega, le_rfl⟩)
  exact ⟨c, L, φ₀, hf, hc, hface⟩

include h hs in
/-- Round a cut point of a sheet at the gaps runs a fold of the same face. -/
private theorem exists_fold_round (hA : IsArcSystem P.arc) {x : Point P.count}
    {r : Perm (Component P.arc P.flipPoint (surgeryGlue h hs) x)}
    (hcut : ∀ u, (K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)) ∨
      r u = componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u)
    (u : Component P.arc P.flipPoint (surgeryGlue h hs) x) (hu : K (P.upperGap s u.1)) :
    ∃ w, circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) r u w ∧
      K (P.upperGap s w.1) ∧ P.IsStrip (P.upperGap s w.1) := by
  have hF := h.isFolding_surgery hs hA
  let S := flagSetoid P.arc P.flipPoint (surgeryGlue h hs)
  let fold : Point P.count → Prop := fun p => K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  set r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x
  set r₂ := componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  have hcfold : ∀ u : Φ, fold (r₂ u).1 ↔ fold u.1 := fun u => (h.fold_iff hs u.1).2.2
  let T : Φ → Prop := fun w => ∃ w', circleSetoid r₁ r w w' ∧ fold w'.1
  have hT : circleSetoid r₁ r₂ ≤ Setoid.ker T := circleSetoid_le
    (fun w => propext ⟨fun ⟨w', e, hw⟩ => ⟨w', Setoid.trans' _ (Setoid.symm' _
      (circleSetoid_left r₁ r w)) e, hw⟩, fun ⟨w', e, hw⟩ =>
      ⟨w', Setoid.trans' _ (circleSetoid_left r₁ r w) e, hw⟩⟩)
    fun w => by
      by_cases hw : fold w.1
      · exact propext (iff_of_true ⟨w, Setoid.refl' _ w, hw⟩
          ⟨r₂ w, Setoid.refl' _ _, (hcfold w).2 hw⟩)
      · have hrw : r₂ w = r w := ((hcut w).resolve_left hw).symm
        rw [hrw]
        exact propext ⟨fun ⟨w', e, hw'⟩ => ⟨w', Setoid.trans' _ (Setoid.symm' _
          (circleSetoid_right r₁ r w)) e, hw'⟩, fun ⟨w', e, hw'⟩ =>
          ⟨w', Setoid.trans' _ (circleSetoid_right r₁ r w) e, hw'⟩⟩
  obtain ⟨y, hy, hy'⟩ := h.exists_fold hs u.1 fun e => (surgeryPair_eq_self_iff h _).1 e hu
  have hSy : S x y := Setoid.trans' S u.2 (circleSetoid_le (r := S)
    (flagSetoid_apply₁ _ _ _) (flagSetoid_apply₂ _ _ _) hy)
  have hyK : surgeryPair h y ≠ y := fun e => by
    have hle : circleSetoid P.flipPoint (surgeryGlue h hs) ≤
        Setoid.ker fun w => surgeryPair h w = w := circleSetoid_le
      (fun w => propext (hF.flip_kept w).symm) fun w => propext (hF.glue_kept w).symm
    exact (surgeryPair_eq_self_iff h _).1 (cast (hle hy).symm e) hu
  have hyf : fold y := ⟨not_not.1 fun e => hyK (surgeryPair_of_notMem h e),
    (surgeryGlue_eq_pair_iff h hs hyK).1 hy'⟩
  have hy'' : circleSetoid r₁ r₂ u ⟨y, hSy⟩ :=
    le_of_eq (FlagMove.circleSetoid_subtypePerm
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) x)
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) x)).symm hy
  exact cast (hT hy'').symm ⟨⟨y, hSy⟩, Setoid.refl' _ _, hyf⟩

/-- The Euler characteristic of a piece is that of a surface taken to its points. -/
private theorem pieceEuler_eq {Φ : Type*} [Finite Φ] {A I : Point P.count → Prop}
    {a b c : Perm Φ} (E : Φ ≃ {p // A p}) {G : Perm (Point P.count)} (hG : P.pieceGlue I = ⇑G)
    (e₀ : ∀ u, (E (a u)).1 = P.arc (E u).1) (e₁ : ∀ u, (E (b u)).1 = P.flipPoint (E u).1)
    (e₂ : ∀ u, (E (c u)).1 = G (E u).1) : P.pieceEuler A I = FlagSurface.eulerChar a b c := by
  have hmem : ∀ {f : Perm (Point P.count)} {g : Perm Φ},
      (∀ u, (E (g u)).1 = f (E u).1) → ∀ p, A (f p) ↔ A p := fun {f g} e p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨v, hv⟩ := g.surjective (E.symm ⟨f p, hp⟩)
      have := e v
      rw [hv, E.apply_symm_apply] at this
      exact f.injective this ▸ (E v).2
    · have := e (E.symm ⟨p, hp⟩)
      rw [E.apply_symm_apply] at this
      exact this ▸ (E (g (E.symm ⟨p, hp⟩))).2
  have hnum : ∀ {f₁ f₂ : Perm (Point P.count)} {g₁ g₂ : Perm Φ}
      (h₁ : ∀ u, (E (g₁ u)).1 = f₁ (E u).1) (h₂ : ∀ u, (E (g₂ u)).1 = f₂ (E u).1),
      Nat.card (Quotient ((circleSetoid f₁ f₂).comap (Subtype.val : {p // A p} → Point P.count))) =
        numCircles g₁ g₂ := fun {f₁ f₂ g₁ g₂} h₁ h₂ => by
    rw [numCircles_congr (a' := f₁.subtypePerm (hmem h₁)) (b' := f₂.subtypePerm (hmem h₂)) E
      (fun u => Subtype.ext (h₁ u)) fun u => Subtype.ext (h₂ u), numCircles]
    exact congrArg (fun q => Nat.card (Quotient q))
      (FlagMove.circleSetoid_subtypePerm (K := {p | A p}) (hmem h₁) (hmem h₂)).symm
  rw [pieceEuler, hG, hnum e₁ e₂, hnum e₀ e₂, hnum e₀ e₁]
  rfl

section FacePiece

variable (hA : IsArcSystem P.arc) {x : Point P.count}
  (c : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤ)

/-- The component cut at its values. -/
private noncomputable def cutFace : Perm (Component P.arc P.flipPoint (surgeryGlue h hs) x) :=
  cutPerm (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)
    (fun u => Subtype.ext ((h.isFolding_surgery hs hA).glue_glue u.1)) c

/-- The points of one face of the cut component. -/
private def facePoints (φ₀ : Component P.arc P.flipPoint (surgeryGlue h hs) x) (p : Point P.count) :
    Prop :=
  ∃ hp : flagSetoid P.arc P.flipPoint (surgeryGlue h hs) x p,
    flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀ ⟨p, hp⟩

/-- The sides of the face that are not folded. -/
private def faceSides (φ₀ : Component P.arc P.flipPoint (surgeryGlue h hs) x) (p : Point P.count) :
    Prop :=
  facePoints h hs hA c φ₀ p ∧ ¬ (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))

variable {c} {L : Component P.arc P.flipPoint (surgeryGlue h hs) x → ℤ}
  {φ₀ : Component P.arc P.flipPoint (surgeryGlue h hs) x}
  (hf : IsFlowOn (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
    (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
    (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x) c L)
  (hc : ∀ u, c u ≠ 0 ↔ K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1))

include hf hc in
open Classical in
/-- The cut follows the gluing off the folds. -/
private theorem cutFace_apply (u : Component P.arc P.flipPoint (surgeryGlue h hs) x) :
    (cutFace h hs hA c u).1 =
      if K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1) then u.1 else P.gluePoint u.1 := by
  have hinv : ∀ u, componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x
      (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) = u :=
    fun u => Subtype.ext ((h.isFolding_surgery hs hA).glue_glue u.1)
  by_cases hu : K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1)
  · rw [if_pos hu, cutFace, (hf.cutPerm_eq_self_iff hinv u).2 (Or.inr ((hc u).2 hu))]
  · have h0 : c u = 0 := not_not.1 fun e => hu ((hc u).1 e)
    have h0' : c (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) = 0 :=
      not_not.1 fun e => hu ((h.fold_iff hs u.1).2.2.1 ((hc _).1 e))
    rw [if_neg hu, cutFace, cutPerm_apply, if_pos ⟨h0, h0'⟩]
    exact surgeryGlue_of_not h hs hu

/-- The face follows the arcs. -/
private theorem facePoints_arc (p : Point P.count) :
    facePoints h hs hA c φ₀ (P.arc p) ↔ facePoints h hs hA c φ₀ p := by
  have step : ∀ p, facePoints h hs hA c φ₀ p → facePoints h hs hA c φ₀ (P.arc p) :=
    fun p ⟨hp, hu⟩ => ⟨(componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x ⟨p, hp⟩).2,
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ _ _ _) φ₀ _).2 hu⟩
  exact ⟨fun e => P.arc_arc p ▸ step _ e, step p⟩

/-- The face follows the flips. -/
private theorem facePoints_flip (p : Point P.count) :
    facePoints h hs hA c φ₀ (P.flipPoint p) ↔ facePoints h hs hA c φ₀ p := by
  have step : ∀ p, facePoints h hs hA c φ₀ p → facePoints h hs hA c φ₀ (P.flipPoint p) :=
    fun p ⟨hp, hu⟩ => ⟨(componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x ⟨p, hp⟩).2,
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) φ₀ _).2 hu⟩
  exact ⟨fun e => P.flipPoint_flipPoint p ▸ step _ e, step p⟩

include hf hc in
/-- Off the folds the face follows the gluing. -/
private theorem facePoints_glue {p : Point P.count} (hp : facePoints h hs hA c φ₀ p)
    (hnf : ¬ (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))) :
    facePoints h hs hA c φ₀ (P.gluePoint p) := by
  obtain ⟨hp, hu⟩ := hp
  have e := cutFace_apply h hs hA hf hc ⟨p, hp⟩
  rw [if_neg hnf] at e
  exact e ▸ ⟨(cutFace h hs hA c ⟨p, hp⟩).2,
    (FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ _).2 hu⟩

include hf hc in
/-- A side is kept from both curves. -/
private theorem faceSides_glue (p : Point P.count) :
    faceSides h hs hA c φ₀ (P.gluePoint p) ↔ faceSides h hs hA c φ₀ p :=
  ⟨fun e => ⟨P.gluePoint_gluePoint p ▸ facePoints_glue h hs hA hf hc e.1 e.2,
      fun e' => e.2 ((h.fold_iff hs p).2.1.2 e')⟩,
    fun e => ⟨facePoints_glue h hs hA hf hc e.1 e.2,
      fun e' => e.2 ((h.fold_iff hs p).2.1.1 e')⟩⟩

include hf hc in
/-- A cut point of a sheet at the gaps has a fold of the same face round it. -/
private theorem exists_fold_of_mem (u : Component P.arc P.flipPoint (surgeryGlue h hs) x)
    (hu : K (P.upperGap s u.1)) :
    ∃ w, circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (cutFace h hs hA c) u w ∧ K (P.upperGap s w.1) ∧ P.IsStrip (P.upperGap s w.1) :=
  exists_fold_round h hs hA (fun u => (Classical.em _).imp id fun hu =>
    Subtype.ext ((cutFace_apply h hs hA hf hc u).trans
      ((if_neg hu).trans (surgeryGlue_of_not h hs hu).symm))) u hu

include hf hc in
/-- Round a point of the cut component runs one point of the surface. -/
private theorem circleSetoid_cutFace_le :
    circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) ≤
      (circleSetoid P.flipPoint P.gluePoint).comap Subtype.val :=
  circleSetoid_le (fun w => circleSetoid_left _ _ w.1) fun w => by
    classical
    show circleSetoid P.flipPoint P.gluePoint w.1 (cutFace h hs hA c w).1
    rw [cutFace_apply h hs hA hf hc w]
    split_ifs
    · exact Setoid.refl' _ _
    · exact circleSetoid_right _ _ w.1

/-- A face holds the whole point of the cut component at each of its flags. -/
private theorem facePoints_of_circleSetoid
    {u w : Component P.arc P.flipPoint (surgeryGlue h hs) x}
    (e : circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (cutFace h hs hA c) u w) (hu : facePoints h hs hA c φ₀ u.1) :
    facePoints h hs hA c φ₀ w.1 :=
  ⟨w.2, Setoid.trans' _ hu.2
    ((le_sup_right : _ ≤ flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x) _ _) e)⟩

include hf hc in
/-- The rim of the face consists of its points at the gaps. -/
private theorem isCutRim_facePoints_iff {p : Point P.count} (hp : facePoints h hs hA c φ₀ p) :
    P.IsCutRim (facePoints h hs hA c φ₀) (faceSides h hs hA c φ₀) p ↔ K (P.upperGap s p) := by
  refine ⟨fun ⟨q, hq, hqA, hqI⟩ => ?_, fun hK => ?_⟩
  · have hqK : K (P.upperGap s q) := not_not.1 fun e => hqI ⟨hqA, fun e' => e e'.1⟩
    exact cast (circleSetoid_le (r := Setoid.ker fun q => K (P.upperGap s q))
      (fun a => propext (h.mem_flipPoint_iff hs a).symm)
      (fun a => propext (h.mem_gluePoint_iff hs a).symm) (Setoid.symm' _ hq)) hqK
  · obtain ⟨w, hw, hwf⟩ := exists_fold_of_mem h hs hA hf hc ⟨p, hp.1⟩ hK
    exact ⟨w.1, circleSetoid_cutFace_le h hs hA hf hc hw,
      facePoints_of_circleSetoid h hs hA hw hp, fun e => e.2 hwf⟩

include hf hc in
/-- The face has one colour. -/
private theorem colour_eq_of_mem_face {κ : Component P.arc P.flipPoint (surgeryGlue h hs) x → Bool}
    (hκ₀ : ∀ u, κ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u)
    (hκ₁ : ∀ u, κ (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x u) = κ u)
    (hκ₂ : ∀ u, κ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u) ≠ κ u ↔
      K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1))
    {p q : Point P.count} (hp : facePoints h hs hA c φ₀ p) (hq : facePoints h hs hA c φ₀ q) :
    κ ⟨p, hp.1⟩ = κ ⟨q, hq.1⟩ := by
  classical
  have hle : flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) ≤
        Setoid.ker κ := flagSetoid_le (fun u => (hκ₀ u).symm) (fun u => (hκ₁ u).symm) fun u => by
    show κ u = κ (cutFace h hs hA c u)
    have e := cutFace_apply h hs hA hf hc u
    split_ifs at e with hu
    · rw [Subtype.ext e]
    · rw [show cutFace h hs hA c u = componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u from
        Subtype.ext (e.trans (surgeryGlue_of_not h hs hu).symm)]
      exact (not_not.1 fun e' => hu ((hκ₂ u).1 e')).symm
  exact hle (Setoid.trans' _ (Setoid.symm' _ hp.2) hq.2)

include hf hc in
/-- The face is connected along its kept sides. -/
private theorem eqvGen_facePoints {p q : Point P.count} (hp : facePoints h hs hA c φ₀ p)
    (hq : facePoints h hs hA c φ₀ q) :
    Relation.EqvGen (fun a b => facePoints h hs hA c φ₀ a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨
      b = P.pieceGlue (faceSides h hs hA c φ₀) a)) p q := by
  classical
  have hF := h.isFolding_surgery hs hA
  let R := fun a b => facePoints h hs hA c φ₀ a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨
    b = P.pieceGlue (faceSides h hs hA c φ₀) a)
  let T : Component P.arc P.flipPoint (surgeryGlue h hs) x → Prop := fun w =>
    facePoints h hs hA c φ₀ w.1 ∧ Relation.EqvGen R p w.1
  have step : ∀ {τ : Perm (Component P.arc P.flipPoint (surgeryGlue h hs) x)},
      (∀ w, flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
        (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) w (τ w)) →
      (∀ w : Component P.arc P.flipPoint (surgeryGlue h hs) x,
        facePoints h hs hA c φ₀ w.1 → R w.1 (τ w).1) → ∀ w, T w = T (τ w) := by
    intro τ hτ hτR w
    refine propext ⟨fun ⟨e, e'⟩ => ⟨⟨(τ w).2, Setoid.trans' _ e.2 (hτ w)⟩,
      .trans _ _ _ e' (.rel _ _ (hτR w e))⟩, fun ⟨e, e'⟩ => ?_⟩
    have hw : facePoints h hs hA c φ₀ w.1 :=
      ⟨w.2, Setoid.trans' _ e.2 (Setoid.symm' _ (hτ w))⟩
    exact ⟨hw, .trans _ _ _ e' (.symm _ _ (.rel _ _ (hτR w hw)))⟩
  have hle := flagSetoid_le (r₀ := componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
    (r₁ := componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (r₂ := cutFace h hs hA c)
    (r := Setoid.ker T) (step (flagSetoid_apply₀ _ _ _) fun w hw => ⟨hw, Or.inl rfl⟩)
    (step (flagSetoid_apply₁ _ _ _) fun w hw => ⟨hw, Or.inr (Or.inl rfl)⟩)
    (step (flagSetoid_apply₂ _ _ _) fun w hw => ⟨hw, Or.inr (Or.inr (by
      rw [cutFace_apply h hs hA hf hc w]
      split_ifs with hwf <;> simp [pieceGlue, faceSides, hw, hwf]))⟩)
  exact (cast (hle (Setoid.trans' _ (Setoid.symm' _ hp.2) hq.2))
    (⟨hp, .refl _⟩ : T ⟨p, hp.1⟩)).2

include hf hc in
/-- The Euler characteristic of the piece is that of the face. -/
private theorem pieceEuler_facePoints :
    P.pieceEuler (facePoints h hs hA c φ₀) (faceSides h hs hA c φ₀) =
      FlagSurface.eulerChar
        (componentPerm₀ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀)
        (componentPerm₁ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀)
        (componentPerm₂ (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀) := by
  classical
  have hg₂ : Function.Involutive (P.pieceGlue (faceSides h hs hA c φ₀)) := fun p => by
    by_cases hp : faceSides h hs hA c φ₀ p
    · simp [pieceGlue, hp, (faceSides_glue h hs hA hf hc p).2 hp, P.gluePoint_gluePoint]
    · simp [pieceGlue, hp]
  let E : Component (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀ ≃
      {p // facePoints h hs hA c φ₀ p} :=
    { toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.choose⟩, p.2.choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine pieceEuler_eq (G := hg₂.toPerm _) E rfl (fun _ => rfl) (fun _ => rfl) fun u => ?_
  show (cutFace h hs hA c u.1).1 = P.pieceGlue _ u.1.1
  have hp : facePoints h hs hA c φ₀ u.1.1 := ⟨u.1.2, u.2⟩
  rw [cutFace_apply h hs hA hf hc]
  split_ifs with hu <;> simp [pieceGlue, faceSides, hp, hu]

include hf hc in
/-- A side in the lakes off the folds is fixed and has no value. -/
private theorem cutFace_eq_self_of_lake {u : Component P.arc P.flipPoint (surgeryGlue h hs) x}
    (hk : C.kind u.1.1 = .lake) (hnf : ¬ (K (P.upperGap s u.1) ∧ P.IsStrip (P.upperGap s u.1))) :
    componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x u = u ∧ cutFace h hs hA c u = u ∧
      c u = 0 := by
  classical
  have e : P.gluePoint u.1 = u.1 := P.gluePoint_eq_self (by rw [hk]; decide)
  exact ⟨Subtype.ext ((surgeryGlue_of_not h hs hnf).trans e),
    Subtype.ext ((cutFace_apply h hs hA hf hc u).trans ((if_neg hnf).trans e)),
    not_not.1 fun e' => hnf ((hc u).1 e')⟩

include hf in
/-- Round a point of the cut component at most two flags are fixed. -/
private theorem eq_or_eq_of_fixed {u v w : Component P.arc P.flipPoint (surgeryGlue h hs) x}
    (hu : cutFace h hs hA c u = u) (hv : cutFace h hs hA c v = v) (hw : cutFace h hs hA c w = w)
    (huv : circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (cutFace h hs hA c) u v)
    (huw : circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (cutFace h hs hA c) u w) : v = u ∨ w = u ∨ v = w := by
  have hF := h.isFolding_surgery hs hA
  have hB := hf.isBorderedSurface_cut ((⟨hF.arc_arc, hF.flip_flip, hF.glue_glue, hF.arc_ne,
    hF.flip_ne, hF.arc_glue, hF.arc_ne_glue⟩ :
      IsBorderedSurface P.arc P.flipPoint (surgeryGlue h hs)).component x)
  obtain ⟨y, -, hy⟩ := existsUnique_other_fixed hB.invol₁ hB.ne₁ hB.invol₂ hu
  by_contra! hne
  exact hne.2.2 ((hy v ⟨hne.1, hv, huv⟩).trans (hy w ⟨hne.2.1, hw, huw⟩).symm)

variable (hface : IsSignedFace (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
    (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
    (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x)
    (fun u => Subtype.ext ((h.isFolding_surgery hs hA).glue_glue u.1)) c
    (fun u => surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true) φ₀)

include hf hc hface in
/-- At most two lake sides of the face end on the rim. -/
private theorem card_lake_rim_le :
    Nat.card {p // facePoints h hs hA c φ₀ p ∧ C.kind p.1 = .lake ∧ faceSides h hs hA c φ₀ p ∧
      P.IsCutRim (facePoints h hs hA c φ₀) (faceSides h hs hA c φ₀) p} ≤ 2 := by
  classical
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  refine le_trans (Nat.card_le_card_of_injective
    (fun p => (⟨Quotient.mk _ (⟨p.1, p.2.1.choose⟩ : Φ), ?_,
      ⟨⟨p.1, p.2.1.choose⟩, p.2.1.choose_spec, rfl⟩⟩ :
      {v : Quotient (circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
          (cutFace h hs hA c)) //
        IsLakeEnd _ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x) _ c v ∧
        ∃ u, flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
            (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀ u ∧
          Quotient.mk _ u = v})) fun p p' e => ?_) hface.ends
  · obtain ⟨hp, hk, hI, hR⟩ := p.2
    obtain ⟨w, hw, hwf⟩ := exists_fold_of_mem h hs hA hf hc ⟨p.1, hp.choose⟩
      ((isCutRim_facePoints_iff h hs hA hf hc hp).1 hR)
    obtain ⟨e₂, -, e₀⟩ :=
      cutFace_eq_self_of_lake h hs hA hf hc (u := ⟨p.1, hp.choose⟩) hk hI.2
    exact ⟨⟨_, rfl, e₂, e₀⟩, w, Quotient.sound (Setoid.symm' _ hw), (hc w).2 hwf⟩
  · obtain ⟨hp, hk, hI, hR⟩ := p.2
    obtain ⟨hp', hk', hI', -⟩ := p'.2
    set u : Φ := ⟨p.1, hp.choose⟩
    set u' : Φ := ⟨p'.1, hp'.choose⟩
    obtain ⟨w, hw, hwf⟩ :=
      exists_fold_of_mem h hs hA hf hc u ((isCutRim_facePoints_iff h hs hA hf hc hp).1 hR)
    have hwfix : cutFace h hs hA c w = w :=
      Subtype.ext ((cutFace_apply h hs hA hf hc w).trans (if_pos hwf))
    rcases eq_or_eq_of_fixed h hs hA hf (cutFace_eq_self_of_lake h hs hA hf hc hk hI.2).2.1
      (cutFace_eq_self_of_lake h hs hA hf hc hk' hI'.2).2.1 hwfix
      (Quotient.exact (congrArg Subtype.val e)) hw with e' | e' | e'
    · exact Subtype.ext (congrArg Subtype.val e').symm
    · exact absurd ((congrArg Subtype.val e') ▸ hwf) hI.2
    · exact absurd ((congrArg Subtype.val e').symm ▸ hwf) hI'.2

include hf hc hface in
/-- At most two marked lake sides of the face are off the rim. -/
private theorem card_lake_mark_le :
    Nat.card {p // facePoints h hs hA c φ₀ p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧
      ¬ P.IsCutRim (facePoints h hs hA c φ₀) (faceSides h hs hA c φ₀) p} ≤ 2 := by
  classical
  let Φ := Component P.arc P.flipPoint (surgeryGlue h hs) x
  let A := facePoints h hs hA c φ₀
  let P₂ := {p // A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧
    ¬ P.IsCutRim A (faceSides h hs hA c φ₀) p}
  let V := {v : Quotient (circleSetoid (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x)
      (cutFace h hs hA c)) //
    IsLakeMark _ (componentPerm₂ P.arc P.flipPoint (surgeryGlue h hs) x) _ c
        (fun u => surgeryPair h u.1 = u.1 ∧ C.mark u.1.1 = true) v ∧
      ∃ u, flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
          (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) φ₀ u ∧
        Quotient.mk _ u = v}
  have hnf : ∀ p : P₂, ¬ (K (P.upperGap s p.1) ∧ P.IsStrip (P.upperGap s p.1)) := fun p e =>
    p.2.2.2.2 ((isCutRim_facePoints_iff h hs hA hf hc p.2.1).2 e.1)
  let v : P₂ → V := fun p => ⟨Quotient.mk _ (⟨p.1, p.2.1.choose⟩ : Φ), ⟨by
    obtain ⟨hp, hk, hm, hR⟩ := p.2
    obtain ⟨e₂, -, e₀⟩ :=
      cutFace_eq_self_of_lake h hs hA hf hc (u := ⟨p.1, hp.choose⟩) hk (hnf p)
    exact ⟨_, rfl, e₂, e₀, (surgeryPair_eq_self_iff h _).2
      fun e => hR ((isCutRim_facePoints_iff h hs hA hf hc hp).2 e), hm⟩,
    fun w hw => not_not.1 fun e => p.2.2.2.2 ⟨w.1,
      circleSetoid_cutFace_le h hs hA hf hc (Setoid.symm' _ (Quotient.exact hw)),
      facePoints_of_circleSetoid h hs hA (Setoid.symm' _ (Quotient.exact hw)) p.2.1,
      fun e' => e'.2 ((hc w).1 e)⟩⟩,
    ⟨⟨p.1, p.2.1.choose⟩, p.2.1.choose_spec, rfl⟩⟩
  have hfib : ∀ a : V, (Finset.univ.filter fun p : P₂ => v p = a).card ≤ 2 := fun a => by
    by_contra hgt
    obtain ⟨p, hp, p', hp', p'', hp'', hne, hne', hne''⟩ :=
      Finset.two_lt_card.1 (not_le.1 hgt)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp' hp''
    have hfix : ∀ q : P₂, cutFace h hs hA c ⟨q.1, q.2.1.choose⟩ = ⟨q.1, q.2.1.choose⟩ := fun q =>
      (cutFace_eq_self_of_lake h hs hA hf hc q.2.2.1 (hnf q)).2.1
    rcases eq_or_eq_of_fixed h hs hA hf (hfix p) (hfix p') (hfix p'')
      (Quotient.exact (congrArg Subtype.val (hp.trans hp'.symm)))
      (Quotient.exact (congrArg Subtype.val (hp.trans hp''.symm))) with e | e | e
    · exact hne (Subtype.ext (congrArg (fun u : Φ => u.1) e).symm)
    · exact hne' (Subtype.ext (congrArg (fun u : Φ => u.1) e).symm)
    · exact hne'' (Subtype.ext (congrArg (fun u : Φ => u.1) e))
  have hmk : Nat.card V ≤ 1 := hface.marks
  rw [Nat.card_eq_fintype_card] at hmk
  show Nat.card P₂ ≤ 2
  rw [Nat.card_eq_fintype_card]
  exact (Finset.card_le_mul_card_image (f := v) Finset.univ 2 fun a _ => hfib a).trans
    (by
      have := (Finset.card_le_univ (Finset.univ.image v)).trans hmk
      omega)

include hf hc in
/-- If every curve of the face has a parallel above and one side is folded, then all are. -/
private theorem fold_of_parallel (hN : P.IsNormal)
    (hpar : ∀ p, facePoints h hs hA c φ₀ p → P.HasParallelAbove s p) {w₀ p : Point P.count}
    (hw₀ : facePoints h hs hA c φ₀ w₀) (hwf : K (P.upperGap s w₀) ∧ P.IsStrip (P.upperGap s w₀))
    (hp : facePoints h hs hA c φ₀ p) : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p) := by
  classical
  let A := facePoints h hs hA c φ₀
  let fold : Point P.count → Prop := fun p => K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
  have hstep : ∀ p, A p → fold p → fold (P.flipPoint p) := fun p hp hpf =>
    ⟨(h.mem_flipPoint_iff hs p).2 hpf.1, hN.isStrip_upperGap hs
      (hpar _ ((facePoints_flip h hs hA p).2 hp))
      (hpar _ ((facePoints_arc h hs hA _).2 ((facePoints_flip h hs hA p).2 hp)))⟩
  let T : Component P.arc P.flipPoint (surgeryGlue h hs) x → Prop := fun u => A u.1 ∧ fold u.1
  have hle : flagSetoid (componentPerm₀ P.arc P.flipPoint (surgeryGlue h hs) x)
      (componentPerm₁ P.arc P.flipPoint (surgeryGlue h hs) x) (cutFace h hs hA c) ≤
        Setoid.ker T := flagSetoid_le
    (fun u => propext (and_congr (facePoints_arc h hs hA u.1) (h.fold_iff hs u.1).1).symm)
    (fun u => propext ⟨fun e => ⟨(facePoints_flip h hs hA u.1).2 e.1, hstep u.1 e.1 e.2⟩,
      fun e => ⟨(facePoints_flip h hs hA u.1).1 e.1,
        P.flipPoint_flipPoint u.1 ▸ hstep _ e.1 e.2⟩⟩)
    fun u => by
      refine propext (and_congr ?_ ?_)
      · exact ⟨fun e => ⟨(cutFace h hs hA c u).2,
          Setoid.trans' _ e.2 (flagSetoid_apply₂ _ _ _ u)⟩, fun e => ⟨u.2,
          Setoid.trans' _ e.2 (Setoid.symm' _ (flagSetoid_apply₂ _ _ _ u))⟩⟩
      · rw [cutFace_apply h hs hA hf hc u]
        split_ifs with hu
        · exact Iff.rfl
        · exact (h.fold_iff hs u.1).2.1.symm
  exact (cast (hle (Setoid.trans' _ (Setoid.symm' _ hw₀.2) hp.2))
    (⟨hw₀, hwf⟩ : T ⟨w₀, hw₀.1⟩)).2

end FacePiece

/-- **The band disc in a negative component** that lies over no product cell. -/
theorem exists_isCutBandDisc (hN : P.IsNormal) (hconn : P.IsConnected) (hne : ∃ g, K g)
    {x : Point P.count} (hx : ¬ IsProductClass h hs x) (hneg : classKey h hs x < 0) :
    ∃ A I : Point P.count → Prop, P.IsCutBandDisc s A I ∧
      (∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) ∧
      ¬ ∀ p, A p → P.HasParallelAbove s p := by
  have hA := hN.isArcSystem
  obtain ⟨κ, hκ₀, hκ₁, hκ₂⟩ := exists_colour h hs hA (x := x) (by
    unfold classKey at hneg; omega)
  obtain ⟨c, L, φ₀, hf, hc, hface⟩ := exists_colour_face h hs hA hconn hne hneg hκ₀ hκ₁ hκ₂
  obtain ⟨w₀, hw₀, hcw₀⟩ := hface.exists_ne
  have hw₀' : facePoints h hs hA c φ₀ w₀.1 := ⟨w₀.2, hw₀⟩
  refine ⟨facePoints h hs hA c φ₀, faceSides h hs hA c φ₀,
    ⟨facePoints_arc h hs hA, facePoints_flip h hs hA,
      fun p hp => ⟨hp.1, facePoints_glue h hs hA hf hc hp.1 hp.2⟩,
      fun p => and_congr (facePoints_arc h hs hA p) (not_congr (h.fold_iff hs p).1),
      faceSides_glue h hs hA hf hc, ⟨w₀.1, hw₀', fun e => e.2 ((hc w₀).1 hcw₀)⟩,
      fun p q hp hq => eqvGen_facePoints h hs hA hf hc hp hq,
      (pieceEuler_facePoints h hs hA hf hc).trans hface.eulerChar,
      fun p hp hI => (not_not.1 fun e => hI ⟨hp, e⟩).2, ?_, ?_⟩,
    fun p hp hI => h.inward _ (not_not.1 fun e => hI ⟨hp, e⟩).1, fun hpar => ?_⟩
  · intro p q hp hpr hq he
    by_contra hne
    have hK : K (P.upperGap s p) := (isCutRim_facePoints_iff h hs hA hf hc hp).1 hpr
    obtain rfl : q = surgeryPair h p := by
      rw [surgeryPair_of_mem h hK]
      exact (upperMate_spec (h.inward _ hK)).2.2.2.2.2 q he.symm hne
    obtain ⟨w, hw, hwf⟩ := exists_fold_of_mem h hs hA hf hc ⟨p, hp.1⟩ hK
    exact colour_pair_ne h hs hA hκ₁ hκ₂ (IsFlowOn.circleSetoid_cut_le _ hw) hwf hq.1
      (colour_eq_of_mem_face h hs hA hf hc hκ₀ hκ₁ hκ₂ hq hp)
  · have hone := card_lake_rim_le h hs hA hf hc hface
    have htwo := card_lake_mark_le h hs hA hf hc hface
    omega
  · exact hx (isProductClass_of_forall_fold h hs hA (facePoints_arc h hs hA)
      (facePoints_flip h hs hA)
      (fun p hp => fold_of_parallel h hs hA hf hc hN hpar hw₀' ((hc w₀).1 hcw₀) hp) hw₀' w₀.2)

include hs in
/-- **When the surgery at a component of inward gaps saves nothing, a best surface has a cut band
disc** with inward frontier gaps whose curves have not all a parallel above. -/
theorem IsBestSurface.exists_isCutBandDisc {x₀ : Place P.count} (hx₀ : P.IsInwardGap s x₀)
    (hP : P.IsBestSurface s) (hG : C.IsGoodStage)
    (hle : 4 * gapEuler hs hx₀ ≤
      2 * ((lakeSegmentCount hs hx₀ : ℤ) - lakeStripCount hs hx₀) + markedSegmentCount hs hx₀) :
    ∃ A I : Point P.count → Prop, P.IsCutBandDisc s A I ∧
      (∀ p, A p → ¬ I p → P.IsInwardGap s (P.upperGap s p)) ∧
      ¬ ∀ p, A p → P.HasParallelAbove s p := by
  obtain ⟨h, x, hx, hneg⟩ := hP.exists_classKey_neg hs hx₀ hG hle
  exact Pattern.exists_isCutBandDisc h hs hP.isNormal hP.isLeast.isConnected
    ⟨x₀, Setoid.refl' _ _⟩ hx hneg

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
