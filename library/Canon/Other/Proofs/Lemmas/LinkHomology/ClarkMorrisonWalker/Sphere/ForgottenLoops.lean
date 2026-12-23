import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.HomogeneousLoops

/-!
# Loops that classes forget

The classes forget a loop of the pole off a link when it is trivial seen from every drawn link
along every isotopy. For a drawn link it is enough that it is trivial seen from the link itself.

## Main definitions

* `ClarkMorrisonWalker.IsForgotten`.

## Main results

* `ClarkMorrisonWalker.isForgotten_iff_of_family`, `ClarkMorrisonWalker.isForgotten_iff_of_pairs`;
* `ClarkMorrisonWalker.isForgotten_iff_transport`, `ClarkMorrisonWalker.IsForgotten.of_drawn`.
-/

noncomputable section

open Set Function CategoryTheory
open scoped ContDiff

namespace Canon

open SphereTurn SphereIsotopy

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}

variable (cls) in
/-- The rotations of the link along loops near `γ` act as the identity, seen from any drawn
link. -/
def IsForgotten (A : Link) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ (X : DrawnDiagram) (a : SphereIsotopy X.link.toSphereLink A.toSphereLink),
    a.AvoidsPole → IsTrivialNear cls X a γ

variable {A B : Link} {γ γ' : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- Along a continuous family of loops being forgotten does not change. -/
theorem isForgotten_iff_of_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hc : Continuous (uncurry Γ)) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, A.IsLoopOff (Γ x)) :
    IsForgotten cls A (Γ 0) ↔ IsForgotten cls A (Γ 1) :=
  forall₂_congr fun _ _ => imp_congr_right fun ha => isTrivialNear_iff_of_family ha hc hΓ

/-- Along a continuous family of paths of pairs being forgotten does not change. -/
theorem isForgotten_iff_of_pairs {Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {w : ℝ → ℝ → ℝ}
    (hY : Continuous (uncurry Y)) (hw : Continuous (uncurry w))
    (h : ∀ x ∈ Icc (0 : ℝ) 1, A.IsPairLoopOff (Y x) (w x)) :
    IsForgotten cls A (fun s => homPoint (Y 0 s) (w 0 s)) ↔
      IsForgotten cls A (fun s => homPoint (Y 1 s) (w 1 s)) := by
  -- outside the interval the family is stopped
  let c : ℝ → ℝ := fun x => projIcc (0 : ℝ) 1 zero_le_one x
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcy : Continuous fun z : ℝ × ℝ => Y (c z.1) z.2 :=
    hY.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hcw : Continuous fun z : ℝ × ℝ => w (c z.1) z.2 :=
    hw.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have e : ∀ x ∈ Icc (0 : ℝ) 1, c x = x := fun x hx => by
    simp only [c, projIcc_of_mem zero_le_one hx]
  have key := isForgotten_iff_of_family (cls := cls) (A := A)
    (Γ := fun x s => homPoint (Y (c x) s) (w (c x) s))
    (continuous_homPoint hcy hcw fun z => (h _ (Subtype.coe_prop _)).ne_zero z.2)
    fun x hx => (h _ (Subtype.coe_prop _)).isLoopOff
      (hY.comp (continuous_const.prodMk continuous_id))
      (hw.comp (continuous_const.prodMk continuous_id))
  simpa [e 0 (left_mem_Icc.2 zero_le_one), e 1 (right_mem_Icc.2 zero_le_one)] using key

theorem isTrivialNear_congr {X : DrawnDiagram}
    {a a' : SphereIsotopy X.link.toSphereLink A.toSphereLink}
    (h : a.IsIsotopicIn {pole}ᶜ a') {q : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsTrivialNear cls X a q ↔ IsTrivialNear cls X a' q := by
  refine exists_congr fun δ => and_congr_right fun _ => forall_congr' fun p =>
    imp_congr_right fun hp => imp_congr_right fun _ => ?_
  have ha := h.staysIn_left
  have ha' := h.staysIn_right
  have t := avoidsPole_turn _ hp
  have hr : a.reverse.IsIsotopicIn {pole}ᶜ a'.reverse := by
    have r := StaysIn.reverse (U := {pole}ᶜ) ha
    have r' := StaysIn.reverse (U := {pole}ᶜ) ha'
    exact ((((isIsotopicIn_trans_refl (U := {pole}ᶜ) r).symm.trans
      ((isIsotopicIn_trans_reverse (U := {pole}ᶜ) ha').symm.congr_left r)).trans
        (isIsotopicIn_trans_assoc (U := {pole}ᶜ) r ha' r').symm).trans
          (IsIsotopicIn.congr_right (U := {pole}ᶜ) r'
            ((h.symm.congr_left r).trans (isIsotopicIn_reverse_trans (U := {pole}ᶜ) ha)))).trans
              (isIsotopicIn_refl_trans r')
  have e := ((IsIsotopicIn.congr_right (U := {pole}ᶜ) (StaysIn.reverse (U := {pole}ᶜ) ha)
    (IsIsotopicIn.congr_right (U := {pole}ᶜ) t h))).trans (hr.congr_left (ha'.trans t))
  have he := trackHom_eq_of_isIsotopicOff e.staysIn_left e.staysIn_right e
  exact ⟨fun H _ _ => he ▸ H hp e.staysIn_left, fun H _ _ => he.symm ▸ H hp e.staysIn_right⟩

/-- A loop moved along an isotopy, off its stages, stays forgotten or not. -/
theorem isForgotten_iff_transport {g : SphereIsotopy A.toSphereLink B.toSphereLink}
    (hg : g.AvoidsPole) {P : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} (hP : ContDiff ℝ ∞ (uncurry P))
    (hn : ∀ τ s, ‖P τ s‖ = 1) (h0 : ∀ τ s, s ≤ 0 → P τ s = pole)
    (h1 : ∀ τ s, 1 ≤ s → P τ s = pole) (hne : ∀ i τ s t, g.curve i τ t ≠ P τ s)
    (hlow : ∀ τ, τ ≤ 0 → P τ = P 0) (hhigh : ∀ τ, 1 ≤ τ → P τ = P 1) :
    IsForgotten cls B (P 1) ↔ IsForgotten cls A (P 0) := by
  refine ⟨fun H X a ha => (isTrivialNear_iff_transport ha hg hP hn h0 h1 hne hlow hhigh).1
    (H X _ (ha.trans hg)), fun H X a ha => ?_⟩
  have hg' : g.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) hg
  refine (isTrivialNear_congr ?_).1
    ((isTrivialNear_iff_transport (ha.trans hg') hg hP hn h0 h1 hne hlow hhigh).2
      (H X _ (ha.trans hg')))
  exact ((isIsotopicIn_trans_assoc (U := {pole}ᶜ) ha hg' hg).trans
    ((isIsotopicIn_reverse_trans (U := {pole}ᶜ) hg).congr_left ha)).trans
      (isIsotopicIn_trans_refl ha)

/-- A loop at rest moved along an isotopy that does not meet it stays forgotten or not. -/
theorem isForgotten_iff_of_isotopy {g : SphereIsotopy A.toSphereLink B.toSphereLink}
    (hg : g.AvoidsPole) (hγ : IsRestingPath γ)
    (hne : ∀ i τ s t, g.curve i τ t ≠ γ s) :
    IsForgotten cls B γ ↔ IsForgotten cls A γ :=
  isForgotten_iff_transport hg (P := fun _ => γ) (hγ.smooth.comp contDiff_snd)
    (fun _ => hγ.norm_eq) (fun _ => hγ.eq_of_nonpos) (fun _ => hγ.eq_of_one_le) hne
    (fun _ _ => rfl) fun _ _ => rfl

variable (hF : IsMovieFunctor hsq cls)

include hF

theorem isForgotten_const (A : Link) : IsForgotten cls A fun _ => pole :=
  fun _ _ ha => isTrivialNear_const ha hF

theorem isForgotten_join_iff (hγ : A.IsLoopOff γ) (hγ' : A.IsLoopOff γ')
    (h' : IsForgotten cls A γ') :
    IsForgotten cls A (joinLoops γ γ') ↔ IsForgotten cls A γ :=
  forall₂_congr fun X a => imp_congr_right fun ha =>
    isTrivialNear_join_iff ha hF hγ hγ' (h' X a ha)

/-- For the link of a drawn diagram it is enough to be trivial seen from itself. -/
theorem IsForgotten.of_drawn (X : DrawnDiagram)
    (hγ : X.link.IsLoopOff γ) (h : IsTrivialNear cls X (SphereIsotopy.refl _) γ) :
    IsForgotten cls X.link γ := by
  intro W a ha
  have hx := avoidsPole_refl X.link.avoidsPole_toSphereLink
  obtain ⟨δ, hδ, hK⟩ := exists_isTrivialNear_iff (cls := cls) hx hγ
  obtain ⟨δ', hδ', hK'⟩ := exists_isTrivialNear_iff (cls := cls) ha hγ
  obtain ⟨q, hq, hd⟩ := hγ.exists_isPolePath_near (lt_min hδ hδ')
  refine ((hK' γ hγ fun s => by simpa using hδ').2 q hq fun s =>
    (hd s).trans_le (min_le_right _ _)).1 fun _ hav => ?_
  have k := ((hK γ hγ fun s => by simpa using hδ).2 q hq fun s =>
    (hd s).trans_le (min_le_left _ _)).2 h
  have ha' : a.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  have t := avoidsPole_turn _ hq
  have hb := (hx.trans t).trans (StaysIn.reverse (U := {pole}ᶜ) hx)
  have e : ((a.trans (((SphereIsotopy.refl X.link.toSphereLink).trans ((SphereIsotopy.refl
      X.link.toSphereLink).turn hq.toIsRestingPath)).trans (SphereIsotopy.refl
        X.link.toSphereLink).reverse)).trans a.reverse).IsIsotopicIn {pole}ᶜ
          ((a.trans ((SphereIsotopy.refl X.link.toSphereLink).turn hq.toIsRestingPath)).trans
            a.reverse) :=
    IsIsotopicIn.congr_right (U := {pole}ᶜ) ha' (IsIsotopicIn.congr_left ha
      (((IsIsotopicIn.congr_left (U := {pole}ᶜ) (hx.trans t)
        (IsIsotopicIn.of_curve_eq (g := SphereIsotopy.refl X.link.toSphereLink) ?_
          (StaysIn.reverse (U := {pole}ᶜ) hx))).trans
            (isIsotopicIn_trans_refl (hx.trans t))).trans (isIsotopicIn_refl_trans t)))
  · rw [← trackHom_eq_of_isIsotopicOff e.staysIn_left e.staysIn_right e,
      hF.cls_trans (ha.trans hb) ha', hF.cls_trans ha hb, k hq _, Category.comp_id,
      ← hF.cls_trans ha ha']
    exact (IsMovieFunctor.cls_eq_of_isIsotopicOff (isIsotopicIn_trans_reverse ha)).trans
      (hF.cls_refl W (avoidsPole_refl (Link.avoidsPole_toSphereLink _)))
  · funext i s t
    exact congrArg (X.link.toSphereLink.curve i) (CircleReparam.id.toFun_symm t)

end ClarkMorrisonWalker

end Canon

end
