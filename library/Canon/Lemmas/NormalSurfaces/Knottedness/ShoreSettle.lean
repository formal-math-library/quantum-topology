/-
Settling a pair of neighbours along an edge from a glued region to lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurvePinch
import Canon.Lemmas.NormalSurfaces.Knottedness.BandSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.DeletePair

/-!
# Settled pairs on shores

Neighbours next to a tail on an edge from a lake to a glued region, joined in the lake, are joined
in the glued region by a band and then in the lake beyond by another. The eight copies of the two
points then are a union of components of class zero, the cost does not rise and all other points
stay on their curves.

## Main definitions

* `PatternedComplex.Pattern.IsPairCopy`.

## Main results

* `PatternedComplex.Pattern.exists_settled_shore`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

namespace Pattern

variable {U : C.Pattern}

/-- The copies of two points on the darts of their edge. -/
def IsPairCopy (U : C.Pattern) (a₀ a₁ z : Point U.count) : Prop :=
  z = a₀ ∨ z = a₁ ∨ z = U.flipPoint a₀ ∨ z = U.flipPoint a₁ ∨
    z = U.gluePoint (U.flipPoint a₀) ∨ z = U.gluePoint (U.flipPoint a₁) ∨
      z = U.flipPoint (U.gluePoint (U.flipPoint a₀)) ∨
        z = U.flipPoint (U.gluePoint (U.flipPoint a₁))

/-- Points paired by arcs along their darts have signed numbers zero. -/
theorem signedCount_part_eq_zero {s : Point U.count → Bool} (hs : U.IsCoorientation s)
    {keep : Point U.count → Prop} (hM : U.IsPartition keep)
    (hpair : ∀ z, keep z → (U.arc z).1 = z.1) (d : Fin C.size) :
    (part hM).signedCount (s ∘ oldPoint keep) d = 0 := by
  refine (signedCount_part hM s d).trans ?_
  let K := keptNumbers keep d
  have hK : ∀ i, i ∈ K ↔ keep ⟨d, i⟩ := fun i => by simp [K, keptNumbers]
  let g : ∀ i ∈ K, Fin (U.count d) := fun i hi => Fin.cast
    (congrArg U.count (hpair _ ((hK i).1 hi))) (U.arc ⟨d, i⟩).2
  have hg : ∀ i hi, (⟨d, g i hi⟩ : Point U.count) = U.arc ⟨d, i⟩ := fun i hi =>
    Point.ext_val (hpair _ ((hK i).1 hi)).symm rfl
  refine Finset.sum_involution g (fun i hi => ?_) (fun i hi _ e => ?_)
    (fun i hi => (hK _).2 ?_) fun i hi => ?_
  · exact (by decide : ∀ b c : Bool, c = !b → sideSign b + sideSign c = 0) _ _
      ((congrArg s (hg i hi)).trans (hs.arc _))
  · exact U.arc_ne ⟨d, i⟩ ((hg i hi).symm.trans (congrArg (Sigma.mk d) e))
  · exact (hg i hi) ▸ (hM.arc _).2 ((hK i).1 hi)
  · have e := (hg _ (by rw [hK, hg i hi]; exact (hM.arc _).2 ((hK i).1 hi))).trans
      ((congrArg U.arc (hg i hi)).trans (U.arc_arc _))
    exact eq_of_heq (Sigma.mk.inj e).2

/-- A band between two glued points keeps the arcs outside glued regions. -/
private theorem band_arc_of_not_glued {low high : Point U.count} (hu : U.IsBandable low high)
    (klow : C.kind low.1 = .glued) (khigh : C.kind high.1 = .glued) {z : Point U.count}
    (hz : C.kind z.1 ≠ .glued) : (band hu).arc z = U.arc z := by
  set g₁ := U.gluePoint low with hg₁
  set g₀ := U.gluePoint high with hg₀
  have kg : ∀ {z : Point U.count}, C.kind z.1 = .glued → C.kind (U.gluePoint z).1 = .glued :=
    fun {z} hz => by rw [fst_gluePoint, C.kind_glue, hz]
  let τ₁ : Perm (Point U.count) := repair U.arc low high
  have hτ₁ : ∀ z, τ₁ (τ₁ z) = z := repair_repair U.arc_arc
  have hband : (band hu).arc = repair τ₁ g₁ g₀ := rfl
  have hreg' : ∀ z : Point U.count, C.SameRegion z.1 (τ₁ z).1 :=
    (hu.facing.isChordSystem_repair U.isChordSystem).sameRegion
  have hz' : ∀ {y : Point U.count}, C.kind y.1 = .glued → z ≠ y ∧ z ≠ U.arc y := fun {y} hy =>
    ⟨fun e => hz (e ▸ hy),
      fun e => hz (e ▸ (C.kind_eq_of_sameRegion (U.sameRegion_arc y)).trans hy)⟩
  have hz₁ : ∀ {y : Point U.count}, C.kind y.1 = .glued → z ≠ τ₁ y := fun {y} hy e =>
    hz (e ▸ (C.kind_eq_of_sameRegion (hreg' y)).trans hy)
  exact (congrFun (congrArg _ hband) z).trans ((repair_of_ne hτ₁ (hz' (kg klow)).1
    (hz₁ (kg klow)) (hz' (kg khigh)).1 (hz₁ (kg khigh))).trans
      (repair_of_ne U.arc_arc (hz' klow).1 (hz' klow).2 (hz' khigh).1 (hz' khigh).2))

/-- A band between two glued points pairs them and their glued copies. -/
private theorem band_arc_glued_pair {low high : Point U.count} (hu : U.IsBandable low high)
    (klow : C.kind low.1 = .glued) (hne₁ : low ≠ high) :
    (band hu).arc low = high ∧ (band hu).arc (U.gluePoint low) = U.gluePoint high := by
  set g₁ := U.gluePoint low with hg₁
  set g₀ := U.gluePoint high with hg₀
  let τ₁ : Perm (Point U.count) := repair U.arc low high
  have hτ₁ : ∀ z, τ₁ (τ₁ z) = z := repair_repair U.arc_arc
  have hband : (band hu).arc = repair τ₁ g₁ g₀ := rfl
  obtain ⟨v1, -, -, -⟩ := repair_apply U.arc_arc U.arc_ne hne₁
  have hreg : ∀ {z : Point U.count}, C.SameRegion low.1 z.1 → z ≠ g₁ ∧ z ≠ g₀ := fun {z} hz =>
    ⟨fun e => not_sameRegion_gluePoint klow (Perm.SameCycle.refl _ _) (by rw [e] at hz; exact hz),
      fun e => not_sameRegion_gluePoint klow hu.facing.sameRegion (by rw [e] at hz; exact hz)⟩
  have hlowhigh : (band hu).arc low = high := by
    have hr := hreg (z := low) (Perm.SameCycle.refl _ _)
    have hr' := hreg (z := high) hu.facing.sameRegion
    refine (congrFun (congrArg _ hband) low).trans
      ((repair_of_ne hτ₁ hr.1 (fun e => hr'.1 ?_) hr.2 fun e => hr'.2 ?_).trans ?_)
    · exact v1.symm.trans ((congrArg τ₁ e).trans (hτ₁ g₁))
    · exact v1.symm.trans ((congrArg τ₁ e).trans (hτ₁ g₀))
    · exact v1
  refine ⟨hlowhigh, ?_⟩
  have := (band hu).arc_gluePoint low
  rw [hlowhigh] at this
  exact this

/-- The sets kept by both bands. -/
private theorem band_band_iff {low high : Point U.count} (hu : U.IsBandable low high)
    (hv : (band hu).IsBandable (U.flipPoint (U.gluePoint low)) (U.flipPoint (U.gluePoint high)))
    (hfk : C.kind (U.flipPoint (U.gluePoint low)).1 ≠ .glued) (hne₁ : low ≠ high)
    (hne₂ : U.flipPoint (U.gluePoint low) ≠ U.flipPoint (U.gluePoint high))
    {S : Point U.count → Prop} (ha : ∀ z, S (U.arc z) ↔ S z)
    (hf : ∀ z, S (U.flipPoint z) ↔ S z) (hlh : S low ↔ S high)
    (hg : S (U.gluePoint low) ↔ S (U.gluePoint high)) (z : Point U.count) :
    S ((band hv).arc z) ↔ S z := by
  let τ₁ : Perm (Point U.count) := repair U.arc low high
  have hτ₁ : ∀ z, τ₁ (τ₁ z) = z := repair_repair U.arc_arc
  have hband : (band hu).arc = repair τ₁ (U.gluePoint low) (U.gluePoint high) := rfl
  have e₁ : ∀ z, S (τ₁ z) ↔ S z := repair_iff U.arc_arc U.arc_ne hne₁ ha hlh
  have e₂ : ∀ z, S ((band hu).arc z) ↔ S z := fun z => by
    rw [hband]
    exact repair_iff hτ₁ (repair_ne U.arc_ne) (fun e => hne₂ (congrArg U.flipPoint e)) e₁ hg z
  rw [show (band hv).arc = _ from band_eq_repair_of_lake hv hfk]
  exact repair_iff (band hu).arc_arc (band hu).arc_ne hne₂ e₂ (by rw [hf, hf, hg]) z

/-- With four pairs, the copies are a part of signed numbers zero. -/
private theorem isPartition_pairCopy {a₀ a₁ : Point U.count}
    {u : U.IsBandable (U.flipPoint a₁) (U.flipPoint a₀)}
    (hv : (band u).IsBandable (U.flipPoint (U.gluePoint (U.flipPoint a₁)))
      (U.flipPoint (U.gluePoint (U.flipPoint a₀)))) {s : Point U.count → Bool}
    (hs₂ : (band hv).IsCoorientation s) (hd : a₁.1 = a₀.1) (hk : C.kind a₀.1 = .lake)
    (hk'' : C.kind (C.flip (C.glue (C.flip a₀.1))) = .lake)
    (hA : (band hv).arc a₀ = a₁) (hR : (band hv).arc (U.flipPoint a₁) = U.flipPoint a₀)
    (hG : (band hv).arc (U.gluePoint (U.flipPoint a₁)) = U.gluePoint (U.flipPoint a₀))
    (hF : (band hv).arc (U.flipPoint (U.gluePoint (U.flipPoint a₁))) =
      U.flipPoint (U.gluePoint (U.flipPoint a₀))) :
    ∃ hM : (band hv).IsPartition (U.IsPairCopy a₀ a₁),
      ∀ d, (part hM).signedCount (s ∘ oldPoint (U.IsPairCopy a₀ a₁)) d = 0 := by
  revert u hv hs₂ hA hR hG hF
  set low := U.flipPoint a₁ with hlow
  set high := U.flipPoint a₀ with hhigh
  set g₁ := U.gluePoint low with hg₁
  set g₀ := U.gluePoint high with hg₀
  set f₁ := U.flipPoint g₁ with hf₁
  set f₀ := U.flipPoint g₀ with hf₀
  intro u hv hs₂ hA hR hG hF
  have dhigh : high.1 = C.flip a₀.1 := fst_flipPoint U a₀
  have dlow : low.1 = C.flip a₀.1 := by rw [hlow, fst_flipPoint, hd]
  have dg₀ : g₀.1 = C.glue (C.flip a₀.1) := by rw [hg₀, fst_gluePoint, dhigh]
  have dg₁ : g₁.1 = C.glue (C.flip a₀.1) := by rw [hg₁, fst_gluePoint, dlow]
  have df₀ : f₀.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₀, fst_flipPoint, dg₀]
  have df₁ : f₁.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₁, fst_flipPoint, dg₁]
  have kf₁ : C.kind f₁.1 = .lake := df₁ ▸ hk''
  have kf₀ : C.kind f₀.1 = .lake := df₀ ▸ hk''
  have ka₁ : C.kind a₁.1 = .lake := hd ▸ hk
  have hcopy : ∀ z, U.IsPairCopy a₀ a₁ z ↔ z = a₀ ∨ z = a₁ ∨ z = high ∨ z = low ∨ z = g₀ ∨
      z = g₁ ∨ z = f₀ ∨ z = f₁ := fun z => Iff.rfl
  have hflipa : U.flipPoint high = a₀ ∧ U.flipPoint low = a₁ :=
    ⟨U.flipPoint_flipPoint a₀, U.flipPoint_flipPoint a₁⟩
  have back : ∀ {z y : Point U.count}, (band hv).arc z = y → (band hv).arc y = z :=
    fun {z y} e => e ▸ (band hv).arc_arc z
  have hMa : ∀ z, U.IsPairCopy a₀ a₁ z → U.IsPairCopy a₀ a₁ ((band hv).arc z) := fun z hz => by
    have step : ∀ {p q : Point U.count}, (band hv).arc p = q → U.IsPairCopy a₀ a₁ q →
        U.IsPairCopy a₀ a₁ ((band hv).arc p) := fun e h => e.symm ▸ h
    rcases (hcopy z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [step hA (by simp [hcopy]), step (back hA) (by simp [hcopy]),
      step (back hR) (by simp [hcopy]), step hR (by simp [hcopy]),
      step (back hG) (by simp [hcopy]), step hG (by simp [hcopy]),
      step (back hF) (by simp [hcopy]), step hF (by simp [hcopy])]
  have hMf : ∀ z, U.IsPairCopy a₀ a₁ z → U.IsPairCopy a₀ a₁ (U.flipPoint z) := fun z hz => by
    rcases (hcopy z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hcopy, hflipa.1, hflipa.2, ← hlow, ← hhigh, ← hf₀, ← hf₁,
        hf₀ ▸ U.flipPoint_flipPoint g₀,
        hf₁ ▸ U.flipPoint_flipPoint g₁]
  have hMg : ∀ z, U.IsPairCopy a₀ a₁ z → U.IsPairCopy a₀ a₁ (U.gluePoint z) := fun z hz => by
    have fix_ : ∀ {y : Point U.count}, C.kind y.1 = .lake → U.gluePoint y = y := fun {y} hy =>
      U.gluePoint_eq_self (by rw [hy]; decide)
    rcases (hcopy z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hcopy, fix_ hk, fix_ ka₁, fix_ kf₀, fix_ kf₁, ← hg₀, ← hg₁,
        hg₀ ▸ U.gluePoint_gluePoint high, hg₁ ▸ U.gluePoint_gluePoint low]
  have hM : (band hv).IsPartition (U.IsPairCopy a₀ a₁) := ⟨
    fun z => ⟨fun e => (band hv).arc_arc z ▸ hMa _ e, hMa z⟩,
    fun z => ⟨fun e => U.flipPoint_flipPoint z ▸ hMf _ e, hMf z⟩,
    fun z => ⟨fun e => U.gluePoint_gluePoint z ▸ hMg _ e, hMg z⟩⟩
  refine ⟨hM, fun d => signedCount_part_eq_zero hs₂ hM ?_ d⟩
  intro y hy
  have key : ∀ {p q : Point U.count}, (band hv).arc p = q → p.1 = q.1 → y = p ∨ y = q →
      ((band hv).arc y).1 = y.1 := fun {p q} e e' o => by
    rcases o with rfl | rfl
    · exact (congrArg Sigma.fst e).trans e'.symm
    · exact (congrArg Sigma.fst (back e)).trans e'
  rcases (hcopy y).1 hy with o | o | o | o | o | o | o | o
  exacts [key hA hd.symm (Or.inl o), key hA hd.symm (Or.inr o),
    key hR (dlow.trans dhigh.symm) (Or.inr o), key hR (dlow.trans dhigh.symm) (Or.inl o),
    key hG (dg₁.trans dg₀.symm) (Or.inr o), key hG (dg₁.trans dg₀.symm) (Or.inl o),
    key hF (df₁.trans df₀.symm) (Or.inr o), key hF (df₁.trans df₀.symm) (Or.inl o)]

/-- Both bands leave the other points on their curves. -/
private theorem sameCurve_band_band {a₀ a₁ : Point U.count}
    (hu : U.IsBandable (U.flipPoint a₁) (U.flipPoint a₀))
    (hv : (band hu).IsBandable (U.flipPoint (U.gluePoint (U.flipPoint a₁)))
      (U.flipPoint (U.gluePoint (U.flipPoint a₀))))
    (hd : a₁.1 = a₀.1) (hk : C.kind a₀.1 = .lake) (hk' : C.kind (C.flip a₀.1) = .glued)
    (hk'' : C.kind (C.flip (C.glue (C.flip a₀.1))) = .lake) (harc : U.arc a₀ = a₁)
    (hne : U.arc (U.flipPoint a₁) ≠ U.flipPoint a₀) (hne₁ : U.flipPoint a₁ ≠ U.flipPoint a₀)
    (hne₂' : (band hu).arc (U.flipPoint (U.gluePoint (U.flipPoint a₁))) ≠
      U.flipPoint (U.gluePoint (U.flipPoint a₀)))
    {T : Point U.count → Prop} (hTa : ∀ z, T (U.arc z) ↔ T z)
    (hTf : ∀ z, T (U.flipPoint z) ↔ T z) (hT₀ : T (U.gluePoint (U.flipPoint a₀)))
    (hT₁ : ¬ T (U.gluePoint (U.flipPoint a₁))) {z w : Point U.count}
    (hz : ¬ U.IsPairCopy a₀ a₁ z) (hw : ¬ U.IsPairCopy a₀ a₁ w) (hzw : U.SameCurve z w) :
    (band hv).SameCurve z w := by
  set low := U.flipPoint a₁ with hlow
  set high := U.flipPoint a₀ with hhigh
  set g₁ := U.gluePoint low with hg₁
  set g₀ := U.gluePoint high with hg₀
  set f₁ := U.flipPoint g₁ with hf₁
  set f₀ := U.flipPoint g₀ with hf₀
  have dhigh : high.1 = C.flip a₀.1 := fst_flipPoint U a₀
  have dlow : low.1 = C.flip a₀.1 := by rw [hlow, fst_flipPoint, hd]
  have dg₀ : g₀.1 = C.glue (C.flip a₀.1) := by rw [hg₀, fst_gluePoint, dhigh]
  have dg₁ : g₁.1 = C.glue (C.flip a₀.1) := by rw [hg₁, fst_gluePoint, dlow]
  have df₀ : f₀.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₀, fst_flipPoint, dg₀]
  have df₁ : f₁.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₁, fst_flipPoint, dg₁]
  have klow : C.kind low.1 = .glued := dlow ▸ hk'
  have khigh : C.kind high.1 = .glued := dhigh ▸ hk'
  have kg : ∀ {z : Point U.count}, C.kind z.1 = .glued → C.kind (U.gluePoint z).1 = .glued :=
    fun {z} hz => by rw [fst_gluePoint, C.kind_glue, hz]
  have kf₁ : C.kind f₁.1 = .lake := df₁ ▸ hk''
  have kf₀ : C.kind f₀.1 = .lake := df₀ ▸ hk''
  have ka₁ : C.kind a₁.1 = .lake := hd ▸ hk
  let τ₁ : Perm (Point U.count) := repair U.arc low high
  have hτ₁ : ∀ z, τ₁ (τ₁ z) = z := repair_repair U.arc_arc
  have hτ₁' : ∀ z, τ₁ z ≠ z := repair_ne U.arc_ne
  have hband : (band hu).arc = repair τ₁ g₁ g₀ := rfl
  have hgne : g₁ ≠ g₀ := fun e => hne₁ (U.gluePoint.injective e)
  have hgg : (band hu).arc g₁ = g₀ := (band_arc_glued_pair hu klow hne₁).2
  have hne₂ : f₁ ≠ f₀ := fun e => hgne (U.flipPoint.injective e)
  have hfk : C.kind f₁.1 ≠ .glued := by rw [kf₁]; decide
  have hflipa : U.flipPoint high = a₀ ∧ U.flipPoint low = a₁ :=
    ⟨U.flipPoint_flipPoint a₀, U.flipPoint_flipPoint a₁⟩
  have hcopy : ∀ z, U.IsPairCopy a₀ a₁ z ↔ z = a₀ ∨ z = a₁ ∨ z = high ∨ z = low ∨ z = g₀ ∨
      z = g₁ ∨ z = f₀ ∨ z = f₁ := fun z => Iff.rfl
  have hnot : ∀ {y : Point U.count}, ¬ U.IsPairCopy a₀ a₁ y → y ≠ low ∧ y ≠ high ∧ y ≠ a₁ ∧
      y ≠ a₀ ∧ y ≠ f₁ ∧ y ≠ f₀ ∧ y ≠ g₁ ∧ y ≠ g₀ := fun {y} hy => by
    simp only [hcopy, not_or] at hy
    exact ⟨hy.2.2.2.1, hy.2.2.1, hy.2.1, hy.1, hy.2.2.2.2.2.2.2, hy.2.2.2.2.2.2.1,
      hy.2.2.2.2.2.1, hy.2.2.2.2.1⟩
  obtain ⟨z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈⟩ := hnot hz
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈⟩ := hnot hw
  have hlk : ∀ {y p : Point U.count}, C.kind p.1 = .lake → C.kind y.1 = .glued → y ≠ p :=
    fun {y p} hp hy e => by rw [e, hp] at hy; exact absurd hy (by decide)
  have karc : ∀ {y : Point U.count}, C.kind y.1 = .glued → C.kind (U.arc y).1 = .glued :=
    fun {y} hy => (C.kind_eq_of_sameRegion (U.sameRegion_arc y)).trans hy
  have s₁ : circleSetoid τ₁ U.flipPoint z w := by
    refine circleSetoid_repair_of_pinched U.arc_arc U.arc_ne U.flipPoint_flipPoint hne₁
      (by rw [hflipa.1, hflipa.2, ← harc, U.arc_arc])
      ⟨hne, by rw [hflipa.2]; exact hlk ka₁ (karc klow),
        by rw [hflipa.1]; exact hlk hk (karc klow)⟩
      ⟨by rw [hflipa.2]; exact hlk ka₁ (karc khigh),
        by rw [hflipa.1]; exact hlk hk (karc khigh)⟩ hzw ?_ ?_ <;>
      rw [hflipa.1, hflipa.2]
    · exact ⟨z₁, z₂, z₃, z₄⟩
    · exact ⟨w₁, w₂, w₃, w₄⟩
  have hT : ∀ z, T (τ₁ z) ↔ T z := repair_iff U.arc_arc U.arc_ne hne₁ hTa
    (by rw [hlow, hhigh, hTf, hTf, ← harc, hTa])
  have hg₁₀ : ¬ circleSetoid τ₁ U.flipPoint g₁ g₀ := fun e => by
    have := circleSetoid_le (r := Setoid.ker T) (fun y => propext (hT y).symm)
      (fun y => propext (hTf y).symm) e
    exact hT₁ ((iff_of_eq this).2 hT₀)
  have s₂ : circleSetoid (band hu).arc U.flipPoint z w := by
    rw [hband]
    refine (circleSetoid_repair_of_not U.flipPoint_flipPoint U.flipPoint_ne hτ₁ hτ₁' ?_ ?_
      hg₁₀).2 s₁
    · exact hgne
    · exact fun e => hT₁ (((hT g₁).symm.trans (by rw [e])).2 hT₀)
  have hfg : U.flipPoint f₁ = g₁ ∧ U.flipPoint f₀ = g₀ :=
    ⟨U.flipPoint_flipPoint g₁, U.flipPoint_flipPoint g₀⟩
  have hgl : ∀ {y p : Point U.count}, C.kind p.1 = .glued → C.kind y.1 = .lake →
      (band hu).arc y ≠ p := fun {y p} hp hy e => by
    have := C.kind_eq_of_sameRegion ((band hu).sameRegion_arc y)
    rw [e, hp, hy] at this
    exact absurd this (by decide)
  show circleSetoid (band hv).arc U.flipPoint z w
  rw [show (band hv).arc = _ from band_eq_repair_of_lake hv hfk]
  refine circleSetoid_repair_of_pinched (Φ := Point U.count) (τ := (band hu).arc)
    (α := U.flipPoint) (band hu).arc_arc (band hu).arc_ne U.flipPoint_flipPoint
    hne₂ ((congrArg (band hu).arc hfg.1).trans (hgg.trans hfg.2.symm)) ⟨hne₂',
      fun e => hgl (kg klow) kf₁ (e.trans hfg.1),
      fun e => hgl (kg khigh) kf₁ (e.trans hfg.2)⟩
    ⟨fun e => hgl (kg klow) kf₀ (e.trans hfg.1), fun e => hgl (kg khigh) kf₀ (e.trans hfg.2)⟩ s₂
    ⟨z₅, z₆, fun e => z₇ (e.trans hfg.1), fun e => z₈ (e.trans hfg.2)⟩
    ⟨w₅, w₆, fun e => w₇ (e.trans hfg.1), fun e => w₈ (e.trans hfg.2)⟩

/-- **A pair joined in a lake settles along the shore.** -/
theorem exists_settled_shore (hC : C.IsSpherical) {s : Point U.count → Bool}
    (hs : U.IsCoorientation s) {a₀ a₁ : Point U.count} (h₀ : a₀.2.1 = 0) (h₁ : a₁.2.1 = 1)
    (hd : a₁.1 = a₀.1) (hk : C.kind a₀.1 = .lake) (hk' : C.kind (C.flip a₀.1) = .glued)
    (hk'' : C.kind (C.flip (C.glue (C.flip a₀.1))) = .lake) (harc : U.arc a₀ = a₁)
    (hne : U.arc (U.flipPoint a₁) ≠ U.flipPoint a₀)
    (hne' : U.arc (U.flipPoint (U.gluePoint (U.flipPoint a₁))) ≠
      U.flipPoint (U.gluePoint (U.flipPoint a₀)))
    {T : Point U.count → Prop} (hTa : ∀ z, T (U.arc z) ↔ T z)
    (hTf : ∀ z, T (U.flipPoint z) ↔ T z) (hT₀ : T (U.gluePoint (U.flipPoint a₀)))
    (hT₁ : ¬ T (U.gluePoint (U.flipPoint a₁))) :
    ∃ (u : U.IsBandable (U.flipPoint a₁) (U.flipPoint a₀))
      (v : (band u).IsBandable (U.flipPoint (U.gluePoint (U.flipPoint a₁)))
        (U.flipPoint (U.gluePoint (U.flipPoint a₀)))),
      (band v).IsCoorientation s ∧ (band v).cost ≤ U.cost ∧
      (∃ hM : (band v).IsPartition (U.IsPairCopy a₀ a₁),
        ∀ d, (part hM).signedCount (s ∘ oldPoint (U.IsPairCopy a₀ a₁)) d = 0) ∧
      (∀ S : Point U.count → Prop, (∀ z, S (U.arc z) ↔ S z) → (∀ z, S (U.flipPoint z) ↔ S z) →
        (S (U.gluePoint (U.flipPoint a₁)) ↔ S (U.gluePoint (U.flipPoint a₀))) →
          ∀ z, S ((band v).arc z) ↔ S z) ∧
      ∀ z w, ¬ U.IsPairCopy a₀ a₁ z → ¬ U.IsPairCopy a₀ a₁ w → U.SameCurve z w →
        (band v).SameCurve z w := by
  set low := U.flipPoint a₁ with hlow
  set high := U.flipPoint a₀ with hhigh
  set g₁ := U.gluePoint low with hg₁
  set g₀ := U.gluePoint high with hg₀
  set f₁ := U.flipPoint g₁ with hf₁
  set f₀ := U.flipPoint g₀ with hf₀
  have dhigh : high.1 = C.flip a₀.1 := fst_flipPoint U a₀
  have dlow : low.1 = C.flip a₀.1 := by rw [hlow, fst_flipPoint, hd]
  have dg₀ : g₀.1 = C.glue (C.flip a₀.1) := by rw [hg₀, fst_gluePoint, dhigh]
  have dg₁ : g₁.1 = C.glue (C.flip a₀.1) := by rw [hg₁, fst_gluePoint, dlow]
  have df₀ : f₀.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₀, fst_flipPoint, dg₀]
  have df₁ : f₁.1 = C.flip (C.glue (C.flip a₀.1)) := by rw [hf₁, fst_flipPoint, dg₁]
  have klow : C.kind low.1 = .glued := dlow ▸ hk'
  have khigh : C.kind high.1 = .glued := dhigh ▸ hk'
  have kg : ∀ {z : Point U.count}, C.kind z.1 = .glued → C.kind (U.gluePoint z).1 = .glued :=
    fun {z} hz => by rw [fst_gluePoint, C.kind_glue, hz]
  have kf₁ : C.kind f₁.1 = .lake := df₁ ▸ hk''
  have hsucc : high.2.1 = low.2.1 + 1 := by
    rw [hhigh, hlow, U.val_flipPoint, U.val_flipPoint, h₀, h₁]
    have := a₁.2.2
    have : U.count a₁.1 = U.count a₀.1 := congrArg U.count hd
    omega
  have hgsucc : g₁.2.1 = g₀.2.1 + 1 := by
    rw [hg₀, hg₁, U.val_gluePoint khigh, U.val_gluePoint klow]
    have := high.2.2
    have : U.count high.1 = U.count low.1 := congrArg U.count (dhigh.trans dlow.symm)
    omega
  have hfsucc : f₀.2.1 = f₁.2.1 + 1 := by
    rw [hf₀, hf₁, U.val_flipPoint, U.val_flipPoint]
    have := g₁.2.2
    have : U.count g₁.1 = U.count g₀.1 := congrArg U.count (dg₁.trans dg₀.symm)
    omega
  have hne₁ : low ≠ high := fun e => by rw [e] at hsucc; omega
  have hu : U.IsBandable low high := U.isBandable_of_succ (dlow.trans dhigh.symm) hsucc hne
  have hsame : U.SameCurve low high :=
    (U.sameCurve_flipPoint a₁).symm.trans (harc ▸ (U.sameCurve_arc a₀).symm |>.trans
      (U.sameCurve_flipPoint a₀))
  have hsig := sign_ne_of_sameCurve hC hs (dlow.trans dhigh.symm) hsucc hsame
  have hc₁ := cost_band_le_of_sameCurve hs hu hsame hsig
  have hs₁ := isCoorientation_band hs hu hsig
  obtain ⟨hlowhigh, hgg⟩ : (band hu).arc low = high ∧ (band hu).arc g₁ = g₀ :=
    band_arc_glued_pair hu klow hne₁
  have hlake₁ : ∀ {z : Point U.count}, C.kind z.1 ≠ .glued → (band hu).arc z = U.arc z :=
    fun hz => band_arc_of_not_glued hu klow khigh hz
  have hne₂ : f₁ ≠ f₀ := fun e => by rw [e] at hfsucc; omega
  have hne₂' : (band hu).arc f₁ ≠ f₀ := by
    rw [hlake₁ (by rw [kf₁]; decide)]
    exact hne'
  have hv : (band hu).IsBandable f₁ f₀ :=
    (band hu).isBandable_of_succ (df₁.trans df₀.symm) hfsucc hne₂'
  have hsame₂ : (band hu).SameCurve f₁ f₀ :=
    ((band hu).sameCurve_flipPoint g₁).symm.trans
      (((band hu).sameCurve_arc g₁).trans (hgg ▸ (band hu).sameCurve_flipPoint g₀))
  have hsig₂ := sign_ne_of_sameCurve hC hs₁ (df₁.trans df₀.symm) hfsucc hsame₂
  have hc₂ := cost_band_le_of_sameCurve hs₁ hv hsame₂ hsig₂
  have hs₂ := isCoorientation_band hs₁ hv hsig₂
  have hfk : C.kind f₁.1 ≠ .glued := by rw [kf₁]; decide
  have harc₂ : (band hv).arc = repair (band hu).arc f₁ f₀ := band_eq_repair_of_lake hv hfk
  -- the four pairs
  have hA : (band hv).arc a₀ = a₁ := by
    have e₁ : (band hu).arc a₀ = a₁ := (hlake₁ (by rw [hk]; decide)).trans harc
    have hd' : ∀ {z y : Point U.count}, z.1 = C.flip (C.glue (C.flip a₀.1)) → y.1 = a₀.1 →
        y ≠ z := fun {z y} hz hy e => by
      have h := congrArg C.flip (hy.symm.trans ((congrArg Sigma.fst e).trans hz))
      rw [C.flip_flip] at h
      exact (C.glue_ne_iff _).2 hk' h.symm
    refine (congrFun (congrArg _ harc₂) a₀).trans ((repair_of_ne (band hu).arc_arc (hd' df₁ rfl)
      (fun e => hd' df₁ hd ?_) (hd' df₀ rfl) fun e => hd' df₀ hd ?_).trans e₁)
    · exact e₁.symm.trans ((congrArg (band hu).arc e).trans ((band hu).arc_arc f₁))
    · exact e₁.symm.trans ((congrArg (band hu).arc e).trans ((band hu).arc_arc f₀))
  have hglued : ∀ {z : Point U.count}, C.kind z.1 = .glued → (band hv).arc z = (band hu).arc z := by
    intro z hz
    refine band_arc_of_not_sameRegion hv hfk fun e => ?_
    rw [C.kind_eq_of_sameRegion e, kf₁] at hz
    exact absurd hz (by decide)
  have hR : (band hv).arc low = high := (hglued klow).trans hlowhigh
  have hG : (band hv).arc g₁ = g₀ := (hglued (kg klow)).trans hgg
  have hF : (band hv).arc f₁ = f₀ := (arc_band_of_lake hv hfk).1
  refine ⟨hu, hv, hs₂, hc₂.trans hc₁, isPartition_pairCopy hv hs₂ hd hk hk'' hA hR hG hF,
    fun S ha hf => band_band_iff hu hv hfk hne₁ hne₂ ha hf
      (by rw [hlow, hhigh, hf, hf, ← harc, ha]),
    fun z w => sameCurve_band_band hu hv hd hk hk' hk'' harc hne hne₁ hne₂' hTa hTf hT₀ hT₁⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
