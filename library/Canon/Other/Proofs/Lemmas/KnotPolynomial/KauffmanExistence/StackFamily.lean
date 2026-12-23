import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.SmoothingCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Contraction
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Unimodal

/-!
# Stack families and their transport along contractions

A stack family of a code is a skein family with the stack value on every unimodal height. Planar
codes have them, and they correspond along a contraction as soon as each resolution has a
unimodal height that meets the crossings left out in the prescribed pattern.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (IsSkeinFamilyOn exists_isSkeinFamilyOn pullState_eq_two)

variable {R : Type*} [CommRing R]

/-- A skein family with the stack value at every unimodal height. -/
structure IsStackFamily (D : UnorientedDiagram) (a : Rˣ) (ε z δ : R)
    (F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R) : Prop where
  skein : IsSkeinFamilyOn ε z univ (fun _ => 2) F
  value : ∀ π h, D.IsUnimodalOn π univ h → D.HasStackValue a δ F π h

variable {D D' : UnorientedDiagram} {a : Rˣ} {ε z δ : R}

/-- Over a domain every planar code has a stack family, for parameters in the defining relation
with `δ` and `δ + ε` nonzero. -/
theorem exists_isStackFamily [IsDomain R] (hD : D.IsPlanar) (hε : ε * ε = 1)
    (hrel : (a : R) + ε * (↑a⁻¹ : R) = z * (δ + ε)) (hδ : δ ≠ 0) (hδε : δ + ε ≠ 0) :
    ∃ F, D.IsStackFamily a ε z δ F := by
  choose h hh using fun π => exists_isUnimodalOn (IsCircleUnion.univ (D := D) π)
  choose col hcol using D.exists_isOrientation
  obtain ⟨F, hF, hv⟩ := exists_isSkeinFamilyOn (z := z) hε (fun π => D.heightPattern (h π))
    fun π => D.stackValue a δ π (col π) (D.heightPattern (h π))
  exact ⟨F, hF, hasStackValue_of_isUnimodalOn hD hε hrel hδ hδε hF fun π =>
    ⟨h π, hh π, HasStackValue.of_exists hD (hh π) (hcol π) (hv π)⟩⟩

variable {e : Fin D'.numCrossings → Fin D.numCrossings} {t : Fin D'.numCrossings → Fin 4}
  {π₀ : Fin D.numCrossings → Fin 3} {o₀ : Fin D.numCrossings → Bool}
  {F : (Fin D.numCrossings → Fin 3) → (Fin D.numCrossings → Bool) → R}
  {F' : (Fin D'.numCrossings → Fin 3) → (Fin D'.numCrossings → Bool) → R}

/-- Stack families correspond along a contraction. -/
theorem IsContraction.eq_zpow_mul (hc : D.IsContraction D' e t π₀) (hε : ε * ε = 1)
    (hF : D.IsStackFamily a ε z δ F) (hF' : D'.IsStackFamily a ε z δ F') {Δ : ℤ}
    (base : ∀ π, (∀ x ∉ Set.range e, π x = π₀ x) →
      ∃ h, D.IsUnimodalOn π univ h ∧ ∀ x ∉ Set.range e, π x = 2 → D.heightPattern h x = o₀ x)
    (hΔ : ∀ π col, (∀ x ∉ Set.range e, π x = π₀ x) → D.IsOrientation π col →
      ∑ x ∈ univ.filter (π · = 2) \ univ.image e, D.crossingSign col o₀ x = Δ)
    {π : Fin D.numCrossings → Fin 3} (hπ : ∀ x ∉ Set.range e, π x = π₀ x)
    {o : Fin D.numCrossings → Bool} (ho : ∀ x ∉ Set.range e, π x = 2 → o x = o₀ x) :
    F π o = (↑(a ^ Δ) : R) * F' (hc.state π) (hc.pattern o) := by
  classical
  have hout : ∀ x, x ∉ univ.image e ↔ x ∉ Set.range e := fun x => by simp
  have hG := hF'.skein.comap hε hc.injective (fun c => isOddTurn (t c)) (↑(a ^ Δ) : R) π₀
  refine IsSkeinFamilyOn.eq_of_forall_exists hε (hF.skein.mono (subset_univ _)
    fun x hx => absurd (mem_univ x) hx) hG (o₀ := o₀) (fun π hπ => ?_) π
    (fun x hx => hπ x ((hout x).1 hx)) o fun x hx => ho x ((hout x).1 hx)
  replace hπ : ∀ x ∉ Set.range e, π x = π₀ x := fun x hx => hπ x ((hout x).2 hx)
  obtain ⟨h, hh, hpat⟩ := base π hπ
  obtain ⟨col, hcol⟩ := D.exists_isOrientation π
  refine ⟨D.heightPattern h, fun x hx => hpat x ((hout x).1 hx), ?_⟩
  have hh' := hc.isUnimodalOn hπ hh
  have hcol' := hc.isOrientation hπ hcol
  have hd := (hF'.skein (hc.state π) fun c hc => absurd (mem_univ c) hc).1
  change _ = (↑(a ^ Δ) : R) * F' (hc.state π) (hc.pattern (D.heightPattern h))
  rw [hd (y := D'.heightPattern (h ∘ turnedSlot e t)) fun c hc2 =>
      (hc.heightPattern_comp hh hc2).symm,
    hF.value π h hh col hcol, hF'.value _ _ hh' _ hcol', stackValue, stackValue,
    ← hc.resolveCircles_add hπ, hc.stateWrithe_eq hcol, stateWrithe_congr
      (o := hc.pattern (D.heightPattern h)) (o' := D'.heightPattern (h ∘ turnedSlot e t))
      fun c hc2 => (hc.heightPattern_comp hh hc2).symm,
    sum_congr rfl fun x hx => ?_, hΔ π col hπ hcol, zpow_add, Units.val_mul]
  · ring
  · obtain ⟨hx2, hx⟩ := mem_sdiff.1 hx
    simp [crossingSign, hpat x ((hout x).1 hx) (mem_filter.1 hx2).2]

/-- A renaming of the crossings with turns is a contraction. -/
theorem isContraction_of_equiv (e : Fin D'.numCrossings ≃ Fin D.numCrossings)
    (t : Fin D'.numCrossings → Fin 4) (π₀ : Fin D.numCrossings → Fin 3)
    (hedge : ∀ y, turnedSlot e t (D'.edge y) = D.edge (turnedSlot e t y))
    (hfree : D'.numFreeCircles = D.numFreeCircles) : D.IsContraction D' e t π₀ where
  injective := e.injective
  rel y := .rel _ _ (Or.inl (hedge y).symm)
  numFreeCircles := by
    rw [hfree, left_eq_add, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨q, hq⟩ => ?_⟩
    induction q using Quotient.inductionOn with
    | _ x => exact hq (e.symm x.1, x.2 - t (e.symm x.1)) (by simp [turnedSlot])

/-- Stack families correspond along a renaming with turns. -/
theorem IsContraction.eq_of_equiv {e : Fin D'.numCrossings ≃ Fin D.numCrossings}
    (hc : D.IsContraction D' e t π₀) (hε : ε * ε = 1) (hF : D.IsStackFamily a ε z δ F)
    (hF' : D'.IsStackFamily a ε z δ F') (π : Fin D.numCrossings → Fin 3)
    (o : Fin D.numCrossings → Bool) : F π o = F' (hc.state π) (hc.pattern o) := by
  have hall : ∀ x, x ∈ Set.range e := fun x => e.surjective x
  have := hc.eq_zpow_mul hε hF hF' (o₀ := o) (Δ := 0)
    (fun π _ => (exists_isUnimodalOn (IsCircleUnion.univ (D := D) π)).imp fun h hh =>
      ⟨hh, fun x hx => absurd (hall x) hx⟩)
    (fun π col _ _ => by
      rw [sdiff_eq_empty_iff_subset.2 fun x _ => mem_image.2 ⟨e.symm x, mem_univ _, by simp⟩,
        sum_empty])
    (π := π) (fun x hx => absurd (hall x) hx) (o := o) fun x hx => absurd (hall x) hx
  simpa using this

/-- An isomorphism of codes is a contraction with all crossings kept. -/
theorem IsIso.isContraction (h : D.IsIso D') :
    ∃ (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool),
      D'.IsContraction D e (fun c => if r c then 2 else 0) (fun _ => 2) := by
  obtain ⟨hfree, e, r, hr⟩ := h
  exact ⟨e, r, isContraction_of_equiv e _ _ hr hfree⟩

/-- Turning the crossings is a contraction with all crossings kept. -/
theorem isContraction_rotate (k : Fin D.numCrossings → Fin 4) :
    D.IsContraction (D.rotate k) (Equiv.refl (Fin D.numCrossings)) k fun _ => 2 :=
  isContraction_of_equiv (D' := D.rotate k) (Equiv.refl (Fin D.numCrossings)) k _
    (fun y => (D.rotateSlots k).apply_symm_apply (D.edge (D.rotateSlots k y))) rfl

/-- Erasing crossings is a contraction along straight runs. -/
theorem IsErasure.isContraction {S : Finset (Fin D.numCrossings)} (h : D.IsErasure S D' e) :
    D.IsContraction D' e (fun _ => 0) fun _ => 2 := by
  classical
  have hpass : D.outsidePass e (fun _ => 2) = D.passThrough S := funext fun x => by
    have : (∃ c, e c = x.1) ↔ x.1 ∉ S := h.mem_range x.1
    by_cases hx : x.1 ∈ S <;>
      simp [outsidePass, passThrough, this, hx, D.resolve_const_two]
  have hslot : turnedSlot e (fun _ => (0 : Fin 4)) = Prod.map e id := funext fun y => by
    simp [turnedSlot, Prod.map]
  refine ⟨h.injective, ?_, ?_⟩ <;> rw [hpass, hslot]
  · exact h.rel
  · exact h.numFreeCircles_eq

variable (D) in
/-- The crossing of `D` that a crossing of a smoothing at `c` is. -/
def unskip (c : Fin D.numCrossings) (d : Fin (D.numCrossings - 1)) : Fin D.numCrossings :=
  ((skipEquiv c).symm d : {i : Fin D.numCrossings // i ≠ c})

/-- Smoothing a crossing is a contraction along that smoothing. -/
theorem isContraction_smooth (c : Fin D.numCrossings) (b : Bool) :
    D.IsContraction (D.smooth c b) (D.unskip c) (fun _ => 0) fun _ => if b then 1 else 0 := by
  classical
  set π₀ : Fin D.numCrossings → Fin 3 := fun _ => if b then 1 else 0
  set u : Fin (D.numCrossings - 1) → Fin D.numCrossings := D.unskip c
  have hu : ∀ x : Fin D.numCrossings, (∃ d, u d = x) ↔ x ≠ c := fun x =>
    ⟨fun ⟨d, hd⟩ => hd ▸ ((skipEquiv c).symm d).2,
      fun hx => ⟨skipEquiv c ⟨x, hx⟩, by simp [u, unskip]⟩⟩
  set ι := turnedSlot u fun _ : Fin (D.numCrossings - 1) => (0 : Fin 4)
  have hι : ∀ y, ι y = ((D.slotsAway c).symm y : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :=
    fun y => by simp [ι, turnedSlot, u, unskip, slotsAway, Equiv.prodSubtypeFstEquivSubtypeProd]
  have harc : ∀ x, x.1 = c → D.outsidePass u π₀ x = D.arcPartner b x := fun ⟨d, s⟩ hd => by
    subst hd
    rw [outsidePass, if_neg fun h => (hu _).1 h rfl]
    cases b <;> simp [π₀, arcPartner, smoothPartner, UnorientedDiagram.resolve, pairing]
  have hrel : ∀ y, generatedSetoid D.edge (D.outsidePass u π₀) (ι y)
      (ι ((D.smooth c b).edge y)) := fun y => by
    have step : ∀ v, v.1 = c →
        generatedSetoid D.edge (D.outsidePass u π₀) v (D.edge (D.arcPartner b v)) := fun v hv =>
      .trans _ _ _ (.rel _ _ (Or.inr (harc v hv))) (.rel _ _ (Or.inl rfl))
    have e : ι ((D.smooth c b).edge y) = D.bypass c b (ι y) := by
      refine (hι _).trans ?_
      rw [hι y]
      exact congrArg Subtype.val ((D.slotsAway c).symm_apply_apply
        (D.bypassPerm c b ((D.slotsAway c).symm y)))
    rw [e]
    simp only [bypass]
    split_ifs with h₁ h₂
    · exact .rel _ _ (.inl rfl)
    · exact .trans _ _ _ (.rel _ _ (.inl rfl)) (step _ (not_not.1 h₁))
    · exact .trans _ _ _ (.rel _ _ (.inl rfl))
        (.trans _ _ _ (step _ (not_not.1 h₁)) (step _ (not_not.1 h₂)))
  have hinj : u.Injective := Subtype.val_injective.comp (skipEquiv c).symm.injective
  refine ⟨hinj, hrel, ?_⟩
  -- the loops at `c` are found by comparing the circles of one state
  let B := D.extendState c b ∅
  let π : Fin D.numCrossings → Fin 3 := fun x => if x ∈ B then 1 else 0
  have hπ : ∀ x ∉ Set.range u, π x = π₀ x := fun x hx => by
    obtain rfl : x = c := by_contra fun h => hx ((hu x).2 h)
    simp [π, π₀, B, D.mem_extendState_self]
  have hπ' : ∀ d, π (u d) = 0 := fun d => by
    simp [π, B, D.mem_extendState c b ∅ (show u d ≠ c from (hu _).1 ⟨d, rfl⟩)]
  have hmap : ∀ y, ι ((D.smooth c b).resolve (fun _ => 0) y) = D.resolve π (ι y) := fun y => by
    simp [ι, turnedSlot, UnorientedDiagram.resolve, hπ']
  have h₁ := resolveCircles_eq_add_numLost (D := D) (D' := D.smooth c b)
    (IsContraction.isStopAt (D := D) (D' := D.smooth c b) (e := u) (t := fun _ => 0) hπ)
    (fun x y h => Prod.ext (hinj (congrArg Prod.fst h))
      (by simpa [ι, turnedSlot] using congrArg Prod.snd h)) hrel hmap
  have h₂ := ((D.smooth c b).stateCircles_eq_resolveCircles ∅).symm.trans
    ((D.stateCircles_smooth c b ∅).trans (D.stateCircles_eq_resolveCircles B))
  simp only [notMem_empty, if_false] at h₂
  change D.resolveCircles π = _ at h₁
  rw [show (D.smooth c b).numFreeCircles = D.numFreeCircles + D.loopsAt c b from rfl] at h₂ ⊢
  change _ = D.resolveCircles π + D.numFreeCircles at h₂
  rw [IsStopAt.numLost] at h₁
  omega

end UnorientedDiagram

end Canon
