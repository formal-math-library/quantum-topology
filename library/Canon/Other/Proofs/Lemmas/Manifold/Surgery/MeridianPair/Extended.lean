import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Ringed

/-!
# A framed link with one more component

A framed closed curve that misses a framed link is added to it as the last component. The other
components keep their framing numbers. If the new component runs along the edge of a meridian
disc the result is the link with a meridian, and if it bounds a disc missing the link and has
framing number `±1` it comes from a blow-up.

## Main definitions

* `Canon.SpatialFramedLink.snoc`

## Main results

* `Canon.SpatialFramedLink.isBlowUp_snoc`
* `Canon.SpatialFramedLink.isRinged_snoc`
* `Canon.SpatialFramedLink.IsRinged.isIsotopicUnoriented_of_range`
-/

noncomputable section

open Set Function Metric
open scoped ContDiff

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (F : SpatialFramedLink) {c v c' v' : ℝ → E}

/-- The framed link with one more framed component, the last. -/
def snoc (hc : F.toLink.IsExtraCurve c) (hv : IsFraming c v) : SpatialFramedLink where
  toLink := F.toLink.snoc hc
  framing := Fin.snoc (α := fun _ => ℝ → E) F.framing v
  isFraming k := by
    show IsFraming (Fin.snoc (α := fun _ => ℝ → E) F.curve c k) _
    cases k using Fin.lastCases with
    | last => simpa using hv
    | cast k => simpa using F.isFraming k

variable {F} {hc : F.toLink.IsExtraCurve c} {hv : IsFraming c v}

/-- The old components stay. -/
lemma snoc_curve_castSucc (k : Fin F.numComponents) :
    (F.snoc hc hv).curve k.castSucc = F.curve k :=
  Fin.snoc_castSucc (α := fun _ => ℝ → E) ..

/-- The old framings stay. -/
lemma snoc_framing_castSucc (k : Fin F.numComponents) :
    (F.snoc hc hv).framing k.castSucc = F.framing k :=
  Fin.snoc_castSucc (α := fun _ => ℝ → E) ..

/-- The last component is the new one. -/
lemma snoc_curve_last : (F.snoc hc hv).curve (Fin.last _) = c :=
  Fin.snoc_last (α := fun _ => ℝ → E) ..

/-- The last framing is the new one. -/
lemma snoc_framing_last : (F.snoc hc hv).framing (Fin.last _) = v :=
  Fin.snoc_last (α := fun _ => ℝ → E) ..

/-- The old components keep their framing numbers. -/
lemma snoc_framingNumber_castSucc (k : Fin F.numComponents) :
    (F.snoc hc hv).framingNumber k.castSucc = F.framingNumber k := by
  refine framingNumber_eq_of_hasPushOffLinking (F.snoc hc hv) _ ?_
  rw [snoc_curve_castSucc, snoc_framing_castSucc]
  exact hasPushOffLinking_framingNumber F k

/-- The new component has the linking number of its push-off as framing number. -/
lemma snoc_framingNumber_last {n : ℤ} (h : HasPushOffLinking c v n) :
    (F.snoc hc hv).framingNumber (Fin.last _) = n := by
  refine framingNumber_eq_of_hasPushOffLinking (F.snoc hc hv) _ ?_
  rwa [snoc_curve_last, snoc_framing_last]

/-- The order in which two components are added does not matter. -/
theorem snoc_snoc_isIsotopicUnoriented {hc' : (F.snoc hc hv).toLink.IsExtraCurve c'}
    {hv' : IsFraming c' v'} {hd : F.toLink.IsExtraCurve c'}
    {hd' : (F.snoc hd hv').toLink.IsExtraCurve c} :
    ((F.snoc hc hv).snoc hc' hv').IsIsotopicUnoriented ((F.snoc hd hv').snoc hd' hv) := by
  have hnum : ∀ {G : SpatialFramedLink} {a : Fin ((F.snoc hc hv).snoc hc' hv').numComponents}
      {b : Fin G.numComponents}, G.curve b = ((F.snoc hc hv).snoc hc' hv').curve a →
      G.framing b = ((F.snoc hc hv).snoc hc' hv').framing a →
      G.framingNumber b = ((F.snoc hc hv).snoc hc' hv').framingNumber a := fun {G a b} h₁ h₂ =>
    framingNumber_eq_of_hasPushOffLinking G _ (by
      rw [h₁, h₂]; exact hasPushOffLinking_framingNumber _ a)
  have hsame : ∀ a, ((F.snoc hd hv').snoc hd' hv).curve
        (Equiv.swap (Fin.last _).castSucc (Fin.last _) a) =
      ((F.snoc hc hv).snoc hc' hv').curve a ∧
      ((F.snoc hd hv').snoc hd' hv).framing
        (Equiv.swap (Fin.last _).castSucc (Fin.last _) a) =
      ((F.snoc hc hv).snoc hc' hv').framing a := fun a => by
    change Fin (F.numComponents + 1 + 1) at a
    cases a using Fin.lastCases with
    | last =>
      erw [Equiv.swap_apply_right, snoc_curve_castSucc, snoc_framing_castSucc, snoc_curve_last,
        snoc_framing_last, snoc_curve_last, snoc_framing_last]
      exact ⟨rfl, rfl⟩
    | cast a =>
      cases a using Fin.lastCases with
      | last =>
        erw [Equiv.swap_apply_left, snoc_curve_last, snoc_framing_last, snoc_curve_castSucc,
          snoc_framing_castSucc, snoc_curve_last, snoc_framing_last]
        exact ⟨rfl, rfl⟩
      | cast a =>
        erw [Equiv.swap_apply_of_ne_of_ne
          ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last a).ne)
          (Fin.castSucc_lt_last a.castSucc).ne, snoc_curve_castSucc, snoc_framing_castSucc,
          snoc_curve_castSucc, snoc_framing_castSucc, snoc_curve_castSucc, snoc_framing_castSucc,
          snoc_curve_castSucc, snoc_framing_castSucc]
        exact ⟨rfl, rfl⟩
  refine isIsotopicUnoriented_of_image (Equiv.swap _ _) .refl (fun a => ?_) fun a =>
    hnum (hsame a).1 (hsame a).2
  show id '' _ = _
  rw [image_id]
  exact (congrArg range (hsame a).1).symm

/-- Adding a component with framing number `±1` that bounds a disc off the others is a
blow-up. -/
theorem isBlowUp_snoc {d : ℂ → E} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : range c = d '' sphere 0 1) (hmiss : ∀ z, ‖z‖ ≤ 1 → ∀ k t, F.curve k t ≠ d z) {n : ℤ}
    (hn : HasPushOffLinking c v n) (hn1 : n = 1 ∨ n = -1) : F.IsBlowUp (F.snoc hc hv) := by
  refine isBlowUp_of_disc finSuccEquivLast.symm (fun k => ?_) hd himm hinj ?_ hmiss ?_
  · erw [finSuccEquivLast_symm_some]
    exact ⟨snoc_curve_castSucc k, snoc_framing_castSucc k⟩
  · erw [finSuccEquivLast_symm_none, snoc_curve_last]
    exact hrim
  · erw [finSuccEquivLast_symm_none, snoc_framingNumber_last hn]
    exact hn1

/-- A framed meridian of a component makes a link with a meridian. -/
theorem isRinged_snoc {i : Fin F.numComponents} (h : F.toLink.IsMeridian i c) {n : ℤ}
    (hn : HasPushOffLinking c v n) :
    (F.snoc hc hv).IsRinged F.toLink i F.framingNumber n := by
  refine ⟨finSuccEquivLast.symm, fun k => ?_, ?_, ?_⟩
  · erw [finSuccEquivLast_symm_some, snoc_curve_castSucc, snoc_framingNumber_castSucc]
    exact ⟨rfl, rfl⟩
  · erw [finSuccEquivLast_symm_none, snoc_curve_last]
    exact h
  · erw [finSuccEquivLast_symm_none, snoc_framingNumber_last hn]

/-- Links with meridians over two numberings of one link, with the same numbers, are isotopic. -/
theorem IsRinged.isIsotopicUnoriented_of_range {L L' : SpatialFramedLink} {M M' : Link}
    {i : Fin M.numComponents} {f : Fin M.numComponents → ℤ} {f' : Fin M'.numComponents → ℤ}
    {n : ℤ} (h : L.IsRinged M i f n) (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (h' : L'.IsRinged M' (e i) f' n) (hM : ∀ k, range (M'.curve (e k)) = range (M.curve k))
    (hf : ∀ k, f' (e k) = f k) : L.IsIsotopicUnoriented L' :=
  h.isIsotopicUnoriented_of_isotopy .refl e h' (fun k => by
    show id '' _ = _
    rw [image_id, hM k]) hf

end Canon.SpatialFramedLink
