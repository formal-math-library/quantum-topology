import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowPairEuler

/-!
# The maps over the disc of two flat windows

During a part of the time of a pair of flat windows the maps of the two surfaces over the disc
reach the ends named by their sides, of degrees that differ from the changes of the Euler
characteristics below by one number common to both. Such pairs compose, and over the whole time
they are one map up to sign.

## Main definitions

* `LinkCobordism.IsFlatPairMap`.

## Main results

* `LinkCobordism.IsFlatPairMap.comp`, `LinkCobordism.isFlatPairMap_of_exists`,
  `LinkCobordism.isFlatPairMap_of_renumber`;
* `LinkCobordism.IsFlatPairMap.eq_or_eq_neg`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan

/-- A renumbering map of crossingless codes reaches both ends. -/
theorem VirtualTangleDiagram.IsRenumberingMap.isReachingMap {n : ℕ} {R : Type} [CommRing R]
    {U V : VirtualTangleDiagram n} {hU : U.IsPlanar} {hV : V.IsPlanar}
    [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin V.numCrossings)]
    {f : U.bracket R hU ⟶ V.bracket R hV} (hf : IsRenumberingMap f) (side : Bool) :
    IsReachingMap side 0 f := by
  obtain ⟨σ, τ, hσ, hsign, hent⟩ := hf
  exact isReachingMap_of_renumber hσ hsign fun r B => (hent r B).1

/-- A fine surface with values by small columns has an Euler characteristic below every time of a
drawn slice. -/
theorem LinkCobordism.HasSmallValues.exists_hasEulerChar {X U : DrawnDiagram} {L₁ : Link}
    {T : LinkCobordism X.link L₁} (hE : T.HasSmallValues) (hT : T.IsFine) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hU : T.IsSliceAt a U.link) : ∃ χ, HasEulerChar (T.below a) χ :=
  let ⟨_, hφ⟩ := hE 1 1 one_pos 0 a X U ha.1 (fun _ => Icc_subset_Icc le_rfl ha.2) T.slice_zero hU
  LinkCobordism.HasValueWithin.exists_hasEulerChar hφ hT T.hasEulerChar_below_zero

namespace LinkCobordism

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {side side' : Bool} {r s t : ℝ} {n : ℕ}
  {U V W U' V' W' : VirtualTangleDiagram n} {hU : U.IsPlanar} {hV : V.IsPlanar} {hW : W.IsPlanar}
  {hU' : U'.IsPlanar} {hV' : V'.IsPlanar} {hW' : W'.IsPlanar}

/-- Maps for two surfaces that reach the ends named by their sides, of degrees that fall short of
the changes of the Euler characteristics below from `s` to `t` by the same number. -/
def IsFlatPairMap (G G' : LinkCobordism L₀ L₁) (side side' : Bool) (s t : ℝ)
    (f : U.bracket ℤ hU ⟶ V.bracket ℤ hV) (f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV') : Prop :=
  ∃ d d' k : ℤ, IsReachingMap side d f ∧ IsReachingMap side' d' f' ∧
    (∀ χ, HasEulerChar (G.below s) χ → HasEulerChar (G.below t) (χ + (d + k))) ∧
    ∀ χ, HasEulerChar (G'.below s) χ → HasEulerChar (G'.below t) (χ + (d' + k))

variable {f : U.bracket ℤ hU ⟶ V.bracket ℤ hV} {f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV'}

/-- During a stretch inside the two windows: the maps of the changes of the Euler
characteristics. -/
theorem isFlatPairMap_of_exists
    (hf : ∃ d, IsReachingMap side d f ∧
      ∀ χ, HasEulerChar (G.below s) χ → HasEulerChar (G.below t) (χ + d))
    (hf' : ∃ d, IsReachingMap side' d f' ∧
      ∀ χ, HasEulerChar (G'.below s) χ → HasEulerChar (G'.below t) (χ + d)) :
    IsFlatPairMap G G' side side' s t f f' := by
  obtain ⟨d, hd, hG⟩ := hf
  obtain ⟨d', hd', hG'⟩ := hf'
  exact ⟨d, d', 0, hd, hd', by simpa using hG, by simpa using hG'⟩

/-- During a stretch with the same change of the Euler characteristics off the disc: renumbering
maps. -/
theorem isFlatPairMap_of_renumber [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin V.numCrossings)]
    [IsEmpty (Fin U'.numCrossings)] [IsEmpty (Fin V'.numCrossings)]
    (hf : VirtualTangleDiagram.IsRenumberingMap f) (hf' : VirtualTangleDiagram.IsRenumberingMap f')
    {k : ℤ} (hG : ∀ χ, HasEulerChar (G.below s) χ → HasEulerChar (G.below t) (χ + k))
    (hG' : ∀ χ, HasEulerChar (G'.below s) χ → HasEulerChar (G'.below t) (χ + k)) :
    IsFlatPairMap G G' side side' s t f f' :=
  ⟨0, 0, k, hf.isReachingMap _, hf'.isReachingMap _, by simpa using hG, by simpa using hG'⟩

/-- Such pairs compose. -/
theorem IsFlatPairMap.comp [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin V.numCrossings)]
    [IsEmpty (Fin U'.numCrossings)] [IsEmpty (Fin V'.numCrossings)]
    {g : V.bracket ℤ hV ⟶ W.bracket ℤ hW} {g' : V'.bracket ℤ hV' ⟶ W'.bracket ℤ hW'}
    (hf : IsFlatPairMap G G' side side' r s f f') (hg : IsFlatPairMap G G' side side' s t g g') :
    IsFlatPairMap G G' side side' r t (f ≫ g) (f' ≫ g') := by
  obtain ⟨d, d', k, hd, hd', hG, hG'⟩ := hf
  obtain ⟨e, e', l, he, he', hH, hH'⟩ := hg
  refine ⟨d + e, d' + e', k + l, hd.comp he, hd'.comp he', fun χ hχ => ?_, fun χ hχ => ?_⟩
  · simpa [add_assoc, add_left_comm k] using hH _ (hG χ hχ)
  · simpa [add_assoc, add_left_comm k] using hH' _ (hG' χ hχ)

variable {centre : ℝ × ℝ} {radius a b : ℝ} {A B : Link} {e₀ e₁ : Fin n → PictureEnd}
  {F : A.HoleFilling (.disc centre radius) e₀} {F₁ F₂ : B.HoleFilling (.disc centre radius) e₁}

/-- **A pair of flat windows has one map over the disc.** Over the whole time of the windows the
two maps of such a pair agree up to sign after a renumbering at the end. -/
theorem IsFlatPairMap.eq_or_eq_neg {g : F.code.bracket ℤ F.isPlanar ⟶ F₁.code.bracket ℤ F₁.isPlanar}
    {g' : F.code.bracket ℤ F.isPlanar ⟶ F₂.code.bracket ℤ F₂.isPlanar}
    (hg : IsFlatPairMap G G' side side' a b g g') (hp : IsWindowPair G G' centre radius a b)
    (h : G.IsFlatWindow centre radius a b) (hA : G.IsSliceAt a A) (hB : G.IsSliceAt b B) {χ : ℤ}
    (hχ : HasEulerChar (G.below a) χ)
    {σ : F₁.code.bracket ℤ F₁.isPlanar ⟶ F₂.code.bracket ℤ F₂.isPlanar}
    (hσ : VirtualTangleDiagram.IsRenumberingMap σ) : g ≫ σ = g' ∨ g ≫ σ = -g' := by
  obtain ⟨_, hfree₀, rfl⟩ := h.tangle_eq (mem_insert _ _) hA F.isFilling
  obtain ⟨_, -, -⟩ := h.tangle_eq (mem_insert_of_mem _ rfl) hB F₁.isFilling
  obtain ⟨_, hfree, -⟩ := h.tangle_eq (mem_insert_of_mem _ rfl) hB F₂.isFilling
  obtain ⟨d, d', k, hd, hd', hG, hG'⟩ := hg
  obtain rfl : d = d' := add_right_cancel (hp.eq_of_hasEulerChar_below hχ (hG χ hχ) hG')
  have hgσ := hd.comp (hσ.isReachingMap side)
  rw [add_zero] at hgσ
  exact hgσ.eq_or_eq_neg hfree₀ hfree mem_closureUnder_of_two hd'

end LinkCobordism

end Canon

end
