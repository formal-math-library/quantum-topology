import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Small `κ`-filtered colimits in infinity-categories of functors

Let `E` be an infinity-category with small `κ`-filtered colimits.  A full subcategory of `E` that is
closed under them has them, and its inclusion is `κ`-continuous.  Functors into `E` have small
`κ`-filtered colimits, taken value by value, and a colimit of `κ`-continuous functors is
`κ`-continuous.

See more: Lurie, *Higher topos theory*, Corollary 5.1.2.3 and Lemma 5.5.2.3.

## Main results

* `SatakeTheory.IndCompletion.hasCardinalFilteredColimits_of_isFullInclusion`,
  `SatakeTheory.IndCompletion.isCardinalContinuous_of_isFullInclusion`: closed full subcategories.
* `SatakeTheory.IndCompletion.hasCardinalFilteredColimits_functors`,
  `SatakeTheory.IndCompletion.isCardinalContinuous_evalAt`: functors.
* `SatakeTheory.IndCompletion.isCardinalContinuous_coconeApex`: colimits of `κ`-continuous functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory.IndCompletion

variable {κ : Cardinal.{w}} {C D E K L : SSet.{u}}

/-- A full subcategory of a quasicategory is one: a filler of an inner horn has no new vertices. -/
theorem quasicategory_of_isFullInclusion [Quasicategory C] {i : D ⟶ C} (hi : IsFullInclusion i) :
    Quasicategory D where
  hornFilling' n j σ₀ h₀ hn := by
    have := hi.mono
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ i)
    have hv (v : (Δ[n + 2] : SSet.{u}) _⦋0⦌) : v ∈ (SSet.horn (n + 2) j).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]
      trivial
    obtain ⟨τ, rfl⟩ := hi.exists_lift σ fun v => ⟨σ₀.app _ ⟨v, hv v⟩,
      congrArg (fun φ => φ.app (op ⦋0⦌) ⟨v, hv v⟩) hσ⟩
    exact ⟨τ, by rw [← cancel_mono i, Category.assoc, ← hσ]⟩

section FullInclusion

variable {i : D ⟶ C} (hi : IsFullInclusion i) (hC : HasCardinalFilteredColimits κ C)
  (hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
    (c : (coconeSpace (p ≫ i)) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
      coconeApex c ∈ Set.range (i.app (op ⦋0⦌)))
include hi hC hD

/-- A full subcategory that is closed under small `κ`-filtered colimits has them. -/
theorem hasCardinalFilteredColimits_of_isFullInclusion : HasCardinalFilteredColimits κ D := by
  intro K hK hf p
  obtain ⟨c, hc⟩ := hC K hK hf (p ≫ i)
  obtain ⟨x, hx⟩ := hD K hK p c hf hc
  obtain ⟨d, -, -, hd⟩ := hi.exists_isColimitCocone p hc hx
  exact ⟨d, hd⟩

/-- The inclusion of a full subcategory that is closed under small `κ`-filtered colimits is
`κ`-continuous. -/
theorem isCardinalContinuous_of_isFullInclusion [Quasicategory C] : IsCardinalContinuous κ i := by
  have := quasicategory_of_isFullInclusion hi
  intro K hK p c hf hc
  obtain ⟨c', hc'⟩ := hC K hK hf (p ≫ i)
  obtain ⟨x, hx⟩ := hD K hK p c' hf hc'
  obtain ⟨d, hd, -, hd'⟩ := hi.exists_isColimitCocone p hc' hx
  refine (mapsToColimit_iff_isColimitCocone i c).2 (isColimitCocone_comp_of_eq i ?_
    (isColimitCocone_of_sset hd') ((mapsToColimit_iff_isColimitCocone i d).1
      ((mapsToColimit_iff i d).2 (hd ▸ hc'))) (isColimitCocone_of_sset hc))
  rw [ι₀_coconeCylinder, ι₀_coconeCylinder]

end FullInclusion

variable [Quasicategory E]

/-- Small `κ`-filtered colimits in the form of colimit cocones on cylinders. -/
theorem hasCardinalFilteredColimits_iff :
    HasCardinalFilteredColimits κ E ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      SSet.IsCardinalFiltered κ K → HasColimitsOfShape K E := by
  refine ⟨fun h K hK hf p => ?_, fun h K hK hf p => ?_⟩
  · obtain ⟨c, hc⟩ := h K hK hf p
    exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩
  · obtain ⟨c, x, h₀, hc⟩ := h K hK hf p
    obtain ⟨d, hd, hx⟩ := exists_coconeCylinder_eq (p := p) c x h₀ hc.1
    exact ⟨d, IsColimitCocone.sset (by rwa [hd, hx])⟩

/-- Continuity in the form of colimit cocones on cylinders. -/
theorem isCardinalContinuous_iff [Quasicategory D] {F : D ⟶ E} :
    IsCardinalContinuous κ F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      SSet.IsCardinalFiltered κ K → PreservesColimitsOfShape K F := by
  refine ⟨fun h K hK hf c x hc => ?_, fun h K hK p c hf hc => ?_⟩
  · obtain ⟨d, hd, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ c) c x rfl hc.1
    rw [← hd, ← hx] at hc ⊢
    exact (mapsToColimit_iff_isColimitCocone F d).1 (h K hK _ d hf hc.sset)
  · exact (mapsToColimit_iff_isColimitCocone F c).2 (h K hK hf _ _ (isColimitCocone_of_sset hc))

/-- **A colimit of functors preserves what the functors preserve.** -/
theorem isColimitCocone_comp_homOfVertex {h : L ⊗ Δ[1] ⟶ (ihom D).obj E}
    {x : ((ihom D).obj E) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) (hL : HasColimitsOfShape L E)
    {c : K ⊗ Δ[1] ⟶ D} {d : D _⦋0⦌} (hc : ι₁ ≫ c = SSet.const d) (hK : HasColimitsOfShape K E)
    (hl : ∀ l : L _⦋0⦌, InfinityCat.IsColimitCocone (c ≫ homOfVertex ((ι₀ ≫ h).app _ l))
      ((homOfVertex ((ι₀ ≫ h).app _ l)).app _ d)) :
    InfinityCat.IsColimitCocone (c ≫ homOfVertex x) ((homOfVertex x).app _ d) := by
  let s : (L ⊗ D) ⊗ Δ[1] ⟶ D ⊗ L ⊗ Δ[1] := lift (fst _ _ ≫ snd L D) (fst L D ▷ Δ[1])
  refine isColimitCocone_comp_of_colimitFamily (H := s ≫ MonoidalClosed.uncurry h) ?_ (fun d => ?_)
    hc (fun l => ?_) (hK _)
  · have e : MonoidalClosed.uncurry (SSet.const (X := L) x) =
        D ◁ stdSimplex.isTerminalObj₀.from L ≫ MonoidalClosed.uncurry (yonedaEquiv.symm x) := by
      rw [← MonoidalClosed.uncurry_natural_left, SSet.yonedaEquiv_symm_zero, comp_const]
    rw [← hh.1, MonoidalClosed.uncurry_natural_left] at e
    exact congrArg (lift (snd L D) (fst L D) ≫ ·) e
  · have e := hh.evalAt (fun _ => hL _) d
    rw [evalAt_app_eq_homOfVertex_app, comp_evalAt] at e
    exact e
  · have e : lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ s ≫ MonoidalClosed.uncurry h =
        homOfVertex ((ι₀ ≫ h).app _ l) := by
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_natural_left]
      rfl
    rw [e]
    exact hl l

variable (hE : HasCardinalFilteredColimits κ E)
include hE

/-- **Functors have small `κ`-filtered colimits**, if their target has. -/
theorem hasCardinalFilteredColimits_functors (D : SSet.{u}) :
    HasCardinalFilteredColimits κ ((ihom D).obj E) :=
  hasCardinalFilteredColimits_iff.2 fun K hK hf q =>
    let ⟨h, x, h₀, hh, _⟩ := exists_isColimitCocone_evalAt q fun _ =>
      hasCardinalFilteredColimits_iff.1 hE K hK hf _
    ⟨h, x, h₀, hh⟩

/-- **Evaluation at an object is `κ`-continuous.** -/
theorem isCardinalContinuous_evalAt (d : D _⦋0⦌) : IsCardinalContinuous κ (SSet.evalAt E d) :=
  isCardinalContinuous_iff.2 fun K hK hf _ _ hc => hc.evalAt (fun _ =>
    hasCardinalFilteredColimits_iff.1 hE K hK hf _) d

/-- **A small `κ`-filtered colimit of `κ`-continuous functors is `κ`-continuous.** -/
theorem isCardinalContinuous_coconeApex [Quasicategory D] (hK : ∀ n, Small.{w} (K.obj n))
    (hf : SSet.IsCardinalFiltered κ K) {p : K ⟶ (ihom D).obj E} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (hp : ∀ k : K _⦋0⦌, IsCardinalContinuous κ (homOfVertex (p.app _ k))) :
    IsCardinalContinuous κ (homOfVertex (coconeApex c)) := by
  rw [hasCardinalFilteredColimits_iff] at hE
  refine isCardinalContinuous_iff.2 fun L hL hfL h d hd => isColimitCocone_comp_homOfVertex
    (isColimitCocone_of_sset hc) (hE K hK hf) hd.1 (hE L hL hfL) fun k => ?_
  rw [ι₀_coconeCylinder]
  exact isCardinalContinuous_iff.1 (hp k) L hL hfL h d hd

end SatakeTheory.IndCompletion
