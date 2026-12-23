/-
Framed links of space that represent framed links of the sphere, and handle slides.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Lemmas.Links3.Proofs.Kirby.Moves
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Published3.WRT.KirbyColour

/-!
# Framed links of space and handle slides in the sphere

Some proofs use framed links of space with a vector field, reversals of their components and band
slides; the official Kirby colours use framed links of the sphere with integer framings, isotopies
without orientations and handle slides there.

## Main definitions

* `Published3.Links.HandleSlides.IsModel`: a framed link of space that represents one of the sphere.

## Main results

* `Published3.Links.HandleSlides.exists_isModel`: every framed link of the sphere has such a link.
* `Published3.Links.HandleSlides.exists_isModel_unknot`: closures of one letter.
* `Published3.Links.HandleSlides.slides_iff`: the two ways to say that a value does not depend on
  the directions and on handle slides.
* `Published3.Links.HandleSlides.isColouredValue_of_isotopicB`: coloured values and isotopies.
-/

open scoped Manifold ContDiff
open Metric Function QuantumGroup

namespace Published3.Links.HandleSlides

open Canon (SpatialFramedLink)

/-- The framed link `F` of space, with its components numbered by `a`, is isotopic in the sphere to
the framed link `L`, with the numbers and the directions of the components. -/
def IsModel {m : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (F : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents) : Prop :=
  L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere.toLink ∧
    ∀ k, L.framing k = F.framingNumber (a k)

/-- Every framed link of the sphere is isotopic to one of space. -/
theorem exists_isModel {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (F : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents), IsModel L F a := by
  obtain ⟨k, hk⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨F, e, he⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨k, L.framing⟩
  refine ⟨F, e, ?_, fun i => ?_⟩
  · rw [he]
    exact hk
  · exact (congrArg (fun M : Knot.IntFramedLink _ _ m => M.framing i) he).symm

/-- A framed link of space is a model of itself. -/
theorem isModel_ofPeriodOne {m : ℕ} (F : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents) :
    IsModel (Knot.IntFramedLink.ofPeriodOne F a).toSphere F a :=
  ⟨Knot.Link.IsotopicB.refl _, fun _ => rfl⟩

/-- A link is isotopic to the links of space that represent it. -/
theorem IsModel.isotopicB {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {F : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents} (h : IsModel L F a) :
    L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere :=
  Knot.IntFramedLink.isotopicB_of_toLink h.1 fun k => (h.2 k).symm

/-- For isotopy invariant values of framed links of space, the independence of the directions and of
handle slides is the independence of isotopies without orientations and of handle slides in the
sphere. -/
theorem slides_iff {X : Type*} (P : SpatialFramedLink → X → Prop) (hex : ∀ F, ∃ x, P F x)
    (hP : ∀ F G x y, F.IsIsotopic G → P F x → P G y → x = y) :
    ((∀ (F : SpatialFramedLink) (r : Fin F.numComponents → Bool) (x y : X),
        P F x → P (F.reverseComponents r) y → x = y) ∧
      ∀ (F F' : SpatialFramedLink) (x y : X), F.IsHandleSlide F' → P F x → P F' y → x = y) ↔
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (F G : SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents) (b : Fin n ≃ Fin G.numComponents)
      (x y : X), IsModel L F a → IsModel L' G b → L.IsotopicB L' ∨ Kirby.IsHandleSlide L L' →
        P F x → P G y → x = y := by
  constructor
  · rintro ⟨hr, hs⟩ m n L L' F G a b x y hF hG (h | h) hx hy
    · obtain ⟨r, hiso⟩ := (Kirby.isotopicB_sphereLink_iff a b).1
        ((hF.isotopicB.symm.trans h).trans hG.isotopicB)
      obtain ⟨z, hz⟩ := hex (F.reverseComponents r)
      exact (hr F r _ z hx hz).trans (hP _ _ _ _ hiso hz hy)
    · exact hs F G x y ((Kirby.isHandleSlide_agreement a b).2
        ⟨L, L', hF.isotopicB.symm, h, hG.isotopicB⟩) hx hy
  · intro h
    refine ⟨fun F r x y hx hy => h _ _ _ _ F _ (Equiv.refl _) (Equiv.refl _) x y
      (isModel_ofPeriodOne _ _) (isModel_ofPeriodOne _ _) (.inl ((Kirby.isotopicB_sphereLink_iff
        _ _).2 ⟨r, SpatialFramedLink.isIsotopic_refl _⟩)) hx hy, fun F F' x y hFF hx hy => ?_⟩
    obtain ⟨L, L', hL, hs, hL'⟩ :=
      (Kirby.isHandleSlide_agreement (Equiv.refl _) (Equiv.refl _)).1 hFF
    obtain ⟨Y, b, hY⟩ := exists_isModel L
    obtain ⟨Z, c, hZ⟩ := exists_isModel L'
    obtain ⟨y', hy'⟩ := hex Y
    obtain ⟨z', hz'⟩ := hex Z
    calc x = y' := h _ _ _ _ F Y _ b x y' (isModel_ofPeriodOne _ _) hY (.inl hL) hx hy'
      _ = z' := h _ _ _ _ Y Z b c y' z' hY hZ (.inr hs) hy' hz'
      _ = y := h _ _ _ _ Z F' c _ z' y hZ (isModel_ofPeriodOne _ _) (.inl hL') hz' hy

/-- A framed link of space that is an unknot with framing `1` or `-1` in the sphere and that is the
closure of a letter on two strands. -/
theorem exists_isModel_unknot (ε : ℤˣ) :
    ∃ (F : SpatialFramedLink) (a : Fin 1 ≃ Fin F.numComponents),
      IsModel ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ F a ∧
        (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)).IsLabelledClosure F fun _ => a 0 := by
  obtain ⟨L₀, v, hv, g, hiso, hlab, -, hfr⟩ :=
    (Braid.isFramedClosure_singleton_unknot (decide (ε = 1))).exists_isLabelledClosure
  have hσ : Canon.BraidGroup.ofWord ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)) =
      Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [Canon.BraidGroup.ofWord, Canon.BraidGroup.σ]
    · exact (zpow_one _).symm
    · exact (zpow_neg_one _).symm
  have hg : g = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin 1), ⟨hiso.trans (Knot.Link.IsotopicB.of_eq
    (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm), fun k => ?_⟩, ?_⟩
  · refine Eq.trans ?_ (hfr k).symm
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rw [← hσ]
    exact hg ▸ hlab

/-- Coloured values pass to isotopic links with the same framings. -/
theorem isColouredValue_of_isotopicB {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {ζ : ℂ} {m : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : L.toLink.IsotopicB L'.toLink) (hf : ∀ k, L.framing k = L'.framing k)
    {κ : Fin m → (I → ℤ) → RatFunc ℂ} {z : ℂ} (hz : WRT.Lie.IsColouredValue C ζ L κ z) :
    WRT.Lie.IsColouredValue C ζ L' κ z := by
  obtain ⟨hζ, hκ, J, hJ, hzJ⟩ := hz
  refine ⟨hζ, hκ, J, fun μ hμ => ?_, hzJ⟩
  obtain ⟨hs, n, w, e, ⟨f, L₀, hcl, hiso, he, hfr⟩, h'⟩ := hJ μ hμ
  exact ⟨hs, n, w, e, ⟨f, L₀, hcl, h.symm.trans hiso, he, fun c => (hf c).symm.trans (hfr c)⟩, h'⟩

end Published3.Links.HandleSlides
