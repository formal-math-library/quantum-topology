/-
The generator of the stalk of the vanishing cycles at a clean point.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermUnique

/-!
# The generator at a clean point

Let `X` be open in the intersection, clean with `k` common tangents and oriented by a form.  Over
`X` every critical point of every family has oriented data; their common element generates the
stalk of the cohomology sheaf of degree `-k` freely, is locally the germ of one section, and the
stalks in the other degrees vanish.

## Main definitions

* `FarTopology.SkeinFloer.pointGenerator`: the common element.

## Main results

* `FarTopology.SkeinFloer.element_eq_pointGenerator`,
  `FarTopology.SkeinFloer.bijective_smul_pointGenerator`,
  `FarTopology.SkeinFloer.isZero_stalk_of_clean`,
  `FarTopology.SkeinFloer.exists_section_pointGenerator`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal AlgebraicTopology
open Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : PairData V} {k m : ℕ} {c : ChartFamily L}

/-- A datum at `z'` with the coordinate, neighbourhood and root of one at `z` has the element at
`z'` of the class of that one. -/
theorem OrientedDatum.element_eq_localConeClass {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
    {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {z z' : c.crit} (D' : OrientedDatum c e ν z')
    (D : OrientedDatum c e ν z) (h : z'.1 ∈ D.nhd) (hη : D'.coord = D.coord)
    (hW : D'.nhd = D.nhd) (hr : HEq D'.root D.root) :
    D'.element K = localConeClass K _ _ c.critIncl L.halfDim (degree_eq e) D.nhd (x := z') h
      (D.localClass K) := by
  cases D with
  | mk η W mem r a1 a2 a3 a4 a5 a6 =>
    cases D' with
    | mk η' W' mem' r' b1 b2 b3 b4 b5 b6 =>
      dsimp only at hη hW hr
      subst hη hW
      obtain rfl := eq_of_heq hr
      rfl

open scoped Classical in
/-- **The generator at a point**: the element of some oriented datum. -/
def pointGenerator (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ)
    (z : c.crit) : (moduleStalk K z).obj ((c.vanishingCycles K).homology (-(k : ℤ))) :=
  if h : Nonempty (OrientedDatum c e ν z) then h.some.element K else 0

variable {e : Fin L.halfDim ≃ Fin m ⊕ Fin k} {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ}
  {X : Opens L.intersection}

/-- Morse coordinates at a point over `X`, with the number of coordinates of the frame. -/
theorem exists_morseCoordinates_over [FiniteDimensional ℂ V]
    (hclean : ∀ x ∈ X, IsCleanAt L k x.1) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) {z : c.crit}
    (hzX : c.toIntersection z ∈ X) :
    ∃ M : MorseCoordinates c (c.paramDim + k) m, z.1.1 ∈ M.chart.target := by
  obtain ⟨m', M, hm', hz⟩ := exists_morseCoordinates c z (hclean _ hzX)
  obtain rfl : m' = m := by
    have h : L.halfDim = m + k := by simpa using Fintype.card_congr e
    omega
  exact ⟨M, hz⟩

/-- The critical points near one over `X` are over `X`. -/
theorem eventually_critPoint_mem {z : c.crit} (hzX : c.toIntersection z ∈ X) :
    ∀ᶠ z' in 𝓝 z, c.critPoint z' ∈ Subtype.val '' (X : Set L.intersection) := by
  filter_upwards [c.toIntersection.hom.continuous.continuousAt.eventually_mem
    (X.isOpen.mem_nhds hzX)] with z' h
  exact ⟨c.toIntersection z', h, rfl⟩

variable (hν : IsOrientingForm L e (Subtype.val '' (X : Set L.intersection)) ν)
  {z : c.crit}

include hν

/-- A datum in Morse coordinates exists, and every datum has its element. -/
theorem exists_datum_morse [FiniteDimensional ℂ V] (M : MorseCoordinates c (c.paramDim + k) m)
    (hz : z.1.1 ∈ M.chart.target) (hzX : c.toIntersection z ∈ X) :
    ∃ D₀ : OrientedDatum c e ν z, D₀.coord = M.coord ∧ (∀ w ∈ D₀.nhd, w.1 ∈ M.chart.target) ∧
      ∀ D : OrientedDatum c e ν z, D.element K = D₀.element K := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨W, r, hzW, htgt, hW⟩ := M.exists_orientedDatum hν z hz (eventually_critPoint_mem hzX)
  obtain ⟨D₀, h₀, rfl, -⟩ := hW z hzW
  refine ⟨D₀, h₀, htgt, fun D => M.element_eq K hz (fun N hN => ?_) D₀ D h₀⟩
  obtain ⟨W', h1, h2, -, h3, -⟩ := M.exists_isCoordBox z hz (N.isOpen.mem_nhds hN) K
  exact ⟨W', h1, h2, h3⟩

variable (hclean : ∀ x ∈ X, IsCleanAt L k x.1) [FiniteDimensional ℂ V]
  (hzX : c.toIntersection z ∈ X)

include hclean hzX

/-- **Every oriented datum gives the generator.** -/
theorem element_eq_pointGenerator (D : OrientedDatum c e ν z) :
    D.element K = pointGenerator K e ν z := by
  obtain ⟨M, hz⟩ := exists_morseCoordinates_over hclean e hzX
  obtain ⟨D₀, -, -, h⟩ := exists_datum_morse K hν M hz hzX
  rw [pointGenerator, dif_pos ⟨D⟩]
  exact (h D).trans (h _).symm

/-- At the point there is a datum in Morse coordinates with boxes. -/
theorem exists_datum_boxes :
    ∃ D : OrientedDatum c e ν z, D.element K = pointGenerator K e ν z ∧
      ∀ N : Opens c.base, z.1 ∈ N → ∃ (W : Opens c.base) (h : W ≤ D.nhd), z.1 ∈ W ∧ W ≤ N ∧
        (∀ n, pointClasses K W n = ⊤) ∧
          IsCoordBox K (f := fun w : c.base => c.gen w.1) (D.coordWithin h)
            (D.sum_sq_coordWithin h) := by
  obtain ⟨M, hz⟩ := exists_morseCoordinates_over hclean e hzX
  obtain ⟨D₀, h₀, -, -⟩ := exists_datum_morse K hν M hz hzX
  refine ⟨D₀, element_eq_pointGenerator K hν hclean hzX D₀, fun N hN => ?_⟩
  obtain ⟨W, h1, h2, -, h3, h4⟩ := M.exists_isCoordBox z hz
    ((D₀.nhd ⊓ N).isOpen.mem_nhds ⟨D₀.mem, hN⟩) K
  exact ⟨W, fun w hw => (h2 hw).1, h1, fun w hw => (h2 hw).2, h3,
    h4 _ _ fun u => congrFun h₀ u.1.1⟩

/-- **The generator generates freely.** -/
theorem bijective_smul_pointGenerator :
    Function.Bijective fun a : K => a • pointGenerator K e ν z := by
  obtain ⟨D, hD, hbox⟩ := exists_datum_boxes K hν hclean hzX
  rw [← hD]
  exact D.bijective_smul_element K hbox

/-- **The other stalks vanish.** -/
theorem isZero_stalk_of_clean {j : ℤ} (hj : j ≠ -(k : ℤ)) :
    IsZero ((moduleStalk K z).obj ((c.vanishingCycles K).homology j)) := by
  obtain ⟨D, -, hbox⟩ := exists_datum_boxes K hν hclean hzX
  exact D.isZero_stalk_of_ne K hbox hj

/-- **The generators near a point are the germs of one section.** -/
theorem exists_section_pointGenerator :
    ∃ (O : Opens c.crit) (_ : z ∈ O)
      (s : ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.obj (op O)),
      ∀ (z' : c.crit) (h' : z' ∈ O), c.toIntersection z' ∈ X →
        ((c.vanishingCycles K).homology (-(k : ℤ))).presheaf.germ O z' h' s =
          pointGenerator K e ν z' := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨M, hz⟩ := exists_morseCoordinates_over hclean e hzX
  obtain ⟨W, r, hzW, htgt, hW⟩ := M.exists_orientedDatum hν z hz (eventually_critPoint_mem hzX)
  obtain ⟨D, hD, rfl, hDr⟩ := hW z hzW
  obtain ⟨s, hs⟩ := exists_section_localConeClass K (fun w : c.base => c.gen w.1)
    (fun w : c.base => projectionRatio L c.map c.gen w.1) c.critIncl L.halfDim (degree_eq e)
    D.nhd (D.localClass K)
  refine ⟨(Opens.map c.critIncl).obj D.nhd, hzW, s, fun z' h' hX' => ?_⟩
  obtain ⟨D', hD', hDW', hDr'⟩ := hW z' h'
  rw [← element_eq_pointGenerator K hν hclean hX' D']
  exact (hs z' h').symm.trans (D'.element_eq_localConeClass K D h'
    (hD'.trans hD.symm) hDW' (hDr'.trans hDr.symm)).symm

end FarTopology.SkeinFloer

end
