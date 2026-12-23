/-
The basis of the skein algebra of a surface formed by the threaded primitive diagrams, from the
basis formed by the smooth multicurves.
-/
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.ThreadedBasis
import Canon.Lemmas.Skein.PrimitiveFamily

/-!
# From the basis of multicurves to the basis of threaded diagrams

The smooth multicurves of an oriented surface `F`, one for each isotopy class, form a basis of
the skein algebra of `F`.  A smooth multicurve consists of parallel copies of the curves of a
primitive diagram, so its class is a monomial in the classes of these curves, and the monomials
of the primitive diagrams with positive integers on their curves, one for each isotopy class,
are the same basis.  Replacing each power by the Chebyshev polynomial of the same degree is a
unitriangular change of basis.

## Main results

* `Skein.ThreadedDiagram.monomial`: the product of the powers of the classes of the curves of a
  diagram.
* `Skein.ThreadedDiagram.IsotopicB.monomial_eq`: isotopic diagrams have the same monomial.
* `Skein.ThreadedDiagram.exists_pushoff_monomial`: the monomial of a diagram is the class of a
  smooth multicurve, parallel copies of its curves.
* `Skein.ThreadedDiagram.isotopic_of_monomial_eq`: diagrams with positive integers and the same
  monomial are isotopic.
* `Skein.ThreadedDiagram.exists_monomial_eq_curveClass`: the class of a smooth multicurve is the
  monomial of a diagram with positive integers.
* `Skein.ThreadedDiagram.exists_monomial_eq_of_le`: lowering the integers of a diagram gives the
  monomial of a diagram with positive integers.
* `Skein.ThreadedDiagram.exists_basis_skein`: the threaded diagrams with positive integers, one
  for each isotopy class, form a basis of the skein algebra.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Two diagrams with positive integers have the same class in the quotient by isotopy exactly
when they are isotopic. -/
theorem quot_mk_subtype_eq_iff {p : ThreadedDiagram F → Prop}
    {w w' : {w : ThreadedDiagram F // p w}} :
    Quot.mk (fun w w' : {w : ThreadedDiagram F // p w} => w.1.IsotopicB w'.1) w = Quot.mk _ w' ↔
      w.1.IsotopicB w'.1 := by
  constructor
  · intro h
    have hE : Equivalence fun w w' : {w : ThreadedDiagram F // p w} => w.1.IsotopicB w'.1 :=
      ⟨fun w => IsotopicB.refl w.1, fun h => h.symm, fun h h' => h.trans h'⟩
    exact hE.eqvGen_iff.1 (Quot.eqvGen_exact h)
  · exact fun h => Quot.sound h

/-- Isotopic diagrams have the same sum of integers. -/
theorem IsotopicB.sum_colour_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    (List.ofFn w.colour).sum = (List.ofFn w'.colour).sum := by
  obtain ⟨Φ, -, -, σ, hσ⟩ := h
  rw [List.sum_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv σ _ _ fun i => ((hσ i).2).symm

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The monomial of a primitive diagram with an integer on each component: the product, in the
order of the numbering, of the powers of the classes of the curves, the exponent of a curve
being its integer. -/
def monomial (w : ThreadedDiagram F) : SkeinModule (thickenedOrientation o) R A :=
  (List.ofFn fun i => curveClass o R A (Set.range (w.curves i)) ^ w.colour i).prod

/-- Isotopic diagrams have the same monomial. -/
theorem IsotopicB.monomial_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    w.monomial o R A = w'.monomial o R A := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  refine List.prod_ofFn_eq_of_equiv σ _ _ (fun i => ?_) fun i j hij => ?_
  · rw [← (hσ i).1, (hσ i).2, curveClass_image_range o R A w i Φ h1 h0]
  · exact (commute_curveClass o R A w' hij).pow_pow _ _

/-- The monomial of a diagram is the class of a smooth multicurve: parallel copies of the curves
of the diagram in a family of bands around them. -/
theorem exists_pushoff_monomial (w : ThreadedDiagram F) :
    ∃ b : Fin w.n → ℝ × ℝ → F, IsBandFamily (𝓡∂ 2) b ∧
      (∀ i, bandLevel (b i) 0 = Set.range (w.curves i)) ∧
      IsSmoothMulticurve (pushoff b w.colour) ∧
      curveClass o R A (pushoff b w.colour) = w.monomial o R A := by
  obtain ⟨b, hb, hlev⟩ := exists_isBandFamily_bandLevel_eq o
    (c := fun i => Set.range (w.curves i)) (fun i => w.isSmoothSimpleClosedCurve_range i)
    fun i j hij => w.disjoint_range hij
  refine ⟨b, hb, hlev, isSmoothMulticurve_pushoff hb (fun i => ?_) _, ?_⟩
  · rw [hlev i]
    exact w.not_boundsSmoothDisk_range i
  · rw [curveClass_pushoff o R A hb]
    unfold monomial
    simp only [hlev]

/-- Diagrams with positive integers and the same monomial are isotopic. -/
theorem isotopic_of_monomial_eq [Nontrivial R] {w w' : ThreadedDiagram F}
    (hw : ∀ i, 1 ≤ w.colour i) (hw' : ∀ i, 1 ≤ w'.colour i)
    (h : w.monomial o R A = w'.monomial o R A) : w.IsotopicB w' := by
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  obtain ⟨b, hb, hlev, hmc, hcl⟩ := exists_pushoff_monomial o R A w
  obtain ⟨b', hb', hlev', hmc', hcl'⟩ := exists_pushoff_monomial o R A w'
  have hmk : SmoothMulticurveClass.mk _ hmc = SmoothMulticurveClass.mk _ hmc' := by
    apply β.injective
    rw [hβ _ _ ⟨hmc, rfl⟩, hβ _ _ ⟨hmc', rfl⟩, hcl, hcl', h]
  obtain ⟨Φ, σ, h1, h0, hσ⟩ := exists_isotopy_of_smoothIsotopic_pushoff hb hb'
    (fun i j => by
      rw [hlev i, hlev j]
      exact w.not_coboundSmoothAnnulus_range i j)
    (fun i j => by
      rw [hlev' i, hlev' j]
      exact w'.not_coboundSmoothAnnulus_range i j)
    hw hw' ((SmoothMulticurveClass.mk_eq_mk_iff hmc hmc').1 hmk)
  exact ⟨Φ, h1, h0, σ, fun i => by
    rw [← hlev i, ← hlev' (σ i)]
    exact hσ i⟩

/-- The class of a smooth multicurve is the monomial of a diagram with positive integers. -/
theorem exists_monomial_eq_curveClass {C : Set F} (hC : IsSmoothMulticurve C) :
    ∃ w : ThreadedDiagram F, (∀ i, 1 ≤ w.colour i) ∧ w.monomial o R A = curveClass o R A C := by
  obtain ⟨m, c, k, hc, hdis, hann, hk, hcl⟩ :=
    exists_primitive_family_of_isSmoothMulticurve o R A hC
  obtain ⟨w, h, hw⟩ := exists_of_family hc hdis hann k
  obtain ⟨n, K, hi, hd, ha, k'⟩ := w
  obtain rfl : n = m := h
  have hw' : ∀ i, Set.range (K i) = c i ∧ k' i = k i := hw
  refine ⟨⟨n, K, hi, hd, ha, k'⟩, fun i => ?_, ?_⟩
  · change 1 ≤ k' i
    rw [(hw' i).2]
    exact hk i
  · rw [hcl]
    change (List.ofFn fun i => curveClass o R A (Set.range (K i)) ^ k' i).prod = _
    simp only [hw']

/-- Lowering the integers of a diagram, some of them possibly to `0`, gives the monomial of a
diagram with positive integers: the curves whose integer is `0` are left out. -/
theorem exists_monomial_eq_of_le (w : ThreadedDiagram F) (j : Fin w.n → ℕ) :
    ∃ w' : ThreadedDiagram F, (∀ i, 1 ≤ w'.colour i) ∧
      w'.monomial o R A =
        (List.ofFn fun c => curveClass o R A (Set.range (w.curves c)) ^ j c).prod ∧
      (List.ofFn w'.colour).sum = (List.ofFn j).sum := by
  classical
  set l : List (Fin w.n) := (List.finRange w.n).filter fun c => decide (1 ≤ j c) with hl
  have hmem : ∀ a ∈ l, 1 ≤ j a := fun a ha => by
    rw [hl, List.mem_filter] at ha
    simpa using ha.2
  have hinj : Function.Injective l.get :=
    List.nodup_iff_injective_get.1 ((List.nodup_finRange w.n).filter _)
  obtain ⟨w', h, hw'⟩ := exists_of_family
    (c := fun t : Fin l.length => Set.range (w.curves (l.get t)))
    (fun t => ⟨w.isSmoothSimpleClosedCurve_range _, w.not_boundsSmoothDisk_range _⟩)
    (fun t t' htt => w.disjoint_range fun e => htt (hinj e))
    (fun t t' => w.not_coboundSmoothAnnulus_range _ _) fun t => j (l.get t)
  obtain ⟨n', K', hi', hd', ha', k'⟩ := w'
  obtain rfl : n' = l.length := h
  have hw'' : ∀ t, Set.range (K' t) = Set.range (w.curves (l.get t)) ∧ k' t = j (l.get t) := hw'
  refine ⟨⟨_, K', hi', hd', ha', k'⟩, fun t => ?_, ?_, ?_⟩
  · change 1 ≤ k' t
    rw [(hw'' t).2]
    exact hmem _ (List.get_mem l t)
  · change (List.ofFn fun t => curveClass o R A (Set.range (K' t)) ^ k' t).prod = _
    simp only [hw'']
    rw [List.ofFn_comp_get l fun c => curveClass o R A (Set.range (w.curves c)) ^ j c, hl,
      List.prod_map_filter_of_eq_one, List.ofFn_eq_map]
    intro c _ hc
    have hj : j c = 0 := by simpa using hc
    rw [hj, pow_zero]
  · change (List.ofFn k').sum = _
    rw [show k' = fun t => j (l.get t) from funext fun t => (hw'' t).2, List.ofFn_comp_get l j,
      hl, List.sum_map_filter_of_eq_zero, List.ofFn_eq_map]
    intro c _ hc
    simpa using hc

/-- The threaded diagrams with positive integers, one for each isotopy class, form a basis of
the skein algebra of an oriented surface. -/
theorem exists_basis_skein [Nontrivial R] :
    ∃ b : Module.Basis
        (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
        R (SkeinModule (thickenedOrientation o) R A),
      ∀ w, b (Quot.mk _ w) = w.1.skein o R A := by
  classical
  obtain ⟨β, hβ⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  -- a representative of every isotopy class of diagrams
  have hrep : ∀ q : Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} =>
      w.1.IsotopicB w'.1, ∃ w, Quot.mk _ w = q := Quot.exists_rep
  choose rep hrep using hrep
  have hiso : ∀ w, (rep (Quot.mk _ w)).1.IsotopicB w.1 := fun w =>
    quot_mk_subtype_eq_iff.1 (hrep _)
  -- the isotopy class of multicurves with the monomial of the representative as its class
  have hcl : ∀ q, ∃ c, β c = (rep q).1.monomial o R A := fun q => by
    obtain ⟨b, -, -, hmc, h⟩ := exists_pushoff_monomial o R A (rep q).1
    exact ⟨SmoothMulticurveClass.mk _ hmc, (hβ _ _ ⟨hmc, rfl⟩).trans h⟩
  choose e he using hcl
  have einj : Function.Injective e := fun q q' h => by
    have hm : (rep q).1.monomial o R A = (rep q').1.monomial o R A := by rw [← he, ← he, h]
    rw [← hrep q, ← hrep q']
    exact Quot.sound (isotopic_of_monomial_eq o R A (rep q).2 (rep q').2 hm)
  have esurj : Function.Surjective e := fun c => by
    obtain ⟨C, hC, rfl⟩ := SmoothMulticurveClass.exists_mk_eq c
    obtain ⟨w, hw, hm⟩ := exists_monomial_eq_curveClass o R A hC
    refine ⟨Quot.mk _ ⟨w, hw⟩, β.injective ?_⟩
    rw [he, hβ _ C ⟨hC, rfl⟩, ← hm]
    exact (hiso ⟨w, hw⟩).monomial_eq o R A
  -- the monomials of the representatives form a basis
  let bQ := β.reindex (Equiv.ofBijective e ⟨einj, esurj⟩).symm
  have hbQ : ∀ q, bQ q = (rep q).1.monomial o R A := fun q => by
    rw [← he q]
    simp only [bQ, Module.Basis.reindex_apply, Equiv.symm_symm]
    rfl
  obtain ⟨b', hb'⟩ := ThreadedBasis.exists_basis_prod_aeval_C bQ
    (fun q => (List.ofFn (rep q).1.colour).sum)
    (fun q => (List.finRange (rep q).1.n).map
      (Sigma.mk (β := fun w : ThreadedDiagram F => Fin w.n) (rep q).1))
    (fun _ c => curveClass o R A (Set.range (c.1.curves c.2)))
    (fun _ c => c.1.colour c.2)
    (fun q => (List.nodup_finRange _).map sigma_mk_injective)
    (fun q c hc => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      exact (rep q).2 i)
    (fun q => by
      rw [hbQ, List.map_map]
      unfold monomial
      rw [List.ofFn_eq_map]
      rfl)
    (fun q j hj hlt => by
      obtain ⟨w', hw', hm, hs⟩ := exists_monomial_eq_of_le o R A (rep q).1
        fun i => j ⟨(rep q).1, i⟩
      refine ⟨Quot.mk _ ⟨w', hw'⟩, ?_, ?_⟩
      · rw [(hiso ⟨w', hw'⟩).sum_colour_eq, hs, List.sum_ofFn, List.sum_ofFn]
        obtain ⟨c, hc, hcl⟩ := hlt
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
        exact Finset.sum_lt_sum
          (fun i' _ => hj _ (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩))
          ⟨i, Finset.mem_univ i, hcl⟩
      · rw [hbQ, (hiso ⟨w', hw'⟩).monomial_eq o R A, hm, List.map_map, List.ofFn_eq_map]
        rfl)
  refine ⟨b', fun w => ?_⟩
  rw [hb', List.map_map, ← (hiso w).skein_eq o R A]
  unfold skein
  rw [List.ofFn_eq_map]
  rfl

end ThreadedDiagram

end Skein
