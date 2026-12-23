/-
Primitive diagrams whose components carry integers, and their isotopy: basic facts.
-/
import Canon.Skein.ThreadedDiagram
import Canon.Skein.Threading
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Lemmas.Surface.SmoothLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.ThreadedBasis
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Primitive diagrams with integers on their components: isotopy and skeins

Facts about `Skein.ThreadedDiagram`, `Skein.ThreadedDiagram.IsotopicB` and
`Skein.ThreadedDiagram.skein`.

## Main statements

* `Skein.ThreadedDiagram.exists_of_family`: every finite family of pairwise disjoint smooth simple
  closed curves, none bounding a smooth disc and no two cobounding a smooth annulus, with any
  integers, is a diagram.
* `Skein.ThreadedDiagram.isPrimitive`, `Skein.ThreadedDiagram.exists_carrier_eq_iff`: the unions
  of the curves of the diagrams are exactly the smooth primitive diagrams.
* `Skein.ThreadedDiagram.IsotopicB.refl`, `.symm`, `.trans`, `isotopic_equivalence`: isotopy is an
  equivalence relation; `quot_mk_eq_iff`: two diagrams have the same class in the quotient by
  isotopy exactly when they are isotopic.
* `Skein.ThreadedDiagram.IsotopicB.n_eq`, `IsotopicB.map_colour_eq`: isotopic diagrams have the same
  number of components and the same integers with the same multiplicities.
* `Skein.ThreadedDiagram.IsotopicB.smoothIsotopic`: the unions of the curves of isotopic diagrams
  are smoothly isotopic subsets of the surface.
* `Skein.ThreadedDiagram.isotopic_of_range_eq`: diagrams with the same curves and integers, up to
  numbering and parametrisation, are isotopic.
* `Skein.ThreadedDiagram.skein_of_n_eq_one`, `skein_of_colour_eq_zero`, `skein_add_two`,
  `skein_mul_skein`: the skein of a diagram with one curve, and the rules of the Chebyshev
  polynomials for it.
* `Skein.ThreadedDiagram.commute_curveClass`: the classes of two curves of a diagram commute.
* `Skein.ThreadedDiagram.skein_eq_of_range_eq`: the skein does not depend on the numbering and
  the parametrisations of the curves.
* `Skein.ThreadedDiagram.IsotopicB.skein_eq`: isotopic diagrams have the same skein.
* `Skein.ThreadedDiagram.skein_eq_thread`: the skein of a diagram with one curve is the threading
  `Skein.threadFamily` of the Chebyshev polynomial along the vertical band over the curve.
* `Skein.ThreadedDiagram.exists_basis_skein_of_basis_pow`,
  `Skein.ThreadedDiagram.exists_basis_one_skein_of_basis_pow`: when the powers of the class of a
  curve form a basis of the skein algebra, so do the threaded curves `T_k (S)`, `k ≥ 0`, if `2`
  is invertible, and `1`, `T_k (S)`, `k ≥ 1`, over every ring.
* `Skein.ThreadedDiagram.skein_ne_one`: for `A ^ 4 = -1` a curve threaded with `T_1` is not the
  unit.
-/

open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Skein.ThreadedDiagram

open Skein.SurfaceDiagram (timeDiffeo timeDiffeo_apply)

/-! ### The curves of a diagram -/

/-- Each curve of a diagram is contained in the union of the curves. -/
theorem range_subset_carrier (w : ThreadedDiagram F) (i : Fin w.n) :
    Set.range (w.curves i) ⊆ w.curves.carrier :=
  Set.subset_iUnion (fun j => Set.range (w.curves j)) i

/-- The curves of a diagram lie in the interior of the surface. -/
theorem range_subset_interior (w : ThreadedDiagram F) (i : Fin w.n) :
    Set.range (w.curves i) ⊆ (𝓡∂ 2).interior F := by
  rintro _ ⟨t, rfl⟩
  exact w.isInteriorPoint i t

/-- Each curve of a diagram is a smooth simple closed curve. -/
theorem isSmoothSimpleClosedCurve_range (w : ThreadedDiagram F) (i : Fin w.n) :
    Surface.IsSmoothSimpleClosedCurve (Set.range (w.curves i)) :=
  w.curves.isSmoothSimpleClosedCurve_range i (w.isInteriorPoint i)

/-- Distinct curves of a diagram are disjoint. -/
theorem disjoint_range (w : ThreadedDiagram F) {i j : Fin w.n} (hij : i ≠ j) :
    Disjoint (Set.range (w.curves i)) (Set.range (w.curves j)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (w.curves.injective ht.symm).1

/-- The union of the curves of a diagram is a smooth primitive diagram. -/
theorem isPrimitive (w : ThreadedDiagram F) :
    Surface.IsSmoothPrimitiveDiagram w.curves.carrier :=
  (Surface.isSmoothPrimitiveDiagram_iff_exists_family _).2
    ⟨w.n, fun i => Set.range (w.curves i),
      fun i => ⟨w.isSmoothSimpleClosedCurve_range i, w.not_boundsSmoothDisk_range i⟩,
      fun _ _ hij => w.disjoint_range hij, w.not_coboundSmoothAnnulus_range, rfl⟩

/-- The union of the curves of a diagram is a smooth multicurve. -/
theorem isSmoothMulticurve_carrier (w : ThreadedDiagram F) :
    Surface.IsSmoothMulticurve w.curves.carrier :=
  w.isPrimitive.1

/-- The union of the curves of a diagram is not a curve that bounds a smooth disc. -/
theorem carrier_ne_of_boundsSmoothDisk (w : ThreadedDiagram F) {S : Set F}
    (hS : Surface.BoundsSmoothDisk S) : w.curves.carrier ≠ S := fun h =>
  hS.not_isSmoothPrimitiveDiagram (h ▸ w.isPrimitive)

/-- The curve of a diagram with one component is the union of its curves. -/
theorem range_eq_carrier (w : ThreadedDiagram F) (hn : w.n = 1) (i : Fin w.n) :
    Set.range (w.curves i) = w.curves.carrier := by
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  subst hn
  change Set.range (L i) = ⋃ j, Set.range (L j)
  rw [Subsingleton.elim i 0]
  exact (ciSup_unique (s := fun j => Set.range (L j))).symm

/-- The union of the curves of a diagram without components is empty. -/
theorem carrier_eq_empty (w : ThreadedDiagram F) (hn : w.n = 0) : w.curves.carrier = ∅ := by
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  subst hn
  exact Set.iUnion_of_empty _

/-! ### Diagrams from families of curves -/

/-- Every finite family of pairwise disjoint smooth simple closed curves, none of which bounds a
smooth disc and no two of which cobound a smooth annulus, with an integer on each curve, is a
diagram. -/
theorem exists_of_family {n : ℕ} {c : Fin n → Set F}
    (hc : ∀ i, Surface.IsSmoothSimpleClosedCurve (c i) ∧ ¬ Surface.BoundsSmoothDisk (c i))
    (hdis : Pairwise (Function.onFun Disjoint c))
    (hann : ∀ i j, ¬ Surface.CoboundSmoothAnnulus (c i) (c j)) (k : Fin n → ℕ) :
    ∃ w : ThreadedDiagram F, ∃ h : w.n = n, ∀ i : Fin n,
      Set.range (w.curves (Fin.cast h.symm i)) = c i ∧ w.colour (Fin.cast h.symm i) = k i := by
  obtain ⟨K, hK⟩ := Surface.exists_link_range_eq (fun i => (hc i).1) hdis
  refine ⟨⟨n, K, fun i t => (hc i).1.isInteriorPoint (hK i ▸ Set.mem_range_self t),
    fun i => hK i ▸ (hc i).2, fun i j => hK i ▸ hK j ▸ hann i j, k⟩, rfl, fun i => ⟨hK i, rfl⟩⟩

/-- The unions of the curves of the diagrams are exactly the smooth primitive diagrams. -/
theorem exists_carrier_eq_iff (C : Set F) :
    (∃ w : ThreadedDiagram F, w.curves.carrier = C) ↔ Surface.IsSmoothPrimitiveDiagram C := by
  constructor
  · rintro ⟨w, rfl⟩
    exact w.isPrimitive
  · intro h
    obtain ⟨n, c, hc, hdis, hann, rfl⟩ :=
      (Surface.isSmoothPrimitiveDiagram_iff_exists_family C).1 h
    obtain ⟨w, hn, hw⟩ := exists_of_family hc hdis hann fun _ => 0
    refine ⟨w, ?_⟩
    ext x
    simp only [Knot.Link.carrier, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨Fin.cast hn j, ?_⟩
      rw [← (hw (Fin.cast hn j)).1]
      exact hj
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast hn.symm i, (hw i).1 ▸ hi⟩

variable (F) in
/-- Every surface carries the empty diagram. -/
theorem exists_n_eq_zero : ∃ w : ThreadedDiagram F, w.n = 0 := by
  obtain ⟨w, h, -⟩ := exists_of_family (F := F) (n := 0) (c := fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨w, h⟩

/-- A smooth simple closed curve that bounds no smooth disc, with any integer, is a diagram with
one component. -/
theorem exists_of_curve {S : Set F} (hS : Surface.IsSmoothSimpleClosedCurve S)
    (hd : ¬ Surface.BoundsSmoothDisk S) (k : ℕ) :
    ∃ w : ThreadedDiagram F, w.n = 1 ∧ w.curves.carrier = S ∧ ∀ i, w.colour i = k := by
  obtain ⟨w, h, hw⟩ := exists_of_family (n := 1) (c := fun _ => S) (fun _ => ⟨hS, hd⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => Surface.not_coboundSmoothAnnulus_self S) (fun _ => k)
  refine ⟨w, h, ?_, fun i => ?_⟩
  · rw [← w.range_eq_carrier h (Fin.cast h.symm 0)]
    exact (hw 0).1
  · have hi : i = Fin.cast h.symm 0 := Subsingleton.elim (α := Fin w.n) (h := by
      rw [h]; infer_instance) _ _
    rw [hi]
    exact (hw 0).2

/-! ### Isotopy -/

/-- Every diagram is isotopic to itself. -/
theorem IsotopicB.refl (w : ThreadedDiagram F) : w.IsotopicB w :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, Equiv.refl _,
    fun _ => ⟨Set.image_id' _, rfl⟩⟩

/-- Isotopy of diagrams is symmetric: the inverse isotopy. -/
theorem IsotopicB.symm {w w' : ThreadedDiagram F} (h : w.IsotopicB w') : w'.IsotopicB w := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  have h1' := Surface.fst_symm_apply_of_fst Φ h1
  refine ⟨Φ.symm, h1', fun p => ?_, σ.symm, fun j => ?_⟩
  · rw [← h0 p, Φ.symm_apply_apply, h0]
  · obtain ⟨hi, hk⟩ := hσ (σ.symm j)
    rw [Equiv.apply_symm_apply] at hi hk
    refine ⟨?_, hk.symm⟩
    rw [← hi, Set.image_image]
    have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hid : ∀ p : F, (Φ.symm (1, (Φ (1, p)).2)).2 = p := fun p => by
      rw [← hΦ p, Φ.symm_apply_apply]
    simp only [hid]
    exact Set.image_id' _

/-- Isotopy of diagrams is transitive: the composite isotopy. -/
theorem IsotopicB.trans {w w' w'' : ThreadedDiagram F} (h : w.IsotopicB w')
    (h' : w'.IsotopicB w'') : w.IsotopicB w'' := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  obtain ⟨Ψ, k1, k0, τ, hτ⟩ := h'
  refine ⟨Φ.trans Ψ, fun x => ?_, fun p => ?_, σ.trans τ, fun i => ?_⟩
  · simp [k1, h1]
  · simp [k0, h0]
  · obtain ⟨hi, hk⟩ := hσ i
    obtain ⟨hi', hk'⟩ := hτ (σ i)
    refine ⟨?_, hk'.trans hk⟩
    have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) =
        (fun p => (Ψ (1, p)).2) ∘ fun p => (Φ (1, p)).2 := by
      ext p
      simp only [Function.comp_apply]
      rw [← hΦ]
      rfl
    rw [hfun, Set.image_comp, hi, hi']
    rfl

/-- Isotopy of diagrams is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (IsotopicB (F := F)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- Two diagrams have the same class in the quotient by isotopy exactly when they are
isotopic. -/
theorem quot_mk_eq_iff {w w' : ThreadedDiagram F} :
    Quot.mk IsotopicB w = Quot.mk IsotopicB w' ↔ w.IsotopicB w' :=
  ⟨fun h => isotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- Isotopic diagrams have the same number of components. -/
theorem IsotopicB.n_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') : w.n = w'.n := by
  obtain ⟨-, -, -, σ, -⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- Isotopic diagrams carry the same integers, with the same multiplicities. -/
theorem IsotopicB.map_colour_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    (Finset.univ : Finset (Fin w.n)).val.map w.colour =
      (Finset.univ : Finset (Fin w'.n)).val.map w'.colour := by
  obtain ⟨Φ, -, -, σ, hσ⟩ := h
  have h1 : w.colour = w'.colour ∘ σ := funext fun i => ((hσ i).2).symm
  rw [h1, ← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv σ)

/-- An isotopy of diagrams gives a diffeomorphism of the surface, its time-one map, that carries
the curves of the first diagram onto the curves of the second. -/
theorem IsotopicB.exists_diffeomorph {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    ∃ (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (σ : Fin w.n ≃ Fin w'.n), ∀ i,
      φ '' Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
        w'.colour (σ i) = w.colour i := by
  obtain ⟨Φ, h1, -, σ, hσ⟩ := h
  exact ⟨timeDiffeo Φ h1 1, σ, hσ⟩

/-- The unions of the curves of two isotopic diagrams are smoothly isotopic subsets of the
surface. -/
theorem IsotopicB.smoothIsotopic {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    Surface.SmoothIsotopic w.curves.carrier w'.curves.carrier := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  refine ⟨Φ, h1, h0, ?_⟩
  simp only [Knot.Link.carrier, Set.image_iUnion]
  exact (Set.iUnion_congr fun i => (hσ i).1).trans
    (σ.iSup_comp (g := fun j => Set.range (w'.curves j)))

/-- Two diagrams with the same curves and the same integers, up to the numbering and the
parametrisations of the curves, are isotopic. -/
theorem isotopic_of_range_eq {w w' : ThreadedDiagram F} (σ : Fin w.n ≃ Fin w'.n)
    (h : ∀ i, Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
      w'.colour (σ i) = w.colour i) : w.IsotopicB w' :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, σ,
    fun i => ⟨(Set.image_id' _).trans (h i).1, (h i).2⟩⟩

/-- Two diagrams with one component each are isotopic as soon as their curves are smoothly
isotopic subsets of the surface and carry the same integer. -/
theorem isotopic_of_smoothIsotopic {w w' : ThreadedDiagram F} (hn : w.n = 1) (hn' : w'.n = 1)
    (h : Surface.SmoothIsotopic w.curves.carrier w'.curves.carrier)
    (hk : ∀ i j, w'.colour j = w.colour i) : w.IsotopicB w' := by
  obtain ⟨Φ, h1, h0, him⟩ := h
  have hcard : Fintype.card (Fin w.n) = Fintype.card (Fin w'.n) := by simp [hn, hn']
  refine ⟨Φ, h1, h0, Fintype.equivOfCardEq hcard, fun i => ⟨?_, hk i _⟩⟩
  rw [range_eq_carrier w hn, range_eq_carrier w' hn', him]

/-- Isotopic diagrams with one component carry the same integer. -/
theorem IsotopicB.colour_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') (hn : w.n = 1)
    (i : Fin w.n) (j : Fin w'.n) : w'.colour j = w.colour i := by
  have hn' : w'.n = 1 := h.n_eq ▸ hn
  obtain ⟨Φ, -, -, σ, hσ⟩ := h
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  obtain ⟨n', L', hint', hdisk', hann', k'⟩ := w'
  subst hn
  subst hn'
  rw [Subsingleton.elim j (σ i)]
  exact (hσ i).2

/-- Any two diagrams without components are isotopic. -/
theorem isotopic_of_n_eq_zero {w w' : ThreadedDiagram F} (hn : w.n = 0) (hn' : w'.n = 0) :
    w.IsotopicB w' := by
  have hcard : Fintype.card (Fin w.n) = Fintype.card (Fin w'.n) := by simp [hn, hn']
  refine isotopic_of_range_eq (Fintype.equivOfCardEq hcard) fun i => ?_
  exact (Fin.cast hn i).elim0

/-- The class of a subset `C` of a surface, modelled on any model, is the class of every framed
link with underlying set `C × [-1, 1]`. -/
theorem curveClass_eq_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {C : Set M}
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)}
    (hL : (L : Set (M × ℝ)) = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A L :=
  curveClass_eq_mk_of_coe_eq o R A hL

/-! ### The skein of a diagram -/

section Skein

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein of a diagram without components is the unit of the skein algebra. -/
theorem skein_of_n_eq_zero (w : ThreadedDiagram F) (hn : w.n = 0) : w.skein o R A = 1 := by
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  subst hn
  simp [skein]

/-- The skein of a diagram with one component is the Chebyshev polynomial of its integer,
evaluated at the class of its curve. -/
theorem skein_of_n_eq_one (w : ThreadedDiagram F) (hn : w.n = 1) (i : Fin w.n) :
    w.skein o R A = Polynomial.aeval (curveClass o R A w.curves.carrier)
      (Polynomial.Chebyshev.C R (w.colour i)) := by
  have hc := fun j => range_eq_carrier w hn j
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  subst hn
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [skein, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [hc 0]

/-- Threading a curve with `T_0` gives twice the unit. -/
theorem skein_of_colour_eq_zero (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 0) : w.skein o R A = 2 := by
  have i : Fin w.n := Fin.cast hn.symm 0
  rw [skein_of_n_eq_one o R A w hn i, hk i, Nat.cast_zero, Polynomial.Chebyshev.C_zero]
  exact map_ofNat (Polynomial.aeval _) 2

/-- Threading a curve with `T_1` gives the class of the curve. -/
theorem skein_of_colour_eq_one (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 1) : w.skein o R A = curveClass o R A w.curves.carrier := by
  have i : Fin w.n := Fin.cast hn.symm 0
  rw [skein_of_n_eq_one o R A w hn i, hk i]
  simp

/-- Threading a curve with `T_2` gives the square of its class minus twice the unit. -/
theorem skein_of_colour_eq_two (w : ThreadedDiagram F) (hn : w.n = 1)
    (hk : ∀ i, w.colour i = 2) :
    w.skein o R A = curveClass o R A w.curves.carrier ^ 2 - 2 := by
  have i : Fin w.n := Fin.cast hn.symm 0
  rw [skein_of_n_eq_one o R A w hn i, hk i, Nat.cast_ofNat, Polynomial.Chebyshev.C_two, map_sub,
    map_pow, Polynomial.aeval_X]
  exact congrArg _ (map_ofNat (Polynomial.aeval _) 2)

/-- The recursion of the Chebyshev polynomials, for the skeins of three diagrams with the same
curve and the integers `k`, `k + 1` and `k + 2`. -/
theorem skein_add_two {w₀ w₁ w₂ : ThreadedDiagram F} (h₀ : w₀.n = 1) (h₁ : w₁.n = 1)
    (h₂ : w₂.n = 1) (hc₁ : w₁.curves.carrier = w₀.curves.carrier)
    (hc₂ : w₂.curves.carrier = w₀.curves.carrier) (k : ℕ) (hk₀ : ∀ i, w₀.colour i = k)
    (hk₁ : ∀ i, w₁.colour i = k + 1) (hk₂ : ∀ i, w₂.colour i = k + 2) :
    w₂.skein o R A = curveClass o R A w₀.curves.carrier * w₁.skein o R A - w₀.skein o R A := by
  rw [skein_of_n_eq_one o R A w₀ h₀ (Fin.cast h₀.symm 0),
    skein_of_n_eq_one o R A w₁ h₁ (Fin.cast h₁.symm 0),
    skein_of_n_eq_one o R A w₂ h₂ (Fin.cast h₂.symm 0), hk₀, hk₁, hk₂, hc₁, hc₂]
  push_cast
  rw [Polynomial.Chebyshev.C_add_two]
  simp

/-- The product-to-sum formula `T_m T_n = T_(m+n) + T_|m-n|` of the Chebyshev polynomials, for
the skeins of four diagrams with the same curve and the integers `m`, `n`, `m + n` and
`|m - n|`. -/
theorem skein_mul_skein {w w' wp wm : ThreadedDiagram F} (h : w.n = 1) (h' : w'.n = 1)
    (hp : wp.n = 1) (hm : wm.n = 1) (hc' : w'.curves.carrier = w.curves.carrier)
    (hcp : wp.curves.carrier = w.curves.carrier) (hcm : wm.curves.carrier = w.curves.carrier)
    (m n : ℕ) (hk : ∀ i, w.colour i = m) (hk' : ∀ i, w'.colour i = n)
    (hkp : ∀ i, wp.colour i = m + n) (hkm : ∀ i, wm.colour i = ((m : ℤ) - n).natAbs) :
    w.skein o R A * w'.skein o R A = wp.skein o R A + wm.skein o R A := by
  rw [skein_of_n_eq_one o R A w h (Fin.cast h.symm 0),
    skein_of_n_eq_one o R A w' h' (Fin.cast h'.symm 0),
    skein_of_n_eq_one o R A wp hp (Fin.cast hp.symm 0),
    skein_of_n_eq_one o R A wm hm (Fin.cast hm.symm 0), hk, hk', hkp, hkm, hc', hcp, hcm,
    ← map_mul, ← map_add, Polynomial.Chebyshev.C_mul_C, Polynomial.Chebyshev.C_natAbs]
  push_cast
  rfl

/-- The composition rule `T_m (T_n (x)) = T_(mn) (x)` of the Chebyshev polynomials: evaluating
`T_m` at the skein of a diagram with one curve and the integer `n` gives the skein of the
diagram with the same curve and the integer `m * n`. -/
theorem aeval_skein {w w' : ThreadedDiagram F} (h : w.n = 1) (h' : w'.n = 1)
    (hc' : w'.curves.carrier = w.curves.carrier) (m n : ℕ) (hk : ∀ i, w.colour i = n)
    (hk' : ∀ i, w'.colour i = m * n) :
    Polynomial.aeval (w.skein o R A) (Polynomial.Chebyshev.C R m) = w'.skein o R A := by
  rw [skein_of_n_eq_one o R A w h (Fin.cast h.symm 0),
    skein_of_n_eq_one o R A w' h' (Fin.cast h'.symm 0), hk, hk', hc', Nat.cast_mul,
    Polynomial.Chebyshev.C_mul, Polynomial.aeval_comp]

/-- The skein of a diagram with two curves is the product of the two threaded curves. -/
theorem skein_of_n_eq_two (w : ThreadedDiagram F) (h : w.n = 2) :
    w.skein o R A =
      Polynomial.aeval (curveClass o R A (Set.range (w.curves (Fin.cast h.symm 0))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 0))) *
        Polynomial.aeval (curveClass o R A (Set.range (w.curves (Fin.cast h.symm 1))))
          (Polynomial.Chebyshev.C R (w.colour (Fin.cast h.symm 1))) := by
  obtain ⟨n, L, hint, hdisk, hann, k⟩ := w
  cases h
  simp [skein, List.ofFn_succ]

/-! ### Commutation and invariance under isotopy -/

/-- Over each curve of a diagram stands a vertical framed link of the thickened surface. -/
theorem exists_framedLink_range (w : ThreadedDiagram F) (i : Fin w.n) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = Set.range (w.curves i) ×ˢ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc (w.curves.component i)
    (fun _ t => w.isInteriorPoint i t) (a := -1) (b := 1) (by norm_num)
  exact ⟨L, by rw [hL, Knot.Link.carrier_component]⟩

/-- The classes of two different curves of a diagram commute in the skein algebra: the curves
are disjoint, so stacking their vertical links in either order gives their union. -/
theorem commute_curveClass (w : ThreadedDiagram F) {i j : Fin w.n} (hij : i ≠ j) :
    Commute (curveClass o R A (Set.range (w.curves i)))
      (curveClass o R A (Set.range (w.curves j))) := by
  obtain ⟨L₁, h₁⟩ := exists_framedLink_range w i
  obtain ⟨L₂, h₂⟩ := exists_framedLink_range w j
  have hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ))) := by
    rw [h₁, h₂]
    exact (disjoint_range w hij).mono (Set.fst_image_prod_subset _ _)
      (Set.fst_image_prod_subset _ _)
  have key : ∀ {L L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)},
      Disjoint (Prod.fst '' (L : Set (F × ℝ))) (Prod.fst '' (L' : Set (F × ℝ))) →
      SkeinModule.mk (thickenedOrientation o) R A L *
          SkeinModule.mk (thickenedOrientation o) R A L' =
        SkeinModule.mk (thickenedOrientation o) R A (L.union L') := by
    intro L L' h
    rw [SkeinAlgebra.mk_mul_mk]
    exact SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_stack_union h
      (FramedLink.coe_stack L L')
      (FramedLink.coe_union (LinkClass.disjoint_of_disjoint_fst h))).isotopic
  rw [curveClass_eq_mk o R A h₁, curveClass_eq_mk o R A h₂]
  change _ * _ = _ * _
  rw [key hd, key hd.symm, FramedLink.union_comm]

/-- The factors of the skein of a diagram that belong to two different curves commute. -/
theorem commute_aeval_curveClass (w : ThreadedDiagram F) {i j : Fin w.n} (hij : i ≠ j)
    (p q : Polynomial R) :
    Commute (Polynomial.aeval (curveClass o R A (Set.range (w.curves i))) p)
      (Polynomial.aeval (curveClass o R A (Set.range (w.curves j))) q) := by
  have hc := commute_curveClass o R A w hij
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    ((hc.pow_pow a b).smul_left _).smul_right _

/-- A diffeomorphism of the surface that is the time-one map of an isotopy does not change the
class of a curve of a diagram. -/
theorem curveClass_image_range (w : ThreadedDiagram F) (i : Fin w.n)
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (h1 : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) :
    curveClass o R A ((fun p => (Φ (1, p)).2) '' Set.range (w.curves i)) =
      curveClass o R A (Set.range (w.curves i)) := by
  set K := w.curves.component i
  let Ψ : ℝ → Knot.Link (𝓡∂ 2) F 1 := fun u => K.mapDiffeo (timeDiffeo Φ h1 u)
  have hΨ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => Ψ p.1 j p.2 := by
    intro j
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        (fun p : ℝ × ℝ => (p.1, K j p.2)) :=
      contMDiff_fst.prodMk ((K.contMDiff j).comp contMDiff_snd)
    exact contMDiff_snd.comp (Φ.contMDiff.comp hpair)
  have hint : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j t, (𝓡∂ 2).IsInteriorPoint (Ψ u j t) := by
    intro u _ j t
    exact (((timeDiffeo Φ h1 u).isLocalDiffeomorph (w.curves i t)).isInteriorPoint_iff
      (by simp)).1 (w.isInteriorPoint i t)
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc (Ψ 0)
    (hint 0 ⟨le_rfl, zero_le_one⟩) (a := -1) (b := 1) (by norm_num)
  obtain ⟨L', hL'⟩ := exists_framedLink_carrier_prod_Icc (Ψ 1)
    (hint 1 ⟨zero_le_one, le_rfl⟩) (a := -1) (b := 1) (by norm_num)
  have hc0 : (Ψ 0).carrier = Set.range (w.curves i) := by
    change (K.mapDiffeo (timeDiffeo Φ h1 0)).carrier = _
    rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_component]
    refine (Set.image_congr fun p _ => ?_).trans (Set.image_id _)
    rw [timeDiffeo_apply, h0]
    rfl
  have hc1 : (Ψ 1).carrier = (fun p => (Φ (1, p)).2) '' Set.range (w.curves i) := by
    change (K.mapDiffeo (timeDiffeo Φ h1 1)).carrier = _
    rw [Knot.Link.carrier_mapDiffeo, Knot.Link.carrier_component]
    rfl
  rw [curveClass_eq_mk o R A (hc1 ▸ hL'), curveClass_eq_mk o R A (hc0 ▸ hL)]
  exact (SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_of_link_family hΨ hint
    (by norm_num) hL hL').isotopic).symm

/-- Two diagrams whose threaded curves are the same elements of the skein algebra, up to a
bijection of the indices, have the same skein: the factors commute. -/
theorem skein_eq_of_aeval_eq {w w' : ThreadedDiagram F} (σ : Fin w.n ≃ Fin w'.n)
    (hfac : ∀ i, Polynomial.aeval (curveClass o R A (Set.range (w'.curves (σ i))))
        (Polynomial.Chebyshev.C R (w'.colour (σ i))) =
      Polynomial.aeval (curveClass o R A (Set.range (w.curves i)))
        (Polynomial.Chebyshev.C R (w.colour i))) : w.skein o R A = w'.skein o R A := by
  have hcomm := fun (i j : Fin w'.n) (hij : i ≠ j) =>
    commute_aeval_curveClass o R A w' hij (Polynomial.Chebyshev.C R (w'.colour i))
      (Polynomial.Chebyshev.C R (w'.colour j))
  obtain ⟨n, K, hint, hdisk, hann, k⟩ := w
  obtain ⟨n', K', hint', hdisk', hann', k'⟩ := w'
  obtain rfl : n = n' := by simpa using Fintype.card_congr σ
  have hperm := Equiv.Perm.ofFn_comp_perm σ fun i =>
    Polynomial.aeval (curveClass o R A (Set.range (K' i))) (Polynomial.Chebyshev.C R (k' i))
  have hpair := List.pairwise_ofFn.2 fun i j (hij : i < j) => hcomm i j hij.ne
  exact (congrArg (fun f => (List.ofFn f).prod) (funext hfac)).symm.trans
    (hperm.symm.prod_eq' hpair).symm

/-- Diagrams with the same curves and the same integers, up to the numbering and the
parametrisations of the curves, have the same skein: the order of the factors does not
matter. -/
theorem skein_eq_of_range_eq {w w' : ThreadedDiagram F} (σ : Fin w.n ≃ Fin w'.n)
    (h : ∀ i, Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
      w'.colour (σ i) = w.colour i) : w.skein o R A = w'.skein o R A :=
  skein_eq_of_aeval_eq o R A σ fun i => by rw [← (h i).1, (h i).2]

/-- Isotopic diagrams give the same element of the skein algebra.  In particular the skein of a
diagram does not depend on the numbering, the parametrisations or the directions of its
curves. -/
theorem IsotopicB.skein_eq {w w' : ThreadedDiagram F} (h : w.IsotopicB w') :
    w.skein o R A = w'.skein o R A := by
  obtain ⟨Φ, h1, h0, σ, hσ⟩ := h
  exact skein_eq_of_aeval_eq o R A σ fun i => by
    rw [← (hσ i).1, (hσ i).2, curveClass_image_range o R A w i Φ h1 h0]

/-! ### Threading along the vertical band -/

/-- The skein of a diagram with one curve is obtained by threading the Chebyshev polynomial of
its integer along the vertical band of heights `[-1, 1]` over the curve, in the sense of
`Skein.threadFamily`: each monomial `X ^ j` stands for `j` parallel copies of the band. -/
theorem skein_eq_thread (w : ThreadedDiagram F) (hn : w.n = 1) (i : Fin w.n) :
    w.skein o R A = threadFamily (thickenedOrientation o) A
      (fun _ : Fin 1 => Polynomial.Chebyshev.C R (w.colour i))
      (fun _ => verticalBand (unitCurve w.curves i) (fun _ => 0) 1) := by
  obtain ⟨K, hK⟩ := exists_framedLink_range w i
  have hγ := contMDiff_unitCurve w.curves i
  have hγp := periodic_unitCurve w.curves i
  have himm := mfderiv_unitCurve_ne_zero w.curves i
  have hinj : ∀ t t', unitCurve w.curves i t = unitCurve w.curves i t' → ∃ k : ℤ, t' = t + k :=
    fun t t' h => (unitCurve_eq_imp w.curves h).2
  have hint : ∀ t, (𝓡∂ 2).IsInteriorPoint (unitCurve w.curves i t) :=
    fun t => w.isInteriorPoint i _
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (unitCurve w.curves i) (fun _ => (0 : ℝ)) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => unitCurve w.curves i)
      (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ) (fun _ => hγp)
      (fun _ => himm) (fun _ => hinj) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
      (fun _ => hint)
  rw [← range_unitCurve] at hK
  have hpow : ∀ j : ℕ, SkeinModule.mk (thickenedOrientation o) R A
      (cable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand (unitCurve w.curves i)
        (fun _ => (0 : ℝ)) 1) fun _ => j) =
      SkeinModule.mk (thickenedOrientation o) R A K ^ j := by
    intro j
    refine mk_prod_parallelStrip_eq_pow o R A hγ hγp himm hinj hint hK j _ ?_
    rw [coe_cable hb]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, verticalBand_apply, zero_add, one_mul, Prod.mk.injEq,
      Set.mem_prod, Set.mem_range]
    exact ⟨fun ⟨_, s, t, ht, hs, hy⟩ => ⟨⟨s, hs⟩, hy ▸ ht⟩,
      fun ⟨⟨s, hs⟩, hy⟩ => ⟨0, s, y, hy, hs, rfl⟩⟩
  rw [skein_of_n_eq_one o R A w hn i, ← range_eq_carrier w hn i, ← range_unitCurve,
    curveClass_eq_mk o R A hK, thread_knot]
  simp only [hpow]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  simp only [Algebra.smul_def]

/-! ### Bases of threaded curves from a basis of powers -/

/-- The linear isomorphism from polynomials to the skein algebra that a basis of powers of the
class of a curve gives is the evaluation at that class. -/
theorem basisMonomials_equiv_eq_aeval {C : Set F} (b : Module.Basis ℕ R (SkeinAlgebra o R A))
    (hb : ∀ k, b k = curveClass o R A C ^ k) (p : Polynomial R) :
    (Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ) p =
      Polynomial.aeval (curveClass o R A C) p := by
  have he : (((Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ) :
      Polynomial R ≃ₗ[R] SkeinAlgebra o R A) : Polynomial R →ₗ[R] SkeinAlgebra o R A) =
      (Polynomial.aeval (curveClass o R A C)).toLinearMap := by
    refine (Polynomial.basisMonomials R).ext fun k => ?_
    have h1 : (Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ)
        (Polynomial.basisMonomials R k) = b k :=
      ((Polynomial.basisMonomials R).equiv_apply k b (Equiv.refl ℕ)).trans rfl
    rw [LinearEquiv.coe_coe, h1, hb, Polynomial.coe_basisMonomials]
    simp [← Polynomial.X_pow_eq_monomial]
  exact LinearMap.congr_fun he p

/-- If the powers of the class of a curve form a basis of the skein algebra, as they do for the
core of the annulus, and `2` is invertible, then the skeins of the diagrams with this one curve
and the integers `k ≥ 0` form a basis as well. -/
theorem exists_basis_skein_of_basis_pow (h2 : IsUnit (2 : R)) (w : ℕ → ThreadedDiagram F)
    (hn : ∀ k, (w k).n = 1) (C : Set F) (hc : ∀ k, (w k).curves.carrier = C)
    (hk : ∀ k i, (w k).colour i = k) (b : Module.Basis ℕ R (SkeinAlgebra o R A))
    (hb : ∀ k, b k = curveClass o R A C ^ k) :
    ∃ b' : Module.Basis ℕ R (SkeinAlgebra o R A), ∀ k, b' k = (w k).skein o R A := by
  obtain ⟨c, hc'⟩ := Polynomial.Chebyshev.exists_basis_C R h2
  refine ⟨c.map ((Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ)), fun k => ?_⟩
  rw [Module.Basis.map_apply, hc', skein_of_n_eq_one o R A (w k) (hn k) (Fin.cast (hn k).symm 0),
    hc, hk, basisMonomials_equiv_eq_aeval o R A b hb]

/-- If the powers of the class of a curve form a basis of the skein algebra, then over every
ring the unit, which is the skein of the empty diagram, together with the skeins of the diagrams
with this one curve and the integers `k ≥ 1` form a basis: `2` need not be invertible when the
integer `0` is left out. -/
theorem exists_basis_one_skein_of_basis_pow (w : ℕ → ThreadedDiagram F)
    (hn : ∀ k, (w k).n = 1) (C : Set F) (hc : ∀ k, (w k).curves.carrier = C)
    (hk : ∀ k i, (w k).colour i = k) (b : Module.Basis ℕ R (SkeinAlgebra o R A))
    (hb : ∀ k, b k = curveClass o R A C ^ k) :
    ∃ b' : Module.Basis ℕ R (SkeinAlgebra o R A),
      b' 0 = 1 ∧ ∀ k, 1 ≤ k → b' k = (w k).skein o R A := by
  obtain ⟨c, hc0, hc'⟩ := Polynomial.Chebyshev.exists_basis_one_C R
  refine ⟨c.map ((Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ)), ?_, fun k hk1 => ?_⟩
  · rw [Module.Basis.map_apply, hc0, basisMonomials_equiv_eq_aeval o R A b hb, map_one]
  · rw [Module.Basis.map_apply, hc' k hk1,
      skein_of_n_eq_one o R A (w k) (hn k) (Fin.cast (hn k).symm 0), hc, hk,
      basisMonomials_equiv_eq_aeval o R A b hb]

/-! ### A threaded curve is not the unit -/

/-- For `A ^ 4 = -1` over a nontrivial ring, the skein of a diagram with one curve and the
integer `1` is not the unit of the skein algebra: the coefficient of the empty link is `0` on
the class of the curve and `1` on the unit. -/
theorem skein_ne_one [Nontrivial R] (hA : (A : R) ^ 4 = -1) (w : ThreadedDiagram F)
    (hn : w.n = 1) (hk : ∀ i, w.colour i = 1) : w.skein o R A ≠ 1 := by
  have i : Fin w.n := Fin.cast hn.symm 0
  obtain ⟨K, hK⟩ := exists_framedLink_range w i
  rw [skein_of_colour_eq_one o R A w hn hk, ← range_eq_carrier w hn i, curveClass_eq_mk o R A hK]
  intro h
  have hne : (K : Set (F × ℝ)).Nonempty := by
    rw [hK]
    exact ⟨(w.curves i 0, 0), ⟨0, rfl⟩, by norm_num⟩
  have h1 := congrArg (SkeinModule.emptyIndicator (thickenedOrientation o) R A hA) h
  rw [SkeinAlgebra.one_def, SkeinModule.emptyIndicator_mk_empty,
    SkeinModule.emptyIndicator_mk_of_nonempty _ R A hA hne] at h1
  exact zero_ne_one h1

end Skein

end Skein.ThreadedDiagram
