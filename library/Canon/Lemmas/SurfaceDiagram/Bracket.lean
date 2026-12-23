/-
The Kauffman bracket state sum of link diagrams on a marked surface and the multicurve basis.
-/
import Canon.Lemmas.SurfaceDiagram.Commute
import Canon.Lemmas.SurfaceDiagram.Loops
import Canon.Lemmas.SurfaceDiagram.TripleRecursion

/-!
# The state sum of a link diagram and the multicurve basis

The Kauffman bracket of a link diagram on a marked surface `(F, B)` is computed by smoothing
all its crossings and removing the trivial loops: the result is a linear combination of isotopy
classes of multicurves.  This file shows that the result does not depend on the choices made,
and deduces that the isotopy classes of multicurves form a basis of the skein module of
`(F, B)` in its diagram form.

The independence of the choices is the abstract recursion of
`Skein.TripleRecursion.exists_stateSum`; its hypotheses are the properties of Kauffman triples
proved in the files on surgery, on commuting smoothings and on trivial loops.

The argument does not use what a trivial loop is.  It is carried out for the module
`Skein.LoopSkein T R A B` in which the loops removed are the components without crossings that
have a property `T` of subsets of the surface, invariant under isotopy; the skein module
`Skein.DiagramSkeinModule R A B` is the case in which `T` is being a contractible simple closed
curve, and the results for it are stated at the end.

## Main definitions

* `Skein.SurfaceDiagram.loopRelators T R A B`, `Skein.LoopSkein T R A B`, `Skein.LoopSkein.mk`:
  the skein relations with the loops singled out by `T`, the quotient module, the class of a
  diagram.

## Main results

* `Skein.SurfaceDiagram.tripleRecursion_axioms`: link diagrams satisfy the hypotheses of the
  recursion.
* `Skein.LoopSkein.mk_eq_of_isKauffmanTriple`, `Skein.LoopSkein.mk_eq_of_isLoopRemovalOf`: the two
  skein relations in the module.
* `Skein.exists_basis_loopSkein`: the classes of the multicurves, one for each isotopy class,
  form a basis of the module.
* `Skein.exists_basis_multicurveClass`: the multicurve basis of the skein module.
* `Skein.MulticurveClass.of_eq_of_iff`: multicurves have the same class exactly when they are
  isotopic.
* `Skein.DiagramSkeinModule.span_range_mk`, `Skein.DiagramSkeinModule.mk_ne_zero`,
  `Skein.DiagramSkeinModule.isotopic_of_mk_eq`, `Skein.DiagramSkeinModule.linearIndependent_mk`:
  the classes of the diagrams span the skein module, and those of the multicurves are non-zero,
  pairwise different and linearly independent.
-/

open scoped Manifold ContDiff Topology

namespace Skein

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Link diagrams with isotopy, Kauffman triples, removal of a trivial loop and the number of
crossings satisfy the hypotheses of the recursion along triples, whatever the property `T` that
singles out the trivial loops. -/
theorem SurfaceDiagram.tripleRecursion_axioms [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (T : Set F → Prop) :
    TripleRecursion.Axioms (IsotopicB (B := B)) IsKauffmanTriple (IsLoopRemovalOf T)
      (fun D => D.crossings.ncard) where
  n_triple h := by
    have := h.ncard_crossings
    constructor <;> omega
  exists_triple h := exists_isKauffmanTriple _ (Set.nonempty_of_ncard_ne_zero (by omega))
  n_iso h := h.ncard_crossings
  n_loop h := by rw [h.crossings_eq]
  triple_triple h h' := IsKauffmanTriple.exists_commute hB h h'
  triple_iso h hD := h.exists_of_isotopic hD
  triple_loop h hl := h.exists_of_isLoopRemovalOf hB hl

/-- A link diagram whose number of crossings is zero has no crossings. -/
theorem SurfaceDiagram.crossings_eq_empty_of_ncard [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B}
    (h : D.crossings.ncard = 0) : D.crossings = ∅ :=
  (Set.ncard_eq_zero D.finite_crossings).1 h

/-- The isotopy class of a link diagram. -/
def DiagramClass.mk [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : DiagramClass B :=
  Quot.mk IsotopicB D

/-! ### The skein module for a property that singles out the trivial loops -/

section LoopSkein

variable (T : Set F → Prop) (R : Type*) [CommRing R] (A : Rˣ)

/-- The generators of the submodule of skein relations when the trivial loops are the components
without crossings that have the property `T`: the elements `D - A D_A - A⁻¹ D_B` for Kauffman
triples, and the elements `D + (A² + A⁻²) D'` for a diagram `D` and a diagram `D'` obtained by
removing such a loop from it. -/
def SurfaceDiagram.loopRelators [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) : Set (DiagramClass B →₀ R) :=
  {x | ∃ D DA DB : SurfaceDiagram B, D.IsKauffmanTriple DA DB ∧
      x = Finsupp.single (Quot.mk IsotopicB D) 1 - (A : R) • Finsupp.single (Quot.mk IsotopicB DA) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk IsotopicB DB) 1} ∪
    {x | ∃ D D' : SurfaceDiagram B, IsLoopRemovalOf T D D' ∧
      x = Finsupp.single (Quot.mk IsotopicB D) 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quot.mk IsotopicB D') 1}

/-- The free module on the isotopy classes of link diagrams divided by the Kauffman relation and
by the removal, with the factor `-(A² + A⁻²)`, of the components without crossings that have the
property `T`. -/
abbrev LoopSkein [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) : Type _ :=
  (DiagramClass B →₀ R) ⧸ Submodule.span R (loopRelators T R A B)

/-- The class of a link diagram in the module `LoopSkein T R A B`. -/
noncomputable def LoopSkein.mk [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : LoopSkein T R A B :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk IsotopicB D) 1)

/-- The value of the Kauffman bracket on a link diagram without crossings: the class of the
diagram with its trivial loops removed, times `-(A² + A⁻²)` to the number of trivial loops.  On a
diagram with crossings the value is zero.  The classes of the multicurves are given by a
function `cls` with values in any type. -/
noncomputable def SurfaceDiagram.bracketBase [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*}
    (cls : ∀ D : SurfaceDiagram B, IsMulticurveOf T D → ι) (D : SurfaceDiagram B) : ι →₀ R :=
  open Classical in
  if h : D.crossings = ∅ then
    (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ (loops T D).ncard •
      Finsupp.single (cls (strip T D) (isMulticurveOf_strip T h)) 1
  else 0

/-- The value of the Kauffman bracket on a link diagram without crossings. -/
theorem SurfaceDiagram.bracketBase_of_crossings_eq_empty [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*}
    (cls : ∀ D : SurfaceDiagram B, IsMulticurveOf T D → ι) {D : SurfaceDiagram B}
    (h : D.crossings = ∅) :
    bracketBase T R A cls D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ (loops T D).ncard •
        Finsupp.single (cls (strip T D) (isMulticurveOf_strip T h)) 1 := by
  rw [bracketBase, dif_pos h]

/-- The generator of the free module on the isotopy classes of link diagrams given by a
diagram. -/
noncomputable def SurfaceDiagram.single [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) : DiagramClass B →₀ R :=
  Finsupp.single (DiagramClass.mk D) 1

/-- **The Kauffman relation** in the module: the class of a diagram is `A` times the class of
its first smoothing plus `A⁻¹` times the class of its second smoothing. -/
theorem LoopSkein.mk_eq_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F] {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    LoopSkein.mk T R A D =
      (A : R) • LoopSkein.mk T R A DA + ((A⁻¹ : Rˣ) : R) • LoopSkein.mk T R A DB := by
  have hmem : D.single R - (A : R) • DA.single R - ((A⁻¹ : Rˣ) : R) • DB.single R ∈
      Submodule.span R (loopRelators T R A B) :=
    Submodule.subset_span (Or.inl ⟨D, DA, DB, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- **The loop relation** in the module: a trivial loop may be removed from a diagram at the
cost of the factor `-(A² + A⁻²)`. -/
theorem LoopSkein.mk_eq_of_isLoopRemovalOf [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    (h : IsLoopRemovalOf T D D') :
    LoopSkein.mk T R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • LoopSkein.mk T R A D' := by
  have hmem : D.single R +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • D'.single R ∈
        Submodule.span R (loopRelators T R A B) :=
    Submodule.subset_span (Or.inr ⟨D, D', h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg,
    ← neg_smul] at h0
  exact h0

/-- The class of a crossing-free diagram is the class of the diagram without its trivial loops
times `-(A² + A⁻²)` to the number of trivial loops. -/
theorem LoopSkein.mk_eq_pow_smul_strip [IsManifold (𝓡∂ 2) ∞ F] (k : ℕ) :
    ∀ D : SurfaceDiagram B, D.crossings = ∅ → (loops T D).ncard = k →
      LoopSkein.mk T R A D =
        (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ k •
          LoopSkein.mk T R A (strip T D) := by
  induction k with
  | zero =>
    intro D _ hk
    rw [strip_eq_self T ((Set.ncard_eq_zero (finite_loops T D)).1 hk), pow_zero, one_smul]
  | succ k ih =>
    intro D hD hk
    obtain ⟨D', hl⟩ := exists_isLoopRemovalOf (T := T) (D := D)
      (Set.nonempty_of_ncard_ne_zero (by omega))
    have hk' : (loops T D').ncard = k := by
      have := hl.ncard_loops
      omega
    rw [LoopSkein.mk_eq_of_isLoopRemovalOf T R A hl,
      ih D' (by rw [hl.crossings_eq, hD]) hk', hl.strip_eq, smul_smul, pow_succ']

/-- Isotopic link diagrams have the same class in the module. -/
theorem LoopSkein.mk_eq_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  unfold LoopSkein.mk
  rw [Quot.sound h]

/-- The classes of the link diagrams span the module. -/
theorem LoopSkein.span_range_mk [IsManifold (𝓡∂ 2) ∞ F] :
    Submodule.span R (Set.range (LoopSkein.mk T R A (B := B))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.span R (loopRelators T R A B)) x
  induction y using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single c r =>
    induction c using Quot.ind with
    | _ D =>
    have h : r • LoopSkein.mk T R A D =
        Submodule.Quotient.mk (Finsupp.single (DiagramClass.mk D) r) := by
      show r • (Submodule.Quotient.mk (D.single R) : LoopSkein T R A B) = _
      rw [← Submodule.Quotient.mk_smul]
      unfold SurfaceDiagram.single
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h' := Submodule.smul_mem (Submodule.span R (Set.range (LoopSkein.mk T R A
      (B := B)))) r (Submodule.subset_span ⟨D, rfl⟩)
    rw [h] at h'
    exact h'

variable {T}

/-- **The multicurve basis for a property `T` that singles out the trivial loops.**  Let `T` be
invariant under isotopy, and let `cls` be a function on the multicurves, the diagrams without
crossings and without components with the property `T`, that takes the same value on two
multicurves exactly when they are isotopic, and takes every value: its values are the isotopy
classes of multicurves.  Then these classes form a basis of the module `LoopSkein T R A B`, the
basis vector of a class being the class of any multicurve in it.  The coordinates of the class of
a diagram are given by the state sum: smooth all crossings, remove the trivial loops. -/
theorem exists_basis_loopSkein [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : IsotopyInvariant T) {ι : Type*}
    (cls : ∀ D : SurfaceDiagram B, IsMulticurveOf T D → ι)
    (hcls : ∀ (D D' : SurfaceDiagram B) (hD : IsMulticurveOf T D) (hD' : IsMulticurveOf T D'),
      cls D hD = cls D' hD' ↔ D.IsotopicB D')
    (hsurj : ∀ c : ι, ∃ (D : SurfaceDiagram B) (hD : IsMulticurveOf T D), cls D hD = c) :
    ∃ b : Module.Basis ι R (LoopSkein T R A B),
      ∀ (D : SurfaceDiagram B) (hD : IsMulticurveOf T D),
        b (cls D hD) = LoopSkein.mk T R A D := by
  classical
  set δ : R := -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) with hδ
  have cls_congr : ∀ {D D' : SurfaceDiagram B} (_ : D = D') (hD : IsMulticurveOf T D)
      (hD' : IsMulticurveOf T D'), cls D hD = cls D' hD' := by
    rintro D _ rfl hD hD'
    rfl
  have ax := SurfaceDiagram.tripleRecursion_axioms (B := B) hB T
  obtain ⟨Z, hZ0, hZT, hZi, hZL⟩ := TripleRecursion.exists_stateSum ax (A : R)
    ((A⁻¹ : Rˣ) : R) δ (bracketBase T R A cls)
    (fun D D' hn hi => by
      have hD := crossings_eq_empty_of_ncard hn
      have hD' := crossings_eq_empty_of_ncard ((hi.ncard_crossings).symm.trans hn)
      rw [bracketBase_of_crossings_eq_empty T R A cls hD,
        bracketBase_of_crossings_eq_empty T R A cls hD', hi.ncard_loops hT,
        (hcls _ _ (isMulticurveOf_strip T hD) (isMulticurveOf_strip T hD')).2 (hi.strip hT)])
    (fun D D' hn hl => by
      have hD := crossings_eq_empty_of_ncard hn
      have hD' : D'.crossings = ∅ := by rw [hl.crossings_eq, hD]
      rw [bracketBase_of_crossings_eq_empty T R A cls hD,
        bracketBase_of_crossings_eq_empty T R A cls hD', hl.ncard_loops,
        cls_congr hl.strip_eq (isMulticurveOf_strip T hD) (isMulticurveOf_strip T hD'),
        smul_smul, pow_succ'])
  -- the state sum as a linear map on the skein module
  let Zq : DiagramClass B → (ι →₀ R) := Quot.lift Z fun D D' h => hZi D D' h
  let Zlin : (DiagramClass B →₀ R) →ₗ[R] (ι →₀ R) := Finsupp.linearCombination R Zq
  have hZlin : ∀ D : SurfaceDiagram B, Zlin (D.single R) = Z D := by
    intro D
    change Finsupp.linearCombination R Zq (Finsupp.single (DiagramClass.mk D) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hker : Submodule.span R (loopRelators T R A B) ≤ LinearMap.ker Zlin := by
    rw [Submodule.span_le]
    rintro x (⟨D, DA, DB, hT, rfl⟩ | ⟨D, D', hl, rfl⟩)
    · change Zlin (D.single R - (A : R) • DA.single R - ((A⁻¹ : Rˣ) : R) • DB.single R) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hZlin, hZlin, hZlin, hZT D DA DB hT]
      abel
    · change Zlin (D.single R +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • D'.single R) = 0
      rw [map_add, map_smul, hZlin, hZlin, hZL D D' hl, hδ, neg_smul, neg_add_cancel]
  let Zbar : LoopSkein T R A B →ₗ[R] (ι →₀ R) :=
    Submodule.liftQ (Submodule.span R (loopRelators T R A B)) Zlin hker
  have hZbar : ∀ D : SurfaceDiagram B, Zbar (LoopSkein.mk T R A D) = Z D := by
    intro D
    exact (Submodule.liftQ_apply _ _ _).trans (hZlin D)
  -- the classes of the multicurves as a linear map from the free module
  let ιq : ι → LoopSkein T R A B := fun c => LoopSkein.mk T R A (Classical.choose (hsurj c))
  let φ : (ι →₀ R) →ₗ[R] LoopSkein T R A B := Finsupp.linearCombination R ιq
  have hφ : ∀ (D : SurfaceDiagram B) (hD : IsMulticurveOf T D),
      φ (Finsupp.single (cls D hD) 1) = LoopSkein.mk T R A D := by
    intro D hD
    change Finsupp.linearCombination R ιq (Finsupp.single (cls D hD) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    obtain ⟨hD₀, hc⟩ := Classical.choose_spec (hsurj (cls D hD))
    exact LoopSkein.mk_eq_of_isotopic T R A ((hcls _ _ hD₀ hD).1 hc)
  have h1 : Zbar ∘ₗ φ = LinearMap.id := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    obtain ⟨D, hD, rfl⟩ := hsurj c
    change Zbar (φ (Finsupp.single (cls D hD) 1)) = Finsupp.single (cls D hD) 1
    have hD' := (isMulticurveOf_iff T).1 hD
    have hn : (loops T D).ncard = 0 := by rw [hD'.2, Set.ncard_empty]
    rw [hφ, hZbar, hZ0 D (by rw [hD'.1, Set.ncard_empty]),
      bracketBase_of_crossings_eq_empty T R A cls hD'.1, hn, pow_zero, one_smul,
      cls_congr (strip_eq_self T hD'.2) _ hD]
  have key : ∀ k : ℕ, ∀ D : SurfaceDiagram B, D.crossings.ncard = k →
      φ (Z D) = LoopSkein.mk T R A D := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro D hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hD := crossings_eq_empty_of_ncard (hk.trans h0)
      rw [hZ0 D (hk.trans h0), bracketBase_of_crossings_eq_empty T R A cls hD, map_smul, hφ,
        ← LoopSkein.mk_eq_pow_smul_strip T R A _ D hD rfl]
    · obtain ⟨DA, DB, hT⟩ := exists_isKauffmanTriple D
        (Set.nonempty_of_ncard_ne_zero (by omega))
      have hn := hT.ncard_crossings
      rw [hZT D DA DB hT, map_add, map_smul, map_smul, ih _ (by omega) DA rfl,
        ih _ (by omega) DB rfl, ← LoopSkein.mk_eq_of_isKauffmanTriple T R A hT]
  have h2 : φ ∘ₗ Zbar = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)
    induction c using Quot.ind with
    | _ D =>
    change φ (Zbar (LoopSkein.mk T R A D)) = LoopSkein.mk T R A D
    rw [hZbar, key _ D rfl]
  refine ⟨Module.Basis.ofRepr (LinearEquiv.ofLinearMap Zbar φ h1 h2), fun D hD => ?_⟩
  rw [← hφ D hD]
  rfl

end LoopSkein

/-! ### Isotopy classes of multicurves -/

/-- The isotopy class of a multicurve: the set of the multicurves isotopic to it. -/
def MulticurveClass.of [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) (hD : D.IsMulticurve) : MulticurveClass B :=
  ⟨{D' | D'.IsMulticurve ∧ D.IsotopicB D'}, D, hD, rfl⟩

/-- The members of the class of a multicurve are the multicurves isotopic to it. -/
theorem MulticurveClass.mem_of_iff [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve) :
    D' ∈ MulticurveClass.of D hD ↔ D'.IsMulticurve ∧ D.IsotopicB D' :=
  Iff.rfl

/-- Isotopy classes of multicurves with the same members are equal. -/
theorem MulticurveClass.ext [IsManifold (𝓡∂ 2) ∞ F]
    {c c' : MulticurveClass B} (h : ∀ D, D ∈ c ↔ D ∈ c') : c = c' := by
  obtain ⟨s, hs⟩ := c
  obtain ⟨s', hs'⟩ := c'
  have hss : s = s' := Set.ext h
  subst hss
  rfl

/-- Isotopic multicurves have equal classes. -/
theorem MulticurveClass.of_eq_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D')
    (hD : D.IsMulticurve) (hD' : D'.IsMulticurve) :
    MulticurveClass.of D hD = MulticurveClass.of D' hD' :=
  MulticurveClass.ext fun _ =>
    ⟨fun h' => ⟨h'.1, h.symm.trans h'.2⟩, fun h' => ⟨h'.1, h.trans h'.2⟩⟩

/-- Two multicurves have the same isotopy class exactly when they are isotopic. -/
theorem MulticurveClass.of_eq_of_iff [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve)
    (hD' : D'.IsMulticurve) :
    MulticurveClass.of D hD = MulticurveClass.of D' hD' ↔ D.IsotopicB D' := by
  refine ⟨fun h => ?_, fun h => MulticurveClass.of_eq_of_isotopic h hD hD'⟩
  have h' : D' ∈ MulticurveClass.of D' hD' := ⟨hD', IsotopicB.refl D'⟩
  rw [← h] at h'
  exact h'.2

/-- Every isotopy class of multicurves is the class of a multicurve. -/
theorem MulticurveClass.exists_of_eq [IsManifold (𝓡∂ 2) ∞ F] (c : MulticurveClass B) :
    ∃ (D : SurfaceDiagram B) (hD : D.IsMulticurve), MulticurveClass.of D hD = c := by
  obtain ⟨D, hD, hc⟩ := c.exists_eq
  exact ⟨D, hD, MulticurveClass.ext fun D' => by
    change D' ∈ {D' | D'.IsMulticurve ∧ D.IsotopicB D'} ↔ D' ∈ c.carrier
    rw [hc]⟩

/-- An isotopy class of multicurves is the class of each of its members. -/
theorem MulticurveClass.exists_of_eq_of_mem [IsManifold (𝓡∂ 2) ∞ F]
    {c : MulticurveClass B} {D : SurfaceDiagram B}
    (h : D ∈ c) : ∃ hD : D.IsMulticurve, MulticurveClass.of D hD = c := by
  obtain ⟨D₀, hD₀, rfl⟩ := MulticurveClass.exists_of_eq c
  exact ⟨h.1, (MulticurveClass.of_eq_of_isotopic h.2 hD₀ h.1).symm⟩

/-! ### The skein module: trivial loops are contractible simple closed curves -/

section Module

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The Kauffman relation** in the skein module: the class of a diagram is `A` times the class
of its first smoothing plus `A⁻¹` times the class of its second smoothing. -/
theorem DiagramSkeinModule.mk_eq_of_isKauffmanTriple [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) :
    DiagramSkeinModule.mk R A D =
      (A : R) • DiagramSkeinModule.mk R A DA + ((A⁻¹ : Rˣ) : R) • DiagramSkeinModule.mk R A DB :=
  LoopSkein.mk_eq_of_isKauffmanTriple Surface.IsContractibleCurve R A h

/-- **The loop relation** in the skein module: a trivial loop may be removed from a diagram at
the cost of the factor `-(A² + A⁻²)`. -/
theorem DiagramSkeinModule.mk_eq_of_isLoopRemoval [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    (h : D.IsLoopRemoval D') :
    DiagramSkeinModule.mk R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        DiagramSkeinModule.mk R A D' :=
  LoopSkein.mk_eq_of_isLoopRemovalOf Surface.IsContractibleCurve R A h

/-- The class of a crossing-free diagram is the class of the diagram without its trivial loops
times `-(A² + A⁻²)` to the number of trivial loops. -/
theorem DiagramSkeinModule.mk_eq_pow_smul_strip [IsManifold (𝓡∂ 2) ∞ F]
    (k : ℕ) (D : SurfaceDiagram B)
    (hD : D.crossings = ∅) (hk : (loops Surface.IsContractibleCurve D).ncard = k) :
    DiagramSkeinModule.mk R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ k •
        DiagramSkeinModule.mk R A (strip Surface.IsContractibleCurve D) :=
  LoopSkein.mk_eq_pow_smul_strip Surface.IsContractibleCurve R A k D hD hk

/-- Isotopic link diagrams have the same class in the skein module. -/
theorem DiagramSkeinModule.mk_eq_of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') :
    DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A D' :=
  LoopSkein.mk_eq_of_isotopic Surface.IsContractibleCurve R A h

/-- **The multicurve basis of the skein module of a marked surface**: the isotopy classes of
multicurves form a basis of the skein module in its diagram form, the basis vector of a class
being the class of any multicurve in it. -/
theorem exists_basis_multicurveClass [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F) :
    ∃ b : Module.Basis (MulticurveClass B) R (DiagramSkeinModule R A B),
      ∀ (D : SurfaceDiagram B) (hD : D.IsMulticurve),
        b (MulticurveClass.of D hD) = DiagramSkeinModule.mk R A D :=
  exists_basis_loopSkein R A hB isotopyInvariant_isContractibleCurve
    (fun D hD => MulticurveClass.of D hD) (fun _ _ hD hD' => MulticurveClass.of_eq_of_iff hD hD')
    MulticurveClass.exists_of_eq

end Module

/-! ### Classes of multicurves -/

/-- A multicurve is a link diagram without crossings and without trivial loops. -/
theorem SurfaceDiagram.isMulticurve_iff [IsManifold (𝓡∂ 2) ∞ F] {D : SurfaceDiagram B} :
    D.IsMulticurve ↔ D.crossings = ∅ ∧ loops Surface.IsContractibleCurve D = ∅ :=
  isMulticurveOf_iff Surface.IsContractibleCurve

/-- A link diagram without curves is a multicurve. -/
theorem SurfaceDiagram.isMulticurve_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F]
    {D : SurfaceDiagram B}
    (h : D.carrier = ∅) : D.IsMulticurve :=
  ⟨Set.eq_empty_of_subset_empty (h ▸ D.crossings_subset),
    fun p hp => absurd hp (h ▸ Set.notMem_empty p)⟩

/-- A link diagram isotopic to a multicurve is a multicurve. -/
theorem SurfaceDiagram.IsMulticurve.of_isotopic [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve)
    (h : D.IsotopicB D') : D'.IsMulticurve := by
  rw [isMulticurve_iff] at hD ⊢
  have h1 := h.ncard_crossings
  have h2 := h.ncard_loops (isotopyInvariant_isContractibleCurve (F := F))
  rw [hD.1, Set.ncard_empty] at h1
  rw [hD.2, Set.ncard_empty] at h2
  exact ⟨(Set.ncard_eq_zero D'.finite_crossings).1 h1.symm,
    (Set.ncard_eq_zero (finite_loops _ D')).1 h2.symm⟩

/-- A link diagram over which there is a Kauffman triple has a crossing. -/
theorem SurfaceDiagram.IsKauffmanTriple.crossings_nonempty [IsManifold (𝓡∂ 2) ∞ F]
    {D DA DB : SurfaceDiagram B}
    (h : D.IsKauffmanTriple DA DB) : D.crossings.Nonempty := by
  have h1 := h.ncard_crossings.1
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- A link diagram from which a trivial loop can be removed is not a multicurve. -/
theorem SurfaceDiagram.IsLoopRemoval.not_isMulticurve [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B}
    (h : D.IsLoopRemoval D') : ¬ D.IsMulticurve := by
  obtain ⟨p, hp, hC, -⟩ := h
  exact fun hD => hD.2 p hp hC

section Module

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The classes of the link diagrams span the skein module. -/
theorem DiagramSkeinModule.span_range_mk [IsManifold (𝓡∂ 2) ∞ F] :
    Submodule.span R (Set.range (DiagramSkeinModule.mk R A (B := B))) = ⊤ :=
  LoopSkein.span_range_mk Surface.IsContractibleCurve R A

variable [T2Space F]

/-- Over a nontrivial ring the class of a multicurve in the skein module is not zero. -/
theorem DiagramSkeinModule.mk_ne_zero [IsManifold (𝓡∂ 2) ∞ F]
    [Nontrivial R] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D : SurfaceDiagram B} (hD : D.IsMulticurve) : DiagramSkeinModule.mk R A D ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A hB
  rw [← hb D hD]
  exact b.ne_zero _

/-- Over a nontrivial ring multicurves with the same class in the skein module are isotopic. -/
theorem DiagramSkeinModule.isotopic_of_mk_eq [IsManifold (𝓡∂ 2) ∞ F]
    [Nontrivial R] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D' : SurfaceDiagram B} (hD : D.IsMulticurve) (hD' : D'.IsMulticurve)
    (h : DiagramSkeinModule.mk R A D = DiagramSkeinModule.mk R A D') : D.IsotopicB D' := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A hB
  rw [← hb D hD, ← hb D' hD'] at h
  exact (MulticurveClass.of_eq_of_iff hD hD').1 (b.injective h)

/-- The classes in the skein module of multicurves, one chosen in each isotopy class, are
linearly independent. -/
theorem DiagramSkeinModule.linearIndependent_mk [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    (s : MulticurveClass B → SurfaceDiagram B) (hs : ∀ c, s c ∈ c) :
    LinearIndependent R fun c => DiagramSkeinModule.mk R A (s c) := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass R A hB
  have h : (fun c => DiagramSkeinModule.mk R A (s c)) = b := by
    funext c
    obtain ⟨hD, hc⟩ := MulticurveClass.exists_of_eq_of_mem (hs c)
    rw [← hb (s c) hD, hc]
  rw [h]
  exact b.linearIndependent

end Module

end Skein
