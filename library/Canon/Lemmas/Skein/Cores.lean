/-
Core curves of a framed link: existence, and independence of the band parametrisation.
-/
import Canon.Skein.Cores
import Canon.Skein.Framing
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core curves of a framed link

The relation `Skein.FramedLink.HasCores L c` chooses a band parametrisation of the framed link
`L`.  This file shows that the choice does not matter: every framed link has core curves; their
number is the number of components of the link; two families of core curves of one link agree up
to order, free homotopy and reversal of each curve, and the same holds for the core curves of
two isotopic links.  Consequently, for a function on the fundamental group that is constant on
conjugacy classes and invariant under inversion, such as the trace of a representation in `SL₂`,
the product of its values on elements represented by the core curves depends only on the isotopy
class of the link.

## Main results

* `Skein.FramedLink.exists_hasCores`: every framed link has core curves.
* `Skein.FramedLink.HasCores.numComponents_eq`: their number is the number of components.
* `Skein.FramedLink.HasCores.reindex`, `Skein.FramedLink.HasCores.reverse`: every order and every
  choice of directions of the core curves occurs.
* `Skein.FramedLink.HasCores.exists_equiv_homotopic`: uniqueness up to order, homotopy, reversal.
* `Skein.IsBandFamily.coreLoop_homotopic_of_family`: the core loops move by a homotopy along a
  one-parameter family of band families.
* `Skein.FramedLink.HasCores.exists_equiv_homotopic_of_isotopic`: the core curves of isotopic
  framed links correspond up to order, homotopy and reversal.
* `Skein.FramedLink.HasCores.prod_eq_of_isotopic`, `Skein.FramedLink.HasCores.prod_eq`: products
  of class functions invariant under inversion depend only on the isotopy class of the link.
* `Skein.FramedLink.exists_linkClass_prod`: such a product is a function on isotopy classes.
-/

open Set
open scoped Manifold ContDiff

/-- Reversing a closed curve twice gives the curve back. -/
theorem Circle.comp_invMap_comp_invMap {X : Type*} [TopologicalSpace X] (a : C(Circle, X)) :
    (a.comp Circle.invMap).comp Circle.invMap = a := by
  ext z
  simp

/-- Homotopy of closed curves up to reversal is symmetric. -/
theorem Circle.homotopic_or_inv_symm {X : Type*} [TopologicalSpace X] {a b : C(Circle, X)}
    (h : a.Homotopic b ∨ a.Homotopic (b.comp Circle.invMap)) :
    b.Homotopic a ∨ b.Homotopic (a.comp Circle.invMap) := by
  rcases h with h | h
  · exact Or.inl h.symm
  · refine Or.inr ?_
    have := (h.comp (ContinuousMap.Homotopic.refl Circle.invMap)).symm
    rwa [Circle.comp_invMap_comp_invMap] at this

/-- Homotopy of closed curves up to reversal is transitive. -/
theorem Circle.homotopic_or_inv_trans {X : Type*} [TopologicalSpace X] {a b c : C(Circle, X)}
    (h₁ : a.Homotopic b ∨ a.Homotopic (b.comp Circle.invMap))
    (h₂ : b.Homotopic c ∨ b.Homotopic (c.comp Circle.invMap)) :
    a.Homotopic c ∨ a.Homotopic (c.comp Circle.invMap) := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · exact Or.inr (h₁.trans (h₂.comp (ContinuousMap.Homotopic.refl Circle.invMap)))
  · refine Or.inl (h₁.trans ?_)
    have := h₂.comp (ContinuousMap.Homotopic.refl Circle.invMap)
    rwa [Circle.comp_invMap_comp_invMap] at this

namespace Skein

/-- The map of the strip `[0, 1] × ℝ` onto the cylinder `[0, 1] × Circle` that wraps the second
coordinate around the circle once per unit length: `(u, s) ↦ (u, exp (2πis))`. -/
noncomputable def stripToCylinder : C(unitInterval × ℝ, unitInterval × Circle) :=
  ⟨fun p => (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩

/-- The wrapping map of the strip onto the cylinder is a quotient map. -/
theorem isQuotientMap_stripToCylinder : Topology.IsQuotientMap stripToCylinder := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : IsOpenQuotientMap (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) hpi).isOpenQuotientMap
  exact (IsOpenQuotientMap.id.prodMap h1).isQuotientMap

/-- Along a continuous one-parameter family of band families, the core loops of the bands at the
two ends of the parameter interval `[0, 1]` are homotopic: the centre lines of the bands at the
intermediate parameters form the homotopy. -/
theorem IsBandFamily.coreLoop_homotopic_of_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) (i : Fin n) :
    ((hb 0 (by simp)).coreLoop i).Homotopic ((hb 1 (by simp)).coreLoop i) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let g : C(unitInterval × ℝ, M) :=
    ⟨fun p => F p.1 i (p.2, 0),
      (hF i).comp (f := fun p : unitInterval × ℝ => ((p.1 : ℝ), p.2, (0 : ℝ))) (by fun_prop)⟩
  have hg : Function.FactorsThrough g stripToCylinder := by
    intro p q hpq
    simp only [stripToCylinder, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp] at hpq
    obtain ⟨h1, m, hm⟩ := hpq
    have h2 : p.2 = q.2 + m := by
      have : 2 * Real.pi * p.2 = 2 * Real.pi * (q.2 + m) := by linarith
      exact mul_left_cancel₀ hpi this
    change F p.1 i (p.2, 0) = F q.1 i (q.2, 0)
    rw [h1, h2]
    exact (hb q.1 q.1.2).apply_add_int i q.2 0 m
  let G : C(unitInterval × Circle, M) := isQuotientMap_stripToCylinder.lift g hg
  have hG : ∀ (u : unitInterval) (s : ℝ), G (u, Circle.exp (2 * Real.pi * s)) = F u i (s, 0) :=
    fun u s => congrArg (fun f : C(unitInterval × ℝ, M) => f (u, s))
      (isQuotientMap_stripToCylinder.lift_comp g hg)
  refine ⟨⟨G, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp]
    exact hG 0 s
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp]
    exact hG 1 s

namespace FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : FramedLink I M} {n n' : ℕ} {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)}

/-- The core loops of a band family sweeping out a framed link are core curves of the link. -/
theorem hasCores_coreLoop {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hL : (L : Set M) = bandSet b) : L.HasCores fun i => hb.coreLoop i :=
  ⟨b, hb, hL, fun i s => hb.coreLoop_exp i s⟩

/-- Core curves of a framed link are the core loops of a band family sweeping it out. -/
theorem HasCores.exists_eq_coreLoop (h : L.HasCores c) :
    ∃ (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      (L : Set M) = bandSet b ∧ ∀ i, c i = hb.coreLoop i := by
  obtain ⟨b, hb, hL, hc⟩ := h
  exact ⟨b, hb, hL, fun i => hb.eq_coreLoop i (hc i)⟩

/-- Every framed link has core curves. -/
theorem exists_hasCores (L : FramedLink I M) :
    ∃ (n : ℕ) (c : Fin n → C(Circle, M)), L.HasCores c := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨n, fun i => hb.coreLoop i, hasCores_coreLoop hb hL⟩

/-- The empty link has the empty family of core curves. -/
theorem hasCores_empty [IsManifold I ∞ M] [T2Space M] (c : Fin 0 → C(Circle, M)) :
    (∅ : FramedLink I M).HasCores c :=
    by
  refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, ?_, fun i => i.elim0⟩
  ext x
  simp only [coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
  rintro ⟨i, -⟩
  exact i.elim0

/-- In a Hausdorff manifold, a framed link has as many core curves as components. -/
theorem HasCores.numComponents_eq [T2Space M] (h : L.HasCores c) : L.numComponentsB = n := by
  obtain ⟨b, hb, hL, -⟩ := h
  exact FramedLink.numComponents_eq hb hL

/-- In a Hausdorff manifold, two families of core curves of one framed link have the same
length. -/
theorem HasCores.eq_of_hasCores [T2Space M] (h : L.HasCores c) (h' : L.HasCores c') : n = n' := by
  rw [← h.numComponents_eq, ← h'.numComponents_eq]

/-- A link with a core curve is not empty. -/
theorem HasCores.nonempty (h : L.HasCores c) (i : Fin n) : (L : Set M).Nonempty := by
  obtain ⟨b, hb, hL, -⟩ := h
  rw [hL]
  exact ⟨b i (0, 0), i, 0, 0, by simp, rfl⟩

/-- The empty link has no core curve. -/
theorem not_hasCores_empty_succ [IsManifold I ∞ M] [T2Space M]
    (c : Fin (n + 1) → C(Circle, M)) :
    ¬ (∅ : FramedLink I M).HasCores c := fun h => by
  simpa using h.nonempty 0

/-- Each core curve of a framed link is an injective map of the circle: a simple closed curve. -/
theorem HasCores.injective (h : L.HasCores c) (i : Fin n) : Function.Injective (c i) := by
  obtain ⟨b, hb, -, hc⟩ := h.exists_eq_coreLoop
  rw [hc i]
  exact hb.coreLoop_injective i

/-- The core curves of a framed link lie in the link. -/
theorem HasCores.range_subset (h : L.HasCores c) (i : Fin n) : Set.range (c i) ⊆ (L : Set M) := by
  obtain ⟨b, hb, hL, hc⟩ := h.exists_eq_coreLoop
  rw [hc i, hL, bandSet_eq_iUnion]
  exact (hb.range_coreLoop_subset i).trans (subset_iUnion (band b) i)

/-- Distinct core curves of a framed link are disjoint. -/
theorem HasCores.disjoint_range (h : L.HasCores c) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (c i)) (Set.range (c j)) := by
  obtain ⟨b, hb, -, hc⟩ := h.exists_eq_coreLoop
  rw [hc i, hc j]
  exact (hb.pairwise_disjoint_band hij).mono (hb.range_coreLoop_subset i)
    (hb.range_coreLoop_subset j)

/-- A framed link is a framing of the union of its core curves. -/
theorem HasCores.isFramingOf [IsManifold I ∞ M] [T2Space M] (h : L.HasCores c) :
    L.IsFramingOf (⋃ i, Set.range (c i)) := by
  obtain ⟨b, hb, hL, hc⟩ := h
  refine ⟨inferInstance, inferInstance, n, b, hb, hL, ?_⟩
  ext x
  simp only [mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨i, z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨i, s, (hc i s).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨i, Circle.exp (2 * Real.pi * s), hc i s⟩

/-- The core curves of a framed link may be listed in any order. -/
theorem HasCores.reindex (h : L.HasCores c) (σ : Fin n' ≃ Fin n) :
    L.HasCores fun j => c (σ j) := by
  obtain ⟨b, hb, hL, hc⟩ := h
  exact ⟨fun j => b (σ j), hb.reindex σ.injective, by rw [bandSet_reindex]; exact hL,
    fun j s => hc (σ j) s⟩

/-- Each core curve of a framed link may be run in either direction: reversing the core curves
with indices in any set `S` gives core curves of the same link. -/
theorem HasCores.reverse (h : L.HasCores c) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    L.HasCores fun i => if i ∈ S then (c i).comp Circle.invMap else c i := by
  obtain ⟨b, hb, hL, hc⟩ := h
  let ε : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    by_cases hi : i ∈ S <;> simp [ε, hi]
  refine ⟨_, hb.mulSign hε, by rw [bandSet_mulSign b hε]; exact hL, fun i s => ?_⟩
  by_cases hi : i ∈ S
  · simp only [hi, if_true, ContinuousMap.comp_apply, Circle.invMap_apply, ε]
    rw [← Circle.exp_neg, ← hc i (-1 * s)]
    congr 2
    ring
  · simp [hi, ε, hc i s]

/-- **Core curves are determined by the link.**  In a Hausdorff manifold, two families of core
curves of one framed link correspond under a bijection of the indices so that corresponding
curves are homotopic as maps of the circle, possibly after reversing one of them. -/
theorem HasCores.exists_equiv_homotopic [T2Space M] (h : L.HasCores c) (h' : L.HasCores c') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (e i)) ∨
      (c i).Homotopic ((c' (e i)).comp Circle.invMap) := by
  obtain ⟨b, hb, hL, hc⟩ := h.exists_eq_coreLoop
  obtain ⟨b', hb', hL', hc'⟩ := h'.exists_eq_coreLoop
  obtain ⟨e, he⟩ := hb.exists_equiv_coreLoop_homotopic hb' (hL.symm.trans hL')
  refine ⟨e, fun i => ?_⟩
  rw [hc i, hc' (e i)]
  exact he i

/-- **Core curves are invariants of isotopy.**  In a Hausdorff manifold, the core curves of two
isotopic framed links correspond under a bijection of the indices so that corresponding curves
are homotopic as maps of the circle, possibly after reversing one of them. -/
theorem HasCores.exists_equiv_homotopic_of_isotopic [T2Space M] {L L' : FramedLink I M}
    (hLL' : L.IsotopicB L') (h : L.HasCores c) (h' : L'.HasCores c') :
    ∃ e : Fin n ≃ Fin n', ∀ i, (c i).Homotopic (c' (e i)) ∨
      (c i).Homotopic ((c' (e i)).comp Circle.invMap) := by
  induction hLL' generalizing n n' with
  | rel L L' hb =>
    obtain ⟨m, F, hF, hFb, hL, hL'⟩ := hb
    have h0 := hasCores_coreLoop (hFb 0 (by simp)) hL
    have h1 := hasCores_coreLoop (hFb 1 (by simp)) hL'
    obtain ⟨e, he⟩ := h.exists_equiv_homotopic h0
    obtain ⟨e', he'⟩ := h1.exists_equiv_homotopic h'
    refine ⟨e.trans e', fun i => ?_⟩
    have hmid := IsBandFamily.coreLoop_homotopic_of_family (fun i => (hF i).continuous) hFb (e i)
    exact Circle.homotopic_or_inv_trans (Circle.homotopic_or_inv_trans (he i) (Or.inl hmid))
      (he' (e i))
  | refl L => exact h.exists_equiv_homotopic h'
  | symm L L' _ ih =>
    obtain ⟨e, he⟩ := ih h' h
    refine ⟨e.symm, fun i => ?_⟩
    have := Circle.homotopic_or_inv_symm (he (e.symm i))
    rwa [Equiv.apply_symm_apply] at this
  | trans L L' L'' _ _ ih₁ ih₂ =>
    obtain ⟨m, d, hd⟩ := exists_hasCores L'
    obtain ⟨e, he⟩ := ih₁ h hd
    obtain ⟨e', he'⟩ := ih₂ hd h'
    exact ⟨e.trans e', fun i => Circle.homotopic_or_inv_trans (he i) (he' (e i))⟩

/-- **The trace formula is an invariant of isotopy.**  Let `f` be a function on the fundamental
group of a Hausdorff manifold, with values in a commutative monoid, that is constant on conjugacy
classes and takes the same value on an element and its inverse.  For two isotopic framed links,
the products of the values of `f` on elements represented by their core curves are equal, and
the numbers of factors are equal. -/
theorem HasCores.prod_eq_of_isotopic [T2Space M] {L L' : FramedLink I M} (hLL' : L.IsotopicB L')
    {x : M} {R : Type*} [CommMonoid R]
    (f : FundamentalGroup M x → R) (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) (h : L.HasCores c) (h' : L'.HasCores c')
    {γ : Fin n → FundamentalGroup M x} {γ' : Fin n' → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (hγ' : ∀ i, FundamentalGroup.RepresentsLoop (γ' i) (c' i)) :
    n = n' ∧ ∏ i, f (γ i) = ∏ i, f (γ' i) := by
  obtain ⟨e, he⟩ := h.exists_equiv_homotopic_of_isotopic hLL' h'
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  refine ⟨rfl, ?_⟩
  have hf : ∀ {g g' : FundamentalGroup M x}, IsConj g g' → f g = f g' := fun hc => by
    obtain ⟨a, ha⟩ := isConj_iff.1 hc
    rw [← ha, hconj]
  rw [← Equiv.prod_comp e fun j => f (γ' j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases he i with hi | hi
  · exact hf (((hγ i).of_homotopic hi).isConj (hγ' (e i)))
  · have h1 : FundamentalGroup.RepresentsLoop (γ i)⁻¹ (c' (e i)) :=
      ((hγ i).of_homotopic hi).inv fun z => by simp
    rw [← hinv (γ i)]
    exact hf (h1.isConj (hγ' (e i)))

/-- **The trace formula does not depend on choices.**  Let `f` be a function on the fundamental
group of a Hausdorff manifold, with values in a commutative monoid, that is constant on conjugacy
classes and takes the same value on an element and its inverse.  For a framed link, the product
of the values of `f` on elements represented by its core curves does not depend on the family of
core curves nor on the representing elements; nor does the number of factors. -/
theorem HasCores.prod_eq [T2Space M] {x : M} {R : Type*} [CommMonoid R]
    (f : FundamentalGroup M x → R) (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) (h : L.HasCores c) (h' : L.HasCores c')
    {γ : Fin n → FundamentalGroup M x} {γ' : Fin n' → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (hγ' : ∀ i, FundamentalGroup.RepresentsLoop (γ' i) (c' i)) :
    n = n' ∧ ∏ i, f (γ i) = ∏ i, f (γ' i) :=
  h.prod_eq_of_isotopic (Relation.EqvGen.refl L) f hconj hinv h' hγ hγ'

/-- **The trace formula defines a function on isotopy classes.**  Let `f` be a function on the
fundamental group of a path-connected Hausdorff manifold, with values in a commutative monoid,
that is constant on conjugacy classes and invariant under inversion.  There is a function on the
set of isotopy classes of framed links whose value on the class of a link is the product of the
values of `f` on elements represented by its core curves, for every family of core curves and
every choice of representing elements. -/
theorem exists_linkClass_prod [T2Space M] [PathConnectedSpace M] (x : M) {R : Type*}
    [CommMonoid R] (f : FundamentalGroup M x → R) (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) :
    ∃ T : LinkClass I M → R, ∀ (L : FramedLink I M) (n : ℕ) (c : Fin n → C(Circle, M))
      (γ : Fin n → FundamentalGroup M x), L.HasCores c →
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
      T (Quotient.mk (isotopySetoid I M) L) = ∏ i, f (γ i) := by
  have key : ∀ L : FramedLink I M, ∃ r : R, ∀ (n : ℕ) (c : Fin n → C(Circle, M))
      (γ : Fin n → FundamentalGroup M x), L.HasCores c →
      (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) → r = ∏ i, f (γ i) := by
    intro L
    obtain ⟨m, d, hd⟩ := exists_hasCores L
    choose δ hδ using fun i => FundamentalGroup.exists_representsLoop x (d i)
    exact ⟨∏ i, f (δ i), fun n c γ hc hγ => (hd.prod_eq f hconj hinv hc hδ hγ).2⟩
  choose r hr using key
  refine ⟨Quotient.lift r ?_, fun L n c γ hc hγ => hr L n c γ hc hγ⟩
  intro L L' hLL'
  obtain ⟨m, d, hd⟩ := exists_hasCores L
  choose δ hδ using fun i => FundamentalGroup.exists_representsLoop x (d i)
  obtain ⟨m', d', hd'⟩ := exists_hasCores L'
  choose δ' hδ' using fun i => FundamentalGroup.exists_representsLoop x (d' i)
  rw [hr L m d δ hd hδ, hr L' m' d' δ' hd' hδ']
  exact (hd.prod_eq_of_isotopic hLL' f hconj hinv hd' hδ hδ').2

end FramedLink

end Skein
