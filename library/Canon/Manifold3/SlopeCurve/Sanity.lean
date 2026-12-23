/-
Tests for `Canon.Manifold3.SlopeCurve`.
-/
import Canon.Manifold3.SlopeCurve
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam

/-!
# Tests for curves of a given slope

General properties of `Manifold3.IsCurveOfSlope`: a curve of slope `α` is an essential simple
closed curve; the relation is invariant under inversion and conjugation of `α`, under change of
base point and under homeomorphisms; a curve determines its slope up to conjugation and
inversion; isotopic curves have the same slopes; no curve has slope `1`, and a simply connected
space has no curve of any slope.

Examples: the unit circle of the plane is not a curve of any slope; the circle itself, whose
slopes are the two generators;
on the torus `Circle × Circle` the curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, has the
slopes `(p, q)` and `(-p, -q)` and no other; in particular the meridian `Circle × {1}` has slope
`(1, 0)`, the longitude `{1} × Circle` has slope `(0, 1)`, and the meridian is neither a curve of
slope `(0, 1)` nor of slope `(2, 0)`; on the boundary torus of a solid torus, the slopes of the
circle that bounds a disc die in the solid torus and those of the other circle generate its
fundamental group.
-/

namespace Manifold3.SlopeCurveSanity

open Topology FundamentalGroup

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-! ### General properties -/

/-- A curve of slope `α` is a simple closed curve: it is homeomorphic to the circle. -/
theorem nonempty_homeomorph_of_isCurveOfSlope {b : T} {α : FundamentalGroup T b} {c : Set T}
    (h : IsCurveOfSlope α c) : Nonempty (Circle ≃ₜ c) := by
  obtain ⟨-, γ, hγ, hr, -⟩ := h
  exact ⟨hγ.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- A curve of slope `α` is compact. -/
theorem isCompact_of_isCurveOfSlope {b : T} {α : FundamentalGroup T b} {c : Set T}
    (h : IsCurveOfSlope α c) : IsCompact c := by
  obtain ⟨-, γ, -, hr, -⟩ := h
  rw [← hr]
  exact isCompact_range γ.continuous

/-- A curve of slope `α` is connected. -/
theorem isConnected_of_isCurveOfSlope {b : T} {α : FundamentalGroup T b} {c : Set T}
    (h : IsCurveOfSlope α c) : IsConnected c := by
  obtain ⟨-, γ, -, hr, -⟩ := h
  rw [← hr]
  exact isConnected_range γ.continuous

/-- The empty set is not a curve of any slope. -/
theorem not_isCurveOfSlope_empty {b : T} (α : FundamentalGroup T b) :
    ¬ IsCurveOfSlope α (∅ : Set T) := by
  rintro ⟨-, γ, -, hr, -⟩
  exact (Set.range_nonempty γ).ne_empty hr

/-- A point is not a curve of any slope. -/
theorem not_isCurveOfSlope_singleton {b : T} (α : FundamentalGroup T b) (x : T) :
    ¬ IsCurveOfSlope α ({x} : Set T) := by
  rintro ⟨-, γ, hγ, hr, -⟩
  have h1 : γ 1 = x := by
    have : γ 1 ∈ ({x} : Set T) := hr ▸ Set.mem_range_self 1
    exact this
  have h2 : γ (Circle.exp Real.pi) = x := by
    have : γ (Circle.exp Real.pi) ∈ ({x} : Set T) := hr ▸ Set.mem_range_self _
    exact this
  have h3 : Circle.exp Real.pi = 1 := hγ.injective (h2.trans h1.symm)
  have h4 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [h3]; rfl
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h4
  norm_num at h4

/-- A curve of slope `α` is also a curve of slope `α⁻¹`: the curve carries no direction. -/
theorem isCurveOfSlope_inv_iff {b : T} (α : FundamentalGroup T b) (c : Set T) :
    IsCurveOfSlope α⁻¹ c ↔ IsCurveOfSlope α c := by
  constructor
  · rintro ⟨h1, h⟩
    have := exists_embedding_representsLoop_inv h
    rw [inv_inv] at this
    exact ⟨inv_ne_one.1 h1, this⟩
  · rintro ⟨h1, h⟩
    exact ⟨inv_ne_one.2 h1, exists_embedding_representsLoop_inv h⟩

/-- The slope of a curve is only defined up to conjugation. -/
theorem isCurveOfSlope_conj_iff {b : T} (a α : FundamentalGroup T b) (c : Set T) :
    IsCurveOfSlope (a * α * a⁻¹) c ↔ IsCurveOfSlope α c := by
  have hne : a * α * a⁻¹ ≠ 1 ↔ α ≠ 1 := by
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : α = a⁻¹ * (a * α * a⁻¹) * a := by group
      rw [h2, h]
      group
    · rw [h]
      group
  constructor
  · rintro ⟨h0, γ, hγ, hr, h⟩
    refine ⟨hne.1 h0, γ, hγ, hr, ?_⟩
    have h1 := h.conj a⁻¹
    have h2 : a⁻¹ * (a * α * a⁻¹) * a⁻¹⁻¹ = α := by group
    rwa [h2] at h1
  · rintro ⟨h0, γ, hγ, hr, h⟩
    exact ⟨hne.2 h0, γ, hγ, hr, h.conj a⟩

/-- Being a curve of slope `α` does not depend on the base point: it is invariant under the
change of base point along any path. -/
theorem isCurveOfSlope_mulEquivOfPath_iff {b b' : T} (p : Path b b') (α : FundamentalGroup T b)
    (c : Set T) : IsCurveOfSlope (fundamentalGroupMulEquivOfPath p α) c ↔ IsCurveOfSlope α c :=
  and_congr (not_congr (fundamentalGroupMulEquivOfPath p).map_eq_one_iff)
    (exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (representsLoop_mulEquivOfPath_iff p)))

/-- A homeomorphism carries the curves of slope `α` onto the curves of slope the image of `α`. -/
theorem isCurveOfSlope_map_homeomorph_iff (e : T ≃ₜ T') {b : T} (α : FundamentalGroup T b)
    (c : Set T) :
    IsCurveOfSlope (FundamentalGroup.map (e : C(T, T')) b α) (e '' c) ↔ IsCurveOfSlope α c := by
  constructor
  · rintro ⟨h0, γ', hγ', hr', hα'⟩
    have e' : (e : C(T, T')).comp ((e.symm : C(T', T)).comp γ') = γ' := by
      ext z
      simp
    rw [← e'] at hα'
    refine ⟨fun h1 => h0 (by rw [h1, map_one]), (e.symm : C(T', T)).comp γ',
      e.symm.isEmbedding.comp hγ', ?_, (representsLoop_map_homeomorph_iff e).1 hα'⟩
    show Set.range (e.symm ∘ γ') = c
    rw [Set.range_comp, hr', Set.image_image]
    simp
  · rintro ⟨h0, γ, hγ, hr, hα⟩
    refine ⟨fun h1 => h0 ?_, (e : C(T, T')).comp γ, e.isEmbedding.comp hγ, ?_, hα.map _⟩
    · have hn : ((e : C(T, T')).comp γ).Nullhomotopic :=
        (hα.map (e : C(T, T'))).eq_one_iff_nullhomotopic.1 h1
      have hn' := hn.comp_right (e.symm : C(T', T))
      have e'' : (e.symm : C(T', T)).comp ((e : C(T, T')).comp γ) = γ := by
        ext z
        simp
      rw [e''] at hn'
      exact hα.eq_one_iff_nullhomotopic.2 hn'
    · show Set.range (e ∘ γ) = e '' c
      rw [Set.range_comp, hr]

/-- A curve determines its slope up to conjugation and inversion. -/
theorem isConj_or_isConj_inv_of_isCurveOfSlope {b : T} {α β : FundamentalGroup T b} {c : Set T}
    (hα : IsCurveOfSlope α c) (hβ : IsCurveOfSlope β c) : IsConj α β ∨ IsConj α⁻¹ β := by
  obtain ⟨-, γ, hγ, hr, hα⟩ := hα
  obtain ⟨-, γ', hγ', hr', hβ⟩ := hβ
  exact isConj_or_isConj_inv_of_range_eq hγ hγ' (hr.trans hr'.symm) hα hβ

/-- A curve of slope `α` is the image of an embedded circle that represents `α` and is not
null-homotopic, and conversely: the curves of slope `α` are the essential simple closed curves
that represent `α`. -/
theorem isCurveOfSlope_iff_not_nullhomotopic {b : T} (α : FundamentalGroup T b) (c : Set T) :
    IsCurveOfSlope α c ↔
      ∃ γ : C(Circle, T), IsEmbedding γ ∧ Set.range γ = c ∧ RepresentsLoop α γ ∧
        ¬ γ.Nullhomotopic := by
  constructor
  · rintro ⟨h0, γ, hγ, hr, hα⟩
    exact ⟨γ, hγ, hr, hα, fun hn => h0 (hα.eq_one_iff_nullhomotopic.2 hn)⟩
  · rintro ⟨γ, hγ, hr, hα, hn⟩
    exact ⟨fun h1 => hn (hα.eq_one_iff_nullhomotopic.1 h1), γ, hγ, hr, hα⟩

/-- A curve of slope `α` is essential: no embedding of the circle onto it is null-homotopic. -/
theorem not_nullhomotopic_of_isCurveOfSlope {b : T} {α : FundamentalGroup T b} {c : Set T}
    (h : IsCurveOfSlope α c) (γ : C(Circle, T)) (hγ : IsEmbedding γ) (hr : Set.range γ = c) :
    ¬ γ.Nullhomotopic := by
  obtain ⟨h0, γ₀, hγ₀, hr₀, hα⟩ := h
  intro hn
  exact h0 (hα.eq_one_iff_nullhomotopic.2
    (Circle.nullhomotopic_of_range_eq hγ hγ₀ (hr.trans hr₀.symm) hn))

/-- Isotopic curves have the same slopes: if two embedded circles are homotopic, in particular
if they are isotopic, then their images are curves of the same slopes. -/
theorem isCurveOfSlope_iff_of_homotopic {b : T} {α : FundamentalGroup T b} {γ γ' : C(Circle, T)}
    (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ') (h : γ.Homotopic γ') :
    IsCurveOfSlope α (Set.range γ) ↔ IsCurveOfSlope α (Set.range γ') := by
  have key : ∀ {δ δ' : C(Circle, T)}, IsEmbedding δ → IsEmbedding δ' → δ.Homotopic δ' →
      IsCurveOfSlope α (Set.range δ) → IsCurveOfSlope α (Set.range δ') := by
    intro δ δ' hδ hδ' hh hc
    obtain ⟨h0, ε, hε, hr, hα⟩ := hc
    obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hε hδ hr
    have e : δ = ε.comp (s : C(Circle, Circle)) := by
      ext z : 1
      exact hs z
    have hor : RepresentsLoop α (ε.comp (s : C(Circle, Circle))) ∨
        RepresentsLoop α⁻¹ (ε.comp (s : C(Circle, Circle))) := by
      refine (Circle.homotopic_id_or_inv_of_injective (s : C(Circle, Circle)) s.injective).imp
        (fun hs => hα.of_homotopic ?_) fun hs =>
          (hα.inv (γ' := ε.comp Circle.invMap) fun _ => rfl).of_homotopic ?_
      · simpa using ((ContinuousMap.Homotopic.refl ε).comp hs).symm
      · exact ((ContinuousMap.Homotopic.refl ε).comp hs).symm
    rcases hor with h1 | h1 <;> rw [← e] at h1
    · exact ⟨h0, δ', hδ', rfl, (representsLoop_congr hh).1 h1⟩
    · exact (isCurveOfSlope_inv_iff α _).1
        ⟨inv_ne_one.2 h0, δ', hδ', rfl, (representsLoop_congr hh).1 h1⟩
  exact ⟨key hγ hγ' h, key hγ' hγ h.symm⟩

/-- The trivial element is the slope of no curve. -/
theorem not_isCurveOfSlope_one {b : T} (c : Set T) :
    ¬ IsCurveOfSlope (1 : FundamentalGroup T b) c :=
  fun h => h.1 rfl

/-- The image of a null-homotopic embedded circle is not a curve of any slope. -/
theorem not_isCurveOfSlope_of_nullhomotopic {b : T} (α : FundamentalGroup T b)
    {γ : C(Circle, T)} (hγ : IsEmbedding γ) (hn : γ.Nullhomotopic) :
    ¬ IsCurveOfSlope α (Set.range γ) :=
  fun h => not_nullhomotopic_of_isCurveOfSlope h γ hγ rfl hn

/-- A simply connected space has no curve of any slope. -/
theorem not_isCurveOfSlope_of_simplyConnectedSpace [SimplyConnectedSpace T] {b : T}
    (α : FundamentalGroup T b) (c : Set T) : ¬ IsCurveOfSlope α c :=
  fun h => h.1 (Subsingleton.elim α 1)

/-! ### The unit circle of the plane -/

/-- The unit circle of the plane is a simple closed curve, but not a curve of any slope: it
bounds a disc. -/
theorem not_isCurveOfSlope_unitCircle (α : FundamentalGroup ℂ 0) :
    ¬ IsCurveOfSlope α (Metric.sphere (0 : ℂ) 1) := by
  have : SimplyConnectedSpace ℂ := inferInstance
  exact not_isCurveOfSlope_of_simplyConnectedSpace α _

/-! ### The circle -/

/-- On the circle, the whole circle is a curve of slope `α` exactly when `α` is one of the two
generators of the fundamental group. -/
theorem isCurveOfSlope_circle_univ_iff {z : Circle} (α : FundamentalGroup Circle z) :
    IsCurveOfSlope α (Set.univ : Set Circle) ↔
      Circle.fundamentalGroupEquiv z α = Multiplicative.ofAdd 1 ∨
        Circle.fundamentalGroupEquiv z α = Multiplicative.ofAdd (-1) := by
  constructor
  · rintro ⟨-, γ, hγ, -, hα⟩
    rw [(Circle.representsLoop_iff γ α).1 hα]
    rcases Circle.degree_eq_one_or_neg_one_of_injective γ hγ.injective with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · have hne : ∀ β : FundamentalGroup Circle z,
        Circle.fundamentalGroupEquiv z β = Multiplicative.ofAdd 1 → β ≠ 1 := by
      rintro β hβ rfl
      rw [map_one] at hβ
      exact absurd (congrArg Multiplicative.toAdd hβ) (by decide)
    rintro (h | h)
    · refine ⟨hne α h, ContinuousMap.id Circle, IsEmbedding.id, Set.range_id, ?_⟩
      rw [Circle.representsLoop_iff, Circle.degree_id, h]
    · have h1 : Circle.fundamentalGroupEquiv z α⁻¹ = Multiplicative.ofAdd 1 := by
        rw [map_inv, h, ← ofAdd_neg, neg_neg]
      have h' : IsCurveOfSlope α⁻¹ (Set.univ : Set Circle) := by
        refine ⟨hne α⁻¹ h1, ContinuousMap.id Circle, IsEmbedding.id, Set.range_id, ?_⟩
        rw [Circle.representsLoop_iff, Circle.degree_id, h1]
      exact (isCurveOfSlope_inv_iff α _).1 h'

/-- The only curve of any slope in the circle is the whole circle. -/
theorem eq_univ_of_isCurveOfSlope_circle {z : Circle} {α : FundamentalGroup Circle z}
    {c : Set Circle} (h : IsCurveOfSlope α c) : c = Set.univ := by
  obtain ⟨-, γ, hγ, hr, -⟩ := h
  rw [← hr]
  exact Set.range_eq_univ.2
    (Circle.surjective_of_continuous_of_injective γ.continuous hγ.injective)

/-! ### The torus -/

/-- On the torus `Circle × Circle`, the curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, is a
curve of slope `α` exactly when the winding numbers of `α` around the two circle factors are
`(p, q)` or `(-p, -q)`. -/
theorem isCurveOfSlope_torus_iff {p q : ℤ} (hpq : IsCoprime p q) {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    IsCurveOfSlope α (Set.range fun u : Circle => (u ^ p, u ^ q)) ↔
      torusEquiv z w α = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) ∨
        torusEquiv z w α = (Multiplicative.ofAdd (-p), Multiplicative.ofAdd (-q)) := by
  refine ⟨fun h => (Torus.exists_embedding_range_slopeMap_iff hpq α).1 h.2, fun h =>
    ⟨?_, (Torus.exists_embedding_range_slopeMap_iff hpq α).2 h⟩⟩
  rintro rfl
  rw [map_one] at h
  have hp : p = 0 := by
    rcases h with h | h
    · have := congrArg (fun x => Multiplicative.toAdd x.1) h
      simpa using this.symm
    · have := congrArg (fun x => Multiplicative.toAdd x.1) h
      simpa using this.symm
  have hq : q = 0 := by
    rcases h with h | h
    · have := congrArg (fun x => Multiplicative.toAdd x.2) h
      simpa using this.symm
    · have := congrArg (fun x => Multiplicative.toAdd x.2) h
      simpa using this.symm
  rw [hp, hq] at hpq
  exact not_isCoprime_zero_zero hpq

/-- The curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, is a curve of slope the class of
the loop winding `p'` times around the first factor and `q'` times around the second exactly when
`(p', q')` is `(p, q)` or `(-p, -q)`. -/
theorem isCurveOfSlope_torusLoop_iff {p q : ℤ} (hpq : IsCoprime p q) (a b : ℝ) (p' q' : ℤ) :
    IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b p' q')))
        (Set.range fun u : Circle => (u ^ p, u ^ q)) ↔
      (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  rw [isCurveOfSlope_torus_iff hpq, torusEquiv_torusLoop]
  simp only [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff]

/-- The curve `z ↦ (z ^ p, z ^ q)`, with `p` and `q` coprime, is a curve of slope the class of
the loop winding `p` times around the first factor and `q` times around the second. -/
theorem isCurveOfSlope_torusLoop {p q : ℤ} (hpq : IsCoprime p q) (a b : ℝ) :
    IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop a b p q)))
      (Set.range fun u : Circle => (u ^ p, u ^ q)) :=
  (isCurveOfSlope_torusLoop_iff hpq a b p q).2 (Or.inl ⟨rfl, rfl⟩)

/-- The meridian `Circle × {1}` of the torus is a curve of slope `α` exactly when the winding
numbers of `α` are `(1, 0)` or `(-1, 0)`. -/
theorem isCurveOfSlope_meridian_iff {z w : Circle}
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    IsCurveOfSlope α {x : Circle × Circle | x.2 = 1} ↔
      torusEquiv z w α = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) ∨
        torusEquiv z w α = (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 0) := by
  rw [← Torus.range_slopeMap_one_zero, isCurveOfSlope_torus_iff isCoprime_one_left, neg_zero]

/-- The meridian `Circle × {1}` is a curve of slope the class of the loop winding once around the
first factor. -/
theorem isCurveOfSlope_meridian :
    IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop 0 0 1 0)))
      {x : Circle × Circle | x.2 = 1} := by
  rw [isCurveOfSlope_meridian_iff, torusEquiv_torusLoop]
  exact Or.inl rfl

/-- The longitude `{1} × Circle` is a curve of slope the class of the loop winding once around
the second factor. -/
theorem isCurveOfSlope_longitude :
    IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop 0 0 0 1)))
      {x : Circle × Circle | x.1 = 1} := by
  rw [← Torus.range_slopeMap_zero_one, isCurveOfSlope_torus_iff isCoprime_one_right,
    torusEquiv_torusLoop]
  exact Or.inl rfl

/-- The meridian is not a curve of the slope of the longitude. -/
theorem not_isCurveOfSlope_meridian_longitude :
    ¬ IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop 0 0 0 1)))
      {x : Circle × Circle | x.2 = 1} := by
  rw [isCurveOfSlope_meridian_iff, torusEquiv_torusLoop]
  simp only [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff]
  decide

/-- The meridian is not a curve of slope twice its class: a curve of slope `α` runs only once
around `α`. -/
theorem not_isCurveOfSlope_meridian_two :
    ¬ IsCurveOfSlope (fromPath (Path.Homotopic.Quotient.mk (torusLoop 0 0 2 0)))
      {x : Circle × Circle | x.2 = 1} := by
  rw [isCurveOfSlope_meridian_iff, torusEquiv_torusLoop]
  simp only [Prod.mk.injEq, Multiplicative.ofAdd.injective.eq_iff]
  decide

/-- On the torus a curve determines its slope up to inversion. -/
theorem eq_or_eq_inv_of_isCurveOfSlope_torus {x₀ : Circle × Circle}
    {α β : FundamentalGroup (Circle × Circle) x₀} {c : Set (Circle × Circle)}
    (hα : IsCurveOfSlope α c) (hβ : IsCurveOfSlope β c) : β = α ∨ β = α⁻¹ := by
  obtain ⟨z, w⟩ := x₀
  have key : ∀ g g' : FundamentalGroup (Circle × Circle) (z, w), IsConj g g' → g' = g := by
    intro g g' h
    obtain ⟨a, ha⟩ := isConj_iff.1 h
    apply (torusEquiv z w).injective
    rw [← ha, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  rcases isConj_or_isConj_inv_of_isCurveOfSlope hα hβ with h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (key _ _ h)

/-- On the torus the slopes are primitive classes: if some curve has slope `α`, then the winding
numbers of `α` around the two circle factors are coprime. -/
theorem isCoprime_of_isCurveOfSlope_torus {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)} {c : Set (Circle × Circle)}
    (h : IsCurveOfSlope α c) :
    IsCoprime (Multiplicative.toAdd (torusEquiv z w α).1)
      (Multiplicative.toAdd (torusEquiv z w α).2) := by
  obtain ⟨hα, γ, hγ, -, hrep⟩ := h
  rw [Torus.representsLoop_iff_torusEquiv] at hrep
  rw [hrep]
  refine Surface.SimpleLoop.isCoprime_loopClass_of_injective γ hγ.injective fun h0 => hα ?_
  apply (torusEquiv z w).injective
  rw [hrep, h0, map_one]
  rfl

/-- No curve of the torus has slope the square of an element: a square is not primitive. -/
theorem not_isCurveOfSlope_sq_torus {z w : Circle}
    (β : FundamentalGroup (Circle × Circle) (z, w)) (c : Set (Circle × Circle)) :
    ¬ IsCurveOfSlope (β ^ 2) c := by
  intro h
  have hc := isCoprime_of_isCurveOfSlope_torus h
  rw [map_pow] at hc
  have e1 : Multiplicative.toAdd ((torusEquiv z w β) ^ 2).1 =
      2 * Multiplicative.toAdd (torusEquiv z w β).1 := by
    simp
  have e2 : Multiplicative.toAdd ((torusEquiv z w β) ^ 2).2 =
      2 * Multiplicative.toAdd (torusEquiv z w β).2 := by
    simp
  rw [e1, e2] at hc
  have h2 : IsUnit (2 : ℤ) := (hc.of_mul_left_left.of_mul_right_left).isUnit_of_dvd' dvd_rfl dvd_rfl
  exact absurd (Int.isUnit_iff.1 h2) (by decide)

/-! ### The boundary torus of a solid torus -/

/-- The torus `Circle × Circle` bounds the solid torus `Circle × D`, for `D` a disc or any simply
connected space containing the second circle.  Every slope of the curve `{1} × Circle` becomes
trivial in the solid torus: this curve is a meridian, essential on the torus and inessential in
the solid torus. -/
theorem map_eq_one_of_isCurveOfSlope_solidTorus_meridian {D : Type*} [TopologicalSpace D]
    [SimplyConnectedSpace D] (g : C(Circle, D)) {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)}
    (h : IsCurveOfSlope α {x : Circle × Circle | x.1 = 1}) :
    FundamentalGroup.map (torusToCircleProd g) (z, w) α = 1 := by
  rw [← Torus.range_slopeMap_zero_one, isCurveOfSlope_torus_iff isCoprime_one_right] at h
  · apply (circleProdEquiv z (g w)).injective
    refine (circleProdEquiv_map_torusToCircleProd g z w α).trans ?_
    have h1 : (torusEquiv z w α).1 = 1 := by
      rcases h with h | h
      · rw [h]
        rfl
      · rw [h]
        rfl
    rw [h1]
    exact (map_one _).symm

/-- The slopes of the curve `Circle × {1}` of the boundary torus of the solid torus `Circle × D`
are carried to the two generators of the fundamental group of the solid torus: this curve is a
longitude. -/
theorem circleProdEquiv_map_of_isCurveOfSlope_solidTorus_longitude {D : Type*}
    [TopologicalSpace D] [SimplyConnectedSpace D] (g : C(Circle, D)) {z w : Circle}
    {α : FundamentalGroup (Circle × Circle) (z, w)}
    (h : IsCurveOfSlope α {x : Circle × Circle | x.2 = 1}) :
    circleProdEquiv z (g w) (FundamentalGroup.map (torusToCircleProd g) (z, w) α) =
        Multiplicative.ofAdd 1 ∨
      circleProdEquiv z (g w) (FundamentalGroup.map (torusToCircleProd g) (z, w) α) =
        Multiplicative.ofAdd (-1) := by
  rw [isCurveOfSlope_meridian_iff] at h
  rw [circleProdEquiv_map_torusToCircleProd]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

end Manifold3.SlopeCurveSanity
