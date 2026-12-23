/-
Linear automorphisms of the torus as mapping classes: membership in the diffeomorphism group,
and the homotopy obstructions to periodicity and reducibility.
-/
import Canon.Lemmas.Matrix.HyperbolicSL2
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Lemmas.Surface.TorusMonomial
import Canon.Lemmas.Topology.TorusAnosov
import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.Torus.AutomorphismOrientation
import Canon.Lemmas.Torus.CircleCurve
import Canon.Surface.Curve
import Canon.Surface.MappingClassGroup
import Canon.Surface.Peripheral
import Canon.Surface.Torus

/-!
# Linear automorphisms of the torus and mapping classes

The torus is `Circle × Circle`, a manifold modelled on `(𝓡 1).prod (𝓡 1)`.  An invertible
integer matrix `A` of determinant `1` acts on it by the homeomorphism `Torus.monomialHomeo A`.
This file shows that this homeomorphism is an orientation-preserving diffeomorphism, for every
orientation of the torus, and transfers the homotopy obstructions of
`Canon.Lemmas.Topology.TorusAnosov` to smooth isotopies and to curve systems living in the
subtype `↥(J.interior T \ ∅)` used by the Nielsen–Thurston types of mapping classes.

## Main statements

* `Torus.monomialHomeo_mem_diffeoGroup`: membership in `Surface.diffeoGroup o ∅`.
* `Surface.SmoothIsotopicThrough.homotopic`: a smooth isotopy is a homotopy.
* `Torus.not_smoothIsotopicThrough_pow_one`: no positive power of a homeomorphism homotopic to a
  hyperbolic linear map is smoothly isotopic to the identity.
* `Torus.image_iUnion_ne_of_hyperbolic`: such a homeomorphism preserves no finite non-empty
  union of disjoint non-contractible simple closed curves.
* `Torus.monomialHomeo_pow_twelve`: a matrix of determinant `1` with trace of absolute value
  less than `2` acts with order dividing `12`.
* `Torus.exists_invariant_curve_of_abs_trace_eq_two`: a matrix of determinant `1` with trace
  `2` or `-2` maps a non-contractible, non-peripheral simple closed curve onto itself.
-/

open scoped Manifold ContDiff
open Topology

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {G : Subgroup (S ≃ₜ S)} {f g : S ≃ₜ S}

/-- Two homeomorphisms that are smoothly isotopic through a group are homotopic as continuous
maps. -/
theorem SmoothIsotopicThrough.homotopic (h : SmoothIsotopicThrough I G f g) :
    (f : C(S, S)).Homotopic (g : C(S, S)) := by
  obtain ⟨F⟩ := h.isotopicThrough
  exact ⟨F.toHomotopy⟩

end Surface

namespace Torus

/-- The torus has no boundary. -/
theorem boundary_torus_eq_empty :
    ((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The homeomorphism of the torus attached to an invertible integer matrix of determinant `1`
is an orientation-preserving diffeomorphism, whatever the orientation of the torus; the torus
has no boundary, so it is a member of the group `Surface.diffeoGroup o ∅`. -/
theorem monomialHomeo_mem_diffeoGroup
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    monomialHomeo A ∈ Surface.diffeoGroup o (∅ : Set (Circle × Circle)) := by
  refine ⟨⟨⟨contMDiff_monomialHomeo A, ?_, ?_⟩, ?_⟩, ?_⟩
  · have h : (monomialHomeo A).symm = monomialHomeo A⁻¹ := by
      rw [map_inv]
      rfl
    rw [h]
    exact contMDiff_monomialHomeo A⁻¹
  · have h : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact hdet
    exact linMap_preserves o h
  · intro x hx
    rw [boundary_torus_eq_empty] at hx
    exact hx.elim
  · exact Set.image_empty _

/-- If a homeomorphism `g` of the torus is homotopic to the linear map of an integer matrix of
determinant `1` whose trace has absolute value greater than `2`, then no positive power of `g`
is smoothly isotopic to the identity, through any group of homeomorphisms. -/
theorem not_smoothIsotopicThrough_pow_one {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    (hdet : A.det = 1) (htr : 2 < |A.trace|) {k : ℕ} (hk : k ≠ 0)
    (G : Subgroup (Circle × Circle ≃ₜ Circle × Circle)) :
    ¬ Surface.SmoothIsotopicThrough ((𝓡 1).prod (𝓡 1)) G (g ^ k) 1 := by
  intro hiso
  exact not_homotopic_pow_id hdet htr h (Nat.pos_of_ne_zero hk) hiso.homotopic

/-- The inclusion into the torus of the subtype of interior points off the empty set of marked
points, as a homeomorphism: the torus has no boundary, so the subtype is everything. -/
noncomputable def interiorHomeomorph :
    ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))) ≃ₜ
      Circle × Circle :=
  (Homeomorph.setCongr (by
    rw [Set.sdiff_empty]
    exact ModelWithCorners.interior_eq_univ)).trans (Homeomorph.Set.univ (Circle × Circle))

/-- The homeomorphism `Torus.interiorHomeomorph` is the inclusion of the subtype. -/
theorem interiorHomeomorph_apply
    (x : ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) :
    interiorHomeomorph x = (x : Circle × Circle) :=
  rfl

/-- If a homeomorphism `g` of the torus is homotopic to the linear map of an integer matrix of
determinant `1` whose trace has absolute value greater than `2`, then `g` maps no non-empty
finite union of pairwise disjoint non-contractible simple closed curves onto itself.  The curves
are subsets of the subtype of interior points off the empty set of marked points, and they are
simple and non-contractible there. -/
theorem image_iUnion_ne_of_hyperbolic {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h : (g : C(Circle × Circle, Circle × Circle)).Homotopic (monomialMap A))
    (hdet : A.det = 1) (htr : 2 < |A.trace|) {n : ℕ}
    (c : Fin n →
      Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))))
    (hc : ∀ i, Surface.IsSimpleClosedCurve (c i) ∧ ¬ Surface.IsContractibleCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c))
    (hne : (⋃ i, Subtype.val '' c i).Nonempty) :
    (g : Circle × Circle → Circle × Circle) '' (⋃ i, Subtype.val '' c i) ≠
      ⋃ i, Subtype.val '' c i := by
  classical
  -- parametrise the curves
  choose γ hγ hγr using fun i => (hc i).1
  let δ : Fin n → C(Circle, Circle × Circle) := fun i =>
    ⟨fun z => (γ i z : Circle × Circle), continuous_subtype_val.comp (hγ i).continuous⟩
  have hδr : ∀ i, Set.range (δ i) = Subtype.val '' c i := by
    intro i
    rw [← hγr i, ← Set.range_comp]
    rfl
  have hδe : ∀ i, IsEmbedding (δ i) := fun i => IsEmbedding.subtypeVal.comp (hγ i)
  have hδn : ∀ i, ¬ (δ i).Nullhomotopic := by
    intro i hn
    refine (hc i).2 ⟨⟨γ i, (hγ i).continuous⟩, hγ i, hγr i, ?_⟩
    let e : C(Circle × Circle,
        ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) :=
      ⟨interiorHomeomorph.symm, interiorHomeomorph.symm.continuous⟩
    have h2 := hn.comp_right e
    have h3 : e.comp (δ i) = ⟨γ i, (hγ i).continuous⟩ := by
      ext z : 1
      exact interiorHomeomorph.symm_apply_apply (γ i z)
    rwa [h3] at h2
  have hδd : Pairwise (Function.onFun Disjoint fun i => Set.range (δ i)) := by
    intro i j hij
    change Disjoint (Set.range (δ i)) (Set.range (δ j))
    rw [hδr i, hδr j]
    exact (Set.disjoint_image_iff Subtype.val_injective).2 (hd hij)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  have : Nonempty (Fin n) := ⟨i⟩
  have key := image_iUnion_range_ne hdet htr h δ hδe hδn hδd
  simp only [hδr] at key
  exact key

/-- An integer matrix of determinant `1` whose trace has absolute value less than `2` has order
dividing `12`: its trace is `0`, `1` or `-1`, and then its fourth, sixth or third power is the
identity. -/
theorem pow_twelve_eq_one_of_abs_trace_lt_two (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (htr : |M.trace| < 2) : M ^ 12 = 1 := by
  have hsq : M * M = M.trace • M - 1 := Matrix.mul_self_fin_two_of_det_eq_one M hdet
  have h3 : M ^ 3 = (M.trace * M.trace - 1) • M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [pow_succ, pow_two, hsq, sub_mul, smul_mul_assoc, hsq, one_mul, smul_sub, smul_smul,
      sub_smul, one_smul]
    abel
  obtain ⟨hlo, hhi⟩ := abs_lt.1 htr
  have hcases : M.trace = 0 ∨ M.trace = 1 ∨ M.trace = -1 := by omega
  rcases hcases with h0 | h1 | h1
  · have h2 : M ^ 2 = -1 := by
      rw [pow_two, hsq, h0, zero_smul, zero_sub]
    calc M ^ 12 = (M ^ 2) ^ 6 := by rw [← pow_mul]
      _ = 1 := by rw [h2]; exact Even.neg_one_pow (by decide)
  · have h3' : M ^ 3 = -1 := by
      rw [h3, h1]
      simp
    calc M ^ 12 = (M ^ 3) ^ 4 := by rw [← pow_mul]
      _ = 1 := by rw [h3']; exact Even.neg_one_pow (by decide)
  · have h3' : M ^ 3 = 1 := by
      rw [h3, h1]
      simp
    calc M ^ 12 = (M ^ 3) ^ 4 := by rw [← pow_mul]
      _ = 1 := by rw [h3']; simp

/-- The homeomorphism of the torus attached to an invertible integer matrix of determinant `1`
whose trace has absolute value less than `2` has order dividing `12`. -/
theorem monomialHomeo_pow_twelve (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| < 2) : monomialHomeo A ^ 12 = 1 := by
  have h : A ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact pow_twelve_eq_one_of_abs_trace_lt_two _ hdet htr
  rw [← map_pow, h, map_one]

/-- An integer matrix with rows `(a, b)` and `(c, d)`, determinant `1` and trace `2` or `-2` has
a primitive integer eigenvector `(p, q)`, with eigenvalue `1` or `-1` respectively. -/
theorem exists_isCoprime_eigenvector {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (htr : |a + d| = 2) :
    ∃ p q : ℤ, IsCoprime p q ∧
      ((a * p + b * q = p ∧ c * p + d * q = q) ∨ (a * p + b * q = -p ∧ c * p + d * q = -q)) := by
  -- a non-zero integer vector `(w₁, w₂)` with `M w = e w`, `e = 1` or `e = -1`
  obtain ⟨e, he, w₁, w₂, hw, h1, h2⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ w₁ w₂ : ℤ,
      (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧ a * w₁ + b * w₂ = e * w₁ ∧ c * w₁ + d * w₂ = e * w₂ := by
    have htr' : a + d = 2 ∨ a + d = -2 := by
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.1 htr with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases htr' with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      by_cases hb : b = 0 ∧ a = 1
      · obtain ⟨rfl, rfl⟩ := hb
        have hd : d = 1 := by linarith
        subst hd
        exact ⟨0, 1, Or.inr one_ne_zero, by ring, by ring⟩
      · refine ⟨b, 1 - a, ?_, by ring, ?_⟩
        · by_contra hcon
          push Not at hcon
          exact hb ⟨hcon.1, by linarith [hcon.2]⟩
        · have hd : d = 2 - a := by linarith
          subst hd
          linear_combination (-1 : ℤ) * hdet
    · refine ⟨-1, Or.inr rfl, ?_⟩
      by_cases hb : b = 0 ∧ a = -1
      · obtain ⟨rfl, rfl⟩ := hb
        have hd : d = -1 := by linarith
        subst hd
        exact ⟨0, 1, Or.inr one_ne_zero, by ring, by ring⟩
      · refine ⟨b, -1 - a, ?_, by ring, ?_⟩
        · by_contra hcon
          push Not at hcon
          exact hb ⟨hcon.1, by linarith [hcon.2]⟩
        · have hd : d = -2 - a := by linarith
          subst hd
          linear_combination (-1 : ℤ) * hdet
  -- divide by the greatest common divisor
  have hg : 0 < Int.gcd w₁ w₂ := by
    rcases hw with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · exact Int.gcd_pos_of_ne_zero_right _ h
  obtain ⟨p, q, hpq, hp, hq⟩ := Int.exists_gcd_one hg
  have hg' : ((Int.gcd w₁ w₂ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨p, q, Int.isCoprime_iff_gcd_eq_one.2 hpq, ?_⟩
  have h1' : a * (p * (Int.gcd w₁ w₂ : ℤ)) + b * (q * (Int.gcd w₁ w₂ : ℤ)) =
      e * (p * (Int.gcd w₁ w₂ : ℤ)) := by
    rw [← hp, ← hq]
    exact h1
  have h2' : c * (p * (Int.gcd w₁ w₂ : ℤ)) + d * (q * (Int.gcd w₁ w₂ : ℤ)) =
      e * (q * (Int.gcd w₁ w₂ : ℤ)) := by
    rw [← hp, ← hq]
    exact h2
  have e1 : a * p + b * q = e * p := by
    apply mul_right_cancel₀ hg'
    linear_combination h1'
  have e2 : c * p + d * q = e * q := by
    apply mul_right_cancel₀ hg'
    linear_combination h2'
  rcases he with rfl | rfl
  · left
    exact ⟨by rw [e1, one_mul], by rw [e2, one_mul]⟩
  · right
    exact ⟨by rw [e1]; ring, by rw [e2]; ring⟩

/-- The curve `z ↦ (z ^ p, z ^ q)` on the torus, as a continuous map. -/
noncomputable def slopeLoop (p q : ℤ) : C(Circle, Circle × Circle) :=
  ⟨fun z => (z ^ p, z ^ q), continuous_slopeMap p q⟩

/-- The class of the curve `z ↦ (z ^ p, z ^ q)` is `(p, q)`. -/
theorem loopClass_slopeLoop (p q : ℤ) : loopClass (slopeLoop p q) = ![p, q] := by
  have h1 : ContinuousMap.fst.comp (slopeLoop p q) = ⟨fun z : Circle => z ^ p, continuous_zpow p⟩ :=
    rfl
  have h2 : ContinuousMap.snd.comp (slopeLoop p q) = ⟨fun z : Circle => z ^ q, continuous_zpow q⟩ :=
    rfl
  funext i
  fin_cases i
  · change Circle.degree (ContinuousMap.fst.comp (slopeLoop p q)) = p
    rw [h1, Circle.degree_zpow]
  · change Circle.degree (ContinuousMap.snd.comp (slopeLoop p q)) = q
    rw [h2, Circle.degree_zpow]

/-- The curve `z ↦ (z ^ p, z ^ q)` is not null-homotopic unless `p = q = 0`. -/
theorem not_nullhomotopic_slopeLoop {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) :
    ¬ (slopeLoop p q).Nullhomotopic := by
  intro hn
  have h0 := loopClass_eq_zero_iff.2 hn
  rw [loopClass_slopeLoop] at h0
  have hp : p = 0 := by simpa using congrFun h0 0
  have hq : q = 0 := by simpa using congrFun h0 1
  rcases h with h | h
  · exact h hp
  · exact h hq

/-- The subtype of interior points of the torus off the empty set of marked points is compact. -/
theorem compactSpace_interior :
    CompactSpace
      ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))) :=
  interiorHomeomorph.symm.compactSpace

/-- No subset of the subtype of interior points of the torus is a peripheral loop: the subtype
is compact, and a punctured closed disc is not. -/
theorem not_isPeripheralLoop_interior
    (C : Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle)))) :
    ¬ Surface.IsPeripheralLoop C := by
  rintro ⟨f, hf, -⟩
  have := compactSpace_interior
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- An invertible integer matrix of determinant `1` and trace `2` or `-2` maps some simple closed
curve of the torus onto itself; the curve is neither contractible nor peripheral.  The curve is
given as a subset of the subtype of interior points off the empty set of marked points. -/
theorem exists_invariant_curve_of_abs_trace_eq_two (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| = 2) :
    ∃ c : Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))),
      Surface.IsSimpleClosedCurve c ∧ ¬ Surface.IsContractibleCurve c ∧
        ¬ Surface.IsPeripheralLoop c ∧
        (monomialHomeo A : Circle × Circle → Circle × Circle) '' (Subtype.val '' c) =
          Subtype.val '' c := by
  set M : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) with hM
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hdet
  have htr' : |M 0 0 + M 1 1| = 2 := by
    rw [← Matrix.trace_fin_two]
    exact htr
  obtain ⟨p, q, hpq, hev⟩ := exists_isCoprime_eigenvector hdet' htr'
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at hpq
    exact not_isCoprime_zero_zero hpq
  have hemb : IsEmbedding (slopeLoop p q) := isEmbedding_slopeMap hpq
  -- the curve inside the subtype
  let c : Set ↥(((𝓡 1).prod (𝓡 1)).interior (Circle × Circle) \ (∅ : Set (Circle × Circle))) :=
    Set.range (interiorHomeomorph.symm ∘ slopeLoop p q)
  have hval : Subtype.val '' c = Set.range (slopeLoop p q) := by
    change Subtype.val '' Set.range (interiorHomeomorph.symm ∘ slopeLoop p q) = _
    rw [← Set.range_comp]
    congr 1
  refine ⟨c, ⟨interiorHomeomorph.symm ∘ slopeLoop p q,
    interiorHomeomorph.symm.isEmbedding.comp hemb, rfl⟩, ?_, not_isPeripheralLoop_interior c, ?_⟩
  · rintro ⟨γ, hγ, hγr, hn⟩
    let δ : C(Circle, Circle × Circle) :=
      ⟨fun z => (γ z : Circle × Circle), continuous_subtype_val.comp γ.continuous⟩
    have hδe : IsEmbedding δ := IsEmbedding.subtypeVal.comp hγ
    have hδr : Set.range δ = Set.range (slopeLoop p q) := by
      rw [← hval, ← hγr, ← Set.range_comp]
      rfl
    have hδn : δ.Nullhomotopic :=
      hn.comp_right ⟨Subtype.val, continuous_subtype_val⟩
    exact not_nullhomotopic_slopeLoop hne (Circle.nullhomotopic_of_range_eq hδe hemb hδr hδn)
  · rw [hval]
    have himg : (monomialHomeo A : Circle × Circle → Circle × Circle) ''
        Set.range (slopeLoop p q) =
        Set.range fun z : Circle => (z ^ (M 0 0 * p + M 0 1 * q), z ^ (M 1 0 * p + M 1 1 * q)) :=
      linMap_image_range_slopeMap (M 0 0) (M 0 1) (M 1 0) (M 1 1) p q
    rw [himg]
    rcases hev with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      rfl
    · rw [e1, e2]
      exact range_slopeMap_neg p q

end Torus
