import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Primitive
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.ElementaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of the complex of tetrahedra as normal coordinates

The disc types of a triangulation are the parts that elementary discs cut off from the tetrahedra
of its complex of tetrahedra. So admissible coordinates there are normal coordinates, a vertex
spans an extreme ray of the normal cone, and a vertex whose pattern is a disc is the least lattice
point of its ray.

## Main definitions

* `Canon.Triangulation.onDiscTypes`: coordinates read on the disc types.

## Main results

* `Canon.Triangulation.isMinimalVertexSolution_onDiscTypes`
* `Canon.Triangulation.exists_discs_of_finset`
-/

open Set

namespace Canon

open TetraComplex

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- Coordinates on the tetrahedra and parts, read on the disc types. -/
def onDiscTypes {R : Type*}
    (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → R) (d : T.NormalDiscType) : R :=
  v d.tetrahedron d.part

/-- A tetrahedron and a part that a disc cuts off from it form a disc type. -/
theorem mem_discParts_iff {s U : Finset (Fin T.numVertices)} :
    U ∈ discParts s ↔ U ⊆ s ∧ (U.card = 1 ∨ (U.card = 2 ∧ ∃ a ∈ U, ∀ b ∈ s, a ≤ b)) := by
  simp [discParts]

/-- The part of a disc type is cut off from its tetrahedron. -/
theorem NormalDiscType.part_mem_discParts (d : T.NormalDiscType) :
    d.part ∈ discParts d.tetrahedron :=
  mem_discParts_iff.2 d.2.2

/-- The disc type of a part of a tetrahedron. -/
def discType {s U : Finset (Fin T.numVertices)} (hs : s ∈ T.tetraComplex.tets)
    (hU : U ∈ discParts s) : T.NormalDiscType :=
  ⟨(s, U), hs, mem_discParts_iff.1 hU⟩

/-- A face of a tetrahedron with three vertices is a triangle. -/
theorem mem_simplicesOfDim_two {s F : Finset (Fin T.numVertices)} (hs : s ∈ T.simplicesOfDim 3)
    (hFs : F ⊆ s) (hF : F.card = 3) : F ∈ T.simplicesOfDim 2 := by
  classical
  exact Finset.mem_filter.2 ⟨Finset.mem_univ F, (T.complex.isRelLowerSet_faces
    (Finset.mem_filter.1 hs).2.1).2 hFs (Finset.card_pos.1 (by omega)), hF⟩

/-- The arcs on a face, counted on parts. -/
theorem arcCount_onDiscTypes {R : Type*} [AddCommMonoid R]
    (v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → R)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.simplicesOfDim 3)
    (F : Finset (Fin T.numVertices)) (a : Fin T.numVertices) :
    T.arcCount (onDiscTypes v) s F a =
      ∑ U ∈ discParts s with (U ∩ F = {a} ∨ U ∩ F = F.erase a), v s U := by
  classical
  rw [Triangulation.arcCount]
  refine Finset.sum_bij (fun d _ => d.part) (fun d hd => ?_) (fun d hd d' hd' h => ?_)
    (fun U hU => ?_) (fun d hd => ?_)
  · obtain ⟨rfl, hd'⟩ := (Finset.mem_filter.1 hd).2
    exact Finset.mem_filter.2 ⟨d.part_mem_discParts, hd'⟩
  · exact Subtype.ext (Prod.ext ((Finset.mem_filter.1 hd).2.1.trans
      (Finset.mem_filter.1 hd').2.1.symm) h)
  · obtain ⟨hU, h⟩ := Finset.mem_filter.1 hU
    exact ⟨discType hs hU, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h⟩, rfl⟩
  · rw [onDiscTypes, (Finset.mem_filter.1 hd).2.1]

variable {v : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℕ}

/-- Admissible coordinates satisfy the matching equations of the triangulation. -/
theorem satisfiesMatchingEquations_onDiscTypes (hv : T.tetraComplex.IsAdmissible v) :
    T.SatisfiesMatchingEquations (onDiscTypes v) := fun s hs t ht F hF hFs hFt a ha => by
  rw [arcCount_onDiscTypes v hs, arcCount_onDiscTypes v ht]
  exact hv.matching s hs t ht F (card_of_mem_simplicesOfDim hF) hFs hFt a ha

/-- Admissible coordinates lie in the normal cone. -/
theorem mem_normalCone_onDiscTypes (hv : T.tetraComplex.IsAdmissible v) :
    (fun d => ((onDiscTypes v d : ℕ) : ℝ)) ∈ T.normalCone := by
  refine ⟨fun d => Nat.cast_nonneg _, fun s hs t ht F hF hFs hFt a ha => ?_⟩
  have h := satisfiesMatchingEquations_onDiscTypes hv s hs t ht F hF hFs hFt a ha
  simp only [Triangulation.arcCount] at h ⊢
  exact_mod_cast h

/-- Real solutions of the matching equations carried by the support of a vertex are multiples of
it. -/
theorem mul_eq_mul_of_isVertexVector (hv : T.tetraComplex.IsVertexVector v)
    {x : T.NormalDiscType → ℝ} (hx : T.SatisfiesMatchingEquations x)
    (hx0 : ∀ d, onDiscTypes v d = 0 → x d = 0) (d d' : T.NormalDiscType) :
    x d * ((onDiscTypes v d' : ℕ) : ℝ) = x d' * ((onDiscTypes v d : ℕ) : ℝ) := by
  classical
  -- every functional over the rationals makes an integral solution
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_
  set D : ℕ := ∏ e : T.NormalDiscType, (φ (x e)).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun e _ => (φ (x e)).den_nz
  set z : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → ℤ := fun s U =>
    if h : s ∈ T.tetraComplex.tets ∧ U ∈ discParts s then
      (φ (x (discType h.1 h.2))).num * (D / (φ (x (discType h.1 h.2))).den : ℕ) else 0
  have hz : ∀ e, ((onDiscTypes z e : ℤ) : ℚ) = D * φ (x e) := fun e => by
    have he : onDiscTypes z e = (φ (x e)).num * (D / (φ (x e)).den : ℕ) :=
      dif_pos (c := e.tetrahedron ∈ T.tetraComplex.tets ∧ e.part ∈ discParts e.tetrahedron)
        ⟨e.2.1, e.part_mem_discParts⟩
    have hdvd : (φ (x e)).den ∣ D :=
      Finset.dvd_prod_of_mem (fun e => (φ (x e)).den) (Finset.mem_univ e)
    rw [he, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd (by simp [(φ (x e)).den_nz])]
    conv_rhs => rw [← Rat.num_div_den (φ (x e))]
    ring
  have key := hv z (fun s hs U hU h => ?_) (fun s hs t ht F hF hFs hFt a ha => ?_)
  · have := congrArg (fun k : ℤ => (k : ℚ)) (key d.tetrahedron d.2.1 d.part d.part_mem_discParts
      d'.tetrahedron d'.2.1 d'.part d'.part_mem_discParts)
    simp only [Int.cast_mul, Int.cast_natCast] at this
    rw [show (z d.tetrahedron d.part : ℚ) = D * φ (x d) from hz d,
      show (z d'.tetrahedron d'.part : ℚ) = D * φ (x d') from hz d', mul_assoc, mul_assoc,
      mul_right_inj' (Nat.cast_ne_zero.2 hD)] at this
    rw [map_sub, mul_comm (x d), mul_comm (x d'), ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul,
      map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    simp only [onDiscTypes]
    linarith
  · have := hz (discType hs hU)
    rw [hx0 (discType hs hU) h, map_zero, mul_zero] at this
    exact Int.cast_eq_zero.1 this
  · have hF' := mem_simplicesOfDim_two hs hFs hF
    have harc : ∀ r ∈ T.simplicesOfDim 3,
        ((TetraComplex.arcTotal z r F a : ℤ) : ℚ) = D * φ (T.arcCount x r F a) := fun r hr => by
      rw [TetraComplex.arcTotal, ← arcCount_onDiscTypes z hr, Triangulation.arcCount,
        Triangulation.arcCount, Int.cast_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => hz e
    have := harc s hs
    rw [hx s hs t ht F hF' hFs hFt a ha, ← harc t ht] at this
    exact Int.cast_inj.1 this

/-- A vertex whose pattern is the pattern of a disc is a minimal vertex solution. -/
theorem isMinimalVertexSolution_onDiscTypes (hK : T.tetraComplex.IsPseudoManifold)
    (hv : T.tetraComplex.IsAdmissible v) (hvv : T.tetraComplex.IsVertexVector v)
    (hP : (ofVector hK hv).IsAcyclic) (hc : (ofVector hK hv).IsConnected)
    (hb : ∃ F x, (ofVector hK hv).IsIncidence F x ∧ (T.tetraComplex.tetsAt F).card = 1) :
    T.IsMinimalVertexSolution (onDiscTypes v) := by
  classical
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, onDiscTypes v d₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := eq_one_of_isAcyclic_ofVector hK hv hP hc hb (q := 0) (u := v) fun s hs U hU => by
      rw [zero_mul]
      exact hcon (discType hs hU)
    exact zero_ne_one h
  have hprop : ∀ x : T.NormalDiscType → ℝ, T.SatisfiesMatchingEquations x →
      (∀ d, onDiscTypes v d = 0 → x d = 0) →
      x = (x d₀ / ((onDiscTypes v d₀ : ℕ) : ℝ)) • fun d => ((onDiscTypes v d : ℕ) : ℝ) := by
    intro x hx hx0
    funext d
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      eq_div_iff (Nat.cast_ne_zero.2 hd₀)]
    exact mul_eq_mul_of_isVertexVector hvv hx hx0 d d₀
  refine ⟨⟨fun h => hd₀ (congrFun h d₀), mem_normalCone_onDiscTypes hv, fun x hx y hy hxy => ?_⟩,
    fun w hw hcw d => ?_⟩
  · refine ⟨_, hprop x hx.2 fun d hd => ?_⟩
    have h := congrFun hxy d
    simp only [Pi.add_apply, hd, Nat.cast_zero] at h
    linarith [hx.1 d, hy.1 d]
  obtain ⟨c, hc'⟩ := hcw
  have hmul : ∀ e, w e * onDiscTypes v d₀ = w d₀ * onDiscTypes v e := fun e => by
    have h1 := congrFun hc' e
    have h2 := congrFun hc' d₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    have : ((w e * onDiscTypes v d₀ : ℕ) : ℝ) = ((w d₀ * onDiscTypes v e : ℕ) : ℝ) := by
      push_cast
      rw [h1, h2]
      ring
    exact_mod_cast this
  have hw0 : w d₀ ≠ 0 := fun h0 => hw (funext fun e => by
    simpa [h0, hd₀] using hmul e)
  obtain ⟨g, p, q, hg, hcop, hp, hq⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (onDiscTypes v d₀) (Nat.pos_of_ne_zero hw0))
  have hpq : ∀ e, w e * q = p * onDiscTypes v e := fun e => by
    refine Nat.eq_of_mul_eq_mul_right hg ?_
    calc w e * q * g = w e * onDiscTypes v d₀ := by rw [hq]; ring
      _ = w d₀ * onDiscTypes v e := hmul e
      _ = p * onDiscTypes v e * g := by rw [hp]; ring
  have hdvd : ∀ e, q ∣ onDiscTypes v e := fun e =>
    hcop.symm.dvd_of_dvd_mul_left (hpq e ▸ dvd_mul_left q (w e))
  obtain rfl : q = 1 := eq_one_of_isAcyclic_ofVector hK hv hP hc hb (u := fun s U => v s U / q)
    fun s hs U hU => (Nat.mul_div_cancel' (hdvd (discType hs hU))).symm
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun h => hw0 (by rw [hp, h, zero_mul])
  have := hpq d
  rw [mul_one] at this
  exact this ▸ Nat.le_mul_of_pos_left _ hp0

/-- Elementary discs indexed by a finite set, as many of each type as the coordinates say, are
indexed as the coordinates ask. -/
theorem exists_discs_of_finset {s : Finset (Fin T.numVertices)} {ι : Type*} (C : Finset ι)
    (U : ι → Finset (Fin T.numVertices)) (E : ι → Set (Fin T.numVertices → ℝ))
    (hU : ∀ c ∈ C, U c ∈ discParts s)
    (hcount : ∀ W ∈ discParts s, {c ∈ C | U c = W}.card = v s W)
    (hE : ∀ c ∈ C, ∀ d : T.NormalDiscType, d.tetrahedron = s → d.part = U c →
      T.IsElementaryDisc d (E c))
    (hdisj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (E c) (E c')) (hs : s ∈ T.simplicesOfDim 3) :
    ∃ E' : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s}, Fin (onDiscTypes v d.1)) →
        Set (Fin T.numVertices → ℝ),
      (∀ i, T.IsElementaryDisc i.1.1 (E' i)) ∧ Pairwise (fun i j => Disjoint (E' i) (E' j)) ∧
      ⋃ i, E' i = ⋃ c ∈ C, E c := by
  classical
  have hfib : ∀ d : {d : T.NormalDiscType // d.tetrahedron = s},
      {c ∈ C | U c = d.1.part}.card = onDiscTypes v d.1 := fun d => by
    rw [onDiscTypes, d.2]
    refine hcount _ ?_
    have := d.1.part_mem_discParts
    rwa [show d.1.tetrahedron = s from d.2] at this
  let f := fun d => (Finset.equivFinOfCardEq (hfib d)).symm
  refine ⟨fun i => E (f i.1 i.2).1, fun i => ?_, fun i j hij => ?_, ?_⟩
  · exact hE _ (Finset.mem_filter.1 (f i.1 i.2).2).1 _ i.1.2
      (Finset.mem_filter.1 (f i.1 i.2).2).2.symm
  · refine hdisj _ (Finset.mem_filter.1 (f i.1 i.2).2).1 _ (Finset.mem_filter.1 (f j.1 j.2).2).1
      fun h => hij ?_
    obtain ⟨d, k⟩ := i
    obtain ⟨d', k'⟩ := j
    obtain rfl : d = d' := by
      refine Subtype.ext (Subtype.ext (Prod.ext (d.2.trans d'.2.symm) ?_))
      have e1 := (Finset.mem_filter.1 (f d k).2).2
      have e2 := (Finset.mem_filter.1 (f d' k').2).2
      rw [show (f d k).1 = (f d' k').1 from h] at e1
      exact e1.symm.trans e2
    exact congrArg (Sigma.mk d) ((f d).injective (Subtype.ext h))
  · refine Subset.antisymm (iUnion_subset fun i => subset_biUnion_of_mem (u := E)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (f i.1 i.2).2).1)) (iUnion₂_subset fun c hc => ?_)
    obtain ⟨k, hk⟩ := (f ⟨discType hs (hU c hc), rfl⟩).surjective
      ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩
    exact subset_iUnion_of_subset ⟨⟨discType hs (hU c hc), rfl⟩, k⟩ (by rw [hk])

end Triangulation

end Canon
