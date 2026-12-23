/-
Ideal triangulations up to the symmetries of the Farey set: finiteness, and the triangle, the
square, the hexagon, the sphere with three punctures and the torus with one puncture.
-/
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution
import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.FareySet.Hexagon

/-!
# Ideal triangulations up to the symmetries of the Farey set

Two ideal triangulations that are lifts of the same glued triangles differ by a symmetry of the
Farey set, and with finitely many indices there are finitely many tables of glued triangles:
every quotient of the set of the ideal triangulations in which a triangulation is identified
with its images under the symmetries is finite.

The examples are worked out here.  The ideal triangulations of the triangle are the
re-indexings of one of them, and a symmetry moves the indices by an even permutation.  The two
triangulations of the square differ by the quarter-turn.  No symmetry carries the edges of the
hexagon cut by the three diagonals from a vertex onto those of the hexagon cut by an inner
triangle.  On the sphere with three punctures the flip of the Farey triangulation is not the
image of a re-indexing of the Farey triangulation.  On the torus with one puncture the elliptic
involution fixes the Farey triangulation.

## Main results

* `FareySet.IdealTriangulation.exists_smul_eq_of_isCornerMap`: two lifts of the same triangles
  differ by a symmetry of the Farey set.
* `FareySet.IdealTriangulation.finite_quotient_of_forall_smul`: finiteness.
* `FareySet.Polygon.exists_smul_triangle_eq_reindex_iff`: the symmetries of the triangle.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

/-! ### Finiteness -/

/-- **Two lifts of the same triangles differ by a symmetry of the Farey set.**  Let the ideal
triangulations `T` and `T'` of the surface have maps `π` and `π'` of their corners onto the
corners of the same `n` triangles, with the same table `side` of the indices of the sides.
Then a symmetry of the Farey set carries `T` to `T'`. -/
theorem exists_smul_eq_of_isCornerMap (T T' : IdealTriangulation G p cusp ι) {n : ℕ}
    {side : Fin n → Fin 3 → ι} {π π' : C × C × C → Fin n × Fin 3}
    (h : IsCornerMap G T.label side π) (h' : IsCornerMap G T'.label side π') :
    ∃ φ : orderNormalizer G C, φ • T = T' := by
  have := T.isFareyAction
  obtain ⟨κ, f, hf, hs, hl, -⟩ := exists_equiv_of_isCornerMap
    ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
      T.exists_crosses, T.exists_three⟩
    ⟨T'.label_smul, T'.exists_smul_eq, T'.label_eq_none_of_isDiag, T'.not_crosses,
      T'.finite_crosses, T'.exists_crosses, T'.exists_three⟩ h h'
  have hb : ∀ a b c : C, btw (f a) (f b) (f c) ↔ btw a b c := fun a b c => by
    rw [btw_iff_not_sbtw, btw_iff_not_sbtw, hs]
  let φ : orderNormalizer G C := ⟨f, hb, fun g => ⟨κ g, fun x => hf g x⟩,
    fun g' => ⟨κ.symm g', fun x => by rw [hf, MulEquiv.apply_symm_apply]⟩⟩
  refine ⟨φ, ext_label ?_⟩
  funext s
  rw [smul_label, ← hl]
  exact congrArg T'.label (orderNormalizer.map_map_inv φ s)

/-- An ideal triangulation with finitely many indices is the lift of triangles whose number is
at most twice the number of the indices. -/
theorem exists_isCornerMap_le [Finite ι] (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (side : Fin n → Fin 3 → ι) (π : C × C × C → Fin n × Fin 3),
      n ≤ 2 * Nat.card ι ∧ IsCornerMap G T.label side π := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨n, T₀, π, h1, h2, h3, h4⟩ := T.hasCornerMap
  refine ⟨n, T₀.side, π, ?_, ⟨h1, h2, h3, h4⟩⟩
  have key := Finset.card_le_mul_card_image (f := fun c : Fin n × Fin 3 => T₀.side c.1 c.2)
    Finset.univ 2 (fun i _ => by
      by_contra hlt
      rw [not_le, Finset.two_lt_card] at hlt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      rcases T₀.side_le_two a b c (ha.trans hb.symm) (hb.trans hc.symm) with h | h | h
      · exact hab h
      · exact hbc h
      · exact hac h)
  have h5 : (Finset.univ : Finset (Fin n × Fin 3)).card = n * 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h6 : (Finset.image (fun c : Fin n × Fin 3 => T₀.side c.1 c.2) Finset.univ).card ≤
      Nat.card ι := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have h7 := Nat.mul_le_mul_left 2 h6
  omega

/-- A quotient of the set of the ideal triangulations with finitely many indices in which every
triangulation is identified with its images under the symmetries of the Farey set is finite. -/
theorem finite_quotient_of_forall_smul [Finite ι] (r : Setoid (IdealTriangulation G p cusp ι))
    (hr : ∀ (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι), r (φ • T) T) :
    Finite (Quotient r) := by
  choose n side π hn hπ using fun T : IdealTriangulation G p cusp ι => T.exists_isCornerMap_le
  let f : Quotient r → Σ k : Fin (2 * Nat.card ι + 1), (Fin k → Fin 3 → ι) :=
    fun t => ⟨⟨n (Quotient.out t), Nat.lt_succ_of_le (hn _)⟩, side (Quotient.out t)⟩
  refine Finite.of_injective f fun t t' h => ?_
  have key : ∀ (T T' : IdealTriangulation G p cusp ι) {k k' : ℕ} {sd : Fin k → Fin 3 → ι}
      {sd' : Fin k' → Fin 3 → ι} {c : C × C × C → Fin k × Fin 3}
      {c' : C × C × C → Fin k' × Fin 3}, IsCornerMap G T.label sd c →
      IsCornerMap G T'.label sd' c' →
      (⟨k, sd⟩ : Σ k : ℕ, (Fin k → Fin 3 → ι)) = ⟨k', sd'⟩ →
      ∃ φ : orderNormalizer G C, φ • T = T' := by
    intro T T' k k' sd sd' c c' hc hc' e
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.mp e
    obtain rfl := eq_of_heq hs
    exact T.exists_smul_eq_of_isCornerMap T' hc hc'
  have h1 := congrArg (fun x : Σ k : Fin (2 * Nat.card ι + 1), (Fin k → Fin 3 → ι) =>
    (⟨x.1.1, x.2⟩ : Σ k : ℕ, (Fin k → Fin 3 → ι))) h
  obtain ⟨φ, hφ⟩ := key _ _ (hπ (Quotient.out t)) (hπ (Quotient.out t')) h1
  rw [← Quotient.out_eq t, ← Quotient.out_eq t', ← hφ]
  exact (Quotient.sound (hr φ _)).symm

/-- In an ideal triangulation with three cusps, the edges are the pairs of distinct cusps. -/
theorem isEdge_fin_three_iff {G : Type*} [Group G] [MulAction G (Fin 3)] [MulAction G E]
    {cusp : Fin 3 → Filter E} (T : IdealTriangulation G p cusp ι) (a b : Fin 3) :
    T.IsEdge s(a, b) ↔ a ≠ b := by
  refine ⟨fun h => h.ne, fun hab => ?_⟩
  by_contra hne
  obtain ⟨u, v, -, h1, h2⟩ := T.exists_isEdge_crosses hab hne
  rw [Fin.sbtw_iff] at h1 h2
  clear hne hab
  revert a b u v
  decide

/-- A flip is never a re-indexing: the triangulation with its edges indexed otherwise is not
obtained from it by a diagonal exchange. -/
theorem not_isFlip_reindex (T : IdealTriangulation G p cusp ι) (π : Equiv.Perm ι) (i : ι) :
    ¬ T.IsFlip (T.reindex π) i := by
  intro h
  have h1 : ∀ j : ι, j ≠ i → π j = j := by
    intro j hj
    obtain ⟨s, hs⟩ := T.exists_label_eq j
    have h2 := (label_reindex_eq_some_iff T π s j).mp ((h.2 s j hj).mp hs)
    rw [hs] at h2
    exact (Option.some.inj h2).symm
  have h3 : π = 1 := by
    ext j
    by_cases hj : j = i
    · subst hj
      by_contra hne
      have h4 := h1 (π j) hne
      exact hne (π.injective h4)
    · exact h1 j hj
  apply h.1
  rw [h3, reindex_one]

end IdealTriangulation

open IdealTriangulation

namespace Polygon

attribute [local instance] sbtwDecidable btwDecidable

/-! ### The triangle -/

/-- Every ideal triangulation of the triangle is the triangle with its sides indexed
otherwise. -/
theorem exists_eq_triangle_reindex
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3)) :
    ∃ α : Equiv.Perm (Fin 3), T = triangle.reindex α := by
  refine exists_reindex_of_isEdge_iff fun s => ?_
  induction s using Sym2.ind with
  | _ a b => rw [isEdge_fin_three_iff, isEdge_fin_three_iff]

/-- The symmetries of the Farey set of the triangle are the three rotations. -/
theorem eq_triangleRotation_pow
    (φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3)) :
    φ = 1 ∨ φ = triangleRotation ∨ φ = triangleRotation * triangleRotation := by
  have key : ∀ σ : Equiv.Perm (Fin 3), (∀ a b c : Fin 3, btw (σ a) (σ b) (σ c) ↔ btw a b c) →
      σ = 1 ∨ σ = finRotate 3 ∨ σ = finRotate 3 * finRotate 3 := by
    decide
  rcases key φ.1 φ.2.1 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

/-- A symmetry of the Farey set carries the triangle to the triangle with its sides indexed
otherwise exactly for the even permutations of the indices: the three rotations move the
indices cyclically. -/
theorem exists_smul_triangle_eq_reindex_iff (π : Equiv.Perm (Fin 3)) :
    (∃ φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3),
      φ • triangle = triangle.reindex π) ↔ Equiv.Perm.sign π = 1 := by
  have h2 : (triangleRotation * triangleRotation) • triangle =
      triangle.reindex (finRotate 3 * finRotate 3) :=
    smul_eq_reindex_mul triangleRotation_smul triangleRotation_smul
  constructor
  · rintro ⟨φ, hφ⟩
    rcases eq_triangleRotation_pow φ with rfl | rfl | rfl
    · rw [one_smul, ← reindex_one triangle, reindex_reindex, one_mul] at hφ
      have h := (reindex_eq_reindex_iff triangle _ _).mp hφ
      rw [← h]
      decide
    · rw [triangleRotation_smul] at hφ
      have h := (reindex_eq_reindex_iff triangle _ _).mp hφ
      rw [← h]
      decide
    · rw [h2] at hφ
      have h := (reindex_eq_reindex_iff triangle _ _).mp hφ
      rw [← h]
      decide
  · intro h
    have key : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
        σ = 1 ∨ σ = finRotate 3 ∨ σ = finRotate 3 * finRotate 3 := by decide
    rcases key π h with rfl | rfl | rfl
    · exact ⟨1, by rw [one_smul, reindex_one]⟩
    · exact ⟨triangleRotation, triangleRotation_smul⟩
    · exact ⟨triangleRotation * triangleRotation, h2⟩

/-- The triangle has no ideal triangulation with two indices: its three sides are edges, and
two of them would have the same index. -/
theorem not_triangulation_fin_two {E : Type*} [TopologicalSpace E]
    [MulAction (⊥ : Subgroup (Equiv.Perm (Fin 3))) E] [SimplyConnectedSpace E] {p : E → S}
    {cusp : Fin 3 → Filter E}
    (T : IdealTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) p cusp (Fin 2)) : False := by
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp ((isEdge_fin_three_iff T 0 1).mpr (by decide))
  obtain ⟨j, hj⟩ := T.isEdge_iff_exists.mp ((isEdge_fin_three_iff T 1 2).mpr (by decide))
  obtain ⟨k, hk⟩ := T.isEdge_iff_exists.mp ((isEdge_fin_three_iff T 0 2).mpr (by decide))
  have key : ∀ (s t : Sym2 (Fin 3)) (l : Fin 2), T.label s = some l → T.label t = some l →
      s = t := by
    intro s t l hs ht
    obtain ⟨g, hg⟩ := T.exists_smul_eq s t l hs ht
    rw [← hg]
    induction s using Sym2.ind with
    | _ a b => rw [Sym2.map_mk, bot_smul_eq, bot_smul_eq]
  have h3 : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
  rcases h3 i j k with rfl | rfl | rfl
  · have h := key _ _ _ hi hj
    revert h
    decide
  · have h := key _ _ _ hj hk
    revert h
    decide
  · have h := key _ _ _ hi hk
    revert h
    decide

/-! ### The square -/

/-- The quarter-turn carries the edges of the square cut by a diagonal onto the edges of the
square cut by the other diagonal. -/
theorem squareRotation_smul_isEdge_iff (d : Bool) (s : Sym2 (Fin 4)) :
    (squareRotation • square d).IsEdge s ↔ (square !d).IsEdge s := by
  induction s using Sym2.ind with
  | _ a b =>
    change ((square d).label s((finRotate 4).symm a, (finRotate 4).symm b)).isSome ↔
      ((square !d).label s(a, b)).isSome
    rw [square_label, square_label]
    revert d a b
    decide

/-- The two triangulations of the square do not have the same edges. -/
theorem not_forall_square_isEdge_iff :
    ¬ ∀ s : Sym2 (Fin 4), (square true).IsEdge s ↔ (square false).IsEdge s := by
  intro h
  have h1 : ((square true).label s((0 : Fin 4), 2)).isSome ↔
      ((square false).label s((0 : Fin 4), 2)).isSome := h _
  rw [square_label, square_label] at h1
  revert h1
  decide

/-! ### The hexagon -/

/-- No symmetry of the Farey set of the hexagon carries the edges of the hexagon cut by the
three diagonals from one vertex onto the edges of the hexagon cut by an inner triangle: in the
first a vertex is joined to all the others, in the second none is. -/
theorem not_exists_smul_hexagon_isEdge_iff :
    ¬ ∃ φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6),
      ∀ s : Sym2 (Fin 6), (φ • hexagon true).IsEdge s ↔ (hexagon false).IsEdge s := by
  rintro ⟨φ, h⟩
  have h1 : ∀ d : Fin 6, d ≠ 0 → (hexagon true).IsEdge s(0, d) := by
    intro d hd
    change ((hexagon true).label s(0, d)).isSome
    rw [hexagon_label]
    revert d
    decide
  have h2 : ∀ d : Fin 6, d ≠ (φ : Equiv.Perm (Fin 6)) 0 →
      ((hexagon false).label s((φ : Equiv.Perm (Fin 6)) 0, d)).isSome := by
    intro d hd
    have h3 := (isEdge_smul_map_iff φ (hexagon true) s(0, (φ : Equiv.Perm (Fin 6)).symm d)).mpr
      (h1 _ fun h0 => hd (by rw [← h0, Equiv.apply_symm_apply]))
    rw [Sym2.map_mk, Equiv.apply_symm_apply] at h3
    exact (h _).mp h3
  simp only [hexagon_label] at h2
  have key : ∀ c : Fin 6, ¬ ∀ d : Fin 6, d ≠ c → (hexagonLabel false c d).isSome := by decide
  exact key _ h2

end Polygon

namespace Modular

open scoped MatrixGroups

/-! ### The sphere with three punctures and the torus with one puncture -/

/-- On the sphere with three punctures, no symmetry of the Farey set carries the flip of the
Farey triangulation in the edge of index `0` to the Farey triangulation, whatever the indices
of the edges: the new edge joins two lifts of the same puncture. -/
theorem not_exists_smul_eq_reindex_of_isFlip {T' : ModelTriangulation sanov Cusp (Fin 3)}
    (h : thricePuncturedSphere.IsFlip T' 0) :
    ¬ ∃ (φ : orderNormalizer sanov Cusp) (π : Equiv.Perm (Fin 3)),
      φ • T' = thricePuncturedSphere.reindex π := by
  rintro ⟨φ, π, hφ⟩
  refine modularClass_reindex_ne_of_isFlip h 1 ?_
  rw [reindex_one, ← modularClass_smul φ T', hφ]
  exact modularClass_thricePuncturedSphere_reindex_eq π

/-- On the torus with one puncture a symmetry of the Farey set which is not the action of an
element of the fundamental group, the lift of the elliptic involution, fixes the Farey
triangulation with its indexed edges. -/
theorem exists_smul_puncturedTorus_eq :
    ∃ φ : orderNormalizer torusGroup Cusp,
      (¬ ∃ g : torusGroup, ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x) ∧
        φ • puncturedTorus = puncturedTorus :=
  ⟨⟨MulAction.toPerm rotation, toPerm_mem_orderNormalizer_of_normal torusGroup rotation⟩,
    not_exists_torusGroup_smul_eq_rotation, map_rotation_puncturedTorus _⟩

end Modular

end FareySet
