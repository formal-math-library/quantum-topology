/-
Commuting elements that fix a vertex of the tree of a discretely valued field.
-/
import Canon.Lemmas.BruhatTits.Vertex
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.Curve

/-!
# Divisibility of discriminants, or a fixed star

Two commuting matrices of determinant one fix a vertex of the tree.  Either the trace
discriminant of the first divides that of the second in the valuation ring, or the first is
scalar modulo the maximal ideal in a basis of the vertex, so it fixes every neighbour of the
vertex.

## Main results

* `BruhatTitsB.exists_mul_eq_or_forall_smul_eq`
* `Manifold3.CyclicSurgery.exists_mul_eq_or_forall_star_fixed`: the same at a lift of an ideal
  point of a curve of characters, for a subgroup of rank two.
-/

open Matrix IsLocalRing
open scoped Pointwise

namespace BruhatTitsB

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsFractionRing R K] in
/-- A matrix over the valuation ring that is scalar in the residue field maps every submodule
between the standard lattice and its multiple by a uniformiser into itself. -/
theorem mapMat_le_self_of_commute_residue {ϖ : R} (hϖ : Irreducible ϖ)
    (S : SpecialLinearGroup (Fin 2) R)
    (hS : ∀ N, Commute (SpecialLinearGroup.map (residue R) S) N)
    {M : Submodule R (Fin 2 → K)} (h1 : algebraMap R K ϖ • stdLattice R K ≤ M)
    (h2 : M ≤ stdLattice R K) : mapMat (S.1.map (algebraMap R K)) M ≤ M := by
  have hu : S.1.map (residue R) * !![1, 1; 0, 1] = !![1, 1; 0, 1] * S.1.map (residue R) :=
    congrArg Subtype.val (hS ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩).eq
  have hl : S.1.map (residue R) * !![1, 0; 1, 1] = !![1, 0; 1, 1] * S.1.map (residue R) :=
    congrArg Subtype.val (hS ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩).eq
  have u00 := congrFun (congrFun hu 0) 0
  have u01 := congrFun (congrFun hu 0) 1
  have l00 := congrFun (congrFun hl 0) 0
  simp [mul_apply, Fin.sum_univ_two] at u00 u01 l00
  have hdvd : ∀ i j, ϖ ∣ (S.1 - S.1 0 0 • (1 : Matrix (Fin 2) (Fin 2) R)) i j := by
    intro i j
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff]
    fin_cases i <;> fin_cases j <;> simp
    · exact l00
    · exact u00
    · linear_combination -u01
  choose E hE using hdvd
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_mapMat.1 hv
  have hsplit : (S.1.map (algebraMap R K)).mulVec x =
      S.1 0 0 • x + algebraMap R K ϖ • ((Matrix.of E).map (algebraMap R K)).mulVec x := by
    have hmat : S.1.map (algebraMap R K) = algebraMap R K (S.1 0 0) • 1 +
        algebraMap R K ϖ • (Matrix.of E).map (algebraMap R K) := Matrix.ext fun i j => by
      have h : S.1 i j - S.1 0 0 * (1 : Matrix (Fin 2) (Fin 2) R) i j = ϖ * E i j := hE i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.map_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul, ← map_mul, ← h, map_sub]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [hmat, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, algebraMap_smul]
  rw [hsplit]
  refine M.add_mem (M.smul_mem _ hx) (h1 (Submodule.smul_mem_pointwise_smul _ _ _ ?_))
  exact (mapMat_stdLattice_le_iff.2 fun i j => ⟨E i j, rfl⟩) (mulVec_mem_mapMat _ (h2 hx))

/-- **Divisibility or a fixed star.** If commuting `A` and `B` of determinant one fix a vertex,
then the trace discriminant of `A` divides that of `B` in the valuation ring or `A` fixes the
vertex and all its neighbours. -/
theorem exists_mul_eq_or_forall_smul_eq (A B : SpecialLinearGroup (Fin 2) K) (hAB : Commute A B)
    (v : Vertex R K) (hA : A • v = v) (hB : B • v = v) :
    (∃ k : R, algebraMap R K k * (A.1.trace ^ 2 - 4) = B.1.trace ^ 2 - 4) ∨
      ∀ w, w = v ∨ (tree R K).Adj v w → A • w = w := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨L, rfl⟩ := Vertex.exists_mk_eq v
  obtain ⟨g, hg⟩ := exists_mapMat_eq L.2
  have hint : ∀ C : SpecialLinearGroup (Fin 2) K, C • Vertex.mk L = Vertex.mk L →
      ∃ S : SpecialLinearGroup (Fin 2) R, S.1.map (algebraMap R K) =
        (g⁻¹ : GL (Fin 2) K).1 * C.1 * g.1 := by
    intro C hC
    rw [Vertex.smul_mk_eq_mk_iff, ← hg] at hC
    have hle : mapMat ((g⁻¹ : GL (Fin 2) K).1 * C.1 * g.1) (stdLattice R K) ≤ stdLattice R K := by
      rw [mapMat_mul, mapMat_mul, hC, mapMat_inv_mapMat]
    choose S hS using mapMat_stdLattice_le_iff.1 hle
    refine ⟨⟨Matrix.of S, IsFractionRing.injective R K ?_⟩, Matrix.ext hS⟩
    rw [RingHom.map_det, show (algebraMap R K).mapMatrix (Matrix.of S) =
      (g⁻¹ : GL (Fin 2) K).1 * C.1 * g.1 from Matrix.ext hS, det_units_conj', C.2, map_one]
  obtain ⟨SA, hSA⟩ := hint A hA
  obtain ⟨SB, hSB⟩ := hint B hB
  have htr : ∀ {S : SpecialLinearGroup (Fin 2) R} {C : SpecialLinearGroup (Fin 2) K},
      S.1.map (algebraMap R K) = (g⁻¹ : GL (Fin 2) K).1 * C.1 * g.1 →
        algebraMap R K S.1.trace = C.1.trace := fun {S C} h => by
    rw [AddMonoidHom.map_trace (algebraMap R K), ← trace_units_conj' g C.1]
    exact congrArg Matrix.trace h
  have hcomm : Commute SA SB := by
    refine Subtype.ext (Matrix.map_injective (IsFractionRing.injective R K) ?_)
    have h : A.1 * B.1 = B.1 * A.1 := congrArg Subtype.val hAB.eq
    have key : ∀ X Y : Matrix (Fin 2) (Fin 2) K, (g⁻¹ : GL (Fin 2) K).1 * X * g.1 *
        ((g⁻¹ : GL (Fin 2) K).1 * Y * g.1) = (g⁻¹ : GL (Fin 2) K).1 * (X * Y) * g.1 := by
      intro X Y
      simp [mul_assoc]
    change (SA.1 * SB.1).map _ = (SB.1 * SA.1).map _
    rw [Matrix.map_mul, Matrix.map_mul, hSA, hSB, key, key, h]
  rcases Manifold3.CyclicSurgery.residual_central_or_exists_mul_eq SA SB hcomm with hc | ⟨k, hk⟩
  swap
  · refine Or.inl ⟨k, ?_⟩
    rw [← htr hSA, ← htr hSB, ← map_ofNat (algebraMap R K) 4, ← map_pow, ← map_pow, ← map_sub,
      ← map_sub, ← map_mul, hk]
  refine Or.inr fun w hw => ?_
  rcases hw with rfl | hw
  · exact hA
  obtain ⟨L', rfl⟩ := Vertex.exists_mk_eq w
  obtain ⟨c, hc0, h1, h2⟩ := (tree_adj_mk_iff hϖ).1 hw.symm
  set N := mapMat (g⁻¹ : GL (Fin 2) K).1 (c • L'.1) with hN
  have hgN : mapMat g.1 N = c • L'.1 := by
    rw [hN, ← mapMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mapMat_one]
  have hN1 : algebraMap R K ϖ • stdLattice R K ≤ N := by
    rw [← mapMat_le_mapMat_iff g, mapMat_smul, hg, hgN]
    exact h1.le
  have hN2 : N ≤ stdLattice R K := by
    rw [← mapMat_le_mapMat_iff g, hg, hgN]
    exact h2.le
  have hle := mapMat_le_self_of_commute_residue hϖ SA hc hN1 hN2
  have hge := mapMat_le_self_of_commute_residue hϖ SA⁻¹
    (fun X => by rw [map_inv]; exact (hc X).inv_left) hN1 hN2
  have heq : mapMat (SA.1.map (algebraMap R K)) N = N := by
    refine le_antisymm hle ?_
    calc N = mapMat (SA.1.map (algebraMap R K)) (mapMat (SA⁻¹.1.map (algebraMap R K)) N) := by
          rw [← mapMat_mul, ← Matrix.map_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
            SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _), mapMat_one]
      _ ≤ _ := mapMat_mono _ hge
  have hfin : mapMat A.1 (c • L'.1) = c • L'.1 := by
    rw [← hgN]
    conv_rhs => rw [← heq, ← mapMat_mul, hSA]
    rw [← mapMat_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]
  rw [Vertex.smul_mk_eq_mk_iff]
  rw [mapMat_smul] at hfin
  have h := congrArg (c⁻¹ • ·) hfin
  simpa [smul_smul, inv_mul_cancel₀ hc0] using h

end BruhatTitsB

namespace Manifold3.CyclicSurgery

open AlgebraicSet CharacterVariety

/-- A quotient in a valuation ring of the images of two elements gives one in the preimage of the
ring. -/
theorem exists_mem_comap_mul_eq {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (O : ValuationSubring L) {s t : F} {s' t' : L} (hs : φ s = s') (ht : φ t = t') (k : O)
    (hk : algebraMap O L k * s' = t') : ∃ q ∈ O.comap φ, q * s = t := by
  subst hs ht
  by_cases h0 : s = 0
  · refine ⟨0, (O.comap φ).zero_mem, ?_⟩
    rw [h0, map_zero, mul_zero] at hk
    rw [zero_mul, φ.injective (hk.symm.trans (map_zero φ).symm)]
  · refine ⟨t / s, ?_, div_mul_cancel₀ _ h0⟩
    rw [ValuationSubring.mem_comap, map_div₀, ← hk,
      mul_div_cancel_right₀ _ ((map_ne_zero _).2 h0)]
    exact k.2

/-- At a lift of an ideal point, either the discriminant of `a` divides that of every element of
a subgroup with commutative image in the local ring, or, at every vertex that the subgroup fixes, `a` fixes
the vertex and all its neighbours. -/
theorem exists_mul_eq_or_forall_star_fixed {G : Type*} [Group G]
    {C : Curve (characterCoordinateRing G)} {x : Place ℂ C.functionField}
    {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField} (h : IsLift D y C x)
    (P : Subgroup G)
    (hP : ∀ a ∈ P, ∀ b ∈ P, Commute (curveTautologicalRep D a) (curveTautologicalRep D b))
    {a : G} (ha : a ∈ P) :
    (∀ b ∈ P, ∃ q ∈ x.ring, q * (curveTrace C a ^ 2 - 4) = curveTrace C b ^ 2 - 4) ∨
      ∀ v : BruhatTitsB.Vertex y.ring D.functionField,
        (∀ b ∈ P, curveTautologicalRep D b • v = v) →
        ∀ w, w = v ∨ (BruhatTitsB.tree y.ring D.functionField).Adj v w →
          curveTautologicalRep D a • w = w := by
  obtain ⟨-, -, hcl, hy⟩ := h
  refine or_iff_not_imp_left.2 fun hdiv v hv w hw => ?_
  obtain ⟨b, hb, hb'⟩ := not_forall₂.1 hdiv
  rcases BruhatTitsB.exists_mul_eq_or_forall_smul_eq _ _
    (hP a ha b hb) v (hv a ha) (hv b hb) with ⟨k, hk⟩ | hfix
  swap
  · exact hfix w hw
  refine absurd ?_ hb'
  set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
  replace hy : x.ring = y.ring.comap φ := hy
  have hφ : ∀ g, φ (curveTrace C g ^ 2 - 4) = (curveTautologicalRep D g).1.trace ^ 2 - 4 :=
    fun g => by rw [map_sub, map_pow, map_ofNat, map_curveTrace D C hcl φ hφdef g]
  rw [hy]
  exact exists_mem_comap_mul_eq φ y.ring (hφ a) (hφ b) k hk

end Manifold3.CyclicSurgery
