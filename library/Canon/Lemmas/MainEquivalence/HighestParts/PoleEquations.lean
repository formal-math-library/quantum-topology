import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.HighestParts.LeviArcs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelEquations
import Canon.MainEquivalence.InducedLoops

/-!
# The equations of the poles of a loop

The loop between two bundles of a chain has poles at most `a` in a representation exactly when its
matrix coefficients have no terms of degree below `-a`.  These are finitely many equations, which
pass along maps of chains.  A loop has degree `a` for a character exactly when it and its inverse
have poles at most `a` and `-a` in the line of the character.

## Main results

* `SatakeTheory.OneLabel.LoopChain.hasPoles.map`: poles pass along maps of chains.
* `SatakeTheory.OneLabel.cutOut_hasPoles`: they are cut out by finitely many equations.
* `SatakeTheory.OneLabel.cutOut_hasDegree`: so are degrees.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra MainEquivalence
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

/-- The Laurent series without terms of degree below `m`. -/
theorem mem_span_single_iff {R : Type u} [CommRing R] {x : R⸨X⸩} {m : ℤ} :
    x ∈ R⟦X⟧ ∙ (HahnSeries.single m 1 : R⸨X⸩) ↔ ∀ i < m, x.coeff i = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ i hi
    rw [Algebra.smul_def, mul_comm, HahnSeries.coeff_single_mul, one_mul]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  · obtain ⟨y, rfl⟩ := exists_ofPowerSeries h
    exact ⟨y, (Algebra.smul_def _ _).trans (mul_comm _ _)⟩

/-- Maps of discs give no terms of low degree exactly when the maps of algebras kill them. -/
theorem DiscChange.coeff_laurent_eq_zero_iff {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}
    (c : DiscChange R S) {x : (R : Type u)⸨X⸩} {m : ℤ} :
    (∀ i < m, (c.laurent x).coeff i = 0) ↔ ∀ i < m, c.base.hom (x.coeff i) = 0 := by
  have h := (c.isFiltered 1).map_mem_iff (fun L m => c.isUnit_det_bandMatrix 1 L m) (m := m)
    (v := fun _ => x)
  exact ⟨fun H => h.1 (fun _ => H) 0, fun H => h.2 (fun _ => H) 0⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Loops

variable (V : FDComod.{u, u} k H) {m : ℤ}

/-- Arcs keep the poles of loops. -/
theorem pointHom_mul_arcs_mem {S : CommAlgCat.{u} k} (a a' : ArcGroup k H S)
    {g : LoopGroup k H S}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), pointHom g (FDComod.coeffMap V η w) ∈
      (S : Type u)⟦X⟧ ∙ (HahnSeries.single m 1 : (S : Type u)⸨X⸩)) (η : V →ₗ[k] k) (w : V) :
    pointHom (ArcGroup.toLoopGroup k H S a * g * ArcGroup.toLoopGroup k H S a')
      (FDComod.coeffMap V η w) ∈
        (S : Type u)⟦X⟧ ∙ (HahnSeries.single m 1 : (S : Type u)⸨X⸩) := by
  have ha (b : ArcGroup k H S) (x : H) : pointHom (ArcGroup.toLoopGroup k H S b) x =
      algebraMap (S : Type u)⟦X⟧ (S : Type u)⸨X⸩ (pointHom b x) := rfl
  rw [pointHom_mul_coeffMap_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [ha, mul_comm, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [pointHom_mul_coeffMap_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [ha, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hg _ _)

/-- **The poles of a moved loop.** -/
theorem forall_coeff_mul_loops_mul_iff {R S : CommAlgCat.{u} k} (c : DiscChange R S)
    (a a' : ArcGroup k H S) (g : LoopGroup k H R) :
    (∀ (η : V →ₗ[k] k) (w : V), ∀ i < m, (pointHom (ArcGroup.toLoopGroup k H S a * c.loops H g *
      ArcGroup.toLoopGroup k H S a') (FDComod.coeffMap V η w)).coeff i = 0) ↔
      ∀ (η : V →ₗ[k] k) (w : V), ∀ i < m,
        c.base.hom ((pointHom g (FDComod.coeffMap V η w)).coeff i) = 0 := by
  simp only [← c.coeff_laurent_eq_zero_iff, ← mem_span_single_iff]
  refine ⟨fun h => ?_, fun h => pointHom_mul_arcs_mem V a a' h⟩
  have h' := pointHom_mul_arcs_mem V a⁻¹ a'⁻¹ h
  rw [map_inv, map_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] at h'
  exact h'

end Loops

namespace LoopChain

variable {V : FDComod.{u, u} k H} {a : ℤ} {C : Type v} {i j : C} {P Q : LoopChain k H C}

/-- The equations of the poles on the target of a map of chains. -/
theorem hasPoles_iff_of_hom (f : P ⟶ Q) : hasPoles V a i j Q ↔
    ∀ (η : V →ₗ[k] k) (w : V), ∀ n < -a, (Hom.change f).base.hom
      ((pointHom (P.between i j) (FDComod.coeffMap V η w)).coeff n) = 0 := by
  rw [hasPoles, between_eq f]
  exact forall_coeff_mul_loops_mul_iff V _ _ _ _

/-- **Maps of chains keep poles.** -/
theorem hasPoles.map (f : P ⟶ Q) (h : hasPoles V a i j P) : hasPoles V a i j Q :=
  (hasPoles_iff_of_hom f).2 fun η w n hn => by rw [h η w n hn, map_zero]

variable (V a i j P)

/-- Poles are finitely many equations. -/
theorem exists_finset_hasPoles : ∃ t : Finset P.base, ∀ (Q : LoopChain k H C) (f : P ⟶ Q),
    hasPoles V a i j Q ↔ ∀ x ∈ t, (Hom.change f).base.hom x = 0 := by
  classical
  let b := Module.finBasis k V
  let c (p q) := FDComod.coeffMap V (b.coord p) (b q)
  refine ⟨Finset.univ.biUnion fun p : _ × _ =>
    (Finset.Ico (pointHom (P.between i j) (c p.1 p.2)).order (-a)).image
      (pointHom (P.between i j) (c p.1 p.2)).coeff, fun Q f => ?_⟩
  rw [hasPoles_iff_of_hom f]
  refine ⟨fun h x hx => ?_, fun h η w => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
    exact h _ _ n (Finset.mem_Ico.1 hn).2
  · let φ := pointHom ((Hom.change f).loops H (P.between i j))
    let M := (Q.base : Type u)⟦X⟧ ∙ (HahnSeries.single (-a) 1 : (Q.base : Type u)⸨X⸩)
    let N : Submodule k H :=
      { carrier := {x | φ x ∈ M}
        add_mem' := fun hx hy => by
          rw [Set.mem_ofPred_eq, map_add]
          exact M.add_mem hx hy
        zero_mem' := by
          rw [Set.mem_ofPred_eq, map_zero]
          exact M.zero_mem
        smul_mem' := fun r x hx => by
          have h := M.smul_mem (algebraMap k (Q.base : Type u)⟦X⟧ r) hx
          rw [Algebra.smul_def] at h
          rw [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, AlgHom.commutes]
          exact h }
    have hN (x : H) : x ∈ N ↔
        ∀ n < -a, (Hom.change f).base.hom ((pointHom (P.between i j) x).coeff n) = 0 :=
      (mem_span_single_iff (x := φ x)).trans (Hom.change f).coeff_laurent_eq_zero_iff
    have hV := FDComod.coeffSpan_eq_span_of_basis V b c fun q =>
      (FDComod.sum_basis_tmul_coordTensor b (V.coact (b q))).symm
    refine (hN _).1 (hV.le.trans (Submodule.span_le.2 ?_) (FDComod.coeffMap_mem_coeffSpan V η w))
    rintro _ ⟨p, rfl⟩
    refine (hN _).2 fun n hn => ?_
    by_cases hp : n < (pointHom (P.between i j) (c p.1 p.2)).order
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hp, map_zero]
    · exact h _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨not_lt.1 hp, hn⟩)⟩)

variable {P}

/-- Degrees are poles of a loop and its inverse. -/
theorem hasDegree_iff {x : H} (hx : IsGroupLikeElem k x) : hasDegree x a i j P ↔
    hasPoles (FDComod.characterObj x hx) a i j P ∧
      hasPoles (FDComod.characterObj x hx) (-a) j i P := by
  have key (b : ℤ) (i j : C) : hasPoles (FDComod.characterObj x hx) b i j P ↔
      ∃ u : (P.base : Type u)⟦X⟧, pointHom (P.between i j) x =
        HahnSeries.single (-b) 1 * HahnSeries.ofPowerSeries ℤ P.base u := by
    have hc (η : k →ₗ[k] k) (w : k) :
        FDComod.coeffMap (FDComod.characterObj x hx) η w = η w • x :=
      TensorProduct.lid_tmul _ _
    refine ⟨fun h => exists_ofPowerSeries fun n hn => ?_, fun ⟨u, hu⟩ η w n hn => ?_⟩
    · have h' := h LinearMap.id (1 : k) n hn
      rwa [hc, LinearMap.id_apply, one_smul] at h'
    · rw [hc, Algebra.smul_def, map_mul, AlgHom.commutes, coeff_algebraMap_mul, hu,
        HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos (by omega), smul_zero]
  have hinv : pointHom (P.between i j) x * pointHom (P.between j i) x = 1 := by
    rw [← pointHom_mul_of_isGroupLikeElem hx, between, between, mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel, pointHom_one, hx.counit_eq_one, map_one]
  rw [key, key]
  refine ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, h⟩, hu.unit⁻¹.val, ?_⟩, fun ⟨⟨u, h⟩, w, h'⟩ => ⟨u, ?_, h⟩⟩
  · refine (left_inv_eq_right_inv ?_ hinv).symm
    rw [h, mul_mul_mul_comm, HahnSeries.single_mul_single, ← map_mul, hu.val_inv_mul, map_one,
      neg_neg, add_neg_cancel, one_mul, mul_one, HahnSeries.single_zero_one]
  · rw [h, h', mul_mul_mul_comm, HahnSeries.single_mul_single, neg_neg, neg_add_cancel, one_mul,
      ← map_mul, HahnSeries.single_zero_one, one_mul] at hinv
    exact .of_mul_eq_one w (HahnSeries.ofPowerSeries_injective (hinv.trans (map_one _).symm))

end LoopChain

/-- **Poles are cut out by finitely many equations.** -/
theorem cutOut_hasPoles (V : FDComod.{u, u} k H) (a : ℤ) {C : Type} (i j : C) :
    CutOut (loopPrestack k H C) {P | LoopChain.hasPoles V a i j P}
      (avoiding (loopPrestack k H C) {P | LoopChain.hasPoles V a i j P}) :=
  cutOut_avoiding fun P => LoopChain.exists_finset_hasPoles V a i j P

/-- **Degrees are cut out by finitely many equations.** -/
theorem cutOut_hasDegree {x : H} (hx : IsGroupLikeElem k x) (a : ℤ) {C : Type} (i j : C) :
    CutOut (loopPrestack k H C) {P | LoopChain.hasDegree x a i j P}
      (avoiding (loopPrestack k H C) {P | LoopChain.hasDegree x a i j P}) := by
  classical
  refine cutOut_avoiding fun P => ?_
  obtain ⟨t, ht⟩ := LoopChain.exists_finset_hasPoles (FDComod.characterObj x hx) a i j P
  obtain ⟨t', ht'⟩ := LoopChain.exists_finset_hasPoles (FDComod.characterObj x hx) (-a) j i P
  refine ⟨t ∪ t', fun Q f => (LoopChain.hasDegree_iff a i j hx).trans ?_⟩
  rw [ht Q f, ht' Q f]
  exact Finset.forall_mem_union.symm

end SatakeTheory.OneLabel
