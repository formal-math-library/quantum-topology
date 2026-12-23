import Canon.Lemmas.MainEquivalence.Reduced.SimpleMove
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix

/-!
# Reduction theory on a curve

Families of points of a Borel subgroup at the places of a curve that are joined by a point of the
group over the field of functions have related degrees: the degree of the highest weight of a
representation in one family is at most that of some weight in the other. So the highest degrees are
bounded among the families joined to a given one, and in some of these the degrees of the simple
roots are at least minus twice the genus.

## Main results

* `HopfAlgebra.CellDatum.BorelForm.Joined.exists_degree_le`
* `HopfAlgebra.CellDatum.BorelForm.exists_joined_forall_le_degree`
-/

noncomputable section

universe u

open AlgebraicSet CurveField
open Multiplicative (ofAdd)

namespace HopfAlgebra

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]

/-- The matrix of an integral point has integral entries. -/
theorem pointMatrix_apply_mem_ring {n : ℕ} (c : Fin n → Fin n → H) {x : Place k F}
    {g : Points k H F} (hg : g ∈ integralPoints k H x) (p q : Fin n) :
    CellDatum.pointMatrix c g p q ∈ x.ring := by
  obtain ⟨g, rfl⟩ := hg
  exact (g.val.ofConv (c p q)).2

namespace CellDatum.BorelForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}
  {β β' : D.BorelForm F b} [IsAlgClosed k] [IsCurveField k F]

/-- **The highest degree is bounded** by the degrees of the weights in a joined family. -/
theorem Joined.exists_degree_le (h : β.Joined β') {n : ℕ} {c : Fin n → Fin n → H} {χ : Fin n → X}
    (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {e : Fin n}
    (he : ∀ p, D.P.toLinearMap (χ p) r ≤ D.P.toLinearMap (χ e) r) :
    ∃ q, β'.degree (χ e) ≤ β.degree (χ q) := by
  classical
  obtain ⟨g, hg⟩ := h
  -- the highest vector of the second family in the first
  let w (q : Fin n) : F := pointMatrix c g⁻¹ q e
  obtain ⟨q, hq, hmin⟩ := (Finset.univ.filter fun q ↦ w q ≠ 0).exists_min_image
    (fun q ↦ D.P.toLinearMap (χ q) r) (by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
      have h1 : pointMatrix c (g * g⁻¹) e e = 0 := by
        rw [pointMatrix_mul hc, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [show pointMatrix c g⁻¹ l e = 0 from not_not.1 (hn (Finset.mem_univ l)), mul_zero]
      rw [mul_inv_cancel, pointMatrix_one hc, Matrix.one_apply_eq] at h1
      exact one_ne_zero h1)
  replace hq : w q ≠ 0 := (Finset.mem_filter.1 hq).2
  refine ⟨q, ?_⟩
  have h0 (t : Multiplicative X →* F) (y : X) : t (ofAdd y) ≠ 0 :=
    (t.toHomUnits (ofAdd y)).ne_zero
  have key (x : Place k F) : ord x (β.torus x (ofAdd (χ q))) ≤
      ord x (w q) + ord x (β'.torus x (ofAdd (χ e))) := by
    have hy := inv_mem (hg x)
    set y := ((β'.point x)⁻¹ * g * β.point x)⁻¹ with hy'
    have h1 : D.tor (β.torus x) * y =
        (β.unipotent x)⁻¹ * (g⁻¹ * (β'.unipotent x * D.tor (β'.torus x))) := by
      rw [hy', BorelForm.point, BorelForm.point]
      group
    have h2 (l : Fin n) : (pointMatrix c g⁻¹ *
        (pointMatrix c (β'.unipotent x) * pointMatrix c (D.tor (β'.torus x)))) l e =
          w l * β'.torus x (ofAdd (χ e)) := by
      rw [D.pointMatrix_tor hχ, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_apply,
        Finset.sum_congr rfl fun s _ ↦ by
          rw [D.pointMatrix_apply_of_le hχ hc hr (β'.unipotent_mem x) (he s)],
        ← Matrix.mul_apply, Matrix.mul_one]
    have h3 (l : Fin n) : pointMatrix c (β.unipotent x)⁻¹ q l * (w l * β'.torus x (ofAdd (χ e))) =
        (1 : Matrix (Fin n) (Fin n) F) q l * (w l * β'.torus x (ofAdd (χ e))) := by
      by_cases hl : w l = 0
      · rw [hl, zero_mul, mul_zero, mul_zero]
      · rw [D.pointMatrix_apply_of_le hχ hc hr (inv_mem (β.unipotent_mem x))
          (hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩))]
    have h4 := congrArg (fun g ↦ pointMatrix c g q e) h1
    simp only [pointMatrix_mul hc, D.pointMatrix_tor hχ (β.torus x), Matrix.diagonal_mul] at h4
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ ↦ (congrArg _ (h2 l)).trans (h3 l)] at h4
    have h5 : β.torus x (ofAdd (χ q)) * pointMatrix c y q e = w q * β'.torus x (ofAdd (χ e)) :=
      h4.trans (by simp [Matrix.one_apply])
    have h6 : pointMatrix c y q e ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at h5
      exact mul_ne_zero hq (h0 _ _) h5.symm
    have h7 := (mem_ring_iff x h6).1 (pointMatrix_apply_mem_ring c hy q e)
    have h8 := congrArg (ord x) h5
    rw [ord_mul x (h0 _ _) h6, ord_mul x hq (h0 _ _)] at h8
    omega
  have hfin (β : D.BorelForm F b) (y : X) :
      (Function.support fun x ↦ ord x (β.torus x (ofAdd y))).Finite :=
    β.finite_torus.subset fun x hx h ↦ hx (by simp [h])
  have h1 := finsum_le_finsum' (hfin β (χ q))
    (((finite_setOf_ord_ne_zero (w q)).union (hfin β' (χ e))).subset
      (Function.support_add (fun x ↦ ord x (w q)) _)) key
  rw [finsum_add_distrib (finite_setOf_ord_ne_zero (w q)) (hfin β' (χ e)),
    finsum_ord_eq_zero, zero_add] at h1
  exact neg_le_neg h1

end CellDatum.BorelForm

namespace CellDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- The first weight of a fundamental representation is the highest. -/
theorem FundamentalRep.toLinearMap_weight_le {i : ι} {n : ℕ} (V : D.FundamentalRep b i n) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) (p : Fin (n + 1)) :
    D.P.toLinearMap (V.weight p) r ≤ D.P.toLinearMap (V.weight 0) r := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact le_rfl
  · obtain ⟨m, -, hm⟩ := V.exists_eq_add p hp
    rw [hm, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦ ?_)
    rw [map_nsmul, LinearMap.smul_apply]
    exact nsmul_nonneg (hr j (RootPairing.Base.isPos_of_mem_support hj)).le _

namespace BorelForm

theorem Joined.refl (β : D.BorelForm F b) : β.Joined β :=
  ⟨1, fun x ↦ by rw [mul_one, inv_mul_cancel]; exact one_mem _⟩

theorem Joined.trans {β β' β'' : D.BorelForm F b} (h : β.Joined β') (h' : β'.Joined β'') :
    β.Joined β'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g' * g, fun x ↦ ?_⟩
  convert mul_mem (hg' x) (hg x) using 1
  group

variable [Finite ι] [D.P.IsReduced] [IsAlgClosed k] [IsCurveField k F]

/-- **Reduction theory**: a torsor on a curve has a Borel form in which the degrees of the simple
roots are bounded below. -/
theorem exists_joined_forall_le_degree
    (hV : ∀ i ∈ b.support, ∃ n, Nonempty (D.FundamentalRep b i n)) (β : D.BorelForm F b) :
    ∃ β', β.Joined β' ∧ ∀ i ∈ b.support, -(2 * genus k F : ℤ) ≤ β'.degree (D.P.root i) := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  choose n V using fun i : b.support ↦ hV i i.2
  replace V i := (V i).some
  -- the sum of the highest degrees is bounded
  have hbdd (i : b.support) : ∃ M : ℤ, ∀ β', β.Joined β' → β'.degree ((V i).weight 0) ≤ M := by
    obtain ⟨q, hq⟩ := Finite.exists_max fun q ↦ β.degree ((V i).weight q)
    refine ⟨β.degree ((V i).weight q), fun β' h ↦ ?_⟩
    obtain ⟨p, hp⟩ := h.exists_degree_le (V i).isComatrix (V i).torus_c hr
      ((V i).toLinearMap_weight_le hr)
    exact hp.trans (hq p)
  choose M hM using hbdd
  obtain ⟨z, ⟨β', hβ, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z ↦ ∃ β', β.Joined β' ∧ ∑ i, β'.degree ((V i).weight 0) = z)
    ⟨∑ i, M i, by rintro _ ⟨β', h, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ hM i β' h⟩
    ⟨_, β, .refl β, rfl⟩
  refine ⟨β', hβ, fun i hi ↦ ?_⟩
  by_contra! hn
  obtain ⟨β'', m, hm, h, hdeg⟩ := β'.exists_degree_eq_add hi hn
  have h1 := hmax _ ⟨β'', hβ.trans h, rfl⟩
  simp only [hdeg, Finset.sum_add_distrib] at h1
  have h2 : ∑ j : b.support, D.P.coroot' i ((V j).weight 0) * m =
      D.P.coroot' i ((V ⟨i, hi⟩).weight 0) * m :=
    Finset.sum_eq_single _ (fun j _ hj ↦ by
      rw [(V j).coroot'_eq_zero i hi fun h ↦ hj (Subtype.ext h.symm), zero_mul])
      fun h ↦ absurd (Finset.mem_univ _) h
  have h3 : 0 < D.P.coroot' i ((V ⟨i, hi⟩).weight 0) * m := mul_pos (V ⟨i, hi⟩).coroot'_pos hm
  omega

end BorelForm

end CellDatum

end HopfAlgebra

end
