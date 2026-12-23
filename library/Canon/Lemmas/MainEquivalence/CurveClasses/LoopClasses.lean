import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Classes

/-!
# The class of a loop modulo coroots

A loop in a split reductive group is an element of the unipotent radical of a Borel subgroup, a
translation and an arc multiplied in this order. The class of the translation modulo coroots is a
homomorphism on the group of loops.

## Main results

* `HopfAlgebra.CellDatum.exists_loopClass`
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u v w

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (2 : k)] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {ι : Type v} {X : Type u} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X] (hsurj : Function.Surjective D.torus)

include hsurj

/-- Multiplication by an arc on the left keeps the class of a loop modulo coroots. -/
theorem sub_mem_corootLattice_of_arc_mul {c g : LoopGroup k H k}
    (hc : c ∈ (ArcGroup.toLoopGroup k H k).range) {y z : Y} (hg : g ∈ D.semiOrbit b y)
    (hcg : c * g ∈ D.semiOrbit b z) : z - y ∈ b.corootLattice := by
  obtain ⟨n, hn, V, -⟩ := exists_weightRep D.torus
  have : NeZero n := ⟨hn.ne'⟩
  let p (x : Y) : Prop := x - y ∈ b.corootLattice
  have hp (x x' : Y) (h : x' - x ∈ b.corootLattice) (hx : p x) : p x' := by
    simpa [p] using add_mem h hx
  refine (V.mem_classSet_iff b hsurj hp hcg).1 ?_
  have hK : ∀ c ∈ Submonoid.closure (((D.iwahoriDatum b).I : Set (LoopGroup k H k)) ∪
      {s | ∃ j ∈ b.support, s = ((D.iwahoriDatum b).rep j)⁻¹}),
      ∀ g ∈ D.classSet b p, c * g ∈ D.classSet b p := by
    intro c hc
    induction hc using Submonoid.closure_induction with
    | mem c hc =>
      rintro g ⟨x, hx, hg⟩
      rcases hc with hc | ⟨j, hj, rfl⟩
      · obtain ⟨i, hi, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg
        exact ⟨x, hx, DoubleCoset.mem_doubleCoset.2 ⟨c * i, mul_mem hc hi, l, hl, by
          simp only [mul_assoc]⟩⟩
      · rcases (D.iwahoriDatum b).wall_mul_mem_cell (.inl ⟨j, hj, rfl⟩)
          ((D.iwahoriDatum b).movesBy_rep_inv j) hg with h | h
        · refine ⟨_, hp _ _ ?_ hx, h⟩
          rw [RootPairing.coreflection_apply, sub_sub_cancel_left]
          exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        · exact ⟨x, hx, h⟩
    | one => simp
    | mul c c' _ _ h h' => exact fun g hg => mul_assoc c c' g ▸ h _ (h' g hg)
  exact hK c ((D.iwahoriDatum b).K_le_closure hc) g
    ((V.mem_classSet_iff b hsurj hp hg).2 (by simp [p]))

include b in
/-- **The class of a loop modulo coroots**: a homomorphism to the coweights modulo coroots that is
trivial on arcs and on root elements. -/
theorem exists_loopClass : ∃ κ : LoopGroup k H k →* Multiplicative ((X →+ ℤ) ⧸
      AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)),
    (∀ c ∈ (ArcGroup.toLoopGroup k H k).range, κ c = 1) ∧ (∀ i r, κ (D.x i r) = 1) ∧
      ∀ y, κ (D.tpow (ofAdd y)) = ofAdd ↑(D.P.toLinearMap.flip y).toAddMonoidHom := by
  set N := AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)
  let ev : Y →+ X →+ ℤ :=
    { toFun y := (D.P.toLinearMap.flip y).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' y z := by ext; simp }
  let q : Y →+ (X →+ ℤ) ⧸ N := (QuotientAddGroup.mk' N).comp ev
  have hq {y z : Y} (h : z - y ∈ b.corootLattice) : q z = q y := by
    rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    have h' : b.corootLattice.toAddSubgroup ≤ N.comap ev := by
      rw [RootPairing.Base.corootLattice, Submodule.span_int_eq_addSubgroupClosure]
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    exact h' h
  have hex (g : LoopGroup k H k) : ∃ y, g ∈ D.semiOrbit b y := by
    obtain ⟨u, hu, y, h, hg⟩ := D.exists_loopUnipotent_mul b g
    exact ⟨y, u, hu, _, ⟨h, rfl⟩, hg⟩
  choose y hy using hex
  have key {g : LoopGroup k H k} {z : Y} (h : g ∈ D.semiOrbit b z) : y g = z :=
    D.semiOrbit_unique b hsurj (hy g) h
  let κ : LoopGroup k H k →* Multiplicative ((X →+ ℤ) ⧸ N) :=
    MonoidHom.mk' (fun g ↦ ofAdd (q (y g))) fun g h ↦ by
      obtain ⟨u, hu, c, hc, hg⟩ := hy g
      obtain ⟨u', hu', c', hc', hch⟩ := hy (c * h)
      have h₁ : g * h ∈ D.semiOrbit b (y g + y (c * h)) := by
        refine ⟨u * (D.tpow (ofAdd (y g)) * u' * (D.tpow (ofAdd (y g)))⁻¹),
          mul_mem hu (D.tpow_loopUnipotent b _ hu'), c', hc', ?_⟩
        conv_lhs => rw [hg, mul_assoc, hch]
        rw [ofAdd_add, map_mul]
        group
      rw [key h₁, map_add, hq (D.sub_mem_corootLattice_of_arc_mul b hsurj hc (hy h) (hy (c * h)))]
      rfl
  have hκ {g : LoopGroup k H k} {z : Y} (h : g ∈ D.semiOrbit b z) : κ g = ofAdd (q z) :=
    congrArg (fun z ↦ ofAdd (q z)) (key h)
  have harc (c) (hc : c ∈ (ArcGroup.toLoopGroup k H k).range) : κ c = 1 := by
    refine (hκ (z := 0) ⟨1, one_mem _, c, hc, by simp⟩).trans ?_
    rw [map_zero, ofAdd_zero]
  refine ⟨κ, harc, fun i r ↦ ?_, fun z ↦ hκ ⟨1, one_mem _, 1, one_mem _, by simp⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r ∈ degreeGE (-n : ℤ) :=
    ⟨r.order.natAbs, fun m hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have h := D.tpow_loopRoot (n • D.P.coroot i) (D.x_mem_loopRoot (i := i) hn)
  have h' := harc _ (D.loopRoot_le_range ?_ h)
  · rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h'
  · rw [map_nsmul, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same]
    simp
    omega

end HopfAlgebra.CellDatum

end
