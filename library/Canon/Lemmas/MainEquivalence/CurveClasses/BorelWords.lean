import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.MainEquivalence.Connected.LoopApproximation
import Canon.Lemmas.MainEquivalence.CurveClasses.BorelApproximation
import Canon.Lemmas.MainEquivalence.CurveClasses.LatticeDivisors
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord
import Canon.MainEquivalence.BorelForm

/-!
# Bundles of equal type differ by root elements

Points of a Borel subgroup at the places of a curve describe a bundle, and the sum of their orders
is its type.  If the types of two bundles differ by a sum of coroots, then the bundles become
trivial on the same two charts, in frames whose transitions differ by a product of root elements.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_ord_tor`: torus points of given orders.
* `HopfAlgebra.CellDatum.BorelForm.exists_word`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H F : Type u} {ι Λ Y : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [AddCommGroup Y] [Field F] [Algebra k F]
  [IsCurveField k F] (D : CellDatum k H ι Λ Y)

/-- **Torus points of given orders** at finitely many places. If the orders are sums of coroots, the
point is a product of root elements. -/
theorem exists_forall_ord_tor {S : Set (Place k F)} (hS : S.Finite) (d : Place k F → Λ →+ ℤ) :
    ∃ t : Multiplicative Λ →* F, (∀ x ∈ S, ∀ χ, ord x (t (ofAdd χ)) = d x χ) ∧
      ((∀ x ∈ S, d x ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)) →
        D.tor t ∈ D.elementary F) := by
  classical
  choose f hf using fun y => exists_forall_ord_eq hS (Pi.single y 1)
  let c (l : Λ →+ ℤ) (u : Fˣ) : Multiplicative Λ →* F := cocharacterPoint l.toIntLinearMap u
  have hc (x y : Place k F) (χ) : ord x (c (d y) (f y) (ofAdd χ)) = d y χ * ord x (f y : F) :=
    (congrArg (ord x) (Units.val_zpow_eq_zpow_val (f y) (d y χ))).trans (ord_zpow x _ _)
  have hs (s : Finset (Place k F)) (x : Place k F) (χ) :
      ord x ((∏ y ∈ s, c (d y) (f y)) (ofAdd χ)) = ∑ y ∈ s, d y χ * ord x (f y : F) := by
    have h0 (t : Multiplicative Λ →* F) : t (ofAdd χ) ≠ 0 := (t.toHomUnits (ofAdd χ)).ne_zero
    induction s using Finset.induction_on with
    | empty => exact ord_one x
    | insert y s hy ih =>
      rw [Finset.prod_insert hy, Finset.sum_insert hy, MonoidHom.mul_apply,
        ord_mul x (h0 _) (h0 _), ih, hc]
  refine ⟨∏ y ∈ hS.toFinset, c (d y) (f y), fun x hx χ => ?_, fun h => ?_⟩
  · rw [hs, Finset.sum_eq_single x (fun y _ hy => by
      rw [hf y x hx, Pi.single_eq_of_ne' hy, mul_zero]) fun h => (h (hS.mem_toFinset.2 hx)).elim,
      hf x x hx, Pi.single_eq_same, mul_one]
  · have hmul (t t' : Multiplicative Λ →* F) (h : D.tor t ∈ D.elementary F)
        (h' : D.tor t' ∈ D.elementary F) : D.tor (t * t') ∈ D.elementary F := by
      rw [tor, torusPoint_mul]
      exact mul_mem h h'
    have hone : D.tor (1 : Multiplicative Λ →* F) ∈ D.elementary F := by
      rw [tor, torusPoint_one]
      exact one_mem _
    refine Finset.prod_induction _ (fun t => D.tor t ∈ D.elementary F) hmul hone fun y hy => ?_
    have hd := h y (hS.mem_toFinset.1 hy)
    generalize f y = u, d y = l at hd ⊢
    induction hd using AddSubgroup.closure_induction with
    | mem l hl =>
      obtain ⟨i, rfl⟩ := hl
      exact D.cotor_mem_elementary i u
    | zero =>
      convert hone
      exact MonoidHom.ext fun χ => by simp [c, cocharacterPoint]
    | add l l' _ _ h h' =>
      convert hmul _ _ h h'
      exact MonoidHom.ext fun χ => by simp [c, cocharacterPoint, zpow_add]
    | neg l _ h =>
      convert inv_mem h using 1
      refine eq_inv_of_mul_eq_one_right ?_
      rw [tor, tor, ← torusPoint_mul, ← torusPoint_one D.torus]
      exact congrArg _ (MonoidHom.ext fun χ => by
        simp [c, cocharacterPoint, mul_inv_cancel₀ (zpow_ne_zero (l χ.toAdd) u.ne_zero)])

omit [IsAlgClosed k] [IsCurveField k F] in
/-- Torus points normalise the subgroups that root points generate. -/
theorem inv_tor_mul_mul_mem_rootSubgroup (t : Multiplicative Λ →* F) {I : Set ι} {g : Points k H F}
    (hg : g ∈ D.rootSubgroup I) : (D.tor t)⁻¹ * g * D.tor t ∈ D.rootSubgroup I := by
  rw [← inv_inv (D.tor t), D.inv_tor, inv_inv]
  refine (Subgroup.closure_le ((D.rootSubgroup I).comap
    (MulAut.conj (D.tor (t.comp invMonoidHom))).toMonoidHom)).2 ?_ hg
  rintro _ ⟨i, hi, r, rfl⟩
  exact (congrArg (· ∈ D.rootSubgroup I) (D.tor_x _ i r)).mpr (D.x_mem_rootSubgroup hi _)

variable {D} [CharZero k] [Algebra.FiniteType k H] {b : D.P.Base}

/-- **Forms over a Borel subgroup of equal type** become regular on the same two charts, where their
transitions differ by a product of root elements, if the coroots span a lattice of finite index. -/
theorem BorelForm.exists_word {β β' : D.BorelForm F b}
    (hQ : (AddSubgroup.closure
      (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)).FiniteIndex)
    (h : β.degree - β'.degree ∈
      AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)) :
    ∃ (z : F) (p : Multiplicative Λ →* F) (g g' : Points k H F) (w : List (ι × F)),
      Transcendental k z ∧ g'⁻¹ * g = D.word w ∧
      (∀ x : Place k F, z⁻¹ ∈ x.ring → β.point x ∈ integralPoints k H x ∧
        (D.tor p)⁻¹ * β'.point x ∈ integralPoints k H x) ∧
      (∀ x : Place k F, z ∈ x.ring → g⁻¹ * β.point x ∈ integralPoints k H x ∧
        (D.tor p * g')⁻¹ * β'.point x ∈ integralPoints k H x) ∧
      ∀ q ∈ w, ∀ x : Place k F, z ∈ x.ring → z⁻¹ ∈ x.ring → q.2 ∈ x.ring := by
  classical
  -- the orders of the torus parts
  let o (β : D.BorelForm F b) (x : Place k F) : Λ →+ ℤ :=
    { toFun χ := ord x (β.torus x (ofAdd χ))
      map_zero' := by simp
      map_add' χ χ' := by
        have h0 (χ) : β.torus x χ ≠ 0 := ((β.torus x).toHomUnits χ).ne_zero
        rw [ofAdd_add, map_mul, ord_mul x (h0 _) (h0 _)] }
  have ho (β : D.BorelForm F b) (x) (hx : β.torus x = 1) : o β x = 0 :=
    AddMonoidHom.ext fun χ => by simp [o, hx]
  let s := β.finite_torus.toFinset ∪ β'.finite_torus.toFinset
  let δ : Place k F →₀ Λ →+ ℤ := Finsupp.onFinset s (fun x => o β' x - o β x) fun x hx => by
    by_contra hs
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
      not_not] at hs
    exact hx (by rw [ho β x hs.1, ho β' x hs.2, sub_zero])
  have hdeg (β₁ : D.BorelForm F b) (h₁ : β₁.finite_torus.toFinset ⊆ s) (χ) :
      β₁.degree χ = -∑ x ∈ s, o β₁ x χ :=
    congrArg Neg.neg (finsum_eq_sum_of_support_subset _ fun x hx => h₁
      (β₁.finite_torus.mem_toFinset.2 fun h => hx (DFunLike.congr_fun (ho β₁ x h) χ)))
  have hδ : δ.sum (fun _ l => l) = β.degree - β'.degree := by
    refine (Finsupp.onFinset_sum _ fun _ => rfl).trans (AddMonoidHom.ext fun χ => ?_)
    rw [AddMonoidHom.sub_apply, hdeg β Finset.subset_union_left, hdeg β' Finset.subset_union_right,
      AddMonoidHom.finsetSum_apply, neg_sub_neg, ← Finset.sum_sub_distrib]
    rfl
  obtain ⟨p, d, hd, hp⟩ := exists_eq_add_principal hQ (D := δ) (hδ ▸ h)
  -- the places where something is not trivial, and one more
  obtain ⟨z₀, hz₀⟩ := exists_transcendental (k := k) (K := F)
  obtain ⟨x₀, -⟩ := exists_notMem_ring hz₀
  let S : Set (Place k F) := {x | β.unipotent x ≠ 1} ∪ {x | β'.unipotent x ≠ 1} ∪ s ∪
    {x | ∃ a, (D.tor p).toAlgHom a ∉ x.ring} ∪ {x₀}
  have hS : S.Finite := (((β.finite_unipotent.union β'.finite_unipotent).union s.finite_toSet).union
    (finite_setOf_exists_notMem (D.tor p).toAlgHom)).union (Set.finite_singleton x₀)
  have hS' (x : Place k F) (hx : x ∉ S) :
      β.point x = 1 ∧ β'.point x = 1 ∧ D.tor p ∈ integralPoints k H x := by
    simp only [S, s, Set.mem_union, Set.mem_ofPred_eq, Finset.coe_union, Set.Finite.coe_toFinset,
      not_or, not_not, not_exists] at hx
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩, -⟩ := hx
    have h : D.tor (1 : Multiplicative Λ →* F) = 1 := torusPoint_one _
    exact ⟨by rw [BorelForm.point, h₁, h₃, h, mul_one], by rw [BorelForm.point, h₂, h₄, h, mul_one],
      mem_integralPoints_of_forall h₅⟩
  obtain ⟨t, ht, -⟩ := D.exists_forall_ord_tor hS (o β)
  obtain ⟨u, hu, hu'⟩ := D.exists_forall_ord_tor hS d
  obtain ⟨m, hm, hmS⟩ := D.exists_forall_inv_mul_mem_integralPoints hS {i | b.IsPos i}
    β.unipotent_mem (τ := β.torus) (t := t) ht
  obtain ⟨m', hm', hmS'⟩ := D.exists_forall_inv_mul_mem_integralPoints hS {i | b.IsPos i}
    (v := fun x => (D.tor p)⁻¹ * β'.unipotent x * D.tor p)
    (fun x => D.inv_tor_mul_mul_mem_rootSubgroup p (β'.unipotent_mem x))
    (τ := fun x => p.comp invMonoidHom * β'.torus x) (t := t * u) fun x hx χ => by
      have h0 (t : Multiplicative Λ →* F) : t χ ≠ 0 := (t.toHomUnits χ).ne_zero
      have hi : p χ⁻¹ = (p χ)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
      have h₁ : o β' x χ.toAdd - o β x χ.toAdd = _ := hp x χ.toAdd
      have h₂ : o β' x χ.toAdd = ord x (β'.torus x χ) := rfl
      have h₃ : ord x (t χ) = o β x χ.toAdd := ht x hx χ.toAdd
      have h₄ : ord x (u χ) = d x χ.toAdd := hu x hx χ.toAdd
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, ord_mul x (h0 _) (h0 _),
        ord_mul x (h0 _) (h0 _), MonoidHom.comp_apply, invMonoidHom_apply, hi, ord_inv]
      rw [ofAdd_toAdd] at h₁
      omega
  have htu : D.tor (t * u) = D.tor t * D.tor u := torusPoint_mul _ _ _
  have he : (m' * D.tor (t * u))⁻¹ * (m * D.tor t) ∈ D.elementary F := by
    have h₁ := D.inv_tor_mul_mul_mem_rootSubgroup t (mul_mem (inv_mem hm') hm)
    have h₂ : (D.rootSubgroup {i | b.IsPos i} : Subgroup (Points k H F)) ≤ D.elementary F :=
      Subgroup.closure_mono fun _ ⟨i, _, r, h⟩ => ⟨i, r, h⟩
    convert mul_mem (inv_mem (hu' fun x _ => hd x)) (h₂ h₁) using 1
    rw [htu]
    group
  obtain ⟨w, hw⟩ := D.exists_word_eq he
  let B : Set (Place k F) := {x | ∃ a, (m * D.tor t).toAlgHom a ∉ x.ring} ∪
    {x | ∃ a, (m' * D.tor (t * u)).toAlgHom a ∉ x.ring} ∪ {x | ∃ q ∈ w, q.2 ∉ x.ring}
  have hB : B.Finite := ((finite_setOf_exists_notMem _).union (finite_setOf_exists_notMem _)).union
    ((w.finite_toSet.biUnion fun q _ => finite_setOf_notMem (k := k) q.2).subset
      fun x ⟨q, hq, hx⟩ => Set.mem_biUnion (show q ∈ {q | q ∈ w} from hq) hx)
  obtain ⟨z, hz⟩ := exists_forall_ord_eq (hS.union hB) fun x => if x ∈ S then 1 else -1
  have hz₁ (x : Place k F) (hx : (z : F)⁻¹ ∈ x.ring) : x ∉ S := fun hxS => by
    have h₁ := hz x (Or.inl hxS)
    have h₂ := (mem_ring_iff x (inv_ne_zero z.ne_zero)).1 hx
    rw [ord_inv, h₁, if_pos hxS] at h₂
    omega
  have hz₂ (x : Place k F) (hx : (z : F) ∈ x.ring) (hxS : x ∉ S) : x ∉ B := fun hxB => by
    have h₁ := hz x (Or.inr hxB)
    have h₂ := (mem_ring_iff x z.ne_zero).1 hx
    rw [h₁, if_neg hxS] at h₂
    omega
  refine ⟨z, p, m * D.tor t, m' * D.tor (t * u), w, ?_, hw.symm, fun x hx => ?_, fun x hx => ?_,
    fun q hq x hx hx' => by_contra fun h => hz₂ x hx (hz₁ x hx') (Or.inr ⟨q, hq, h⟩)⟩
  · exact fun h => IsAffineSet.transcendental_of_notMem (fun h' => hz₁ x₀ h' (Or.inr rfl)) h.inv
  · obtain ⟨h₁, h₂, h₃⟩ := hS' x (hz₁ x hx)
    rw [h₁, h₂, mul_one]
    exact ⟨one_mem _, inv_mem h₃⟩
  · by_cases hxS : x ∈ S
    · refine ⟨hmS x hxS, ?_⟩
      convert hmS' x hxS using 1
      rw [show D.tor (p.comp invMonoidHom * β'.torus x) = D.tor _ * D.tor _ from
        torusPoint_mul D.torus _ _, ← D.inv_tor, BorelForm.point]
      group
    · obtain ⟨h₁, h₂, h₃⟩ := hS' x hxS
      have h := hz₂ x hx hxS
      simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
      rw [h₁, h₂, mul_one, mul_one]
      exact ⟨inv_mem (mem_integralPoints_of_forall h.1.1),
        inv_mem (mul_mem h₃ (mem_integralPoints_of_forall h.1.2))⟩

end HopfAlgebra.CellDatum
