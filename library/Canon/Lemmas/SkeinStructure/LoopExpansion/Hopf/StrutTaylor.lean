import Canon.Lemmas.Jacobi.Wheeling.StrutWheeling
import Canon.Lemmas.Jacobi.Wheeling.RootSite
import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp

/-!
# Taylor's formula on struts between two colours

A combination `c` of open diagrams with `j` legs acts through the colour `x` on `n` struts from
the colour `z` to `x` by gluing its legs to `j` of the struts, in `n (n - 1) ⋯ (n - j + 1)` ways,
which moves them to `z`. The proof doubles `x` into `x` and a spare colour, at which `c` is
paired with the struts.

## Main results

* `SkeinStructure.LoopExpansion.diffOp_struts`: the value of the operator.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace
open Jacobi.TangleDiagram (struts)

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}

omit [CharZero k] in
/-- Parallel struts in more sites. -/
theorem embedSites_struts {T : Type} [DecidableEq T] {κT : T → SiteKind} {e : T → S}
    {r : S → Option T} (h : Function.IsPartialInv e r) (hκ : ∀ t, κ (e t) = κT t) {z x : T}
    (hzx : z ≠ x) (n : ℕ) :
    embedSites k κT κ h hκ (of k κT (struts z x hzx n)) =
      of k κ (struts (e z) (e x) (h.injective.ne hzx) n) := by
  rw [embedSites_of]
  refine of_iso (TangleDiagram.Iso.of_sameLegs rfl (fun s => SiteKind.SameLegs.of_eq _ ?_) ..)
  change ((struts z x hzx n).embedSites h).legs s =
    (struts (e z) (e x) (h.injective.ne hzx) n).legs s
  cases hs : r s with
  | none =>
    have hne : ∀ t, s ≠ e t := fun t ht => by rw [ht, (h t (e t)).2 rfl] at hs; exact nomatch hs
    exact (TangleDiagram.embedSites_legs_of_eq_none _ h hs).trans
      (TangleDiagram.struts_legs_of_ne _ _ _ n (hne z) (hne x)).symm
  | some t =>
    obtain rfl : e t = s := (h t s).1 hs
    refine (TangleDiagram.embedSites_legs_apply _ h t).trans ?_
    by_cases h1 : t = z
    · subst h1
      exact (TangleDiagram.struts_legs_left _ _ _ n).trans
        (TangleDiagram.struts_legs_left _ _ _ n).symm
    · by_cases h2 : t = x
      · subst h2
        exact (TangleDiagram.struts_legs_right _ _ _ n).trans
          (TangleDiagram.struts_legs_right _ _ _ n).symm
      · exact (TangleDiagram.struts_legs_of_ne _ _ _ n h1 h2).trans
          (TangleDiagram.struts_legs_of_ne _ _ _ n (h.injective.ne h1) (h.injective.ne h2)).symm

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The value of the operator, given a spare colour. -/
theorem diffOp_struts_of_spare {z x t : S} (hz : κ z = SiteKind.asterisk)
    (hx : κ x = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) (hzx : z ≠ x) (hzt : z ≠ t)
    (hxt : x ≠ t) {c : OpenSpace k} {j : ℕ} (hc : c ∈ OpenSpace.balancedPart k j) (n : ℕ) :
    diffOp k x (Or.inl hx) c (of k κ (struts z x hzx n)) =
      (n.descFactorial j : k) • (of k κ (struts z x hzx (n - j)) * colourHom k κ z hz c) := by
  have hA : ∀ m, legFree κ t (Or.inl ht) (of k κ (struts z x hzx m)) =
      of k κ (struts z x hzx m) := fun m =>
    legFree_of_of_legs_eq_nil κ t (Or.inl ht)
      (TangleDiagram.struts_legs_of_ne z x hzx m hzt.symm hxt.symm)
  have hcomm : Commute (of k κ (struts z t hzt 1)) (of k κ (struts z x hzx 1)) :=
    (mul_comm_of_mem_freeLegged (Submodule.subset_span
      ⟨struts z t hzt 1, fun s hs => TangleDiagram.struts_legs_of_ne z t hzt 1
        (fun h => by subst h; exact absurd (hz.symm.trans hs) (by decide))
        (fun h => by subst h; exact absurd (ht.symm.trans hs) (by decide)), rfl⟩) _)
  rw [← hA n, ← legFree_diffOp_doubling κ hx ht c, hA n, of_struts_eq_pow,
    ← doublingAlgHom_apply, map_pow, doublingAlgHom_apply,
    doubling_of_struts κ x t hx ht hzx hzt hxt, add_comm, hcomm.add_pow, map_sum, map_sum]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      legFree κ t (Or.inl ht) (diffOp k t (Or.inl ht) c
        (of k κ (struts z t hzt 1) ^ m * of k κ (struts z x hzx 1) ^ (n - m) *
          (n.choose m : ℕ))) =
      if m = j then ((n.choose m * m.factorial : ℕ) : k) •
        (of k κ (struts z x hzx (n - m)) * colourHom k κ z hz c) else 0 := by
    intro m _
    rw [← nsmul_eq_mul', map_nsmul, map_nsmul, ← of_struts_eq_pow, ← of_struts_eq_pow,
      diffOp_mul_of_legFree_eq κ t (Or.inl ht) _ _ (hA _), legFree_mul, hA,
      legFree_diffOp_struts_of_mem_balancedPart k κ hzt hz ht hc m]
    split_ifs with h
    · rw [smul_mul_assoc, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hz _), Nat.cast_mul]
    · rw [zero_mul, smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hj
  · rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hj), Nat.cast_zero, zero_smul]

/-- **Taylor's formula on struts.** A combination `c` of open diagrams with `j` legs sends `n`
struts from `z` to `x`, at `x`, to `n (n - 1) ⋯ (n - j + 1)` times `n - j` struts times `c` at
`z`. -/
theorem diffOp_struts {z x : S} (hz : κ z = SiteKind.asterisk) (hx : κ x = SiteKind.asterisk)
    (hzx : z ≠ x) {c : OpenSpace k} {j : ℕ} (hc : c ∈ OpenSpace.balancedPart k j) (n : ℕ) :
    diffOp k x (Or.inl hx) c (of k κ (struts z x hzx n)) =
      (n.descFactorial j : k) • (of k κ (struts z x hzx (n - j)) * colourHom k κ z hz c) := by
  have : Fact (∀ o, rootKinds κ o = SiteKind.interval ∨ rootKinds κ o = SiteKind.asterisk) :=
    ⟨fun o => o.rec (Or.inr (rootKinds_none κ)) fun s =>
      (rootKinds_some κ s).symm ▸ hκ.out s⟩
  have h : Function.IsPartialInv (some : S → Option S) id := fun s o => eq_comm
  have hk : ∀ s, rootKinds κ (some s) = κ s := rootKinds_some κ
  have h1 : embedSites k κ (rootKinds κ) h hk 1 = 1 :=
    (embedSites_of k κ (rootKinds κ) h hk _).trans
      (of_iso (k := k) (TangleDiagram.iso_embedSites_empty (rootKinds κ) h))
  refine embedSites_injective k κ (rootKinds κ) hk h ?_
  rw [embedSites_diffOp k κ (rootKinds κ) h hk x (Or.inl hx)
      (Or.inl ((hk x).trans hx)), embedSites_struts h hk hzx, map_smul,
    embedSites_mul k κ (rootKinds κ) h hk, embedSites_struts h hk hzx,
    diffOp_struts_of_spare ((hk z).trans hz) ((hk x).trans hx) (rootKinds_none κ)
      (h.injective.ne hzx) (Option.some_ne_none z) (Option.some_ne_none x) hc,
    colourHom_apply, colourHom_apply,
    embedSites_union k κ (rootKinds κ) h hk z (Or.inl hz) (Or.inl ((hk z).trans hz)), h1]

end SkeinStructure.LoopExpansion
