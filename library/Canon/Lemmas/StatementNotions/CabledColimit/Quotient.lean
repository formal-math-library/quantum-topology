/-
The colimit of the cables as a quotient of their direct sum.
-/
import Canon.StatementNotions.CabledColimit

/-!
# The colimit of the cables as a quotient

Permutations of the parallels and dotted annuli keep the bidegree of a class after the shift by the
number of parallels.  So the quotient of the sum over the cables by these maps is the direct sum of
its parts of one bidegree, which is the colimit.

## Main results

* `Supplements.exists_cabledColimit_equiv_quotient`: the colimit is the quotient.
* `Supplements.gradedPiece_eq_span`: the bidegrees of the colimit are spanned by classes of cables.
-/

open scoped Manifold DirectSum
open Metric Lasagna StatementNotions StatementNotions.CabledColimit

noncomputable section

namespace Supplements

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {α : Fin m → ℤ}

/-- The shift makes up for a dotted annulus: this raises the quantum degree by `2` and adds two
parallels. -/
theorem shiftedDegree_addPair (c : (Fin m → ℕ) × (Fin m → ℕ)) (d : ℤ × ℤ) (i : Fin m) :
    shiftedDegree (c.1 + Pi.single i 1, c.2 + Pi.single i 1) (d + (0, 2)) = shiftedDegree c d := by
  have h : ∀ b : Fin m → ℕ, ∑ j, (((b + Pi.single i 1 : Fin m → ℕ) j : ℕ) : ℤ) =
      ∑ j, (b j : ℤ) + 1 := fun b => by
    simp [Finset.sum_add_distrib, Pi.single_apply]
  simp only [shiftedDegree, Finset.sum_add_distrib, h]
  exact Prod.ext (by simp) (by simp; ring)

variable {k : Type} [Field k] {K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}}

/-- Taking classes is linear. -/
theorem isLinearMap_mk (c : Multiplicity α) (d : ℤ × ℤ) :
    IsLinearMap k fun v : K.1.space (cable T c.1) d => (mk c.1 c.2 d v : CabledColimit K T α) :=
  ((DirectSum.lof k (ℤ × ℤ) (cabledColimitPart K T α ·) (shiftedDegree c.1 d)).comp
    ((Submodule.mkQ _).comp ((DirectSum.lof k (Multiplicity α × (ℤ × ℤ))
      (fun q => K.1.space (cable T q.1.1) q.2) (c, d)).codRestrict _ fun v =>
        Submodule.subset_span ⟨c, d, v, rfl, rfl⟩))).isLinear

/-- A relator between two classes of the same bidegree identifies them in the colimit. -/
theorem mk_eq_mk_of_relator {c c' : Multiplicity α} {d d' : ℤ × ℤ} {v : K.1.space (cable T c.1) d}
    {v' : K.1.space (cable T c'.1) d'} (h : shiftedDegree c.1 d = shiftedDegree c'.1 d')
    (hv : cableClass K.1 T c d v - cableClass K.1 T c' d' v' ∈
      relators K.1 T α (fun _ => IsStrandPermutation K T) fun _ => IsPairInsertion K T) :
    (mk c.1 c.2 d v : CabledColimit K T α) = mk c'.1 c'.2 d' v' := by
  have key : ∀ {p q : ℤ × ℤ} (_ : p = q) (x : cableSumPart K T α p) (y : cableSumPart K T α q),
      x.1 - y.1 ∈ relators K.1 T α (fun _ => IsStrandPermutation K T)
        (fun _ => IsPairInsertion K T) →
      DirectSum.of (cabledColimitPart K T α ·) p (Submodule.Quotient.mk x) =
        DirectSum.of (cabledColimitPart K T α ·) q (Submodule.Quotient.mk y) := by
    rintro p _ rfl x y hxy
    exact congrArg _ ((Submodule.Quotient.eq _).2 (Submodule.subset_span hxy))
  exact key h _ _ hv

/-- **Without its bidegrees the colimit is a quotient**: the direct sum of the homologies of the
cables modulo the permutations of the parallels and the dotted annuli. -/
theorem exists_cabledColimit_equiv_quotient :
    ∃ e : CabledColimit K T α ≃ₗ[k] CableSum K.1 T α ⧸
        Submodule.span k (relators K.1 T α (fun _ => IsStrandPermutation K T)
          fun _ => IsPairInsertion K T),
      ∀ c hc d v, e (mk c hc d v) = Submodule.Quotient.mk (cableClass K.1 T ⟨c, hc⟩ d v) := by
  -- every part is mapped to the quotient
  let F : CabledColimit K T α →ₗ[k] CableSum K.1 T α ⧸ Submodule.span k
      (relators K.1 T α (fun _ => IsStrandPermutation K T) fun _ => IsPairInsertion K T) :=
    DirectSum.toModule k (ℤ × ℤ) _ fun p => Submodule.mapQ _ _ (cableSumPart K T α p).subtype
      (Submodule.span_le.2 fun _ hr => Submodule.subset_span hr)
  have hF : ∀ c hc d v, F (mk c hc d v) = Submodule.Quotient.mk (cableClass K.1 T ⟨c, hc⟩ d v) :=
    fun c hc d v => DirectSum.toModule_lof k _ _
  -- every class of a cable is mapped to the colimit
  let g (q : Multiplicity α × (ℤ × ℤ)) : K.1.space (cable T q.1.1) q.2 →ₗ[k] CabledColimit K T α :=
    (isLinearMap_mk q.1 q.2).mk'
  let G : CableSum K.1 T α →ₗ[k] CabledColimit K T α := DirectSum.toModule k _ _ g
  have hG : ∀ (c : Multiplicity α) d v, G (cableClass K.1 T c d v) = mk c.1 c.2 d v := fun c d v =>
    DirectSum.toModule_lof (φ := g) k (c, d) v
  have hR : Submodule.span k (relators K.1 T α (fun _ => IsStrandPermutation K T)
      fun _ => IsPairInsertion K T) ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 fun r hr => LinearMap.mem_ker.2 ?_
    rcases id hr with ⟨c, σ, f, -, d, v, rfl⟩ | ⟨c, i, φ, -, d, v, rfl⟩
    · exact (map_sub _ _ _).trans (sub_eq_zero.2 ((hG c d v).trans
        ((mk_eq_mk_of_relator rfl hr).trans (hG c d _).symm)))
    · have h := mk_eq_mk_of_relator (c' := c.addPair i) (d' := d + (0, 2)) (v' := φ d v)
        (shiftedDegree_addPair c.1 d i).symm hr
      exact (map_sub _ _ _).trans (sub_eq_zero.2 ((hG c d v).trans
        (h.trans (hG (c.addPair i) _ _).symm)))
  refine ⟨.ofLinearMap F (Submodule.liftQ _ G hR) (Submodule.linearMap_qext _
    (DirectSum.linearMap_ext k fun q => LinearMap.ext fun v =>
      (congrArg F (hG q.1 q.2 v)).trans (hF q.1.1 q.1.2 q.2 v))) (DirectSum.linearMap_ext k fun p =>
    Submodule.linearMap_qext _ (LinearMap.ext_on Submodule.span_span_coe_preimage ?_)), hF⟩
  rintro ⟨_, _⟩ ⟨c, d, v, rfl, rfl⟩
  exact (congrArg (Submodule.liftQ _ G hR) (hF c.1 c.2 d v)).trans (hG c d v)

/-- The part of bidegree `p` of the colimit is spanned by the classes of the cables `L(k⁺, k⁻)` that
have the bidegree `p` after the shift. -/
theorem gradedPiece_eq_span (p : ℤ × ℤ) : gradedPiece K T α p =
    Submodule.span k {y | ∃ c hc d v, shiftedDegree c d = p ∧ y = mk c hc d v} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · let l := (DirectSum.lof k (ℤ × ℤ) (cabledColimitPart K T α ·) p).comp (Submodule.mkQ _)
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, d, v, rfl, rfl⟩ := hy
      exact Submodule.subset_span ⟨c.1, c.2, d, v, rfl, rfl⟩
    | zero => exact (map_zero l).symm ▸ Submodule.zero_mem _
    | add y z hy hz h h' => exact (map_add l ⟨y, hy⟩ ⟨z, hz⟩).symm ▸ Submodule.add_mem _ h h'
    | smul a y hy h => exact (map_smul l a ⟨y, hy⟩).symm ▸ Submodule.smul_mem _ a h
  · rintro _ ⟨c, hc, d, v, rfl, rfl⟩
    exact ⟨_, rfl⟩

end Supplements

end
