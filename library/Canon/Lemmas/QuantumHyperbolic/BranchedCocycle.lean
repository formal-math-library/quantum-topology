import Canon.QuantumHyperbolic.DTriangulation

/-!
# Cocycles on branched triangulations

A branching orients the edges of a triangulation. A simplicial 1-cocycle with values in
`PSL(2, ℂ)` is determined by its values `z₀`, `z₁`, `z₂` on the oriented edges, which are
any values with `z₀ z₁ z₂⁻¹ = 1` on every face.

## Main results

* `QuantumHyperbolic.bijOn_isCocycle_branched`: the cocycles of `QuantumHyperbolic.IsCocycle`, with
  values on both directions of every edge, are those on the oriented edges.
-/

open TuraevViro

namespace QuantumHyperbolic

variable {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)

/-- **Cocycles on a branched triangulation.** The branching `rank` orients the edge between two
vertices `a` and `b` of a tetrahedron `t` from `a` to `b` when `a` is the smaller one. Restriction
to the oriented edges is a bijection from the cocycles in the sense of
`QuantumHyperbolic.IsCocycle` to the families of values that agree on glued edges and satisfy
`z₀ z₁ z₂⁻¹ = 1` on every face with vertices `a < b < c`, where `z₀`, `z₁` and `z₂` are the
values on the edges from `a` to `b`, from `b` to `c` and from `a` to `c`. -/
theorem bijOn_isCocycle_branched {rank : T.Tet → Equiv.Perm (Fin 4)} (hb : IsBranching T rank) :
    Set.BijOn (fun z t (e : {e : Fin 4 × Fin 4 // rank t e.1 < rank t e.2}) => z t e.1.1 e.1.2)
      {z | IsCocycle T z}
      {w : ∀ t, {e : Fin 4 × Fin 4 // rank t e.1 < rank t e.2} → PSL2 |
        (∀ t a b c (hab : rank t a < rank t b) (hbc : rank t b < rank t c),
          w t ⟨(a, b), hab⟩ * w t ⟨(b, c), hbc⟩ * (w t ⟨(a, c), hab.trans hbc⟩)⁻¹ = 1) ∧
        ∀ (f : T.Face) (a b : Fin 4) (ha : a ≠ (T.side (f, false)).2)
          (hb' : b ≠ (T.side (f, false)).2)
          (h : rank (T.side (f, false)).1 a < rank (T.side (f, false)).1 b),
          w (T.side (f, true)).1 ⟨(T.perm f a, T.perm f b), (hb f a b ha hb').2 h⟩ =
            w (T.side (f, false)).1 ⟨(a, b), h⟩} := by
  refine ⟨fun z hz => ⟨fun t a b c _ _ => ?_, fun f a b ha hb' _ => hz.2 f a b ha hb'⟩,
    fun z hz z' hz' h => ?_, fun w hw => ?_⟩
  · rw [mul_inv_eq_one]
    exact hz.1 t a b c
  · have self {z} (hz : IsCocycle T z) (t a) : z t a a = 1 := by simpa using hz.1 t a a a
    have symm {z} (hz : IsCocycle T z) (t a b) : z t b a = (z t a b)⁻¹ :=
      eq_inv_of_mul_eq_one_right ((hz.1 t a b a).trans (self hz t a))
    have e (t a b) (hab : rank t a < rank t b) : z t a b = z' t a b :=
      congrFun (congrFun h t) ⟨(a, b), hab⟩
    funext t a b
    rcases lt_trichotomy (rank t a) (rank t b) with hab | hab | hab
    · exact e t a b hab
    · rw [(rank t).injective hab, self hz, self hz']
    · rw [symm hz t b a, symm hz' t b a, e t b a hab]
  · let v (t : T.Tet) (a : Fin 4) : PSL2 :=
      if h : rank t ((rank t).symm 0) < rank t a then w t ⟨((rank t).symm 0, a), h⟩ else 1
    have hv (t a b) (hab : rank t a < rank t b) : (v t a)⁻¹ * v t b = w t ⟨(a, b), hab⟩ := by
      have h0 : rank t ((rank t).symm 0) < rank t b := by
        rw [Equiv.apply_symm_apply]
        exact (Fin.zero_le _).trans_lt hab
      by_cases ha : rank t ((rank t).symm 0) < rank t a
      · have := hw.1 t _ a b ha hab
        simp only [v, dif_pos ha, dif_pos h0]
        rw [mul_inv_eq_one] at this
        rw [← this, inv_mul_cancel_left]
      · obtain rfl : a = (rank t).symm 0 := by
          rw [Equiv.apply_symm_apply, not_lt, Fin.le_zero_iff] at ha
          rw [← ha, Equiv.symm_apply_apply]
        simp only [v, dif_neg ha, dif_pos h0, inv_one, one_mul]
    refine ⟨fun t a b => (v t a)⁻¹ * v t b, ⟨fun t a b c => by group, fun f a b ha hb' => ?_⟩,
      funext fun t => funext fun e => hv t _ _ e.2⟩
    rcases lt_trichotomy (rank (T.side (f, false)).1 a) (rank (T.side (f, false)).1 b)
      with hab | hab | hab
    · dsimp only
      rw [hv _ _ _ hab, hv _ _ _ ((hb f a b ha hb').2 hab)]
      exact hw.2 f a b ha hb' hab
    · rw [(rank _).injective hab]
      simp
    · dsimp only
      rw [← inv_inj, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, hv _ _ _ hab,
        hv _ _ _ ((hb f b a hb' ha).2 hab)]
      exact hw.2 f b a hb' ha hab

end QuantumHyperbolic
