import Canon.Lemmas.Soergel.PartialTrace
import Canon.Lemmas.Soergel.Stabilisation

/-!
# The invariants of the last variable of the models

The invariants of the last variable (`Soergel.BimoduleComplex.kerLast`, the part of Hochschild
degree zero of the partial trace of the last strand) of the explicit models of the tensor
products with Soergel bimodules and Rouquier complexes:

* for the crossing of the last two strands applied to a complex on which the last variable
  acts in the same way on both sides, the invariants of the positive crossing are the cone of
  `x - y` (`HtpyEquiv.kerLast_Fp_last`) and those of the negative crossing are contractible
  (`contractible_kerLast_Fm_last`);
* hence, for `M[y]`: the invariants of the positive crossing are `M(1)[-1]`
  (`HtpyEquiv.kerLast_Fp_extend`) and those of the negative crossing are contractible
  (`contractible_kerLast_Fm_extend`): the second Markov move in Hochschild degree zero, as
  homotopy equivalences of complexes of bimodules over the old variables.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section LastStrands

variable {m : ℕ} {X : BimoduleComplex k (m + 2)}

/-- In the model `Fp` of the crossing of the last two strands, applied to a complex on which the
last variable `y` acts in the same way on both sides, the invariants of `y` are the elements
whose first two components satisfy `u₀ + y u₁ = 0`. -/
theorem Fp.mem_lastKer_last_iff (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    {u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier} :
    u ∈ (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).lastKer ↔
      Fp.p0 _ _ u + X.xl (Fin.last (m + 1)) (Fp.p1 _ _ u) = 0 := by
  rw [mem_lastKer]
  constructor
  · intro h
    have h1 := Fp.p1_theta_last hX u
    rw [h, map_zero] at h1
    exact neg_eq_zero.mp h1.symm
  · intro h
    refine Fp.ext ?_ ?_ ?_
    · rw [Fp.p0_theta_last hX, ← map_add, h, map_zero, map_zero]
    · rw [Fp.p1_theta_last hX, h, neg_zero, map_zero]
    · rw [Fp.p2_theta_last hX, map_zero]

/-- The invariants of the last variable of the model `Fp` of the crossing of the last two
strands are the cone of `x - y` on `X`, for the second to last variable `x` and the last
variable `y`, as modules: an invariant is determined by its last two components. -/
def kerLastFpLastEquiv (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier ≃ₗ[k]
      (lastCone X (Fin.last m) 1 0).carrier :=
  LinearEquiv.ofLinearMap
    (lastCone.lift X (Fin.last m) 1 0
      (Fp.p1 _ _ ∘ₗ (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl)
      (Fp.p2 _ _ ∘ₗ (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl))
    (LinearMap.codRestrict (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).lastKer
      (Fp.lift (Fin.last m).castSucc (Fin.last (m + 1))
        (-(X.xl (Fin.last (m + 1)) ∘ₗ lastCone.fst)) lastCone.fst lastCone.snd)
      fun v => (Fp.mem_lastKer_last_iff hX).mpr (by
        rw [Fp.p0_lift, Fp.p1_lift, LinearMap.neg_apply, LinearMap.comp_apply, neg_add_cancel]))
    (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun u => Subtype.ext (Fp.ext
      (by
        have h := (Fp.mem_lastKer_last_iff hX).mp u.2
        exact (neg_eq_of_add_eq_zero_left h))
      rfl rfl))

/-- The first component of the image of an invariant in the cone of `x - y`. -/
theorem fst_kerLastFpLastEquiv (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    lastCone.fst (kerLastFpLastEquiv hX u) =
      Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u) := rfl

/-- The second component of the image of an invariant in the cone of `x - y`. -/
theorem snd_kerLastFpLastEquiv (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    lastCone.snd (kerLastFpLastEquiv hX u) =
      Fp.p2 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u) := rfl

/-- The first two components of an invariant of the last variable `y` in the model `Fp` of the
crossing of the last two strands satisfy `u₀ + y u₁ = 0`. -/
theorem Fp.p0_add_xl_p1_kerLastIncl (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    Fp.p0 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u) +
      X.xl (Fin.last (m + 1))
        (Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u)) = 0 :=
  (Fp.mem_lastKer_last_iff hX).mp u.2

/-- The identification of the invariants of the model `Fp` of the crossing of the last two
strands with the cone of `x - y` is a degree-preserving bimodule map over the old variables. -/
theorem kerLastFpLastEquiv_isBimodHom
    (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    IsBimodHom (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast
      (lastCone X (Fin.last m) 1 0) 0 0 (kerLastFpLastEquiv hX).toLinearMap where
  xl q u := by
    refine lastCone.ext ?_ ?_
    · have h : lastCone.fst ((lastCone X (Fin.last m) 1 0).xl q (kerLastFpLastEquiv hX u)) =
          X.xl q.castSucc (lastCone.fst (kerLastFpLastEquiv hX u)) := rfl
      rw [LinearEquiv.coe_coe, h, fst_kerLastFpLastEquiv, fst_kerLastFpLastEquiv, kerLastIncl_xl,
        Fp.p1_xl, Fp.p0_add_xl_p1_kerLastIncl hX, smul_zero, add_zero]
    · rfl
  xr _ _ := rfl
  mem p q u hu := by
    obtain ⟨-, h1, h2⟩ := (Fp.mem_piece_iff _ _ p q _).mp
      ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).mem_kerLast_piece_iff.mp hu)
    rw [lastCone.mem_piece_iff]
    refine ⟨?_, ?_⟩
    · rw [add_zero, add_zero, sub_zero]
      exact h1
    · rw [add_zero, add_zero, show (1 : ℤ) - 2 = -1 by norm_num, zero_add]
      exact h2

/-- The identification of the invariants of the model `Fp` of the crossing of the last two
strands with the cone of `x - y` commutes with the differentials. -/
theorem kerLastFpLastEquiv_d (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    kerLastFpLastEquiv hX ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.d u) =
      (lastCone X (Fin.last m) 1 0).d (kerLastFpLastEquiv hX u) := by
  refine lastCone.ext ?_ ?_
  · rw [lastCone.fst_d, fst_kerLastFpLastEquiv, fst_kerLastFpLastEquiv, kerLastIncl_d, Fp.p1_d]
    simp
  · rw [lastCone.snd_d, snd_kerLastFpLastEquiv, fst_kerLastFpLastEquiv, snd_kerLastFpLastEquiv,
      kerLastIncl_d, Fp.p2_d, eq_neg_of_add_eq_zero_left (Fp.p0_add_xl_p1_kerLastIncl hX u)]
    simp only [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul]
    abel

/-- **The invariants of the last variable of a positive crossing of the last two strands.** For
a complex `X` on which the last variable `y` acts in the same way on both sides, the invariants
of `y` in the model of `F(σ) ⊗ X`, for the crossing `σ` of the last two strands, are the cone of
`x - y` on `X`, where `x` is the second to last variable. -/
theorem HtpyEquiv.kerLast_Fp_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    HtpyEquiv (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast
      (lastCone X (Fin.last m) 1 0) :=
  ⟨HtpyData.ofEquiv' (kerLastFpLastEquiv hX) (kerLastFpLastEquiv_isBimodHom hX)
    (kerLastFpLastEquiv_d hX)⟩

/-- In the model `Fm` of the inverse crossing of the last two strands, applied to a complex on
which the last variable `y` acts in the same way on both sides, the invariants of `y` are the
elements whose last two components satisfy `u₁ + y u₂ = 0`. -/
theorem Fm.mem_lastKer_last_iff (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    {u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier} :
    u ∈ (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).lastKer ↔
      Fm.p1 _ _ u + X.xl (Fin.last (m + 1)) (Fm.p2 _ _ u) = 0 := by
  rw [mem_lastKer]
  constructor
  · intro h
    have h2 := Fm.p2_theta_last hX u
    rw [h, map_zero] at h2
    exact neg_eq_zero.mp h2.symm
  · intro h
    refine Fm.ext ?_ ?_ ?_
    · rw [Fm.p0_theta_last hX, map_zero]
    · rw [Fm.p1_theta_last hX, ← map_add, h, map_zero, map_zero]
    · rw [Fm.p2_theta_last hX, h, neg_zero, map_zero]

/-- The last two components of an invariant of the last variable `y` in the model `Fm` of the
inverse crossing of the last two strands satisfy `u₁ + y u₂ = 0`. -/
theorem Fm.p1_add_xl_p2_kerLastIncl (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u) +
      X.xl (Fin.last (m + 1))
        (Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u)) = 0 :=
  (Fm.mem_lastKer_last_iff hX).mp u.2

/-- The contracting homotopy of the invariants of the last variable of the model `Fm` of the
inverse crossing of the last two strands: the last component, moved to the first term. -/
def kerLastFmLastHtpy (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier →ₗ[k]
      (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier :=
  LinearMap.codRestrict (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).lastKer
    (Fm.i0 _ _ ∘ₗ Fm.p2 _ _ ∘ₗ (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl)
    fun u => (Fm.mem_lastKer_last_iff hX).mpr (by
      rw [LinearMap.comp_apply, Fm.p1_i0, Fm.p2_i0, map_zero, add_zero])

/-- The first component of the contracting homotopy is the last component. -/
theorem p0_kerLastFmLastHtpy (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    Fm.p0 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl
      (kerLastFmLastHtpy hX u)) =
      Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl u) := rfl

/-- The second component of the contracting homotopy vanishes. -/
theorem p1_kerLastFmLastHtpy (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl
      (kerLastFmLastHtpy hX u)) = 0 := rfl

/-- The third component of the contracting homotopy vanishes. -/
theorem p2_kerLastFmLastHtpy (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1)))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast.carrier) :
    Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLastIncl
      (kerLastFmLastHtpy hX u)) = 0 := rfl

/-- The contracting homotopy of the invariants of the model `Fm` of the inverse crossing of the
last two strands is a bimodule map over the old variables of homological degree `-1`. -/
theorem kerLastFmLastHtpy_isBimodHom (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    IsBimodHom (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast
      (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast 0 (0 - 1)
      (kerLastFmLastHtpy hX) where
  xl q u := by
    apply kerLastIncl_injective
    refine Fm.ext ?_ ?_ ?_
    · rw [p0_kerLastFmLastHtpy, kerLastIncl_xl, kerLastIncl_xl, Fm.p2_xl, Fm.p0_xl,
        p0_kerLastFmLastHtpy, Fm.p1_add_xl_p2_kerLastIncl hX, smul_zero, add_zero]
    · rw [p1_kerLastFmLastHtpy, kerLastIncl_xl, Fm.p1_xl, p1_kerLastFmLastHtpy,
        p2_kerLastFmLastHtpy]
      simp
    · rw [p2_kerLastFmLastHtpy, kerLastIncl_xl, Fm.p2_xl, p1_kerLastFmLastHtpy,
        p2_kerLastFmLastHtpy]
      simp
  xr q u := by
    apply kerLastIncl_injective
    refine Fm.ext ?_ ?_ ?_
    · rw [p0_kerLastFmLastHtpy, kerLastIncl_xr, kerLastIncl_xr, Fm.p2_xr, Fm.p0_xr,
        p0_kerLastFmLastHtpy]
    · rw [p1_kerLastFmLastHtpy, kerLastIncl_xr, Fm.p1_xr, p1_kerLastFmLastHtpy, map_zero]
    · rw [p2_kerLastFmLastHtpy, kerLastIncl_xr, Fm.p2_xr, p2_kerLastFmLastHtpy, map_zero]
  mem p q u hu := by
    obtain ⟨-, -, h2⟩ := (Fm.mem_piece_iff _ _ p q _).mp
      ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).mem_kerLast_piece_iff.mp hu)
    refine (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).mem_kerLast_piece_iff.mpr ?_
    rw [Fm.mem_piece_iff, p0_kerLastFmLastHtpy, p1_kerLastFmLastHtpy, p2_kerLastFmLastHtpy]
    refine ⟨?_, zero_mem _, zero_mem _⟩
    rw [add_zero, show q + (0 - 1) - -1 = q by ring]
    exact h2

/-- **The invariants of the last variable of a negative crossing of the last two strands are
contractible.** For a complex `X` on which the last variable `y` acts in the same way on both
sides, the invariants of `y` in the model of `F(σ⁻¹) ⊗ X`, for the crossing `σ` of the last two
strands, form a contractible complex: the cone of an isomorphism. -/
theorem contractible_kerLast_Fm_last (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) :
    Contractible (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).kerLast := by
  refine ⟨kerLastFmLastHtpy hX, kerLastFmLastHtpy_isBimodHom hX, fun u => ?_⟩
  apply kerLastIncl_injective
  simp only [LinearMap.id_coe, id_eq, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    map_add, kerLastIncl_d]
  refine Fm.ext ?_ ?_ ?_
  · rw [map_add, Fm.p0_d, p0_kerLastFmLastHtpy, p0_kerLastFmLastHtpy, kerLastIncl_d, Fm.p2_d]
    abel
  · rw [map_add, Fm.p1_d, p1_kerLastFmLastHtpy, p1_kerLastFmLastHtpy, p0_kerLastFmLastHtpy,
      map_zero, add_zero, add_zero]
    exact eq_neg_of_add_eq_zero_left (Fm.p1_add_xl_p2_kerLastIncl hX u)
  · rw [map_add, Fm.p2_d, p2_kerLastFmLastHtpy, p2_kerLastFmLastHtpy, p0_kerLastFmLastHtpy,
      map_zero, add_zero, add_zero]

end LastStrands

section Extend

variable {m : ℕ} (M : BimoduleComplex k (m + 1))

/-- **The second Markov move for a positive crossing, in Hochschild degree zero.** The
invariants of the new variable in the model of `F(σ) ⊗ M[y]`, for the crossing `σ` of the last
old strand with the new one, are homotopy equivalent to `M(1)[-1]` as complexes of graded
bimodules over the old variables. -/
theorem HtpyEquiv.kerLast_Fp_extend :
    HtpyEquiv (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).kerLast (M.shift (-1) 1) := by
  have h : HtpyEquiv (lastCone M.extend (Fin.last m) 1 0) (M.shift (-1) 1) :=
    HtpyEquiv.coneEval M (Fin.last m) 1 0
  exact (HtpyEquiv.kerLast_Fp_last M.extend_xl_last_eq_xr_last).trans h

/-- **The second Markov move for a negative crossing, in Hochschild degree zero.** The
invariants of the new variable in the model of `F(σ⁻¹) ⊗ M[y]`, for the crossing `σ` of the last
old strand with the new one, form a contractible complex. -/
theorem contractible_kerLast_Fm_extend :
    Contractible (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).kerLast :=
  contractible_kerLast_Fm_last M.extend_xl_last_eq_xr_last

variable (M' : BimoduleComplex k (m + 1))

/-- Every chain map from `M[y]` to the model of `F(σ⁻¹) ⊗ M'[y]`, for the crossing `σ` of the
last old strand with the new one, is null-homotopic. -/
theorem nullHom_extend_Fm_extend (a b : ℤ) :
    NullHom M.extend (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M'.extend) a b :=
  nullHom_extend_iff.mpr ((contractible_kerLast_Fm_extend M').nullHom_right M a b)

/-- The chain maps of bidegree `(a, b)` from `M[y]` to the model of `F(σ) ⊗ M'[y]`, for the
crossing `σ` of the last old strand with the new one, are all null-homotopic exactly when the
chain maps of bidegree `(a + 1, b - 1)` from `M` to `M'` are. -/
theorem nullHom_extend_Fp_extend_iff {a b : ℤ} :
    NullHom M.extend (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M'.extend) a b ↔
      NullHom M M' (a + 1) (b - 1) := by
  rw [nullHom_extend_iff, NullHom.htpyEquiv_right_iff (HtpyEquiv.kerLast_Fp_extend M'),
    NullHom.shift_right_iff, sub_neg_eq_add]

end Extend

end BimoduleComplex

end Soergel
