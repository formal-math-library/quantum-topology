import Canon.Lemmas.Soergel.Rasmussen.ChainRetract
import Canon.Lemmas.Soergel.Rasmussen.ChainShear
import Canon.Lemmas.Soergel.Rasmussen.LastChains
import Canon.Lemmas.Soergel.StabilisationCone

/-!
# The crossing of the last two strands, on the filtered complexes

Let `X` be a complex of graded bimodules over the polynomial ring in `m + 2` variables on which
the last variable `y` acts in the same way on both sides, and let `x` be the second to last
variable. The triply graded homology of the models `Fp` and `Fm` of the crossing of the last two
strands on `X` is that of the cone of `x - y` over the first `m + 1` variables
(`Soergel.HHH.nonempty_linearEquiv_Fp_last`, `Soergel.HHH.nonempty_linearEquiv_Fm_last`). This
file proves the same for the bigraded filtered complexes `Soergel.BimoduleComplex.rasBFC`: they
are joined by a map of filtered complexes that is an isomorphism on the second page.

The maps are given on Koszul chains. For the positive crossing it is the inclusion
`(u, v) ↦ (-y u, u, v)` of the cone at the sets of variables that contain `y`, after the sign
operator; for the negative crossing it is the projection `(u₀, u₁, u₂) ↦ (u₀, u₁ + x u₂)` onto
the cone at the sets that do not contain `y`. Both commute with the left and right
multiplications by the first variables, hence with the exterior multiplication by the operators
`π_i`, and with the signed differentials; composed with the change of basis of the Koszul
complex they are chain maps that induce isomorphisms on triply graded homology.

## Main results

* `Soergel.BimoduleComplex.e2Equiv_rasBFC_lastCone_Fp`: the positive crossing; the Hochschild
  degree goes up by one, so the filtered complex of the model is shifted.
* `Soergel.BimoduleComplex.e2Equiv_rasBFC_Fm_lastCone`: the negative crossing.
-/

noncomputable section

open KhovanovRozansky.Rasmussen

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### Strict maps and the differentials of the complexes -/

section Vert

variable {P : BimoduleComplex k (n + 1)} {C : BimoduleComplex k n}

/-- The inclusion at the sets with the last variable commutes with the differentials. -/
theorem vert_lastIncl (ι : C.carrier →ₗ[k] P.carrier) (hd : ∀ c, P.d (ι c) = ι (C.d c))
    (f : Finset (Fin n) → C.carrier) : P.vert (lastIncl ι f) = lastIncl ι (C.vert f) := by
  funext S
  rw [vert_apply]
  by_cases hS : Fin.last n ∈ S
  · simp only [lastIncl, LinearMap.pi_apply, if_pos hS, LinearMap.comp_apply, LinearMap.proj_apply,
      vert_apply, hd]
  · simp only [lastIncl, LinearMap.pi_apply, if_neg hS, LinearMap.zero_apply, map_zero]

end Vert

/-! ### The positive crossing of the last two strands -/

section FpLast

variable {m : ℕ} (X : BimoduleComplex k (m + 2))

/-- The inclusion of the cone of `x - y` into the model of the positive crossing of the last two
strands: `(u, v) ↦ (-y u, u, v)`. -/
def fpLastIncl : (lastCone X (Fin.last m) 1 0).carrier →ₗ[k]
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier :=
  Fp.lift _ _ (-(X.xl (Fin.last (m + 1)) ∘ₗ lastCone.fst)) lastCone.fst lastCone.snd

/-- The inclusion commutes with the left multiplications. -/
theorem xl_fpLastIncl (q : Fin (m + 1)) (c : (lastCone X (Fin.last m) 1 0).carrier) :
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).xl q.castSucc (fpLastIncl X c) =
      fpLastIncl X ((lastCone X (Fin.last m) 1 0).xl q c) := by
  have hf : lastCone.fst ((lastCone X (Fin.last m) 1 0).xl q c) =
      X.xl q.castSucc (lastCone.fst c) := rfl
  have hs : lastCone.snd ((lastCone X (Fin.last m) 1 0).xl q c) =
      X.xl q.castSucc (lastCone.snd c) := rfl
  refine Fp.ext ?_ ?_ ?_
  · rw [Fp.p0_xl, fpLastIncl, Fp.p0_lift, Fp.p1_lift, Fp.p0_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, hf, neg_neg, sub_self,
      smul_zero, add_zero, X.xl_comm_apply q.castSucc]
  · rw [Fp.p1_xl, fpLastIncl, Fp.p0_lift, Fp.p1_lift, Fp.p1_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, neg_add_cancel, smul_zero, add_zero, hf]
  · rw [Fp.p2_xl, fpLastIncl, Fp.p2_lift, Fp.p2_lift, hs]

/-- The inclusion commutes with the right multiplications. -/
theorem xr_fpLastIncl (q : Fin (m + 1)) (c : (lastCone X (Fin.last m) 1 0).carrier) :
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).xr q.castSucc (fpLastIncl X c) =
      fpLastIncl X ((lastCone X (Fin.last m) 1 0).xr q c) := by
  have hf : lastCone.fst ((lastCone X (Fin.last m) 1 0).xr q c) =
      X.xr q.castSucc (lastCone.fst c) := rfl
  have hs : lastCone.snd ((lastCone X (Fin.last m) 1 0).xr q c) =
      X.xr q.castSucc (lastCone.snd c) := rfl
  refine Fp.ext ?_ ?_ ?_
  · rw [Fp.p0_xr, fpLastIncl, Fp.p0_lift, Fp.p0_lift]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, hf, X.xl_xr_comm_apply]
  · rw [Fp.p1_xr, fpLastIncl, Fp.p1_lift, Fp.p1_lift, hf]
  · rw [Fp.p2_xr, fpLastIncl, Fp.p2_lift, Fp.p2_lift, hs]

end FpLast

section FpLastMain

variable {m : ℕ} (X : BimoduleComplex k (m + 2))

/-- **The positive crossing of the last two strands, on the filtered complexes.** -/
theorem e2Equiv_rasBFC_lastCone_Fp
    (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) (N : ℕ)
    (hC : (lastCone X (Fin.last m) 1 0).IsBalanced N)
    (hP : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((lastCone X (Fin.last m) 1 0).rasBFC N hC t₀ u₀ q₀)
      ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).rasBFC N hP (t₀ + 1) (u₀ - 2 * N)
        (q₀ + 2)) := by
  have h0 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p0 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p0 _ _ u) :=
    fun q u => Fp.p0_shear_theta_castSucc hX q u
  have h1 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p1 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p1 _ _ u) :=
    fun q u => Fp.p1_shear_theta_castSucc hX q u
  have h2 : ∀ (q : Fin (m + 1)) (u : (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fp.p2 _ _ ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fp.p2 _ _ u) :=
    fun q u => Fp.p2_shear_theta_castSucc hX q u
  have hcomm : ∀ (q : Fin (m + 1)) (x : X.carrier),
      X.theta q.castSucc (X.xl (Fin.last (m + 1)) x) =
        X.xl (Fin.last (m + 1)) (X.theta q.castSucc x) :=
    fun q x => LinearMap.congr_fun (theta_commute_xl q.castSucc (Fin.last (m + 1)) X).eq x
  -- the inclusion is a map of Koszul chains of the sheared complex
  have hι : IsThetaHom (lastCone X (Fin.last m) 1 0)
      ((Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.restrictVariables
        (Fin.last (m + 1)).succAbove) 0 0 (fpLastIncl X) := by
    refine IsThetaHom.of_castSucc_right (fun q c => Fp.ext ?_ ?_ ?_) fun p q c hc => ?_
    · rw [fpLastIncl, Fp.p0_lift]
      refine Eq.trans ?_ (h0 q _).symm
      rw [Fp.p0_lift]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, lastCone.fst_theta, map_neg, hcomm]
    · rw [fpLastIncl, Fp.p1_lift]
      refine Eq.trans ?_ (h1 q _).symm
      rw [Fp.p1_lift, lastCone.fst_theta]
    · rw [fpLastIncl, Fp.p2_lift]
      refine Eq.trans ?_ (h2 q _).symm
      rw [Fp.p2_lift, lastCone.snd_theta]
    · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
      refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · rw [fpLastIncl, Fp.p0_lift, LinearMap.neg_apply, LinearMap.comp_apply]
        convert neg_mem (X.xl_mem (Fin.last (m + 1)) _ _ _ hc1) using 2 <;> ring
      · rw [fpLastIncl, Fp.p1_lift]
        convert hc1 using 2 <;> ring
      · rw [fpLastIncl, Fp.p2_lift]
        convert hc2 using 2 <;> ring
  have hθι : ∀ c, (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta
      (Fin.last (m + 1)) (fpLastIncl X c) = 0 := by
    intro c
    refine Fp.ext ?_ ?_ ?_
    · rw [shear_theta_last, Fp.p0_theta_last hX, fpLastIncl, Fp.p0_lift, Fp.p1_lift, map_zero]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_add_cancel]
    · rw [shear_theta_last, Fp.p1_theta_last hX, fpLastIncl, Fp.p0_lift, Fp.p1_lift, map_zero]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, neg_add_cancel, neg_zero]
    · rw [shear_theta_last, Fp.p2_theta_last hX, map_zero]
  have hiso : (lastInclHom (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
      (lastCone X (Fin.last m) 1 0) (fpLastIncl X) hι hθι).IsTripleIso := by
    refine lastInclHom_isTripleIso (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
      (lastCone X (Fin.last m) 1 0)
      (lastCone.lift X (Fin.last m) 1 0 (Fp.p1 _ _) (Fp.p2 _ _))
      (lastCone.lift X (Fin.last m) 1 0 0 (-Fp.p1 _ _))
      (fpLastIncl X)
      (-(Fp.i0 _ _ ∘ₗ Fp.p1 _ _)) (Fp.i0 _ _ ∘ₗ Fp.p2 _ _)
      (IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_)
      hι
      (IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_)
      (IsThetaHom.of_castSucc (fun q u => Fp.ext ?_ ?_ ?_) fun p q u hu => ?_)
      (IsThetaHom.of_castSucc (fun q u => Fp.ext ?_ ?_ ?_) fun p q u hu => ?_)
      hθι (fun u => Fp.ext ?_ ?_ ?_)
      (fun c => lastCone.ext ?_ ?_) (fun c => Fp.ext ?_ ?_ ?_)
      (fun u => lastCone.ext ?_ ?_) (fun u => Fp.ext ?_ ?_ ?_)
      (fun u => Fp.ext ?_ ?_ ?_)
    -- `π` commutes with the operators of the first variables and has bidegree `(0, 0)`
    · rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift]
      exact h1 q u
    · rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift]
      exact h2 q u
    · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
      rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift]
      refine ⟨?_, ?_⟩
      · convert hu1 using 2 <;> ring
      · convert hu2 using 2 <;> ring
    -- `γ` commutes with the operators of the first variables and has bidegree `(-2, 1)`
    · rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift, LinearMap.zero_apply,
        LinearMap.zero_apply, map_zero]
    · rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift, LinearMap.neg_apply,
        LinearMap.neg_apply, map_neg]
      exact congrArg Neg.neg (h1 q u)
    · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
      rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift, LinearMap.zero_apply,
        LinearMap.neg_apply]
      refine ⟨zero_mem _, ?_⟩
      convert neg_mem hu1 using 2 <;> ring
    -- `β` commutes with the operators of the first variables and has bidegree `(-2, 0)`
    · refine Eq.trans ?_ (h0 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0]
      exact congrArg Neg.neg (h1 q u)
    · refine Eq.trans ?_ (h1 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, neg_zero, map_zero]
    · refine Eq.trans ?_ (h2 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, neg_zero, map_zero]
    · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
      refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0]
        convert neg_mem hu1 using 2 <;> ring
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, neg_zero]
        exact zero_mem _
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, neg_zero]
        exact zero_mem _
    -- `h` commutes with the operators of the first variables and has bidegree `(0, -1)`
    · refine Eq.trans ?_ (h0 q _).symm
      simp only [LinearMap.comp_apply, Fp.p0_i0]
      exact h2 q u
    · refine Eq.trans ?_ (h1 q _).symm
      simp only [LinearMap.comp_apply, Fp.p1_i0, map_zero]
    · refine Eq.trans ?_ (h2 q _).symm
      simp only [LinearMap.comp_apply, Fp.p2_i0, map_zero]
    · obtain ⟨hu0, hu1, hu2⟩ := (Fp.mem_piece_iff _ _ p q u).mp hu
      refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [LinearMap.comp_apply, Fp.p0_i0]
        convert hu2 using 2 <;> ring
      · simp only [LinearMap.comp_apply, Fp.p1_i0]
        exact zero_mem _
      · simp only [LinearMap.comp_apply, Fp.p2_i0]
        exact zero_mem _
    -- `h θ = 0`
    · simp only [LinearMap.comp_apply, Fp.p0_i0, map_zero]
      rw [shear_theta_last]
      exact Fp.p2_theta_last hX u
    · simp only [LinearMap.comp_apply, Fp.p1_i0, map_zero]
    · simp only [LinearMap.comp_apply, Fp.p2_i0, map_zero]
    -- `π ι = 1`
    · rw [lastCone.fst_lift, fpLastIncl, Fp.p1_lift]
    · rw [lastCone.snd_lift, fpLastIncl, Fp.p2_lift]
    -- `d ι = ι d`
    · rw [Fp.p0_d, fpLastIncl, Fp.p0_lift, Fp.p0_lift]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, lastCone.fst_d,
        Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, X.d_xl_apply]
    · rw [Fp.p1_d, fpLastIncl, Fp.p1_lift, Fp.p1_lift, lastCone.fst_d]
      simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    · rw [Fp.p2_d, fpLastIncl, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fp.p2_lift, lastCone.snd_d]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, zero_add, Int.negOnePow_one,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      abel
    -- `π d - d π = γ θ`
    · rw [map_sub, lastCone.fst_lift, lastCone.fst_d, lastCone.fst_lift, lastCone.fst_lift,
        Fp.p1_d]
      simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, sub_self,
        LinearMap.zero_apply]
    · rw [map_sub, lastCone.snd_lift, lastCone.snd_d, lastCone.snd_lift, lastCone.fst_lift,
        lastCone.snd_lift, Fp.p2_d, LinearMap.neg_apply, shear_theta_last, Fp.p1_theta_last hX]
      simp only [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_smul, one_smul]
      abel
    -- `1 - ι π = β θ`
    · rw [map_sub, fpLastIncl, Fp.p0_lift, shear_theta_last]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, lastCone.fst_lift,
        Fp.p1_theta_last hX]
      abel
    · rw [map_sub, fpLastIncl, Fp.p1_lift, lastCone.fst_lift]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p1_i0, sub_self, neg_zero]
    · rw [map_sub, fpLastIncl, Fp.p2_lift, lastCone.snd_lift]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p2_i0, sub_self, neg_zero]
    -- `1 - (d h + h d) = θ β`
    · rw [map_sub, map_add, Fp.p0_d, shear_theta_last, Fp.p0_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, Fp.p1_i0, Fp.p2_d,
        map_zero, neg_zero, add_zero]
      abel
    · rw [map_sub, map_add, Fp.p1_d, shear_theta_last, Fp.p1_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fp.p0_i0, Fp.p1_i0,
        map_zero, neg_zero, add_zero, sub_zero, neg_neg]
    · rw [map_sub, map_add, Fp.p2_d, shear_theta_last, Fp.p2_theta_last hX]
      simp only [LinearMap.comp_apply, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0, map_zero, add_zero, sub_zero,
        sub_self]
  have hιd : ∀ c, (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).d (fpLastIncl X c) =
      fpLastIncl X ((lastCone X (Fin.last m) 1 0).d c) := by
    intro c
    refine Fp.ext ?_ ?_ ?_
    · rw [Fp.p0_d, fpLastIncl, Fp.p0_lift, Fp.p0_lift]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, lastCone.fst_d,
        Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, X.d_xl_apply]
    · rw [Fp.p1_d, fpLastIncl, Fp.p1_lift, Fp.p1_lift, lastCone.fst_d]
      simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    · rw [Fp.p2_d, fpLastIncl, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fp.p2_lift, lastCone.snd_d]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, zero_add, Int.negOnePow_one,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
      abel
  -- the strict map: sign twist, inclusion at the sets with the last variable, inverse shear
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = (chainUnshear (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X)).comp
      ((lastInclHom (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
        (lastCone X (Fin.last m) 1 0) (fpLastIncl X) hι hθι).comp
        (signHom (lastCone X (Fin.last m) 1 0))) := ⟨_, rfl⟩
  have hfun : ∀ f, Ψ.toFun f =
      lastIncl (fpLastIncl X) ((signHom (lastCone X (Fin.last m) 1 0)).toFun f) := by
    intro f
    rw [hΨ]
    refine chainUnshear_apply_of_last _ _ fun S hS => ?_
    show lastIncl (fpLastIncl X) _ S = 0
    simp only [lastIncl, LinearMap.pi_apply, if_neg hS, LinearMap.zero_apply]
  have hinner : ∀ f, ((lastInclHom (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
        (lastCone X (Fin.last m) 1 0) (fpLastIncl X) hι hθι).comp
        (signHom (lastCone X (Fin.last m) 1 0))).toFun ((lastCone X (Fin.last m) 1 0).vert f) =
      (((-1 : kˣ) : k)) • (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.vert
        (((lastInclHom (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
        (lastCone X (Fin.last m) 1 0) (fpLastIncl X) hι hθι).comp
        (signHom (lastCone X (Fin.last m) 1 0))).toFun f) := by
    intro f
    show lastIncl (fpLastIncl X) ((signHom _).toFun ((lastCone X (Fin.last m) 1 0).vert f)) =
      _ • (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).vert
        (lastIncl (fpLastIncl X) ((signHom _).toFun f))
    rw [signHom_vert, map_neg, vert_lastIncl _ hιd, Units.val_neg, Units.val_one, neg_smul,
      one_smul]
  have htriple : Ψ.IsTripleIso := by
    rw [hΨ]
    refine ChainHom.IsTripleIso.comp (chainUnshear_isTripleIso _)
      (ChainHom.IsTripleIso.comp hiso (signHom_isTripleIso _) (-1) 1 (fun f => ?_) (fun f => ?_))
      (-1) 1 hinner (fun f => ?_)
    · rw [signHom_vert, Units.val_neg, Units.val_one, neg_smul, one_smul]
    · rw [Units.val_one, one_smul]
      exact (vert_lastIncl (P := (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).shear)
        (fpLastIncl X) hιd f).symm
    · rw [Units.val_one, one_smul]
      exact chainUnshear_vert _ f
  have hminus : ∀ f, Ψ.toFun ((lastCone X (Fin.last m) 1 0).dMinus N f) =
      (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).dMinus N (Ψ.toFun f) := by
    intro f
    rw [hfun, hfun, signHom_dMinus,
      dMinus_lastIncl _ _ (fpLastIncl X) (xl_fpLastIncl X) (xr_fpLastIncl X)]
  have hvert : ∀ f, Ψ.toFun ((lastCone X (Fin.last m) 1 0).vertSigned f) =
      (Fp (Fin.last m).castSucc (Fin.last (m + 1)) X).vertSigned (Ψ.toFun f) := by
    intro f
    rw [hfun, hfun, signHom_vertSigned, map_neg, vertSigned_lastIncl _ _ (fpLastIncl X) hιd]
  have key := Ψ.e2Equiv_rasBFC N hC hP hminus hvert htriple t₀ u₀ q₀
  convert key using 2 <;> ring

end FpLastMain

/-! ### Restriction and the differentials of the complexes -/

section VertRestrict

variable {P : BimoduleComplex k (n + 1)} {C : BimoduleComplex k n}

/-- The restriction to the sets without the last variable commutes with the differentials. -/
theorem vert_lastRestrict (π : P.carrier →ₗ[k] C.carrier) (hd : ∀ x, π (P.d x) = C.d (π x))
    (f : Finset (Fin (n + 1)) → P.carrier) :
    C.vert (lastRestrict π f) = lastRestrict π (P.vert f) := by
  funext J
  simp only [lastRestrict, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    vert_apply, hd]

end VertRestrict

/-! ### The negative crossing of the last two strands -/

section FmLast

variable {m : ℕ} (X : BimoduleComplex k (m + 2))

/-- The projection of the model of the negative crossing of the last two strands onto the cone
of `x - y`: `(u₀, u₁, u₂) ↦ (u₀, u₁ + x u₂)`. -/
def fmLastProj : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier →ₗ[k]
    (lastCone X (Fin.last m) 1 (-1)).carrier :=
  lastCone.lift X (Fin.last m) 1 (-1) (Fm.p0 _ _)
    (Fm.p1 _ _ + X.xl (Fin.last m).castSucc ∘ₗ Fm.p2 _ _)

/-- The projection commutes with the left multiplications by the first variables. -/
theorem fmLastProj_xl (q : Fin (m + 1))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    fmLastProj X ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).xl q.castSucc u) =
      (lastCone X (Fin.last m) 1 (-1)).xl q (fmLastProj X u) := by
  have hf : ∀ c : (lastCone X (Fin.last m) 1 (-1)).carrier,
      lastCone.fst ((lastCone X (Fin.last m) 1 (-1)).xl q c) = X.xl q.castSucc (lastCone.fst c) :=
    fun c => rfl
  have hs : ∀ c : (lastCone X (Fin.last m) 1 (-1)).carrier,
      lastCone.snd ((lastCone X (Fin.last m) 1 (-1)).xl q c) = X.xl q.castSucc (lastCone.snd c) :=
    fun c => rfl
  refine lastCone.ext ?_ ?_
  · rw [hf, fmLastProj, lastCone.fst_lift, lastCone.fst_lift, Fm.p0_xl]
  · rw [hs, fmLastProj, lastCone.snd_lift, lastCone.snd_lift]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_xl, Fm.p2_xl, eps_castSucc,
      map_add, map_smul]
    by_cases hq : q.castSucc = (Fin.last m).castSucc
    · rw [if_pos hq, one_smul, one_smul, hq]
      simp only [X.xl_comm_apply (Fin.last m).castSucc (Fin.last (m + 1))]
      abel
    · rw [if_neg hq, zero_smul, zero_smul, add_zero, add_zero,
        X.xl_comm_apply (Fin.last m).castSucc q.castSucc]

/-- The projection commutes with the right multiplications by the first variables. -/
theorem fmLastProj_xr (q : Fin (m + 1))
    (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier) :
    fmLastProj X ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).xr q.castSucc u) =
      (lastCone X (Fin.last m) 1 (-1)).xr q (fmLastProj X u) := by
  have hf : ∀ c : (lastCone X (Fin.last m) 1 (-1)).carrier,
      lastCone.fst ((lastCone X (Fin.last m) 1 (-1)).xr q c) = X.xr q.castSucc (lastCone.fst c) :=
    fun c => rfl
  have hs : ∀ c : (lastCone X (Fin.last m) 1 (-1)).carrier,
      lastCone.snd ((lastCone X (Fin.last m) 1 (-1)).xr q c) = X.xr q.castSucc (lastCone.snd c) :=
    fun c => rfl
  refine lastCone.ext ?_ ?_
  · rw [hf, fmLastProj, lastCone.fst_lift, lastCone.fst_lift, Fm.p0_xr]
  · rw [hs, fmLastProj, lastCone.snd_lift, lastCone.snd_lift]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_xr, Fm.p2_xr, map_add,
      X.xl_xr_comm_apply]

/-- **The negative crossing of the last two strands, on the filtered complexes.** -/
theorem e2Equiv_rasBFC_Fm_lastCone
    (hX : X.xl (Fin.last (m + 1)) = X.xr (Fin.last (m + 1))) (N : ℕ)
    (hC : (lastCone X (Fin.last m) 1 (-1)).IsBalanced N)
    (hP : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).IsBalanced N) (t₀ u₀ q₀ : ℤ) :
    BFC.E2Equiv ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).rasBFC N hP t₀ u₀ q₀)
      ((lastCone X (Fin.last m) 1 (-1)).rasBFC N hC t₀ u₀ q₀) := by
  have h0 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p0 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p0 _ _ u) :=
    fun q u => Fm.p0_shear_theta_castSucc hX q u
  have h1 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p1 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p1 _ _ u) :=
    fun q u => Fm.p1_shear_theta_castSucc hX q u
  have h2 : ∀ (q : Fin (m + 1)) (u : (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).carrier),
      Fm.p2 _ _ ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta q.castSucc u) =
        X.theta q.castSucc (Fm.p2 _ _ u) :=
    fun q u => Fm.p2_shear_theta_castSucc hX q u
  have hcomm : ∀ (q : Fin (m + 1)) (x : X.carrier),
      X.theta q.castSucc (X.xl (Fin.last m).castSucc x) =
        X.xl (Fin.last m).castSucc (X.theta q.castSucc x) :=
    fun q x => LinearMap.congr_fun (theta_commute_xl q.castSucc (Fin.last m).castSucc X).eq x
  have hπ : IsThetaHom
      ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.restrictVariables
        (Fin.last (m + 1)).succAbove) (lastCone X (Fin.last m) 1 (-1)) 0 0 (fmLastProj X) := by
    refine IsThetaHom.of_castSucc_left (fun q u => lastCone.ext ?_ ?_) fun p q u hu => ?_
    -- `π` commutes with the operators of the first variables and has bidegree `(0, 0)`
    · unfold fmLastProj
      rw [lastCone.fst_lift, lastCone.fst_theta, lastCone.fst_lift]
      exact h0 q u
    · unfold fmLastProj
      rw [lastCone.snd_lift, lastCone.snd_theta, lastCone.snd_lift]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, h1, h2, hcomm]
    · unfold fmLastProj
      obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
      rw [lastCone.mem_piece_iff, lastCone.fst_lift, lastCone.snd_lift]
      refine ⟨?_, ?_⟩
      · convert hu0 using 2 <;> ring
      · rw [LinearMap.add_apply, LinearMap.comp_apply]
        refine add_mem ?_ ?_
        · convert hu1 using 2 <;> ring
        · convert X.xl_mem (Fin.last m).castSucc _ _ _ hu2 using 2 <;> ring
  have hπθ : ∀ u, fmLastProj X
      ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear.theta (Fin.last (m + 1)) u) = 0 := by
    intro u
    refine lastCone.ext ?_ ?_
    -- `π θ = 0`
    · unfold fmLastProj
      rw [lastCone.fst_lift, shear_theta_last, Fm.p0_theta_last hX, map_zero]
    · unfold fmLastProj
      rw [lastCone.snd_lift, shear_theta_last, LinearMap.add_apply, LinearMap.comp_apply,
        Fm.p1_theta_last hX, Fm.p2_theta_last hX, map_zero, map_neg, map_add]
      abel
  have hπd : ∀ u, fmLastProj X ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).d u) =
      (lastCone X (Fin.last m) 1 (-1)).d (fmLastProj X u) := by
    intro u
    refine lastCone.ext ?_ ?_
    -- `π d = d π`
    · unfold fmLastProj
      rw [lastCone.fst_lift, lastCone.fst_d, lastCone.fst_lift, Fm.p0_d]
      simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    · unfold fmLastProj
      rw [lastCone.snd_lift, lastCone.snd_d, lastCone.snd_lift, lastCone.fst_lift,
        LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_d, Fm.p2_d, LinearMap.add_apply,
        LinearMap.comp_apply]
      simp only [neg_add_cancel, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
        map_add, X.d_xl_apply]
      abel
  have hiso : (lastRestrictHom (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
      (lastCone X (Fin.last m) 1 (-1)) (fmLastProj X) hπ hπθ).IsTripleIso := by
    refine lastRestrictHom_isTripleIso (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
      (lastCone X (Fin.last m) 1 (-1)) (fmLastProj X)
      (Fm.lift _ _ lastCone.fst lastCone.snd 0) (-(Fm.i1 _ _ ∘ₗ lastCone.fst))
      (-(Fm.i1 _ _ ∘ₗ Fm.p2 _ _)) (Fm.i0 _ _ ∘ₗ Fm.p2 _ _) hπ
      (IsThetaHom.of_castSucc_right (fun q c => Fm.ext ?_ ?_ ?_) fun p q c hc => ?_)
      (IsThetaHom.of_castSucc_right (fun q c => Fm.ext ?_ ?_ ?_) fun p q c hc => ?_)
      (IsThetaHom.of_castSucc (fun q u => Fm.ext ?_ ?_ ?_) fun p q u hu => ?_)
      (IsThetaHom.of_castSucc (fun q u => Fm.ext ?_ ?_ ?_) fun p q u hu => ?_)
      hπθ (fun u => Fm.ext ?_ ?_ ?_)
      (fun c => lastCone.ext ?_ ?_) hπd
      (fun c => Fm.ext ?_ ?_ ?_) (fun u => Fm.ext ?_ ?_ ?_)
      (fun u => Fm.ext ?_ ?_ ?_)
    -- `ι` commutes with the operators of the first variables and has bidegree `(0, 0)`
    · rw [Fm.p0_lift]
      refine Eq.trans ?_ (h0 q _).symm
      rw [Fm.p0_lift, lastCone.fst_theta]
    · rw [Fm.p1_lift]
      refine Eq.trans ?_ (h1 q _).symm
      rw [Fm.p1_lift, lastCone.snd_theta]
    · rw [Fm.p2_lift]
      refine Eq.trans ?_ (h2 q _).symm
      rw [Fm.p2_lift, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
      refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · rw [Fm.p0_lift]
        convert hc1 using 2 <;> ring
      · rw [Fm.p1_lift]
        convert hc2 using 2 <;> ring
      · rw [Fm.p2_lift, LinearMap.zero_apply]
        exact zero_mem _
    -- `κ` commutes with the operators of the first variables and has bidegree `(-2, 1)`
    · refine Eq.trans ?_ (h0 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero, map_zero]
    · refine Eq.trans ?_ (h1 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, lastCone.fst_theta]
    · refine Eq.trans ?_ (h2 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero, map_zero]
    · obtain ⟨hc1, hc2⟩ := (lastCone.mem_piece_iff p q c).mp hc
      refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero]
        exact zero_mem _
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
        convert neg_mem hc1 using 2 <;> ring
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero]
        exact zero_mem _
    -- `β` commutes with the operators of the first variables and has bidegree `(-2, 0)`
    · refine Eq.trans ?_ (h0 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero, map_zero]
    · refine Eq.trans ?_ (h1 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
      exact congrArg Neg.neg (h2 q u)
    · refine Eq.trans ?_ (h2 q _).symm
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero, map_zero]
    · obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
      refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i1, neg_zero]
        exact zero_mem _
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1]
        convert neg_mem hu2 using 2 <;> ring
      · simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p2_i1, neg_zero]
        exact zero_mem _
    -- `η` commutes with the operators of the first variables and has bidegree `(0, -1)`
    · refine Eq.trans ?_ (h0 q _).symm
      simp only [LinearMap.comp_apply, Fm.p0_i0]
      exact h2 q u
    · refine Eq.trans ?_ (h1 q _).symm
      simp only [LinearMap.comp_apply, Fm.p1_i0, map_zero]
    · refine Eq.trans ?_ (h2 q _).symm
      simp only [LinearMap.comp_apply, Fm.p2_i0, map_zero]
    · obtain ⟨hu0, hu1, hu2⟩ := (Fm.mem_piece_iff _ _ p q u).mp hu
      refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
      · simp only [LinearMap.comp_apply, Fm.p0_i0]
        convert hu2 using 2 <;> ring
      · simp only [LinearMap.comp_apply, Fm.p1_i0]
        exact zero_mem _
      · simp only [LinearMap.comp_apply, Fm.p2_i0]
        exact zero_mem _
    -- `θ η = 0`
    · rw [shear_theta_last, Fm.p0_theta_last hX, map_zero]
    · rw [shear_theta_last, Fm.p1_theta_last hX]
      simp only [LinearMap.comp_apply, Fm.p1_i0, Fm.p2_i0, map_zero, add_zero]
    · rw [shear_theta_last, Fm.p2_theta_last hX]
      simp only [LinearMap.comp_apply, Fm.p1_i0, Fm.p2_i0, map_zero, add_zero, neg_zero]
    -- `π ι = 1`
    · unfold fmLastProj
      rw [lastCone.fst_lift, Fm.p0_lift]
    · unfold fmLastProj
      rw [lastCone.snd_lift, LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_lift, Fm.p2_lift,
        LinearMap.zero_apply, map_zero, add_zero]
    -- `d ι - ι d = θ κ`
    · rw [map_sub, Fm.p0_d, Fm.p0_lift, Fm.p0_lift, lastCone.fst_d, shear_theta_last,
        Fm.p0_theta_last hX]
      simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_self]
    · rw [map_sub, Fm.p1_d, Fm.p0_lift, Fm.p1_lift, Fm.p1_lift, lastCone.snd_d, shear_theta_last,
        Fm.p1_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
        neg_add_cancel, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, map_zero,
        neg_zero, add_zero]
      abel
    · rw [map_sub, Fm.p2_d, Fm.p0_lift, Fm.p2_lift, Fm.p2_lift, shear_theta_last,
        Fm.p2_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
        LinearMap.zero_apply, map_zero, neg_zero, add_zero, sub_zero, neg_neg]
    -- `1 - ι π = θ β`
    · unfold fmLastProj
      rw [map_sub, Fm.p0_lift, lastCone.fst_lift, shear_theta_last, Fm.p0_theta_last hX, sub_self]
    · unfold fmLastProj
      rw [map_sub, Fm.p1_lift, lastCone.snd_lift, shear_theta_last, Fm.p1_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.add_apply, map_neg,
        Fm.p1_i1, Fm.p2_i1, map_zero, neg_zero, add_zero]
      abel
    · unfold fmLastProj
      rw [map_sub, Fm.p2_lift, shear_theta_last, Fm.p2_theta_last hX]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p1_i1, Fm.p2_i1,
        LinearMap.zero_apply, map_zero, neg_zero, add_zero, sub_zero, neg_neg]
    -- `1 - (d η + η d) = β θ`
    · rw [map_sub, map_add, Fm.p0_d]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p0_i1, Fm.p2_d,
        neg_zero]
      abel
    · rw [map_sub, map_add, Fm.p1_d, shear_theta_last]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p1_i0, Fm.p1_i1,
        Fm.p2_theta_last hX, map_zero, add_zero, neg_neg]
      abel
    · rw [map_sub, map_add, Fm.p2_d]
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, Fm.p0_i0, Fm.p2_i0, Fm.p2_i1,
        map_zero, add_zero, neg_zero, sub_self]
  -- the strict map: shear, then restriction to the sets without the last variable
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ =
      (lastRestrictHom (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear
        (lastCone X (Fin.last m) 1 (-1)) (fmLastProj X) hπ hπθ).comp
        (chainShear (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X)) := ⟨_, rfl⟩
  have hfun : ∀ f, Φ.toFun f = lastRestrict (fmLastProj X) f := by
    intro f
    rw [hΦ]
    funext J
    show fmLastProj X
        (((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).chainShear).toFun f (up J)) =
      fmLastProj X (f (up J))
    rw [chainShear_apply_up]
  have htriple : Φ.IsTripleIso := by
    rw [hΦ]
    refine ChainHom.IsTripleIso.comp hiso (chainShear_isTripleIso _) 1 1 (fun f => ?_)
      (fun f => ?_)
    · rw [Units.val_one, one_smul]
      exact chainShear_vert _ f
    · rw [Units.val_one, one_smul]
      exact (vert_lastRestrict (P := (Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).shear)
        (fmLastProj X) hπd f).symm
  have hminus : ∀ f, Φ.toFun ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).dMinus N f) =
      (lastCone X (Fin.last m) 1 (-1)).dMinus N (Φ.toFun f) := by
    intro f
    rw [hfun, hfun, dMinus_lastRestrict _ _ (fmLastProj X) (fmLastProj_xl X) (fmLastProj_xr X)]
  have hvert : ∀ f, Φ.toFun ((Fm (Fin.last m).castSucc (Fin.last (m + 1)) X).vertSigned f) =
      (lastCone X (Fin.last m) 1 (-1)).vertSigned (Φ.toFun f) := by
    intro f
    rw [hfun, hfun, vertSigned_lastRestrict _ _ (fmLastProj X) hπd]
  have key := Φ.e2Equiv_rasBFC N hP hC hminus hvert htriple t₀ u₀ q₀
  convert key using 2 <;> ring

end FmLast

end BimoduleComplex

end Soergel
