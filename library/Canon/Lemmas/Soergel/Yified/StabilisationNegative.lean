import Canon.Lemmas.Soergel.Yified.StabilisationEval

/-!
# Removing the strand of a negative stabilisation

On the model of a negative crossing of the last two strands, the values on the sets with the last
variable of the unshifted components, evaluated at the last variable, give a retraction onto the
complex of the old word which is compatible with the homotopies `ξ`.

## Main definitions

* `Soergel.BimoduleComplex.negProj`, `Soergel.BimoduleComplex.negIncl`: the retraction on the
  values; `negHomotopyRest`, `negHomotopyLast`, `negNull`, `negThetaFactor`: its homotopies.

## Main results

* `Soergel.BimoduleComplex.exists_negCochainIncl_proj_sub`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

namespace BimoduleComplex

variable {m : ℕ} (M : BimoduleComplex k (m + 1))

/-- The model of `M` negatively stabilised in the last two strands. -/
abbrev negModel : BimoduleComplex k (m + 1 + 1) :=
  Fm (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) M.extend

/-- The unshifted components evaluated at the last variable. -/
def negProj : M.negModel.carrier →ₗ[k] M.carrier :=
  M.evalLast ∘ₗ Fm.p1 _ _ + M.xl (Fin.last m) ∘ₗ M.evalLast ∘ₗ Fm.p2 _ _

/-- The constants in the middle component. -/
def negIncl : M.carrier →ₗ[k] M.negModel.carrier := Fm.i1 _ _ ∘ₗ M.constExtend

/-- The factor of the projection through the operator of the last variable. -/
def negThetaFactor : M.negModel.carrier →ₗ[k] M.carrier := -(M.evalLast ∘ₗ Fm.p2 _ _)

/-- The homotopy on the sets without the last variable. -/
def negHomotopyRest : M.negModel.carrier →ₗ[k] M.negModel.carrier := Fm.i0 _ _ ∘ₗ Fm.p2 _ _

/-- The homotopy on the sets with the last variable. -/
def negHomotopyLast : M.negModel.carrier →ₗ[k] M.negModel.carrier :=
  -(Fm.i0 _ _ ∘ₗ M.divDiffLast ∘ₗ
    (Fm.p1 _ _ + M.extend.xl (Fin.castSucc (Fin.last m)) ∘ₗ Fm.p2 _ _))

/-- The map whose composites with the operator of the last variable are null-homotopic. -/
def negNull : M.negModel.carrier →ₗ[k] M.negModel.carrier :=
  -(Fm.i1 _ _ ∘ₗ (Fm.p2 _ _ + M.divDiffLast ∘ₗ
    (Fm.p1 _ _ + M.extend.xl (Fin.castSucc (Fin.last m)) ∘ₗ Fm.p2 _ _)))

theorem extend_xl_theta (q p : Fin (m + 1)) (u : M.extend.carrier) :
    M.extend.theta q.castSucc (M.extend.xl p.castSucc u) =
      M.extend.xl p.castSucc (M.extend.theta q.castSucc u) :=
  LinearMap.congr_fun (theta_commute_xl q.castSucc p.castSucc M.extend).eq u

theorem negProj_theta (q : Fin (m + 1)) (u : M.negModel.carrier) :
    M.negProj (M.negModel.shear.theta q.castSucc u) = M.theta q (M.negProj u) := by
  have hX := M.extend_xl_last_eq_xr_last
  simp only [negProj, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Fm.p1_shear_theta_castSucc hX, Fm.p2_shear_theta_castSucc hX, evalLast_theta]
  exact congrArg _ (LinearMap.congr_fun (theta_commute_xl q (Fin.last m) M).eq _).symm

theorem negIncl_theta (q : Fin (m + 1)) (c : M.carrier) :
    M.negIncl (M.theta q c) = M.negModel.shear.theta q.castSucc (M.negIncl c) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negIncl, LinearMap.comp_apply, Fm.p0_shear_theta_castSucc hX,
      Fm.p1_shear_theta_castSucc hX, Fm.p2_shear_theta_castSucc hX, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1,
      constExtend_theta, map_zero]

theorem negThetaFactor_theta (q : Fin (m + 1)) (u : M.negModel.carrier) :
    M.negThetaFactor (M.negModel.shear.theta q.castSucc u) = M.theta q (M.negThetaFactor u) := by
  simp only [negThetaFactor, LinearMap.neg_apply, LinearMap.comp_apply,
    Fm.p2_shear_theta_castSucc M.extend_xl_last_eq_xr_last, evalLast_theta, map_neg]

theorem negHomotopyRest_theta (q : Fin (m + 1)) (u : M.negModel.carrier) :
    M.negHomotopyRest (M.negModel.shear.theta q.castSucc u) =
      M.negModel.shear.theta q.castSucc (M.negHomotopyRest u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyRest, LinearMap.comp_apply, Fm.p0_shear_theta_castSucc hX,
      Fm.p1_shear_theta_castSucc hX, Fm.p2_shear_theta_castSucc hX, Fm.p0_i0, Fm.p1_i0, Fm.p2_i0,
      map_zero]

theorem negHomotopyLast_theta (q : Fin (m + 1)) (u : M.negModel.carrier) :
    M.negHomotopyLast (M.negModel.shear.theta q.castSucc u) =
      M.negModel.shear.theta q.castSucc (M.negHomotopyLast u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyLast, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      Fm.p0_shear_theta_castSucc hX, Fm.p1_shear_theta_castSucc hX, Fm.p2_shear_theta_castSucc hX,
      Fm.p0_i0, Fm.p1_i0, Fm.p2_i0, divDiffLast_theta, ← extend_xl_theta, map_neg, map_add,
      map_zero]

theorem negNull_theta (q : Fin (m + 1)) (u : M.negModel.carrier) :
    M.negNull (M.negModel.shear.theta q.castSucc u) =
      M.negModel.shear.theta q.castSucc (M.negNull u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negNull, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      Fm.p0_shear_theta_castSucc hX, Fm.p1_shear_theta_castSucc hX, Fm.p2_shear_theta_castSucc hX,
      Fm.p0_i1, Fm.p1_i1, Fm.p2_i1, divDiffLast_theta, ← extend_xl_theta, map_neg, map_add,
      map_zero]

theorem negThetaFactor_theta_last (u : M.negModel.carrier) :
    M.negThetaFactor (M.negModel.theta (Fin.last (m + 1)) u) = M.negProj u := by
  simp only [negThetaFactor, negProj, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.comp_apply, Fm.p2_theta_last M.extend_xl_last_eq_xr_last, map_neg, map_add,
    evalLast_xl_last, neg_neg]

theorem negProj_theta_last (u : M.negModel.carrier) :
    M.negProj (M.negModel.theta (Fin.last (m + 1)) u) = 0 := by
  have hX := M.extend_xl_last_eq_xr_last
  simp only [negProj, LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_theta_last hX,
    Fm.p2_theta_last hX, map_add, map_neg, evalLast_xl, evalLast_xl_last]
  abel

theorem theta_last_negHomotopyRest (u : M.negModel.carrier) :
    M.negModel.theta (Fin.last (m + 1)) (M.negHomotopyRest u) =
      M.negHomotopyLast (M.negModel.theta (Fin.last (m + 1)) u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyRest, negHomotopyLast, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, Fm.p0_theta_last hX, Fm.p1_theta_last hX, Fm.p2_theta_last hX,
      Fm.p1_i0, Fm.p2_i0, map_neg, map_add, map_zero, neg_zero, add_zero,
      add_neg_cancel]

theorem negHomotopyRest_identity (u : M.negModel.carrier) :
    u - (0 : M.negModel.carrier →ₗ[k] M.negModel.carrier) u -
        (M.negModel.d (M.negHomotopyRest u) + M.negHomotopyRest (M.negModel.d u)) =
      M.negNull (M.negModel.theta (Fin.last (m + 1)) u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyRest, negNull, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.zero_apply, map_sub, map_add, map_neg, map_zero, Fm.p0_i0,
      Fm.p1_i0, Fm.p2_i0, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      Fm.p1_theta_last hX, Fm.p2_theta_last hX] <;>
    abel

theorem negHomotopyLast_identity (u : M.negModel.carrier) :
    u - (M.negIncl ∘ₗ M.negProj) u -
      (M.negModel.d (M.negHomotopyLast u) + M.negHomotopyLast (M.negModel.d u)) =
      M.negModel.theta (Fin.last (m + 1)) (M.negNull u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negIncl, negProj, negHomotopyLast, negNull, LinearMap.comp_apply,
      LinearMap.neg_apply, LinearMap.add_apply, map_sub, map_add, map_neg, map_zero, Fm.p0_i0,
      Fm.p1_i0, Fm.p2_i0, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1, Fm.p0_d, Fm.p1_d, Fm.p2_d,
      Fm.p0_theta_last hX, Fm.p1_theta_last hX, Fm.p2_theta_last hX, divDiffLast_d,
      divDiffLast_xl_last, ← d_xl_apply]
  · abel
  · simp only [xl_last_divDiffLast, evalLast_xl]
    abel
  · abel

theorem negProj_d (u : M.negModel.carrier) : M.negProj (M.negModel.d u) = M.d (M.negProj u) := by
  simp only [negProj, LinearMap.add_apply, LinearMap.comp_apply, map_add, map_neg, Fm.p1_d,
    Fm.p2_d, evalLast_xl_last, evalLast_d, d_xl_apply]
  abel

theorem negIncl_d (c : M.carrier) : M.negIncl (M.d c) = M.negModel.d (M.negIncl c) := by
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negIncl, LinearMap.comp_apply, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1, Fm.p0_d, Fm.p1_d,
      Fm.p2_d, constExtend_d, map_zero, neg_zero, add_zero, zero_add]

theorem negProj_negIncl (c : M.carrier) : M.negProj (M.negIncl c) = c := by
  simp only [negProj, negIncl, LinearMap.add_apply, LinearMap.comp_apply, Fm.p1_i1, Fm.p2_i1,
    map_zero, add_zero, evalLast_constExtend]

theorem negProj_mem {a b : ℤ} {u : M.negModel.carrier} (hu : u ∈ M.negModel.piece a b) :
    M.negProj u ∈ M.piece (a + 1) (b + 0) := by
  obtain ⟨-, h1, h2⟩ := (Fm.mem_piece_iff _ _ a b u).mp hu
  rw [add_zero]
  refine add_mem (M.evalLast_mem h1) ?_
  have := M.xl_mem (Fin.last m) _ _ _ (M.evalLast_mem h2)
  rwa [show a - 1 + 2 = a + 1 by ring] at this

theorem negIncl_mem {a b : ℤ} {c : M.carrier} (hc : c ∈ M.piece a b) :
    M.negIncl c ∈ M.negModel.piece (a + -1) (b + 0) := by
  refine (Fm.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [negIncl, LinearMap.comp_apply, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1, zero_mem]
  rw [show a + -1 + 1 = a by ring, add_zero]
  exact M.constExtend_mem hc

/-- The projection of the Koszul cochains. -/
def negCochainProj :
    (Finset (Fin (m + 1 + 1)) → M.negModel.carrier) →ₗ[k] (Finset (Fin (m + 1)) → M.carrier) :=
  LinearMap.compLeft M.negProj _ ∘ₗ restrictLast k M.negModel.carrier

/-- The inclusion of the Koszul cochains. -/
def negCochainIncl :
    (Finset (Fin (m + 1)) → M.carrier) →ₗ[k] (Finset (Fin (m + 1 + 1)) → M.negModel.carrier) :=
  unshearFamily k M.negModel.carrier ∘ₗ inLast k M.negModel.carrier ∘ₗ
    LinearMap.compLeft M.negIncl _

theorem negCochainProj_compLeft {f : Module.End k M.negModel.carrier} {f' : Module.End k M.carrier}
    (hf : ∀ u, M.negProj (f u) = f' (M.negProj u))
    (φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier) :
    M.negCochainProj (LinearMap.compLeft f _ φ) =
      LinearMap.compLeft f' _ (M.negCochainProj φ) :=
  funext fun _ => hf _

theorem negCochainIncl_compLeft {f : Module.End k M.negModel.carrier} {f' : Module.End k M.carrier}
    (hf : ∀ c, M.negIncl (f' c) = f (M.negIncl c)) (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.negCochainIncl (LinearMap.compLeft f' _ φ) =
      LinearMap.compLeft f _ (M.negCochainIncl φ) := by
  simp only [negCochainIncl, LinearMap.comp_apply, ← unshearFamily_compLeft, ← inLast_compLeft]
  exact congrArg _ (congrArg _ (funext fun J => hf _))

theorem koszulD_negCochainProj (φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier) :
    M.koszulD (M.negCochainProj φ) = M.negCochainProj (M.negModel.koszulD φ) := by
  simp only [negCochainProj, LinearMap.comp_apply]
  conv_rhs => rw [← restrictLast_shearFamily, ← shear_koszulD_shearFamily]
  rw [koszulD_compLeft_castSucc (N := M.negModel.shear) M.negProj_theta]
  refine Eq.trans ?_ (congrArg _ (restrictLast_koszulD M.negModel.shear (shearFamily k _ φ)).symm)
  have h0 : LinearMap.compLeft M.negProj (Finset (Fin (m + 1)))
      (LinearMap.compLeft (M.negModel.shear.theta (Fin.last (m + 1))) (Finset (Fin (m + 1)))
        (restrictFamily k M.negModel.carrier (Fin.last (m + 1)) (shearFamily k _ φ))) = 0 := by
    rw [shear_theta_last]
    exact funext fun J => M.negProj_theta_last _
  rw [map_add, ← signFamily_compLeft, h0, map_zero, add_zero, restrictLast_shearFamily]

theorem koszulD_negCochainIncl (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.negModel.koszulD (M.negCochainIncl φ) = M.negCochainIncl (M.koszulD φ) := by
  simp only [negCochainIncl, LinearMap.comp_apply]
  rw [koszulD_unshearFamily]
  refine congrArg _ ((koszulD_inLast M.negModel.shear _).trans ?_)
  rw [koszulDInit_compLeft_castSucc (N := M.negModel.shear) M.negIncl_theta]

theorem negCochainProj_negCochainIncl (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.negCochainProj (M.negCochainIncl φ) = φ := by
  simp only [negCochainProj, negCochainIncl, LinearMap.comp_apply, restrictLast_unshearFamily,
    restrictLast_inLast]
  exact funext fun J => M.negProj_negIncl _

theorem exists_negCochainIncl_proj_sub {φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier}
    (hφ : M.negModel.koszulD φ = 0) :
    ∃ χ, M.negCochainIncl (M.negCochainProj φ) - φ -
      (LinearMap.compLeft M.negModel.d _ ((-shearHalves M.negHomotopyRest M.negHomotopyLast) φ) +
        (-shearHalves M.negHomotopyRest M.negHomotopyLast) (LinearMap.compLeft M.negModel.d _ φ)) =
      M.negModel.koszulD χ := by
  have hBA : M.negCochainIncl (M.negCochainProj φ) =
      shearHalves 0 (M.negIncl ∘ₗ M.negProj) φ := by
    simp only [negCochainProj, negCochainIncl, shearHalves, LinearMap.comp_apply]
    refine congrArg _ (ext_last (k := k) ?_ ?_)
    · rw [restrictFamily_halves, restrictFamily_inLast]
      rfl
    · rw [restrictLast_halves, restrictLast_inLast, restrictLast_shearFamily]
      rfl
  rw [hBA]
  exact exists_sub_eq_koszulD_of_shearHalves M.negNull_theta M.negHomotopyRest_identity
    M.negHomotopyLast_identity hφ

theorem negCochainProj_mem {a j b : ℤ} {φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier}
    (hφ : φ ∈ M.negModel.hochschildCochain a j b) :
    M.negCochainProj φ ∈ M.hochschildCochain (a + 3) (j + -1) (b + 0) := by
  have hg : IsThetaHom (M.negModel.shear.restrictVariables (Fin.last (m + 1)).succAbove) M 1 0
      M.negProj :=
    IsThetaHom.of_castSucc_left M.negProj_theta fun _ _ _ hu => M.negProj_mem hu
  have h := hg.compLeft_mem (show a + 2 + 1 = a + 3 by ring) rfl
    (restrictLast_mem_hochschildCochain M.negModel.shear (a := a) (j := j) (b := b)
      (shearFamily_mem_hochschildCochain M.negModel hφ))
  rw [restrictLast_shearFamily, ← sub_eq_add_neg] at *
  exact h

theorem negCochainIncl_mem {a j b : ℤ} {φ : Finset (Fin (m + 1)) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    M.negCochainIncl φ ∈ M.negModel.hochschildCochain (a + -3) (j + - -1) (b + -0) := by
  have hG : IsThetaHom M (M.negModel.shear.restrictVariables (Fin.last (m + 1)).succAbove) (-1) 0
      M.negIncl :=
    IsThetaHom.of_castSucc_right M.negIncl_theta fun _ _ _ hc => M.negIncl_mem hc
  rw [neg_zero, neg_neg]
  refine unshearFamily_mem_hochschildCochain M.negModel
    (inLast_mem_hochschildCochain M.negModel.shear ?_)
  rw [add_sub_cancel_right]
  exact hG.compLeft_mem (show a + -1 = a + -3 + 2 by ring) rfl hφ

/-- The generator of the new strand differs from that of the last old one by a coboundary. -/
theorem exists_negCochainProj_wedge_last_sub {φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier}
    (hφ : M.negModel.koszulD φ = 0) :
    ∃ χ, M.negCochainProj (familyWedge k M.negModel.carrier (Fin.last (m + 1)) φ) -
      familyWedge k M.carrier (Fin.last m) (M.negCochainProj φ) = M.koszulD χ := by
  refine ⟨-LinearMap.compLeft M.negThetaFactor _ (restrictLast k M.negModel.carrier φ), ?_⟩
  simp only [negCochainProj, LinearMap.comp_apply]
  rw [restrictLast_wedge_last, signFamily_restrictFamily, map_add, ← familyWedge_compLeft,
    add_sub_cancel_right]
  have h1 : LinearMap.compLeft M.negProj (Finset (Fin (m + 1)))
      (restrictFamily k M.negModel.carrier (Fin.last (m + 1))
        (shearFamily k M.negModel.carrier φ)) =
      M.koszulD (LinearMap.compLeft M.negThetaFactor _
        (signFamily k M.negModel.carrier (restrictLast k M.negModel.carrier φ))) := by
    rw [koszulD_compLeft_castSucc (N := M.negModel.shear) M.negThetaFactor_theta,
      ← restrictLast_shearFamily (k := k) φ]
    refine Eq.trans ?_ (congrArg _ (compLeft_theta_last_restrictFamily M.negModel.shear
      (by rw [shear_koszulD_shearFamily, hφ, map_zero])))
    rw [shear_theta_last]
    exact funext fun J => (M.negThetaFactor_theta_last _).symm
  rw [← signFamily_compLeft, h1, ← signFamily_compLeft, map_neg, ← neg_eq_iff_eq_neg,
    ← koszulD_signFamily, signFamily_signFamily]

end BimoduleComplex

end Soergel
