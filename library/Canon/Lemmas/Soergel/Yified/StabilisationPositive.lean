import Canon.Lemmas.Soergel.Yified.StabilisationEval

/-!
# Removing the strand of a positive stabilisation

On the model of a positive crossing of the last two strands, the values on the sets without the
last variable, in the sheared basis, of the shifted component evaluated at the last variable give
a retraction onto the complex of the old word.

## Main definitions

* `Soergel.BimoduleComplex.posProj`, `Soergel.BimoduleComplex.posIncl`: the retraction on the
  values; `posHomotopyRest`, `posHomotopyLast`, `posBoundary`, `posNull`: its homotopies.

## Main results

* `Soergel.BimoduleComplex.exists_posCochainIncl_proj_sub`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k]

namespace BimoduleComplex

variable {m : ℕ} (M : BimoduleComplex k (m + 1))

/-- The model of `M` positively stabilised in the last two strands. -/
abbrev posModel : BimoduleComplex k (m + 1 + 1) :=
  Fp (Fin.castSucc (Fin.last m)) (Fin.last (m + 1)) M.extend

/-- The shifted component evaluated at the last variable. -/
def posProj : M.posModel.carrier →ₗ[k] M.carrier := M.evalLast ∘ₗ Fp.p2 _ _

/-- The constants in the shifted component. -/
def posIncl : M.carrier →ₗ[k] M.posModel.carrier := Fp.i2 _ _ ∘ₗ M.constExtend

/-- The correction between the projection and the differentials. -/
def posBoundary : M.posModel.carrier →ₗ[k] M.carrier := -(M.evalLast ∘ₗ Fp.p1 _ _)

/-- The homotopy on the sets without the last variable. -/
def posHomotopyRest : M.posModel.carrier →ₗ[k] M.posModel.carrier :=
  Fp.lift _ _ (M.extend.xl (Fin.last (m + 1)) ∘ₗ M.divDiffLast ∘ₗ Fp.p2 _ _)
    (-(M.divDiffLast ∘ₗ Fp.p2 _ _)) 0

/-- The homotopy on the sets with the last variable. -/
def posHomotopyLast : M.posModel.carrier →ₗ[k] M.posModel.carrier := Fp.i0 _ _ ∘ₗ Fp.p2 _ _

/-- The map whose composites with the operator of the last variable are null-homotopic. -/
def posNull : M.posModel.carrier →ₗ[k] M.posModel.carrier :=
  Fp.lift _ _ (-Fp.p1 _ _ + M.extend.xl (Fin.last (m + 1)) ∘ₗ M.divDiffLast ∘ₗ Fp.p1 _ _)
    (-(M.divDiffLast ∘ₗ Fp.p1 _ _)) 0

theorem posProj_theta (q : Fin (m + 1)) (u : M.posModel.carrier) :
    M.posProj (M.posModel.shear.theta q.castSucc u) = M.theta q (M.posProj u) :=
  (congrArg M.evalLast (Fp.p2_shear_theta_castSucc M.extend_xl_last_eq_xr_last q u)).trans
    (M.evalLast_theta q _)

theorem posIncl_theta (q : Fin (m + 1)) (c : M.carrier) :
    M.posIncl (M.theta q c) = M.posModel.shear.theta q.castSucc (M.posIncl c) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posIncl, LinearMap.comp_apply, Fp.p0_shear_theta_castSucc hX,
      Fp.p1_shear_theta_castSucc hX, Fp.p2_shear_theta_castSucc hX, Fp.p0_i2, Fp.p1_i2, Fp.p2_i2,
      constExtend_theta, map_zero]

theorem posBoundary_theta (q : Fin (m + 1)) (u : M.posModel.carrier) :
    M.posBoundary (M.posModel.shear.theta q.castSucc u) = M.theta q (M.posBoundary u) := by
  simp only [posBoundary, LinearMap.neg_apply, LinearMap.comp_apply,
    Fp.p1_shear_theta_castSucc M.extend_xl_last_eq_xr_last, evalLast_theta, map_neg]

theorem posHomotopyRest_theta (q : Fin (m + 1)) (u : M.posModel.carrier) :
    M.posHomotopyRest (M.posModel.shear.theta q.castSucc u) =
      M.posModel.shear.theta q.castSucc (M.posHomotopyRest u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyRest, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply,
      Fp.p0_shear_theta_castSucc hX, Fp.p1_shear_theta_castSucc hX, Fp.p2_shear_theta_castSucc hX,
      Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, divDiffLast_theta, extend_xl_last_theta, map_neg,
      map_zero]

theorem posHomotopyLast_theta (q : Fin (m + 1)) (u : M.posModel.carrier) :
    M.posHomotopyLast (M.posModel.shear.theta q.castSucc u) =
      M.posModel.shear.theta q.castSucc (M.posHomotopyLast u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyLast, LinearMap.comp_apply, Fp.p0_shear_theta_castSucc hX,
      Fp.p1_shear_theta_castSucc hX, Fp.p2_shear_theta_castSucc hX, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0,
      map_zero]

theorem posNull_theta (q : Fin (m + 1)) (u : M.posModel.carrier) :
    M.posNull (M.posModel.shear.theta q.castSucc u) =
      M.posModel.shear.theta q.castSucc (M.posNull u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posNull, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.zero_apply, Fp.p0_shear_theta_castSucc hX, Fp.p1_shear_theta_castSucc hX,
      Fp.p2_shear_theta_castSucc hX, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, divDiffLast_theta,
      extend_xl_last_theta, map_neg, map_add, map_zero]

theorem theta_last_posIncl (c : M.carrier) :
    M.posModel.theta (Fin.last (m + 1)) (M.posIncl c) = 0 := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posIncl, LinearMap.comp_apply, Fp.p0_theta_last hX, Fp.p1_theta_last hX,
      Fp.p2_theta_last hX, Fp.p0_i2, Fp.p1_i2, map_zero, add_zero, neg_zero]

theorem theta_last_posHomotopyRest (u : M.posModel.carrier) :
    M.posModel.theta (Fin.last (m + 1)) (M.posHomotopyRest u) =
      M.posHomotopyLast (M.posModel.theta (Fin.last (m + 1)) u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyRest, posHomotopyLast, LinearMap.comp_apply, LinearMap.neg_apply,
      Fp.p0_theta_last hX, Fp.p1_theta_last hX, Fp.p2_theta_last hX, Fp.p0_lift, Fp.p1_lift,
      map_neg, map_zero, add_neg_cancel, neg_zero]

theorem posHomotopyRest_identity (u : M.posModel.carrier) :
    u - (M.posIncl ∘ₗ M.posProj) u -
      (M.posModel.d (M.posHomotopyRest u) + M.posHomotopyRest (M.posModel.d u)) =
      M.posNull (M.posModel.theta (Fin.last (m + 1)) u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posIncl, posProj, posHomotopyRest, posNull, LinearMap.comp_apply,
      LinearMap.neg_apply, LinearMap.add_apply, LinearMap.zero_apply, map_sub, map_add, map_neg,
      map_zero, Fp.p0_i2, Fp.p1_i2, Fp.p2_i2, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fp.p0_d,
      Fp.p1_d, Fp.p2_d, Fp.p1_theta_last hX, divDiffLast_d, divDiffLast_xl_last,
      d_xl_apply]
  · abel
  · abel
  · rw [xl_last_divDiffLast]
    abel

theorem posHomotopyLast_identity (u : M.posModel.carrier) :
    u - (0 : M.posModel.carrier →ₗ[k] M.posModel.carrier) u -
        (M.posModel.d (M.posHomotopyLast u) + M.posHomotopyLast (M.posModel.d u)) =
      M.posModel.theta (Fin.last (m + 1)) (M.posNull u) := by
  have hX := M.extend_xl_last_eq_xr_last
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyLast, posNull, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.zero_apply, map_sub, map_add, map_neg, map_zero, Fp.p0_i0,
      Fp.p1_i0, Fp.p2_i0, Fp.p0_lift, Fp.p1_lift, Fp.p0_d, Fp.p1_d, Fp.p2_d,
      Fp.p0_theta_last hX, Fp.p1_theta_last hX, Fp.p2_theta_last hX, sub_zero] <;>
    abel

theorem posProj_d (u : M.posModel.carrier) :
    M.posProj (M.posModel.d u) - (-M.d) (M.posProj u) =
      M.posBoundary (M.posModel.theta (Fin.last (m + 1)) u) := by
  simp only [posProj, posBoundary, LinearMap.comp_apply, LinearMap.neg_apply, map_sub, map_add,
    map_neg, Fp.p2_d, Fp.p1_theta_last M.extend_xl_last_eq_xr_last, evalLast_xl, evalLast_xl_last,
    evalLast_d]
  abel

theorem posIncl_d (c : M.carrier) : M.posIncl ((-M.d) c) = M.posModel.d (M.posIncl c) := by
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posIncl, LinearMap.comp_apply, LinearMap.neg_apply, map_neg, Fp.p0_i2, Fp.p1_i2,
      Fp.p2_i2, Fp.p0_d, Fp.p1_d, Fp.p2_d, constExtend_d, map_zero, neg_zero, add_zero, zero_sub]

theorem posProj_mem {a b : ℤ} {u : M.posModel.carrier} (hu : u ∈ M.posModel.piece a b) :
    M.posProj u ∈ M.piece (a + 1) (b + -1) := by
  have h := M.evalLast_mem ((Fp.mem_piece_iff _ _ a b u).mp hu).2.2
  rwa [sub_neg_eq_add] at h

theorem posIncl_mem {a b : ℤ} {c : M.carrier} (hc : c ∈ M.piece a b) :
    M.posIncl c ∈ M.posModel.piece (a + -1) (b + 1) := by
  refine (Fp.mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [posIncl, LinearMap.comp_apply, Fp.p0_i2, Fp.p1_i2, Fp.p2_i2, zero_mem]
  rw [show a + -1 - -1 = a by ring, add_sub_cancel_right]
  exact M.constExtend_mem hc

/-- The projection of the Koszul cochains. -/
def posCochainProj :
    (Finset (Fin (m + 1 + 1)) → M.posModel.carrier) →ₗ[k] (Finset (Fin (m + 1)) → M.carrier) :=
  LinearMap.compLeft M.posProj _ ∘ₗ restrictFamily k M.posModel.carrier (Fin.last (m + 1)) ∘ₗ
    shearFamily k M.posModel.carrier

/-- The inclusion of the Koszul cochains. -/
def posCochainIncl :
    (Finset (Fin (m + 1)) → M.carrier) →ₗ[k] (Finset (Fin (m + 1 + 1)) → M.posModel.carrier) :=
  unshearFamily k M.posModel.carrier ∘ₗ inRest k M.posModel.carrier ∘ₗ
    LinearMap.compLeft M.posIncl _

theorem posCochainProj_compLeft {f : Module.End k M.posModel.carrier} {f' : Module.End k M.carrier}
    (hf : ∀ u, M.posProj (f u) = f' (M.posProj u))
    (φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier) :
    M.posCochainProj (LinearMap.compLeft f _ φ) =
      LinearMap.compLeft f' _ (M.posCochainProj φ) := by
  simp only [posCochainProj, LinearMap.comp_apply, shearFamily_compLeft]
  exact funext fun J => hf _

theorem posCochainIncl_compLeft {f : Module.End k M.posModel.carrier} {f' : Module.End k M.carrier}
    (hf : ∀ c, M.posIncl (f' c) = f (M.posIncl c)) (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.posCochainIncl (LinearMap.compLeft f' _ φ) =
      LinearMap.compLeft f _ (M.posCochainIncl φ) := by
  simp only [posCochainIncl, LinearMap.comp_apply, ← unshearFamily_compLeft, ← inRest_compLeft]
  exact congrArg _ (congrArg _ (funext fun J => hf _))

theorem koszulD_posCochainProj (φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier) :
    M.koszulD (M.posCochainProj φ) = M.posCochainProj (M.posModel.koszulD φ) := by
  simp only [posCochainProj, LinearMap.comp_apply]
  rw [koszulD_compLeft_castSucc (N := M.posModel.shear) M.posProj_theta,
    ← shear_koszulD_shearFamily]
  exact congrArg _ (restrictFamily_last_koszulD M.posModel.shear _).symm

theorem koszulD_posCochainIncl (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.posModel.koszulD (M.posCochainIncl φ) = M.posCochainIncl (M.koszulD φ) := by
  simp only [posCochainIncl, LinearMap.comp_apply]
  rw [koszulD_unshearFamily]
  refine congrArg _ ((koszulD_inRest M.posModel.shear _).trans ?_)
  have h0 : LinearMap.compLeft (M.posModel.shear.theta (Fin.last (m + 1))) (Finset (Fin (m + 1)))
      (LinearMap.compLeft M.posIncl (Finset (Fin (m + 1))) φ) = 0 := by
    rw [shear_theta_last]
    exact funext fun J => M.theta_last_posIncl _
  rw [h0, map_zero, map_zero, add_zero,
    koszulDInit_compLeft_castSucc (N := M.posModel.shear) M.posIncl_theta]

theorem posCochainProj_posCochainIncl (φ : Finset (Fin (m + 1)) → M.carrier) :
    M.posCochainProj (M.posCochainIncl φ) = φ := by
  simp only [posCochainProj, posCochainIncl, LinearMap.comp_apply, shearFamily_unshearFamily,
    restrictFamily_inRest]
  exact funext fun J => (congrArg M.evalLast (Fp.p2_i2 _ _ _)).trans (M.evalLast_constExtend _)

theorem exists_posCochainProj_d_sub {φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier}
    (hφ : M.posModel.koszulD φ = 0) :
    ∃ χ, M.posCochainProj (LinearMap.compLeft M.posModel.d _ φ) -
      LinearMap.compLeft (-M.d) _ (M.posCochainProj φ) = M.koszulD χ := by
  refine ⟨LinearMap.compLeft M.posBoundary _ (signFamily k M.posModel.carrier
    (restrictLast k M.posModel.carrier (shearFamily k M.posModel.carrier φ))), ?_⟩
  rw [koszulD_compLeft_castSucc (N := M.posModel.shear) M.posBoundary_theta]
  refine Eq.trans ?_ (congrArg _ (compLeft_theta_last_restrictFamily M.posModel.shear
    (by rw [shear_koszulD_shearFamily, hφ, map_zero])))
  simp only [posCochainProj, LinearMap.comp_apply, shearFamily_compLeft, shear_theta_last]
  exact funext fun J => M.posProj_d _

theorem exists_posCochainIncl_proj_sub {φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier}
    (hφ : M.posModel.koszulD φ = 0) :
    ∃ χ, M.posCochainIncl (M.posCochainProj φ) - φ -
      (LinearMap.compLeft M.posModel.d _ ((-shearHalves M.posHomotopyRest M.posHomotopyLast) φ) +
        (-shearHalves M.posHomotopyRest M.posHomotopyLast) (LinearMap.compLeft M.posModel.d _ φ)) =
      M.posModel.koszulD χ := by
  have hBA : M.posCochainIncl (M.posCochainProj φ) =
      shearHalves (M.posIncl ∘ₗ M.posProj) 0 φ := by
    simp only [posCochainProj, posCochainIncl, shearHalves, LinearMap.comp_apply]
    refine congrArg _ (ext_last (k := k) ?_ ?_)
    · rw [restrictFamily_halves, restrictFamily_inRest]
      rfl
    · rw [restrictLast_halves, restrictLast_inRest]
      rfl
  rw [hBA]
  exact exists_sub_eq_koszulD_of_shearHalves M.posNull_theta M.posHomotopyRest_identity
    M.posHomotopyLast_identity hφ

theorem posCochainProj_mem {a j b : ℤ} {φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier}
    (hφ : φ ∈ M.posModel.hochschildCochain a j b) :
    M.posCochainProj φ ∈ M.hochschildCochain (a + 1) (j + 0) (b + -1) := by
  rw [add_zero j]
  have hg : IsThetaHom (M.posModel.shear.restrictVariables (Fin.last (m + 1)).succAbove) M 1 (-1)
      M.posProj :=
    IsThetaHom.of_castSucc_left M.posProj_theta fun _ _ _ hu => M.posProj_mem hu
  exact hg.compLeft_mem rfl rfl
    (restrictFamily_mem_hochschildCochain M.posModel.shear (Fin.last (m + 1)) a j b _
      (shearFamily_mem_hochschildCochain M.posModel hφ))

theorem posCochainIncl_mem {a j b : ℤ} {φ : Finset (Fin (m + 1)) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    M.posCochainIncl φ ∈ M.posModel.hochschildCochain (a + -1) (j + -0) (b + - -1) := by
  rw [neg_zero, add_zero j, neg_neg]
  have hG : IsThetaHom M (M.posModel.shear.restrictVariables (Fin.last (m + 1)).succAbove) (-1) 1
      M.posIncl :=
    IsThetaHom.of_castSucc_right M.posIncl_theta fun _ _ _ hc => M.posIncl_mem hc
  exact unshearFamily_mem_hochschildCochain M.posModel
    (inRest_mem_hochschildCochain M.posModel.shear (hG.compLeft_mem rfl rfl hφ))

end BimoduleComplex

end Soergel
