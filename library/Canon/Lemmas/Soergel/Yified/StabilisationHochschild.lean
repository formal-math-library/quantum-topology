import Canon.Lemmas.Soergel.Yified.StabilisationPositive
import Canon.Lemmas.Soergel.Yified.StabilisationNegative
import Canon.Lemmas.Soergel.Yified.StabilisationModel

/-!
# The retraction of a stabilised model on Hochschild cohomology

The Hochschild cohomology of the model of a crossing of the last two strands on a complex with a
variable added retracts, up to homotopy, onto that of the complex. The retraction commutes, up to
a scalar, with every operator of the complex acting componentwise on the model with that scalar on
the shifted term, maps the variables and generators of the last two strands to those of the last
one, and shifts the tridegrees.

## Main definitions

* `Soergel.BimoduleComplex.posOperator`, `Soergel.BimoduleComplex.negOperator`: the componentwise
  operators.
* `Soergel.BimoduleComplex.posRetract`, `posSection`, `posHomotopy` and their negative versions.

## Main results

* `Soergel.BimoduleComplex.posRetract_comp_posOperator`, `negRetract_comp_negOperator` and the
  other rules of `posRetract`, `posSection`, `posHomotopy`, `negRetract`, `negSection`,
  `negHomotopy`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

open TwistedAction

variable {k : Type} [CommRing k] {m : ℕ} (M : BimoduleComplex k (m + 1))

/-- An operator of `M` on the coefficients of the positive model, times `c` on the shifted
term. -/
def posOperator (f : M.biCentralizer) (c : k) : M.posModel.biCentralizer :=
  ⟨Fp.operator _ _ (Finsupp.mapRange.linearMap f.1) c,
    Fp.operator_mem_biCentralizer (M.extend_mapRange_mem_biCentralizer f) c⟩

/-- An operator of `M` on the coefficients of the negative model, times `c` on the shifted
term. -/
def negOperator (f : M.biCentralizer) (c : k) : M.negModel.biCentralizer :=
  ⟨Fm.operator _ _ (Finsupp.mapRange.linearMap f.1) c,
    Fm.operator_mem_biCentralizer (M.extend_mapRange_mem_biCentralizer f) c⟩

/-- The operator of `M` on the coefficients of `M.extend`. -/
def extendOperator (f : M.biCentralizer) : Module.End k M.extend.carrier :=
  Finsupp.mapRange.linearMap f.1

variable (f : M.biCentralizer) (c : k)

theorem posOperator_coe :
    (M.posOperator f c).1 = Fp.operator _ _ (M.extendOperator f) c :=
  rfl

theorem negOperator_coe :
    (M.negOperator f c).1 = Fm.operator _ _ (M.extendOperator f) c :=
  rfl

theorem evalLast_extendOperator (u : M.extend.carrier) :
    M.evalLast (M.extendOperator f u) = f.1 (M.evalLast u) :=
  M.evalLast_mapRange f.2 u

theorem divDiffLast_extendOperator (u : M.extend.carrier) :
    M.divDiffLast (M.extendOperator f u) = M.extendOperator f (M.divDiffLast u) :=
  M.divDiffLast_mapRange f.2 u

theorem extendOperator_constExtend (v : M.carrier) :
    M.extendOperator f (M.constExtend v) = M.constExtend (f.1 v) :=
  M.mapRange_constExtend f.1 v

theorem extendOperator_xl (i : Fin (m + 1 + 1)) (u : M.extend.carrier) :
    M.extend.xl i (M.extendOperator f u) = M.extendOperator f (M.extend.xl i u) :=
  ((mem_biHom_of_mem_biCentralizer (M.extend_mapRange_mem_biCentralizer f)).1 i u).symm

theorem posProj_posOperator (u : M.posModel.carrier) :
    M.posProj ((M.posOperator f c).1 u) = c • f.1 (M.posProj u) := by
  simp only [posProj, posOperator_coe, LinearMap.comp_apply, Fp.p2_operator, map_smul,
    evalLast_extendOperator]

theorem posIncl_posOperator (v : M.carrier) :
    M.posIncl (c • f.1 v) = (M.posOperator f c).1 (M.posIncl v) := by
  refine Fp.ext ?_ ?_ ?_ <;>
    simp only [posIncl, posOperator_coe, LinearMap.comp_apply, map_smul, Fp.p0_i2, Fp.p1_i2,
      Fp.p2_i2, Fp.p0_operator, Fp.p1_operator, Fp.p2_operator, extendOperator_constExtend,
      map_zero, smul_zero]

theorem posHomotopyRest_posOperator :
    M.posHomotopyRest ∘ₗ (M.posOperator f c).1 =
      (c • (M.posOperator f c).1) ∘ₗ M.posHomotopyRest := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyRest, posOperator_coe, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, LinearMap.smul_apply, map_smul, map_neg, map_zero, Fp.p0_lift,
      Fp.p1_lift, Fp.p2_lift, Fp.p0_operator, Fp.p1_operator, Fp.p2_operator, extendOperator_xl,
      divDiffLast_extendOperator, smul_neg, smul_zero]

theorem posHomotopyLast_posOperator :
    M.posHomotopyLast ∘ₗ (M.posOperator f c).1 =
      (c • (M.posOperator f c).1) ∘ₗ M.posHomotopyLast := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [posHomotopyLast, posOperator_coe, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, map_zero, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0, Fp.p0_operator, Fp.p1_operator,
      Fp.p2_operator, smul_zero]

theorem negProj_negOperator (u : M.negModel.carrier) :
    M.negProj ((M.negOperator f c).1 u) = f.1 (M.negProj u) := by
  simp only [negProj, negOperator_coe, LinearMap.add_apply, LinearMap.comp_apply, map_add,
    Fm.p1_operator, Fm.p2_operator, evalLast_extendOperator]
  exact congrArg _ ((mem_biHom_of_mem_biCentralizer f.2).1 _ _).symm

theorem negIncl_negOperator (v : M.carrier) :
    M.negIncl (f.1 v) = (M.negOperator f c).1 (M.negIncl v) := by
  refine Fm.ext ?_ ?_ ?_ <;>
    simp only [negIncl, negOperator_coe, LinearMap.comp_apply, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1,
      Fm.p0_operator, Fm.p1_operator, Fm.p2_operator, extendOperator_constExtend, map_zero,
      smul_zero]

theorem negHomotopyRest_negOperator :
    M.negHomotopyRest ∘ₗ (c • (M.negOperator f c).1) =
      (M.negOperator f c).1 ∘ₗ M.negHomotopyRest := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyRest, negOperator_coe, LinearMap.comp_apply, LinearMap.smul_apply,
      map_smul, map_zero, Fm.p0_i0, Fm.p1_i0, Fm.p2_i0, Fm.p0_operator, Fm.p1_operator,
      Fm.p2_operator, smul_zero]

theorem negHomotopyLast_negOperator :
    M.negHomotopyLast ∘ₗ (c • (M.negOperator f c).1) =
      (M.negOperator f c).1 ∘ₗ M.negHomotopyLast := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [negHomotopyLast, negOperator_coe, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_smul, map_neg, map_add, map_zero, Fm.p0_i0,
      Fm.p1_i0, Fm.p2_i0, Fm.p0_operator, Fm.p1_operator, Fm.p2_operator, extendOperator_xl,
      divDiffLast_extendOperator, smul_neg, smul_add, smul_zero]

theorem koszulD_posHomotopy (φ : Finset (Fin (m + 1 + 1)) → M.posModel.carrier) :
    M.posModel.koszulD ((-shearHalves M.posHomotopyRest M.posHomotopyLast) φ) =
      (-shearHalves M.posHomotopyRest M.posHomotopyLast) (M.posModel.koszulD φ) := by
  rw [LinearMap.neg_apply, map_neg, koszulD_shearHalves M.posHomotopyRest_theta
    M.posHomotopyLast_theta M.theta_last_posHomotopyRest, LinearMap.neg_apply]

/-- The projection of Hochschild cohomology of the positive model. -/
def posRetract : M.posModel.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ :=
  cochainMap M.posCochainProj M.koszulD_posCochainProj

/-- The section of the projection. -/
def posSection : M.HochschildTotal Finset.univ →ₗ[k] M.posModel.HochschildTotal Finset.univ :=
  cochainMap M.posCochainIncl M.koszulD_posCochainIncl

/-- The homotopy between the identity and the retraction. -/
def posHomotopy : Module.End k (M.posModel.HochschildTotal Finset.univ) :=
  cochainMap (-shearHalves M.posHomotopyRest M.posHomotopyLast) M.koszulD_posHomotopy

theorem posRetract_comp_posSection : M.posRetract ∘ₗ M.posSection = LinearMap.id :=
  cochainMap_comp_eq_id _ _ M.posCochainProj_posCochainIncl

theorem posSection_comp_posRetract_sub :
    M.posSection ∘ₗ M.posRetract - LinearMap.id =
      M.posModel.hochschildDifferential Finset.univ * M.posHomotopy +
        M.posHomotopy * M.posModel.hochschildDifferential Finset.univ :=
  cochainMap_comp_sub_id _ _ _ fun _ hφ => M.exists_posCochainIncl_proj_sub hφ

theorem posRetract_mem {a j b : ℤ} {z : M.posModel.HochschildTotal Finset.univ}
    (hz : z ∈ M.posModel.hochschildPiece Finset.univ a j b) :
    M.posRetract z ∈ M.hochschildPiece Finset.univ (a + 1) (j + 0) (b + -1) :=
  cochainMap_mem_hochschildPiece (fun _ _ _ _ => M.posCochainProj_mem) hz

theorem posSection_mem {a j b : ℤ} {z : M.HochschildTotal Finset.univ}
    (hz : z ∈ M.hochschildPiece Finset.univ a j b) :
    M.posSection z ∈ M.posModel.hochschildPiece Finset.univ (a + -1) (j + -0) (b + - -1) :=
  cochainMap_mem_hochschildPiece (fun _ _ _ _ => M.posCochainIncl_mem) hz

theorem posRetract_comp_differential :
    M.posRetract ∘ₗ M.posModel.hochschildDifferential Finset.univ =
      -(M.hochschildDifferential Finset.univ ∘ₗ M.posRetract) := by
  have h := cochainMap_comp_hochschildEnd M.koszulD_posCochainProj
    ⟨_, d_mem_biCentralizer M.posModel⟩ (-⟨M.d, d_mem_biCentralizer M⟩)
    fun φ hφ => M.exists_posCochainProj_d_sub hφ
  rw [map_neg, LinearMap.neg_comp] at h
  exact h

theorem differential_comp_posSection :
    M.posModel.hochschildDifferential Finset.univ ∘ₗ M.posSection =
      -(M.posSection ∘ₗ M.hochschildDifferential Finset.univ) := by
  have h := cochainMap_comp_hochschildEnd M.koszulD_posCochainIncl
    (-⟨M.d, d_mem_biCentralizer M⟩) ⟨_, d_mem_biCentralizer M.posModel⟩
    fun φ _ => exists_sub_eq_koszulD
      (M.posCochainIncl_compLeft (f := M.posModel.d) (f' := -M.d) M.posIncl_d φ)
  rw [map_neg, LinearMap.comp_neg] at h
  exact h.symm

/-- The projection commutes, up to the scalar, with every componentwise operator. -/
theorem posRetract_comp_posOperator :
    M.posRetract ∘ₗ M.posModel.hochschildEnd Finset.univ (M.posOperator f c) =
      c • (M.hochschildEnd Finset.univ f ∘ₗ M.posRetract) := by
  refine (cochainMap_comp_hochschildEnd M.koszulD_posCochainProj _ (c • f) fun φ _ =>
    exists_sub_eq_koszulD (M.posCochainProj_compLeft (M.posProj_posOperator f c) φ)).trans ?_
  rw [map_smul, LinearMap.smul_comp]
  rfl

/-- The section commutes, up to the scalar, with every componentwise operator. -/
theorem posOperator_comp_posSection :
    M.posModel.hochschildEnd Finset.univ (M.posOperator f c) ∘ₗ M.posSection =
      c • (M.posSection ∘ₗ M.hochschildEnd Finset.univ f) := by
  refine (cochainMap_comp_hochschildEnd M.koszulD_posCochainIncl (c • f) _ fun φ _ =>
    exists_sub_eq_koszulD (M.posCochainIncl_compLeft (M.posIncl_posOperator f c) φ)).symm.trans ?_
  rw [map_smul, LinearMap.comp_smul]
  rfl

/-- The homotopy commutes, up to the scalar, with every componentwise operator. -/
theorem posHomotopy_comp_posOperator :
    M.posHomotopy ∘ₗ M.posModel.hochschildEnd Finset.univ (M.posOperator f c) =
      c • (M.posModel.hochschildEnd Finset.univ (M.posOperator f c) ∘ₗ M.posHomotopy) := by
  refine (cochainMap_comp_hochschildEnd M.koszulD_posHomotopy _ (c • M.posOperator f c)
    fun φ _ => exists_sub_eq_koszulD ?_).trans ?_
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, shearHalves_compLeft,
      compLeft_shearHalves, M.posHomotopyRest_posOperator, M.posHomotopyLast_posOperator]
    rfl
  · rw [map_smul, LinearMap.smul_comp]
    rfl

theorem posRetract_comp_hochschildX_castSucc (q : Fin (m + 1)) :
    M.posRetract ∘ₗ hochschildX M.posModel Finset.univ q.castSucc =
      hochschildX M Finset.univ q ∘ₗ M.posRetract := by
  rw [hochschildX_eq_hochschildEnd_xr, hochschildX_eq_hochschildEnd_xr]
  exact cochainMap_comp_hochschildEnd M.koszulD_posCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (M.posCochainProj_compLeft
      (fun u => (congrArg M.evalLast (Fp.p2_xr _ _ _ _)).trans (M.evalLast_xr q _)) φ)

theorem posRetract_comp_hochschildX_last :
    M.posRetract ∘ₗ hochschildX M.posModel Finset.univ (Fin.last (m + 1)) =
      hochschildX M Finset.univ (Fin.last m) ∘ₗ M.posRetract := by
  rw [hochschildX_eq_hochschildEnd_xr]
  exact cochainMap_comp_hochschildEnd M.koszulD_posCochainProj _
    ⟨M.xl (Fin.last m), xl_mem_biCentralizer M _⟩ fun φ _ =>
      exists_sub_eq_koszulD (M.posCochainProj_compLeft (fun u =>
        (congrArg M.evalLast ((Fp.p2_xr _ _ _ _).trans
          (LinearMap.congr_fun M.extend_xl_last_eq_xr_last.symm _))).trans
            (M.evalLast_xl_last _)) φ)

theorem posRetract_comp_hochschildWedge_castSucc (q : Fin (m + 1)) :
    M.posRetract ∘ₗ M.posModel.hochschildWedge Finset.univ q.castSucc =
      M.hochschildWedge Finset.univ q ∘ₗ M.posRetract :=
  cochainMap_comp_hochschildWedge M.koszulD_posCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (by
      simp only [posCochainProj, LinearMap.comp_apply]
      rw [restrictFamily_shear_wedge_castSucc, familyWedge_compLeft])

theorem posRetract_comp_hochschildWedge_last :
    M.posRetract ∘ₗ M.posModel.hochschildWedge Finset.univ (Fin.last (m + 1)) =
      M.hochschildWedge Finset.univ (Fin.last m) ∘ₗ M.posRetract :=
  cochainMap_comp_hochschildWedge M.koszulD_posCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (by
      simp only [posCochainProj, LinearMap.comp_apply]
      rw [restrictFamily_shear_wedge_last, familyWedge_compLeft])

theorem koszulD_negHomotopy (φ : Finset (Fin (m + 1 + 1)) → M.negModel.carrier) :
    M.negModel.koszulD ((-shearHalves M.negHomotopyRest M.negHomotopyLast) φ) =
      (-shearHalves M.negHomotopyRest M.negHomotopyLast) (M.negModel.koszulD φ) := by
  rw [LinearMap.neg_apply, map_neg, koszulD_shearHalves M.negHomotopyRest_theta
    M.negHomotopyLast_theta M.theta_last_negHomotopyRest, LinearMap.neg_apply]

/-- The projection of Hochschild cohomology of the negative model. -/
def negRetract : M.negModel.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ :=
  cochainMap M.negCochainProj M.koszulD_negCochainProj

/-- The section of the projection. -/
def negSection : M.HochschildTotal Finset.univ →ₗ[k] M.negModel.HochschildTotal Finset.univ :=
  cochainMap M.negCochainIncl M.koszulD_negCochainIncl

/-- The homotopy between the identity and the retraction. -/
def negHomotopy : Module.End k (M.negModel.HochschildTotal Finset.univ) :=
  cochainMap (-shearHalves M.negHomotopyRest M.negHomotopyLast) M.koszulD_negHomotopy

theorem negRetract_comp_negSection : M.negRetract ∘ₗ M.negSection = LinearMap.id :=
  cochainMap_comp_eq_id _ _ M.negCochainProj_negCochainIncl

theorem negSection_comp_negRetract_sub :
    M.negSection ∘ₗ M.negRetract - LinearMap.id =
      M.negModel.hochschildDifferential Finset.univ * M.negHomotopy +
        M.negHomotopy * M.negModel.hochschildDifferential Finset.univ :=
  cochainMap_comp_sub_id _ _ _ fun _ hφ => M.exists_negCochainIncl_proj_sub hφ

theorem negRetract_mem {a j b : ℤ} {z : M.negModel.HochschildTotal Finset.univ}
    (hz : z ∈ M.negModel.hochschildPiece Finset.univ a j b) :
    M.negRetract z ∈ M.hochschildPiece Finset.univ (a + 3) (j + -1) (b + 0) :=
  cochainMap_mem_hochschildPiece (fun _ _ _ _ => M.negCochainProj_mem) hz

theorem negSection_mem {a j b : ℤ} {z : M.HochschildTotal Finset.univ}
    (hz : z ∈ M.hochschildPiece Finset.univ a j b) :
    M.negSection z ∈ M.negModel.hochschildPiece Finset.univ (a + -3) (j + - -1) (b + -0) :=
  cochainMap_mem_hochschildPiece (fun _ _ _ _ => M.negCochainIncl_mem) hz

theorem negRetract_comp_differential :
    M.negRetract ∘ₗ M.negModel.hochschildDifferential Finset.univ =
      M.hochschildDifferential Finset.univ ∘ₗ M.negRetract :=
  cochainMap_comp_hochschildEnd M.koszulD_negCochainProj ⟨_, d_mem_biCentralizer M.negModel⟩
    ⟨_, d_mem_biCentralizer M⟩ fun φ _ =>
      exists_sub_eq_koszulD (M.negCochainProj_compLeft M.negProj_d φ)

theorem differential_comp_negSection :
    M.negModel.hochschildDifferential Finset.univ ∘ₗ M.negSection =
      M.negSection ∘ₗ M.hochschildDifferential Finset.univ :=
  (cochainMap_comp_hochschildEnd M.koszulD_negCochainIncl ⟨_, d_mem_biCentralizer M⟩
    ⟨_, d_mem_biCentralizer M.negModel⟩ fun φ _ =>
      exists_sub_eq_koszulD (M.negCochainIncl_compLeft M.negIncl_d φ)).symm

/-- The projection commutes with every componentwise operator. -/
theorem negRetract_comp_negOperator :
    M.negRetract ∘ₗ M.negModel.hochschildEnd Finset.univ (M.negOperator f c) =
      M.hochschildEnd Finset.univ f ∘ₗ M.negRetract :=
  cochainMap_comp_hochschildEnd M.koszulD_negCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (M.negCochainProj_compLeft (M.negProj_negOperator f c) φ)

/-- The section commutes with every componentwise operator. -/
theorem negOperator_comp_negSection :
    M.negModel.hochschildEnd Finset.univ (M.negOperator f c) ∘ₗ M.negSection =
      M.negSection ∘ₗ M.hochschildEnd Finset.univ f :=
  (cochainMap_comp_hochschildEnd M.koszulD_negCochainIncl _ _ fun φ _ =>
    exists_sub_eq_koszulD (M.negCochainIncl_compLeft (M.negIncl_negOperator f c) φ)).symm

/-- The homotopy commutes, up to the scalar, with every componentwise operator. -/
theorem smul_negHomotopy_comp_negOperator :
    c • (M.negHomotopy ∘ₗ M.negModel.hochschildEnd Finset.univ (M.negOperator f c)) =
      M.negModel.hochschildEnd Finset.univ (M.negOperator f c) ∘ₗ M.negHomotopy := by
  refine Eq.trans ?_ (cochainMap_comp_hochschildEnd M.koszulD_negHomotopy
    (c • M.negOperator f c) (M.negOperator f c) fun φ _ => exists_sub_eq_koszulD ?_)
  · rw [map_smul, LinearMap.comp_smul]
    rfl
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, shearHalves_compLeft,
      compLeft_shearHalves, ← M.negHomotopyRest_negOperator f c,
      ← M.negHomotopyLast_negOperator f c]
    rfl

theorem negRetract_comp_hochschildX_castSucc (q : Fin (m + 1)) :
    M.negRetract ∘ₗ hochschildX M.negModel Finset.univ q.castSucc =
      hochschildX M Finset.univ q ∘ₗ M.negRetract := by
  rw [hochschildX_eq_hochschildEnd_xr, hochschildX_eq_hochschildEnd_xr]
  refine cochainMap_comp_hochschildEnd M.koszulD_negCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (M.negCochainProj_compLeft (fun u => ?_) φ)
  simp only [negProj, LinearMap.add_apply, LinearMap.comp_apply, map_add, Fm.p1_xr, Fm.p2_xr,
    evalLast_xr, M.xl_xr_comm_apply]

theorem negRetract_comp_hochschildX_last :
    M.negRetract ∘ₗ hochschildX M.negModel Finset.univ (Fin.last (m + 1)) =
      hochschildX M Finset.univ (Fin.last m) ∘ₗ M.negRetract := by
  rw [hochschildX_eq_hochschildEnd_xr]
  refine cochainMap_comp_hochschildEnd M.koszulD_negCochainProj _
    ⟨M.xl (Fin.last m), xl_mem_biCentralizer M _⟩ fun φ _ =>
      exists_sub_eq_koszulD (M.negCochainProj_compLeft (fun u => ?_) φ)
  simp only [negProj, LinearMap.add_apply, LinearMap.comp_apply, map_add, Fm.p1_xr, Fm.p2_xr,
    ← M.extend_xl_last_eq_xr_last, evalLast_xl_last]

theorem negRetract_comp_hochschildWedge_castSucc (q : Fin (m + 1)) :
    M.negRetract ∘ₗ M.negModel.hochschildWedge Finset.univ q.castSucc =
      M.hochschildWedge Finset.univ q ∘ₗ M.negRetract :=
  cochainMap_comp_hochschildWedge M.koszulD_negCochainProj _ _ fun φ _ =>
    exists_sub_eq_koszulD (by
      simp only [negCochainProj, LinearMap.comp_apply]
      rw [restrictLast_wedge_castSucc, familyWedge_compLeft])

theorem negRetract_comp_hochschildWedge_last :
    M.negRetract ∘ₗ M.negModel.hochschildWedge Finset.univ (Fin.last (m + 1)) =
      M.hochschildWedge Finset.univ (Fin.last m) ∘ₗ M.negRetract :=
  cochainMap_comp_hochschildWedge M.koszulD_negCochainProj _ _ fun _ hφ =>
    M.exists_negCochainProj_wedge_last_sub hφ

end BimoduleComplex

end Soergel
