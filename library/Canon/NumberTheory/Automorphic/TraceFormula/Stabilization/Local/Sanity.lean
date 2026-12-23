import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Local
import Mathlib.Analysis.Complex.Convex
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section

namespace Endoscopy.StabilizationLocalSanity

open Endoscopy TraceFormula

/-- `GL_1(ℂ)` is commutative. -/
theorem gl1_mul_comm (a b : Matrix.GeneralLinearGroup (Fin 1) ℂ) : a * b = b * a := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- `-1 ∈ GL_1(ℂ)` has order `2`. -/
theorem orderOf_neg_one_gl1 : orderOf (-1 : Matrix.GeneralLinearGroup (Fin 1) ℂ) = 2 := by
  refine orderOf_eq_prime (by rw [neg_one_sq]) fun h => ?_
  have := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℂ =>
    (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  norm_num at this

/-- The trivial subgroup is connected. -/
theorem connectedSpace_bot : ConnectedSpace (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) :=
  { isPreconnected_univ := Set.subsingleton_univ.isPreconnected, toNonempty := inferInstance }

/-- The scalar embedding `ℂ → M_1(ℂ)` is continuous. -/
theorem continuous_scalar_one :
    Continuous ((Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i; fin_cases j
  simpa using continuous_id'

/-- `Ĝ = GL_1(ℂ)`. -/
abbrev G1 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊤

theorem G1_mul_comm (a b : G1) : a * b = b * a := Subtype.ext (gl1_mul_comm _ _)

/-- `u ↦ (u)`, `ℂˣ → GL_1(ℂ)`. -/
def scal : ℂˣ →* G1 :=
  (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).codRestrict ⊤
    fun _ => Subgroup.mem_top _

theorem scal_apply (u : ℂˣ) :
    (((scal u : G1) : Matrix.GeneralLinearGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = u := by
  simp [scal]

theorem continuous_scal : Continuous scal :=
  continuous_induced_rng.2 (Units.continuous_map continuous_scalar_one)

/-- `2 ∈ ℂˣ`. -/
def two : ℂˣ := Units.mk0 2 two_ne_zero

theorem scal_two_ne_inv : (scal two)⁻¹ ≠ scal two := fun h => by
  have h' : (((scal two⁻¹ : G1) : Matrix.GeneralLinearGroup (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (((scal two : G1) : Matrix.GeneralLinearGroup (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by rw [map_inv, h]
  rw [scal_apply, scal_apply] at h'
  norm_num [two] at h'

/-- `scal(ℂˣ)` contains `1` and is connected, so lies in the identity component of `GL_1(ℂ)`. -/
theorem range_scal_subset : Set.range scal ⊆ connectedComponent 1 :=
  (isPreconnected_range continuous_scal).subset_connectedComponent ⟨1, map_one scal⟩

/-- Inversion, an automorphism of the commutative `GL_1(ℂ)`. -/
def invAut : MulAut G1 where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv g := inv_inv g
  right_inv g := inv_inv g
  map_mul' a b := by rw [mul_inv_rev]; exact G1_mul_comm _ _

theorem invAut_apply (g : G1) : invAut g = g⁻¹ := rfl

/-- `ℤ` acting on `ℂˣ` through inversion: `ᴸG = ℂˣ ⋊ ℤ`. -/
def ρInv : Multiplicative ℤ →* MulAut G1 := zpowersHom (MulAut G1) invAut

theorem ρInv_one : ρInv (Multiplicative.ofAdd 1) = invAut := by simp [ρInv]

/-- `ᴸG = ℂˣ ⋊ ℤ`. -/
abbrev LGinv : Type := G1 ⋊[ρInv] Multiplicative ℤ

/-- `Ĝ = 1`. -/
abbrev G0 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊥

instance : ConnectedSpace G0 := connectedSpace_bot

/-- `ᴸG = 1 × 1`. -/
abbrev LG0 : Type := G0 ⋊[(1 : Unit →* MulAut G0)] Unit

/-- `μ₂ = ⟨-1⟩ ≤ GL_1(ℂ)`, discrete. -/
abbrev Mu2 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := Subgroup.zpowers (-1)

theorem mu2_mul_comm (a b : Mu2) : a * b = b * a := Subtype.ext (gl1_mul_comm _ _)

/-- `ᴸG = μ₂ × 1`. -/
abbrev LMu2 : Type := Mu2 ⋊[(1 : Unit →* MulAut Mu2)] Unit

/-- The trivial datum `(G, ᴸG, 1, id)` for connected `Ĝ` (as in the `Endoscopy.Transfer` checks). -/
def trivialDatum {W : Type} [Group W] [TopologicalSpace W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} (ρG : W →* MulAut Ghat) {ι : Type}
    (D : ι → Subgroup W) [ConnectedSpace Ghat] (hopen : IsOpen (ρG.ker : Set W))
    (hfin : ρG.ker.FiniteIndex) :
    LanglandsShelstadDatum ρG D where
  Hhat := Ghat
  ρH := ρG
  isOpen_ker := hopen
  finiteIndex_ker := hfin
  φ := ρG
  outer_eq _ := ⟨1, fun _ => by simp⟩
  s := 1
  isSemisimple_s := by
    simp only [OneMemClass.coe_one, Units.val_one, Matrix.toLin'_one]
    exact Module.End.isSemisimple_id
  η := MonoidHom.id Ghat
  isEmbedding_η := Topology.IsEmbedding.id
  ξ := ⟨MonoidHom.id _, fun _ => rfl, fun _ => rfl, continuous_fst.prodMk continuous_snd⟩
  range_eq := by
    have : (Subgroup.centralizer {(1 : Ghat)} : Set Ghat) = Set.univ :=
      Set.eq_univ_of_forall fun g => Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
    rw [this, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.eq_univ_of_forall fun g => ⟨g, rfl⟩
  exists_cocycle := ⟨fun _ => 1, fun _ => Subgroup.one_mem _, fun _ => by simp,
    fun _ => ⟨1, Subgroup.one_mem _, fun _ _ => by simp⟩⟩

/-- `S₃ → GL_3(ℂ)`, by permutation matrices. -/
def permGL : Equiv.Perm (Fin 3) →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (Matrix.permMatrixHom (n := Fin 3) (R := ℂ)).toHomUnits

/-- `Ĝ = S₃ ≤ GL_3(ℂ)`, a finite (hence discrete) non-abelian toy dual group. -/
abbrev S3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℂ) := permGL.range

instance : Finite S3 := (Set.finite_range permGL).to_subtype

/-- `s' = (0 1) ∈ S₃`. -/
def sw01 : S3 := ⟨permGL (Equiv.swap 0 1), Equiv.swap 0 1, rfl⟩

/-- `(1 2) ∈ S₃`. -/
def sw12 : S3 := ⟨permGL (Equiv.swap 1 2), Equiv.swap 1 2, rfl⟩

/-- `ᴸG = S₃ × 1`. -/
abbrev LS3 : Type := S3 ⋊[(1 : Unit →* MulAut S3)] Unit

/-- `M̂ = ⟨(0 1)⟩ = {1, (0 1)}`, abelian. -/
abbrev M01 : Subgroup S3 := Subgroup.zpowers sw01

/-- `ℳ' = ᴸM = M̂ × 1 ≤ ᴸG` (`M' = M*`). -/
abbrev LM01 : Subgroup LS3 := M01.map SemidirectProduct.inl

/-- `(0 1)² = 1`. -/
theorem sw01_mul_self : sw01 * sw01 = 1 := by
  refine Subtype.ext ?_
  show permGL (Equiv.swap 0 1) * permGL (Equiv.swap 0 1) = 1
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- `(0 1)` and `(1 2)` do not commute: `(0 1)` is not central in `S₃`. -/
theorem sw01_mul_sw12_ne : sw01 * sw12 ≠ sw12 * sw01 := by
  intro h
  have h1 := congrArg (fun g : S3 => ((g : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ) 0 1) h
  simp [sw01, sw12, permGL, Matrix.mul_apply, Fin.sum_univ_three, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.swap_apply_def] at h1

/-- `⟨(0 1)⟩ = {1, (0 1)}`. -/
theorem eq_one_or_eq_sw01 {s : S3} (hs : s ∈ M01) : s = 1 ∨ s = sw01 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  have h2 : sw01 ^ (2 : ℤ) = 1 := by rw [zpow_two, sw01_mul_self]
  rw [zpow_eq_zpow_emod k h2]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] <;> simp

/-- Degenerate: `Z(1)^Γ = 1`. -/
theorem fixedCenter_bot {W : Type*} [Group W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (ℳ : Subgroup (Ghat ⋊[ρG] W)) : fixedCenter ℳ ⊥ = ⊥ := by
  simp [fixedCenter]

/-- Agreement: with `Γ` acting through `ℳ = 1`, `Z(Ĝ)^Γ` is Mathlib's `Subgroup.center Ĝ`. -/
theorem fixedCenter_bot_top {W : Type*} [Group W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat} :
    fixedCenter (⊥ : Subgroup (Ghat ⋊[ρG] W)) ⊤ = Subgroup.center Ghat := by
  ext z
  simp [fixedCenter, Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]

/-- For `μ₂` with trivial `Γ`, `Z(Ĝ)^Γ = μ₂` (all of `Ĝ`, not the fallback `1`). -/
theorem fixedCenter_mu2_top : fixedCenter (⊤ : Subgroup LMu2) ⊤ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨Subgroup.mem_top z,
    Subgroup.mem_centralizer_iff.mpr fun g _ => mu2_mul_comm g z⟩,
    Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_iff.mpr fun x _ => ?_)⟩
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, MonoidHom.one_apply, MulAut.one_apply]
    exact mu2_mul_comm _ _
  · simp

/-- Non-instance: for `ℂˣ ⋊ ℤ` (inversion), `2 ∉ Z(Ĝ)^Γ = μ₂` although `2` is central in `Ĝ`. -/
theorem scal_two_not_mem_fixedCenter : scal two ∉ fixedCenter (⊤ : Subgroup LGinv) ⊤ := by
  intro h
  have h3 := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp h).2)
    (SemidirectProduct.inr (Multiplicative.ofAdd 1)) (Subgroup.mem_top _)
  have h4 := congrArg SemidirectProduct.left h3
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, one_mul, mul_one, ρInv_one,
    invAut_apply] at h4
  exact scal_two_ne_inv h4

/-- Characterisation: `Z(Ĝ)^Γ ≤ Z(Ĝ)` whatever `ℳ` is, so a class of `Ĝ ⧸ Z(Ĝ)^Γ` meeting
`Z(Ĝ)` lies in `Z(Ĝ)`. -/
theorem fixedCenter_top_le_center {W : Type*} [Group W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (ℳ : Subgroup (Ghat ⋊[ρG] W)) : fixedCenter ℳ ⊤ ≤ Subgroup.center Ghat := fun _ hz =>
  Subgroup.mem_center_iff.mpr fun g => Subgroup.mem_centralizer_iff.mp
    (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hz).1).2 g (Subgroup.mem_top g)

/-- For `ℳ' = ᴸM`, `M̂ = ⟨(0 1)⟩ ≤ S₃`: `(0 1) ∈ Z(M̂)^Γ` although `(0 1) ∉ Z(Ĝ)`. -/
theorem sw01_mem_fixedCenter : sw01 ∈ fixedCenter LM01 M01 := by
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨Subgroup.mem_zpowers sw01,
    Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩, Subgroup.mem_comap.mpr
      (Subgroup.mem_centralizer_iff.mpr fun x hx => ?_)⟩
  · rcases eq_one_or_eq_sw01 hg with rfl | rfl <;> simp
  · obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_mul, ← map_mul]
    rcases eq_one_or_eq_sw01 hm with rfl | rfl <;> simp

/-- Agreement: `Ĝ_s` is the image of `Subgroup.connectedComponentOfOne` of `Cent(s, Ĝ)`, i.e. the
set `connectedComponentIn (Cent(s, Ĝ)) 1` of `LanglandsShelstadDatum.range_eq`. -/
theorem connectedCentralizer_coe {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (s : Ghat) :
    (connectedCentralizer s : Set Ghat) = Subtype.val ''
        (Subgroup.connectedComponentOfOne (Subgroup.centralizer {s}) :
          Set (Subgroup.centralizer {s})) ∧
      (connectedCentralizer s : Set Ghat) =
        connectedComponentIn (Subgroup.centralizer {s} : Set Ghat) 1 := by
  refine ⟨Subgroup.coe_map _ _, ?_⟩
  rw [connectedComponentIn_eq_image (Subgroup.one_mem _)]
  exact Subgroup.coe_map _ _

/-- `Ĝ_1 = Ĝ` for `Ĝ = GL_1(ℂ)`: it contains `2` (the fallback `1` does not). -/
theorem scal_two_mem_connectedCentralizer : scal two ∈ connectedCentralizer (1 : G1) := by
  have hc : (Subgroup.centralizer {(1 : G1)} : Set G1) = Set.univ :=
    Set.eq_univ_of_forall fun g => Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  show scal two ∈ (connectedCentralizer (1 : G1) : Set G1)
  rw [(connectedCentralizer_coe 1).2, hc, connectedComponentIn_univ]
  exact range_scal_subset ⟨two, rfl⟩

/-- Characterisation: for a finite (discrete) `Ĝ`, `Ĝ_s = Cent(s, Ĝ)° = 1`. -/
theorem connectedCentralizer_eq_bot_of_finite {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} [Finite Ghat] (s : Ghat) :
    connectedCentralizer s = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  have hy' : y ∈ connectedComponent (1 : Subgroup.centralizer {s}) := hy
  rw [connectedComponent_eq_singleton] at hy'
  rw [Set.mem_singleton_iff.mp hy', map_one]
  exact Subgroup.one_mem _

/-- For `M = G = ℂˣ ⋊ ℤ` and `s_M = 2`, the class of `s' = 2` lies in `E_{M'}(G)`. -/
theorem mk_scal_two_mem_inducedEndoscopicData :
    (QuotientGroup.mk (scal two) : G1 ⧸ fixedCenter (⊤ : Subgroup LGinv) ⊤) ∈
      inducedEndoscopicData (⊤ : Subgroup LGinv) ⊤ (scal two) :=
  ⟨scal two, show (scal two)⁻¹ * scal two ∈ fixedCenter (⊤ : Subgroup LGinv) ⊤ by
    rw [inv_mul_cancel]; exact Subgroup.one_mem _, rfl⟩

/-- Non-instance: with `s_M = 2 ∉ Z(M̂)^Γ`, the class of `s' = 1` is not in `E_{M'}(G)` (it is
exactly when `s_M ∈ Z(M̂)^Γ`). -/
theorem mk_one_not_mem_inducedEndoscopicData :
    (QuotientGroup.mk 1 : G1 ⧸ fixedCenter (⊤ : Subgroup LGinv) ⊤) ∉
      inducedEndoscopicData (⊤ : Subgroup LGinv) ⊤ (scal two) := by
  rintro ⟨s, hs, hs1⟩
  have h1 := QuotientGroup.eq.mp hs1
  rw [mul_one] at h1
  have h2 := Subgroup.inv_mem _ (Subgroup.mul_mem _ hs h1)
  rw [mul_inv_cancel_right, inv_inv] at h2
  exact scal_two_not_mem_fixedCenter h2

/-- Degenerate: for `Ĝ = 1` and `G` quasisplit, `E^0_{M*}(G) = E_{M*}(G) − {G*} = ∅`. -/
theorem inducedEndoscopicDataZero_bot :
    inducedEndoscopicDataZero True (⊤ : Subgroup LG0) ⊤ 1 = ∅ := by
  rw [inducedEndoscopicDataZero, if_pos trivial, Set.sdiff_eq_empty]
  rintro _ ⟨s, -, rfl⟩
  exact ⟨s, Subgroup.mem_center_iff.mpr fun _ => Subsingleton.elim _ _, rfl⟩

/-- For `G` not quasisplit, `G* = [1]` stays in `E^0_{M*}(G) = E_{M*}(G)`. -/
theorem mk_one_mem_inducedEndoscopicDataZero_false :
    (QuotientGroup.mk 1 : G0 ⧸ fixedCenter (⊤ : Subgroup LG0) ⊤) ∈
      inducedEndoscopicDataZero False (⊤ : Subgroup LG0) ⊤ 1 := by
  rw [inducedEndoscopicDataZero, if_neg not_false]
  exact ⟨1, show (1 : G0)⁻¹ * 1 ∈ fixedCenter (⊤ : Subgroup LG0) ⊤ by
    rw [inv_one, one_mul]; exact Subgroup.one_mem _, rfl⟩

/-- The class of the non-central `(0 1)` is not the class `G*` of a central element. -/
theorem mk_sw01_not_mem_center :
    (QuotientGroup.mk sw01 : S3 ⧸ fixedCenter LM01 ⊤) ∉
      QuotientGroup.mk '' (Subgroup.center S3 : Set S3) := by
  rintro ⟨z, hz, hzd⟩
  have h := fixedCenter_top_le_center LM01 (QuotientGroup.eq.mp hzd)
  have hd : sw01 ∈ Subgroup.center S3 := by
    have := Subgroup.mul_mem _ hz h
    rwa [mul_inv_cancel_left] at this
  exact sw01_mul_sw12_ne (Subgroup.mem_center_iff.mp hd sw12).symm

/-- Test (`Ĝ = S₃`, `M̂ = ⟨(0 1)⟩`, `M' = M*`, `G` quasisplit): `E^0_{M*}(G) = {[(0 1)]}`,
non-empty (`E_{M*}(G) = {G*, [(0 1)]}`). -/
theorem inducedEndoscopicDataZero_S3 :
    inducedEndoscopicDataZero True LM01 M01 1 = {QuotientGroup.mk sw01} := by
  rw [inducedEndoscopicDataZero, if_pos trivial]
  ext c
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hc⟩
    change (1 : S3)⁻¹ * s ∈ fixedCenter LM01 M01 at hs
    rw [inv_one, one_mul] at hs
    rcases eq_one_or_eq_sw01 (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp hs).1).1 with rfl | rfl
    · exact absurd ⟨1, Subgroup.one_mem _, rfl⟩ hc
    · rfl
  · rintro rfl
    exact ⟨⟨sw01, show (1 : S3)⁻¹ * sw01 ∈ fixedCenter LM01 M01 by
      rw [inv_one, one_mul]; exact sw01_mem_fixedCenter, rfl⟩, mk_sw01_not_mem_center⟩

/-- `ι_{M'}(G, G')` at the class of `s'` (used below). -/
theorem endoscopicCoefficient_mk {W : Type*} [Group W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (ℳ : Subgroup (Ghat ⋊[ρG] W)) (Mhat : Subgroup Ghat) (s : Ghat) :
    endoscopicCoefficient ℳ Mhat (QuotientGroup.mk s) =
      ((fixedCenter ℳ Mhat).relIndex (fixedCenter ℳ (ℳ.comap SemidirectProduct.inl)) : ℚ) /
        (fixedCenter ℳ ⊤).relIndex (fixedCenter ℳ (connectedCentralizer s)) := rfl

/-- Characterisation: `ι_{M'}(G, G') = 0` when `Z(Ĝ')^Γ / Z(Ĝ)^Γ` is infinite (`G'` not
elliptic). -/
theorem endoscopicCoefficient_eq_zero {W : Type*} [Group W] {n : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (ℳ : Subgroup (Ghat ⋊[ρG] W)) (Mhat : Subgroup Ghat) (s : Ghat)
    (h : (fixedCenter ℳ ⊤).relIndex (fixedCenter ℳ (connectedCentralizer s)) = 0) :
    endoscopicCoefficient ℳ Mhat (QuotientGroup.mk s) = 0 := by
  rw [endoscopicCoefficient_mk, h, Nat.cast_zero, div_zero]

/-- Test (toy `Ĝ = μ₂`, `M̂ = 1`, `M̂' = μ₂`): `ι = |Z(M̂')^Γ / Z(M̂)^Γ| = 2`. -/
theorem endoscopicCoefficient_mu2 :
    endoscopicCoefficient (⊤ : Subgroup LMu2) ⊥ (QuotientGroup.mk 1) = 2 := by
  have hnum : (fixedCenter (⊤ : Subgroup LMu2) ⊥).relIndex
      (fixedCenter (⊤ : Subgroup LMu2) ((⊤ : Subgroup LMu2).comap SemidirectProduct.inl)) = 2 := by
    rw [Subgroup.comap_top, fixedCenter_mu2_top, fixedCenter_bot, Subgroup.relIndex_bot_left,
      Subgroup.card_top, Nat.card_zpowers, orderOf_neg_one_gl1]
  have hden : (fixedCenter (⊤ : Subgroup LMu2) ⊤).relIndex
      (fixedCenter (⊤ : Subgroup LMu2) (connectedCentralizer (1 : Mu2))) = 1 := by
    rw [fixedCenter_mu2_top, Subgroup.relIndex_top_left]
  rw [endoscopicCoefficient_mk, hnum, hden]
  norm_num

/-- Test (`Ĝ = S₃`, `M' = M*`, `s' = (0 1)`): `Ĝ' = Cent((0 1), S₃)° = 1`, so
`ι_{M*}(G, G') = |Z(M̂)^Γ / Z(M̂)^Γ| · |1 / 1|⁻¹ = 1`, non-zero (`G'` elliptic). -/
theorem endoscopicCoefficient_S3 :
    endoscopicCoefficient LM01 M01 (QuotientGroup.mk sw01) = 1 := by
  rw [endoscopicCoefficient_mk,
    Subgroup.comap_map_eq_self_of_injective SemidirectProduct.inl_injective,
    connectedCentralizer_eq_bot_of_finite, Subgroup.relIndex_self, fixedCenter_bot,
    Subgroup.relIndex_bot_right]
  norm_num

/-- Every endoscopic datum of `ᴸG = ℂˣ ⋊ ℤ` (inversion) has `ρ'(1) ≠ 1`. -/
theorem datum_ρH_ne_one {ι : Type*} {D : ι → Subgroup (Multiplicative ℤ)}
    (E : LanglandsShelstadDatum ρInv D) : E.ρH (Multiplicative.ofAdd 1) ≠ 1 := by
  intro hρ
  obtain ⟨h0, hφ⟩ := E.outer_eq (Multiplicative.ofAdd 1)
  have hxr : (E.ξ.toHom (SemidirectProduct.inr (Multiplicative.ofAdd 1))).right =
      Multiplicative.ofAdd 1 := E.ξ.right_toHom _
  have key : ∀ h, (E.η h)⁻¹ = E.η h := by
    intro h
    have e1 : (SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl h :
        E.Hhat ⋊[E.φ] Multiplicative ℤ) = SemidirectProduct.inl (E.φ (Multiplicative.ofAdd 1) h) *
          SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
      ext <;> simp
    have e2 := congrArg (fun y => (E.ξ.toHom y).left) e1
    simp only [map_mul, E.ξ.toHom_inl, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, hxr] at e2
    rw [hφ, hρ, MulAut.one_apply, map_mul, map_mul, map_inv, G1_mul_comm (E.η h0) (E.η h),
      mul_inv_cancel_right, ρInv_one, invAut_apply, G1_mul_comm (E.η h) _] at e2
    exact mul_left_cancel e2
  have hc : (Subgroup.centralizer {E.s} : Set G1) = Set.univ :=
    Set.eq_univ_of_forall fun g => Subgroup.mem_centralizer_singleton_iff.mpr (G1_mul_comm _ _)
  have hmem : scal two ∈ (E.η.range : Set G1) := by
    rw [E.range_eq, hc, connectedComponentIn_univ]
    exact range_scal_subset ⟨two, rfl⟩
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.mp hmem
  have := key h
  rw [hh] at this
  exact scal_two_ne_inv this

/-- Non-instance: no datum of `ℂˣ ⋊ ℤ` (inversion) is unramified where the inertia is all of `ℤ`. -/
theorem not_isUnramifiedOutside_inv (E : LanglandsShelstadDatum ρInv fun _ : Unit => ⊤) :
    ¬ E.IsUnramifiedOutside (fun _ => ⊤) ∅ := fun h =>
  datum_ρH_ne_one E (h () (fun h' => (Set.mem_empty_iff_false _).mp h') _ (Subgroup.mem_top _))

/-- The trivial datum of `Ĝ = 1` (trivial `W`-action) is unramified outside `∅`. -/
theorem trivialDatum_isUnramifiedOutside :
    (trivialDatum (1 : Multiplicative ℤ →* MulAut G0) (fun _ : Unit => ⊤) (isOpen_discrete _)
      (by rw [MonoidHom.ker_one]; infer_instance)).IsUnramifiedOutside
      (fun _ => ⊤) ∅ :=
  fun _ _ _ _ => rfl

/-- The class of the trivial datum of `Ĝ = 1` lies in `E_ell(G, ∅)`. -/
theorem trivialDatum_mem_ellipticEndoscopicDataUnramified :
    (Quot.mk _ ⟨trivialDatum (1 : Multiplicative ℤ →* MulAut G0) (fun _ : Unit => ⊤)
          (isOpen_discrete _) (by rw [MonoidHom.ker_one]; infer_instance),
        fun _ _ => Subgroup.mem_center_iff.mpr fun _ => Subsingleton.elim _ _⟩ :
      EllipticEndoscopicData (1 : Multiplicative ℤ →* MulAut G0) fun _ : Unit => ⊤) ∈
    ellipticEndoscopicDataUnramified (1 : Multiplicative ℤ →* MulAut G0) (fun _ : Unit => ⊤)
      (fun _ => ⊤) ∅ :=
  ⟨_, rfl, trivialDatum_isUnramifiedOutside⟩

/-- Non-instance: for `ℂˣ ⋊ ℤ` (inversion) with everywhere-full inertia, `E_ell(G, ∅) = ∅`. -/
theorem ellipticEndoscopicDataUnramified_inv_eq_empty :
    ellipticEndoscopicDataUnramified ρInv (fun _ : Unit => ⊤) (fun _ => ⊤) ∅ = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨E, -, hE⟩
  exact not_isUnramifiedOutside_inv E.1 hE

/-- `Δ_M(δ, ·) = 2·[true]`, `I_M(true, f) = 5f`: `I_M(δ, 1) = 10`. -/
theorem transferLinearForm_example :
    transferLinearForm (H := ℂ) (fun _ : Unit => Finsupp.single true (2 : ℂ))
      (fun b : Bool => if b then (5 : ℂ) • LinearMap.id else (7 : ℂ) • LinearMap.id) () 1 = 10 := by
  norm_num [transferLinearForm, Finsupp.sum_single_index]

/-- Agreement (the spectral variant, p. 228): on characters `f_G(π)` and the spectral transfer
factors, `I_M(φ', f) = Σ_π Δ(φ', π) f_G(π)` is `Endoscopy.gradedTransfer`. -/
theorem transferLinearForm_eq_gradedTransfer {V Φ' T : Type*} [AddCommGroup V] [Module ℂ V]
    (Δ : Φ' → T →₀ ℂ) (fG : T → Module.Dual ℂ V) (f : V) (φ' : Φ') :
    transferLinearForm Δ fG φ' f = gradedTransfer Δ fG f φ' := by
  simp [transferLinearForm, gradedTransfer, Finsupp.sum, LinearMap.sum_apply]

/-- Characterisation: for `δ` the image of `γ'` (`Δ_M(δ, ·) = [γ']`), `I_M(δ, ·) = I_M(γ', ·)`. -/
theorem transferLinearForm_single_one {H D Γ : Type*} [AddCommGroup H] [Module ℂ H] (γ' : Γ)
    (IM : Γ → Module.Dual ℂ H) (δ : D) :
    transferLinearForm (fun _ => Finsupp.single γ' (1 : ℂ)) IM δ = IM γ' := by
  simp [transferLinearForm, Finsupp.sum_single_index]

/-- Spectral (29.13) (p. 228): with `I_M(φ', ·) = Σ_π Δ(φ', π) f_G(π)` on the spectral transfer
factors of `tr(φ')`, `S^G_M(M', φ', ·) = tr(φ') − Σ_{G' ∈ E^0_{M'}(G)} ι_{M'}(G, G') Ŝ(φ', ·)`. -/
theorem stableLinearForm_spectralTransferFactor {V Φ' T 𝔈 : Type*} [AddCommGroup V]
    [Module ℂ V] (fG : T → Module.Dual ℂ V) (hfG : LinearIndependent ℂ fG)
    (tr : Φ' → Module.Dual ℂ V) (htr : ∀ φ', tr φ' ∈ Submodule.span ℂ (Set.range fG))
    (E0 : Set 𝔈) (ι : 𝔈 → ℚ) (S : 𝔈 → Module.Dual ℂ V) (φ' : Φ') :
    stableLinearForm E0 ι S (transferLinearForm (spectralTransferFactor fG hfG tr htr) fG φ') =
      tr φ' - ∑ᶠ G' ∈ E0, (ι G' : ℂ) • S G' := by
  have h : Finsupp.linearCombination ℂ fG (hfG.repr ⟨tr φ', htr φ'⟩) = tr φ' :=
    hfG.linearCombination_repr _
  rw [stableLinearForm, transferLinearForm, spectralTransferFactor]
  conv_rhs => rw [← h, Finsupp.linearCombination_apply]

/-- Test ((29.12), `G` not quasisplit): `ι = (2, 0)`, `S = (3, 5)`: `I^E_M = 6`. -/
theorem endoscopicLinearForm_example :
    endoscopicLinearForm (H := ℂ) False Set.univ (fun b : Bool => if b then (2 : ℚ) else 0)
      (fun b => if b then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      ((7 : ℂ) • LinearMap.id) 1 = 6 := by
  rw [endoscopicLinearForm, if_neg not_false, finsum_mem_univ, finsum_eq_sum_of_fintype,
    Fintype.sum_bool]
  norm_num

/-- Test ((29.14), `G` quasisplit): `I^E_M(δ', ·) = I_M(δ, ·) = 7`. -/
theorem endoscopicLinearForm_quasisplit :
    endoscopicLinearForm (H := ℂ) True Set.univ (fun b : Bool => if b then (2 : ℚ) else 0)
      (fun b => if b then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      ((7 : ℂ) • LinearMap.id) 1 = 7 := by
  rw [endoscopicLinearForm, if_pos trivial]
  norm_num

/-- Test ((29.13)): `E^0 = {true}`, `ι = 2`, `S = 3`, `I_M = 7`: `S^G_M = 7 − 6 = 1`. -/
theorem stableLinearForm_example :
    stableLinearForm (H := ℂ) {true} (fun b : Bool => if b then (2 : ℚ) else 0)
      (fun b => if b then (3 : ℂ) • LinearMap.id else (5 : ℂ) • LinearMap.id)
      ((7 : ℂ) • LinearMap.id) 1 = 1 := by
  rw [stableLinearForm, finsum_mem_singleton]
  norm_num

/-- Degenerate (`E^0_{M'}(G) = ∅`): `S^G_M(M', δ', ·) = I_M(δ, ·)`. -/
theorem stableLinearForm_empty {H 𝔈 : Type*} [AddCommGroup H] [Module ℂ H] (ι : 𝔈 → ℚ)
    (S : 𝔈 → Module.Dual ℂ H) (IMδ : Module.Dual ℂ H) :
    stableLinearForm ∅ ι S IMδ = IMδ := by
  rw [stableLinearForm, finsum_mem_empty, sub_zero]

/-- (29.13) read against (29.14), `G` quasisplit:
`I^E_M(δ', ·) = S^G_M(M', δ', ·) + Σ_{G' ∈ E^0_{M'}(G)} ι_{M'}(G, G') Ŝ^{G̃'}_{M̃'}(δ', ·)`. -/
theorem endoscopicLinearForm_eq_stableLinearForm_add {H 𝔈 : Type*} [AddCommGroup H]
    [Module ℂ H] (E0 : Set 𝔈) (ι : 𝔈 → ℚ) (S : 𝔈 → Module.Dual ℂ H) (IMδ : Module.Dual ℂ H) :
    endoscopicLinearForm True E0 ι S IMδ =
      stableLinearForm E0 ι S IMδ + ∑ᶠ G' ∈ E0, (ι G' : ℂ) • S G' := by
  rw [endoscopicLinearForm, if_pos trivial, stableLinearForm, sub_add_cancel]

/-- Test ((29.16), `Ĝ = 1`): `E^0_{M*}(G) = ∅`, so `S^G_M(δ, ·) = I_M(δ, ·)` whatever `S` is. -/
theorem stableLinearFormQuasisplit_bot :
    stableLinearFormQuasisplit (H := ℂ) (⊤ : Subgroup LG0) ⊤ (fun _ => (3 : ℂ) • LinearMap.id)
      ((7 : ℂ) • LinearMap.id) 1 = 7 := by
  rw [stableLinearFormQuasisplit, stableLinearForm, inducedEndoscopicDataZero_bot,
    finsum_mem_empty]
  norm_num

/-- Test ((29.16), `Ĝ = S₃`, `M̂ = ⟨(0 1)⟩`): `E^0_{M*}(G) = {[(0 1)]}` with `ι = 1`, `S = 3`,
`I_M = 7`: `S^G_M(δ, 1) = 7 − 3 = 4` (not `7 − 6` summed over `E_{M*}(G)`, not `7 + 3`). -/
theorem stableLinearFormQuasisplit_S3 :
    stableLinearFormQuasisplit (H := ℂ) LM01 M01 (fun _ => (3 : ℂ) • LinearMap.id)
      ((7 : ℂ) • LinearMap.id) 1 = 4 := by
  rw [stableLinearFormQuasisplit, stableLinearForm, inducedEndoscopicDataZero_S3,
    finsum_mem_singleton, endoscopicCoefficient_S3]
  norm_num

/-- `Δ_{M_v}(κ', ·) = 2·[true]`, `r^{G_v}_{M_v}(true) = 3`: `r^{G_v}_{M'_v}(κ') = 6`. -/
theorem weightedOrbitalTransfer_example :
    weightedOrbitalTransfer (fun _ : Unit => Finsupp.single true (2 : ℂ))
      (fun b : Bool => if b then 3 else 5) () = 6 := by
  norm_num [weightedOrbitalTransfer, Finsupp.sum_single_index]

/-- Characterisation (`M'_v = M_v`, `Δ_{M_v}(κ, ·) = [κ]`):
`r^{G_v}_{M'_v}(κ) = r^{G_v}_{M_v}(κ)`. -/
theorem weightedOrbitalTransfer_single_one {K : Type*} (r : K → ℂ) (κ : K) :
    weightedOrbitalTransfer (fun k : K => Finsupp.single k (1 : ℂ)) r κ = r κ := by
  simp [weightedOrbitalTransfer, Finsupp.sum_single_index]

end Endoscopy.StabilizationLocalSanity
