import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.StableHomotopy.AppendedCoordinate
import Canon.Lemmas.StableHomotopy.PlacedCoordinates
import Canon.Lemmas.StableHomotopy.ReflectionSheet
import Canon.Lemmas.StableHomotopy.ThomConjugation
import Canon.Lemmas.StableHomotopy.UniversalBundleEquivalence
import Canon.Lemmas.SymmetryType.CoordinateTurns
import Canon.Lemmas.SymmetryType.JoinRetraction
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The kernel of the sign in the extended groups

The equivariant spectrum `Σ^{n+k} MTH_{n+k}^β` is, forgetting the reflection, the Thom spectrum of
the kernel of the sign in `Ĥ_{n+k}`. This kernel contains the stabiliser `H_{n+k-1}` of the
auxiliary direction. A quarter turn of the new coordinate and the auxiliary one carries it, after
one stabilisation, into the stabiliser of the next stage, and as the turn is in the component of
`1` this leaves the classes of homotopy groups unchanged.

## Main definitions

* `SymmetryType.Stabilization.signKernelSpectrum T k`: the Thom spectrum of the kernel.
* `SymmetryType.Stabilization.lowerToKernel T k`: the map from `Σ^{n+k-1} MTH_{n+k-1}`.
* `SymmetryType.Stabilization.kernelSheet T k`: the map to `Σ^{n+k} MTH_{n+k}^β`.
* `SymmetryType.Stabilization.kernelToStable T k`: the map to `MTH`.

## Main statements

* `SymmetryType.Stabilization.weakEquivalences_kernelSheet`
* `SymmetryType.Stabilization.exists_lowerToKernel_eq_kernelStab`
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace MilnorJoin

/-- A map of universal bundles that is equivariant along `i : G → G'` can be followed by one to
the universal bundle of the kernel of a sign of `G`. -/
theorem exists_map_ker {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group G'] [TopologicalSpace G'] {ε : G →* ℤˣ} (hε : Continuous ε) {i : G →* G'}
    {r : C(Point G', Point G)} (hr : ∀ g x, r (i g • x) = g • r x) :
    ∃ R : C(Point G', Point ε.ker), ∀ (g : ε.ker) x, R (i g.1 • x) = g • R x := by
  classical
  let s : ℤˣ → G := Function.invFun ε
  have hs : ∀ g, ε (g * (s (ε g))⁻¹) = 1 := fun g => by
    rw [map_mul, map_inv, Function.invFun_eq (f := ε) ⟨g, rfl⟩, mul_inv_cancel]
  obtain ⟨R, hR⟩ := exists_map_of_shares (G := G) ε.ker.subtype
    (fun _ : Fin 1 => fun _ => (1 : ℝ)) (fun _ g => ⟨g * (s (ε g))⁻¹, hs g⟩)
    (fun _ => continuous_const) (fun _ _ => zero_le_one) (fun _ => by simp) (fun _ _ _ => rfl)
    (fun _ => ((continuous_id.mul ((continuous_of_discreteTopology
      (f := fun u => (s u)⁻¹)).comp hε)).subtype_mk _).continuousOn)
    (fun _ a g _ => Subtype.ext (by
      show a.1 * g * (s (ε (a.1 * g)))⁻¹ = a.1 * (g * (s (ε g))⁻¹)
      rw [map_mul, a.2, one_mul, mul_assoc]))
  exact ⟨R.comp r, fun g x => (congrArg R (hr g.1 x)).trans (hR g _)⟩

end MilnorJoin

namespace Matrix

/-- A quarter turn has determinant one. -/
theorem det_quarterTurnIn {N : ℕ} {a b : Fin N} (hab : a ≠ b) : (quarterTurnIn a b).det = 1 := by
  have h : ∀ w : Fin N → ℝ, w ⬝ᵥ w ≠ 0 → (reflectMatrix w).det = -1 := fun w hw => by
    have e : reflectMatrix w =
        1 + replicateCol Unit ((-(2 / (w ⬝ᵥ w))) • w) * replicateRow Unit w := by
      ext i j
      simp [reflectMatrix, vecMulVec_apply, Matrix.mul_apply]
      ring
    rw [e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  rw [quarterTurnIn, det_mul, h _ (by simp [hab, hab.symm]), h _ (by simp)]
  norm_num

end Matrix

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The kernel of the sign in `Ĥ_{n+k}`. -/
abbrev signKernel (k : ℕ) : Subgroup (T.extendedGroup k) := (sign (T.extendedRep k)).ker

/-- The matrix of an element of the kernel of the sign. -/
def signKernelRep (k : ℕ) : T.signKernel k →ₜ* orthogonalGroup (Fin (m + 1 + k)) ℝ where
  toMonoidHom := (rotation (T.extendedRep k)).comp (T.signKernel k).subtype
  continuous_toFun := (continuous_snd.comp (T.continuous_extendedHom k)).comp continuous_subtype_val

/-- The Thom spectrum of the kernel of the sign. -/
abbrev signKernelSpectrum (k : ℕ) : SequentialSpectrum.{0} :=
  SequentialSpectrum.madsenTillmannSuspension (T.signKernelRep k)

/-- The stabilisation of the kernels of the sign. -/
def kernelIncl (k : ℕ) : T.signKernel k →ₜ* T.signKernel (k + 1) where
  toFun x := ⟨T.extendedIncl k x.1, show (T.extendedHom (k + 1) (T.extendedIncl k x.1)).1 = 1 from
    x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun :=
    ((T.continuous_extendedIncl k).comp continuous_subtype_val).subtype_mk _

/-- The stabilisation of the Thom spectra of the kernels. -/
def kernelStab (k : ℕ) : T.signKernelSpectrum k ⟶ T.signKernelSpectrum (k + 1) :=
  spectrumStab (ρ := (T.signKernelRep k).toMonoidHom) (ρ' := (T.signKernelRep (k + 1)).toMonoidHom)
    (φ := (T.kernelIncl k).toMonoidHom) (fun _ => rfl)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.kernelIncl k).continuous_toFun) true

/-- The stabiliser of the auxiliary direction in the kernel of the sign. -/
def lowerKernelIncl (k : ℕ) : T.lowerGroup k →ₜ* T.signKernel k where
  toFun x := ⟨x.1, x.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem coe_signKernelRep_lowerKernelIncl (k : ℕ) (g : T.lowerGroup k) :
    (T.signKernelRep k (T.lowerKernelIncl k g)).1 =
      extendMatrix (by omega : m + k ≤ m + 1 + k) (T.lowerRep k g).1 := by
  refine Eq.trans ?_ (extendMatrix_eq_placeMatrix (by omega : m + k ≤ m + 1 + k) _).symm
  refine eq_placeMatrix (Fin.castLE_injective _) _ (fun i j => (T.coe_lowerRep_apply k g i j).symm)
    fun a b h => g.2.2 a b ?_
  simp only [Fin.range_castLE, Set.mem_ofPred_eq, not_lt] at h
  exact h

/-- The map `Σ^{n+k-1} MTH_{n+k-1}` into the Thom spectrum of the kernel. -/
def lowerToKernel (k : ℕ) : T.lowerSpectrum k ⟶ T.signKernelSpectrum k :=
  spectrumExtend (ρ := (T.lowerRep k).toMonoidHom) (ρ' := (T.signKernelRep k).toMonoidHom) true
    (by omega : m + k ≤ m + 1 + k) (φ := (T.lowerKernelIncl k).toMonoidHom)
    (T.coe_signKernelRep_lowerKernelIncl k) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun (T.lowerKernelIncl k).continuous_toFun)

/-- The kernel of the sign in `H_{n+k+3}`. -/
def kernelToGroup (k : ℕ) : T.signKernel k →* T.group (k + 3) :=
  (T.extendedFst k).comp (T.signKernel k).subtype

theorem coe_ρ_kernelToGroup (k : ℕ) (g : T.signKernel k) :
    (T.ρ (k + 3) (T.kernelToGroup k g)).1 =
      extendMatrix (by omega : m + 1 + k ≤ m + 1 + (k + 3)) (T.signKernelRep k g).1 := by
  have hg : (T.extendedHom k g.1).1 = 1 := g.2
  refine (congrArg Subtype.val (T.ρ_extendedFst k g.1)).trans ?_
  show blockDiagThree ((T.extendedHom k g.1).2).1 (((T.extendedHom k g.1).1 : ℤ) : ℝ) = _
  rw [hg, Units.val_one, Int.cast_one]
  refine Eq.trans ?_
    (extendMatrix_eq_placeMatrix (by omega : m + 1 + k ≤ m + 1 + (k + 3)) _).symm
  refine eq_placeMatrix (Fin.castLE_injective _) _
    (fun i j => blockDiagThree_castAdd_castAdd _ 1 i j) fun a b hab => ?_
  simp only [Fin.range_castLE, Set.mem_ofPred_eq, not_lt] at hab
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => simp only [Fin.val_castAdd] at hab; omega
    | right b => rw [blockDiagThree_castAdd_natAdd, if_neg (by simp [Fin.ext_iff]; omega)]
  | right a =>
    induction b using Fin.addCases with
    | left b => rw [blockDiagThree_natAdd_castAdd, if_neg (by simp [Fin.ext_iff]; omega)]
    | right b => rw [blockDiagThree_natAdd_natAdd]; simp [Fin.ext_iff]

/-- The map of the Thom spectrum of the kernel to `MTH`. -/
def kernelToStable (k : ℕ) : T.signKernelSpectrum k ⟶ T.madsenTillmann :=
  spectrumExtend (ρ := (T.signKernelRep k).toMonoidHom) (ρ' := T.ρ (k + 3)) true
    (by omega : m + 1 + k ≤ m + 1 + (k + 3)) (φ := T.kernelToGroup k) (T.coe_ρ_kernelToGroup k)
    (fun γ p => MilnorJoin.mapFun_smul _ γ p)
    (MilnorJoin.continuous_mapFun ((T.continuous_extendedFst k).comp continuous_subtype_val)) ≫
    T.stabilization (k + 3)

/-- The map to `MTH` factors through the kernel of the sign. -/
theorem lowerToKernel_kernelToStable (k : ℕ) :
    T.lowerToKernel k ≫ T.kernelToStable k = T.lowerToStable k := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.stabilization (k + 3)) ?_)
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact (MilnorJoin.mapFun_comp _ _ _).symm
      · show extendFrame (by omega : m + 1 + k ≤ m + 1 + (k + 3))
            (extendFrame (by omega : m + k ≤ m + 1 + k) x.1.2.1) =
          extendFrame (by omega : m + k ≤ m + 1 + (k + 3)) x.1.2.1
        rw [extendFrame_eq_placeFrame, extendFrame_eq_placeFrame, extendFrame_eq_placeFrame,
          placeFrame_placeFrame]
        rfl
      · show extendZero (by omega : m + 1 + k ≤ m + 1 + (k + 3))
            (extendZero (by omega : m + k ≤ m + 1 + k) x.1.2.2) =
          extendZero (by omega : m + k ≤ m + 1 + (k + 3)) x.1.2.2
        rw [extendZero_eq_placeVec, extendZero_eq_placeVec, extendZero_eq_placeVec,
          placeVec_placeVec]
        rfl
    · rfl

/-- The sheet of sign `1` of `Σ^{n+k} MTH_{n+k}^β`. -/
def kernelSheet (k : ℕ) :
    T.signKernelSpectrum k ⟶ (T.equivariantMadsenTillmannSuspension k).toSequentialSpectrum :=
  spectrumMap (ρ := (T.signKernelRep k).toMonoidHom) (ρ' := rotation (T.extendedRep k))
    (φ := (T.signKernel k).subtype) (fun _ => rfl)
    (f := sheetPoint (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom ∘
      MilnorJoin.mapFun ((T.extendedIncl k).comp (T.signKernel k).subtype))
    (fun γ p => Prod.ext
      (MilnorJoin.mapFun_smul ((T.extendedIncl k).comp (T.signKernel k).subtype) γ p)
      ((mul_one (sign (T.extendedRep k) γ.1)).trans γ.2).symm)
    ((continuous_sheetPoint _ _).comp (MilnorJoin.continuous_mapFun
      (φ := (T.extendedIncl k).comp (T.signKernel k).subtype)
      ((T.continuous_extendedIncl k).comp continuous_subtype_val))) true

/-- The sheets commute with the stabilisations. -/
theorem kernelSheet_comp_equivariantSuspensionMap (k : ℕ) :
    T.kernelSheet k ≫ (T.equivariantSuspensionMap k).hom =
      T.kernelStab k ≫ T.kernelSheet (k + 1) := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext
        ((MilnorJoin.mapFun_comp _ _ _).symm.trans (MilnorJoin.mapFun_comp _ _ _)) rfl)
        (Prod.ext rfl rfl)))
    · rfl

/-- The sheet of sign `1` is a weak equivalence. -/
theorem weakEquivalences_kernelSheet (k : ℕ)
    (hε : Function.Surjective (sign (T.extendedRep k))) :
    SequentialSpectrum.weakEquivalences (T.kernelSheet k) := by
  let ι : T.signKernel k →* T.extendedGroup (k + 1) :=
    (T.extendedIncl k).comp (T.signKernel k).subtype
  let : MulAction (T.signKernel k) (MilnorJoin (T.extendedGroup (k + 1))) :=
    MulAction.compHom _ ι
  obtain ⟨r₀, hr₀⟩ := T.exists_joinRetraction k
  obtain ⟨r, hr⟩ := MilnorJoin.exists_map_ker (ε := sign (T.extendedRep k))
    (i := T.extendedIncl k) (continuous_fst.comp (T.continuous_extendedHom k)) hr₀
  have hιc : Continuous (MilnorJoin.mapFun ι) :=
    MilnorJoin.continuous_mapFun ((T.continuous_extendedIncl k).comp continuous_subtype_val)
  let B := spectrumMap (n := m + 1 + k) (P := MilnorJoin (T.signKernel k))
    (P' := MilnorJoin (T.extendedGroup (k + 1))) (φ := MonoidHom.id (T.signKernel k))
    (ρ := (T.signKernelRep k).toMonoidHom) (ρ' := (T.signKernelRep k).toMonoidHom) (fun _ => rfl)
    (f := MilnorJoin.mapFun ι) (fun γ p => MilnorJoin.mapFun_smul ι γ p) hιc true
  let C := spectrumMap (n := m + 1 + k) (c := true) (ρ := (T.signKernelRep k).toMonoidHom)
    (ρ' := rotation (T.extendedRep k)) (φ := (T.signKernel k).subtype) (fun _ => rfl)
    (f := sheetPoint (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom)
    (sheetPoint_smul (fun γ => γ.2) (fun _ _ => rfl)) (continuous_sheetPoint _ _)
  have hB : SequentialSpectrum.weakEquivalences B :=
    weakEquivalences_spectrumMap_of_join (MonoidHom.id _) (fun _ _ => rfl) ι (fun _ _ => rfl)
      (φ := MonoidHom.id _) (ψ := MonoidHom.id _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun γ p => MilnorJoin.mapFun_smul ι γ p) hιc (g := r) hr r.continuous true
  have hC : SequentialSpectrum.weakEquivalences C :=
    weakEquivalences_spectrumMap_sheet hε (fun γ => γ.2) (fun γ hγ => ⟨⟨γ, hγ⟩, rfl⟩)
      (fun _ _ => rfl) (fun _ => rfl)
  have e : T.kernelSheet k = B ≫ C := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [e]
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _ hB hC

/-- The coordinates of the kernel after one stabilisation and the turn: the auxiliary one becomes
the first, the others move up by one. -/
def turnedCoord (k : ℕ) : Fin (m + 1 + k) ≃ Fin (m + (k + 1)) :=
  ((finCongr (by omega : m + 1 + k = m + k + 1)).trans (finRotate (m + k + 1))).trans
    (finCongr (by omega))

theorem val_turnedCoord (k : ℕ) (i : Fin (m + 1 + k)) :
    (turnedCoord k i : ℕ) = if (i : ℕ) = m + k then 0 else (i : ℕ) + 1 := by
  simp only [turnedCoord, Equiv.trans_apply, finCongr_apply, Fin.val_cast, coe_finRotate]
  simp [Fin.ext_iff]

/-- An element of the kernel in the component of `1` that moves the coordinates after one
stabilisation to those of `turnedCoord`. -/
theorem exists_turn (k : ℕ) :
    ∃ h : T.signKernel (k + 1), Joined (T.signKernelRep (k + 1) h) 1 ∧
      (T.signKernelRep (k + 1) h).1 * embedMatrix Fin.succ =
        embedMatrix (Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k) := by
  let a : Fin (m + 1 + (k + 1)) := Fin.last (m + 1 + k)
  let b : Fin (m + 1 + (k + 1)) := 0
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hQ : quarterTurnIn a b ∈ orthogonalGroup (Fin (m + 1 + (k + 1))) ℝ :=
    (mem_orthogonalGroup_iff' _ ℝ).2 (by
      rw [quarterTurnIn, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (reflectMatrix (Pi.single a 1 - Pi.single b 1))ᵀ,
        transpose_reflectMatrix_mul (by simp [hab, hab.symm]), Matrix.one_mul,
        transpose_reflectMatrix_mul (by simp)])
  obtain ⟨h, hh⟩ := T.exists_extendedHom_eq (k + 1) 1 ⟨_, hQ⟩ (by
    rw [det_quarterTurnIn hab, Units.val_one, Int.cast_one])
  have hρ : ((T.extendedHom (k + 1) h).2).1 = quarterTurnIn a b := by rw [hh]
  refine ⟨⟨h, congrArg Prod.fst hh⟩, joined_of_coe_eq_quarterTurnIn hab hρ, ?_⟩
  refine (congrArg (· * embedMatrix Fin.succ) hρ).trans ?_
  refine mul_embedMatrix_eq fun i => ?_
  by_cases hi : (i : ℕ) = m + k
  · have e₁ : (i.succ : Fin (m + 1 + (k + 1))) = a := Fin.ext (by simp [a, hi]; omega)
    have e₂ : Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) (turnedCoord k i) = b :=
      Fin.ext (by simp [b, val_turnedCoord, hi])
    rw [e₁, Function.comp_apply, e₂]
    exact quarterTurnIn_mulVec_self hab
  · have e₂ : Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) (turnedCoord k i) =
        (i.succ : Fin (m + 1 + (k + 1))) :=
      Fin.ext (by simp [val_turnedCoord, hi])
    rw [Function.comp_apply, e₂]
    exact quarterTurnIn_mulVec_of_ne (by simp [a, Fin.ext_iff]; omega) (Fin.succ_ne_zero i)

variable {T} {k : ℕ} {h : T.signKernel (k + 1)}
  (hh : (T.signKernelRep (k + 1) h).1 * embedMatrix Fin.succ =
    embedMatrix (Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k))

/-- The stabilisation of the kernel followed by conjugation with `h`. -/
def conjKernelIncl (h : T.signKernel (k + 1)) : T.signKernel k →* T.signKernel (k + 1) :=
  (MulAut.conj h).toMonoidHom.comp (T.kernelIncl k).toMonoidHom

include hh

theorem coe_signKernelRep_conjKernelIncl (g : T.signKernel k) :
    (T.signKernelRep (k + 1) (conjKernelIncl h g)).1 =
      placeMatrix (Fin.castLE (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) ∘ turnedCoord k)
        (T.signKernelRep k g).1 := by
  show (T.signKernelRep (k + 1) (h * T.kernelIncl k g * h⁻¹)).1 = _
  rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul]
  refine (congrArg (fun A => (T.signKernelRep (k + 1) h).1 * A * _)
    (succDiag_eq_placeMatrix (T.signKernelRep k g).1)).trans ?_
  exact mul_placeMatrix_mul ((mem_orthogonalGroup_iff _ ℝ).1 (T.signKernelRep (k + 1) h).2) hh _

theorem conjKernelIncl_mem_lowerGroup (g : T.signKernel k) :
    (conjKernelIncl h g).1 ∈ T.lowerGroup (k + 1) := by
  refine ⟨(conjKernelIncl h g).2, fun a b hab => ?_⟩
  refine (congrFun (congrFun (coe_signKernelRep_conjKernelIncl hh g) a) b).trans
    (placeMatrix_apply_of_notMem _ (hab.imp (fun _ ⟨i, hi⟩ => ?_) fun _ ⟨i, hi⟩ => ?_))
  all_goals
    have hv := congrArg Fin.val hi
    simp only [Function.comp_apply, Fin.val_castLE] at hv
    have := (turnedCoord (m := m) k i).2
    omega

/-- The turned stabilisation, into the stabiliser of the auxiliary direction. -/
def turnedIncl : T.signKernel k →ₜ* T.lowerGroup (k + 1) where
  toMonoidHom := MonoidHom.codRestrict ((T.signKernel (k + 1)).subtype.comp (conjKernelIncl h))
    (T.lowerGroup (k + 1)) (conjKernelIncl_mem_lowerGroup hh)
  continuous_toFun := by
    have := T.isTopologicalGroup (k + 1 + 3)
    exact (continuous_subtype_val.comp ((continuous_const.mul
      (T.kernelIncl k).continuous_toFun).mul continuous_const)).subtype_mk _

theorem coe_lowerRep_turnedIncl (g : T.signKernel k) :
    (T.lowerRep (k + 1) (turnedIncl hh g)).1 =
      (T.signKernelRep k g).1.submatrix (turnedCoord k).symm (turnedCoord k).symm := by
  ext a b
  refine (T.coe_lowerRep_apply (k + 1) (turnedIncl hh g) a b).trans
    ((congrFun (congrFun (coe_signKernelRep_conjKernelIncl hh g) _) _).trans ?_)
  obtain ⟨a, rfl⟩ := (turnedCoord k).surjective a
  obtain ⟨b, rfl⟩ := (turnedCoord k).surjective b
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact placeMatrix_apply_apply ((Fin.castLE_injective _).comp (turnedCoord k).injective) _ a b

theorem lowerKernelIncl_comp_turnedIncl :
    (T.lowerKernelIncl (k + 1)).toMonoidHom.comp (turnedIncl hh).toMonoidHom = conjKernelIncl h :=
  MonoidHom.ext fun _ => Subtype.ext rfl

theorem mapFun_turnedIncl (e : MilnorJoin (T.signKernel k)) :
    MilnorJoin.mapFun (T.lowerKernelIncl (k + 1)).toMonoidHom
        (MilnorJoin.mapFun (turnedIncl hh).toMonoidHom e) =
      MilnorJoin.mapFun (MulAut.conj h).toMonoidHom
        (MilnorJoin.mapFun (T.kernelIncl k).toMonoidHom e) :=
  (MilnorJoin.mapFun_comp (T.lowerKernelIncl (k + 1)).toMonoidHom
      (turnedIncl hh).toMonoidHom e).symm.trans
    ((congrArg (fun φ : T.signKernel k →* T.signKernel (k + 1) => MilnorJoin.mapFun φ e)
      (lowerKernelIncl_comp_turnedIncl hh)).trans
        (MilnorJoin.mapFun_comp (MulAut.conj h).toMonoidHom (T.kernelIncl k).toMonoidHom e))

theorem fromBlocks_mul_consFrame_of_turn {q : ℕ}
    (A : Matrix (Fin q ⊕ Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) :
    extendFrame (by omega : m + (k + 1) ≤ m + 1 + (k + 1))
        (A.submatrix ((Equiv.refl (Fin q)).sumCongr (turnedCoord k).symm) (turnedCoord k).symm) =
      fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (T.signKernelRep (k + 1) h).1 * consFrame A *
        (T.signKernelRep (k + 1) h).1ᵀ := by
  rw [extendFrame_eq_placeFrame, submatrix_rename_eq_placeFrame, placeFrame_placeFrame,
    consFrame_eq_placeFrame]
  exact (fromBlocks_mul_placeFrame
    ((mem_orthogonalGroup_iff _ ℝ).1 (T.signKernelRep (k + 1) h).2) hh A).symm

/-- The map of Thom spectra of the turned stabilisation. -/
def turnedHom : T.signKernelSpectrum k ⟶ T.lowerSpectrum (k + 1) :=
  spectrumRename (P := MilnorJoin (T.signKernel k)) (ρ := (T.signKernelRep k).toMonoidHom)
      (ρ' := (T.lowerRep (k + 1)).toMonoidHom.comp (turnedIncl hh).toMonoidHom) (turnedCoord k)
      (coe_lowerRep_turnedIncl hh) true ≫
    spectrumMap (ρ := (T.lowerRep (k + 1)).toMonoidHom.comp (turnedIncl hh).toMonoidHom)
      (ρ' := (T.lowerRep (k + 1)).toMonoidHom) (φ := (turnedIncl hh).toMonoidHom)
      (fun _ => rfl) (fun γ p => MilnorJoin.mapFun_smul _ γ p)
      (MilnorJoin.continuous_mapFun (turnedIncl hh).continuous_toFun) true

/-- The turned stabilisation is the stabilisation followed by the conjugation. -/
theorem turnedHom_comp_lowerToKernel :
    turnedHom hh ≫ T.lowerToKernel (k + 1) =
      T.kernelStab k ≫ spectrumConjugate (T.signKernelRep (k + 1)).toMonoidHom h true := by
  refine SequentialSpectrum.hom_ext fun q z => ?_
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨y, hy1, hy2, hy3, hy⟩ := spectrumConjugate_mk
        (T.signKernelRep (k + 1)).toMonoidHom h true q
        (Disc.stab (MilnorJoin.mapFun (T.kernelIncl k).toMonoidHom) x)
      refine Eq.trans ?_ hy.symm
      refine congrArg (Space.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact (mapFun_turnedIncl hh x.1.1).trans hy1.symm
      · exact (fromBlocks_mul_consFrame_of_turn hh x.1.2.1).trans hy2.symm
      · refine Eq.trans ?_ hy3.symm
        show extendZero (by omega : m + (k + 1) ≤ m + 1 + (k + 1)) (x.1.2.2 ∘ _) =
          _ *ᵥ cons x.1.2.2 0
        rw [extendZero_eq_placeVec, comp_rename_eq_placeVec, placeVec_placeVec, cons_eq_placeVec]
        exact (fromBlocks_mulVec_placeVec hh _).symm
    · rfl

omit hh
variable (T)

/-- After one stabilisation every class of the kernel comes from the stabiliser of the auxiliary
direction. -/
theorem exists_lowerToKernel_eq_kernelStab (k : ℕ) (p : ℤ)
    (b : (T.signKernelSpectrum k).homotopyGroup p) :
    ∃ y, (T.lowerToKernel (k + 1)).homotopyGroupMap p y =
      (T.kernelStab k).homotopyGroupMap p b := by
  obtain ⟨h, hj, hh⟩ := T.exists_turn k
  have := T.isTopologicalGroup (k + 1 + 3)
  refine ⟨(turnedHom hh).homotopyGroupMap p b, ?_⟩
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, turnedHom_comp_lowerToKernel]
  refine (SequentialSpectrum.Hom.homotopyGroupMap_comp (T.kernelStab k) _ p b).trans ?_
  exact homotopyGroupMap_spectrumConjugate (T.signKernelRep (k + 1)).toMonoidHom h hj true p _

end SymmetryType.Stabilization
