import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannTower
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Canon.Lemmas.StableHomotopy.ThomLoop

/-!
# The equivariant Thom spectrum of a splitting and its two maps

For a lift of the reflection in the auxiliary direction, the splitting homomorphism
`H_{n+k-1} × {±1} → Ĥ_{n+k}` gives an equivariant Thom spectrum on the frames of `ℝ^{n+k}`. It maps
to `Σ^{n+k} MTH_{n+k}^β` over the splitting map of classifying spaces and to
`Ω^σ (Σ^{n+k-1} MTH_{n+k-1}[1])` by making the line of the last vector of a frame, oriented by the
sign, the loop coordinate. Both maps commute with the stabilizations.

## Main definitions

* `SymmetryType.Stabilization.lowerSpectrum T k`: the spectrum `Σ^{n+k-1} MTH_{n+k-1}`;
  `lowerMap T k`: its stabilization map.
* `SymmetryType.Stabilization.ReflectionLift.splitSpectrum L k`: the spectrum of the splitting;
  `splitToBulk L k`, `splitToLoopShift L k`: its two maps.
-/

open Matrix CategoryTheory StiefelThom

noncomputable section

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- `î_{n+k}` takes `H_{n+k-1}` into `H_{n+k}`. -/
theorem extendedIncl_mem_lowerGroup (k : ℕ) (g : T.lowerGroup k) :
    T.extendedIncl k g.1 ∈ T.lowerGroup (k + 1) :=
  ⟨g.2.1, fun i j hij => by
    show Matrix.succDiag ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) i j = _
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [(Fin.succ_ne_zero j).symm]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ j =>
        rw [Matrix.succDiag_succ_succ, g.2.2 i j (hij.imp (fun h => by
          simp only [Fin.val_succ] at h; omega) fun h => by simp only [Fin.val_succ] at h; omega)]
        simp⟩

/-- The homomorphism `H_{n+k-1} → H_{n+k}` induced by `î_{n+k}`. -/
def lowerIncl (k : ℕ) : T.lowerGroup k →ₜ* T.lowerGroup (k + 1) where
  toFun g := ⟨T.extendedIncl k g.1, T.extendedIncl_mem_lowerGroup k g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun :=
    ((T.continuous_extendedIncl k).comp continuous_subtype_val).subtype_mk _

/-- The inclusion `H_{n+k-1} → H_{n+k}` lies over `A ↦ diag(1, A)`. -/
theorem lowerRep_lowerIncl (k : ℕ) (g : T.lowerGroup k) :
    (T.lowerRep (k + 1) (T.lowerIncl k g) : Matrix (Fin (m + k + 1)) (Fin (m + k + 1)) ℝ) =
      StiefelThom.succDiag (T.lowerRep k g) := by
  ext i j
  show Matrix.succDiag ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
    (Fin.castLE (show m + (k + 1) ≤ m + 1 + k + 1 by omega) i)
    (Fin.castLE (show m + (k + 1) ≤ m + 1 + k + 1 by omega) j) = _
  induction i using Fin.cases with
  | zero => induction j using Fin.cases <;> rfl
  | succ i => induction j using Fin.cases <;> rfl

/-- `ρ_{n+k-1}` on an entry. -/
theorem coe_lowerRep_apply (k : ℕ) (g : T.lowerGroup k) (i j : Fin (m + k)) :
    (T.lowerRep k g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) i j =
      ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
        (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) :=
  rfl

/-- The spectrum `Σ^{n+k-1} MTH_{n+k-1}`. -/
abbrev lowerSpectrum (k : ℕ) : SequentialSpectrum.{0} :=
  SequentialSpectrum.madsenTillmannSuspension (T.lowerRep k)

/-- The stabilization map `Σ^{n+k-1} MTH_{n+k-1} → Σ^{n+k} MTH_{n+k}`. -/
def lowerMap (k : ℕ) : T.lowerSpectrum k ⟶ T.lowerSpectrum (k + 1) :=
  spectrumStab (T.lowerRep_lowerIncl k) (MilnorJoin.mapFun_smul (T.lowerIncl k).toMonoidHom)
    (MilnorJoin.continuous_mapFun (T.lowerIncl k).continuous_toFun) true

/-- The homomorphism between the groups of two successive splittings. -/
def splitIncl (k : ℕ) : T.lowerGroup k × ℤˣ →ₜ* T.lowerGroup (k + 1) × ℤˣ :=
  (T.lowerIncl k).prodMap (ContinuousMonoidHom.id ℤˣ)

namespace ReflectionLift

variable {T} (L : T.ReflectionLift)

/-- The sign and the matrix of the splitting homomorphism: `(s, diag(A, s))`. -/
theorem extendedHom_splitting (k : ℕ) (p : T.lowerGroup k × ℤˣ) :
    (T.extendedHom k (L.splitting k p)).1 = p.2 ∧
      ((T.extendedHom k (L.splitting k p)).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) =
        ((T.extendedHom k p.1.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) *
          diagonal fun j : Fin (m + 1 + k) =>
            if (j : ℕ) + 1 = m + 1 + k then ((p.2 : ℤ) : ℝ) else 1 := by
  obtain ⟨g, s⟩ := p
  change (T.extendedHom k (g.1 * L.signHom k s)).1 = s ∧
    ((T.extendedHom k (g.1 * L.signHom k s)).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) =
      ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) *
        diagonal fun j : Fin (m + 1 + k) => if (j : ℕ) + 1 = m + 1 + k then ((s : ℤ) : ℝ) else 1
  rw [map_mul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [g.2.1]
  · rw [L.signHom_neg_one, L.extendedHom_element]
    simp [g.2.1, lastReflection]

/-- The splitting homomorphisms are compatible with `î`. -/
theorem splitting_lowerIncl (k : ℕ) (p : T.lowerGroup k × ℤˣ) :
    L.splitting (k + 1) (T.lowerIncl k p.1, p.2) = T.extendedIncl k (L.splitting k p) := by
  obtain ⟨g, s⟩ := p
  show T.extendedIncl k g.1 * L.signHom (k + 1) s = T.extendedIncl k (g.1 * L.signHom k s)
  rw [map_mul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one, map_one]
  · rw [L.signHom_neg_one, L.signHom_neg_one]
    rfl

/-- The representation `H_{n+k-1} × {±1} → {±1} × O(n + k)` of the splitting. -/
def splittingRep (k : ℕ) :
    T.lowerGroup k × ℤˣ →ₜ* ℤˣ × orthogonalGroup (Fin (m + 1 + k)) ℝ :=
  (T.extendedRep k).comp (L.splitting k)

/-- The equivariant Thom spectrum of `H_{n+k-1} × {±1}` on the frames of `ℝ^{n+k}`. -/
abbrev splitSpectrum (k : ℕ) : GSpectrum.{0} ℤˣ :=
  GSpectrum.madsenTillmannSuspensionIn (L.splittingRep k) (ContinuousMonoidHom.id _)

/-- The splittings are compatible with the signs. -/
theorem sign_splittingRep_splitIncl (k : ℕ) (γ : T.lowerGroup k × ℤˣ) :
    sign (L.splittingRep (k + 1)) (T.splitIncl k γ) = sign (L.splittingRep k) γ :=
  congrArg (fun x => (T.extendedHom (k + 1) x).1) (L.splitting_lowerIncl k γ)

/-- The splittings are compatible with `A ↦ diag(1, A)`. -/
theorem rotation_splittingRep_splitIncl (k : ℕ) (γ : T.lowerGroup k × ℤˣ) :
    (rotation (L.splittingRep (k + 1)) (T.splitIncl k γ) :
        Matrix (Fin (m + 1 + k + 1)) (Fin (m + 1 + k + 1)) ℝ) =
      StiefelThom.succDiag (rotation (L.splittingRep k) γ) :=
  congrArg
    (fun x => ((T.extendedHom (k + 1) x).2 :
      Matrix (Fin (m + 1 + k + 1)) (Fin (m + 1 + k + 1)) ℝ))
    (L.splitting_lowerIncl k γ)

/-- The stabilization map of the spectra of the splittings. -/
def splitMap (k : ℕ) : L.splitSpectrum k ⟶ L.splitSpectrum (k + 1) :=
  GSpectrum.madsenTillmannSuspensionIn.stabilization (T.splitIncl k).toMonoidHom (T.splitIncl k)
    (fun _ => rfl) (L.sign_splittingRep_splitIncl k) (L.rotation_splittingRep_splitIncl k)

/-- The map to `Σ^{n+k} MTH_{n+k}^β` over the splitting map of classifying spaces. -/
def splitToBulk (k : ℕ) :
    L.splitSpectrum k ⟶ T.equivariantMadsenTillmannSuspension k where
  hom := spectrumMap (ρ := rotation (L.splittingRep k)) (ρ' := rotation (T.extendedRep k))
    (φ := (L.splitting k).toMonoidHom) (fun _ => rfl)
    (f := ReflectionJoin.map (sign (L.splittingRep k)) (ContinuousMonoidHom.id _).toMonoidHom
      (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom
      ((T.extendedEmbedding k).comp (L.splitting k)).toMonoidHom)
    (ReflectionJoin.map_smul (fun _ => rfl) fun _ => rfl)
    (ReflectionJoin.continuous_map ((T.extendedEmbedding k).comp (L.splitting k)).continuous_toFun)
    true
  hom_act q g x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- The entries of the representation of the splitting. -/
theorem rotation_splittingRep_apply (k : ℕ) (γ : T.lowerGroup k × ℤˣ) (a b : Fin (m + 1 + k)) :
    (rotation (L.splittingRep k) γ : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) a b =
      ((T.extendedHom k γ.1.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) a b *
        if (b : ℕ) + 1 = m + 1 + k then ((γ.2 : ℤ) : ℝ) else 1 := by
  refine (congrFun (congrFun (L.extendedHom_splitting k γ).2 a) b).trans ?_
  exact mul_diagonal _ _ _ _

/-- The representation of the splitting is `diag(ρ_{n+k-1}, s)`. -/
theorem isSplitBlock_splittingRep (k : ℕ) :
    IsSplitBlock (by omega : m + 1 + k = m + k + 1) (rotation (L.splittingRep k))
      (T.lowerRep k).toMonoidHom (MonoidHom.fst (T.lowerGroup k) ℤˣ)
      (sign (L.splittingRep k)) := by
  intro γ
  have e' : sign (L.splittingRep k) γ = γ.2 := (L.extendedHom_splitting k γ).1
  refine ⟨fun i j => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [L.rotation_splittingRep_apply, if_neg (by simp only [Fin.val_castLE]; omega), mul_one]
    exact (T.coe_lowerRep_apply k γ.1 i j).symm
  · rw [L.rotation_splittingRep_apply, γ.1.2.2 _ _ (Or.inl le_rfl),
      if_neg (by simp [Fin.ext_iff]; omega), zero_mul]
  · rw [L.rotation_splittingRep_apply, γ.1.2.2 _ _ (Or.inr le_rfl),
      if_neg (by simp [Fin.ext_iff]; omega), zero_mul]
  · rw [L.rotation_splittingRep_apply, γ.1.2.2 _ _ (Or.inl le_rfl), if_pos rfl,
      if_pos (show m + k + 1 = m + 1 + k by omega), one_mul, e']

/-- The map to `Ω^σ (Σ^{n+k-1} MTH_{n+k-1}[1])` that makes the line of the last vector of the
frame, oriented by the sign, the loop coordinate. -/
def splitToLoopShift (k : ℕ) : L.splitSpectrum k ⟶ GSpectrum.signLoopFunctor.obj (T.lowerSpectrum k).shiftOne :=
  reflectionSplitLoop (by omega : m + 1 + k = m + k + 1) (L.isSplitBlock_splittingRep k)
    (φ₁ := (ContinuousMonoidHom.id (T.lowerGroup k × ℤˣ)).toMonoidHom)
    (f := MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup k) ℤˣ))
    (fun γ e => MilnorJoin.mapFun_smul _ γ e) (MilnorJoin.continuous_mapFun continuous_fst)

/-- The maps to the bulk commute with stabilization. -/
theorem splitToBulk_stab (k : ℕ) :
    L.splitToBulk k ≫ T.equivariantSuspensionMap k = L.splitMap k ≫ L.splitToBulk (k + 1) := by
  have he : (((T.extendedEmbedding (k + 1)).comp (L.splitting (k + 1))).toMonoidHom).comp
        (T.splitIncl k).toMonoidHom =
      (T.extendedEmbedding (k + 1)).toMonoidHom.comp
        ((T.extendedEmbedding k).comp (L.splitting k)).toMonoidHom :=
    MonoidHom.ext fun γ => congrArg (T.extendedIncl (k + 1)) (L.splitting_lowerIncl k γ)
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact ((MilnorJoin.mapFun_comp _ _ _).symm.trans ((congrArg
        (fun φ : T.lowerGroup k × ℤˣ →* T.extendedGroup (k + 1 + 1) => MilnorJoin.mapFun φ x.1.1.1)
        he).trans (MilnorJoin.mapFun_comp _ _ _))).symm
    · rfl

/-- The line of the last vector as a loop coordinate commutes with stabilization. -/
theorem splitToLoopShift_stab (k : ℕ) :
    L.splitToLoopShift k ≫ GSpectrum.signLoopFunctor.map
        (SequentialSpectrum.shiftOneMap (T.lowerMap k)) =
      L.splitMap k ≫ L.splitToLoopShift (k + 1) :=
  GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => Path.ext (funext fun t => by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _)
          (Disc.splitLine_stab
            (f₁ := MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup (k + 1)) ℤˣ) ∘ Prod.fst)
            (f := MilnorJoin.mapFun (MonoidHom.fst (T.lowerGroup k) ℤˣ) ∘ Prod.fst)
            (g := ReflectionJoin.map (sign (L.splittingRep k))
              (ContinuousMonoidHom.id _).toMonoidHom (sign (L.splittingRep (k + 1)))
              (ContinuousMonoidHom.id _).toMonoidHom (T.splitIncl k).toMonoidHom)
            (g' := MilnorJoin.mapFun (T.lowerIncl k).toMonoidHom)
            (sgn := fun p => p.2) (sgn₁ := fun p => p.2)
            (by omega : m + 1 + k = m + k + 1) (by omega) (fun _ => rfl) (fun _ => rfl) t x).symm
      · rfl))

end ReflectionLift

end SymmetryType.Stabilization
