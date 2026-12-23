import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily
import Canon.Lemmas.MainEquivalence.Reduction.MemberSections

/-!
# Families twisted along a central tangent vector

A tangent vector of an affine group that conjugation fixes acts on every torsor by a derivation over
the base, and on the sections of the associated bundles.  Let `h` be a function on the overlap of
two charts and `τ` a nilpotent parameter.  The exponential of `τ h` times this derivation glues the
restrictions of a family of torsors to the charts in a new way.

## Main definitions

* `SatakeTheory.CoarseFunctor.centralDerivation`: the action on functions of a torsor.
* `SatakeTheory.CoarseFunctor.centralRows`: the action on sections of an associated bundle.
* `SatakeTheory.CoarseFunctor.centralTwist`: the twisted family.

## Main results

* `SatakeTheory.CoarseFunctor.centralDerivation_mem`: the action is over the base.
* `SatakeTheory.CoarseFunctor.nonempty_hom_centralTwist`: the twisted families are natural.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- The action of a tangent vector of the group on the functions of a torsor. -/
def centralDerivation (P : AffineTorsor k H B) (ζ : PointDerivation k H) : Module.End k P :=
  (TensorProduct.rid k P).toLinearMap ∘ₗ (PointDerivation.toForm k H ζ).lTensor P ∘ₗ
    P.coaction.coact

variable {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {ζ : PointDerivation k H}

/-- Maps of torsors commute with the action. -/
theorem apply_centralDerivation {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P') (a : P) :
    f.toAlgHom (centralDerivation P ζ a) = centralDerivation P' ζ (f.toAlgHom a) := by
  have h := f.isEquivariant.apply a
  rw [centralDerivation, centralDerivation]
  simp only [LinearMap.comp_apply]
  rw [show P'.coaction.coact (f.toAlgHom a) = _ from h.symm]
  induction P.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- **The action on the sections of an associated bundle.** -/
theorem centralDerivation_row {n : ℕ} {c : Fin n → Fin n → H} {v : Fin n → P} (hv : v ∈ P.rows c)
    (j : Fin n) :
    centralDerivation P ζ (v j) = ∑ i, PointDerivation.toForm k H ζ (c i j) • v i := by
  have h := (IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j
  rw [centralDerivation]
  simp only [LinearMap.comp_apply, h, map_sum]
  simp

variable [Algebra.FiniteType k H]

/-- **A tangent vector that conjugation fixes acts by a derivation over the base.** -/
theorem centralDerivation_mem (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) :
    centralDerivation P ζ ∈ verticalDerivations P := by
  obtain ⟨r, b, d, hd, -⟩ := exists_adjointMatrix k H
  have he : adjointCoact k H ζ = ∑ j, b.repr ζ j • ∑ i, b i ⊗ₜ[k] d i j := by
    conv_lhs => rw [← b.sum_repr ζ, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hd]
  have hz (i : Fin r) : ∑ j, b.repr ζ j • d i j = algebraMap k H (b.repr ζ i) := by
    have h := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ (b.coord i).rTensor H)
      (he.symm.trans hζ)
    simpa [Finsupp.single_apply, Algebra.algebraMap_eq_smul_one] using h
  let v : P.rows fun i j ↦ antipode k (d j i) := ⟨_, LanglandsSpectral.const_mem_rows
    (v := fun i ↦ b.repr ζ i) (fun j ↦ by
      have h := congrArg (antipode k) (hz j)
      rw [map_sum, Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
        ← Algebra.algebraMap_eq_smul_one] at h
      exact (Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm).trans h) P⟩
  refine Set.mem_of_eq_of_mem (LinearMap.ext fun a ↦ ?_) (adjointDerivation P hd v).2
  rw [adjointDerivation_apply, centralDerivation, LinearMap.comp_apply, LinearMap.comp_apply]
  have hv : formOfRow b (v : Fin r → P) =
      Algebra.linearMap k P ∘ₗ PointDerivation.toForm k H ζ := LinearMap.ext fun f ↦ by
    conv_rhs => rw [← b.sum_repr ζ]
    rw [formOfRow_apply, LinearMap.comp_apply, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, Algebra.linearMap_apply, map_mul,
      Algebra.smul_def]
  rw [hv]
  induction P.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp [Algebra.algebraMap_eq_smul_one]

/-- The action of a central tangent vector on the sections of an associated bundle. -/
def centralRows (P : AffineTorsor k H B) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) {n : ℕ}
    (c : Fin n → Fin n → H) : Module.End B (P.rows c) where
  toFun := (centralDerivation_mem (P := P) hζ).mapRows
  map_add' := map_add _
  map_smul' b v := by
    refine (IsTorsorDerivation.mapRows_smul _ b v).trans ?_
    simp

theorem centralRows_pow_apply (P : AffineTorsor k H B) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) {n : ℕ}
    {c : Fin n → Fin n → H} (v : P.rows c) (i : ℕ) (j : Fin n) :
    ((centralRows P hζ c ^ i) v : Fin n → P) j =
      (centralDerivation P ζ ^ i) ((v : Fin n → P) j) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

/-- Maps of torsors commute with the action on sections. -/
theorem mapRows_centralRows_pow {φ : B →ₐ[k] B'} (f : AffineTorsor.Hom φ P P')
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) {n : ℕ} {c : Fin n → Fin n → H} (i : ℕ) (w : P.rows c) :
    f.mapRows ((centralRows P hζ c ^ i) w) = (centralRows P' hζ c ^ i) (f.mapRows w) := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact congrArg _ (Subtype.ext (funext fun _ ↦ apply_centralDerivation f _))

/-- The multiple of the action of a central tangent vector by a nilpotent function. -/
def centralNilpotent (P : AffineTorsor k H B) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) {b : B}
    (hb : IsNilpotent b) : nilpotentDerivations P :=
  ⟨algebraMap B P b • centralDerivation P ζ, by
    have := (centralDerivation_mem (P := P) hζ).smul b
    rwa [smul_zero] at this, fun a ↦ by
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, by rw [smul_pow_apply (centralDerivation_mem hζ), hn, map_zero, zero_mul]⟩⟩

variable [CharZero k] {C : TwoChartCurve k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- A family of torsors twisted by the exponential of a central tangent vector: the restriction from
the second chart is followed by the exponential of `τ h ζ`, for a function `h` on the overlap and a
nilpotent parameter `τ`. -/
def centralTwist (T : TwoChartTorsor H C R) (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : C.A) {τ : R}
    (hτ : IsNilpotent τ) : TwoChartTorsor H C R :=
  T.twist (expHom (centralNilpotent T.P hζ (b := τ ⊗ₜ h) (hτ.imp fun n hn ↦ by
    rw [Algebra.TensorProduct.tmul_pow, hn, zero_tmul])))

variable {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- The twisted families are natural. -/
theorem nonempty_hom_centralTwist {φ : R →ₐ[k] R'} (q : TwoChartTorsor.Hom φ T T')
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : C.A) {τ : R} (hτ : IsNilpotent τ) {τ' : R'}
    (hτ' : IsNilpotent τ') (e : φ τ = τ') :
    Nonempty (TwoChartTorsor.Hom φ (centralTwist T hζ h hτ) (centralTwist T' hζ h hτ')) :=
  ⟨q.twist fun a ↦ apply_expHom q.homOverlap (fun a ↦ by
    change q.homOverlap.toAlgHom (algebraMap _ T.P (τ ⊗ₜ h) * centralDerivation T.P ζ a) =
      algebraMap _ T'.P (τ' ⊗ₜ h) * centralDerivation T'.P ζ (q.homOverlap.toAlgHom a)
    rw [map_mul, q.homOverlap.map_algebraMap, apply_centralDerivation,
      Algebra.TensorProduct.map_tmul, e, AlgHom.id_apply]) a⟩

/-- The family does not change where the parameter is zero. -/
theorem nonempty_hom_centralTwist_zero (T : TwoChartTorsor H C R)
    (hζ : adjointCoact k H ζ = ζ ⊗ₜ 1) (h : C.A) {τ : R} (hτ : IsNilpotent τ) (e : τ = 0) :
    Nonempty (TwoChartTorsor.Hom (AlgHom.id k R) T (centralTwist T hζ h hτ)) := by
  have hb : IsNilpotent (τ ⊗ₜ[k] h : R ⊗[k] C.A) := hτ.imp fun n hn ↦ by
    rw [Algebra.TensorProduct.tmul_pow, hn, zero_tmul]
  have h₁ (a : T.P) : (expHom (centralNilpotent T.P hζ hb)).toAlgHom a = a := by
    have h₀ : ((centralNilpotent T.P hζ hb).1 ^ 1) a = 0 := by
      rw [pow_one]
      change algebraMap _ T.P (τ ⊗ₜ h) * centralDerivation T.P ζ a = 0
      rw [e, zero_tmul, map_zero, zero_mul]
    refine (Module.End.locExp_apply_eq_truncExp (centralNilpotent T.P hζ hb).2.2 h₀ le_rfl).trans ?_
    rw [Module.End.truncExp_apply]
    simp
  exact ⟨{ TwoChartTorsor.Hom.id T with
    comm₁ := AlgHom.ext fun a ↦ (h₁ (T.ι₁.toAlgHom a)).symm }⟩

end SatakeTheory.CoarseFunctor
