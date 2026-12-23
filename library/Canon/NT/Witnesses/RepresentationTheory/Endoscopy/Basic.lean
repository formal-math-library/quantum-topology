import Canon.RepresentationTheory.Endoscopy.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Ultra.Basic

open Matrix

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Endoscopy.Basic

theorem galC_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact .inl (AlgEquiv.ext fun x => DFunLike.congr_fun h x)
  · exact .inr (AlgEquiv.ext fun x => DFunLike.congr_fun h x)

theorem conjAe_ne_one : Complex.conjAe ≠ 1 := fun h => by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ Complex.I) h
  simp [Complex.ext_iff] at this
  norm_num at this

theorem conjAe_mul_self : Complex.conjAe * Complex.conjAe = 1 :=
  AlgEquiv.ext fun x => by simp

open Classical in
/-- The action of `Gal(ℂ/ℝ)` through an involution `θ` (the image of complex conjugation). -/
def galHom {X : Type*} [Group X] (θ : MulAut X) (hθ : θ * θ = 1) :
    (ℂ ≃ₐ[ℝ] ℂ) →* MulAut X where
  toFun σ := if σ = 1 then 1 else θ
  map_one' := by simp
  map_mul' σ τ := by
    rcases galC_cases σ with rfl | rfl <;> rcases galC_cases τ with rfl | rfl <;>
      simp [conjAe_ne_one, conjAe_mul_self, hθ]

theorem galHom_conj {X : Type*} [Group X] (θ : MulAut X) (hθ : θ * θ = 1) :
    galHom θ hθ Complex.conjAe = θ := by
  simp [galHom, conjAe_ne_one]

/-- `GL_2(ℂ)`. -/
abbrev GL2 : Type := (Matrix (Fin 2) (Fin 2) ℂ)ˣ

/-- `Φ₂ = [[0, 1], [-1, 0]]`. -/
def phi2 : GL2 :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- `ᵗg⁻¹`. -/
def invTrFun (g : GL2) : GL2 :=
  ⟨(↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ, (↑g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ,
    by rw [← transpose_mul, g.mul_inv, transpose_one],
    by rw [← transpose_mul, g.inv_mul, transpose_one]⟩

theorem invTrFun_invTrFun (g : GL2) : invTrFun (invTrFun g) = g :=
  Units.ext (transpose_transpose _)

/-- `g ↦ ᵗg⁻¹` as an automorphism. -/
def invTr : MulAut GL2 where
  toFun := invTrFun
  invFun := invTrFun
  left_inv := invTrFun_invTrFun
  right_inv := invTrFun_invTrFun
  map_mul' g h := Units.ext <| by
    simp [invTrFun, _root_.mul_inv_rev, transpose_mul]

theorem invTr_phi2 : invTr phi2 = phi2 :=
  Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The L-action of complex conjugation for `U(2)`: `g ↦ Φ₂ ᵗg⁻¹ Φ₂⁻¹`. -/
def thetaU2 : MulAut GL2 := MulAut.conj phi2 * invTr

theorem thetaU2_apply (g : GL2) : thetaU2 g = phi2 * invTr g * phi2⁻¹ := rfl

theorem thetaU2_mul_self : thetaU2 * thetaU2 = 1 := by
  ext1 g
  have hc : ∀ x : GL2, phi2 * phi2 * x = x * (phi2 * phi2) := fun x => Units.ext <| by
    have : (↑(phi2 * phi2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [phi2, mul_apply, Fin.sum_univ_two]
    simp only [Units.val_mul] at this ⊢
    rw [this, neg_one_mul, mul_neg_one]
  change thetaU2 (thetaU2 g) = g
  rw [thetaU2_apply, thetaU2_apply, map_mul, map_mul, map_inv, invTr_phi2,
    show invTr (invTr g) = g from invTrFun_invTrFun g]
  calc phi2 * (phi2 * g * phi2⁻¹) * phi2⁻¹ = phi2 * phi2 * g * (phi2 * phi2)⁻¹ := by group
    _ = g := by rw [hc, mul_inv_cancel_right]

/-- The L-action `Gal(ℂ/ℝ) → Aut(GL_2(ℂ))` of `U(2)`. -/
def rhoU2 : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut GL2 := galHom thetaU2 thetaU2_mul_self

/-- `(ℂˣ)²`, as the units of `ℂ²`. -/
abbrev T2 : Type := (Fin 2 → ℂ)ˣ

/-- The diagonal embedding `(ℂˣ)² → GL_2(ℂ)`. -/
def etaU2 : T2 →* GL2 := Units.map (diagonalRingHom (Fin 2) ℂ).toMonoidHom

theorem coe_etaU2 (u : T2) : (↑(etaU2 u) : Matrix (Fin 2) (Fin 2) ℂ) = diagonal ↑u := rfl

theorem continuous_etaU2 : Continuous etaU2 :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_diagonal, by
    simp only [← map_inv, coe_etaU2]; exact Units.continuous_coe_inv.matrix_diagonal⟩

instance : ConnectedSpace T2 :=
  ContinuousMulEquiv.piUnits.symm.surjective.connectedSpace
    ContinuousMulEquiv.piUnits.symm.continuous

theorem isEmbedding_etaU2 : Topology.IsEmbedding etaU2 := by
  let r : GL2 → (Fin 2 → ℂ) × (Fin 2 → ℂ)ᵐᵒᵖ := fun g =>
    (fun i => (g : Matrix (Fin 2) (Fin 2) ℂ) i i,
      MulOpposite.op fun i => (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) i i)
  have hr : Continuous r := (continuous_pi fun i => Units.continuous_val.matrix_elem i i).prodMk
    (MulOpposite.continuous_op.comp
      (continuous_pi fun i => Units.continuous_coe_inv.matrix_elem i i))
  have hre : r ∘ etaU2 = Units.embedProduct (Fin 2 → ℂ) := by
    funext u
    rw [Function.comp_apply, Units.embedProduct_apply]
    refine Prod.ext (funext fun i => ?_) (congrArg MulOpposite.op (funext fun i => ?_))
    · simp [r, coe_etaU2]
    · simp only [← map_inv, coe_etaU2, diagonal_apply_eq]
  refine ⟨Topology.IsInducing.of_comp continuous_etaU2 hr
    (hre ▸ Units.isInducing_embedProduct), fun a b h => ?_⟩
  have : (r ∘ etaU2) a = (r ∘ etaU2) b := by simp only [Function.comp_apply, h]
  rw [hre] at this
  exact Units.isEmbedding_embedProduct.injective this

/-- `s = diag(1, -1)`. -/
def sU2 : T2 := ⟨![1, -1], ![1, -1], by ext i; fin_cases i <;> simp,
  by ext i; fin_cases i <;> simp⟩

theorem sU2_inv : sU2⁻¹ = sU2 := Units.ext rfl

theorem diagonal_of_comm (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * diagonal ![1, -1] = diagonal ![1, -1] * M) : M = diagonal fun i => M i i := by
  have h01 := congrFun (congrFun hM 0) 1
  have h10 := congrFun (congrFun hM 1) 0
  rw [mul_diagonal, diagonal_mul] at h01 h10
  simp only [Fin.isValue, cons_val_one, cons_val_zero] at h01 h10
  have e01 : M 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h01
  have e10 : M 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * h10
  ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10]

theorem centralizer_etaU2 :
    (Subgroup.centralizer {etaU2 sU2} : Set GL2) = etaU2.range := by
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_range, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have hd : ∀ x : GL2, x * etaU2 sU2 = etaU2 sU2 * x →
        (x : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun i => (x : Matrix _ _ ℂ) i i :=
      fun x hx => diagonal_of_comm _ (by
        have := congrArg Units.val hx
        simpa [coe_etaU2, sU2] using this)
    have hg' : g⁻¹ * etaU2 sU2 = etaU2 sU2 * g⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_inv_cancel_right]
    have key : ∀ i, (g : Matrix (Fin 2) (Fin 2) ℂ) i i * (↑g⁻¹ : Matrix _ _ ℂ) i i = 1 := by
      intro i
      have := g.mul_inv
      rw [hd g hg, hd g⁻¹ hg', diagonal_mul_diagonal] at this
      simpa using congrFun (congrFun this i) i
    refine ⟨⟨fun i => (g : Matrix _ _ ℂ) i i, fun i => (↑g⁻¹ : Matrix _ _ ℂ) i i,
      funext key, funext fun i => by rw [Pi.mul_apply, mul_comm, key, Pi.one_apply]⟩, ?_⟩
    exact Units.ext ((coe_etaU2 _).trans (hd g hg).symm)
  · rintro ⟨u, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

/-- Inversion on `(ℂˣ)²`: the L-action of complex conjugation for `U(1) × U(1)`. -/
def invT2 : MulAut T2 := MulEquiv.inv T2

theorem invT2_mul_self : invT2 * invT2 = 1 := MulEquiv.ext fun u => inv_inv u

theorem rhoT_sU2 (σ : ℂ ≃ₐ[ℝ] ℂ) : galHom invT2 invT2_mul_self σ sU2 = sU2 := by
  rcases galC_cases σ with rfl | rfl
  · rw [map_one]; rfl
  · rw [galHom_conj]; exact sU2_inv

theorem invTr_etaU2 (u : T2) : invTr (etaU2 u) = etaU2 u⁻¹ :=
  Units.ext <| by
    change (↑(etaU2 u)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = _
    rw [← map_inv, coe_etaU2, diagonal_transpose]



/-- The swap of the two coordinates of `ℂ²`. -/
def swapPi : (Fin 2 → ℂ) ≃* (Fin 2 → ℂ) where
  toFun f := f ∘ Equiv.swap 0 1
  invFun f := f ∘ Equiv.swap 0 1
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_mul' _ _ := rfl

/-- `(a, b) ↦ (b⁻¹, a⁻¹)`: the restriction of `θ_{U(2)}` to the diagonal torus. -/
def thetaM : MulAut T2 := (MulEquiv.inv T2).trans (Units.mapEquiv swapPi)

theorem thetaM_mul_self : thetaM * thetaM = 1 :=
  MulEquiv.ext fun u => Units.ext <| funext fun i => by
    fin_cases i <;> rfl

/-- The L-action of `Gal(ℂ/ℝ)` for `M = Res_{ℂ/ℝ} 𝔾_m` on `M̂ = (ℂˣ)²`. -/
def rhoM : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut T2 := galHom thetaM thetaM_mul_self

theorem etaU2_equivariant (σ : ℂ ≃ₐ[ℝ] ℂ) :
    etaU2.comp (rhoM σ).toMonoidHom = (rhoU2 σ).toMonoidHom.comp etaU2 := by
  ext1 u
  rcases galC_cases σ with rfl | rfl
  · simp
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rhoM, rhoU2, galHom_conj,
      thetaU2_apply, invTr_etaU2]
    refine Units.ext ?_
    have hth : (↑(thetaM u) : Fin 2 → ℂ) = fun i => (↑u⁻¹ : Fin 2 → ℂ) (Equiv.swap 0 1 i) := rfl
    rw [Units.val_mul, Units.val_mul, coe_etaU2, coe_etaU2, hth]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phi2, mul_apply, Fin.sum_univ_two, vecMul, dotProduct, diagonal_apply]

/-- The L-embedding `ᴸM = M̂ ⋊ Gal(ℂ/ℝ) → ᴸU(2) = GL_2(ℂ) ⋊ Gal(ℂ/ℝ)` of the Levi
`M = Res_{ℂ/ℝ} 𝔾_m` of the Borel of the quasi-split `U(1, 1)`, `(t, w) ↦ (η t, w)` with `η` the
diagonal torus. -/
def leviLMorphism : LMorphism rhoM rhoU2 etaU2 where
  toHom := SemidirectProduct.map etaU2 (MonoidHom.id _) etaU2_equivariant
  right_toHom _ := rfl
  toHom_inl h := SemidirectProduct.map_inl _ _ _ h
  continuous_toHom := by
    have hl : Continuous fun x : T2 × (ℂ ≃ₐ[ℝ] ℂ) => etaU2 x.1 :=
      continuous_etaU2.comp continuous_fst
    have hp : Continuous fun x : T2 × (ℂ ≃ₐ[ℝ] ℂ) => (etaU2 x.1, x.2) :=
      hl.prodMk continuous_snd
    have hc : Continuous fun _ : ℂ ≃ₐ[ℝ] ℂ => etaU2 1 := continuous_const
    first
    | exact hp
    | exact hl
    | exact hc
    | have h := @Continuous.comp _ _ _ _ _ _ _ _ hp (continuous_induced_dom
        (f := fun x : SemidirectProduct T2 (ℂ ≃ₐ[ℝ] ℂ) rhoM => (x.left, x.right)))
      exact continuous_induced_rng.2 h

attribute [local instance 2000] AlgebraicClosure.instAlgebra

/-- `ℚ̄`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

instance factPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The completion `ℚ_v`: `ℝ` at `∞ = none`, `ℚ_p` at `some p`. -/
def Kv : Option Nat.Primes → Type
  | none => ℝ
  | some p => ℚ_[p]

instance instFieldKv : ∀ v : Option Nat.Primes, Field (Kv v)
  | none => (inferInstance : Field ℝ)
  | some p => (inferInstance : Field ℚ_[p])

instance instCharZeroKv : ∀ v : Option Nat.Primes, CharZero (Kv v)
  | none => (show CharZero ℝ from inferInstance)
  | some p => (show CharZero ℚ_[p] from inferInstance)

section Local

variable (K : Type) [Field K] [CharZero K]

/-- An embedding `ℚ̄ → K̄`. -/
def embQbar : Qbar →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift

instance : Algebra Qbar (AlgebraicClosure K) := (embQbar K).toRingHom.toAlgebra

instance : IsScalarTower ℚ Qbar (AlgebraicClosure K) :=
  IsScalarTower.of_algebraMap_eq fun x => ((embQbar K).commutes x).symm

/-- `Gal(K̄/K) → Gal(ℚ̄/ℚ)`, restriction along `embQbar`. -/
def localHom : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (Qbar ≃ₐ[ℚ] Qbar) :=
  (AlgEquiv.restrictNormalHom Qbar).comp
    { toFun := fun σ => σ.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ => rfl }

end Local

/-- The Galois action on `Lˣ`. -/
def unitsAction (F L : Type) [Field F] [Field L] [Algebra F L] : (L ≃ₐ[F] L) →* MulAut Lˣ where
  toFun σ := Units.mapEquiv σ.toMulEquiv
  map_one' := MulEquiv.ext fun _ => Units.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Units.ext rfl

/-- The localisation data of `H¹(ℚ, 𝔾_m) = H¹(Gal(ℚ̄/ℚ), ℚ̄ˣ)` at every place `v` of `ℚ`
(`v = ∞` or a prime): `Gal(ℚ̄_v/ℚ_v) → Gal(ℚ̄/ℚ)` and `ℚ̄ˣ → ℚ̄_vˣ` from an embedding
`ℚ̄ → ℚ̄_v`. -/
def ratLocalisation : GaloisLocalisation (Qbar ≃ₐ[ℚ] Qbar) Qbarˣ (unitsAction ℚ Qbar) where
  V := Option Nat.Primes
  Γv v := AlgebraicClosure (Kv v) ≃ₐ[Kv v] AlgebraicClosure (Kv v)
  i v := localHom (Kv v)
  Av v := (AlgebraicClosure (Kv v))ˣ
  ρv v := unitsAction (Kv v) (AlgebraicClosure (Kv v))
  j v := Units.map (embQbar (Kv v)).toRingHom.toMonoidHom
  equivariant _ σ a :=
    Units.ext (AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) Qbar (a : Qbar))

/-- The compactly supported `K`-bi-invariant functions `G → R`. -/
def sphericalHecke {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G)
    (R : Type*) [CommRing R] : Submodule R (G → R) where
  carrier := {f | HasCompactSupport f ∧ (∀ k ∈ K, ∀ g, f (k * g) = f g) ∧
    ∀ k ∈ K, ∀ g, f (g * k) = f g}
  zero_mem' := ⟨by simp [HasCompactSupport, tsupport], fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1,
    fun k hk x => by
      change f (k * x) + g (k * x) = f x + g x
      rw [hf.2.1 k hk x, hg.2.1 k hk x],
    fun k hk x => by
      change f (x * k) + g (x * k) = f x + g x
      rw [hf.2.2 k hk x, hg.2.2 k hk x]⟩
  smul_mem' := fun c {f} hf =>
    ⟨show HasCompactSupport ((fun _ => c : G → R) * f) from hf.1.mul_left,
    fun k hk x => by
      change c * f (k * x) = c * f x
      rw [hf.2.1 k hk x],
    fun k hk x => by
      change c * f (x * k) = c * f x
      rw [hf.2.2 k hk x]⟩

/-- Convolution of `K`-bi-invariant functions, as a sum over `G ⧸ K`. -/
def sphericalConv {G : Type*} [Group G] (K : Subgroup G) {R : Type*} [CommRing R]
    (f g : G → R) (x : G) : R :=
  finsum fun y : G ⧸ K => f y.out * g (y.out⁻¹ * x)

/-- A linear map of spherical Hecke algebras preserving the unit and convolution. -/
structure SphericalTransfer {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (KG : Subgroup G) (KH : Subgroup H) (R : Type*) [CommRing R] where
  isCompact_KG : IsCompact (KG : Set G)
  isOpen_KG : IsOpen (KG : Set G)
  isCompact_KH : IsCompact (KH : Set H)
  isOpen_KH : IsOpen (KH : Set H)
  toLinearMap : sphericalHecke KG R →ₗ[R] sphericalHecke KH R
  map_unit : ∀ h : Set.indicator (KG : Set G) (fun _ => (1 : R)) ∈ sphericalHecke KG R,
    (toLinearMap ⟨_, h⟩).1 = Set.indicator (KH : Set H) (fun _ => (1 : R))
  map_conv : ∀ f g : sphericalHecke KG R,
    ∀ h : sphericalConv KG f.1 g.1 ∈ sphericalHecke KG R,
      (toLinearMap ⟨_, h⟩).1 = sphericalConv KH (toLinearMap f).1 (toLinearMap g).1

section Twist

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Ω : Type*} [CommRing Ω]
  [NoZeroDivisors Ω]

/-- `f ↦ χ f` for a character `χ` trivial on the compact open subgroup `K`. -/
def twistTransfer (K : Subgroup G) (hKc : IsCompact (K : Set G)) (hK : IsOpen (K : Set G))
    (χ : G →* Ωˣ) (hχ : ∀ k ∈ K, χ k = 1) : SphericalTransfer K K Ω where
  isCompact_KG := hKc
  isOpen_KG := hK
  isCompact_KH := hKc
  isOpen_KH := hK
  toLinearMap :=
    { toFun := fun f => ⟨fun x => (χ x : Ω) * f.1 x, by
        obtain ⟨hc, hl, hr⟩ := f.2
        refine ⟨show HasCompactSupport ((fun x => (χ x : Ω)) * f.1) from hc.mul_left,
          fun k hk g => ?_, fun k hk g => ?_⟩
        · show (χ (k * g) : Ω) * f.1 (k * g) = χ g * f.1 g
          rw [map_mul, hχ k hk, one_mul, hl k hk g]
        · show (χ (g * k) : Ω) * f.1 (g * k) = χ g * f.1 g
          rw [map_mul, hχ k hk, mul_one, hr k hk g]⟩
      map_add' := fun f g => Subtype.ext (funext fun x => mul_add _ _ _)
      map_smul' := fun c f => Subtype.ext (funext fun x => mul_left_comm _ _ _) }
  map_unit _ := funext fun x => by
    change (χ x : Ω) * Set.indicator (K : Set G) (fun _ => (1 : Ω)) x =
      Set.indicator (K : Set G) (fun _ => (1 : Ω)) x
    by_cases hx : x ∈ K
    · simp [hx, hχ x hx]
    · simp [hx]
  map_conv f g _ := funext fun x => by
    change (χ x : Ω) * sphericalConv K f.1 g.1 x =
      sphericalConv K (fun y => (χ y : Ω) * f.1 y) (fun y => (χ y : Ω) * g.1 y) x
    have hs := AddMonoidHom.map_finsum_of_injective (AddMonoidHom.mulLeft (χ x : Ω))
      (fun a b h => (χ x).mul_right_inj.1 h)
      (fun y : G ⧸ K => f.1 y.out * g.1 (y.out⁻¹ * x))
    refine hs.trans (finsum_congr fun y => ?_)
    change (χ x : Ω) * (f.1 y.out * g.1 (y.out⁻¹ * x)) =
      ((χ y.out : Ω) * f.1 y.out) * ((χ (y.out⁻¹ * x) : Ω) * g.1 (y.out⁻¹ * x))
    have e : (χ y.out : Ω) * χ (y.out⁻¹ * x) = χ x := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    rw [← e]; ring

end Twist

/-- `x ↦ ‖x‖` on `ℚ_pˣ`. -/
def normUnits (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℝˣ :=
  Units.map (normHom : ℚ_[p] →*₀ ℝ).toMonoidHom

theorem isOpen_ker_normUnits (p : ℕ) [Fact p.Prime] :
    IsOpen ((normUnits p).ker : Set ℚ_[p]ˣ) := by
  have : ((normUnits p).ker : Set ℚ_[p]ˣ) = Units.val ⁻¹' Metric.sphere 0 1 := by
    ext x
    simp [MonoidHom.mem_ker, normUnits, Units.ext_iff]
  rw [this]
  exact (IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) one_ne_zero).preimage Units.continuous_val

theorem isCompact_ker_normUnits (p : ℕ) [Fact p.Prime] :
    IsCompact ((normUnits p).ker : Set ℚ_[p]ˣ) := by
  have hc : Continuous (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) :=
    Continuous.units_map _ continuous_subtype_val
  refine (isCompact_range hc).of_isClosed_subset
    ((normUnits p).ker.isClosed_of_isOpen (isOpen_ker_normUnits p)) fun x hx => ?_
  have h1 : ‖(x : ℚ_[p])‖ = 1 := by
    simpa [MonoidHom.mem_ker, normUnits, Units.ext_iff] using hx
  have h2 : ‖(↑x⁻¹ : ℚ_[p])‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]
  exact ⟨⟨⟨x, h1.le⟩, ⟨↑x⁻¹, h2.le⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩,
    Units.ext rfl⟩

/-- The unramified character `|·|_p : ℚ_pˣ → ℂˣ`. -/
def absChar (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℂˣ :=
  (Units.map Complex.ofRealHom.toMonoidHom).comp (normUnits p)



end NT.Witnesses.RepresentationTheory.Endoscopy.Basic
