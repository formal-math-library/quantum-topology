import Canon.Lemmas.Links3.Proofs.Gauge.NahmPole
import Canon.Lemmas.FurtherNotions.NahmPole.Quasiregular
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.KernelTransfer
import Canon.Published3.Gauge.BoundaryGauge
import Canon.Published3.Gauge.LocalNahmPole

/-!
# Windows at a Nahm pole

The proofs on the regularity of solutions with a Nahm pole use a notion of their own, and gauge
transformations can be described in two ways.

* `KapustinWitten.StatementNotions.IsPoleWindow G t ε Ω e A Φ` is a local solution that differs from
  the Nahm pole by `O(y^(ε-1))`, where `e` is a coframe of the four-manifold which is a product near
  the boundary. Such an `e` is the coframe `productCoframe e₀` of a coframe `e₀` of the boundary.
  For a quasiregular triple in a compact group, such as the principal ones of the proofs, this is
  the official `Published3.KapustinWitten.IsLocalNahmPole` of `e₀`. For other triples the official
  notion asks more: the parts in the centraliser of the triple vanish at the boundary, and
  `ε > 1/2` if spin `1/2` occurs. The points below the boundary play no role in the official notion;
  the set `Ω` may contain other ones.
* One may ask smoothness and the limit at the boundary of the gauge transformation and of its
  inverse. This is the official `Published3.KapustinWitten.IsBoundaryGauge`, which asks them of the
  gauge transformation alone.

## Main results

* `Published3.Links.PoleWindow.exists_eqOn_productCoframe`
* `Published3.Links.PoleWindow.isLocalNahmPole_iff`: the official notion for any triple.
* `Published3.Links.PoleWindow.isLocalNahmPole_iff_of_isQuasiregularTriple` and
  `Published3.Links.PoleWindow.isPoleWindow_iff`: the two notions for a quasiregular one.
* `Published3.Links.PoleWindow.not_isLocalNahmPole_of_isPoleWindow`: they differ for the triple
  zero.
* `Published3.Links.PoleWindow.isRegauged_iff`
-/

open Asymptotics Filter Set TopologicalSpace
open KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff Matrix Topology

namespace Published3.Links.PoleWindow

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-! ### The inverse of a smooth map -/

omit [NormedAlgebra ℝ 𝔸] in
/-- Inverses of elements that tend to an invertible one tend to its inverse. -/
theorem tendsto_inverse {α : Type*} {l : Filter α} {h k : α → 𝔸} {a b : 𝔸}
    (hh : Tendsto h l (𝓝 a)) (hab : a * b = 1) (hk : ∀ᶠ x in l, k x * h x = 1) :
    Tendsto k l (𝓝 b) := by
  have hδ : Tendsto (fun x => ‖a - h x‖ * ‖b‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).sub hh).norm.mul_const ‖b‖
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_
    (by simpa using hδ.const_mul (2 * ‖b‖)))
  filter_upwards [hk, hδ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hx'
  have e : k x - b = k x * (a - h x) * b := by
    rw [mul_sub, hx, sub_mul, one_mul, mul_assoc, hab, mul_one]
  have h1 : ‖k x - b‖ ≤ ‖k x‖ * (‖a - h x‖ * ‖b‖) := by
    rw [e, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have h2 : ‖k x‖ ≤ 2 * ‖b‖ := by
    have h3 : ‖k x‖ ≤ ‖k x - b‖ + ‖b‖ := by simpa using norm_add_le (k x - b) b
    have h4 := mul_le_mul_of_nonneg_left hx' (norm_nonneg (k x))
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h k : E → 𝔸} {V : Set E}

/-- The derivative of the inverse of a map. -/
theorem hasFDerivAt_inverse (hV : IsOpen V) (h₁ : EqOn (h * k) 1 V) (h₂ : EqOn (k * h) 1 V)
    {z : E} (hz : z ∈ V) {L : E →L[ℝ] 𝔸} (hL : HasFDerivAt h L z) :
    HasFDerivAt k (-(ContinuousLinearMap.mulLeftRight ℝ 𝔸 (k z) (k z)).comp L) z := by
  have hk : Tendsto k (𝓝 z) (𝓝 (k z)) :=
    tendsto_inverse hL.continuousAt (h₁ hz) (eventually_of_mem (hV.mem_nhds hz) fun _ h => h₂ h)
  have h0 : (fun w => k w - k z) =o[𝓝 z] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using hk.sub_const (k z))
  have h3 : (fun w => L (w - z)) =O[𝓝 z] fun w => ‖w - z‖ := (L.isBigO_sub (𝓝 z) z).norm_right
  have h4 : (fun w => h w - h z - L (w - z)) =o[𝓝 z] fun w => ‖w - z‖ :=
    hL.isLittleO.norm_right
  have h5 := (((hk.isBigO_one ℝ).mul_isLittleO h4).mul_isBigO
    (isBigO_const_const (k z) one_ne_zero (𝓝 z) : (fun _ => k z) =O[𝓝 z] fun _ => (1 : ℝ))).add
      ((h0.mul_isBigO h3).mul_isBigO
        (isBigO_const_const (k z) one_ne_zero (𝓝 z) : (fun _ => k z) =O[𝓝 z] fun _ => (1 : ℝ)))
  refine .of_isLittleO ((h5.neg_left.congr' ?_ (.of_forall fun w => ?_)).of_norm_right)
  · filter_upwards [hV.mem_nhds hz] with w hw
    have e1 : k w * h w = 1 := h₂ hw
    have e2 : h z * k z = 1 := h₁ hz
    have e3 : k w * h z * k z = k w := by rw [mul_assoc, e2, mul_one]
    have e4 : k w * h w * k z = k z := by rw [e1, one_mul]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mulLeftRight_apply, mul_sub, sub_mul, e3, e4]
    noncomm_ring
  · simp

/-- The inverse of a smooth map is smooth. -/
theorem contDiffOn_inverse (hV : IsOpen V) (h₁ : EqOn (h * k) 1 V) (h₂ : EqOn (k * h) 1 V)
    (hh : ContDiffOn ℝ ∞ h V) : ContDiffOn ℝ ∞ k V := by
  have hd : ∀ z ∈ V, HasFDerivAt k
      (-(ContinuousLinearMap.mulLeftRight ℝ 𝔸 (k z) (k z)).comp (fderiv ℝ h z)) z := fun z hz =>
    hasFDerivAt_inverse hV h₁ h₂ hz
      ((hh.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 fun z hz => (hd z hz).continuousAt.continuousWithinAt
  | succ n ih =>
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hV).2
      ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
        fun h => (WithTop.natCast_ne_top n h).elim, ?_⟩
    refine ContDiffOn.congr ?_ fun z hz => (hd z hz).fderiv
    have h3 : ContDiffOn ℝ n (fderiv ℝ h) V :=
      contDiffOn_infty.1 ((contDiffOn_infty_iff_fderiv_of_isOpen hV).1 hh).2 n
    exact (((contDiffOn_const.clm_apply ih).clm_apply ih).clm_comp h3).neg

end Inverse

/-! ### Gauge transformations -/

/-- **Gauge transformations** that are smooth for `y > 0` and tend to one at the boundary, together
with their inverses, are the official ones. -/
theorem isRegauged_iff {G : Submonoid 𝔸} {U : Opens Coord} {h k : Coord → 𝔸}
    {A Φ A' Φ' : Coord → Fin 4 → 𝔸} :
    ((ContDiffOn ℝ ∞ h ((U : Set Coord) ∩ upperPart) ∧
          ContDiffOn ℝ ∞ k ((U : Set Coord) ∩ upperPart)) ∧
        (∀ z ∈ (U : Set Coord) ∩ upperPart,
          h z ∈ G ∧ k z ∈ G ∧ h z * k z = 1 ∧ k z * h z = 1) ∧
        (∀ z₀ ∈ U, z₀ 3 = 0 →
          Tendsto h (𝓝[(U : Set Coord) ∩ upperPart] z₀) (𝓝 1) ∧
            Tendsto k (𝓝[(U : Set Coord) ∩ upperPart] z₀) (𝓝 1)) ∧
        (∀ z ∈ (U : Set Coord) ∩ upperPart, ∀ μ,
          A' z μ = k z * A z μ * h z + k z * fderiv ℝ h z (Pi.single μ 1)) ∧
        (∀ z ∈ (U : Set Coord) ∩ upperPart, ∀ μ, Φ' z μ = k z * Φ z μ * h z)) ↔
      Published3.KapustinWitten.IsBoundaryGauge G U h k A Φ A' Φ' := by
  have hV : IsOpen ((U : Set Coord) ∩ upperPart) := U.isOpen.inter isOpen_upperPart
  constructor
  · rintro ⟨hs, hg, ht, hA, hΦ⟩
    exact ⟨hs.1, ⟨fun z hz => (hg z hz).1, fun z hz => (hg z hz).2.1,
      fun z hz => (hg z hz).2.2.1, fun z hz => (hg z hz).2.2.2⟩,
      fun z hz => funext (hA z hz), fun z hz => funext (hΦ z hz),
      fun z hz hz' => (ht z hz hz').1⟩
  · rintro ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩
    exact ⟨⟨h1, contDiffOn_inverse hV h4 h5 h1⟩, fun z hz => ⟨h2 hz, h3 hz, h4 hz, h5 hz⟩,
      fun z hz hz' => ⟨h8 z hz hz', tendsto_inverse (h8 z hz hz') (one_mul 1)
        (eventually_of_mem self_mem_nhdsWithin fun _ h => h5 h)⟩,
      fun z hz => congrFun (h6 hz), fun z hz => congrFun (h7 hz)⟩

/-! ### Local solutions -/

/-- The coframe `e¹, e², e³, dy` of a coframe of the boundary. -/
def productCoframe (e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex (finSumFinEquiv (m := 3) (n := 1)) (finSumFinEquiv (m := 3) (n := 1))
    (Matrix.fromBlocks (e₀ (Fin.init z)) 0 0 1)

section Coframe

variable (e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord)

/-- The components of the coframe of the boundary. -/
theorem productCoframe_castSucc (a b : Fin 3) :
    productCoframe e₀ z a.castSucc b.castSucc = e₀ (Fin.init z) a b := by
  simp [productCoframe]

/-- The other components. -/
theorem productCoframe_three : productCoframe e₀ z 3 3 = 1 ∧
    ∀ a : Fin 3, productCoframe e₀ z a.castSucc 3 = 0 ∧ productCoframe e₀ z 3 a.castSucc = 0 := by
  have h : finSumFinEquiv.symm (3 : Fin (3 + 1)) = .inr 0 := rfl
  exact ⟨by simp [productCoframe, h], fun a => ⟨by simp [productCoframe, h],
    by simp [productCoframe, h]⟩⟩

/-- The determinant. -/
theorem det_productCoframe : (productCoframe e₀ z).det = (e₀ (Fin.init z)).det := by
  rw [productCoframe, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

/-- The metric. -/
theorem productCoframe_transpose_mul : (productCoframe e₀ z)ᵀ * productCoframe e₀ z =
    Published3.KapustinWitten.productGram e₀ z := by
  simp [productCoframe, Published3.KapustinWitten.productGram, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.submatrix_mul_equiv]

end Coframe

/-- The coframe of a window is that of a coframe of the boundary. -/
theorem exists_eqOn_productCoframe {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {ε : ℝ} {Ω : Set Coord}
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}
    (h : IsPoleWindow G t ε Ω e A Φ) : ∃ e₀, EqOn e (productCoframe e₀) Ω := by
  obtain ⟨e₀, he, -⟩ := NahmPole.exists_nahmPole_eq_poleForm h
  refine ⟨e₀, fun z hz => Matrix.ext fun μ ν => ?_⟩
  obtain ⟨h3, h0⟩ := h.product z hz
  obtain ⟨h3', h0'⟩ := productCoframe_three e₀ z
  refine Fin.lastCases ?_ (fun a => ?_) μ <;> refine Fin.lastCases ?_ (fun b => ?_) ν
  · exact h3.trans h3'.symm
  · exact (h0 b).2.trans (h0' b).2.symm
  · exact (h0 a).1.trans (h0' a).1.symm
  · rw [productCoframe_castSucc, he z hz]

section Window

variable {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {ε : ℝ} {Ω : Set Coord}
  {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸} {U : Opens Coord}

/-- The pole of the coframe of the four-manifold is that of the coframe of the boundary. -/
theorem poleForm_productCoframe {z : Coord} (he : e z = productCoframe e₀ z) :
    poleForm t e z = Published3.KapustinWitten.nahmPole t e₀ z :=
  NahmPole.poleForm_eq_nahmPole t (fun a b => by rw [he, productCoframe_castSucc])
    fun a => by rw [he]; exact ((productCoframe_three e₀ z).2 a).1

/-- The left sides of the equations are the same in the two notions. -/
theorem jetEquations_productCoframe {z : Coord} (he : EqOn e (productCoframe e₀) Ω)
    (hΩ : Ω ∈ 𝓝 z) (hU : (U : Set Coord) ∈ 𝓝 z) :
    jetEquations ((e z)ᵀ * e z) (divCoeff (fun w => (e w)ᵀ * e w) Ω z) (jet A z) (jet Φ z) =
      jetEquations (Published3.KapustinWitten.productGram e₀ z)
        (divCoeff (Published3.KapustinWitten.productGram e₀) U z) (jet A z) (jet Φ z) := by
  have h : ∀ w ∈ Ω, (e w)ᵀ * e w = Published3.KapustinWitten.productGram e₀ w := fun w hw => by
    rw [he hw, productCoframe_transpose_mul]
  rw [h z (mem_of_mem_nhds hΩ), divCoeff_eq_of_eventuallyEq hΩ hU (eventually_of_mem hΩ h)]

omit [NormedAlgebra ℝ 𝔸] in
/-- The bounds of the two notions on a compact set. -/
theorem isBigO_iff_exists_bound {K : Set Coord} {a : ℝ} {f : Coord → Fin 4 → 𝔸} :
    f =O[𝓟 (K ∩ {z | 0 < z 3})] (fun z => z 3 ^ a) ↔
      ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ∀ μ, ‖f z μ‖ ≤ C * z 3 ^ a := by
  refine isBigO_principal.trans (exists_congr fun C => forall₂_congr fun z hz => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hz.2) a), pi_norm_le_iff_of_nonempty]

/-- A window is a local solution in the official sense if the clauses on the triple, on spin `1/2`
and on the centraliser hold. -/
theorem isLocalNahmPole_of_isPoleWindow (h : IsPoleWindow G t ε Ω e A Φ)
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hb : ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2))
    (hs : (∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
        ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) →
      1 / 2 < ε)
    (hc : ∀ ℓ : 𝔸 →L[ℝ] ℝ,
      (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
      ∀ z₀ ∈ U, z₀ 3 = 0 →
        (∀ a : Fin 3, Tendsto (fun z => ℓ (A z a.castSucc)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0)) ∧
          Tendsto (fun z => ℓ (Φ z 3)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0))
    (he : EqOn e (productCoframe e₀) Ω) (hΩ : ∀ z, 0 ≤ z 3 → (z ∈ Ω ↔ z ∈ U)) :
    Published3.KapustinWitten.IsLocalNahmPole G t e₀ U A Φ := by
  have hmem : ∀ z ∈ U, 0 < z 3 → z ∈ Ω ∩ upperPart := fun z hz hz' => ⟨(hΩ z hz'.le).2 hz, hz'⟩
  refine
    { triple_mem := ht
      triple_bracket := hb
      contDiffOn_coframe := fun a b => ?_
      det_coframe_pos := fun z hz hz' => ?_
      mem_lieAlgebra := fun z hz hz' => h.mem z (hmem z hz hz')
      contDiffOn := ⟨contDiffOn_pi.2 fun μ => ?_, contDiffOn_pi.2 fun μ => ?_⟩
      equations := fun z hz hz' => ?_
      isBigO := ⟨ε, h.exponent, hs, fun K hK hK' => ?_⟩
      tendsto_zero := hc }
  · have hsub : (U : Set Coord) ∩ {z | 0 ≤ z 3} ⊆ Ω := fun z hz => (hΩ z hz.2).2 hz.1
    exact ((h.coframe a.castSucc b.castSucc).mono hsub).congr fun z hz => by
      rw [he (hsub hz), productCoframe_castSucc]
  · rw [← det_productCoframe, ← he ((hΩ z hz').2 hz)]
    exact h.det_pos z ((hΩ z hz').2 hz)
  · exact (h.connection μ).mono fun z hz => hmem z hz.1 hz.2
  · exact (h.higgs μ).mono fun z hz => hmem z hz.1 hz.2
  · rw [← jetEquations_productCoframe he (h.isOpen.mem_nhds (hmem z hz hz').1)
      (U.isOpen.mem_nhds hz)]
    exact h.equations z (hmem z hz hz')
  · have hcl : IsClosed {z : Coord | 0 ≤ z 3} := isClosed_le continuous_const (continuous_apply 3)
    obtain ⟨C, hC⟩ := h.bound (K ∩ {z | 0 ≤ z 3}) (hK'.inter_right hcl) fun z hz =>
      (hΩ z hz.2).2 (hK hz.1)
    have hC' : ∀ z ∈ K ∩ upperPart, ∀ μ, _ := fun z hz =>
      hC z ⟨⟨hz.1, le_of_lt (show 0 < z 3 from hz.2)⟩, hz.2⟩
    refine ⟨isBigO_iff_exists_bound.2 ⟨C, fun z hz μ => (hC' z hz μ).1⟩,
      isBigO_iff_exists_bound.2 ⟨C, fun z hz μ => ?_⟩⟩
    rw [Pi.sub_apply, Pi.sub_apply, ← poleForm_productCoframe (he (hmem z (hK hz.1) hz.2).1)]
    exact (hC' z hz μ).2

/-- The points of an open set over or under which it has points with `y > 0`. -/
def shadow (U : Opens Coord) : Set Coord :=
  U ∩ ⋃ s : ℝ, (fun w => w + Pi.single 3 s) ⁻¹' (U ∩ upperPart)

/-- These points form an open set. -/
theorem isOpen_shadow (U : Opens Coord) : IsOpen (shadow U) :=
  U.isOpen.inter (isOpen_iUnion fun _ =>
    (U.isOpen.inter isOpen_upperPart).preimage (continuous_id.add continuous_const))

/-- All points with `y ≥ 0` are among them. -/
theorem mem_shadow_iff {z : Coord} (hz : 0 ≤ z 3) : z ∈ shadow U ↔ z ∈ U := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hc : Tendsto (fun s : ℝ => z + Pi.single 3 s) (𝓝[>] 0) (𝓝 z) := by
    have h' : Continuous fun s : ℝ => z + (Pi.single 3 s : Coord) :=
      continuous_const.add (continuous_single (A := fun _ => ℝ) 3)
    have h0 := (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Pi.single_zero, add_zero] at h0
  obtain ⟨s, hs, hs'⟩ := ((hc.eventually (U.isOpen.mem_nhds h)).and self_mem_nhdsWithin).exists
  refine mem_iUnion.2 ⟨s, hs, ?_⟩
  show 0 < (z + Pi.single 3 s : Coord) 3
  simpa using add_pos_of_nonneg_of_pos hz hs'

/-- A shift of `y` keeps the other coordinates. -/
theorem init_add_single (z : Coord) (s : ℝ) : Fin.init (z + Pi.single 3 s) = Fin.init z := by
  funext a
  have h : a.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last a
  simp [Fin.init, h]

/-- **Official local solutions and windows**, for any triple: an official solution on `U` is a
window for some exponent, on a set with the same points where `y ≥ 0`, with the clauses on the
triple, on spin `1/2` and on the centraliser. -/
theorem isLocalNahmPole_iff :
    Published3.KapustinWitten.IsLocalNahmPole G t e₀ U A Φ ↔
      ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
        ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2)) ∧
      (∃ ε, ((∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
            ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) →
          1 / 2 < ε) ∧
        ∃ Ω : Set Coord, (∀ z, 0 ≤ z 3 → (z ∈ Ω ↔ z ∈ U)) ∧
          IsPoleWindow G t ε Ω (productCoframe e₀) A Φ) ∧
      ∀ ℓ : 𝔸 →L[ℝ] ℝ,
        (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
        ∀ z₀ ∈ U, z₀ 3 = 0 →
          (∀ a : Fin 3, Tendsto (fun z => ℓ (A z a.castSucc)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0)) ∧
            Tendsto (fun z => ℓ (Φ z 3)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0) := by
  refine ⟨fun h => ?_, fun ⟨⟨ht, hb⟩, ⟨_, hs, _, hΩ, h⟩, hc⟩ =>
    isLocalNahmPole_of_isPoleWindow h ht hb hs hc (fun _ _ => rfl) hΩ⟩
  obtain ⟨ε, hε, hs, h6⟩ := h.isBigO
  refine ⟨⟨h.triple_mem, h.triple_bracket⟩, ⟨ε, hs, shadow U, fun z => mem_shadow_iff, hε,
    isOpen_shadow U, fun a μ => ?_, fun z hz => ?_, fun z _ => productCoframe_three e₀ z,
    fun z _ z' _ h => ?_, fun μ => ?_, fun μ => ?_, fun z hz => h.mem_lieAlgebra z hz.1.1 hz.2,
    fun z hz => ?_, fun K hK hK' => ?_⟩, h.tendsto_zero⟩
  · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) μ
    · exact contDiffOn_const.congr fun z _ => (productCoframe_three e₀ z).1
    · exact contDiffOn_const.congr fun z _ => ((productCoframe_three e₀ z).2 b).2
    · exact contDiffOn_const.congr fun z _ => ((productCoframe_three e₀ z).2 a).1
    · intro z hz
      obtain ⟨s, hs⟩ := mem_iUnion.1 hz.2
      have h7 : ContDiffAt ℝ ∞ (fun w : Coord => e₀ (Fin.init w) a b) (z + Pi.single 3 s) :=
        (h.contDiffOn_coframe a b).contDiffAt
          (mem_of_superset ((U.isOpen.inter isOpen_upperPart).mem_nhds hs)
            fun w hw => ⟨hw.1, le_of_lt (show 0 < w 3 from hw.2)⟩)
      refine ((h7.comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
        (.of_forall fun w => ?_)).contDiffWithinAt
      rw [productCoframe_castSucc]
      exact congrArg (fun x => e₀ x a b) (init_add_single w s).symm
  · obtain ⟨s, hs, hs'⟩ := mem_iUnion.1 hz.2
    rw [det_productCoframe, ← init_add_single z s]
    exact h.det_coframe_pos _ hs (le_of_lt hs')
  · rw [productCoframe, h]
    rfl
  · exact (contDiffOn_pi.1 h.contDiffOn.1 μ).mono fun z hz => ⟨hz.1.1, hz.2⟩
  · exact (contDiffOn_pi.1 h.contDiffOn.2 μ).mono fun z hz => ⟨hz.1.1, hz.2⟩
  · rw [jetEquations_productCoframe (fun _ _ => rfl) ((isOpen_shadow U).mem_nhds hz.1)
      (U.isOpen.mem_nhds hz.1.1)]
    exact h.equations z hz.1.1 hz.2
  · obtain ⟨C, hC⟩ := isBigO_iff_exists_bound.1 (h6 K (fun z hz => (hK' hz).1) hK).1
    obtain ⟨C', hC'⟩ := isBigO_iff_exists_bound.1 (h6 K (fun z hz => (hK' hz).1) hK).2
    refine ⟨max C C', fun z hz μ => ?_⟩
    have hy : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg (le_of_lt (show 0 < z 3 from hz.2)) _
    rw [poleForm_productCoframe rfl]
    exact ⟨(hC z hz μ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy),
      (hC' z hz μ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)⟩

end Window

/-! ### Quasiregular triples -/

section Quasiregular

open FurtherTheorems.NahmPole
open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {ε : ℝ} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {e₀ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {A Φ : Coord → Fin 4 → Matrix n n ℂ}
  {U : Opens Coord}

/-- For a quasiregular triple the clauses on the triple, on spin `1/2` and on the centraliser hold
at every window. -/
theorem clauses_of_isQuasiregularTriple (hG : IsCompactUnitaryGroup G)
    (ht : IsQuasiregularTriple G t)
    (hm : ∀ z ∈ U, 0 < z 3 → ∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
        ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2)) ∧
      (¬ ∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
        ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) ∧
      ∀ ℓ : Matrix n n ℂ →L[ℝ] ℝ,
        (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
        ∀ z₀ ∈ U, z₀ 3 = 0 →
          (∀ a : Fin 3, Tendsto (fun z => ℓ (A z a.castSucc)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0)) ∧
            Tendsto (fun z => ℓ (Φ z 3)) (𝓝[{z | 0 < z 3}] z₀) (𝓝 0) := by
  refine ⟨⟨fun a => Submodule.subset_span (ht.1 a), fun a => ?_⟩, fun ⟨X, hX, hX0, hs⟩ =>
    hX0 (FurtherNotions.NahmPole.eq_zero_of_spinHalf hG ht hX hs), fun ℓ hℓ z₀ hz₀ _ => ?_⟩
  · fin_cases a
    exacts [ht.2.1.1, ht.2.1.2.1, ht.2.1.2.2]
  · have hzero : ∀ᶠ z in 𝓝[{z : Coord | 0 < z 3}] z₀, ∀ μ, ℓ (A z μ) = 0 ∧ ℓ (Φ z μ) = 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (U.isOpen.mem_nhds hz₀)]
        with z hz hzU μ
      exact ⟨FurtherNotions.NahmPole.apply_eq_zero hG ht ℓ hℓ (hm z hzU hz μ).1,
        FurtherNotions.NahmPole.apply_eq_zero hG ht ℓ hℓ (hm z hzU hz μ).2⟩
    exact ⟨fun a => tendsto_const_nhds.congr' (hzero.mono fun z hz => (hz _).1.symm),
      tendsto_const_nhds.congr' (hzero.mono fun z hz => (hz _).2.symm)⟩

/-- **The windows of the proofs** are the official local solutions: for a quasiregular triple in a
compact group, such as a principal one, an official solution on `U` is a window for some exponent,
on a set with the same points where `y ≥ 0`. -/
theorem isLocalNahmPole_iff_of_isQuasiregularTriple (hG : IsCompactUnitaryGroup G)
    (ht : IsQuasiregularTriple G t) :
    Published3.KapustinWitten.IsLocalNahmPole G t e₀ U A Φ ↔
      ∃ ε, ∃ Ω : Set Coord, (∀ z, 0 ≤ z 3 → (z ∈ Ω ↔ z ∈ U)) ∧
        IsPoleWindow G t ε Ω (productCoframe e₀) A Φ := by
  refine ⟨fun h => ?_, fun ⟨ε, Ω, hΩ, h⟩ => ?_⟩
  · obtain ⟨-, ⟨ε, -, Ω, hΩ, h'⟩, -⟩ := isLocalNahmPole_iff.1 h
    exact ⟨ε, Ω, hΩ, h'⟩
  · obtain ⟨h1, h2, h3⟩ := clauses_of_isQuasiregularTriple (U := U) hG ht fun z hz hz' =>
      h.mem z ⟨(hΩ z hz'.le).2 hz, hz'⟩
    exact isLocalNahmPole_iff.2 ⟨h1, ⟨ε, fun hs => (h2 hs).elim, Ω, hΩ, h⟩, h3⟩

/-- A window with a given exponent, set and coframe is an official local solution for the coframe of
the boundary with the bounds of the exponent; the coframe is smooth and oriented below the boundary
too. -/
theorem isPoleWindow_iff (hG : IsCompactUnitaryGroup G) (ht : IsQuasiregularTriple G t) :
    IsPoleWindow G t ε U e A Φ ↔
      (0 < ε ∧ (∀ a μ, ContDiffOn ℝ ∞ (fun z => e z a μ) U) ∧ ∀ z ∈ U, 0 < (e z).det) ∧
      (∃ e₀, EqOn e (productCoframe e₀) U ∧
        Published3.KapustinWitten.IsLocalNahmPole G t e₀ U A Φ) ∧
      ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ z ∈ K ∩ upperPart, ∀ μ,
        ‖A z μ‖ ≤ C * z 3 ^ (ε - 1) ∧ ‖Φ z μ - poleForm t e z μ‖ ≤ C * z 3 ^ (ε - 1) := by
  refine ⟨fun h => ⟨⟨h.exponent, h.coframe, h.det_pos⟩, ?_, h.bound⟩,
    fun ⟨⟨hε, he, hd⟩, ⟨e₀, he₀, h⟩, hb⟩ => ⟨hε, U.isOpen, he, hd, fun z hz => ?_,
      fun z hz z' hz' h0 => ?_, fun μ => ?_, fun μ => ?_,
      fun z hz => h.mem_lieAlgebra z hz.1 hz.2, fun z hz => ?_, hb⟩⟩
  · obtain ⟨e₀, he₀⟩ := exists_eqOn_productCoframe h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := clauses_of_isQuasiregularTriple (U := U) hG ht fun z hz hz' =>
      h.mem z ⟨hz, hz'⟩
    exact ⟨e₀, he₀, isLocalNahmPole_of_isPoleWindow h h1 h2 (fun hs => (h3 hs).elim) h4 he₀
      fun _ _ => Iff.rfl⟩
  · rw [he₀ hz]
    exact productCoframe_three e₀ z
  · rw [he₀ hz, he₀ hz', productCoframe, h0]
    rfl
  · exact contDiffOn_pi.1 h.contDiffOn.1 μ
  · exact contDiffOn_pi.1 h.contDiffOn.2 μ
  · rw [jetEquations_productCoframe he₀ (U.isOpen.mem_nhds hz.1) (U.isOpen.mem_nhds hz.1)]
    exact h.equations z hz.1 hz.2

end Quasiregular

/-- For the triple zero the two notions differ: `Φ = dy` on the flat half-space is a window, but no
official solution, as its normal component does not vanish at the boundary. -/
theorem not_isLocalNahmPole_of_isPoleWindow :
    IsPoleWindow ⊤ (0 : Fin 3 → ℝ) 1 univ (productCoframe fun _ => 1) 0 (fun _ => Pi.single 3 1) ∧
      ¬ Published3.KapustinWitten.IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ 0
        fun _ => Pi.single 3 1 := by
  have h1 : (productCoframe fun _ => 1) = fun _ => 1 := funext fun z => by
    simp [productCoframe, Matrix.fromBlocks_one]
  have hp : ∀ z, poleForm (0 : Fin 3 → ℝ) (fun _ => 1) z = 0 := fun z => funext fun μ => by
    simp [poleForm]
  constructor
  · rw [h1]
    refine
      { exponent := one_pos
        isOpen := isOpen_univ
        coframe := fun _ _ => contDiffOn_const
        det_pos := by simp
        product := fun _ _ => ⟨rfl, fun a => ⟨Matrix.one_apply_ne (Fin.castSucc_ne_last a),
          Matrix.one_apply_ne (Fin.castSucc_ne_last a).symm⟩⟩
        tangential := fun _ _ _ _ _ => rfl
        connection := fun _ => contDiffOn_const
        higgs := fun _ => contDiffOn_const
        mem := fun _ _ _ => ⟨Submodule.zero_mem _, Submodule.subset_span fun _ => trivial⟩
        equations := fun z _ => ?_
        bound := fun K _ _ => ⟨1, fun z _ μ => ?_⟩ }
    · refine Prod.ext (funext₂ fun μ ν => ?_) ?_ <;>
        simp [jetEquations, jet, starTwo, divergence, divCoeff, mul_comm]
    · rw [hp]
      simpa [Pi.norm_single] using norm_le_pi_norm (Pi.single 3 1 : Coord) μ
  · intro h
    have hlim : (𝓝[{z : Coord | 0 < z 3}] 0).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
        (f := fun s : ℝ => (Pi.single 3 s : Coord)) (b := 𝓝[>] 0) ?_ ?_)
      · simpa using ((continuous_single (A := fun _ => ℝ) (3 : Fin 4)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    simpa using (h.tendsto_zero (.id ℝ ℝ) (by simp) 0 trivial rfl).2

end Published3.Links.PoleWindow
