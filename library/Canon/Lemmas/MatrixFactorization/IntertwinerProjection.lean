import Canon.Lemmas.MatrixFactorization.WeightDecomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.CharP.Invertible

/-!
# The projection of linear maps on intertwiners up to a character

For representations of a monoid that are sums of their weight spaces and a character `θ` with
nonzero values, keep of a linear map on each weight space only the component of the weight shifted
by `θ`. This is an idempotent on linear maps with image the maps that intertwine up to `θ`, and it
commutes with composition by intertwiners. A parity is one more weight, of the group of signs.
These are the idempotents of the complexes of equivariant maps of given degree and parity.
-/

namespace MatrixFactorization

open DirectSum

variable {K : Type*} [Field K] {S : Type*} [Monoid S] {W W' W'' : Type*}
  [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] [AddCommGroup W''] [Module K W'']
  {ρ : S →* Module.End K W} {ρ' : S →* Module.End K W'} {ρ'' : S →* Module.End K W''}

/-- A character with nonzero values as one with values in the field. -/
abbrev toCharacter (θ : S →* Kˣ) : S →* K := (Units.coeHom K).comp θ

/-- The maps that intertwine up to the character `θ`. -/
def IntertwinesUpTo (ρ : S →* Module.End K W) (ρ' : S →* Module.End K W') (θ : S →* Kˣ)
    (L : W →ₗ[K] W') : Prop :=
  ∀ s v, ρ' s (L v) = (θ s : K) • L (ρ s v)

/-- A map that intertwines up to `θ` shifts the weights by `θ`. -/
theorem IntertwinesUpTo.map_mem {θ : S →* Kˣ} {L : W →ₗ[K] W'}
    (hL : IntertwinesUpTo ρ ρ' θ L) {χ : S →* K} {v : W} (hv : v ∈ weightVectors ρ χ) :
    L v ∈ weightVectors ρ' (toCharacter θ * χ) := fun s => by
  rw [hL, hv s, map_smul, smul_smul]
  rfl

theorem toCharacter_mul_injective (θ : S →* Kˣ) :
    Function.Injective fun χ : S →* K => toCharacter θ * χ := fun χ ψ h => by
  ext s
  exact mul_left_cancel₀ (θ s).ne_zero (DFunLike.congr_fun h s)

/-- The decomposition of a sum of weight spaces. -/
noncomputable def weightEquiv [DecidableEq (S →* K)] (hρ : ⨆ χ, weightVectors ρ χ = ⊤) :
    (⨁ χ, weightVectors ρ χ) ≃ₗ[K] W :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightVectors ρ) hρ)

/-- A linear map is determined on the weight vectors. -/
theorem ext_weightVectors (hρ : ⨆ χ, weightVectors ρ χ = ⊤) {L L' : W →ₗ[K] W'}
    (h : ∀ χ, ∀ v ∈ weightVectors ρ χ, L v = L' v) : L = L' :=
  LinearMap.ext fun v => by
    have hv : v ∈ ⨆ χ, weightVectors ρ χ := hρ ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem χ x hx => exact h χ x hx
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]

/-- A map that shifts the weights by `θ` intertwines up to `θ`. -/
theorem intertwinesUpTo_of_map_mem (hρ : ⨆ χ, weightVectors ρ χ = ⊤) {θ : S →* Kˣ}
    {L : W →ₗ[K] W'}
    (h : ∀ χ, ∀ v ∈ weightVectors ρ χ, L v ∈ weightVectors ρ' (toCharacter θ * χ)) :
    IntertwinesUpTo ρ ρ' θ L := fun s => LinearMap.congr_fun
  (ext_weightVectors hρ (L := (ρ' s) ∘ₗ L) (L' := (θ s : K) • L ∘ₗ ρ s) fun χ v hv => by
    show ρ' s (L v) = (θ s : K) • L (ρ s v)
    rw [h χ v hv s, hv s, map_smul, smul_smul]
    rfl)

/-- The projection of linear maps on those that intertwine up to `θ`: on the weight vectors of
weight `χ` follow the map by the projection on the weight `θ * χ`. -/
noncomputable def intertwinerProjection (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hρ' : ⨆ χ, weightVectors ρ' χ = ⊤) (θ : S →* Kˣ) : Module.End K (W →ₗ[K] W') :=
  haveI := Classical.decEq (S →* K)
  { toFun := fun h => DirectSum.toModule K (S →* K) W'
        (fun χ => weightProjection hρ' (toCharacter θ * χ) ∘ₗ h ∘ₗ (weightVectors ρ χ).subtype) ∘ₗ
      (weightEquiv hρ).symm.toLinearMap
    map_add' := fun h h' => by
      rw [← LinearMap.add_comp]
      congr 1
      refine DirectSum.linearMap_ext K fun χ => LinearMap.ext fun v => ?_
      simp
    map_smul' := fun c h => by
      rw [RingHom.id_apply, ← LinearMap.smul_comp]
      congr 1
      refine DirectSum.linearMap_ext K fun χ => LinearMap.ext fun v => ?_
      simp }

variable (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (hρ' : ⨆ χ, weightVectors ρ' χ = ⊤) (θ : S →* Kˣ)

theorem intertwinerProjection_apply (h : W →ₗ[K] W') {χ : S →* K} {v : W}
    (hv : v ∈ weightVectors ρ χ) :
    intertwinerProjection hρ hρ' θ h v = weightProjection hρ' (toCharacter θ * χ) (h v) := by
  classical
  have e : (weightEquiv hρ).symm v = DirectSum.lof K (S →* K) _ χ ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of _ χ ⟨v, hv⟩).symm
  simp only [intertwinerProjection, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  convert DirectSum.toModule_lof K χ (φ := fun χ =>
    weightProjection hρ' (toCharacter θ * χ) ∘ₗ h ∘ₗ (weightVectors ρ χ).subtype) ⟨v, hv⟩ using 3
  rfl

theorem intertwinesUpTo_intertwinerProjection (h : W →ₗ[K] W') :
    IntertwinesUpTo ρ ρ' θ (intertwinerProjection hρ hρ' θ h) :=
  intertwinesUpTo_of_map_mem hρ fun χ v hv => by
    rw [intertwinerProjection_apply hρ hρ' θ h hv]
    exact weightProjection_mem hρ' _ _

/-- The fixed maps of the projection are those that intertwine up to `θ`. -/
theorem intertwinerProjection_eq_self_iff {h : W →ₗ[K] W'} :
    intertwinerProjection hρ hρ' θ h = h ↔ IntertwinesUpTo ρ ρ' θ h := by
  refine ⟨fun e => e ▸ intertwinesUpTo_intertwinerProjection hρ hρ' θ h,
    fun hh => ext_weightVectors hρ fun χ v hv => ?_⟩
  rw [intertwinerProjection_apply hρ hρ' θ h hv, weightProjection_of_mem hρ' (hh.map_mem hv)]

theorem intertwinerProjection_idem (h : W →ₗ[K] W') :
    intertwinerProjection hρ hρ' θ (intertwinerProjection hρ hρ' θ h) =
      intertwinerProjection hρ hρ' θ h :=
  (intertwinerProjection_eq_self_iff hρ hρ' θ).2
    (intertwinesUpTo_intertwinerProjection hρ hρ' θ h)

variable {θ}

/-- An intertwiner up to a character commutes with the projections on the shifted weights. -/
theorem IntertwinesUpTo.map_weightProjection {θ' : S →* Kˣ} {L : W →ₗ[K] W'}
    (hL : IntertwinesUpTo ρ ρ' θ' L) (χ : S →* K) (v : W) :
    L (weightProjection hρ χ v) = weightProjection hρ' (toCharacter θ' * χ) (L v) := by
  refine LinearMap.congr_fun (ext_weightVectors hρ (L := L ∘ₗ weightProjection hρ χ)
    (L' := weightProjection hρ' (toCharacter θ' * χ) ∘ₗ L) fun ψ x hx => ?_) v
  simp only [LinearMap.comp_apply]
  rcases eq_or_ne ψ χ with rfl | hne
  · rw [weightProjection_of_mem hρ hx, weightProjection_of_mem hρ' (hL.map_mem hx)]
  · rw [weightProjection_of_mem_ne hρ hne hx, weightProjection_of_mem_ne hρ'
      (fun e => hne (toCharacter_mul_injective θ' e)) (hL.map_mem hx), map_zero]

theorem toCharacter_mul (θ θ' : S →* Kˣ) :
    toCharacter (θ * θ') = toCharacter θ * toCharacter θ' := by
  ext s
  simp

/-- The projection commutes with composition by an intertwiner on the left. -/
theorem comp_intertwinerProjection (hρ'' : ⨆ χ, weightVectors ρ'' χ = ⊤) {θ' : S →* Kˣ}
    {L : W' →ₗ[K] W''} (hL : IntertwinesUpTo ρ' ρ'' θ' L) (h : W →ₗ[K] W') :
    L ∘ₗ intertwinerProjection hρ hρ' θ h = intertwinerProjection hρ hρ'' (θ' * θ) (L ∘ₗ h) :=
  ext_weightVectors hρ fun χ v hv => by
    simp only [LinearMap.comp_apply, intertwinerProjection_apply _ _ _ _ hv]
    rw [hL.map_weightProjection hρ' hρ'', toCharacter_mul, mul_assoc]

/-- The projection commutes with composition by an intertwiner on the right. -/
theorem intertwinerProjection_comp (hρ'' : ⨆ χ, weightVectors ρ'' χ = ⊤) {θ' : S →* Kˣ}
    {L : W'' →ₗ[K] W} (hL : IntertwinesUpTo ρ'' ρ θ' L) (h : W →ₗ[K] W') :
    intertwinerProjection hρ hρ' θ h ∘ₗ L = intertwinerProjection hρ'' hρ' (θ * θ') (h ∘ₗ L) :=
  ext_weightVectors hρ'' fun χ v hv => by
    simp only [LinearMap.comp_apply, intertwinerProjection_apply _ _ _ _ hv,
      intertwinerProjection_apply _ _ _ _ (hL.map_mem hv)]
    rw [toCharacter_mul, mul_assoc]

/-- The projection commutes with an intertwining endomorphism of the target, as the projections
of a grading. -/
theorem intertwinerProjection_comm {L : W' →ₗ[K] W'} (hL : IntertwinesUpTo ρ' ρ' 1 L)
    (h : W →ₗ[K] W') :
    L ∘ₗ intertwinerProjection hρ hρ' θ h = intertwinerProjection hρ hρ' θ (L ∘ₗ h) := by
  rw [comp_intertwinerProjection hρ hρ' hρ' hL,
    show (1 : S →* Kˣ) * θ = θ from MonoidHom.ext fun s => one_mul (θ s)]

section Parity

variable (ρ) (σ : Module.End K W)

/-- The action extended by a commuting involution, as the action of the group of signs. -/
def signedAction (hσσ : σ * σ = 1) (hσρ : ∀ s, Commute σ (ρ s)) :
    S × ℤˣ →* Module.End K W where
  toFun p := ρ p.1 * if p.2 = 1 then 1 else σ
  map_one' := by simp
  map_mul' p q := by
    have h : ((if (p.2 * q.2) = 1 then 1 else σ) : Module.End K W) =
        (if p.2 = 1 then 1 else σ) * if q.2 = 1 then 1 else σ := by
      rcases Int.units_eq_one_or p.2 with e | e <;> rcases Int.units_eq_one_or q.2 with e' | e' <;>
        simp [e, e', hσσ]
    have hc : Commute (if p.2 = 1 then 1 else σ : Module.End K W) (ρ q.1) := by
      split_ifs
      · exact Commute.one_left _
      · exact hσρ _
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, h]
    rw [mul_assoc (ρ p.1), mul_assoc (ρ p.1), ← mul_assoc (ρ q.1), ← hc.eq, mul_assoc]

variable {σ} (hσσ : σ * σ = 1) (hσρ : ∀ s, Commute σ (ρ s))

theorem signedAction_one_right (s : S) : signedAction ρ σ hσσ hσρ (s, 1) = ρ s := by
  simp [signedAction]

theorem signedAction_neg_one (s : S) : signedAction ρ σ hσσ hσρ (s, -1) = ρ s * σ := by
  simp [signedAction]

/-- A sum of weight spaces with a commuting involution is a sum of weight spaces of the extended
action. -/
theorem iSup_weightVectors_signedAction [NeZero (2 : K)] (hρ : ⨆ χ, weightVectors ρ χ = ⊤) :
    ⨆ χ, weightVectors (signedAction ρ σ hσσ hσρ) χ = ⊤ := by
  refine eq_top_iff.2 fun v hv0 => ?_
  clear hv0
  have hv : v ∈ ⨆ χ, weightVectors ρ χ := hρ ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mem χ x hx =>
    have hxs : σ x ∈ weightVectors ρ χ := fun s => by
      rw [← Module.End.mul_apply, ← (hσρ s).eq, Module.End.mul_apply, hx s, map_smul]
    have hσ : σ (σ x) = x := LinearMap.congr_fun hσσ x
    have hu : ∀ ε : S × ℤˣ →* K, ∀ y ∈ weightVectors ρ χ,
        (∀ s, ε (s, 1) = χ s) → (∀ s, χ s • σ y = ε (s, -1) • y) →
          y ∈ weightVectors (signedAction ρ σ hσσ hσρ) ε := by
      rintro ε y hy h₁ h₂ ⟨s, u⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [signedAction_one_right, hy s, h₁]
      · rw [signedAction_neg_one, ← (hσρ s).eq, Module.End.mul_apply, hy s, map_smul, h₂]
    let sgn : ℤˣ →* K := (Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ)
    have h2 : x = (2 : K)⁻¹ • (x + σ x) + (2 : K)⁻¹ • (x - σ x) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul,
        inv_mul_cancel₀ (two_ne_zero' K), one_smul]
    rw [h2]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem
      (χ.comp (MonoidHom.fst S ℤˣ)) (hu _ _ (Submodule.add_mem _ hx hxs) (fun s => by simp)
        fun s => by simp [hσ, add_comm])))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem
        (χ.comp (MonoidHom.fst S ℤˣ) * sgn.comp (MonoidHom.snd S ℤˣ))
        (hu _ _ (Submodule.sub_mem _ hx hxs) (fun s => by simp [sgn]) fun s => by
          simp [sgn, hσ, smul_sub]; abel)))

end Parity

end MatrixFactorization
