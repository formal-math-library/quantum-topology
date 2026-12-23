import Canon.Lemmas.MatrixFactorization.EquivariantWeights
import Canon.Lemmas.MatrixFactorization.IntertwinerProjection
import Canon.MatrixFactorization.Equivariant.Field

/-!
# Torus weights of cochains and the invariant idempotents on their maps

On a space with an action of `G × B^ℓ × T_sc` the cochains with values in a rational
representation are the sum of their weight spaces for the torus `T^ℓ × T_sc` and the total
parity. So the maps from a rational representation to cochains carry the projection on those of
given degree and parity, and the columns of a homogeneous field are fixed by it. These are the
idempotents of `exists_homotopy_fixed`.

## Main results

* `MatrixFactorization.iSup_weightVectors_cochainAction`.
* `MatrixFactorization.fieldColumns_intertwinesUpTo_iff`.
* `MatrixFactorization.homogeneousProjection_eq_self_iff`.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The torus `T^ℓ × T_sc`. -/
abbrev ScaledTorus (n ℓ : ℕ) : Type := (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ)

/-- Combinations of characters stay so along a homomorphism. -/
theorem comp_mem_characterRing {A B : Type*} [Monoid A] [Monoid B] (φ : A →* B) {f : B → ℂ}
    (hf : f ∈ characterRing ℂ B) : (fun a => f (φ a)) ∈ characterRing ℂ A := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨χ, rfl⟩ := hx
    exact character_mem_characterRing (χ.comp φ)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- Regular maps for the combinations of characters are combinations of characters. -/
theorem mem_span_characters_of_mem_regularMaps {A : Type*} [Monoid A] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {f : A → V} (hf : f ∈ regularMaps (characterRing ℂ A) V) :
    f ∈ Submodule.span ℂ {f : A → V | ∃ (χ : A →* ℂ) (v : V), f = fun a => χ a • v} :=
  regularMaps_induction (P := fun f => f ∈ Submodule.span ℂ _) hf
    (fun _ ha v => smul_mem_span_characters ha v) fun _ _ hf hg => Submodule.add_mem _ hf hg

/-- The torus translates of a regular map are a combination of characters. -/
theorem mapRep_torusIncl_mem_regularMaps {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    (hρ : IsRationalRep R₀ ρ) {f : S.Point → W} (hf : f ∈ regularMaps S.ring W) :
    (fun s => S.mapRep ρ (torusIncl G n ℓ s) f) ∈
      regularMaps (characterRing ℂ (ScaledTorus n ℓ)) (S.Point → W) := by
  refine regularMaps_induction
    (P := fun f => (fun s => S.mapRep ρ (torusIncl G n ℓ s) f) ∈ regularMaps _ (S.Point → W))
    hf (fun a ha v => ?_) fun f g hf hg => ?_
  rotate_left
  · simp only [map_add]
    exact add_mem hf hg
  have h₁ := comp_mem_regularMaps (R' := characterRing ℂ (ScaledTorus n ℓ)) (torusIncl G n ℓ)
    (fun f hf => comp_torusIncl_mem_characterRing hf) (hρ v)
  have h₂ := comp_mem_regularMaps (R' := characterRing ℂ (ScaledTorus n ℓ))
    (fun s => torusIncl G n ℓ s⁻¹) (fun f hf => comp_mem_characterRing
      (MonoidHom.id (ScaledTorus n ℓ))⁻¹ (comp_torusIncl_mem_characterRing hf))
    (curry_mem_regularMaps (S.regular_smul a ha))
  convert bilinear_mem_regularMaps
    (LinearMap.mk₂ ℂ (fun (c : S.Point → ℂ) (w : W) => fun z => c z • w)
      (fun c d w => funext fun z => add_smul (c z) (d z) w)
      (fun r c w => funext fun z => mul_smul r (c z) w)
      (fun c v w => funext fun z => smul_add (c z) v w)
      (fun r c w => funext fun z => smul_comm (c z) r w)) h₂ h₁ using 2 with s
  funext z
  simp [map_inv]

/-- The regular maps, with their action of the torus. -/
def regularAction (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    ScaledTorus n ℓ →* Module.End ℂ (regularMaps S.ring W) :=
  restrictAction ((S.mapRep ρ).comp (torusIncl G n ℓ)) _ fun _ _ hv =>
    BorelSpace.mapRep_mem_regularMaps _ hv

/-- The regular maps to a rational representation are the sum of their torus weight spaces. -/
theorem iSup_weightVectors_regularAction {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    (hρ : IsRationalRep R₀ ρ) : ⨆ χ, weightVectors (regularAction (S := S) ρ) χ = ⊤ :=
  iSup_weightVectors_restrictAction _ _ fun _ hf =>
    mem_span_characters_of_mem_regularMaps (mapRep_torusIncl_mem_regularMaps hρ hf)

/-- The torus translates of a form: the translates of the coefficients times the weights of the
monomials. -/
def formsAction (S : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    ScaledTorus n ℓ →* Module.End ℂ (Finset (Root n ℓ) → S.Point → W) where
  toFun s := LinearMap.pi fun T =>
    (monomialWeight G T ((1 : G), s) : ℂ) •
      (S.mapRep ρ (torusIncl G n ℓ s) ∘ₗ LinearMap.proj T)
  map_one' := by
    refine LinearMap.ext fun m => funext fun T => ?_
    have h : monomialWeight G T ((1 : G), (1 : ScaledTorus n ℓ)) = 1 := map_one _
    simp [h]
  map_mul' s s' := by
    refine LinearMap.ext fun m => funext fun T => ?_
    have h : monomialWeight G T ((1 : G), s * s') =
        monomialWeight G T ((1 : G), s) * monomialWeight G T ((1 : G), s') := by
      rw [← map_mul]
      congr 1
      simp
    simp [h, smul_smul]

theorem formsAction_apply (ρ : Representation ℂ (EquivGroup G n ℓ) W) (s : ScaledTorus n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) (T : Finset (Root n ℓ)) :
    formsAction S ρ s m T =
      (monomialWeight G T ((1 : G), s) : ℂ) • S.mapRep ρ (torusIncl G n ℓ s) (m T) :=
  rfl

theorem formsAction_mem_cochains (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (s : ScaledTorus n ℓ) : ∀ m ∈ S.cochains W, formsAction S ρ s m ∈ S.cochains W :=
  fun _ hm T => Submodule.smul_mem _ _ (BorelSpace.mapRep_mem_regularMaps _ (hm T))

/-- The cochains, with their action of the torus. -/
def cochainAction (S : BorelSpace G R₀ n ℓ) (ρ : Representation ℂ (EquivGroup G n ℓ) W) :
    ScaledTorus n ℓ →* Module.End ℂ (S.cochains W) :=
  restrictAction (formsAction S ρ) _ (formsAction_mem_cochains ρ)

/-- The cochains of a rational representation are the sum of their torus weight spaces. -/
theorem iSup_weightVectors_cochainAction {ρ : Representation ℂ (EquivGroup G n ℓ) W}
    (hρ : IsRationalRep R₀ ρ) : ⨆ χ, weightVectors (cochainAction S ρ) χ = ⊤ := by
  classical
  refine iSup_weightVectors_restrictAction _ _ fun m hm =>
    mem_span_characters_of_mem_regularMaps ?_
  have e : (fun s => formsAction S ρ s m) = ∑ T, fun s =>
      LinearMap.single ℂ (fun _ : Finset (Root n ℓ) => S.Point → W) T
        ((monomialWeight G T ((1 : G), s) : ℂ) • S.mapRep ρ (torusIncl G n ℓ s) (m T)) := by
    funext s
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (formsAction S ρ s m)).symm
  rw [e]
  refine Submodule.sum_mem _ fun T _ => linearMap_comp_mem_regularMaps _ (smul_mem_regularMaps ?_
    (mapRep_torusIncl_mem_regularMaps hρ (hm T)))
  exact character_mem_characterRing
    ((Units.coeHom ℂ).comp ((monomialWeight G T).comp (MonoidHom.inr G (ScaledTorus n ℓ))))

/-- The total parity of cochains. -/
def cochainSign (S : BorelSpace G R₀ n ℓ) (σ : Module.End ℂ W) : Module.End ℂ (S.cochains W) where
  toFun m := ⟨Forms.totalSign σ m.1, BorelSpace.totalSign_mem_cochains σ m.2⟩
  map_add' m m' := Subtype.ext (funext fun T => funext fun z => by simp [Forms.totalSign])
  map_smul' c m := Subtype.ext (funext fun T => funext fun z => by
    simp [Forms.totalSign, smul_comm c])

variable {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : Module.End ℂ W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : Module.End ℂ W'}

theorem cochainSign_mul_self (hσ : ∀ w, σ (σ w) = w) :
    cochainSign S σ * cochainSign S σ = 1 := by
  refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => ?_)
  simp [cochainSign, Forms.totalSign, smul_smul, hσ, ← mul_pow]

theorem commute_cochainSign (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (s : ScaledTorus n ℓ) :
    Commute (cochainSign S σ) (cochainAction S ρ s) := by
  refine LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => ?_)
  simp [cochainSign, Forms.totalSign, cochainAction, restrictAction, formsAction_apply, hσρ,
    smul_smul, mul_comm]

theorem sign_mul_self (hσ : ∀ w, σ (σ w) = w) : σ * σ = 1 := LinearMap.ext hσ

theorem commute_sign (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (s : ScaledTorus n ℓ) :
    Commute σ ((ρ.comp (torusIncl G n ℓ)) s) :=
  LinearMap.ext fun w => hσρ (torusIncl G n ℓ s) w

/-- The character by which homogeneous fields of degree and parity `p` intertwine. -/
def degreeCharacter (n ℓ : ℕ) (p : ℤ) : ScaledTorus n ℓ × ℤˣ →* ℂˣ where
  toFun x := x.1.2.2 ^ (-p) * (Units.map (Int.castRingHom ℂ).toMonoidHom x.2) ^ p
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

/-- The columns of a regular field. -/
def fieldColumns (f : S.Field W W')
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') : W →ₗ[ℂ] S.cochains W' where
  toFun w := ⟨fun T z => f T z w, fun T => hf T w⟩
  map_add' v w := Subtype.ext (funext fun _ => funext fun _ => map_add _ v w)
  map_smul' c w := Subtype.ext (funext fun _ => funext fun _ => map_smul _ c w)

/-- A regular field has parity `p` and degree `p` for the torus exactly when its columns
intertwine up to the character of `p`. -/
theorem fieldColumns_intertwinesUpTo_iff (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hσ' : ∀ w, σ' (σ' w) = w)
    (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w)) (p : ℤ) (f : S.Field W W')
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') :
    IntertwinesUpTo (signedAction (ρ.comp (torusIncl G n ℓ)) σ (sign_mul_self hσ)
        (commute_sign hσρ))
        (signedAction (cochainAction S ρ') (cochainSign S σ') (cochainSign_mul_self hσ')
          (commute_cochainSign hσρ'))
        (degreeCharacter n ℓ p) (fieldColumns f hf) ↔
      (∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) ∧
        ∀ (s : ScaledTorus n ℓ) T z w,
          f T (torusIncl G n ℓ s • z) (ρ (torusIncl G n ℓ s) w) =
            ((monomialWeight G T ((1 : G), s) : ℂ) * (s.2.2 : ℂ) ^ p) •
              ρ' (torusIncl G n ℓ s) (f T z w) := by
  have hp1 : ((-1 : ℂ)) ≠ 0 := by norm_num
  constructor
  · intro h
    refine ⟨fun T z w => ?_, fun s T z w => ?_⟩
    · have h0 : (-1 : ℂ) ^ T.card • σ' (f T z w) = (-1 : ℂ) ^ p • f T z (σ w) := by
        have := congrArg (fun m => m.1 T z) (h (1, -1) w)
        simpa [signedAction_neg_one, fieldColumns, cochainSign, Forms.totalSign, degreeCharacter]
          using this
      rw [zpow_add₀ hp1, zpow_natCast, mul_comm, mul_smul, ← h0, smul_smul, ← mul_pow]
      simp
    · have h0 := congrArg (fun m => m.1 T (torusIncl G n ℓ s • z)) (h (s, 1) w)
      simp [signedAction_one_right, fieldColumns, cochainAction, restrictAction,
        formsAction_apply, degreeCharacter] at h0
      rw [mul_comm, mul_smul, h0, smul_smul, mul_inv_cancel₀ (zpow_ne_zero p s.2.2.ne_zero),
        one_smul]
  · rintro ⟨hpar, heq⟩ ⟨s, u⟩ w
    have key : ∀ (y : W) T z, (monomialWeight G T ((1 : G), s) : ℂ) •
        ρ' (torusIncl G n ℓ s) (f T ((torusIncl G n ℓ s)⁻¹ • z) y) =
          ((s.2.2 : ℂ) ^ p)⁻¹ • f T z (ρ (torusIncl G n ℓ s) y) := fun y T z => by
      have := heq s T ((torusIncl G n ℓ s)⁻¹ • z) y
      rw [smul_inv_smul] at this
      rw [this, smul_smul, ← mul_assoc, mul_comm ((s.2.2 : ℂ) ^ p)⁻¹, mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero p s.2.2.ne_zero), mul_one]
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa [signedAction_one_right, fieldColumns, cochainAction, restrictAction,
        formsAction_apply, degreeCharacter] using key w T z
    · have hs : ∀ z, (-1 : ℂ) ^ T.card • σ' (f T z w) = (-1 : ℂ) ^ p • f T z (σ w) := fun z => by
        rw [hpar, smul_smul, zpow_add₀ hp1, zpow_natCast, mul_left_comm, ← mul_pow]
        simp
      have := key (σ w) T z
      simp [signedAction_neg_one, fieldColumns, cochainAction, cochainSign, Forms.totalSign,
        restrictAction, formsAction_apply, degreeCharacter]
      rw [← map_smul, hs, map_smul, smul_comm, this, smul_smul, mul_comm]

/-- The projection on the maps to cochains of degree and parity `p`. -/
def homogeneousProjection (S : BorelSpace G R₀ n ℓ) (hρ : IsRationalRep R₀ ρ)
    (hσ : ∀ w, σ (σ w) = w) (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hρ' : IsRationalRep R₀ ρ')
    (hσ' : ∀ w, σ' (σ' w) = w) (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w)) (p : ℤ) :
    Module.End ℂ (W →ₗ[ℂ] S.cochains W') :=
  intertwinerProjection
    (iSup_weightVectors_signedAction _ (sign_mul_self hσ) (commute_sign hσρ)
      hρ.iSup_weightVectors)
    (iSup_weightVectors_signedAction _ (cochainSign_mul_self hσ') (commute_cochainSign hσρ')
      (iSup_weightVectors_cochainAction (S := S) hρ'))
    (degreeCharacter n ℓ p)

/-- The columns fixed by the projection are those of the fields homogeneous of degree `p` for the
torus. -/
theorem homogeneousProjection_eq_self_iff (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w)
    (hσρ : ∀ h w, σ (ρ h w) = ρ h (σ w)) (hρ' : IsRationalRep R₀ ρ') (hσ' : ∀ w, σ' (σ' w) = w)
    (hσρ' : ∀ h w, σ' (ρ' h w) = ρ' h (σ' w)) (p : ℤ) (f : S.Field W W')
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') :
    homogeneousProjection S hρ hσ hσρ hρ' hσ' hσρ' p (fieldColumns f hf) = fieldColumns f hf ↔
      (∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) ∧
        ∀ (s : ScaledTorus n ℓ) T z w,
          f T (torusIncl G n ℓ s • z) (ρ (torusIncl G n ℓ s) w) =
            ((monomialWeight G T ((1 : G), s) : ℂ) * (s.2.2 : ℂ) ^ p) •
              ρ' (torusIncl G n ℓ s) (f T z w) :=
  (intertwinerProjection_eq_self_iff _ _ _).trans
    (fieldColumns_intertwinesUpTo_iff hσ hσρ hσ' hσρ' p f hf)

end MatrixFactorization
