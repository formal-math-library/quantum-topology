/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.RegularMapsRep

/-!
# Push-forward along the first projection of a product

A factorization on a product of two spaces, of a potential that comes from the first factor, is a
factorization on this factor.  Its values are the regular maps from the second factor, and the
differential acts on them pointwise.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.BorelSpace.fibrePush`: this factorization.

## Main results

* `MatrixFactorization.BorelSpace.fibreForm_total`: its total operator is that of the factorization
  on the product.
-/

noncomputable section

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S F : BorelSpace G R₀ n ℓ}
  {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-! ### Regular maps on products -/

section Curry

variable {Z Y : Type*} {R : Subalgebra ℂ (Z → ℂ)} {R' : Subalgebra ℂ (Y → ℂ)}

/-- A regular map to the regular maps from a space is a regular map on the product. -/
theorem uncurry_mem_regularMaps {f : Z → regularMaps R' W}
    (hf : f ∈ regularMaps R (regularMaps R' W)) :
    (fun p : Z × Y => (f p.1).1 p.2) ∈ regularMaps (prodRing R R') W :=
  regularMaps_induction (P := fun f : Z → regularMaps R' W =>
      (fun p : Z × Y => (f p.1).1 p.2) ∈ regularMaps (prodRing R R') W) hf
    (fun _ ha v => smul_mem_regularMaps (fst_mem_prodRing ha)
      (comp_mem_regularMaps Prod.snd (fun _ => snd_mem_prodRing) v.2)) fun _ _ => add_mem

variable {f : Z × Y → W}

/-- A regular map on a product, as a map to the regular maps from the second factor. -/
def curryMap (hf : f ∈ regularMaps (prodRing R R') W) (z : Z) : regularMaps R' W :=
  ⟨fun y => f (z, y), section_vec_mem_regularMaps hf z⟩

theorem curryMap_mem (hf : f ∈ regularMaps (prodRing R R') W) :
    curryMap hf ∈ regularMaps R (regularMaps R' W) :=
  codRestrict_mem_regularMaps (curry_vec_mem_regularMaps hf) _

end Curry

/-! ### Forms on the product -/

/-- A form whose values are regular maps from the second factor, as a form on the product. -/
def uncurryForm : (Finset (Root n ℓ) → S.Point → regularMaps F.ring W) →ₗ[ℂ]
    Finset (Root n ℓ) → (S.prod F).Point → W where
  toFun m T p := (m T p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uncurryForm_injective :
    Function.Injective (uncurryForm (S := S) (F := F) (W := W)) := fun _ _ h =>
  funext fun T => funext fun x => Subtype.ext (funext fun y => congrFun (congrFun h T) (x, y))

theorem uncurryForm_mem {m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W}
    (hm : m ∈ S.cochains (regularMaps F.ring W)) : uncurryForm m ∈ (S.prod F).cochains W :=
  fun T => uncurry_mem_regularMaps (hm T)

theorem uncurryForm_ext (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W) :
    uncurryForm (Forms.ext a m) = Forms.ext a (uncurryForm m) := by
  funext T p
  show (Forms.ext a m T p.1).1 p.2 = _
  rw [Forms.ext_apply, Forms.ext_apply]
  split_ifs <;> rfl

theorem uncurryForm_int (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W) :
    uncurryForm (Forms.int a m) = Forms.int a (uncurryForm m) := by
  funext T p
  show (Forms.int a m T p.1).1 p.2 = _
  rw [Forms.int, Forms.int]
  split_ifs <;> rfl

variable {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- The roots act on the product through both factors. -/
theorem uncurryForm_lieForm (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ)
    {m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W}
    (hm : m ∈ S.cochains (regularMaps F.ring W)) :
    uncurryForm (S.lieForm (regularMapsRep F ρ) a m) =
      (S.prod F).lieForm ρ a (uncurryForm m) := by
  funext T p
  let E : (S.Point → regularMaps F.ring W) →ₗ[ℂ] W :=
    { toFun := fun g => (g p.1).1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (curveDeriv_linearMap E (curve_mem (isRationalRep_regularMapsRep F hρ) a (hm T))).symm.trans
    (curveDeriv_linearMap (LinearMap.proj p : ((S.prod F).Point → W) →ₗ[ℂ] W)
      (curve_mem hρ a (uncurryForm_mem hm T)))

/-- The Chevalley–Eilenberg differentials correspond. -/
theorem uncurryForm_ce (hρ : IsRationalRep R₀ ρ)
    {m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W}
    (hm : m ∈ S.cochains (regularMaps F.ring W)) :
    uncurryForm (S.ce (regularMapsRep F ρ) m) = (S.prod F).ce ρ (uncurryForm m) := by
  simp only [ce, ceOn, bracketForm, map_sum, map_sub, uncurryForm_ext, uncurryForm_int,
    uncurryForm_lieForm hρ _ hm]

/-- A linear map, applied to the values of regular maps. -/
def valueMap (F : BorelSpace G R₀ n ℓ) (L : W →ₗ[ℂ] V) :
    regularMaps F.ring W →ₗ[ℂ] regularMaps F.ring V :=
  (L.compLeft _).restrict fun _ => linearMap_comp_mem_regularMaps L

/-- A field of operators on the product acts on the regular maps from the second factor. -/
def fibreField (f : (S.prod F).Field W V)
    (hf : ∀ T w, (fun p => f T p w) ∈ regularMaps (S.prod F).ring V) :
    S.Field (regularMaps F.ring W) (regularMaps F.ring V) := fun T x =>
  (LinearMap.pi fun y => (f T (x, y)).comp (LinearMap.proj y)).restrict fun _ hu =>
    apply_mem_regularMaps (S := F) (fun w => section_vec_mem_regularMaps (hf T w) x) hu

/-- The actions of fields correspond. -/
theorem uncurryForm_act {σ : W →ₗ[ℂ] W} {τ : V →ₗ[ℂ] V} {f : (S.prod F).Field W V}
    (hf : ∀ T w, (fun p => f T p w) ∈ regularMaps (S.prod F).ring V)
    (m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W) :
    uncurryForm (S.act (valueMap F σ) (valueMap F τ) (fibreField f hf) m) =
      (S.prod F).act σ τ f (uncurryForm m) := by
  have key (k : ℕ) (U : Finset (Root n ℓ)) (x : S.Point) (u : regularMaps F.ring W)
      (y : F.Point) : ((conjParity (valueMap F σ) (valueMap F τ) ^ k) (fibreField f hf U x) u).1 y =
        (conjParity σ τ ^ k) (f U (x, y)) (u.1 y) := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply]
      exact congrArg τ (ih _)
  funext T p
  show (Forms.mul _ _ _ m T p.1 : regularMaps F.ring V).1 p.2 = _
  simp only [act, Forms.mul, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun U _ => congrArg (Forms.shuffle U (T \ U) • ·)
    (key (T \ U).card U p.1 (m (T \ U) p.1) p.2)

/-- The total operators correspond. -/
theorem uncurryForm_totalOp (hρ : IsRationalRep R₀ ρ) {σ : W →ₗ[ℂ] W} {d : (S.prod F).Field W W}
    (hd : ∀ T w, (fun p => d T p w) ∈ regularMaps (S.prod F).ring W)
    {m : Finset (Root n ℓ) → S.Point → regularMaps F.ring W}
    (hm : m ∈ S.cochains (regularMaps F.ring W)) :
    uncurryForm (S.totalOp (regularMapsRep F ρ) (valueMap F σ) (fibreField d hd) m) =
      (S.prod F).totalOp ρ σ d (uncurryForm m) := by
  rw [totalOp, map_add, uncurryForm_ce hρ hm, uncurryForm_act hd]
  rfl

/-! ### Factorizations -/

/-- A homogeneous field on the product acts on the regular maps from the second factor by one of the
same degree. -/
theorem isHomogeneous_fibreField {ρ' : Representation ℂ (EquivGroup G n ℓ) V} {σ : W →ₗ[ℂ] W}
    {τ : V →ₗ[ℂ] V} {p : ℤ} {f : (S.prod F).Field W V}
    (hf : (S.prod F).IsHomogeneous ρ σ ρ' τ p f) :
    S.IsHomogeneous (regularMapsRep F ρ) (valueMap F σ) (regularMapsRep F ρ') (valueMap F τ) p
      (fibreField f hf.regular) where
  regular T u := codRestrict_mem_regularMaps (f := fun x => (fibreField f hf.regular T x u).1)
    (curry_vec_mem_regularMaps (apply_mem_regularMaps (S := S.prod F) (hf.regular T)
      (f := fun q => u.1 q.2) (comp_mem_regularMaps Prod.snd (fun _ => snd_mem_prodRing) u.2))) _
  parity T x u := Subtype.ext (funext fun y => hf.parity T (x, y) (u.1 y))
  equivariant s T x u := Subtype.ext (funext fun y => by
    have h := hf.equivariant s T (x, (strongIncl G n ℓ s)⁻¹ • y)
      (u.1 ((strongIncl G n ℓ s)⁻¹ • y))
    have e : strongIncl G n ℓ s • ((x, (strongIncl G n ℓ s)⁻¹ • y) : (S.prod F).Point) =
        (strongIncl G n ℓ s • x, y) := Prod.ext rfl (smul_inv_smul _ y)
    rwa [e] at h)

variable {φ : S.Point → ℂ}

/-- The push-forward of a factorization along the first projection of a product. -/
def fibrePush (X : MixedFactorization (S.prod F) fun p => φ p.1) : MixedFactorization S φ where
  carrier := regularMaps F.ring X.carrier
  rep := regularMapsRep F X.rep
  rational := isRationalRep_regularMapsRep F X.rational
  sign := valueMap F X.sign
  sign_sign u := Subtype.ext (funext fun y => X.sign_sign (u.1 y))
  sign_rep h u := Subtype.ext (funext fun y => X.sign_rep h (u.1 (h⁻¹ • y)))
  diff := fibreField X.diff X.homogeneous.regular
  homogeneous := isHomogeneous_fibreField X.homogeneous
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hrep, hsign, hd⟩ := X.filtered
    refine ⟨N, fun k => ⨅ y, (Φ k).comap ((LinearMap.proj y).comp (Submodule.subtype _)),
      ?_, ?_, fun i j hij => iInf_mono fun y => Submodule.comap_mono (ha hij), ?_, ?_, ?_⟩
    · simp [h0]
    · refine eq_bot_iff.2 fun u hu => Subtype.ext (funext fun y => ?_)
      simpa [hN] using (Submodule.mem_iInf _).1 hu y
    · exact fun k h u hu => (Submodule.mem_iInf _).2 fun y =>
        hrep k _ _ ((Submodule.mem_iInf _).1 hu (h⁻¹ • y))
    · exact fun k u hu => (Submodule.mem_iInf _).2 fun y =>
        hsign k _ ((Submodule.mem_iInf _).1 hu y)
    · exact fun T hT x k u hu => (Submodule.mem_iInf _).2 fun y =>
        hd T hT _ k _ ((Submodule.mem_iInf _).1 hu y)
  total_total m hm := uncurryForm_injective (by
    have hm' := uncurryForm_mem hm
    have ht := uncurryForm_totalOp X.rational (σ := X.sign) X.homogeneous.regular hm
    have hc : S.totalOp (regularMapsRep F X.rep) (valueMap F X.sign)
        (fibreField X.diff X.homogeneous.regular) m ∈ S.cochains (regularMaps F.ring X.carrier) :=
      add_mem (ceOn_mem_cochains (isRationalRep_regularMapsRep F X.rational) hm)
        (act_mem_cochains (isHomogeneous_fibreField X.homogeneous).regular hm)
    rw [uncurryForm_totalOp X.rational X.homogeneous.regular hc, ht]
    exact X.total_total _ hm')

variable (X : MixedFactorization (S.prod F) fun p => φ p.1)
  {m m' : Finset (Root n ℓ) → S.Point → (fibrePush X).carrier}

/-- A form with values in the push-forward, as a form on the product. -/
def fibreForm (m : Finset (Root n ℓ) → S.Point → (fibrePush X).carrier) :
    Finset (Root n ℓ) → (S.prod F).Point → X.carrier :=
  uncurryForm (W := X.carrier) m

theorem fibreForm_injective (h : fibreForm X m = fibreForm X m') : m = m' :=
  uncurryForm_injective (W := X.carrier) h

theorem fibreForm_mem (hm : m ∈ S.cochains (fibrePush X).carrier) :
    fibreForm X m ∈ (S.prod F).cochains X.carrier :=
  uncurryForm_mem (W := X.carrier) hm

/-- The total operator of the push-forward is that of the factorization on the product. -/
theorem fibreForm_total (hm : m ∈ S.cochains (fibrePush X).carrier) :
    fibreForm X ((fibrePush X).total m) = X.total (fibreForm X m) :=
  uncurryForm_totalOp (W := X.carrier) X.rational X.homogeneous.regular hm

end MatrixFactorization.BorelSpace
