import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.FieldAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.YonedaComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The Spencer complex of a Lie–Rinehart ring

Let functions and vector fields of a Lie–Rinehart ring `L` over `A` act in a ring `D`, such as the
differential operators of `A`, and let `E` be a flat connection, `L` and `E` finite projective over
`A`.  The forms on `L` with values in `E ⊗ K`, for a module `K` over `D`, are the maps to `K` from
a chain complex of finite projective modules over `D`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.spencerComplex`: the complex.
* `SatakeTheory.CoarseFunctor.Spencer.spencerForms`: the maps out of its terms are forms.
* `SatakeTheory.CoarseFunctor.Spencer.spencerForms_d`: its differential is that of forms.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm
open SatakeTheory.CoarseFunctor.Point
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Spencer

/-- Exterior powers of finite projective modules are projective. -/
theorem projective_exteriorPower {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] (p : ℕ) : Module.Projective A (⋀[A]^p M) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  refine Module.Projective.of_split (exteriorPower.map p g) (exteriorPower.map p f) ?_
  rw [← exteriorPower.map_comp, hfg, exteriorPower.map_id]

/-- Forms on a finite module vanish in large degrees. -/
theorem exists_forall_form_eq_zero (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    [Module.Finite A L] : ∃ r : ℕ, ∀ p, r < p → ∀ {N : Type u} [AddCommGroup N] [Module A N]
      (θ : L [⋀^Fin p]→ₗ[A] N), θ = 0 := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A L
  refine ⟨r, fun p hp N _ _ θ => AlternatingMap.ext fun v => ?_⟩
  choose w hw using fun i => hf (v i)
  obtain rfl : (fun i => f (w i)) = v := funext hw
  have h : θ.compLinearMap f = 0 :=
    Module.Basis.ext_alternating (Pi.basisFun A (Fin r)) fun t ht => by
      have := Fintype.card_le_of_injective t ht
      simp only [Fintype.card_fin] at this
      omega
  exact DFunLike.congr_fun h w

variable {A L D : Type u} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Ring D] (ρ : FieldAction A L D)

section Retract

variable {E M : Type u} [AddCommGroup E] [Module A E] [AddCommGroup M] [Module A M] {n r : ℕ}
  (fE : (Fin n → A) →ₗ[A] E) (gE : E →ₗ[A] Fin n → A) (fM : (Fin r → A) →ₗ[A] M)
  (gM : M →ₗ[A] Fin r → A)

/-- A coordinate of an element of the tensor product. -/
def coordinate (K : ModuleCat.{u} D) (j : Fin n) : E ⊗[A] ρ.Connection K →ₗ[A] ρ.Connection K :=
  (TensorProduct.lid A _).toLinearMap.comp (((LinearMap.proj j).comp gE).rTensor _)

@[simp]
theorem coordinate_tmul (K : ModuleCat.{u} D) (j : Fin n) (x : E) (κ : ρ.Connection K) :
    coordinate ρ gE K j (x ⊗ₜ κ) = gE x j • κ := by
  simp [coordinate]

theorem sum_tmul_coordinate (h : fE ∘ₗ gE = .id) (K : ModuleCat.{u} D)
    (t : E ⊗[A] ρ.Connection K) :
    ∑ j, fE (Pi.single j 1) ⊗ₜ[A] coordinate ρ gE K j t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x κ =>
    have hx : ∑ j, gE x j • (Pi.single j 1 : Fin n → A) = gE x := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    simp only [coordinate_tmul, ← TensorProduct.smul_tmul, ← map_smul, ← TensorProduct.sum_tmul,
      ← map_sum, hx]
    exact congrArg (· ⊗ₜ[A] κ) (LinearMap.congr_fun h x)
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, ht]

theorem coordinate_lTensor {K K' : ModuleCat.{u} D} (g : K ⟶ K') (j : Fin n)
    (t : E ⊗[A] ρ.Connection K) :
    coordinate ρ gE K' j ((ρ.map g.hom).lTensor E t) = ρ.map g.hom (coordinate ρ gE K j t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x κ => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A linear map to the tensor product as a map out of a free module: its coordinates. -/
def toFreeHom (K : ModuleCat.{u} D) :
    (M →ₗ[A] E ⊗[A] ρ.Connection K) →+ (ModuleCat.of D (Fin r × Fin n → D) ⟶ K) :=
  AddMonoidHom.mk' (fun θ => ModuleCat.ofHom ((LinearEquiv.piRing D K _ ℕ).symm fun t =>
      ρ.toConnection.symm (coordinate ρ gE K t.2 (θ (fM (Pi.single t.1 1))))))
    fun θ θ' => ModuleCat.hom_ext <| by
      refine Eq.trans (congrArg (LinearEquiv.piRing D K _ ℕ).symm (funext fun t => ?_))
        (map_add (LinearEquiv.piRing D K _ ℕ).symm _ _)
      simp

theorem toFreeHom_single {K : ModuleCat.{u} D} (θ : M →ₗ[A] E ⊗[A] ρ.Connection K)
    (t : Fin r × Fin n) :
    ρ.toConnection ((toFreeHom ρ gE fM K θ).hom (Pi.single t 1)) =
      coordinate ρ gE K t.2 (θ (fM (Pi.single t.1 1))) :=
  congrFun ((LinearEquiv.piRing D K _ ℕ).apply_symm_apply _) t

/-- The linear map with given coordinates. -/
def ofFreeHom (K : ModuleCat.{u} D) :
    (ModuleCat.of D (Fin r × Fin n → D) ⟶ K) →+ (M →ₗ[A] E ⊗[A] ρ.Connection K) :=
  AddMonoidHom.mk' (fun f => (Fintype.linearCombination A fun s =>
      ∑ j, fE (Pi.single j 1) ⊗ₜ[A] ρ.toConnection (f.hom (Pi.single (s, j) 1))).comp gM)
    fun f g => by
      ext x
      simp [Fintype.linearCombination_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]

theorem ofFreeHom_apply {K : ModuleCat.{u} D} (f : ModuleCat.of D (Fin r × Fin n → D) ⟶ K)
    (x : M) : ofFreeHom ρ fE gM K f x =
      ∑ s, gM x s • ∑ j, fE (Pi.single j 1) ⊗ₜ[A] ρ.toConnection (f.hom (Pi.single (s, j) 1)) :=
  Fintype.linearCombination_apply A (fun s =>
    ∑ j, fE (Pi.single j 1) ⊗ₜ[A] ρ.toConnection (f.hom (Pi.single (s, j) 1))) (gM x)

theorem ofFreeHom_toFreeHom (hE : fE ∘ₗ gE = .id) (hM : fM ∘ₗ gM = .id) {K : ModuleCat.{u} D}
    (θ : M →ₗ[A] E ⊗[A] ρ.Connection K) : ofFreeHom ρ fE gM K (toFreeHom ρ gE fM K θ) = θ := by
  ext x
  have hx : ∑ s, gM x s • (Pi.single s 1 : Fin r → A) = gM x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have h (s : Fin r) : ∑ j, fE (Pi.single j 1) ⊗ₜ[A] ρ.toConnection
      ((toFreeHom ρ gE fM K θ).hom (Pi.single (s, j) 1)) = θ (fM (Pi.single s 1)) := by
    refine Eq.trans ?_ (sum_tmul_coordinate ρ fE gE hE K (θ (fM (Pi.single s 1))))
    refine Finset.sum_congr rfl fun j _ => congrArg (fE (Pi.single j 1) ⊗ₜ[A] ·) ?_
    exact toFreeHom_single ρ gE fM θ (s, j)
  simp only [ofFreeHom_apply, h, ← map_smul, ← map_sum, hx]
  exact congrArg θ (LinearMap.congr_fun hM x)

theorem ofFreeHom_comp {K K' : ModuleCat.{u} D} (f : ModuleCat.of D (Fin r × Fin n → D) ⟶ K)
    (g : K ⟶ K') :
    ofFreeHom ρ fE gM K' (f ≫ g) = ((ρ.map g.hom).lTensor E).comp (ofFreeHom ρ fE gM K f) := by
  ext x
  simp only [ofFreeHom_apply, LinearMap.comp_apply, map_sum, map_smul, LinearMap.lTensor_tmul,
    FieldAction.map_toConnection]
  rfl

theorem toFreeHom_comp {K K' : ModuleCat.{u} D} (θ : M →ₗ[A] E ⊗[A] ρ.Connection K) (g : K ⟶ K') :
    toFreeHom ρ gE fM K' (((ρ.map g.hom).lTensor E).comp θ) = toFreeHom ρ gE fM K θ ≫ g := by
  refine ModuleCat.hom_ext ((LinearEquiv.piRing D K' _ ℕ).injective (funext fun t => ?_))
  refine ρ.toConnection.injective ((toFreeHom_single ρ gE fM _ t).trans ?_)
  rw [LinearMap.comp_apply, coordinate_lTensor, ← toFreeHom_single]
  rfl

end Retract

variable (E M : Type u) [AddCommGroup E] [Module A E] [Module.Finite A E] [Module.Projective A E]
  [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]

/-- **Linear maps to the tensor product with a module over `D`** are corepresented by a finite
projective module over `D`. -/
theorem exists_homEquiv : ∃ (P : ModuleCat.{u} D) (e : ∀ K : ModuleCat.{u} D,
      (P ⟶ K) ≃+ (M →ₗ[A] E ⊗[A] ρ.Connection K)),
    Module.Finite D P ∧ Projective P ∧ ∀ {K K' : ModuleCat.{u} D} (f : P ⟶ K) (g : K ⟶ K'),
      e K' (f ≫ g) = ((ρ.map g.hom).lTensor E).comp (e K f) := by
  obtain ⟨n, fE, gE, -, -, hE⟩ := Module.Finite.exists_comp_eq_id_of_projective A E
  obtain ⟨r, fM, gM, -, -, hM⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  obtain ⟨Q, ret, e, he⟩ := exists_equiv_of_retract
    (F := fun K : ModuleCat.{u} D => M →ₗ[A] E ⊗[A] ρ.Connection K)
    (toFreeHom ρ gE fM) (ofFreeHom ρ fE gM) (fun _ => ofFreeHom_toFreeHom ρ fE gE fM gM hE hM)
    fun f g => by rw [ofFreeHom_comp, toFreeHom_comp]
  refine ⟨Q, e, ?_, ?_, fun f g => ?_⟩
  · refine Module.Finite.of_surjective ret.r.hom fun x => ⟨ret.i.hom x, ?_⟩
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ret.retract) x
  · have : Projective (ModuleCat.of D (Fin r × Fin n → D)) :=
      (IsProjective.iff_projective (R := D) _).1 inferInstance
    exact ret.projective
  · rw [he, he, ← ofFreeHom_comp, Category.assoc]

variable [Module.Finite A L] [Module.Projective A L]

/-- **Forms are corepresented** by a finite projective module over `D`. -/
theorem exists_formsEquiv (p : ℕ) : ∃ (P : ModuleCat.{u} D) (e : ∀ K : ModuleCat.{u} D,
      (P ⟶ K) ≃+ (L [⋀^Fin p]→ₗ[A] E ⊗[A] ρ.Connection K)),
    Module.Finite D P ∧ Projective P ∧ ∀ {K K' : ModuleCat.{u} D} (f : P ⟶ K) (g : K ⟶ K'),
      e K' (f ≫ g) = ((ρ.map g.hom).lTensor E).compAlternatingMap (e K f) := by
  have := projective_exteriorPower (A := A) (M := L) p
  obtain ⟨P, e, h₁, h₂, h⟩ := exists_homEquiv ρ E (⋀[A]^p L)
  refine ⟨P, fun K => (e K).trans exteriorPower.alternatingMapLinearEquiv.symm.toAddEquiv, h₁, h₂,
    fun f g => AlternatingMap.ext fun v => ?_⟩
  simp [h]

/-- The terms of the Spencer complex. -/
def spencerTerm (p : ℕ) : ModuleCat.{u} D :=
  (exists_formsEquiv ρ E p).choose

/-- The maps out of the terms of the Spencer complex are forms. -/
def spencerForms (p : ℕ) (K : ModuleCat.{u} D) :
    (spencerTerm ρ E p ⟶ K) ≃+ (L [⋀^Fin p]→ₗ[A] E ⊗[A] ρ.Connection K) :=
  (exists_formsEquiv ρ E p).choose_spec.choose K

instance (p : ℕ) : Module.Finite D (spencerTerm ρ E p) :=
  (exists_formsEquiv ρ E p).choose_spec.choose_spec.1

instance (p : ℕ) : Projective (spencerTerm ρ E p) :=
  (exists_formsEquiv ρ E p).choose_spec.choose_spec.2.1

/-- The terms of the Spencer complex vanish in large degrees. -/
theorem exists_isZero_spencerTerm : ∃ r : ℕ, ∀ p, r < p → Limits.IsZero (spencerTerm ρ E p) := by
  obtain ⟨r, hr⟩ := exists_forall_form_eq_zero A L
  exact ⟨r, fun p hp => (Limits.IsZero.iff_id_eq_zero _).2
    ((spencerForms ρ E p _).injective ((hr p hp _).trans (hr p hp _).symm))⟩

variable {E}

/-- The correspondence of maps and forms is natural. -/
theorem spencerForms_comp (p : ℕ) {K K' : ModuleCat.{u} D} (f : spencerTerm ρ E p ⟶ K)
    (g : K ⟶ K') : spencerForms ρ E p K' (f ≫ g) =
      ((ρ.map g.hom).lTensor E).compAlternatingMap (spencerForms ρ E p K f) :=
  (exists_formsEquiv ρ E p).choose_spec.choose_spec.2.2 f g

variable [LieRingModule L E] [IsFlatConnection A L E]

/-- Under the correspondence the differential of forms is natural in maps. -/
theorem spencerForms_symm_diff (p : ℕ) {K K' : ModuleCat.{u} D} (f : spencerTerm ρ E p ⟶ K)
    (g : K ⟶ K') : (spencerForms ρ E (p + 1) K').symm (diff p (spencerForms ρ E p K' (f ≫ g))) =
      (spencerForms ρ E (p + 1) K).symm (diff p (spencerForms ρ E p K f)) ≫ g := by
  rw [AddEquiv.symm_apply_eq, spencerForms_comp, spencerForms_comp, AddEquiv.apply_symm_apply]
  exact diff_compAlternatingMap (lTensor_lie E (ρ.map_lie g.hom)) p _

variable (E) in
/-- **The Spencer complex**: the chain complex of finite projective modules over `D` whose maps to
`K` are the forms on `L` with values in `E ⊗ K`. -/
def spencerComplex : ChainComplex (ModuleCat.{u} D) ℕ :=
  yonedaComplex (F := fun p K => L [⋀^Fin p]→ₗ[A] E ⊗[A] ρ.Connection K) (fun _ _ => diff _)
    (fun p _ θ => diff_diff p θ) (spencerForms ρ E) (spencerForms_symm_diff ρ)

instance (p : ℕ) : Projective ((spencerComplex ρ E).X p) :=
  inferInstanceAs (Projective (spencerTerm ρ E p))

instance (p : ℕ) : Module.Finite D ((spencerComplex ρ E).X p) :=
  inferInstanceAs (Module.Finite D (spencerTerm ρ E p))

/-- Composition with the differential of the Spencer complex is the differential of forms. -/
theorem spencerForms_d (p : ℕ) {K : ModuleCat.{u} D} (f : spencerTerm ρ E p ⟶ K) :
    spencerForms ρ E (p + 1) K ((spencerComplex ρ E).d (p + 1) p ≫ f) =
      diff p (spencerForms ρ E p K f) :=
  equiv_yonedaComplex_d
    (F := fun (p : ℕ) (K : ModuleCat.{u} D) => L [⋀^Fin p]→ₗ[A] E ⊗[A] ρ.Connection K)
    (fun _ _ => diff _) (fun p _ θ => diff_diff p θ) (spencerForms ρ E)
    (spencerForms_symm_diff ρ) p f

variable (E) in
/-- The Spencer complex is bounded. -/
theorem exists_isZero_spencerComplex :
    ∃ r : ℕ, ∀ p, r < p → Limits.IsZero ((spencerComplex ρ E).X p) :=
  exists_isZero_spencerTerm ρ E

end SatakeTheory.CoarseFunctor.Spencer

end
