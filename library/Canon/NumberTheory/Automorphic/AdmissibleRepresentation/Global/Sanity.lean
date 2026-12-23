import Canon.NumberTheory.Automorphic.AdmissibleRepresentation.Global
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

open Filter RestrictedTensorProduct

noncomputable section

namespace GlobalHeckeAlgebra.Sanity

/-- `ε = 1` at the single place. -/
abbrev ε₁ : Unit → ℂ := fun _ => 1

/-- `ε_v` is idempotent. -/
instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε₁ v)) :=
  ⟨Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- The one-place Hecke algebra `⊗_{Unit} ℂ`. -/
abbrev H₁ : Type := GlobalHeckeAlgebra (fun _ : Unit => ℂ) ε₁

/-- The tuple `(c)`. -/
def tu (c : ℂ) : Tuple ε₁ := ⟨fun _ => c, by rw [cofinite_eq_bot]; exact eventually_bot⟩

/-- The pure tensor `⊗(c)`. -/
abbrev t (c : ℂ) : H₁ := tprod ℂ ε₁ (tu c)

/-- Evaluation `⊗(c) ↦ c`. -/
def ev : H₁ →ₗ[ℂ] ℂ := lift ⟨fun x => x.1 (), fun _ _ _ μ _ _ _ hμ => by cases μ; exact hμ⟩

theorem ev_tprod (x : Tuple ε₁) : ev (tprod ℂ ε₁ x) = x.1 () := by
  simp [ev]

theorem ev_t (c : ℂ) : ev (t c) = c := ev_tprod _

/-- `c ↦ ⊗(c)` as a linear map. -/
def tl : ℂ →ₗ[ℂ] H₁ where
  toFun := t
  map_add' c d := by
    simpa using (tprod ℂ ε₁).map_relation (tu (c + d)) (tu c) (tu d) () 1 1
      (fun i hi => (hi rfl).elim) (by simp [tu])
  map_smul' r c := by
    simpa using (tprod ℂ ε₁).map_relation (tu (r * c)) (tu c) (tu c) () r 0
      (fun i hi => (hi rfl).elim) (by simp [tu])

theorem t_ev (a : H₁) : t (ev a) = a := by
  have h : tl ∘ₗ ev = LinearMap.id :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change t (ev (tprod ℂ ε₁ x)) = tprod ℂ ε₁ x
      rw [ev_tprod]
      rfl
  exact LinearMap.congr_fun h a

theorem t_mul (c d : ℂ) : t c * t d = t (c * d) := by
  simp only [mul_def, lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']
  rfl

/-- `H₁ ≃ ℂ`. -/
def E₁ : ℂ ≃ₗ[ℂ] H₁ := { tl with invFun := ev, left_inv := ev_t, right_inv := t_ev }

/-- `ev` as a character of `H₁`. -/
def χ₁ : H₁ →ₙₐ[ℂ] ℂ where
  toFun := ev
  map_smul' := map_smul ev
  map_zero' := map_zero ev
  map_add' := map_add ev
  map_mul' a b := by
    obtain ⟨c, rfl⟩ : ∃ c, a = t c := ⟨ev a, (t_ev a).symm⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = t d := ⟨ev b, (t_ev b).symm⟩
    change ev (t c * t d) = ev (t c) * ev (t d)
    rw [t_mul, ev_t, ev_t, ev_t]

/-- The scalar representation `f ↦ ev(f) • id` of `H₁` on `W`. -/
def scal (W : Type) [AddCommGroup W] [Module ℂ W] : H₁ →ₙₐ[ℂ] Module.End ℂ W :=
  (Algebra.lsmul ℂ ℂ W : ℂ →ₐ[ℂ] Module.End ℂ W).toNonUnitalAlgHom.comp χ₁

theorem scal_apply (W : Type) [AddCommGroup W] [Module ℂ W] (f : H₁) (w : W) :
    scal W f w = ev f • w := rfl

/-- Local elementary idempotents: the idempotents. -/
abbrev P₁ : ∀ _ : Unit, ℂ → Prop := fun _ => IsIdempotentElem

/-- `H_1 = H`. -/
abbrev B₁ : ∀ _ : Unit, Submodule ℂ ℂ := fun _ => ⊤

/-- `ε = 1` at the single place, local algebra `ℂ × ℂ`. -/
abbrev ε₂ : Unit → ℂ × ℂ := fun _ => 1

/-- `ε_v` is idempotent. -/
instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε₂ v)) :=
  ⟨Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- The one-place Hecke algebra `⊗_{Unit} (ℂ × ℂ)`. -/
abbrev H₂ : Type := GlobalHeckeAlgebra (fun _ : Unit => ℂ × ℂ) ε₂

/-- Every almost-everywhere condition holds at the single place. -/
theorem eventually_unit (p : Unit → Prop) : ∀ᶠ v in cofinite, p v := by
  rw [cofinite_eq_bot]; exact eventually_bot

/-- The tuple `(p)`. -/
def tu₂ (p : ℂ × ℂ) : Tuple ε₂ := ⟨fun _ => p, eventually_unit _⟩

/-- The pure tensor `⊗(p)`. -/
abbrev t₂ (p : ℂ × ℂ) : H₂ := tprod ℂ ε₂ (tu₂ p)

/-- Evaluation `⊗(p) ↦ p`. -/
def ev₂ : H₂ →ₗ[ℂ] ℂ × ℂ := lift ⟨fun x => x.1 (), fun _ _ _ μ _ _ _ hμ => by cases μ; exact hμ⟩

theorem ev₂_tprod (x : Tuple ε₂) : ev₂ (tprod ℂ ε₂ x) = x.1 () := by
  simp [ev₂]

theorem ev₂_t (p : ℂ × ℂ) : ev₂ (t₂ p) = p := ev₂_tprod _

/-- `p ↦ ⊗(p)` as a linear map. -/
def tl₂ : ℂ × ℂ →ₗ[ℂ] H₂ where
  toFun := t₂
  map_add' p q := by
    simpa using (tprod ℂ ε₂).map_relation (tu₂ (p + q)) (tu₂ p) (tu₂ q) () 1 1
      (fun i hi => (hi rfl).elim) (by simp [tu₂])
  map_smul' r p := by
    simpa using (tprod ℂ ε₂).map_relation (tu₂ (r • p)) (tu₂ p) (tu₂ p) () r 0
      (fun i hi => (hi rfl).elim) (by simp [tu₂])

theorem t₂_ev (a : H₂) : t₂ (ev₂ a) = a := by
  have h : tl₂ ∘ₗ ev₂ = LinearMap.id :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change t₂ (ev₂ (tprod ℂ ε₂ x)) = tprod ℂ ε₂ x
      rw [ev₂_tprod]
      rfl
  exact LinearMap.congr_fun h a

theorem t₂_mul (p q : ℂ × ℂ) : t₂ p * t₂ q = t₂ (p * q) := by
  simp only [mul_def, lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']
  rfl

/-- `ev₂` as an algebra map `H₂ → ℂ × ℂ`. -/
def χ₂ : H₂ →ₙₐ[ℂ] ℂ × ℂ where
  toFun := ev₂
  map_smul' := map_smul ev₂
  map_zero' := map_zero ev₂
  map_add' := map_add ev₂
  map_mul' a b := by
    obtain ⟨p, rfl⟩ : ∃ p, a = t₂ p := ⟨ev₂ a, (t₂_ev a).symm⟩
    obtain ⟨q, rfl⟩ : ∃ q, b = t₂ q := ⟨ev₂ b, (t₂_ev b).symm⟩
    change ev₂ (t₂ p * t₂ q) = ev₂ (t₂ p) * ev₂ (t₂ q)
    rw [t₂_mul, ev₂_t, ev₂_t, ev₂_t]

/-- The representation `f ↦ ψ(ev₂ f) • id` of `H₂` on `ℂ` for a character `ψ` of `ℂ × ℂ`. -/
def rep₂ (ψ : ℂ × ℂ →ₙₐ[ℂ] ℂ) : H₂ →ₙₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toNonUnitalAlgHom.comp (ψ.comp χ₂)

theorem rep₂_apply (ψ : ℂ × ℂ →ₙₐ[ℂ] ℂ) (f : H₂) (w : ℂ) : rep₂ ψ f w = ψ (ev₂ f) • w := rfl

/-- The scalar representation of the one-place Hecke algebra on `ℂ` is admissible.
Catalogue: nt-def-admissible-representation-7. -/
theorem isAdmissible_scal : IsAdmissible P₁ B₁ Set.univ (scal ℂ) where
  span_functionPart w := Submodule.subset_span ⟨t 1,
    Submodule.subset_span ⟨tu 1, fun _ => trivial, rfl⟩, w, by rw [scal_apply, ev_t, one_smul]⟩
  finiteDimensional_range _ _ := inferInstance
  continuous_arch v₀ _ x _ w φ := by
    refine Continuous.congr (f := fun f : {f : ℂ // x.1 v₀ * f * x.1 v₀ = f} => f.1 • φ w)
      (continuous_subtype_val.smul continuous_const) fun f => ?_
    cases v₀
    rw [scal_apply, map_smul, ev_tprod]
    simp

/-- The zero representation on `ℂ` is not admissible: condition (i) fails.
Catalogue: nt-def-admissible-representation-7. -/
theorem not_isAdmissible_zero : ¬ IsAdmissible P₁ B₁ Set.univ (0 : H₁ →ₙₐ[ℂ] Module.End ℂ ℂ) :=
  fun h => by
    have hle : Submodule.span ℂ {u : ℂ | ∃ f ∈ functionPart (ε := ε₁) B₁, ∃ w',
        (0 : H₁ →ₙₐ[ℂ] Module.End ℂ ℂ) f w' = u} ≤ ⊥ :=
      Submodule.span_le.2 (by rintro _ ⟨f, -, w', rfl⟩; simp)
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 (hle (h.span_functionPart 1)))

/-- The scalar representation on the infinite-dimensional `ℕ →₀ ℂ` is not admissible: the range
of the elementary idempotent `⊗ε_v` is infinite dimensional (condition (ii)).
Catalogue: nt-def-admissible-representation-7. -/
theorem not_isAdmissible_scal_finsupp : ¬ IsAdmissible P₁ B₁ Set.univ (scal (ℕ →₀ ℂ)) :=
  fun h => by
    have hfin := h.finiteDimensional_range (t 1) ⟨tu 1, fun _ => IsIdempotentElem.one, rfl⟩
    have htop : LinearMap.range (scal (ℕ →₀ ℂ) (t 1)) = ⊤ :=
      LinearMap.range_eq_top.2 fun w => ⟨w, by rw [scal_apply, ev_t, one_smul]⟩
    rw [htop] at hfin
    have : FiniteDimensional ℂ (ℕ →₀ ℂ) := Submodule.topEquiv.finiteDimensional
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
    exact not_finite ℕ

/-- With the indiscrete topology on the single place the scalar representation on `ℂ`, which
satisfies (i) and (ii) as in `isAdmissible_scal`, is not admissible: `f ↦ f • 1` is not continuous
from the indiscrete `ℂ` (condition (iii)).
Catalogue: nt-def-admissible-representation-7. -/
theorem not_isAdmissible_scal_indiscrete :
    ¬ IsAdmissible (tH := fun _ => ⊤) P₁ B₁ Set.univ (scal ℂ) := fun h => by
  have hc := IsAdmissible.continuous_arch (tH := fun _ => ⊤) h () trivial (tu 1)
    (fun _ => IsIdempotentElem.one) 1 LinearMap.id
  obtain ⟨U, hU, hpre⟩ :=
    (isOpen_induced_iff (t := ⊤)).1
      (@Continuous.isOpen_preimage _ _ (instTopologicalSpaceSubtype (t := ⊤)) _ _ hc _
        (isOpen_ne (x := 0)))
  have key : ∀ f : {f : ℂ // (tu 1).1 () * f * (tu 1).1 () = f}, f.1 ∈ U ↔ f.1 ≠ 0 := fun f => by
    rw [← Set.mem_preimage, hpre]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, LinearMap.id_apply, scal_apply, ev_tprod,
      Function.update_self, smul_eq_mul, mul_one]
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact (key ⟨1, by simp [tu]⟩).2 one_ne_zero
  · exact (key ⟨0, by simp⟩).1 trivial rfl

/-- The scalar representation of `ℂ` on `ℂ` with `e = 1` at the single place. -/
abbrev d₁ : LocalRepData (H := fun _ : Unit => ℂ) ε₁ (fun _ : Unit => ℂ) where
  rep _ := (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toNonUnitalAlgHom
  vec _ := 1
  rep_vec := by rw [cofinite_eq_bot]; exact eventually_bot
  vec_ne_zero := by rw [cofinite_eq_bot]; exact eventually_bot
  finrank_range := by rw [cofinite_eq_bot]; exact eventually_bot

/-- `(⊗π_v)(⊗2)(⊗3) = ⊗6` for the scalar representation at one place.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
theorem tensorRep_d₁ : ev (d₁.tensorRep (t 2) (t 3)) = 6 := by
  change ev (actionₗ d₁.rep d₁.rep_vec (t 2) (t 3)) = 6
  simp only [actionₗ, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux, lift_tprod,
    RestrictedMultilinearMap.coe_mk, LinearMap.coe_coe, ev_tprod]
  norm_num [tu]
  change (2 : ℂ) • (3 : ℂ) = 6
  norm_num

/-- `ε = 1` at every place of `ℕ`. -/
abbrev εN : ℕ → ℂ := fun _ => 1

/-- `ε_v` is idempotent. -/
instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εN v)) :=
  ⟨Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- Over infinitely many places the distinguished vectors cannot all vanish.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
theorem localRepData_vec_ne_zero (d : LocalRepData (H := fun _ : ℕ => ℂ) εN (fun _ : ℕ => ℂ)) :
    d.vec ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := d.vec_ne_zero.exists
  exact hv (congrFun h v)

/-- Over infinitely many places the local representations cannot all be the scalar action on
`ℂ²`: `π_v(ε_v)` must have rank one almost everywhere.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
theorem localRepData_rep_ne_scalar
    (d : LocalRepData (H := fun _ : ℕ => ℂ) εN (fun _ : ℕ => ℂ × ℂ)) :
    d.rep ≠ fun _ => (Algebra.lsmul ℂ ℂ (ℂ × ℂ) : ℂ →ₐ[ℂ] Module.End ℂ (ℂ × ℂ)).toNonUnitalAlgHom :=
  fun h => by
    obtain ⟨v, hv⟩ := d.finrank_range.exists
    have htop : LinearMap.range (d.rep v (εN v)) = ⊤ := by
      rw [h]
      exact LinearMap.range_eq_top.2 fun w => ⟨w, by change (1 : ℂ) • w = w; exact one_smul ℂ w⟩
    rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at hv
    norm_num at hv

/-- The scalar representation on `ℂ` is factorizable (as `⊗π_v` for `d₁`).
Catalogue: nt-def-factorizable-representation-2. -/
theorem isFactorizable_scal : IsFactorizable (fun _ _ _ _ _ => True) (scal ℂ) := by
  refine ⟨fun _ => ℂ, _, _, d₁, fun _ => trivial, E₁, fun f w => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, f = t c := ⟨ev f, (t_ev f).symm⟩
  change t (ev (t c) • w) = actionₗ d₁.rep d₁.rep_vec (t c) (t w)
  rw [ev_t]
  simp only [actionₗ, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux, lift_tprod,
    RestrictedMultilinearMap.coe_mk, LinearMap.coe_coe]
  rfl

/-- Nothing is factorizable into local factors none of which is locally admissible.
Catalogue: nt-def-factorizable-representation-2. -/
theorem not_isFactorizable_false (π : H₁ →ₙₐ[ℂ] Module.End ℂ ℂ) :
    ¬ IsFactorizable (fun _ _ _ _ _ => False) π := by
  rintro ⟨X, _, _, d, hA, -⟩
  exact hA ()

/-- The zero representation on `ℂ` is not a tensor product of local scalar representations.
Catalogue: nt-def-factorizable-representation-2. -/
theorem not_isFactorizable_zero : ¬ IsFactorizable
    (fun _ Y _ _ ρ => ∀ (a : ℂ) (y : Y), ρ a y = a • y) (0 : H₁ →ₙₐ[ℂ] Module.End ℂ ℂ) := by
  rintro ⟨X, _, _, d, hA, T, hT⟩
  have hA' : ∀ v (a : ℂ) (y : X v), d.rep v a y = a • y := hA
  have key : d.tensorRep (t 1) = LinearMap.id :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change actionₗ d.rep d.rep_vec (t 1) (tprod ℂ d.vec x) = tprod ℂ d.vec x
      simp only [actionₗ, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
        lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.coe_coe, hA', tu, one_smul]
  have h := hT (t 1) 1
  rw [key, NonUnitalAlgHom.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.id_apply] at h
  exact one_ne_zero (T.map_eq_zero_iff.1 h.symm)

/-- Complex conjugation `f* = conj f` on `ℂ`, conjugate-linear. -/
def conj₁ (_ : Unit) : ℂ →ₗ⋆[ℂ] ℂ := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap

theorem conj₁_apply (v : Unit) (a : ℂ) : conj₁ v a = star a := rfl

/-- The scalar representation on `ℂ` is unitary for `f* = conj f`.
Catalogue: nt-def-unitary-representation-3. -/
theorem isUnitary_scal :
    IsUnitary (H := fun _ : Unit => ℂ) (ε := ε₁) conj₁ (Eventually.of_forall fun _ => star_one ℂ)
      (fun _ a b => star_mul a b) (fun _ a => star_star a) (scal ℂ) := by
  refine ⟨InnerProductSpace.toCore, fun x w₁ w₂ => ?_⟩
  change inner ℂ (scal ℂ _ w₁) w₂ = inner ℂ w₁ (scal ℂ _ w₂)
  simp only [scal_apply, ev_tprod, conj₁_apply, RCLike.inner_apply, smul_eq_mul, map_mul,
    Complex.star_def]
  ring

/-- The conjugate-linear anti-multiplicative involution `(a, b)* = (conj b, conj a)` of `ℂ × ℂ`. -/
def swapStar (_ : Unit) : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ where
  toFun p := (star p.2, star p.1)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, star_add, Prod.mk_add_mk]
  map_smul' r p := by ext <;> simp

theorem swapStar_apply (v : Unit) (p : ℂ × ℂ) : swapStar v p = (star p.2, star p.1) := rfl

/-- For the conjugate-linear anti-multiplicative involution `(a, b)* = (conj b, conj a)` the
representation of `H₂` through `fst` is not unitary: `(π(1, 0)w, w) = (w, π(0, 1)w) = 0`.
Catalogue: nt-def-unitary-representation-3. -/
theorem not_isUnitary_swapStar :
    ¬ IsUnitary (H := fun _ : Unit => ℂ × ℂ) (ε := ε₂) swapStar (eventually_unit _)
      (fun _ a b => by ext <;> simp [swapStar_apply, mul_comm])
      (fun _ a => by simp [swapStar_apply]) (rep₂ (NonUnitalAlgHom.fst ℂ ℂ ℂ)) := by
  rintro ⟨c, hc⟩
  have h := hc (tu₂ (1, 0)) 1 1
  rw [rep₂_apply, rep₂_apply, ev₂_tprod, ev₂_tprod] at h
  change @inner ℂ ℂ c.toInner ((1 : ℂ) • 1) 1 = @inner ℂ ℂ c.toInner 1 (star (0 : ℂ) • 1) at h
  have h0 : @inner ℂ ℂ c.toInner 1 ((0 : ℂ) • 1) = 0 := by
    rw [← c.conj_inner_symm, c.smul_left, map_zero, zero_mul, map_zero]
  rw [one_smul, star_zero, h0] at h
  exact one_ne_zero (c.definite 1 h)

/-- `f̌ = f` on the commutative `ℂ`. -/
abbrev c₁ : ∀ _ : Unit, ℂ →ₗ[ℂ] ℂ := fun _ => LinearMap.id

theorem c₁_mul : ∀ (v : Unit) (a b : ℂ), c₁ v (a * b) = c₁ v b * c₁ v a :=
  fun _ a b => mul_comm a b

theorem c₁_inv : ∀ (v : Unit) (a : ℂ), c₁ v (c₁ v a) = a := fun _ _ => rfl

/-- `π̃(⊗2)λ = λ ∘ π(⊗2)` for the scalar representation: `(π̃(⊗2) id)(1) = 2`.
Catalogue: nt-def-contragredient-representation-2. -/
theorem contragredientDual_scal :
    contragredientDual c₁ (Eventually.of_forall fun _ => rfl) c₁_mul c₁_inv (scal ℂ) (t 2)
      LinearMap.id 1 = 2 := by
  change (scal ℂ (RestrictedTensorProduct.map c₁ _ (t 2))) 1 = 2
  simp only [RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk, scal_apply,
    ev_tprod]
  simp [tu]

/-- The contragredient of the zero representation on `ℂ` lives on `H·ℂ* = 0`, not on `ℂ*`.
Catalogue: nt-def-contragredient-representation-2. -/
theorem contragredientSpace_zero :
    contragredientSpace c₁ (Eventually.of_forall fun _ => rfl) c₁_mul c₁_inv
      (0 : H₁ →ₙₐ[ℂ] Module.End ℂ ℂ) = ⊥ :=
  eq_bot_iff.2 <| Submodule.span_le.2 <| by
    rintro _ ⟨f, l, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    ext
    simp [contragredientDual, LinearMap.dualMap_apply]

/-- `f̌` the swap `(a, b) ↦ (b, a)` of `ℂ × ℂ`, linear and anti-multiplicative. -/
def swap₂ (_ : Unit) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap

theorem swap₂_apply (v : Unit) (p : ℂ × ℂ) : swap₂ v p = (p.2, p.1) := rfl

theorem swap₂_mul : ∀ (v : Unit) (a b : ℂ × ℂ), swap₂ v (a * b) = swap₂ v b * swap₂ v a :=
  fun _ a b => by simp only [swap₂_apply, Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk, mul_comm]

theorem swap₂_inv : ∀ (v : Unit) (a : ℂ × ℂ), swap₂ v (swap₂ v a) = a := fun _ _ => rfl

/-- With the swap of `ℂ × ℂ` as `f ↦ f̌` and `π` through `fst`, `π̃(⊗(a, b))λ = b • λ`, not
`a • λ`: the dual action goes through `f̌`.
Catalogue: nt-def-contragredient-representation-2. -/
theorem contragredientDual_swap (a b : ℂ) (l : Module.Dual ℂ ℂ) :
    contragredientDual swap₂ (eventually_unit _) swap₂_mul swap₂_inv
      (rep₂ (NonUnitalAlgHom.fst ℂ ℂ ℂ)) (t₂ (a, b)) l = b • l := by
  refine LinearMap.ext_ring ?_
  change l (rep₂ _ (RestrictedTensorProduct.map swap₂ _ (t₂ (a, b))) 1) = b • l 1
  simp only [RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk, rep₂_apply,
    ev₂_tprod, map_smul]
  rfl

/-- Twisting by the zero local map kills the representation: `(τ ⊗ π)(f) = π(⊗τ_v f_v)`.
Catalogue: nt-def-contragredient-representation-2. -/
theorem twist_zero :
    twist (fun _ => (0 : ℂ →ₙₐ[ℂ] ℂ)) (by rw [cofinite_eq_bot]; exact eventually_bot) (scal ℂ)
      (t 1) 1 = 0 := by
  change scal ℂ (RestrictedTensorProduct.map _ _ (t 1)) 1 = 0
  simp only [RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk, scal_apply,
    ev_tprod]
  simp

attribute [local instance] LieRing.ofAssociativeRing

/-- `U(ℂ)` acts on `H₁` through its augmentation. -/
instance : Module (UniversalEnvelopingAlgebra ℂ ℂ) H₁ :=
  Module.compHom H₁ (UniversalEnvelopingAlgebra.lift ℂ (0 : ℂ →ₗ⁅ℂ⁆ ℂ)).toRingHom

instance : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ ℂ) H₁ where
  smul_assoc r X f := by
    change UniversalEnvelopingAlgebra.lift ℂ (0 : ℂ →ₗ⁅ℂ⁆ ℂ) (r • X) • f =
      r • (UniversalEnvelopingAlgebra.lift ℂ (0 : ℂ →ₗ⁅ℂ⁆ ℂ) X • f)
    rw [map_smul, smul_eq_mul, mul_smul]

instance : IsScalarTower (UniversalEnvelopingAlgebra ℂ ℂ) H₁ H₁ where
  smul_assoc X f g := smul_mul_assoc (UniversalEnvelopingAlgebra.lift ℂ (0 : ℂ →ₗ⁅ℂ⁆ ℂ) X) f g

/-- The scalar representation of `ℂˣ` on `ℂ`. -/
def unitsRep : Representation ℂ ℂˣ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toMonoidHom.comp (Units.coeHom ℂ)

/-- For `ℂˣ` acting on `H₁` by scalars, the attached representations of the scalar representation
on `ℂ` exist: `ℂˣ` acts by scalars.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
theorem attached_scal :
    Nonempty (AttachedRepresentations ℂˣ ℂˣ ∅ (fun _ : Unit => ℂ) (scal ℂ)) :=
  ⟨{ finiteRep := unitsRep
     finiteRep_comp := fun u f => LinearMap.ext fun w => by
       simp [unitsRep, scal_apply, Units.smul_def]
     envelopingRep := fun _ hv => absurd hv (Set.notMem_empty _)
     envelopingRep_comp := fun _ hv => absurd hv (Set.notMem_empty _)
     centerRep := unitsRep
     centerRep_comp := fun u f => LinearMap.ext fun w => by
       simp [unitsRep, scal_apply, Units.smul_def] }⟩

/-- The centre cannot act trivially when `Z_A` acts on `H` by non-trivial scalars.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
theorem attached_centerRep_ne_one
    (a : AttachedRepresentations ℂˣ ℂˣ ∅ (fun _ : Unit => ℂ) (scal ℂ)) : a.centerRep ≠ 1 :=
  fun h => by
    have := LinearMap.congr_fun (a.centerRep_comp (Units.mk0 2 two_ne_zero) (t 1)) 1
    rw [h] at this
    simp [scal_apply, Units.smul_def, ev_t] at this

/-- The sign character `g ↦ (-1)^g` of `ℤ/2`. -/
def sgn : Multiplicative (ZMod 2) →* ℂ where
  toFun g := (-1) ^ (Multiplicative.toAdd g).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem sgn_ofAdd_one : sgn (Multiplicative.ofAdd 1) = -1 := by
  change (-1 : ℂ) ^ (1 : ZMod 2).val = -1
  rw [ZMod.val_one, pow_one]

/-- Translation by `g ∈ ℤ/2` on `ℂ × ℂ = ℂ[ℤ/2]` in the Fourier basis: `(a, b) ↦ (a, sgn(g) b)`. -/
def trans₂ (g : Multiplicative (ZMod 2)) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (sgn g • LinearMap.id)

theorem trans₂_apply (g : Multiplicative (ZMod 2)) (p : ℂ × ℂ) :
    trans₂ g p = (p.1, sgn g * p.2) := rfl

/-- The sign representation of `ℤ/2` on `ℂ`. -/
def sgnRep : Representation ℂ (Multiplicative (ZMod 2)) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toMonoidHom.comp sgn

/-- `ε_v = (1, 0)`, the averaging idempotent of `ℤ/2` in the Fourier basis. -/
abbrev εB : Bool → ℂ × ℂ := fun _ => (1, 0)

/-- `ε_v` is idempotent. -/
instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εB v)) :=
  ⟨Eventually.of_forall fun _ => by
    change ((1 : ℂ) * 1, (0 : ℂ) * 0) = ((1 : ℂ), (0 : ℂ))
    simp⟩

/-- The two-place Hecke algebra `⊗_{Bool} (ℂ × ℂ)`. -/
abbrev HB : Type := GlobalHeckeAlgebra (fun _ : Bool => ℂ × ℂ) εB

/-- Every almost-everywhere condition holds over the two places. -/
theorem eventually_bool (p : Bool → Prop) : ∀ᶠ v in cofinite, p v := by
  rw [cofinite_eq_bot]; exact eventually_bot

/-- Linear maps out of `HB` agree if they agree on pure tensors. -/
theorem ext_B {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : HB →ₗ[ℂ] M}
    (h : ∀ x, f (tprod ℂ εB x) = g (tprod ℂ εB x)) : f = g :=
  Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x)

theorem tprod_congr_B {x y : Tuple εB} (h : ∀ v, x.1 v = y.1 v) :
    tprod ℂ εB x = tprod ℂ εB y :=
  congrArg _ (Subtype.ext (funext h))

/-- The operator `T` on the factor at the place `v₀` and the identity at the other place:
`RestrictedTensorProduct.map` of `T` at `v₀`, `id` elsewhere. -/
def atPlace (v₀ : Bool) (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) : HB →ₗ[ℂ] HB :=
  RestrictedTensorProduct.map (fun v => if v = v₀ then T else LinearMap.id) (eventually_bool _)

theorem atPlace_tprod (v₀ : Bool) (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (x : Tuple εB) :
    atPlace v₀ T (tprod ℂ εB x) = tprod ℂ εB
      ⟨fun v => (if v = v₀ then T else LinearMap.id) (x.1 v), eventually_bool _⟩ := by
  simp only [atPlace, RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk]

theorem atPlace_id (v₀ : Bool) : atPlace v₀ LinearMap.id = LinearMap.id :=
  ext_B fun x => by
    rw [atPlace_tprod]
    exact tprod_congr_B fun v => by dsimp only; split_ifs <;> rfl

theorem atPlace_comp (v₀ : Bool) (S T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) :
    atPlace v₀ (S ∘ₗ T) = atPlace v₀ S ∘ₗ atPlace v₀ T :=
  ext_B fun x => by
    rw [LinearMap.comp_apply, atPlace_tprod, atPlace_tprod, atPlace_tprod]
    exact tprod_congr_B fun v => by dsimp only; split_ifs <;> rfl

/-- A scalar on one factor is the scalar on `HB`. -/
theorem atPlace_smul_id (v₀ : Bool) (c : ℂ) :
    atPlace v₀ (c • LinearMap.id) = c • LinearMap.id :=
  ext_B fun x => by
    rw [atPlace_tprod, LinearMap.smul_apply, LinearMap.id_apply]
    simpa using (tprod ℂ εB).map_relation _ x x v₀ c 0
      (fun i hi => by simp [hi]) (by simp)

/-- The product of pure tensors. -/
theorem tprod_mul_B (x y : Tuple εB) : tprod ℂ εB x * tprod ℂ εB y = tprod ℂ εB
    ⟨fun v => x.1 v * y.1 v, eventually_bool _⟩ := by
  simp only [mul_def, lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']

/-- An operator at one place commuting with right multiplication there commutes with right
multiplication on `HB`. -/
theorem atPlace_mul (v₀ : Bool) (T : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (hT : ∀ p q, T (p * q) = T p * q)
    (a b : HB) : atPlace v₀ T (a * b) = atPlace v₀ T a * b := by
  have h : (lmul ℂ εB).compr₂ (atPlace v₀ T) = lmul ℂ εB ∘ₗ atPlace v₀ T :=
    ext_B fun x => ext_B fun y => by
      change atPlace v₀ T (tprod ℂ εB x * tprod ℂ εB y) =
        atPlace v₀ T (tprod ℂ εB x) * tprod ℂ εB y
      rw [tprod_mul_B, atPlace_tprod, atPlace_tprod, tprod_mul_B]
      exact tprod_congr_B fun v => by dsimp only; split_ifs <;> simp [hT]
  exact LinearMap.congr_fun₂ h a b

/-- The character `⊗x_v ↦ (x_true).1 (x_false).2` as a linear map. -/
def chiBₗ : HB →ₗ[ℂ] ℂ := lift ⟨fun x => (x.1 true).1 * (x.1 false).2,
  fun x y z μ a b h hμ => by
    cases μ
    · obtain ⟨h1, h2⟩ := h true (by decide)
      simp only [hμ, ← h1, ← h2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
    · obtain ⟨h1, h2⟩ := h false (by decide)
      simp only [hμ, ← h1, ← h2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring⟩

theorem chiBₗ_tprod (x : Tuple εB) : chiBₗ (tprod ℂ εB x) = (x.1 true).1 * (x.1 false).2 :=
  lift_tprod _ _

/-- The character `⊗x_v ↦ (x_true).1 (x_false).2` of `HB`. -/
def chiB : HB →ₙₐ[ℂ] ℂ where
  toFun := chiBₗ
  map_smul' := map_smul chiBₗ
  map_zero' := map_zero chiBₗ
  map_add' := map_add chiBₗ
  map_mul' a b := by
    have h : (lmul ℂ εB).compr₂ chiBₗ = (LinearMap.mul ℂ ℂ).compl₁₂ chiBₗ chiBₗ :=
      ext_B fun x => ext_B fun y => by
        change chiBₗ (tprod ℂ εB x * tprod ℂ εB y) =
          chiBₗ (tprod ℂ εB x) * chiBₗ (tprod ℂ εB y)
        rw [tprod_mul_B, chiBₗ_tprod, chiBₗ_tprod, chiBₗ_tprod, Prod.fst_mul, Prod.snd_mul]
        ring
    exact LinearMap.congr_fun₂ h a b

/-- The one-dimensional representation `f ↦ χ(f) • id` of `HB` on `ℂ`, `χ` trivial at the
archimedean place and the sign character at the other. -/
def πB : HB →ₙₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toNonUnitalAlgHom.comp chiB

theorem πB_apply (f : HB) (w : ℂ) : πB f w = chiBₗ f * w := rfl

/-- `ℤ/2` acts on `HB` by translation at the non-archimedean place only. -/
instance : DistribMulAction (Multiplicative (ZMod 2)) HB where
  smul g f := atPlace false (trans₂ g) f
  one_smul f := by
    change atPlace false (trans₂ 1) f = f
    have h1 : trans₂ 1 = LinearMap.id := LinearMap.ext fun p => by
      rw [trans₂_apply, map_one, one_mul]; rfl
    rw [h1, atPlace_id, LinearMap.id_apply]
  mul_smul g h f := by
    change atPlace false (trans₂ (g * h)) f = atPlace false (trans₂ g) (atPlace false (trans₂ h) f)
    have hgh : trans₂ (g * h) = trans₂ g ∘ₗ trans₂ h := LinearMap.ext fun p => by
      rw [LinearMap.comp_apply, trans₂_apply, trans₂_apply, trans₂_apply, map_mul, mul_assoc]
    rw [hgh, atPlace_comp, LinearMap.comp_apply]
  smul_zero g := map_zero (atPlace false (trans₂ g))
  smul_add g := map_add (atPlace false (trans₂ g))

theorem smul_def_B (g : Multiplicative (ZMod 2)) (f : HB) : g • f = atPlace false (trans₂ g) f :=
  rfl

/-- Translation is `ℂ`-linear. -/
instance : SMulCommClass (Multiplicative (ZMod 2)) ℂ HB where
  smul_comm g r f := map_smul (atPlace false (trans₂ g)) r f

/-- Translation commutes with right multiplication. -/
instance : IsScalarTower (Multiplicative (ZMod 2)) HB HB where
  smul_assoc g f h := by
    change atPlace false (trans₂ g) f * h = atPlace false (trans₂ g) (f * h)
    refine (atPlace_mul false (trans₂ g) (fun p q => ?_) f h).symm
    rw [trans₂_apply, trans₂_apply, Prod.fst_mul, Prod.snd_mul]
    exact Prod.ext rfl (mul_assoc _ _ _).symm

/-- `U(ℂ)` acts on `HB` at the archimedean place `true` only, through `X ↦ X` on that factor:
`X ↦ atPlace true (X • id)`. -/
def envB : UniversalEnvelopingAlgebra ℂ ℂ →+* Module.End ℂ HB where
  toFun X := atPlace true (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : ℂ →ₗ⁅ℂ⁆ ℂ) X •
    LinearMap.id)
  map_one' := by rw [map_one, one_smul, atPlace_id]; rfl
  map_mul' X Y := by
    rw [atPlace_smul_id, atPlace_smul_id, atPlace_smul_id, map_mul, mul_smul]
    rfl
  map_zero' := by
    show atPlace true (_ • LinearMap.id) = 0
    rw [atPlace_smul_id, map_zero, zero_smul]
  map_add' X Y := by rw [atPlace_smul_id, atPlace_smul_id, atPlace_smul_id, map_add, add_smul]

theorem envB_apply (X : UniversalEnvelopingAlgebra ℂ ℂ) (f : HB) :
    envB X f = UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : ℂ →ₗ⁅ℂ⁆ ℂ) X • f := by
  change atPlace true _ f = _
  rw [atPlace_smul_id]
  rfl

/-- `U(𝔤_v)`, `𝔤_v = ℂ`, acts on `HB` through `envB`. -/
instance : Module (UniversalEnvelopingAlgebra ℂ ℂ) HB := Module.compHom HB envB

theorem uSmul_def_B (X : UniversalEnvelopingAlgebra ℂ ℂ) (f : HB) : X • f = envB X f := rfl

instance : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ ℂ) HB where
  smul_assoc r X f := by
    rw [uSmul_def_B, uSmul_def_B, envB_apply, envB_apply, map_smul, smul_eq_mul, mul_smul]

instance : IsScalarTower (UniversalEnvelopingAlgebra ℂ ℂ) HB HB where
  smul_assoc X f g := by
    simp only [smul_eq_mul, uSmul_def_B, envB_apply]
    exact smul_mul_assoc _ f g

theorem πB_translate (g : Multiplicative (ZMod 2)) (f : HB) (w : ℂ) :
    πB (g • f) w = sgn g • πB f w := by
  have h : chiBₗ ∘ₗ atPlace false (trans₂ g) = sgn g • chiBₗ := ext_B fun x => by
    rw [LinearMap.comp_apply, atPlace_tprod, chiBₗ_tprod, LinearMap.smul_apply, chiBₗ_tprod]
    simp only [Bool.true_eq_false, if_false, if_true, LinearMap.id_apply, trans₂_apply,
      smul_eq_mul]
    ring
  rw [πB_apply, πB_apply, smul_def_B, ← LinearMap.comp_apply, h, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_assoc]

theorem πB_enveloping (X : UniversalEnvelopingAlgebra ℂ ℂ) (f : HB) (w : ℂ) :
    πB (X • f) w = UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : ℂ →ₗ⁅ℂ⁆ ℂ) X • πB f w := by
  rw [uSmul_def_B, envB_apply, πB_apply, πB_apply, map_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- The tuple `((1, 0), (0, 1))`: `(1, 0)` at `true`, `(0, 1)` at `false`. -/
def xB : Tuple εB := ⟨fun v => if v then (1, 0) else (0, 1), eventually_bool _⟩

theorem πB_xB (w : ℂ) : πB (tprod ℂ εB xB) w = w := by
  rw [πB_apply, chiBₗ_tprod]
  simp [xB]

/-- Model over the two places `Bool` (`true` archimedean): `ℤ/2` (as `Ĝ_{S_a}` and as `Z_A`)
translating the factor `ℂ[ℤ/2]` at the non-archimedean place `false`, `(a, b) ↦ (a, -b)` for the
generator, and the identity at `true`; `U(ℂ)` acting through `X ↦ X` at the archimedean place
`true` only; `π` the character trivial at `true` and the sign character at `false`. The attached
representations are the sign representation of `ℤ/2` and `X ↦ X • id`.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
def attachedT : AttachedRepresentations (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
    {true} (fun _ : Bool => ℂ) πB where
  finiteRep := sgnRep
  finiteRep_comp g f := LinearMap.ext fun w => (πB_translate g f w).symm
  envelopingRep _ _ := (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).comp
    (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : ℂ →ₗ⁅ℂ⁆ ℂ))
  envelopingRep_comp _ _ X f := LinearMap.ext fun w => (πB_enveloping X f w).symm
  centerRep := sgnRep
  centerRep_comp g f := LinearMap.ext fun w => (πB_translate g f w).symm

/-- In the two-place model, with `ℤ/2` translating the non-archimedean factor and `π` the sign
character there, the law `ρ(g)π(f) = π(g • f)` forces `ρ(g) = -1` for the generator `g`.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
theorem attachedT_finiteRep (a : AttachedRepresentations (Multiplicative (ZMod 2))
    (Multiplicative (ZMod 2)) {true} (fun _ : Bool => ℂ) πB) :
    a.finiteRep (Multiplicative.ofAdd 1) = -1 := by
  refine LinearMap.ext_ring ?_
  have h := LinearMap.congr_fun (a.finiteRep_comp (Multiplicative.ofAdd 1) (tprod ℂ εB xB)) 1
  rw [LinearMap.comp_apply, πB_translate, sgn_ofAdd_one, πB_xB] at h
  simpa using h

/-- At the archimedean place `true` of the two-place model the law `ρ_v(X)π(f) = π(X • f)`
forces `ρ_v(ι x) = x • id` when `U(ℂ)` acts on that factor through `X ↦ X`.
Catalogue: nt-con-representations-of-sa-the-archimedean-universal-enveloping-a. -/
theorem attachedT_envelopingRep (a : AttachedRepresentations (Multiplicative (ZMod 2))
    (Multiplicative (ZMod 2)) {true} (fun _ : Bool => ℂ) πB) (x : ℂ) :
    a.envelopingRep true (Set.mem_singleton true) (UniversalEnvelopingAlgebra.ι ℂ x) 1 = x := by
  have h := LinearMap.congr_fun
    (a.envelopingRep_comp true (Set.mem_singleton true) (UniversalEnvelopingAlgebra.ι ℂ x)
      (tprod ℂ εB xB)) 1
  rw [LinearMap.comp_apply, πB_enveloping, UniversalEnvelopingAlgebra.lift_ι_apply,
    πB_xB] at h
  simpa using h

end GlobalHeckeAlgebra.Sanity

end
