import Canon.RingTheory.GradedCompletion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Lemmas on graded completions

Components of sums, products and scalars in `GradedCompletion 𝒜`, the identification of the
completion with the product of the graded pieces, the filtration by `degreeGE`, and the map of
completions induced by an algebra map that respects the graded pieces.
-/

open PowerSeries

namespace GradedCompletion

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

theorem mem_iff {f : PowerSeries A} : f ∈ GradedCompletion 𝒜 ↔ ∀ d, coeff d f ∈ 𝒜 d :=
  Iff.rfl

@[simp]
theorem component_apply (d : ℕ) (x : GradedCompletion 𝒜) :
    component 𝒜 d x = coeff d (x : PowerSeries A) :=
  rfl

/-- The term of degree `d` lies in the graded piece of degree `d`. -/
theorem component_mem (d : ℕ) (x : GradedCompletion 𝒜) : component 𝒜 d x ∈ 𝒜 d :=
  x.2 d

/-- Two elements of the completion with the same terms in every degree are equal. -/
@[ext]
theorem ext {x y : GradedCompletion 𝒜} (h : ∀ d, component 𝒜 d x = component 𝒜 d y) : x = y :=
  Subtype.ext (PowerSeries.ext h)

/-- The term of degree `d` of a product collects the products of terms of degrees `i` and `j`
with `i + j = d`. -/
theorem component_mul (d : ℕ) (x y : GradedCompletion 𝒜) :
    component 𝒜 d (x * y) =
      ∑ p ∈ Finset.antidiagonal d, component 𝒜 p.1 x * component 𝒜 p.2 y :=
  coeff_mul d _ _

theorem component_one (d : ℕ) :
    component 𝒜 d (1 : GradedCompletion 𝒜) = if d = 0 then 1 else 0 :=
  coeff_one d

@[simp]
theorem component_zero_one : component 𝒜 0 (1 : GradedCompletion 𝒜) = 1 := by
  rw [component_one, if_pos rfl]

theorem component_algebraMap (d : ℕ) (r : R) :
    component 𝒜 d (algebraMap R (GradedCompletion 𝒜) r) =
      if d = 0 then algebraMap R A r else 0 := by
  rw [component_apply, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply, coeff_C]

/-- The constant term, as a ring homomorphism. -/
theorem component_zero_mul (x y : GradedCompletion 𝒜) :
    component 𝒜 0 (x * y) = component 𝒜 0 x * component 𝒜 0 y := by
  simp

variable (𝒜) in
/-- The element of the completion with prescribed terms. -/
noncomputable def mk (f : ∀ d, 𝒜 d) : GradedCompletion 𝒜 :=
  ⟨PowerSeries.mk fun d => (f d : A), fun d => by rw [coeff_mk]; exact (f d).2⟩

@[simp]
theorem component_mk (f : ∀ d, 𝒜 d) (d : ℕ) : component 𝒜 d (mk 𝒜 f) = f d :=
  coeff_mk d fun d => (f d : A)

variable (𝒜) in
/-- The graded completion is the product of the graded pieces: an element is the family of
its terms. -/
noncomputable def equivPi : GradedCompletion 𝒜 ≃ₗ[R] ∀ d, 𝒜 d where
  toFun x d := ⟨component 𝒜 d x, component_mem d x⟩
  invFun := mk 𝒜
  map_add' x y := by ext d; simp
  map_smul' r x := by ext d; simp
  left_inv x := by
    ext d
    rw [component_mk]
  right_inv f := by
    ext d
    exact component_mk f d

@[simp]
theorem equivPi_apply_coe (x : GradedCompletion 𝒜) (d : ℕ) :
    (equivPi 𝒜 x d : A) = component 𝒜 d x :=
  rfl

theorem mem_degreeGE {n : ℕ} {x : GradedCompletion 𝒜} :
    x ∈ degreeGE 𝒜 n ↔ ∀ d < n, component 𝒜 d x = 0 := by
  simp [degreeGE]

variable (𝒜) in
@[simp]
theorem degreeGE_zero : degreeGE 𝒜 0 = ⊤ := by
  ext x
  simp [mem_degreeGE]

variable (𝒜) in
theorem degreeGE_antitone : Antitone (degreeGE 𝒜) := fun _ _ hmn _ hx =>
  mem_degreeGE.mpr fun d hd => mem_degreeGE.mp hx d (lt_of_lt_of_le hd hmn)

/-- A product of an element with terms in degrees `≥ m` and one with terms in degrees `≥ n`
has terms in degrees `≥ m + n`. -/
theorem mul_mem_degreeGE {m n : ℕ} {x y : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 m)
    (hy : y ∈ degreeGE 𝒜 n) : x * y ∈ degreeGE 𝒜 (m + n) := by
  rw [mem_degreeGE] at hx hy ⊢
  intro d hd
  rw [component_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h : p.1 < m
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

/-- The elements with vanishing terms in all degrees are zero. -/
theorem iInf_degreeGE : ⨅ n, degreeGE 𝒜 n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_iInf] at hx
  rw [Submodule.mem_bot]
  ext d
  simpa using mem_degreeGE.mp (hx (d + 1)) d (Nat.lt_succ_self d)

section map

variable {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

@[simp]
theorem component_mapL (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (d : ℕ)
    (x : GradedCompletion 𝒜) : component ℬ d (mapL f hf x) = f (component 𝒜 d x) :=
  coeff_mk d fun d => f (coeff d (x : PowerSeries A))

@[simp]
theorem component_map (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (d : ℕ)
    (x : GradedCompletion 𝒜) : component ℬ d (map φ hφ x) = φ (component 𝒜 d x) := by
  change coeff d (mapAlgHom φ (x : PowerSeries A)) = φ (coeff d (x : PowerSeries A))
  rw [mapAlgHom_apply]
  exact coeff_map _ d _

/-- The algebra map and the linear map induced on completions agree. -/
theorem map_eq_mapL (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (x : GradedCompletion 𝒜) :
    map φ hφ x = mapL φ.toLinearMap (fun d a ha => hφ d a ha) x := by
  ext d
  rw [component_map]
  exact (component_mapL φ.toLinearMap (fun d a ha => hφ d a ha) d x).symm

end map

section homogeneous

variable (𝒜) in
/-- A homogeneous element of degree `d`, as an element of the completion. -/
noncomputable def ofHomogeneous (d : ℕ) : 𝒜 d →ₗ[R] GradedCompletion 𝒜 where
  toFun a := ⟨monomial d (a : A), fun e => by
    rw [coeff_monomial]
    split_ifs with h
    · exact h ▸ a.2
    · exact Submodule.zero_mem _⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' r a := Subtype.ext <| PowerSeries.ext fun e => by
    simp only [Submodule.coe_smul, coeff_monomial, RingHom.id_apply, Subalgebra.coe_smul,
      PowerSeries.coeff_smul]
    split_ifs <;> simp

theorem component_ofHomogeneous (d e : ℕ) (a : 𝒜 d) :
    component 𝒜 e (ofHomogeneous 𝒜 d a) = if e = d then (a : A) else 0 :=
  coeff_monomial e d _

@[simp]
theorem component_ofHomogeneous_self (d : ℕ) (a : 𝒜 d) :
    component 𝒜 d (ofHomogeneous 𝒜 d a) = a := by
  rw [component_ofHomogeneous, if_pos rfl]

theorem ofHomogeneous_mem_degreeGE (d : ℕ) (a : 𝒜 d) : ofHomogeneous 𝒜 d a ∈ degreeGE 𝒜 d :=
  mem_degreeGE.mpr fun e he => by rw [component_ofHomogeneous, if_neg he.ne]

end homogeneous

end GradedCompletion

namespace GradedCompletion

open PowerSeries

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- An element of the graded completion whose term of degree zero is `1` is invertible. -/
theorem isUnit_of_component_zero_eq_one (x : GradedCompletion 𝒜) (hx : component 𝒜 0 x = 1) :
    IsUnit x := by
  have h0 : constantCoeff (x : PowerSeries A) = ((1 : Aˣ) : A) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← component_apply, hx, Units.val_one]
  have hmem : invOfUnit (x : PowerSeries A) 1 ∈ GradedCompletion 𝒜 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rw [coeff_invOfUnit]
      split_ifs with hd
      · subst hd
        simpa using (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0)
      · simp only [inv_one, Units.val_one, neg_mul, one_mul]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun p hp => ?_)
        split_ifs with hlt
        · have h := SetLike.mul_mem_graded (x.2 p.1) (ih p.2 hlt)
          rwa [Finset.mem_antidiagonal.mp hp] at h
        · exact Submodule.zero_mem _
  refine ⟨⟨x, ⟨_, hmem⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_invOfUnit _ _ h0)
  · exact Subtype.ext (invOfUnit_mul _ _ h0)

end Ring

end GradedCompletion
