import Canon.NumberTheory.PAdicHodge.Admissible.Unipotent
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic

open CategoryTheory TensorProduct

noncomputable section

namespace AdmissibleUnipotentSanity

/-- The character `n ↦ aⁿ` of `Multiplicative ℤ` on `ℚ`. -/
def charRep (a : ℚˣ) : Representation ℚ (Multiplicative ℤ) ℚ :=
  (Units.coeHom (Module.End ℚ ℚ)).comp
    ((Units.map (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom).comp (zpowersHom ℚˣ a))

theorem charRep_sub_one (a : ℚˣ) (g : Multiplicative ℤ) :
    charRep a g - 1 = algebraMap ℚ (Module.End ℚ ℚ) ((a : ℚ) ^ Multiplicative.toAdd g - 1) := by
  rw [map_sub, map_one]
  congr 1
  simp only [charRep, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply]
  rw [Units.coe_map, Units.val_zpow_eq_zpow_val]
  rfl

theorem isNilpotent_charRep_iff (a : ℚˣ) (g : Multiplicative ℤ) :
    IsNilpotent (charRep a g - 1) ↔ (a : ℚ) ^ Multiplicative.toAdd g = 1 := by
  rw [charRep_sub_one]
  constructor
  · rintro ⟨n, hn⟩
    have h := LinearMap.congr_fun hn 1
    rw [← map_pow, Module.algebraMap_end_apply, smul_eq_mul, mul_one, LinearMap.zero_apply] at h
    exact sub_eq_zero.1 (isNilpotent_iff_eq_zero.1 ⟨n, h⟩)
  · intro h
    rw [h, sub_self, map_zero]
    exact IsNilpotent.zero

/-- Reduction `ℤ → ℤ/2`, multiplicatively. -/
def parity : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

theorem ker_parity_le : MonoidHom.ker parity ≤ MonoidHom.ker (charRep (-1)) := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) = 0 := congrArg Multiplicative.toAdd hg
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  have he : Even (Multiplicative.toAdd g) := even_iff_two_dvd.2 (by exact_mod_cast hd)
  rw [← sub_eq_zero, charRep_sub_one, Units.val_neg, Units.val_one, he.neg_one_zpow, sub_self,
    map_zero]

theorem exists_ne_one_of_finiteIndex (H : Subgroup (Multiplicative ℤ)) (hH : H.FiniteIndex) :
    ∃ a ∈ H, a ≠ 1 := by
  rcases H.bot_or_exists_ne_one with h | h
  · subst h
    have h1 := hH.index_ne_zero
    rw [Subgroup.index_bot, Nat.card_eq_zero_of_infinite] at h1
    exact absurd rfl h1
  · exact h

/-- The nilpotent Jordan block of size `3`: `(v₀, v₁, v₂) ↦ (v₁, v₂, 0)`. -/
def jordan3 : Module.End ℚ (Fin 3 → ℚ) :=
  LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 2, 0]

theorem jordan3_apply (v : Fin 3 → ℚ) : jordan3 v = ![v 1, v 2, 0] := by
  ext i
  fin_cases i <;> rfl

theorem jordan3_cube : jordan3 ^ 3 = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> simp [pow_succ, Module.End.mul_apply, jordan3_apply]

section PeriodModule

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V)

/-- The zero endomorphism of `B` induces the zero endomorphism of `D_B(V)`.
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
theorem inheritedEnd_zero :
    Representation.periodModule.inheritedEnd B ρ 0 (fun _ _ => by simp) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp [Representation.periodModule.inheritedEnd]

/-- Inheriting endomorphisms is multiplicative: `D_B(f ∘ f') = D_B(f) ∘ D_B(f')`.
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
theorem inheritedEnd_comp (f f' : B →ₗ[E] B) (hf : ∀ (g : G) (b : B), f (g • b) = g • f b)
    (hf' : ∀ (g : G) (b : B), f' (g • b) = g • f' b) :
    Representation.periodModule.inheritedEnd B ρ (f ∘ₗ f') (fun g b => by simp [hf, hf']) =
      Representation.periodModule.inheritedEnd B ρ f hf *
        Representation.periodModule.inheritedEnd B ρ f' hf' := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  show (f ∘ₗ f').rTensor V x = f.rTensor V (f'.rTensor V x)
  rw [LinearMap.rTensor_comp]
  rfl

/-- The identity of `B` induces the identity of `D_B(V)` (so inheriting is not constantly `0`).
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
theorem inheritedEnd_id :
    Representation.periodModule.inheritedEnd B ρ LinearMap.id (fun _ _ => rfl) = 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  show (LinearMap.id : B →ₗ[E] B).rTensor V x = x
  rw [LinearMap.rTensor_id]
  rfl

/-- The trivial piece `Bᵢ = B` induces the whole of `D_B(V)` (not all of `B ⊗ V`).
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
theorem inheritedFamily_top {ι : Type*} (i : ι) :
    Representation.periodModule.inheritedFamily B ρ (fun _ : ι => (⊤ : Submodule E B)) i =
      (Representation.periodModule B ρ).restrictScalars E := by
  have hs : LinearMap.range ((⊤ : Submodule E B).subtype.rTensor V) = ⊤ := by
    refine eq_top_iff.2 ?_
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul b v => exact LinearMap.mem_range.2 ⟨⟨b, trivial⟩ ⊗ₜ v, by simp⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  simp only [Representation.periodModule.inheritedFamily, hs, inf_top_eq]

/-- The zero piece `Bᵢ = 0` induces `0`.
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
theorem inheritedFamily_bot {ι : Type*} (i : ι) :
    Representation.periodModule.inheritedFamily B ρ (fun _ : ι => (⊥ : Submodule E B)) i = ⊥ := by
  have h0 : (⊥ : Submodule E B).subtype = 0 :=
    LinearMap.ext fun x => (Submodule.mem_bot E).1 x.2
  simp only [Representation.periodModule.inheritedFamily, h0, LinearMap.rTensor_zero,
    LinearMap.range_zero, inf_bot_eq]

end PeriodModule

/-- The sign character `n ↦ (-1)ⁿ` of `ℤ` is potentially unipotent but not unipotent.
Catalogue: nt-def-potentially-unipotent-representation. -/
theorem isPotentiallyPointwiseUnipotent_sign :
    Representation.IsPotentiallyPointwiseUnipotent (charRep (-1)) ∧
      ¬ Representation.IsPointwiseUnipotent (charRep (-1)) := by
  refine ⟨⟨MonoidHom.ker parity, inferInstance, fun h => ?_⟩, fun hu => ?_⟩
  · have h1 := MonoidHom.mem_ker.1 (ker_parity_le h.2)
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, h1, sub_self]
    exact IsNilpotent.zero
  · have h := (isNilpotent_charRep_iff _ _).1 (hu (Multiplicative.ofAdd 1))
    norm_num at h

/-- The character `n ↦ 2ⁿ` of `ℤ` is not potentially unipotent: no finite-index subgroup acts
unipotently.
Catalogue: nt-def-potentially-unipotent-representation. -/
theorem not_isPotentiallyPointwiseUnipotent_two :
    ¬ Representation.IsPotentiallyPointwiseUnipotent (charRep (Units.mk0 2 two_ne_zero)) := by
  rintro ⟨H, hH, hu⟩
  obtain ⟨a, ha, ha1⟩ := exists_ne_one_of_finiteIndex H hH
  have h := (isNilpotent_charRep_iff _ a).1 (hu ⟨a, ha⟩)
  rw [Units.val_mk0, zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h
  exact ha1 h

/-- The sign character lies in `Rep_B^{pot}(ℤ)`.
Catalogue: nt-def-potentially-unipotent-representation. -/
theorem potentiallyUnipotent_sign :
    FDRep.potentiallyUnipotent ℚ (Multiplicative ℤ) (FDRep.of (charRep (-1))) :=
  isPotentiallyPointwiseUnipotent_sign.1

/-- The Leibniz rule: `N(d₁ ⊗ d₂) = d₁ ⊗ N d₂ + N d₁ ⊗ d₂` in `D₁ ⊗ D₂`.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem tensorObj_N_tmul {E : Type*} [Field E] (D₁ D₂ : NilpotentEndCat E) (x : D₁) (y : D₂) :
    (NilpotentEndCat.tensorObj D₁ D₂).N (x ⊗ₜ[E] y) = x ⊗ₜ[E] D₂.N y + D₁.N x ⊗ₜ[E] y := by
  show (D₁.N.rTensor D₂ + D₂.N.lTensor D₁) (x ⊗ₜ[E] y) = _
  rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, add_comm]

/-- `Nil(ℚ)` contains the Jordan block of size `3`, whose `N²` is nonzero.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem exists_sq_ne_zero : ∃ D : NilpotentEndCat ℚ, D.N ^ 2 ≠ 0 := by
  refine ⟨⟨Fin 3 → ℚ, jordan3, ⟨3, jordan3_cube⟩⟩, fun h => ?_⟩
  have h1 := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 0
  simp [pow_succ, Module.End.mul_apply, jordan3_apply] at h1
  exact one_ne_zero h1

/-- On a nonzero object of `Nil(E)`, `N` is not injective.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem not_injective_N {E : Type*} [Field E] (D : NilpotentEndCat E) [Nontrivial D] :
    ¬ Function.Injective D.N := fun hinj => by
  obtain ⟨n, hn⟩ := D.isNilpotent_N
  have h : Function.Injective ⇑(D.N ^ n) := by rw [Module.End.coe_pow]; exact hinj.iterate n
  rw [hn] at h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  exact hxy (h (by simp))

/-- On an object of `Nil(E)`, `N^{dim D} = 0`: the nilpotency index is at most the dimension.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem N_pow_finrank {E : Type*} [Field E] (D : NilpotentEndCat E) :
    D.N ^ Module.finrank E D = 0 := by
  obtain ⟨n, hn⟩ := D.isNilpotent_N
  have h := Module.End.ker_pow_le_ker_pow_finrank D.N n
  rw [hn, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

open MonoidalCategory in
/-- In the monoidal category `Nil(E)`, the tensor product `f ⊗ g` of morphisms is the tensor
product of the underlying linear maps.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem tensorHom_hom {E : Type*} [Field E] {D₁ D₂ D₃ D₄ : NilpotentEndCat E} (f : D₁ ⟶ D₂)
    (g : D₃ ⟶ D₄) : (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom :=
  rfl

/-- The symmetry of `Nil(E)` swaps the factors: `d₁ ⊗ d₂ ↦ d₂ ⊗ d₁`.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem braiding_hom_tmul {E : Type*} [Field E] (D₁ D₂ : NilpotentEndCat E) (x : D₁) (y : D₂) :
    (BraidedCategory.braiding D₁ D₂).hom.hom (x ⊗ₜ[E] y) = y ⊗ₜ[E] x :=
  rfl

/-- The dual object `(D*, −Nᵗ)` of `Nil(E)`: `(N φ)(d) = −φ(N d)`.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
theorem dual_N_apply {E : Type*} [Field E] (D : NilpotentEndCat E) (φ : Module.Dual E D) (x : D) :
    (show Module.Dual E D from (NilpotentEndCat.dual D).N φ) x = -φ (D.N x) :=
  rfl

/-- `Nil(ℚ,ℤ)` contains `ℚ` with `N = 0` and the sign action, on which the generator is not `1`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem exists_nontrivial_action :
    ∃ D : NilpotentEndRepCat ℚ (Multiplicative ℤ), D.ρ (Multiplicative.ofAdd 1) ≠ 1 := by
  refine ⟨⟨⟨ℚ, 0, IsNilpotent.zero⟩, charRep (-1), Subgroup.finiteIndex_of_le ker_parity_le,
    fun g => (mul_zero _).trans (zero_mul _).symm⟩, fun h => ?_⟩
  have h' : charRep (-1) (Multiplicative.ofAdd 1) = 1 := h
  have h2 := (isNilpotent_charRep_iff (-1) (Multiplicative.ofAdd 1)).1
    (by rw [h', sub_self]; exact IsNilpotent.zero)
  norm_num at h2

/-- In `Nil(E,ℤ)` the action is finite: some `n ≠ 0` acts trivially.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem exists_ofAdd_eq_one {E : Type} [Field E] (D : NilpotentEndRepCat E (Multiplicative ℤ)) :
    ∃ n : ℤ, n ≠ 0 ∧ D.ρ (Multiplicative.ofAdd n) = 1 := by
  obtain ⟨a, ha, ha1⟩ := exists_ne_one_of_finiteIndex _ D.finiteIndex_ker
  exact ⟨Multiplicative.toAdd a, ha1, MonoidHom.mem_ker.1 ha⟩

/-- In `Nil(E,G)`, `N` is itself an endomorphism `D ⟶ D`: it is `G`-equivariant because the
action commutes with `N`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem exists_hom_eq_N {E : Type*} [Field E] {G : Type*} [Group G]
    (D : NilpotentEndRepCat E G) : ∃ f : D ⟶ D, f.hom = D.N :=
  ⟨⟨⟨D.N, rfl⟩, fun g => (D.commute g).symm⟩, rfl⟩

/-- In the monoidal category `Nil(E,G)`, `G` acts on `D₁ ⊗ D₂` diagonally:
`g (d₁ ⊗ d₂) = g d₁ ⊗ g d₂`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem tensorObj_ρ_tmul {E : Type*} [Field E] {G : Type*} [Group G]
    (D₁ D₂ : NilpotentEndRepCat E G) (g : G) (x : D₁) (y : D₂) :
    (MonoidalCategoryStruct.tensorObj D₁ D₂).ρ g (x ⊗ₜ[E] y) = D₁.ρ g x ⊗ₜ[E] D₂.ρ g y :=
  rfl

/-- The unit object of `Nil(E,G)` is `E` with the trivial action and `N = 0`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem tensorUnit_ρ_N {E : Type*} [Field E] {G : Type*} [Group G] (g : G) :
    (MonoidalCategoryStruct.tensorUnit (NilpotentEndRepCat E G)).ρ g = 1 ∧
      (MonoidalCategoryStruct.tensorUnit (NilpotentEndRepCat E G)).N = 0 :=
  ⟨rfl, rfl⟩

section FilteredIsocrystal

open scoped Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The filtration of `K₀ ⊗_{K₀} K₀(m)` with `Filⁱ = everything` for `i ≤ 0` and `0` for `i > 0`. -/
def unitFil (m : ℤ) :
    ℤ → Submodule K(p, k) (K(p, k) ⊗[K(p, k)] WittVector.StandardOneDimIsocrystal p k m) :=
  fun i => if i ≤ 0 then ⊤ else ⊥

/-- The unit isocrystal over `K = K₀` with the filtration jumping at `0` is a filtered isocrystal.
Catalogue: nt-def-filtered-isocrystal. -/
theorem exists_filteredIsocrystal_jump_zero (m : ℤ) :
    ∃ F : WittVector.FilteredIsocrystal p k K(p, k) (WittVector.StandardOneDimIsocrystal p k m),
      F.fil 0 = ⊤ ∧ F.fil 1 = ⊥ := by
  refine ⟨{ finiteDimensional := inferInstanceAs (FiniteDimensional K(p, k) K(p, k))
            fil := unitFil p k m
            antitone := fun i j hij => ?anti
            exhaustive := ?exh
            separated := ?sep }, ?f0, ?f1⟩
  case anti =>
    by_cases hj : j ≤ 0
    · simp [unitFil, hj, hij.trans hj]
    · simp [unitFil, hj]
  case exh => exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [unitFil]))
  case sep => exact eq_bot_iff.2 (iInf_le_of_le 1 (by simp [unitFil]))
  case f0 => first | exact if_pos le_rfl | simp [unitFil]
  case f1 => first | exact if_neg (by norm_num) | simp [unitFil]

/-- A filtered isocrystal with `D_K ≠ 0` never has the constant filtration `Filⁱ = D_K`.
Catalogue: nt-def-filtered-isocrystal. -/
theorem fil_ne_const_top {K D : Type*} [Field K] [Algebra K(p, k) K] [AddCommGroup D]
    [WittVector.Isocrystal p k D] (F : WittVector.FilteredIsocrystal p k K D)
    [Nontrivial (K ⊗[K(p, k)] D)] : F.fil ≠ fun _ => ⊤ := fun h => by
  have hs := F.separated
  simp only [h, iInf_const] at hs
  obtain ⟨x, hx⟩ := exists_ne (0 : K ⊗[K(p, k)] D)
  have hmem : x ∈ (⊤ : Submodule K (K ⊗[K(p, k)] D)) := trivial
  rw [hs] at hmem
  exact hx ((Submodule.mem_bot K).1 hmem)

/-- A filtered isocrystal with `D_K ≠ 0` never has the constant filtration `Filⁱ = 0`.
Catalogue: nt-def-filtered-isocrystal. -/
theorem fil_ne_const_bot {K D : Type*} [Field K] [Algebra K(p, k) K] [AddCommGroup D]
    [WittVector.Isocrystal p k D] (F : WittVector.FilteredIsocrystal p k K D)
    [Nontrivial (K ⊗[K(p, k)] D)] : F.fil ≠ fun _ => ⊥ := fun h => by
  have he := F.exhaustive
  simp only [h, iSup_const] at he
  obtain ⟨x, hx⟩ := exists_ne (0 : K ⊗[K(p, k)] D)
  have hmem : x ∈ (⊤ : Submodule K (K ⊗[K(p, k)] D)) := trivial
  rw [← he] at hmem
  exact hx ((Submodule.mem_bot K).1 hmem)

end FilteredIsocrystal

/-- The nilpotent Jordan block of size `3` on `ℚ³` as an object of `Nil(ℚ)`.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
def jordanBlockObj : NilpotentEndCat ℚ := ⟨Fin 3 → ℚ, jordan3, ⟨3, jordan3_cube⟩⟩

/-- `N = jordan3` commutes with itself, so it is an endomorphism of `(ℚ³, jordan3)` in `Nil(ℚ)`.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
def jordanBlockHom : NilpotentEndCat.Hom jordanBlockObj jordanBlockObj := ⟨jordan3, rfl⟩

/-- The sign action `n ↦ (-1)ⁿ` of `ℤ` on `ℚ³`, by scalars. -/
def signRep3 : Representation ℚ (Multiplicative ℤ) (Fin 3 → ℚ) :=
  (Units.coeHom (Module.End ℚ (Fin 3 → ℚ))).comp
    ((Units.map (algebraMap ℚ (Module.End ℚ (Fin 3 → ℚ))).toMonoidHom).comp (zpowersHom ℚˣ (-1)))

theorem signRep3_apply (g : Multiplicative ℤ) :
    signRep3 g =
      algebraMap ℚ (Module.End ℚ (Fin 3 → ℚ)) (((-1 : ℚˣ) : ℚ) ^ Multiplicative.toAdd g) := by
  simp only [signRep3, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply]
  rw [Units.coe_map, Units.val_zpow_eq_zpow_val]
  rfl

theorem ker_parity_le_signRep3 : MonoidHom.ker parity ≤ MonoidHom.ker signRep3 := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) = 0 := congrArg Multiplicative.toAdd hg
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  have he : Even (Multiplicative.toAdd g) := even_iff_two_dvd.2 (by exact_mod_cast hd)
  rw [signRep3_apply, Units.val_neg, Units.val_one, he.neg_one_zpow, map_one]

/-- `(ℚ³, jordan3)` with `ℤ` acting by the sign, an object of `Nil(ℚ,ℤ)`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
def signJordanObj : NilpotentEndRepCat ℚ (Multiplicative ℤ) where
  toNilpotentEndCat := jordanBlockObj
  ρ := signRep3
  finiteIndex_ker := Subgroup.finiteIndex_of_le ker_parity_le_signRep3
  commute g := by
    show signRep3 g * jordan3 = jordan3 * signRep3 g
    rw [signRep3_apply, Algebra.commutes]

/-- `N = jordan3` is an endomorphism of the sign-twisted Jordan block in `Nil(ℚ,ℤ)`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
def signJordanHom : NilpotentEndRepCat.Hom signJordanObj signJordanObj where
  toHom := jordanBlockHom
  equivariant g := by
    show jordan3 * signRep3 g = signRep3 g * jordan3
    rw [signRep3_apply, Algebra.commutes]

/-- In the sign-twisted Jordan block, `N ≠ 0`, the generator of `ℤ` acts nontrivially, and `N`
is an endomorphism in `Nil(ℚ,ℤ)`.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
theorem signJordanObj_N_hom :
    signJordanObj.N ≠ 0 ∧ signJordanObj.ρ (Multiplicative.ofAdd 1) ≠ 1 ∧
      ∃ f : signJordanObj ⟶ signJordanObj, f.hom = signJordanObj.N := by
  refine ⟨fun h => ?_, fun h => ?_, exists_hom_eq_N signJordanObj⟩
  · change jordan3 = 0 at h
    have h1 := congrFun (LinearMap.congr_fun h ![0, 1, 0]) 0
    simp [jordan3_apply] at h1
  · change signRep3 (Multiplicative.ofAdd 1) = 1 at h
    have h1 := congrFun (LinearMap.congr_fun h ![1, 0, 0]) 0
    rw [signRep3_apply] at h1
    norm_num at h1

open scoped Isocrystal

/-- The filtration of `K₀ ⊗_{K₀} K₀(1)` over `k = 𝔽₂` with `Filⁱ` everything for `i ≤ 1` and
`0` for `i > 1`. -/
def tateFil :
    ℤ → Submodule K(2, ZMod 2) (K(2, ZMod 2) ⊗[K(2, ZMod 2)]
      WittVector.StandardOneDimIsocrystal 2 (ZMod 2) 1) :=
  fun i => if i ≤ 1 then ⊤ else ⊥

/-- The filtered isocrystal `K₀(1)` over `k = 𝔽₂`, `K = K₀ = ℚ₂`, with Frobenius `2σ` and the
filtration jumping at `1` (Hodge and Newton numbers both `1`).
Catalogue: nt-def-filtered-isocrystal. -/
def tateFilteredIsocrystal :
    WittVector.FilteredIsocrystal 2 (ZMod 2) K(2, ZMod 2)
      (WittVector.StandardOneDimIsocrystal 2 (ZMod 2) 1) where
  finiteDimensional := inferInstanceAs (FiniteDimensional K(2, ZMod 2) K(2, ZMod 2))
  fil := tateFil
  antitone i j hij := by
    by_cases hj : j ≤ 1
    · simp [tateFil, hj, hij.trans hj]
    · simp [tateFil, hj]
  exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (by simp [tateFil]))
  separated := eq_bot_iff.2 (iInf_le_of_le 2 (by simp [tateFil]))

end AdmissibleUnipotentSanity
