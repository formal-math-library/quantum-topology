import Canon.NumberTheory.Automorphic.FunctionField.Cuspidal
import Mathlib.Topology.Instances.ZMod
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Reductive.Semisimple
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Baire.LocallyCompactRegular

open CategoryTheory AlgebraicGeometry.AffineGroupScheme FunctionField LanglandsDual TensorProduct
  Matrix

universe u

namespace FunctionField.AutomorphicQuotient.Sanity

/-- A finite commutative discrete `G(A)` with `G(F) = K_N = Ξ = 1` and the given `U(A)`s. -/
def discreteQuotient (GA : Type) [CommGroup GA] [TopologicalSpace GA] [DiscreteTopology GA]
    [Finite GA] (𝒰 : Set (Subgroup GA)) : AutomorphicQuotient GA where
  rat := ⊥
  discrete_rat := inferInstance
  level := ⊥
  isOpen_level := isOpen_discrete _
  isCompact_level := (Set.toFinite _).isCompact
  lattice := ⊥
  lattice_le_center := fun x _ => Subgroup.mem_center_iff.2 fun g => mul_comm g x
  unipotentRadicals := 𝒰
  isClosed_unipotentRadical := fun _ _ => isClosed_discrete _
  cocompact_unipotentRadical := fun U _ =>
    ⟨Set.univ, isCompact_univ, fun u _ => ⟨1, (U ⊓ ⊥).one_mem, u, trivial, (one_mul u).symm⟩⟩

/-- Anisotropic `G` (no proper parabolic): the constant function `1` is cuspidal.
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem one_mem_cuspidalFunctions_anisotropic :
    (fun _ => (1 : ℚ)) ∈ (discreteQuotient Unit ∅).cuspidalFunctions ℚ := by
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (Submodule.mem_iInf _).2 fun γ => (Submodule.mem_iInf _).2 fun _ =>
      LinearMap.mem_ker.2 (funext fun g => by simp)
  · exact (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun _ =>
      LinearMap.mem_ker.2 (funext fun g => by simp)
  · exact Submodule.mem_iSup_of_mem Finset.univ (LinearMap.mem_ker.2 (funext fun x =>
      (x.2 x.1 (Finset.mem_univ _) 1 (one_mem _) 1 (one_mem _) (by simp)).elim))
  · exact (Submodule.mem_iInf _).2 fun U => (Submodule.mem_iInf _).2 fun hU => absurd hU id

/-- `U(A) = G(A) = 1`: the constant `1` has constant term `1`, so it is not cuspidal.
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem one_not_mem_cuspidalFunctions_isotropic :
    (fun _ => (1 : ℚ)) ∉ (discreteQuotient Unit {⊤}).cuspidalFunctions ℚ := by
  intro h
  have h1 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 h).2 ⊤)
    (Set.mem_singleton _)
  have h2 := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 h1 ())
  rw [Submodule.span_eq_bot.2 ?_, Submodule.mem_bot] at h2
  · simpa using congr_fun h2 1
  · rintro φ ⟨ψ, y, -, -, rfl⟩
    funext u
    show ψ u - ψ (u * y) = 0
    rw [Subsingleton.elim (u * y) u, sub_self]

/-- The function `δ_1 - δ_a` on `ℤ/2 = {1, a}`. -/
def signFunction : Multiplicative (ZMod 2) → ℚ := fun x => if x = 1 then 1 else -1

/-- `G(A) = ℤ/2`, `U(A) = G(A)`, `U(F) = 1`: the nonzero `δ_1 - δ_a` has constant term
`1 - 1 = 0`, so it is cuspidal (cuspidality is not pointwise vanishing).
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem signFunction_mem_cuspidalFunctions :
    signFunction ∈ (discreteQuotient (Multiplicative (ZMod 2)) {⊤}).cuspidalFunctions ℚ := by
  have hx : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = .ofAdd 1 := by decide
  have ha : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have haa : Multiplicative.ofAdd (1 : ZMod 2) * .ofAdd 1 = 1 := by decide
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (Submodule.mem_iInf _).2 fun γ => (Submodule.mem_iInf _).2 fun hγ =>
      LinearMap.mem_ker.2 (funext fun g => by simp [Subgroup.mem_bot.1 hγ])
  · exact (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun hk =>
      LinearMap.mem_ker.2 (funext fun g => by
        simp [Subgroup.mem_bot.1 (show k ∈ (⊥ : Subgroup _) by simpa [discreteQuotient] using hk)])
  · exact Submodule.mem_iSup_of_mem Finset.univ (LinearMap.mem_ker.2 (funext fun x =>
      (x.2 x.1 (Finset.mem_univ _) 1 (one_mem _) 1 (one_mem _) (by simp)).elim))
  · refine (Submodule.mem_iInf _).2 fun U => (Submodule.mem_iInf _).2 fun hU =>
      (Submodule.mem_iInf _).2 fun g => Submodule.mem_comap.2 (Submodule.subset_span ?_)
    obtain rfl : U = ⊤ := hU
    refine ⟨fun u => if (u : Multiplicative (ZMod 2)) * g = 1 then 1 else 0, ⟨.ofAdd 1, trivial⟩,
      IsLocallyConstant.of_discrete _, fun γ u hγ => by simp [Subgroup.mem_bot.1 hγ], ?_⟩
    funext u
    have e : (u : Multiplicative (ZMod 2)) * .ofAdd 1 * g = u * g * .ofAdd 1 :=
      mul_right_comm _ _ _
    by_cases h : (u : Multiplicative (ZMod 2)) * g = 1
    · simp [signFunction, e, h, ha]
    · simp [signFunction, e, hx _ h, haa]

/-- A discrete commutative `G(A)` with `G(F) = R`, `K_N = L` (finite), `Ξ = 1` and no `U(A)`. -/
def probe (GA : Type) [CommGroup GA] [TopologicalSpace GA] [DiscreteTopology GA]
    (R L : Subgroup GA) [Finite L] : AutomorphicQuotient GA where
  rat := R
  discrete_rat := inferInstance
  level := L
  isOpen_level := isOpen_discrete _
  isCompact_level := Set.Finite.isCompact (Set.toFinite (L : Set GA))
  lattice := ⊥
  lattice_le_center := fun x _ => Subgroup.mem_center_iff.2 fun g => mul_comm g x
  unipotentRadicals := ∅
  isClosed_unipotentRadical := fun _ h => h.elim
  cocompact_unipotentRadical := fun _ h => h.elim

/-- The support condition (`C_c`): on the infinite discrete `G(A) = ℤ` with `G(F) = K_N = Ξ = 1`
and no parabolic, the constant `1` is supported on infinitely many double cosets, so it is not
cuspidal.
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem one_not_mem_cuspidalFunctions_infinite :
    (fun _ => (1 : ℚ)) ∉ (probe (Multiplicative ℤ) ⊥ ⊥).cuspidalFunctions ℚ := by
  intro h
  have hs := (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).2
  rw [Submodule.mem_iSup_of_directed] at hs
  · obtain ⟨S, hS⟩ := hs
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset S
    have hg' : ∀ s ∈ S, ∀ γ ∈ (probe (Multiplicative ℤ) ⊥ ⊥).rat,
        ∀ k ∈ (probe (Multiplicative ℤ) ⊥ ⊥).level ⊔ (probe (Multiplicative ℤ) ⊥ ⊥).lattice,
          g ≠ γ * s * k := by
      intro s hs γ hγ k hk hgs
      simp only [probe, bot_sup_eq, Subgroup.mem_bot] at hγ hk
      rw [hγ, hk, one_mul, mul_one] at hgs
      exact hg (hgs ▸ hs)
    have := congr_fun (LinearMap.mem_ker.1 hS) ⟨g, hg'⟩
    simp at this
  · intro S T
    refine ⟨S ∪ T, ?_, ?_⟩ <;>
    · intro f hf
      refine LinearMap.mem_ker.2 (funext fun x => ?_)
      exact congr_fun (LinearMap.mem_ker.1 hf)
        ⟨x.1, fun s hs => x.2 s (Finset.mem_union.2 (by simp [hs]))⟩

/-- The function `δ_1` on `ℤ/2 = {1, a}`. -/
def delta : Multiplicative (ZMod 2) → ℚ := fun x => if x = 1 then 1 else 0

/-- Right `K_NΞ`-invariance: on `G(A) = ℤ/2` with `K_N = ℤ/2`, `G(F) = Ξ = 1` and no parabolic,
`δ_1` is not right `K_N`-invariant, so it is not cuspidal.
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem delta_not_mem_cuspidalFunctions_level :
    delta ∉ (probe (Multiplicative (ZMod 2)) ⊥ ⊤).cuspidalFunctions ℚ := by
  intro h
  have hr := (Submodule.mem_inf.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).1).2
  have := congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1
    ((Submodule.mem_iInf _).1 hr (.ofAdd 1)) (by simp [probe]))) 1
  simp [delta] at this

/-- Left `G(F)`-invariance: on `G(A) = ℤ/2` with `G(F) = ℤ/2`, `K_N = Ξ = 1` and no parabolic,
`δ_1` is not left `G(F)`-invariant, so it is not cuspidal.
Catalogue: nt-not-cuspidal-automorphic-form. -/
theorem delta_not_mem_cuspidalFunctions_rat :
    delta ∉ (probe (Multiplicative (ZMod 2)) ⊤ ⊥).cuspidalFunctions ℚ := by
  intro h
  have hl := (Submodule.mem_inf.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 h).1).1).1
  have := congr_fun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1
    ((Submodule.mem_iInf _).1 hl (.ofAdd 1)) (Subgroup.mem_top _))) 1
  simp [delta] at this

/-- One inner form (`ker¹(F,G) = 1`): the non-split space is the split one.
Catalogue: nt-def-cuspidal-automorphic-form-3. -/
theorem mem_bunCuspidalFunctions_unit {GA : Type} [Group GA] [TopologicalSpace GA]
    (D : AutomorphicQuotient GA) (f : Unit → GA → ℚ) :
    f ∈ bunCuspidalFunctions ℚ (fun _ => D) ↔ f () ∈ D.cuspidalFunctions ℚ :=
  Submodule.mem_pi.trans ⟨fun h => h () trivial, fun h _ _ => h⟩

/-- Two inner forms, the second isotropic: `1` on both is not cuspidal, though it is on the first.
Catalogue: nt-def-cuspidal-automorphic-form-3. -/
theorem one_not_mem_bunCuspidalFunctions :
    (fun _ _ => (1 : ℚ)) ∉
      bunCuspidalFunctions ℚ (fun b : Bool => discreteQuotient Unit (if b then {⊤} else ∅)) :=
  fun h => one_not_mem_cuspidalFunctions_isotropic (Submodule.mem_pi.1 h true trivial)

variable {GA GA' : Type} [Group GA] [TopologicalSpace GA] [Group GA'] [TopologicalSpace GA']
  {D : AutomorphicQuotient GA} {D' : AutomorphicQuotient GA'}

/-- `β_Υ^*` carries left `G'(F)`-invariant functions to left `G(F)`-invariant ones.
Catalogue: nt-con-functorial-pushforward-on-cuspidal-functions-induced-by-a-mo. -/
theorem pullback_leftInvariant (Υ : D.Hom D') (h : GA' → ℚ)
    (hh : ∀ γ ∈ D'.rat, ∀ g, h (γ * g) = h g) :
    ∀ γ ∈ D.rat, ∀ g, Υ.pullback ℚ h (γ * g) = Υ.pullback ℚ h g := by
  intro γ hγ g
  simp only [Hom.pullback, LinearMap.funLeft_apply, map_mul]
  exact hh _ (Υ.map_rat ⟨γ, hγ, rfl⟩) _

/-- `β_Υ^*` carries right `Ξ'`-invariant functions to right `Ξ`-invariant ones.
Catalogue: nt-con-functorial-pushforward-on-cuspidal-functions-induced-by-a-mo. -/
theorem pullback_latticeInvariant (Υ : D.Hom D') (h : GA' → ℚ)
    (hh : ∀ ξ ∈ D'.lattice, ∀ g, h (g * ξ) = h g) :
    ∀ ξ ∈ D.lattice, ∀ g, Υ.pullback ℚ h (g * ξ) = Υ.pullback ℚ h g := by
  intro ξ hξ g
  simp only [Hom.pullback, LinearMap.funLeft_apply, map_mul]
  exact hh _ (Υ.map_lattice ⟨ξ, hξ, rfl⟩) _

/-- The trivial morphism `G → 1` to the trivial datum (`G'(A) = 1`, no parabolic). -/
def toTrivial (D : AutomorphicQuotient GA) : D.Hom (discreteQuotient Unit ∅) where
  toMonoidHom := 1
  continuous_toFun := continuous_const
  map_rat := fun x _ => Subgroup.mem_bot.2 (Subsingleton.elim x 1)
  map_lattice := fun x _ => Subgroup.mem_bot.2 (Subsingleton.elim x 1)

/-- Degenerate case: along the trivial morphism to the trivial datum, `β_Υ^* h` is the constant
`h(1)`.
Catalogue: nt-con-functorial-pushforward-on-cuspidal-functions-induced-by-a-mo. -/
theorem pullback_toTrivial (D : AutomorphicQuotient GA) (h : Unit → ℚ) :
    (toTrivial D).pullback ℚ h = fun _ => h () :=
  rfl

end FunctionField.AutomorphicQuotient.Sanity

namespace LanglandsDual.Sanity

variable {K Ks Kv Kvs : Type*} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] [Field Kv]
  [Field Kvs] [Algebra K Kv] [Algebra Kv Kvs] [Algebra K Kvs] [IsScalarTower K Kv Kvs]
  {N Γ : Type*} [Group N] [Group Γ] {φ : Γ →* MulAut N}

/-- `Ĝ ⊆ ᴸG_v`.
Catalogue: nt-def-local-l-group. -/
theorem inl_mem_localLGroup (π : (Ks ≃ₐ[K] Ks) →* Γ) (σ : Ks →ₐ[K] Kvs) (n : N) :
    (SemidirectProduct.inl n : N ⋊[φ] Γ) ∈ localLGroup (Kv := Kv) π σ :=
  Subgroup.mem_comap.2 (by rw [SemidirectProduct.rightHom_inl]; exact one_mem _)

/-- At a place with `Gal(F̄_v/F_v)` trivial, `ᴸG_v = Ĝ`.
Catalogue: nt-def-local-l-group. -/
theorem localLGroup_eq_ker [Subsingleton (Kvs ≃ₐ[Kv] Kvs)] (π : (Ks ≃ₐ[K] Ks) →* Γ)
    (σ : Ks →ₐ[K] Kvs) :
    localLGroup (Kv := Kv) π σ = (SemidirectProduct.rightHom : N ⋊[φ] Γ →* Γ).ker := by
  ext x
  simp only [localLGroup, Subgroup.mem_comap, MonoidHom.mem_range, MonoidHom.mem_ker,
    MonoidHom.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨τ, hτ⟩
    rw [← hτ, Subsingleton.elim τ 1, map_one, map_one]
  · intro h
    exact ⟨1, by rw [map_one, map_one, h]⟩

/-- When `Gal(F̄_v/F_v)` surjects onto `Gal(F̃/F)`, `ᴸG_v = ᴸG`.
Catalogue: nt-def-local-l-group. -/
theorem localLGroup_eq_top (π : (Ks ≃ₐ[K] Ks) →* Γ) (σ : Ks →ₐ[K] Kvs)
    (hs : Function.Surjective (π.comp (Field.galoisMapOfEmbedding (Kv := Kv) σ))) :
    localLGroup (N := N) (φ := φ) (Kv := Kv) π σ = ⊤ :=
  eq_top_iff.2 fun x _ => Subgroup.mem_comap.2 (MonoidHom.mem_range.2 (hs x.right))

variable {E : Type u} [Field E] [CharZero E] [TopologicalSpace E]
  {M : CommAlgCat.{u} E ⥤ GrpCat.{u}} [(M ⋙ forget GrpCat).IsCorepresentable] {P : Type*} [Group P]

/-- For `π` trivial (`G` split), the trivial homomorphism is a global Langlands parameter.
Catalogue: nt-def-global-langlands-parameter. -/
theorem isGlobalLanglandsParameter_one {Γf : Type*} [Group Γf] (act : Γf →* Aut M) {Γ : Type*}
    [Group Γ] [TopologicalSpace Γ] (π₁ : Γ →* P) :
    IsGlobalLanglandsParameter (Ω := E) act 1 π₁ 1 := by
  refine ⟨⟨⊥, (IntermediateField.botEquiv E E).toLinearEquiv.symm.finiteDimensional,
    fun γ f => IntermediateField.mem_bot.2 ⟨_, rfl⟩⟩, fun f => ?_, fun γ _ => rfl,
    fun V _ _ _ r W _ => ?_, MonoidHom.comp_one _⟩
  · simp only [MonoidHom.one_apply, SemidirectProduct.one_left]
    exact continuous_const
  · obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    refine ⟨W', hW', fun γ _ => ?_⟩
    simp only [MonoidHom.one_apply, SemidirectProduct.one_left, map_one]
    rintro _ ⟨y, hy, rfl⟩
    exact hy

/-- Over `Gal(ℂ/ℝ)` with `π = id` (`G` non-split), the trivial homomorphism is not a parameter.
Catalogue: nt-def-global-langlands-parameter. -/
theorem not_isGlobalLanglandsParameter_one (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut M)
    (π₁ : (ℂ ≃ₐ[ℝ] ℂ) →* P) :
    ¬ IsGlobalLanglandsParameter (Ω := E) act (MonoidHom.id _) π₁ 1 := by
  rintro ⟨-, -, -, -, h⟩
  have h1 := DFunLike.congr_fun h Complex.conjAe
  simp only [MonoidHom.comp_one, MonoidHom.one_apply, MonoidHom.id_apply] at h1
  have h2 := congrArg (fun τ : ℂ ≃ₐ[ℝ] ℂ => (τ Complex.I).im) h1
  norm_num at h2

/-- A parameter unramified everywhere (`π₁(X ∖ N̂) = 1`) is trivial.
Catalogue: nt-def-global-langlands-parameter. -/
theorem eq_one_of_isGlobalLanglandsParameter {Γf : Type*} [Group Γf] (act : Γf →* Aut M)
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (π : Γ →* Γf)
    (σ : Γ →* SemidirectLGroup act (.of E E))
    (hσ : IsGlobalLanglandsParameter act π (1 : Γ →* P) σ) : σ = 1 :=
  MonoidHom.ext fun _ => hσ.2.2.1 (MonoidHom.mem_ker.2 rfl)

open NT.Witnesses.AlgebraicGeometry.Group.Reductive.Semisimple in
/-- (C'2) discriminates: `n ↦ [[1, n], [0, 1]]`, `ℤ → 𝔾_a(ℚ)` (through `unipRep : 𝔾_a → GL₂`),
split `G` (`Γf = 1`), has non-reductive Zariski closure `𝔾_a`; the line `ℚ e₁` is stable and has
no stable complement, so it is not a global Langlands parameter.
Catalogue: nt-def-global-langlands-parameter. -/
theorem not_isGlobalLanglandsParameter_ga (π₁ : Multiplicative ℤ →* Unit)
    (σ : Multiplicative ℤ →*
      SemidirectLGroup (1 : Unit →* Aut (Example.additiveGroup ℚ)) (.of ℚ ℚ))
    (hσ : ∀ n, (σ n).left = Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ℚ)) :
    ¬ IsGlobalLanglandsParameter (Ω := ℚ) (1 : Unit →* Aut (Example.additiveGroup ℚ))
      (1 : Multiplicative ℤ →* Unit) π₁ σ := by
  rintro ⟨-, -, -, h, -⟩
  let e := stdEquiv ℚ 2 ℚ
  let T : Multiplicative ℤ → Module.End ℚ (ℚ ⊗[ℚ] (Fin 2 → ℚ)) := fun n =>
    Units.val (α := Module.End ℚ (ℚ ⊗[ℚ] (Fin 2 → ℚ)))
      ((unipRep.app (CommAlgCat.of ℚ ℚ)).hom (σ n).left)
  have hT : ∀ n x, e (T n x) = !![1, ((Multiplicative.toAdd n : ℤ) : ℚ); 0, 1] *ᵥ e x := by
    intro n x
    have hm : glRingEquiv ℚ 2 ℚ (T n) = !![1, Multiplicative.toAdd (α := ℚ) (σ n).left; 0, 1] :=
      congrArg Units.val ((glMatEquiv ℚ 2 ℚ).apply_symm_apply (unipMat ℚ ((σ n).left)))
    simp only [hσ, toAdd_ofAdd] at hm
    rw [← hm]
    change _ = LinearMap.toMatrix' (e.conj (T n)) *ᵥ e x
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearEquiv.conj_apply]
    simp
  let W : Submodule ℚ (ℚ ⊗[ℚ] (Fin 2 → ℚ)) :=
    LinearMap.ker ((LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1).comp e.toLinearMap)
  have memW : ∀ x, x ∈ W ↔ e x 1 = 0 := fun x => Iff.rfl
  obtain ⟨W', hc, hW'⟩ := h (Fin 2 → ℚ) unipRep W fun γ _ => by
    rintro _ ⟨x, hx, rfl⟩
    refine (memW _).2 ?_
    replace hx := (memW x).1 hx
    change e (T γ x) 1 = 0
    rw [hT]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx]
  have htop : e.symm (Pi.single 1 1) ∈ W ⊔ W' := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.1 htop
  have h1 : e w' 1 = 1 := by
    have := congrArg (fun x => e x 1) hsum
    simp only [map_add, Pi.add_apply, LinearEquiv.apply_symm_apply] at this
    rw [(memW w).1 hw] at this
    simpa using this
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hy : T g w' - w' ∈ W' :=
    W'.sub_mem (hW' g (MonoidHom.mem_ker.2 rfl) (Submodule.mem_map_of_mem hw')) hw'
  have hyW : T g w' - w' ∈ W := by
    rw [memW, map_sub, Pi.sub_apply, hT]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, g]
  have h0 : T g w' - w' = 0 :=
    (Submodule.mem_bot ℚ).1 (hc.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hyW, hy⟩)
  have := congrArg (fun x => e x 0) h0
  simp [map_sub, hT, dotProduct, Fin.sum_univ_two, h1, g] at this

end LanglandsDual.Sanity

namespace AlgebraicGeometry.AffineGroupScheme.Sanity

/-- `Gal(F̄_2/F_2) = Ẑ` as the pro-constant group scheme over `ℚ`, `R ↦ C(Spec R, Ẑ)`
(corepresented by the locally constant functions `Ẑ → ℚ`). -/
noncomputable abbrev zhat : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  proConstant ℚ (AlgebraicClosure (ZMod 2) ≃ₐ[ZMod 2] AlgebraicClosure (ZMod 2))

/-- The geometric Frobenius `F` as a constant `R`-point of `Ẑ`. -/
noncomputable abbrev frob (R : CommAlgCat.{0} ℚ) : zhat.obj R :=
  ContinuousMap.const _ (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)))

/-- For `G = Ẑ` itself (the Artin motives of `F_q`), Frobenius lies in `G ×_Ẑ ℤ`.
Catalogue: nt-def-motivic-weil-group. -/
theorem geomFrobenius_mem_weilFibreProduct (R : CommAlgCat.{0} ℚ) :
    frob R ∈ weilFibreProduct (𝟙 zhat) R :=
  ⟨LocallyConstant.const _ (Multiplicative.ofAdd 1), by ext; simp⟩

/-- `GW_mot` of `Ẑ` has Frobenius as a point: an element of `(G ×_Ẑ ℤ)(R)`, not merely of `G(R)`.
Catalogue: nt-def-motivic-weil-group. -/
theorem exists_geomFrobenius_motivicWeilGroup (R : CommAlgCat.{0} ℚ) :
    ∃ x : (motivicWeilGroup (𝟙 zhat)).obj R,
      (show ↥(weilFibreProduct (𝟙 zhat) R) from x).1 = frob R :=
  ⟨(⟨_, geomFrobenius_mem_weilFibreProduct R⟩ : weilFibreProduct (𝟙 zhat) R), rfl⟩

/-- A representable `G` with non-trivial `ρ`: for the pro-constant `Ẑ` and `ρ = id`, the point of
`Ẑ(ℚ × ℚ)` that is `F` on the first factor and `1` on the second exists (a map to the constant
presheaf would force `ρ(F) = ρ(1) = 1` through it), and `ρ(F) ≠ 1`.
Catalogue: nt-def-motivic-weil-group. -/
theorem exists_proConstant_prod_ne_one :
    ∃ x : zhat.obj (.of ℚ (ℚ × ℚ)),
      (zhat.map (CommAlgCat.ofHom (AlgHom.fst ℚ ℚ ℚ))).hom x = frob (.of ℚ ℚ) ∧
      (zhat.map (CommAlgCat.ofHom (AlgHom.snd ℚ ℚ ℚ))).hom x = 1 ∧
      ((𝟙 zhat : zhat ⟶ zhat).app (.of ℚ ℚ)).hom (frob (.of ℚ ℚ)) ≠ 1 := by
  let F := FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))
  refine ⟨(⟨Sum.elim (fun _ => F) (fun _ => 1), continuous_sum_dom.2
    ⟨continuous_const, continuous_const⟩⟩ : C(_, _)).comp
      ⟨_, (PrimeSpectrum.primeSpectrumProdHomeo (R := ℚ) (S := ℚ)).continuous⟩, ?_, ?_, ?_⟩
  · refine ContinuousMap.ext fun p => ?_
    change Sum.elim (fun _ => F) (fun _ => 1)
      (PrimeSpectrum.primeSpectrumProd ℚ ℚ (PrimeSpectrum.comap (RingHom.fst ℚ ℚ) p)) = F
    rw [← PrimeSpectrum.primeSpectrumProd_symm_inl, Equiv.apply_symm_apply]
    rfl
  · refine ContinuousMap.ext fun p => ?_
    change Sum.elim (fun _ => F) (fun _ => 1)
      (PrimeSpectrum.primeSpectrumProd ℚ ℚ (PrimeSpectrum.comap (RingHom.snd ℚ ℚ) p)) = 1
    rw [← PrimeSpectrum.primeSpectrumProd_symm_inr, Equiv.apply_symm_apply]
    rfl
  · intro h
    have hF : F = 1 :=
      congrArg (fun c : C(PrimeSpectrum ℚ, _) => c ⟨⊥, Ideal.isPrime_bot⟩) h
    have hsq : ∀ x : AlgebraicClosure (ZMod 2), x ^ 2 = x := fun x => by
      have := DFunLike.congr_fun (congrArg (·⁻¹) hF) x
      simpa [F, FiniteField.geomFrobenius, ZMod.card] using this
    refine Set.infinite_univ (α := AlgebraicClosure (ZMod 2)) ((Set.toFinite {0, 1}).subset ?_)
    intro x _
    rcases (IsIdempotentElem.iff_eq_zero_or_one (p := x)).1 ((sq x).symm.trans (hsq x)) with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- The geometric Frobenius of `F̄_2/F_2` has infinite order (`x^{2^n} = x` has finitely many
roots in the infinite `F̄_2`). -/
theorem not_isOfFinOrder_geomFrobenius :
    ¬ IsOfFinOrder (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))) := by
  rw [FiniteField.geomFrobenius, isOfFinOrder_inv_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  refine Set.infinite_univ (α := AlgebraicClosure (ZMod 2)) ((Polynomial.finite_setOfPred_isRoot
    (FiniteField.X_pow_card_pow_sub_X_ne_zero _ (p := Fintype.card (ZMod 2)) hn.ne'
      Fintype.one_lt_card)).subset fun x _ => ?_)
  have hx := DFunLike.congr_fun h x
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    AlgEquiv.one_apply] at hx
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Set.mem_ofPred_eq, hx, sub_self]

/-- `Gal(F̄_2/F_2) ≠ ⟨F⟩`: otherwise the compact Hausdorff (so Baire) group would be a countable
union of closed points, one of them open, so it would be discrete, hence finite, while `F` has
infinite order. -/
theorem exists_not_mem_zpowers_geomFrobenius :
    ∃ τ : AlgebraicClosure (ZMod 2) ≃ₐ[ZMod 2] AlgebraicClosure (ZMod 2),
      τ ∉ Subgroup.zpowers (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2))) := by
  by_contra! h
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n : ℤ => {FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ^ n})
    (fun _ => isClosed_singleton) (Set.eq_univ_of_forall fun τ => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h τ)
      exact Set.mem_iUnion.2 ⟨k, hk.symm⟩)
  have ho := (hn.subset_singleton_iff.1 interior_subset) ▸ isOpen_interior
  have h1 :
      IsOpen ({1} : Set (AlgebraicClosure (ZMod 2) ≃ₐ[ZMod 2] AlgebraicClosure (ZMod 2))) := by
    convert (continuous_const_mul
      (FiniteField.geomFrobenius (ZMod 2) (AlgebraicClosure (ZMod 2)) ^ n)).isOpen_preimage _ ho
    ext x
    simp
  have := discreteTopology_of_isOpen_singleton_one h1
  have := finite_of_compact_of_discrete
    (X := AlgebraicClosure (ZMod 2) ≃ₐ[ZMod 2] AlgebraicClosure (ZMod 2))
  exact not_isOfFinOrder_geomFrobenius (isOfFinOrder_of_finite _)

/-- The exclusion side of `G ×_Ẑ ℤ`: for `G = Ẑ` (`ρ = id`), a constant point `τ ∈ Ẑ(ℚ)` with
`τ ∉ ⟨F⟩` is not in `(G ×_Ẑ ℤ)(ℚ)` (`Spec ℚ` is a point, so `n` would be an integer).
Catalogue: nt-def-motivic-weil-group. -/
theorem exists_not_mem_weilFibreProduct :
    ∃ x : zhat.obj (.of ℚ ℚ), x ∉ weilFibreProduct (𝟙 zhat) (.of ℚ ℚ) := by
  obtain ⟨τ, hτ⟩ := exists_not_mem_zpowers_geomFrobenius
  refine ⟨ContinuousMap.const _ τ, fun ⟨n, hn⟩ => hτ ?_⟩
  have := congrArg (fun c : C(PrimeSpectrum ℚ, _) => c ⟨⊥, Ideal.isPrime_bot⟩) hn
  exact ⟨Multiplicative.toAdd (n ⟨⊥, Ideal.isPrime_bot⟩), this⟩

/-- A trivial degree map `G → Ẑ` (`G` geometric): `G ×_Ẑ ℤ` is all of `G`.
Catalogue: nt-def-motivic-weil-group. -/
theorem weilFibreProduct_eq_top {k : Type u} [CommRing k] {Fq Ω : Type} [Field Fq] [Fintype Fq]
    [Field Ω] [Algebra Fq Ω] [Algebra.IsAlgebraic Fq Ω] [IsAlgClosed Ω]
    {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (ρ : G ⟶ proConstant k (Ω ≃ₐ[Fq] Ω))
    (h : ∀ R g, (ρ.app R).hom g = 1) (R : CommAlgCat.{u} k) : weilFibreProduct ρ R = ⊤ :=
  eq_top_iff.2 fun g _ => ⟨1, by rw [h, map_one]; rfl⟩

end AlgebraicGeometry.AffineGroupScheme.Sanity
