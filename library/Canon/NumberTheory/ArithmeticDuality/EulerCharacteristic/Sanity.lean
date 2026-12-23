import Canon.NumberTheory.ArithmeticDuality.EulerCharacteristic
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.NumberTheory.Real.Irrational

universe u v w

open CategoryTheory Limits

noncomputable section

/-- Over a trivial group, `H⁰(G, X) = X`. -/
theorem card_continuousCohomology_zero_of_subsingleton {k : Type u} {G : Type v} [Ring k]
    [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G]
    (X : TopRep.{max v w} k G) : Nat.card (continuousCohomology 0 X) = Nat.card X := by
  rw [Nat.card_congr ((forget (TopModuleCat k)).mapIso (ContinuousCohomology.zeroIso X)).toEquiv]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x g => by
    rw [Subsingleton.elim g 1]
    show X.ρ.toMonoidHom 1 x = x
    rw [map_one]
    rfl)

/-- `ZMod 2` with the trivial action of the trivial group. -/
abbrev zmodTwo : TopRep (ZMod 2) Unit :=
  TopRep.of (ContRepresentation.trivial (ZMod 2) Unit (ZMod 2))

/-- `ℤ/2` has two elements. -/
theorem card_zmodTwo : Nat.card zmodTwo = 2 := by
  show Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

namespace TopRep

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- `χ(G, M) · [H¹] = [H⁰] · [H²]` when `H¹` is finite: `H¹` is in the denominator. -/
theorem eulerPoincareCharacteristic_mul_card_one (M : TopRep.{max v w} k G)
    [Finite (continuousCohomology 1 M)] :
    M.eulerPoincareCharacteristic * Nat.card (continuousCohomology 1 M) =
      (Nat.card (continuousCohomology 0 M) : ℚ) * Nat.card (continuousCohomology 2 M) := by
  have h : (Nat.card (continuousCohomology 1 M) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [eulerPoincareCharacteristic, div_mul_cancel₀ _ h]

/-- An infinite `H⁰` has order `0` (`Nat.card`), so the characteristic is `0`. -/
theorem eulerPoincareCharacteristic_eq_zero_of_infinite (M : TopRep.{max v w} k G)
    [Infinite (continuousCohomology 0 M)] : M.eulerPoincareCharacteristic = 0 := by
  simp [eulerPoincareCharacteristic, Nat.card_eq_zero_of_infinite]

/-- With no archimedean places (a function field), `φ(M) = χ(G, M)`. -/
theorem tateDefect_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (deg : ι → ℕ)
    (D : ι → Type v) [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)]
    [∀ v, IsTopologicalGroup (D v)] (i : ∀ v, D v →ₜ* G) (M : TopRep.{max v w} k G) :
    tateDefect deg D i M = M.eulerPoincareCharacteristic := by
  simp [tateDefect]

/-- One complex place (`deg = 2`) with trivial decomposition group and `M = ℤ/2`:
`φ(M) = χ · |2|_v / [H⁰(D_v, M)] = χ · 4 / 2 = 2χ`. -/
theorem tateDefect_zmodTwo :
    tateDefect (ι := Unit) (fun _ => 2) (fun _ => Unit) (fun _ => ContinuousMonoidHom.id Unit)
      zmodTwo = 2 * zmodTwo.eulerPoincareCharacteristic := by
  have h0 := card_continuousCohomology_zero_of_subsingleton
    (res ((ContinuousMonoidHom.id Unit : Unit →ₜ* Unit) : Unit →* Unit) zmodTwo)
  have h1 : Nat.card (res ((ContinuousMonoidHom.id Unit : Unit →ₜ* Unit) : Unit →* Unit)
    zmodTwo) = 2 := card_zmodTwo
  simp only [tateDefect, Finset.univ_unique, Finset.prod_singleton, h0, h1]
  ring

end TopRep

/-- In `R_k(G)`, `[B] = [A] + [C]` for a short exact `A → B → C`. -/
theorem FDRep.GrothendieckGroup.mk_shortExact {k : Type u} {G : Type v} [Field k] [Monoid G]
    (S : ShortComplex (FDRep k G)) (hS : S.ShortExact) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of S.X₂) : FDRep.GrothendieckGroup k G) =
      FDRep.GrothendieckGroup.of S.X₁ + FDRep.GrothendieckGroup.of S.X₃ := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of S.X₂ - .of S.X₁ - .of S.X₃) :
      FDRep.GrothendieckGroup k G) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨S, hS, rfl⟩)
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- Degenerate case: the class of a zero representation vanishes in `R_k(G)`. -/
theorem FDRep.GrothendieckGroup.of_eq_zero_of_isZero {k : Type u} {G : Type v} [Field k]
    [Monoid G] {Z : FDRep k G} (hZ : IsZero Z) : FDRep.GrothendieckGroup.of Z = 0 := by
  have hS : (ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by simp)).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ, mono_f := hZ.mono _, epi_g := hZ.epi _ }
  have h := FDRep.GrothendieckGroup.mk_shortExact _ hS
  have h' : FDRep.GrothendieckGroup.of Z = FDRep.GrothendieckGroup.of Z +
      FDRep.GrothendieckGroup.of Z := h
  simpa using h'

/-- `R_k(G)` is not the zero group: the class of the trivial line `k` is nonzero (it has dimension
`1` under the dimension homomorphism, which is additive on short exact sequences). -/
theorem FDRep.GrothendieckGroup.of_trivial_ne_zero (k : Type) (G : Type) [Field k] [Monoid G] :
    FDRep.GrothendieckGroup.of (FDRep.of (Representation.trivial k G k)) ≠ 0 := by
  intro h
  unfold FDRep.GrothendieckGroup.of FDRep.GrothendieckGroup at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  have hker := (AddSubgroup.closure_le
    (K := (FreeAbelianGroup.lift fun M : FDRep k G => (Module.finrank k M : ℤ)).ker)).2 ?_ h
  · rw [AddMonoidHom.mem_ker, FreeAbelianGroup.lift_apply_of] at hker
    have : Module.finrank k (FDRep.of (Representation.trivial k G k)) = 1 :=
      Module.finrank_self k
    omega
  · rintro x ⟨S, hS, rfl⟩
    have i1 : PreservesFiniteLimits (Action.forget (FGModuleCat k) G) := inferInstance
    have i2 : PreservesFiniteColimits (Action.forget (FGModuleCat k) G) := inferInstance
    have i3 : PreservesFiniteLimits (forget₂ (FGModuleCat k) (ModuleCat k)) := inferInstance
    have i4 : PreservesFiniteColimits (forget₂ (FGModuleCat k) (ModuleCat k)) := inferInstance
    have := comp_preservesFiniteLimits (Action.forget (FGModuleCat k) G)
      (forget₂ (FGModuleCat k) (ModuleCat k))
    have := comp_preservesFiniteColimits (Action.forget (FGModuleCat k) G)
      (forget₂ (FGModuleCat k) (ModuleCat k))
    have hS' := hS.map_of_exact
      (Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k))
    have : Module.Finite k (S.map (Action.forget (FGModuleCat k) G ⋙
      forget₂ (FGModuleCat k) (ModuleCat k))).X₁ := (inferInstance : Module.Finite k S.X₁)
    have : Module.Finite k (S.map (Action.forget (FGModuleCat k) G ⋙
      forget₂ (FGModuleCat k) (ModuleCat k))).X₃ := (inferInstance : Module.Finite k S.X₃)
    have hadd := ModuleCat.free_shortExact_finrank_add hS' rfl rfl
    have hadd' : Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := hadd
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    omega

/-- A concrete nonzero class: `[F₂] ≠ 0` in `R_{F₂}(1)`. -/
theorem FDRep.GrothendieckGroup.of_trivial_zmodTwo_ne_zero :
    FDRep.GrothendieckGroup.of (FDRep.of (Representation.trivial (ZMod 2) Unit (ZMod 2))) ≠ 0 :=
  FDRep.GrothendieckGroup.of_trivial_ne_zero _ _

section Inhabitant

open TopRep ContRepresentation

attribute [local instance] TopRep.hV1 TopRep.hV2 TopRep.hV3 TopRep.hV4 TopRep.hV5

namespace TopRep

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- The contracting homotopy `v ↦ v 1` of the standard resolution: `(d v) 1 = v - d (v 1)`. -/
theorem d_succ_succ_apply_one (X : TopRep k G) (n : ℕ) (v : resolutionX X (n + 2)) :
    (d X (n + 2)).hom v 1 = v - (d X (n + 1)).hom (v 1) := by
  rw [hom_d_succ]
  rfl

/-- Averaging the contracting homotopy: for `G` finite of order invertible in `k`, every invariant
`v` in degree `n + 2` of the resolution with `d v = 0` is `d τ` for an invariant `τ`. -/
theorem exists_mem_invariants_d_eq [Fintype G] (c : k) (hc : c * Fintype.card G = 1)
    (X : TopRep k G) (n : ℕ) (v : resolutionX X (n + 2))
    (hv : v ∈ (resolutionX X (n + 2)).ρ.invariants) (hdv : (d X (n + 2)).hom v = 0) :
    ∃ τ ∈ (resolutionX X (n + 1)).ρ.invariants, (d X (n + 1)).hom τ = v := by
  have h1 : (d X (n + 1)).hom (v 1) = v := by
    have h := d_succ_succ_apply_one X n v
    rw [hdv] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine ⟨c • ∑ g, (resolutionX X (n + 1)).ρ g (v 1), ?_, ?_⟩
  · rw [mem_invariants]
    intro h
    rw [map_smul, map_sum]
    congr 1
    refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun g => ?_
    rw [map_mul]
    rfl
  · rw [map_smul, map_sum]
    simp_rw [ContIntertwiningMap.isIntertwining, h1, (mem_invariants v).1 hv]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul, hc, one_smul]

/-- `H^{n+1}(G, X) = 0` for `G` finite of order invertible in `k`. -/
theorem subsingleton_continuousCohomology_succ [Fintype G] (c : k)
    (hc : c * Fintype.card G = 1) (X : TopRep k G) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) X) := by
  let K := homogeneousCochains X
  let lift : K.cycles (n + 1) ⟶ TopModuleCat.ker (K.d (n + 1) (n + 2)) :=
    (TopModuleCat.isLimitKer _).lift (KernelFork.ofι (K.iCycles (n + 1)) (K.iCycles_d _ _))
  let back : TopModuleCat.ker (K.d (n + 1) (n + 2)) ⟶ K.cycles (n + 1) :=
    K.liftCycles (TopModuleCat.kerι _) (n + 2) (by simp) (TopModuleCat.kerι_comp _)
  have hlb : lift ≫ back = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles (n + 1))]
    simp only [Category.assoc, back, HomologicalComplex.liftCycles_i, Category.id_comp]
    exact (TopModuleCat.isLimitKer _).fac _ WalkingParallelPair.zero
  have hback (w) : back.hom (lift.hom w) = w := by
    rw [← ConcreteCategory.comp_apply, hlb]
    rfl
  have hlift (w) : (lift.hom w).1 = (K.iCycles (n + 1)).hom w := by
    rw [← TopModuleCat.kerι_apply, ← ConcreteCategory.comp_apply]
    exact congr($((TopModuleCat.isLimitKer _).fac (KernelFork.ofι (K.iCycles (n + 1))
      (K.iCycles_d _ _)) WalkingParallelPair.zero).hom w)
  have hepi : Epi (K.toCycles n (n + 1)) := by
    apply ConcreteCategory.epi_of_surjective
    intro z
    have hz : ((K.d (n + 1) (n + 2)).hom ((K.iCycles (n + 1)).hom z)) = 0 := by
      rw [← ConcreteCategory.comp_apply, K.iCycles_d]
      rfl
    have hz' : (d X (n + 2)).hom ((K.iCycles (n + 1)).hom z).1 = 0 := by
      rw [← homogeneousCochains.d_apply]
      exact congrArg Subtype.val hz
    obtain ⟨τ, hτ, hdτ⟩ := exists_mem_invariants_d_eq c hc X n _
      ((K.iCycles (n + 1)).hom z).2 hz'
    refine ⟨⟨τ, hτ⟩, ?_⟩
    rw [← hback z, ← hback (K.toCycles n (n + 1) ⟨τ, hτ⟩)]
    congr 1
    apply Subtype.ext
    rw [hlift, hlift]
    change (K.toCycles n (n + 1) ≫ K.iCycles (n + 1)).hom ⟨τ, hτ⟩ = _
    rw [K.toCycles_i]
    apply Subtype.ext
    exact (homogeneousCochains.d_apply X n _).trans hdτ
  have h0 : K.homologyπ (n + 1) = 0 := by
    rw [← cancel_epi (K.toCycles n (n + 1))]
    simp
  have hZ : IsZero (continuousCohomology (n + 1) X) := IsZero.of_epi_eq_zero _ h0
  refine ⟨fun a b => ?_⟩
  have h (x : continuousCohomology (n + 1) X) : x = 0 := by
    change (𝟙 (continuousCohomology (n + 1) X) : _ ⟶ _).hom x = 0
    rw [hZ.eq_of_src (𝟙 _) 0]
    rfl
  rw [h a, h b]

/-- `Hⁿ(id, f) = 𝟙` when `f` is the identity on the underlying module. -/
theorem map_eq_id_of_eq_id {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k H} (φ : H →ₜ* H) (hφ : φ = ContinuousMonoidHom.id H)
    (f : res (φ : H →* H) X ⟶ X) (hf : ∀ m, f.hom m = m) (n : ℕ) :
    ContinuousCohomology.map φ f n = 𝟙 _ := by
  subst hφ
  obtain rfl : f = 𝟙 X := by
    ext m
    exact hf m
  exact ContinuousCohomology.map_id X n

/-- `H⁰(G, X) = X` for a trivial action. -/
def equivZeroOfTrivial (X : TopRep k G) (h : ∀ g (x : X), X.ρ g x = x) :
    X ≃ₗ[k] continuousCohomology 0 X :=
  (LinearEquiv.ofTop _ (Submodule.eq_top_iff'.2 fun x => (mem_invariants x).2 fun g => h g x)).symm
    ≪≫ₗ (ContinuousCohomology.zeroIso X).toContinuousLinearEquiv.symm.toLinearEquiv

/-- `H⁰(G, X) → X^G` on the class of a `0`-cocycle `σ` is `σ(1)`. -/
theorem zeroIso_hom_homologyπ_apply {X : TopRep k G} (z : (homogeneousCochains X).cycles 0) :
    ((ContinuousCohomology.zeroIso X).hom ((homogeneousCochains X).homologyπ 0 z) : X) =
      ((homogeneousCochains X).iCycles 0 z).1 1 := by
  have h1 : (homogeneousCochains X).isoHomologyπ₀.inv ((homogeneousCochains X).homologyπ 0 z) =
      z := by
    rw [← ConcreteCategory.comp_apply]
    simp
  have h2 := ConcreteCategory.congr_hom (KernelFork.mapOfIsLimit_ι
    (kf := KernelFork.ofι ((homogeneousCochains X).iCycles 0)
      ((homogeneousCochains X).iCycles_d _ _))
    (TopModuleCat.isLimitKer _) (Iso.refl (Arrow.mk ((homogeneousCochains X).d 0 1))).hom) z
  simp only [ConcreteCategory.comp_apply] at h2
  simp only [ContinuousCohomology.zeroIso, Iso.trans_hom, Iso.symm_hom,
    ConcreteCategory.comp_apply, h1]
  change ((ContinuousCohomology.cocycles₀Iso X).hom z).1.1 1 = _
  exact congrArg (fun σ => (σ : (homogeneousCochains X).X 0).1 1) h2

/-- Naturality of `H⁰ ≅ invariants`: under `zeroIso`, `H⁰(φ, f)` is `f` on invariants. -/
theorem zeroIso_hom_map_apply {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (y : continuousCohomology 0 X) :
    ((ContinuousCohomology.zeroIso Y).hom ((ContinuousCohomology.map φ f 0).hom y) : Y) =
      f.hom ((ContinuousCohomology.zeroIso X).hom y : X) := by
  obtain ⟨z, rfl⟩ : ∃ z, (homogeneousCochains X).homologyπ 0 z = y :=
    ⟨((homogeneousCochains X).isoHomologyπ₀.inv) y, by
      rw [← ConcreteCategory.comp_apply]; simp⟩
  have h2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (ContinuousCohomology.cochainsMap φ f) 0) z
  have h3 := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (ContinuousCohomology.cochainsMap φ f) 0) z
  simp only [ConcreteCategory.comp_apply] at h2 h3
  rw [ContinuousCohomology.map, h2, zeroIso_hom_homologyπ_apply, zeroIso_hom_homologyπ_apply, h3,
    ← map_one φ]
  rfl

/-- `equivZeroOfTrivial` followed by `zeroIso` is the identity of `X`. -/
theorem zeroIso_hom_equivZeroOfTrivial (X : TopRep k G) (h : ∀ g (x : X), X.ρ g x = x) (y : X) :
    ((ContinuousCohomology.zeroIso X).hom (equivZeroOfTrivial X h y) : X) = y := by
  change ((ContinuousCohomology.zeroIso X).hom ((ContinuousCohomology.zeroIso X).inv _) : X) = y
  rw [Iso.inv_hom_id_apply]
  rfl

/-- The inverse of `equivZeroOfTrivial` is `zeroIso`. -/
theorem equivZeroOfTrivial_symm_apply (X : TopRep k G) (h : ∀ g (x : X), X.ρ g x = x)
    (w : continuousCohomology 0 X) :
    (equivZeroOfTrivial X h).symm w = ((ContinuousCohomology.zeroIso X).hom w : X) := by
  obtain ⟨y, rfl⟩ := (equivZeroOfTrivial X h).surjective w
  rw [LinearEquiv.symm_apply_apply, zeroIso_hom_equivZeroOfTrivial]

/-- For trivial actions, `H⁰(φ, f)` is `f` under `equivZeroOfTrivial`. -/
theorem map_equivZeroOfTrivial {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : ∀ g (x : X), X.ρ g x = x) (hY : ∀ g (y : Y), Y.ρ g y = y) (x : X) :
    (ContinuousCohomology.map φ f 0).hom (equivZeroOfTrivial X hX x) =
      equivZeroOfTrivial Y hY (f.hom x) := by
  apply (equivZeroOfTrivial Y hY).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivZeroOfTrivial_symm_apply, zeroIso_hom_map_apply,
    zeroIso_hom_equivZeroOfTrivial]

end TopRep

namespace FDRep

/-- For `M : FDRep (ZMod p) (Γ ⧸ Δ)` and `γ ∈ Γ`, the morphism `ρ_M(γ)` from the restriction of
`M` along `δ ↦ γ⁻¹δγ` to `M` (trivial `Δ`-actions, discrete topology). -/
def conjHom {p : ℕ} {Γ : Type} [Group Γ] {Δ : Subgroup Γ} [Δ.Normal] (M : FDRep (ZMod p) (Γ ⧸ Δ))
    (γ : Γ) : TopRep.res (MulAut.conjNormal γ⁻¹).toMonoidHom (M.trivialTopRep Δ) ⟶
      M.trivialTopRep Δ :=
  letI : TopologicalSpace M := ⊥
  haveI : DiscreteTopology M := ⟨rfl⟩
  haveI : ContinuousSMul (ZMod p) M := ⟨continuous_of_discreteTopology⟩
  TopRep.ofHom (ρ := (ContRepresentation.trivial (ZMod p) Δ M).restrict
      (MulAut.conjNormal γ⁻¹).toMonoidHom) (σ := ContRepresentation.trivial (ZMod p) Δ M)
    ⟨⟨M.ρ (γ : Γ ⧸ Δ), continuous_of_discreteTopology⟩,
      fun _ => ContinuousLinearMap.ext fun _ => rfl⟩

namespace AlternatingCohomologyHom

/-- For every `ψ₀` and `M`, `H⁰(Δ, M) = M` as `F_p[Γ/Δ]`-modules: `Δ` acts trivially on `M`, and
`γ` acts on `H⁰` through `ρ_M(γ)` (`cohEquiv` at `r = 0` with `cohEquiv_ρ` and `zeroIso`). -/
theorem exists_cohZero_linearEquiv {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ} [Δ.Normal]
    (ψ : AlternatingCohomologyHom p Γ Δ) (M : FDRep (ZMod p) (Γ ⧸ Δ)) :
    ∃ e : ψ.coh 0 M ≃ₗ[ZMod p] M, ∀ (γ : Γ) (x : ψ.coh 0 M),
      e ((ψ.coh 0 M).ρ (γ : Γ ⧸ Δ) x) = M.ρ (γ : Γ ⧸ Δ) (e x) := by
  have htriv : ∀ g (x : M.trivialTopRep Δ), (M.trivialTopRep Δ).ρ g x = x := fun _ _ => rfl
  refine ⟨(ψ.cohEquiv 0 M).trans (TopRep.equivZeroOfTrivial _ htriv).symm, fun γ x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TopRep.equivZeroOfTrivial_symm_apply,
    TopRep.equivZeroOfTrivial_symm_apply, ψ.cohEquiv_ρ 0 M γ (conjHom M γ) (fun _ => rfl) x]
  exact TopRep.zeroIso_hom_map_apply _ (conjHom M γ) _

/-- The cyclic group `ℤ/3ℤ` (discrete), written multiplicatively. -/
abbrev CyclicThree : Type := Multiplicative (ZMod 3)

/-- `Δ = Γ = ℤ/3ℤ`. -/
abbrev topThree : Subgroup CyclicThree := ⊤

/-- `Δ = ℤ/3ℤ` is finite. -/
local instance fintypeTopThree : Fintype topThree := Fintype.ofFinite _

/-- The zero `F₂[Γ/Δ]`-module. -/
abbrev zeroRep : FDRep (ZMod 2) (CyclicThree ⧸ topThree) :=
  FDRep.of (Representation.trivial (ZMod 2) (CyclicThree ⧸ topThree) PUnit)

/-- `H^r(Δ, M)` for `Δ = ℤ/3ℤ` acting trivially on an `F₂`-vector space `M`: `M`, `0`, `0`. -/
def cohThree : Fin 3 → FDRep (ZMod 2) (CyclicThree ⧸ topThree) →
    FDRep (ZMod 2) (CyclicThree ⧸ topThree)
  | ⟨0, _⟩, M => M
  | ⟨_ + 1, _⟩, _ => zeroRep

/-- `|Δ| = 3` is a unit in `F₂`. -/
theorem card_topThree : (1 : ZMod 2) * Fintype.card topThree = 1 := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => Subgroup.mem_top x))]
  rfl

/-- The identification of `cohThree r M` with `H^r(Δ, M)`; `H¹ = H² = 0` as `3` is prime to `2`. -/
def cohThreeEquiv : (r : Fin 3) → (M : FDRep (ZMod 2) (CyclicThree ⧸ topThree)) →
    cohThree r M ≃ₗ[ZMod 2] continuousCohomology r (M.trivialTopRep topThree)
  | ⟨0, _⟩, M => TopRep.equivZeroOfTrivial (M.trivialTopRep topThree) fun _ _ => rfl
  | ⟨n + 1, h⟩, M =>
    haveI := TopRep.subsingleton_continuousCohomology_succ 1 card_topThree
      (M.trivialTopRep topThree) n
    haveI : Subsingleton (cohThree ⟨n + 1, h⟩ M) := inferInstanceAs (Subsingleton PUnit)
    LinearEquiv.ofSubsingleton _ _

/-- Conjugation by `γ` on the abelian `Δ = ℤ/3ℤ` is the identity. -/
theorem conjNormal_eq_id (γ : CyclicThree) :
    (⟨(MulAut.conjNormal γ⁻¹).toMonoidHom,
      continuous_induced_rng.2 (((continuous_const : Continuous fun _ : topThree => γ⁻¹).mul
        continuous_subtype_val).mul (continuous_const : Continuous fun _ : topThree => γ⁻¹⁻¹))⟩ :
      topThree →ₜ* topThree) = ContinuousMonoidHom.id topThree := by
  refine ContinuousMonoidHom.ext fun δ => Subtype.ext ?_
  change ((MulAut.conjNormal γ⁻¹ δ : topThree) : CyclicThree) = δ
  rw [MulAut.conjNormal_apply, mul_inv_cancel_comm]

/-- DEGENERATE: `ψ₀` for `p = 2` and `Γ = Δ = ℤ/3ℤ` (discrete), so `Γ/Δ = 1` and `R_{F₂}(Γ/Δ)` is
`K₀` of finite `F₂`-vector spaces: `H⁰(Δ, M) = M` and `H¹(Δ, M) = H²(Δ, M) = 0` because `|Δ| = 3`
is a unit in `F₂` (`TopRep.subsingleton_continuousCohomology_succ`), so `ψ₀ = id`; the
`Γ/Δ`-action is never exercised.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
def cyclicThree : AlternatingCohomologyHom 2 CyclicThree topThree where
  coh := cohThree
  cohEquiv := cohThreeEquiv
  cohEquiv_ρ r M γ f hf x := by
    have hγ : (γ : CyclicThree ⧸ topThree) = 1 :=
      QuotientGroup.subsingleton_quotient_top.elim _ _
    simp only [hγ, map_one, Module.End.one_apply] at hf ⊢
    rw [TopRep.map_eq_id_of_eq_id _ (conjNormal_eq_id γ) f hf]
    rfl
  toHom := AddMonoidHom.id _
  toHom_of _ := (sub_add_cancel _ _).symm

/-- The cyclic group `ℤ/6ℤ` (discrete), written multiplicatively. -/
abbrev CyclicSix : Type := Multiplicative (ZMod 6)

/-- `Δ = 2ℤ/6ℤ ⊆ Γ = ℤ/6ℤ`, of order `3`. -/
abbrev orderThree : Subgroup CyclicSix := Subgroup.zpowers (Multiplicative.ofAdd 2)

/-- `Δ = 2ℤ/6ℤ` is finite. -/
local instance fintypeOrderThree : Fintype orderThree := Fintype.ofFinite _

/-- `|Δ| = 3` is a unit in `F₂`. -/
theorem card_orderThree : (1 : ZMod 2) * Fintype.card orderThree = 1 := by
  rw [Fintype.card_eq_nat_card, Nat.card_zpowers,
    orderOf_eq_prime (p := 3) (by decide) (by decide)]
  rfl

/-- `Γ/Δ = ℤ/2ℤ` is not trivial: the class of `1 ∈ ℤ/6ℤ` is not the identity. -/
theorem mk_ofAdd_one_ne_one :
    ((Multiplicative.ofAdd 1 : CyclicSix) : CyclicSix ⧸ orderThree) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
  rintro ⟨n, hn⟩
  have h := congrArg (fun x : CyclicSix => ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)
    (Multiplicative.toAdd x)) hn
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, zsmul_eq_mul, map_mul, map_intCast, map_one] at h
  have h2 : ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) 2 = 0 := by decide
  rw [h2, mul_zero] at h
  exact zero_ne_one h

/-- The zero `F₂[ℤ/2ℤ]`-module. -/
abbrev zeroRepSix : FDRep (ZMod 2) (CyclicSix ⧸ orderThree) :=
  FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) PUnit)

/-- `H^r(Δ, M)` for `Δ = 2ℤ/6ℤ` acting trivially on an `F₂[ℤ/2ℤ]`-module `M`: `M`, `0`, `0`. -/
def cohSix : Fin 3 → FDRep (ZMod 2) (CyclicSix ⧸ orderThree) →
    FDRep (ZMod 2) (CyclicSix ⧸ orderThree)
  | ⟨0, _⟩, M => M
  | ⟨_ + 1, _⟩, _ => zeroRepSix

/-- The identification of `cohSix r M` with `H^r(Δ, M)`; `H¹ = H² = 0` as `3` is prime to `2`. -/
def cohSixEquiv : (r : Fin 3) → (M : FDRep (ZMod 2) (CyclicSix ⧸ orderThree)) →
    cohSix r M ≃ₗ[ZMod 2] continuousCohomology r (M.trivialTopRep orderThree)
  | ⟨0, _⟩, M => TopRep.equivZeroOfTrivial (M.trivialTopRep orderThree) fun _ _ => rfl
  | ⟨n + 1, h⟩, M =>
    haveI := TopRep.subsingleton_continuousCohomology_succ 1 card_orderThree
      (M.trivialTopRep orderThree) n
    haveI : Subsingleton (cohSix ⟨n + 1, h⟩ M) := inferInstanceAs (Subsingleton PUnit)
    LinearEquiv.ofSubsingleton _ _

/-- MODEL: `ψ₀` for `p = 2`, `Γ = ℤ/6ℤ` (discrete) and `Δ = 2ℤ/6ℤ` of order `3`, so
`Γ/Δ = ℤ/2ℤ` (`mk_ofAdd_one_ne_one`): `H⁰(Δ, M) = M` with its own `ρ_M` (the `r = 0` case of
`cohEquiv_ρ` through `ContinuousCohomology.map` against `zeroIso`) and `H¹ = H² = 0` because
`|Δ| = 3` is a unit in `F₂`, so `ψ₀ = id` on `R_{F₂}(ℤ/2ℤ)`.
Catalogue: nt-def-alternating-sum-homomorphism-0-on-the-grothendieck-group-of. -/
def cyclicSix : AlternatingCohomologyHom 2 CyclicSix orderThree where
  coh := cohSix
  cohEquiv := cohSixEquiv
  cohEquiv_ρ r M γ f hf x := by
    obtain ⟨_ | n, h⟩ := r
    · exact (congrArg (TopRep.equivZeroOfTrivial (M.trivialTopRep orderThree) fun _ _ => rfl)
        (hf x)).symm.trans
          (TopRep.map_equivZeroOfTrivial _ f (fun _ _ => rfl) (fun _ _ => rfl) x).symm
    · have := TopRep.subsingleton_continuousCohomology_succ 1 card_orderThree
        (M.trivialTopRep orderThree) n
      exact Subsingleton.elim _ _
  toHom := AddMonoidHom.id _
  toHom_of _ := (sub_add_cancel _ _).symm

/-- The zero module has class `0`. -/
theorem of_zeroRepSix : FDRep.GrothendieckGroup.of zeroRepSix = 0 :=
  FDRep.GrothendieckGroup.of_eq_zero_of_isZero
    ((IsZero.iff_id_eq_zero _).2 (by ext))

/-- The value of `ψ₀` at the model on the trivial line `L = F₂`: `ψ₀[L] = [L] - [0] + [0] = [L]`,
which is nonzero. -/
theorem cyclicSix_toHom_trivialLine :
    cyclicSix.toHom (FDRep.GrothendieckGroup.of
        (FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) (ZMod 2)))) =
      FDRep.GrothendieckGroup.of
        (FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) (ZMod 2))) ∧
    cyclicSix.toHom (FDRep.GrothendieckGroup.of
        (FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) (ZMod 2)))) ≠ 0 := by
  have h : cyclicSix.toHom (FDRep.GrothendieckGroup.of
      (FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) (ZMod 2)))) =
      FDRep.GrothendieckGroup.of
        (FDRep.of (Representation.trivial (ZMod 2) (CyclicSix ⧸ orderThree) (ZMod 2))) := by
    rw [cyclicSix.toHom_of]
    change _ - FDRep.GrothendieckGroup.of zeroRepSix + FDRep.GrothendieckGroup.of zeroRepSix = _
    rw [of_zeroRepSix, sub_zero, add_zero]
    rfl
  exact ⟨h, h ▸ FDRep.GrothendieckGroup.of_trivial_ne_zero _ _⟩

end AlternatingCohomologyHom

end FDRep

end Inhabitant

/-- For the trivial group and `M = ℤ/2`, `H⁰ = ℤ/2` and `H¹ = H² = 0`, so `χ = 2 · 1 / 1`.
-/
theorem TopRep.eulerPoincareCharacteristic_zmodTwo : zmodTwo.eulerPoincareCharacteristic = 2 := by
  have h0 := card_continuousCohomology_zero_of_subsingleton zmodTwo
  have h1 := TopRep.subsingleton_continuousCohomology_succ (1 : ZMod 2) (by simp) zmodTwo 0
  have h2 := TopRep.subsingleton_continuousCohomology_succ (1 : ZMod 2) (by simp) zmodTwo 1
  simp only [TopRep.eulerPoincareCharacteristic, h0, Nat.card_unique]
  norm_num

namespace AlgebraicGeometry.GroupScheme

open scoped MonObj

/-- Over `ℚ` with `p = 3`: `N_{1,3} ≅ N_{4,3/4}`, as `(4, 3/4) = (2^{p-1}·1, 2^{1-p}·3)`
(`u = 2`). -/
theorem OortTateFamily.nonempty_iso_rat_three (N : OortTateFamily ℚ 3) :
    Nonempty (N.group 1 3 (by norm_num) ≅ N.group 4 (3 / 4) (by norm_num)) := by
  rw [N.iso_iff]
  refine ⟨Units.mk0 2 (by norm_num), ?_, ?_⟩ <;> norm_num [Units.val_inv_eq_inv_val]

/-- Over `ℚ` with `p = 3`: `N_{1,3} ≇ N_{2,3/2}`, since `2` is not a square in `ℚ`. -/
theorem OortTateFamily.isEmpty_iso_rat_three (N : OortTateFamily ℚ 3) :
    IsEmpty (N.group 1 3 (by norm_num) ≅ N.group 2 (3 / 2) (by norm_num)) := by
  rw [← not_nonempty_iff, N.iso_iff]
  rintro ⟨u, h, -⟩
  have hq : ((u : ℚ) : ℝ) ^ 2 = 2 := by
    have : (u : ℚ) ^ 2 = 2 := by
      have h' := h.symm
      rwa [mul_one] at h'
    exact_mod_cast this
  apply irrational_sqrt_two
  refine ⟨|(u : ℚ)|, ?_⟩
  rw [← hq, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- The trivial group scheme is not generically split: its generic fibre has one `K`-point,
`ℤ/pℤ` has `p ≥ 2`. -/
theorem not_isGenericallySplit_trivial (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [Fact p.Prime] [NeZero p] :
    ¬ IsGenericallySplit K p (CommGrp.trivial (Over (Spec (.of R)))) := by
  rintro ⟨c⟩
  have hT : IsTerminal ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj
      (CommGrp.trivial (Over (Spec (.of R)))).X) :=
    IsTerminal.isTerminalObj _ _ CartesianMonoidalCategory.isTerminalTensorUnit
  let T : Over (Spec (.of K)) := Over.mk (𝟙 _)
  let x : T.left := (default : PrimeSpectrum K)
  have hne : (LocallyConstant.const T.left (Multiplicative.ofAdd (0 : ZMod p))) ≠
      LocallyConstant.const T.left (Multiplicative.ofAdd 1) := by
    intro h
    have h01 : (0 : ZMod p) ≠ 1 := by
      have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
      exact zero_ne_one
    exact h01 (Multiplicative.ofAdd.injective
      (congrArg (fun φ : LocallyConstant T.left (Multiplicative (ZMod p)) => φ x) h))
  exact hne ((c.equiv T).symm.injective (hT.hom_ext _ _))

/-- Every scheme over `Spec 0 = ∅` is empty. -/
theorem isEmpty_left_punit (X : Over (Spec (.of PUnit.{1}))) : IsEmpty X.left :=
  Function.isEmpty X.hom.base

attribute [local instance] isEmpty_left_punit

/-- Morphisms over `Spec 0 = ∅` are unique. -/
theorem hom_ext_punit {X Y : Over (Spec (.of PUnit.{1}))} (f g : X ⟶ Y) : f = g :=
  Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)

/-- Any two objects over `Spec 0 = ∅` are isomorphic. -/
def isoPUnit (X Y : Over (Spec (.of PUnit.{1}))) : X ≅ Y where
  hom := Over.homMk (isInitialOfIsEmpty.to Y.left) (isInitialOfIsEmpty.hom_ext _ _)
  inv := Over.homMk (isInitialOfIsEmpty.to X.left) (isInitialOfIsEmpty.hom_ext _ _)
  hom_inv_id := hom_ext_punit _ _
  inv_hom_id := hom_ext_punit _ _

/-- The structure morphism of an object over `Spec 0 = ∅` is an isomorphism. -/
theorem isIso_hom_punit (X : Over (Spec (.of PUnit.{1}))) : IsIso X.hom :=
  ⟨⟨isInitialOfIsEmpty.to X.left, isInitialOfIsEmpty.hom_ext _ _, isInitialOfIsEmpty.hom_ext _ _⟩⟩

attribute [local instance] isIso_hom_punit

/-- DEGENERATE: the Oort–Tate family over the zero ring, `p = 2`. `Spec 0` is empty, so every
`N_{a,b}` is the trivial group scheme, every object over `Spec 0` is empty and all are isomorphic;
finite flat of order `2` holds vacuously. It shows the fields are jointly satisfiable only.
Catalogue: nt-con-oort-tate-classification-of-group-schemes-of-order-p. -/
def oortTateFamilyPUnit : OortTateFamily PUnit.{1} 2 where
  group _ _ _ := CommGrp.trivial _
  isFiniteFlatOfOrder _ _ _ :=
    { isCommMonObj := inferInstance
      isFinite := inferInstance
      flat := inferInstance
      locallyOfFinitePresentation := inferInstance
      pos := two_pos
      finrank_eq := fun s => isEmptyElim s }
  coordinateRing _ _ _ := ⟨isoPUnit _ _⟩
  iso_iff _ _ _ _ _ _ :=
    ⟨fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ => ⟨Iso.refl _⟩⟩
  exists_iso _ _ := ⟨0, 0, Subsingleton.elim _ _,
    ⟨CommGrp.mkIso (isoPUnit _ _) (hom_ext_punit _ _) (hom_ext_punit _ _)⟩⟩

/-- The constant group scheme `A_S` carries its constant structure: the representing bijection
`(T ⟶ A_S) ≃ LocallyConstant T A` is multiplicative for the group law it defines. -/
def constantStructureConstant (S : Scheme.{u}) (A : Type u) [CommGroup A] [Finite A] :
    ConstantStructure (constant S A).X A where
  equiv T :=
    { toEquiv := (constantRepresentableBy S A).homEquiv
      map_mul' f g :=
        ((yonedaMonObjIsoOfRepresentableBy (constant S A).X
          (constantFunctor S A ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat)
          (constantRepresentableBy S A)).hom.app (Opposite.op T)).hom.map_mul f g }
  naturality φ x := (constantRepresentableBy S A).homEquiv_comp φ x

open scoped CategoryTheory.Obj in
/-- A constant structure pulls back along any base change `S' ⟶ S`. -/
def ConstantStructure.pullback {S S' : Scheme.{u}} (f : S' ⟶ S) {G : CommGrp (Over S)}
    {A : Type u} [CommGroup A] [Finite A] (c : ConstantStructure G.X A) :
    ConstantStructure ((Over.pullback f).mapCommGrp.obj G).X A where
  equiv T :=
    { toEquiv := ((Over.mapPullbackAdj f).homEquiv T G.X).symm.trans
        (c.equiv ((Over.map f).obj T)).toEquiv
      map_mul' x y := by
        let e : ((Over.map f).obj T ⟶ G.X) ≃ (T ⟶ ((Over.pullback f).mapCommGrp.obj G).X) :=
          (Over.mapPullbackAdj f).homEquiv T G.X
        change c.equiv _ (e.symm (x * y)) = c.equiv _ (e.symm x) * c.equiv _ (e.symm y)
        rw [← map_mul]
        congr 1
        apply e.injective
        have hx : (Over.mapPullbackAdj f).unit.app T ≫ (Over.pullback f).map (e.symm x) = x :=
          ((Over.mapPullbackAdj f).homEquiv_unit _ _ _).symm.trans (e.apply_symm_apply x)
        have hy : (Over.mapPullbackAdj f).unit.app T ≫ (Over.pullback f).map (e.symm y) = y :=
          ((Over.mapPullbackAdj f).homEquiv_unit _ _ _).symm.trans (e.apply_symm_apply y)
        rw [e.apply_symm_apply]
        change x * y =
          (Over.mapPullbackAdj f).unit.app T ≫ (Over.pullback f).map (e.symm x * e.symm y)
        rw [Functor.map_mul, MonObj.comp_mul, hx, hy]
        rfl }
  naturality {T T'} φ x := by
    let e : ∀ T : Over S', ((Over.map f).obj T ⟶ G.X) ≃
        (T ⟶ ((Over.pullback f).mapCommGrp.obj G).X) := fun T =>
      (Over.mapPullbackAdj f).homEquiv T G.X
    change c.equiv _ ((e T').symm (φ ≫ x)) = (c.equiv _ ((e T).symm x)).comap _
    rw [show (e T').symm (φ ≫ x) = (Over.map f).map φ ≫ (e T).symm x from
      (Over.mapPullbackAdj f).homEquiv_naturality_left_symm φ x, c.naturality]
    rfl

/-- The case `a = 1`: the constant group scheme `ℤ/pℤ` over `Spec R` is generically
split, for any `R` with fraction field `K`. -/
theorem isGenericallySplit_constant (R K : Type) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (p : ℕ) [NeZero p] :
    IsGenericallySplit K p (constant (Spec (.of R)) (Multiplicative (ZMod p))) :=
  ⟨(constantStructureConstant _ _).pullback _⟩

/-- At a concrete input, the constant `ℤ/2ℤ` over `Spec ℤ` is generically split
(`K = ℚ`); the trivial group scheme is not (`not_isGenericallySplit_trivial`). -/
theorem isGenericallySplit_constant_int_two :
    IsGenericallySplit ℚ 2 (constant (Spec (.of ℤ)) (Multiplicative (ZMod 2))) :=
  isGenericallySplit_constant ℤ ℚ 2

end AlgebraicGeometry.GroupScheme

