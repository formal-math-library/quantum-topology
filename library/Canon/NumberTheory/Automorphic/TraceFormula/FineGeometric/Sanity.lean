import Canon.NumberTheory.Automorphic.TraceFormula.FineGeometric
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.NumberTheory.Automorphic.TraceFormula.Setup.Sanity
import Canon.AlgebraicGeometry.Group.Unipotent.Sanity

noncomputable section

universe u

open CategoryTheory MeasureTheory IsDedekindDomain NumberField NumberField.AdeleRing
  AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example AlgebraicGroup
  TraceFormula
open Pointwise
open scoped TensorProduct Manifold

namespace TraceFormulaFineGeometricSanity

/-- `1` is a unipotent point of every group functor. -/
theorem isUnipotentPoint_one {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    IsUnipotentPoint G 1 := by
  intro n ρ
  have h1 : Units.val (α := Module.End (CommAlgCat.of K K) (CommAlgCat.of K K ⊗[K] (Fin n → K)))
      ((ρ.app (.of K K)).hom 1) = 1 :=
    congrArg (Units.val (α := Module.End (CommAlgCat.of K K) (CommAlgCat.of K K ⊗[K] (Fin n → K))))
      (map_one (ρ.app (.of K K)).hom)
  exact (show IsNilpotent _ from ⟨1, (pow_one _).trans (sub_eq_zero.mpr h1)⟩)

/-- `𝔾_m(R) = Rˣ` is abelian. -/
theorem gm_comm (R : CommAlgCat.{0} ℚ) (a b : (multiplicativeGroup ℚ).obj R) : a * b = b * a :=
  mul_comm (G := (R : Type)ˣ) a b

/-- In an abelian group, `s⁻¹(d⁻¹ t d) = y⁻¹ s⁻¹ y` forces `t = 1`. -/
theorem eq_one_of_comm {X : Type*} [Group X] (hc : ∀ a b : X, a * b = b * a) {s d t y : X}
    (h : s⁻¹ * (d⁻¹ * t * d) = y⁻¹ * s⁻¹ * y) : t = 1 := by
  have e1 : t = d * (s * (s⁻¹ * (d⁻¹ * t * d))) * d⁻¹ := by group
  have e2 : y⁻¹ * s⁻¹ * y = s⁻¹ := by rw [hc y⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [e1, h, e2]; group

/-- The point `2 ∈ 𝔾_m(ℚ)`. -/
def two : (multiplicativeGroup ℚ).obj (.of ℚ ℚ) := Units.mk0 (2 : ℚ) two_ne_zero

/-- `2 ≠ 1` in `𝔾_m(ℚ)`. -/
theorem two_ne_one : two ≠ 1 := fun h =>
  (by norm_num : (2 : ℚ) ≠ 1) (congrArg (Units.val (α := ℚ)) h)

/-- Every point of the trivial group is `1`. -/
theorem trivialGroup_eq_one {R : CommAlgCat.{0} ℚ} (x : (trivialGroup ℚ).obj R) : x = 1 :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _

/-- `μ₂ ↪ 𝔾_m` over `ℚ`. -/
def mu2ToGm : TraceFormulaSetupSanity.mu2 ⟶ multiplicativeGroup ℚ where
  app R := GrpCat.ofHom (rootsOfUnity 2 R).subtype
  naturality _ _ _ := rfl

/-- `μ₂ ↪ 𝔾_m` is a closed embedding: the image of `O(𝔾_m) → O(μ₂)` contains the universal point
`r` of `μ₂` (`r² = 1`), so by corepresentability it is all of `O(μ₂)`. -/
theorem isClosedEmbedding_mu2ToGm : IsClosedEmbedding mu2ToGm := by
  let Fm := TraceFormulaSetupSanity.mu2 ⋙ forget GrpCat
  let FG := multiplicativeGroup ℚ ⋙ forget GrpCat
  let c := comorphism (Functor.whiskerRight mu2ToGm (forget GrpCat))
  let r : rootsOfUnity 2 Fm.coreprX := Fm.coreprx
  let u : (FG.coreprX : Type)ˣ := FG.coreprx
  have hc : FG.corepresentableBy.homEquiv c = (mu2ToGm.app _).hom Fm.coreprx :=
    FG.corepresentableBy.homEquiv.apply_symm_apply _
  have hc' : FG.corepresentableBy.homEquiv c = FG.map c FG.coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
  have hr : ((r : (Fm.coreprX : Type)ˣ) : Fm.coreprX) = c.hom (u : FG.coreprX) :=
    (congrArg (fun x : (Fm.coreprX : Type)ˣ => (x : Fm.coreprX)) (hc'.symm.trans hc)).symm
  have hsq : ((r : (Fm.coreprX : Type)ˣ) : Fm.coreprX) * (r : (Fm.coreprX : Type)ˣ) = 1 := by
    rw [← Units.val_mul, ← sq, (mem_rootsOfUnity 2 _).1 r.2, Units.val_one]
  let A' := c.hom.range
  have hmem : ((r : (Fm.coreprX : Type)ˣ) : Fm.coreprX) ∈ A' := hr ▸ c.hom.mem_range_self _
  let v : (A' : Type)ˣ := ⟨⟨_, hmem⟩, ⟨_, hmem⟩, Subtype.ext hsq, Subtype.ext hsq⟩
  let ζ : rootsOfUnity 2 A' := ⟨v, (mem_rootsOfUnity 2 _).2 (Units.ext (Subtype.ext
    (by simp only [Units.val_one, sq]; exact hsq)))⟩
  let φ : Fm.coreprX ⟶ CommAlgCat.of ℚ A' := Fm.corepresentableBy.homEquiv.symm ζ
  let incl : CommAlgCat.of ℚ A' ⟶ Fm.coreprX := CommAlgCat.ofHom A'.val
  have hid : φ ≫ incl = 𝟙 _ := by
    apply Fm.corepresentableBy.homEquiv.injective
    have hφ : Fm.corepresentableBy.homEquiv φ = ζ := Equiv.apply_symm_apply _ _
    rw [Functor.CorepresentableBy.homEquiv_comp, hφ]
    exact Subtype.ext (Units.ext rfl)
  intro a
  have ha : incl.hom (φ.hom a) = a := congrArg (fun g => CommAlgCat.Hom.hom g a) hid
  exact ha ▸ (φ.hom a).2

/-- `μ₂` over `ℚ` is linear: `μ₂ ↪ 𝔾_m ≅ GL₁` is a faithful representation on `V = ℚ`. -/
theorem isLinear_mu2 : IsLinear TraceFormulaSetupSanity.mu2 := by
  have hg : IsClosedEmbedding
      (NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic.gmIsoGL ℚ).hom :=
    ReductiveExample.isClosedEmbedding_of_comp_eq_id _ _
      (NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic.gmIsoGL ℚ).hom_inv_id
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    mu2ToGm ≫ (NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic.gmIsoGL ℚ).hom, ?_⟩
  unfold Representation.IsFaithful IsClosedEmbedding
  rw [Functor.whiskerRight_comp, ReductiveExample.comorphism_comp]
  have h := Function.Surjective.comp isClosedEmbedding_mu2ToGm hg
  exact h

/-- `G_1(ℚ) = 1` for `μ₂` over `ℚ`: connected closed subgroups of `μ₂` have trivial `ℚ`-points. -/
theorem connectedCentralizer_mu2_one :
    connectedCentralizer TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ) = ⊥ :=
  eq_bot_iff.2 (iSup_le fun C => iSup_le fun hc => iSup_le fun _ => by
    rintro _ ⟨x, rfl⟩
    exact (Subgroup.mem_bot).2 (TraceFormulaSetupSanity.ι_eq_one_of_isConnected C hc x))

/-- `G_{1,+}(ℚ) = μ₂(ℚ)` (`μ₂` is commutative). -/
theorem centralizerPlus_mu2_one :
    AlgebraicGroup.centralizerPlus TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ) = ⊤ :=
  eq_top_iff.2 fun x _ => Subgroup.mem_centralizer_iff.2 fun h _ =>
    mul_comm (G := ↥(rootsOfUnity 2 ℚ)) h x

/-- `G_1(ℚ) = 1` is normal in `G_{1,+}(ℚ)` for `μ₂` over `ℚ`. -/
theorem normal_connectedCentralizer_mu2_one :
    ((connectedCentralizer TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ)).subgroupOf
      (AlgebraicGroup.centralizerPlus TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ))).Normal := by
  rw [connectedCentralizer_mu2_one, Subgroup.bot_subgroupOf]
  infer_instance

/-- `|μ₂(ℚ)| = 2` (`-1` is a primitive square root of `1`). -/
theorem card_mu2_rat : Nat.card (TraceFormulaSetupSanity.mu2.obj (.of ℚ ℚ)) = 2 :=
  (IsPrimitiveRoot.neg_one 0 (by norm_num) : IsPrimitiveRoot (-1 : ℚ) 2).card_rootsOfUnity

/-- `G(F_S) = X` when `true ∈ S`, `1` otherwise (`S ⊆ Bool`, `X = ℤ`). -/
def boolGS (S : Finset Bool) : Subgroup (Multiplicative ℤ) := if true ∈ S then ⊤ else ⊥

/-- For `boolGS` and `K^S = 1`, `S` is adapted to `Δ = X` exactly when `true ∈ S`. -/
theorem adapted_boolGS_iff (S : Finset Bool) :
    (∃ D ⊆ (boolGS S : Set (Multiplicative ℤ)), (Set.univ : Set (Multiplicative ℤ)) =
      D * ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ))) ↔ true ∈ S := by
  simp only [Subgroup.coe_bot, Set.mul_singleton, mul_one, Set.image_id']
  constructor
  · rintro ⟨D, hD, hΔ⟩
    by_contra h
    have hxD : Multiplicative.ofAdd (1 : ℤ) ∈ D := hΔ ▸ Set.mem_univ _
    have hx := hD hxD
    simp only [boolGS, if_neg h, Subgroup.coe_bot, Set.mem_singleton_iff, ofAdd_eq_one,
      one_ne_zero] at hx
  · intro h
    exact ⟨Set.univ, by simp only [boolGS, if_pos h, Subgroup.coe_top, Set.subset_univ], rfl⟩

/-- `F_S` is not the zero ring: `𝔸^S` is proper, its elements vanish at the archimedean places. -/
theorem nontrivial_sComponent (F : Type u) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Nontrivial (SComponent F S) :=
  Ideal.Quotient.nontrivial_iff.2 fun h => by
    have h1 : (1 : 𝔸[F]) ∈ awayFrom F S := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (α := InfiniteAdeleRing F) (mem_awayFrom.1 h1).1

/-- `F_∅` for `F = ℚ` (that is, `ℝ`) has `0 ≠ 1`. -/
theorem sComponent_rat_zero_ne_one : (0 : SComponent ℚ ∅) ≠ 1 := by
  have := nontrivial_sComponent ℚ ∅
  exact zero_ne_one

/-- `𝔾_m(ℚ) → 𝔾_m(F_S)` is injective. -/
theorem gm_map_injective (S : Finset (HeightOneSpectrum (𝓞 ℚ))) : Function.Injective
    ((multiplicativeGroup ℚ).map (CommAlgCat.ofHom (Algebra.ofId ℚ (SComponent ℚ S)))).hom := by
  have := nontrivial_sComponent ℚ S
  intro a b h
  exact Units.ext ((algebraMap ℚ (SComponent ℚ S)).injective
    (congrArg (Units.val (α := SComponent ℚ S)) h))

section General

variable {F : Type u} [Field F] [NumberField F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
  (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- `(H,S)`-conjugacy is coarser than conjugacy by a `δ ∈ G(F)` whose image lies in `H`. -/
theorem sConjSetoid_of_conj (H : Subgroup (G.obj (.of F (SComponent F S))))
    (a δ : G.obj (.of F F))
    (hδ : (G.map (CommAlgCat.ofHom (Algebra.ofId F (SComponent F S)))).hom δ ∈ H) :
    sConjSetoid G S H a (δ⁻¹ * a * δ) :=
  ⟨_, hδ, by rw [map_mul, map_mul, map_inv]⟩

/-- When `G(F) ↪ G(F_S)`, the `(H,S)`-class of `1` is `{1}`. -/
theorem eq_one_of_sConjSetoid_one
    (hι : Function.Injective (G.map (CommAlgCat.ofHom (Algebra.ofId F (SComponent F S)))).hom)
    {H : Subgroup (G.obj (.of F (SComponent F S)))} {x : G.obj (.of F F)}
    (h : sConjSetoid G S H x 1) : x = 1 := by
  obtain ⟨y, -, hy⟩ := h
  rw [map_one] at hy
  have hx : (G.map (CommAlgCat.ofHom (Algebra.ofId F (SComponent F S)))).hom x = 1 := by
    have e : (G.map (CommAlgCat.ofHom (Algebra.ofId F (SComponent F S)))).hom x =
        y * (y⁻¹ * (G.map (CommAlgCat.ofHom (Algebra.ofId F (SComponent F S)))).hom x * y) *
          y⁻¹ := by group
    rw [e, ← hy]; group
  exact hι (hx.trans (map_one _).symm)

/-- Every class of `(U_H(F))_{H,S}` is represented by a unipotent point. -/
theorem unipotentSClasses_out_isUnipotentPoint (HF : Subgroup (G.obj (.of F F)))
    (HS : Subgroup (G.obj (.of F (SComponent F S)))) (c : UnipotentSClasses G S HF HS) :
    IsUnipotentPoint G (Quotient.out c).1 :=
  (Quotient.out c).2.2

end General

/-- `1` and `2` are not `(𝔾_m, ∅)`-equivalent in `𝔾_m(ℚ)`. -/
theorem not_sConjSetoid_gm_one_two : ¬ sConjSetoid (multiplicativeGroup ℚ) ∅ ⊤ 1 two := by
  rintro ⟨y, -, h⟩
  rw [map_one, mul_one, inv_mul_cancel] at h
  exact two_ne_one (gm_map_injective ∅ (h.trans (map_one _).symm))

/-- The identity class of `(U_{𝔾_m}(ℚ))_{𝔾_m,∅}`. -/
def gmOneClass : UnipotentSClasses (multiplicativeGroup ℚ) ∅ ⊤ ⊤ :=
  Quotient.mk _ ⟨1, Subgroup.one_mem _, isUnipotentPoint_one _⟩

/-- In `(U_{𝔾_m}(ℚ))_{𝔾_m,∅}` the class of `1` is exactly `{1}`. -/
theorem unipotentSClasses_gm_mk_eq_one_iff
    (u : {γ : (multiplicativeGroup ℚ).obj (.of ℚ ℚ) // γ ∈ (⊤ : Subgroup _) ∧
      IsUnipotentPoint (multiplicativeGroup ℚ) γ}) :
    (Quotient.mk _ u : UnipotentSClasses (multiplicativeGroup ℚ) ∅ ⊤ ⊤) = gmOneClass ↔ u.1 = 1 :=
  ⟨fun h => by
    have hr := Quotient.exact h
    exact eq_one_of_sConjSetoid_one _ ∅ (gm_map_injective ∅) hr,
    fun h => congrArg _ (Subtype.ext h)⟩

section General

variable {F : Type u} [Field F] [NumberField F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable] (S : Finset (HeightOneSpectrum (𝓞 F)))

omit [NumberField F] in
/-- Given the normality of `G_σ(F)` in `G_{σ,+}(F)` (so the normal closure in `IotaGroup` is
`G_σ(F)`), `ι^G(σ)` is trivial exactly when `G_{σ,+}(F) = G_σ(F)`. -/
theorem card_iotaGroup_eq_one_iff (σ : G.obj (.of F F))
    (hN : ((connectedCentralizer G σ (.of F F)).subgroupOf
      (centralizerPlus G σ (.of F F))).Normal) :
    Nat.card (IotaGroup G σ) = 1 ↔
      centralizerPlus G σ (.of F F) ≤ connectedCentralizer G σ (.of F F) := by
  unfold IotaGroup
  rw [Subgroup.normalClosure_eq_self, ← Subgroup.index_eq_card, Subgroup.index_eq_one,
    Subgroup.subgroupOf_eq_top]

end General

/-- `|ι(1)| = 1` for the trivial group over `ℚ`. -/
theorem card_iotaGroup_trivialGroup : Nat.card (IotaGroup (trivialGroup ℚ) 1) = 1 := by
  have h : centralizerPlus (trivialGroup ℚ) 1 (.of ℚ ℚ) ≤
      connectedCentralizer (trivialGroup ℚ) 1 (.of ℚ ℚ) :=
    fun x _ => trivialGroup_eq_one x ▸ Subgroup.one_mem _
  exact (card_iotaGroup_eq_one_iff _ 1 (by rw [Subgroup.subgroupOf_eq_top.2 h]; infer_instance)).2 h

/-- `ι(1) = μ₂(ℚ)/1` is nontrivial for the disconnected group `μ₂` over `ℚ`. -/
theorem card_iotaGroup_mu2_ne_one : Nat.card (IotaGroup TraceFormulaSetupSanity.mu2 1) ≠ 1 :=
  fun h => TraceFormulaSetupSanity.negOne_mem_centralizerPlus_not_mem_connectedCentralizer.2
    ((card_iotaGroup_eq_one_iff _ 1 normal_connectedCentralizer_mu2_one).1 h
      TraceFormulaSetupSanity.negOne_mem_centralizerPlus_not_mem_connectedCentralizer.1)

/-- The class of `1` in `(U_{G_1}(ℚ))_{G_1,∅}` for the trivial group. -/
def trivialOneClass : UnipotentSClasses (trivialGroup ℚ) ∅
    (connectedCentralizer (trivialGroup ℚ) 1 (.of ℚ ℚ))
    (connectedCentralizer (trivialGroup ℚ) 1 (.of ℚ (SComponent ℚ ∅))) :=
  Quotient.mk _ ⟨1, Subgroup.one_mem _, isUnipotentPoint_one _⟩

/-- `|ι^{μ₂}(1)| = |μ₂(ℚ)/1| = 2` over `ℚ`. -/
theorem card_iotaGroup_mu2 : Nat.card (IotaGroup TraceFormulaSetupSanity.mu2 1) = 2 := by
  unfold IotaGroup
  rw [connectedCentralizer_mu2_one, Subgroup.bot_subgroupOf, Subgroup.normalClosure_eq_self,
    ← Subgroup.index_eq_card, Subgroup.index_bot, centralizerPlus_mu2_one, Subgroup.card_top,
    card_mu2_rat]

/-- The class of `-1 ∈ G_{1,+}(ℚ) = μ₂(ℚ)` in `ι^{μ₂}(1)`. -/
def mu2NegOneClass : IotaGroup TraceFormulaSetupSanity.mu2 1 :=
  QuotientGroup.mk ⟨TraceFormulaSetupSanity.negOne,
    TraceFormulaSetupSanity.negOne_mem_centralizerPlus_not_mem_connectedCentralizer.1⟩

/-- The group law of `ι^{μ₂}(1)` over `ℚ`: the class of `-1` is not `1`, and its square is `1`. -/
theorem mu2NegOneClass_ne_one_and_sq_eq_one : mu2NegOneClass ≠ 1 ∧ mu2NegOneClass ^ 2 = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold mu2NegOneClass at h
    rw [QuotientGroup.eq_one_iff, connectedCentralizer_mu2_one, Subgroup.bot_subgroupOf,
      Subgroup.normalClosure_eq_self, Subgroup.mem_bot] at h
    apply TraceFormulaSetupSanity.negOne_mem_centralizerPlus_not_mem_connectedCentralizer.2
    rw [show TraceFormulaSetupSanity.negOne = 1 from congrArg Subtype.val h]
    exact Subgroup.one_mem _
  · unfold mu2NegOneClass
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have h2 : (⟨TraceFormulaSetupSanity.negOne,
        TraceFormulaSetupSanity.negOne_mem_centralizerPlus_not_mem_connectedCentralizer.1⟩ :
          ↥(centralizerPlus TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ))) ^ 2 = 1 :=
      Subtype.ext (Subtype.ext ((mem_rootsOfUnity 2 _).1 TraceFormulaSetupSanity.negOne.2))
    rw [h2]
    exact Subgroup.one_mem _

/-- The class of `1` in `(U_{G_1}(ℚ))_{G_1,∅}` for `μ₂`. -/
def mu2OneClass : UnipotentSClasses TraceFormulaSetupSanity.mu2 ∅
    (connectedCentralizer TraceFormulaSetupSanity.mu2 1 (.of ℚ ℚ))
    (connectedCentralizer TraceFormulaSetupSanity.mu2 1 (.of ℚ (SComponent ℚ ∅))) :=
  Quotient.mk _ ⟨1, Subgroup.one_mem _, isUnipotentPoint_one _⟩

section UnipotentDistribution

open AutomorphicForm

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} {b : P.Base}

/-- The simple roots take any given values at some point. -/
theorem exists_root_apply_eq (y : b.support → ℝ) :
    ∃ T : N, ∀ α : b.support, P.toLinearMap (P.root α.1) T = y α := by
  have hli : LinearIndependent ℝ fun α : b.support => P.root α := b.linearIndepOn_root
  obtain ⟨g, hg⟩ := ((Module.Basis.span hli).constr ℝ y).exists_extend
  obtain ⟨T, hT⟩ := (LinearMap.IsPerfPair.bijective_right P.toLinearMap).2 g
  refine ⟨T, fun α => ?_⟩
  have h1 := DFunLike.congr_fun hg (Module.Basis.span hli α)
  rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
    Module.Basis.span_apply] at h1
  rw [← h1, ← hT]
  rfl

/-- The polynomial, and with it `J_unip(f)`, is unique. -/
theorem unipotentDistribution_unique {F : Type u} [Field F] [NumberField F]
    {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {X : Type*} [Group X] [MeasurableSpace X]
    {i : G.obj (.of F F) →* X} {H₀ : X → N} {Pℚ Mℚ Nu : Set b.support → Subgroup X} {f : X → ℂ}
    {dn : ∀ Θ, Measure (Nu Θ)} {dx : Measure X} {hK hH}
    (e e' : RegularPolynomialExtension b (classTruncatedDistribution b H₀ Pℚ Mℚ Nu
      (i '' {γ | IsUnipotentPoint G γ}) f dn dx hK hH)) (T₀ : N) :
    unipotentDistribution G i e T₀ = unipotentDistribution G i e' T₀ := by
  obtain ⟨d, hd⟩ := e.eventually_eq
  obtain ⟨d', hd'⟩ := e'.eventually_eq
  have h : e.poly = e'.poly := by
    refine MvPolynomial.funext_set (fun _ => (fun r : ℝ => (r : ℂ)) '' Set.Ioi (max d d'))
      (fun _ => (Set.Ioi_infinite _).image Complex.ofReal_injective.injOn) fun x hx => ?_
    choose y hy hxy using fun α => hx α trivial
    obtain ⟨T, hT⟩ := exists_root_apply_eq y
    have hx' : x = fun α => ((P.toLinearMap (P.root α.1) T : ℝ) : ℂ) :=
      funext fun α => by rw [hT, ← hxy]
    rw [hx', hd T fun α => by rw [hT]; exact (le_max_left _ _).trans_lt (hy α),
      hd' T fun α => by rw [hT]; exact (le_max_right _ _).trans_lt (hy α)]
  unfold unipotentDistribution RegularPolynomialExtension.value
  rw [h]

/-- `J_unip(f)` vanishes if `f` vanishes on the conjugates of all products of a unipotent element of
`G(F)` and an element of a group `N_P(𝔸)`.
Catalogue: nt-not-the-distribution-j-unip-f. -/
theorem unipotentDistribution_eq_zero {F : Type u} [Field F] [NumberField F]
    {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {X : Type*} [Group X] [MeasurableSpace X]
    {i : G.obj (.of F F) →* X} {H₀ : X → N} {Pℚ Mℚ Nu : Set b.support → Subgroup X} {f : X → ℂ}
    {dn : ∀ Θ, Measure (Nu Θ)} {dx : Measure X} {hK hH}
    (hf : ∀ γ, IsUnipotentPoint G γ → ∀ Θ, ∀ n : Nu Θ, ∀ x, f (x⁻¹ * i γ * n * x) = 0)
    (e : RegularPolynomialExtension b (classTruncatedDistribution b H₀ Pℚ Mℚ Nu
      (i '' {γ | IsUnipotentPoint G γ}) f dn dx hK hH)) (T₀ : N) :
    unipotentDistribution G i e T₀ = 0 := by
  have h0 : ∀ Θ x, parabolicClassKernel (Nu Θ) (Mℚ Θ) (dn Θ) (i '' {γ | IsUnipotentPoint G γ}) f
      x x = 0 := by
    intro Θ x
    refine (tsum_congr fun γ => ?_).trans tsum_zero
    obtain ⟨γ', hγ', h⟩ := γ.2
    simp only [← h, hf γ' hγ' Θ, integral_zero]
  have h1 : ∀ T, classTruncatedDistribution b H₀ Pℚ Mℚ Nu (i '' {γ | IsUnipotentPoint G γ}) f dn dx
      hK hH T = 0 := by
    intro T
    refine (integral_congr_ae (g := fun _ => 0) (Filter.Eventually.of_forall fun x => ?_)).trans
      (integral_zero X ℂ)
    refine Finset.sum_eq_zero fun Θ _ => mul_eq_zero_of_right _ ?_
    refine (tsum_congr fun δ => ?_).trans tsum_zero
    induction δ using Quotient.inductionOn with
    | h δ => exact mul_eq_zero_of_left (h0 Θ _) _
  let e' : RegularPolynomialExtension b (classTruncatedDistribution b H₀ Pℚ Mℚ Nu
      (i '' {γ | IsUnipotentPoint G γ}) f dn dx hK hH) :=
    { poly := 0
      eventually_eq := ⟨0, fun T _ => by rw [map_zero, h1]⟩ }
  rw [unipotentDistribution_unique e e']
  exact map_zero _

end UnipotentDistribution

/-! ### The cusp of `GL(2)`

In this model the height `α(H₀(x))` of a point `x` runs over the real numbers from `1` on, all
groups of rational points are trivial, and `f = 1`. -/

namespace CuspModel

open AutomorphicForm Matrix.GeneralLinearGroup

/-- The simple root of `GL(2)`. -/
def simpleRoot : (standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

theorem eq_simpleRoot (i : (standardBase 2).support) : i = simpleRoot := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, hi⟩ := i
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Subtype.ext
  apply Subtype.ext
  fin_cases a <;> fin_cases c <;> simp_all [simpleRoot]

local instance : Unique (standardBase 2).support := ⟨⟨simpleRoot⟩, eq_simpleRoot⟩

local instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)

/-- The point `H₀(x)` with the difference `x` of its two coordinates. -/
def height (x : Multiplicative ℝ) : Fin 2 → ℝ := ![x.toAdd / 2, -(x.toAdd / 2)]

/-- The Lebesgue measure on the heights from `1` on. -/
def cuspMeasure : Measure (Multiplicative ℝ) := (volume.restrict (Set.Ici (1 : ℝ)) : Measure ℝ)

/-- The trivial groups of rational points. -/
abbrev trivialPoints (_ : Set (standardBase 2).support) : Subgroup (Multiplicative ℝ) := ⊥

/-- The point mass at `1`. -/
def pointMass (Θ : Set (standardBase 2).support) : Measure (trivialPoints Θ) := Measure.dirac 1

theorem mul_eq_self (Θ : Set (standardBase 2).support) :
    ∀ p ∈ trivialPoints Θ, ∀ y : Multiplicative ℝ, p * y = y := fun p hp y => by
  rw [Subgroup.mem_bot.1 hp, one_mul]

theorem parabolicClassKernel_eq (Θ : Set (standardBase 2).support) (x y : Multiplicative ℝ) :
    parabolicClassKernel (trivialPoints Θ) (trivialPoints Θ) (pointMass Θ) {1} (fun _ => 1) x y =
      1 := by
  have : Unique {γ : trivialPoints Θ // (γ : Multiplicative ℝ) ∈ ({1} : Set (Multiplicative ℝ))} :=
    ⟨⟨⟨1, rfl⟩⟩, fun γ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [parabolicClassKernel, tsum_eq_single default fun b hb => (hb (Subsingleton.elim _ _)).elim]
  simp [pointMass]

theorem inv_default {n : Type*} [Unique n] [Fintype n] (d : DecidableEq n) (A : Matrix n n ℝ) :
    A⁻¹ default default = (A default default)⁻¹ := by
  rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv']

theorem fundamentalWeight_apply (H : Fin 2 → ℝ) (i : (standardBase 2).support) :
    (rootPairing 2).toLinearMap ((standardBase 2).rootSpanFundamentalWeight i) H =
      (H 0 - H 1) / 2 := by
  obtain rfl : i = default := Subsingleton.elim _ _
  have h3 : (standardBase 2).rootSpanFundamentalWeight default =
      (2 : ℝ)⁻¹ • (rootPairing 2).root simpleRoot := by
    rw [RootPairing.Base.rootSpanFundamentalWeight, Fintype.sum_unique, inv_default _ _,
      (standardBase 2).cartanMatrixIn_apply_same ℝ]
    rfl
  rw [h3, map_smul]
  change (2 : ℝ)⁻¹ * (H 0 - H 1) = _
  ring

/-- The truncated kernel is `1` on the heights up to `α(T)`, and `0` above. -/
theorem classTruncatedKernel_eq (T : Fin 2 → ℝ) (x : Multiplicative ℝ) (hK hH) :
    classTruncatedKernel (standardBase 2) height trivialPoints trivialPoints trivialPoints {1}
        (fun _ => 1) pointMass hK hH T x =
      (Set.Iic (T 0 - T 1)).indicator (fun _ => (1 : ℂ)) x.toAdd := by
  classical
  have hu : ∀ (S : Subgroup (trivialPoints Set.univ)) (g : Quotient (QuotientGroup.rightRel S) → ℂ),
      ∑' δ, g δ = g (Quotient.mk _ 1) := fun S g =>
    tsum_eq_single _ fun b hb => (hb (by
      induction b using Quotient.inductionOn with
      | h a => exact congrArg _ (Subsingleton.elim _ _))).elim
  rw [classTruncatedKernel, truncatedKernel,
    Fintype.sum_eq_add ∅ Set.univ Set.empty_ne_univ fun Θ h =>
      ((Subsingleton.eq_univ_of_nonempty (Set.nonempty_iff_ne_empty.2 h.1)) |> h.2).elim]
  simp only [hu, Quotient.lift_mk, parabolicClassKernel_eq, one_mul, OneMemClass.coe_one]
  have p0 : (standardBase 2).parabolicProjection ∅ = 1 := by
    simp [RootPairing.Base.parabolicProjection]
  have c1 : ∀ H, (standardBase 2).corootConeIndicator Set.univ H = 1 := fun H => by
    rw [RootPairing.Base.corootConeIndicator, if_pos fun i => (i.2 trivial).elim]
  have c0 : ∀ H : Fin 2 → ℝ,
      (standardBase 2).corootConeIndicator ∅ H = if 0 < H 0 - H 1 then 1 else 0 := by
    intro H
    rw [RootPairing.Base.corootConeIndicator]
    by_cases hH : 0 < H 0 - H 1
    · rw [if_pos hH, if_pos fun i => by rw [fundamentalWeight_apply]; linarith]
    · rw [if_neg hH, if_neg fun h => hH ?_]
      have := h ⟨simpleRoot, id⟩
      rw [fundamentalWeight_apply] at this
      linarith
  have hx : (height x - T) 0 - (height x - T) 1 = x.toAdd - (T 0 - T 1) := by
    simp [height]
    ring
  rw [p0, c1, c0, Module.End.one_apply, hx, Set.compl_empty, Set.compl_univ, Set.ncard_univ,
    Nat.card_unique, Set.ncard_empty, Set.indicator_apply]
  by_cases h : x.toAdd ≤ T 0 - T 1
  · rw [if_neg (by linarith), if_pos (show x.toAdd ∈ Set.Iic _ from h)]
    simp
  · rw [if_pos (by linarith), if_neg (show x.toAdd ∉ Set.Iic _ from h)]
    simp

/-- The integral of the truncated kernel is `α(T) - 1` if this number is positive, and `0`
otherwise. -/
theorem classTruncatedDistribution_eq (T : Fin 2 → ℝ) (hK hH) :
    classTruncatedDistribution (standardBase 2) height trivialPoints trivialPoints trivialPoints {1}
      (fun _ => 1) pointMass cuspMeasure hK hH T = (max (T 0 - T 1 - 1) 0 : ℝ) := by
  rw [classTruncatedDistribution]
  simp only [classTruncatedKernel_eq]
  change ∫ x : ℝ, (Set.Iic (T 0 - T 1)).indicator (fun _ => (1 : ℂ)) x
    ∂(volume.restrict (Set.Ici (1 : ℝ))) = _
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ici, setIntegral_const, Real.volume_real_Icc]
  simp

/-- The image of the unipotent elements under the trivial homomorphism. -/
theorem image_unipotent {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    (1 : G.obj (.of F F) →* Multiplicative ℝ) '' {γ | IsUnipotentPoint G γ} = {1} :=
  Set.Nonempty.image_const ⟨1, isUnipotentPoint_one G⟩ 1

/-- For regular `T` the integral of the truncated kernel is the polynomial `α(T) - 1`, and its value
at `0` is `J_unip(f) = -1`. This is neither the integral of the truncated kernel for any `T`, which
is not negative, nor that of the kernel itself, which diverges. -/
theorem unipotentDistribution_cusp {F : Type u} [Field F] [NumberField F]
    (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) (hK hH)
    (e : RegularPolynomialExtension (standardBase 2) (classTruncatedDistribution (standardBase 2)
      height trivialPoints trivialPoints trivialPoints
      ((1 : G.obj (.of F F) →* Multiplicative ℝ) '' {γ | IsUnipotentPoint G γ}) (fun _ => 1)
      pointMass cuspMeasure hK hH)) :
    unipotentDistribution G 1 e 0 = -1 := by
  let e' : RegularPolynomialExtension (standardBase 2) (classTruncatedDistribution (standardBase 2)
      height trivialPoints trivialPoints trivialPoints
      ((1 : G.obj (.of F F) →* Multiplicative ℝ) '' {γ | IsUnipotentPoint G γ}) (fun _ => 1)
      pointMass cuspMeasure hK hH) :=
    { poly := MvPolynomial.X simpleRoot - 1
      eventually_eq := ⟨1, fun T hT => by
        have h : 1 < T 0 - T 1 := hT simpleRoot
        simp only [image_unipotent]
        rw [classTruncatedDistribution_eq, max_eq_left (by linarith), map_sub, MvPolynomial.eval_X,
          map_one]
        change ((T 0 - T 1 : ℝ) : ℂ) - 1 = _
        push_cast
        ring⟩ }
  rw [unipotentDistribution_unique e e']
  simp [unipotentDistribution, RegularPolynomialExtension.value, e']

end CuspModel

/-- Descent with one `R`, `|W₀^{M_R}| = 1`, `|W₀^{G_σ}| = 2`, `J = id`, `Φ = 6`, `Y` a
point, trivial `G`: `|ι|⁻¹ · (1/2) · 6 = 3`. -/
theorem descentExpansion_trivialGroup :
    descentExpansion (trivialGroup ℚ) 1 (D := fun _ : Unit => ℂ) (Measure.dirac ()) (fun _ => 1) 2
      (fun _ z => z) (fun _ _ => 6) = 3 := by
  unfold descentExpansion
  rw [card_iotaGroup_trivialGroup, integral_dirac, Finset.univ_unique, Finset.sum_singleton]
  norm_num

/-- The factor `|ι(σ)|⁻¹` is present: for `μ₂` (`ι(1) ≠ 1`) descent does not return the integral. -/
theorem descentExpansion_mu2_ne :
    descentExpansion TraceFormulaSetupSanity.mu2 1 (D := fun _ : Unit => ℂ) (Measure.dirac ())
      (fun _ => 1) 1 (fun _ z => z) (fun _ _ => 3) ≠ 3 := by
  unfold descentExpansion
  rw [integral_dirac, Finset.univ_unique, Finset.sum_singleton]
  intro h
  simp only [Nat.cast_one, div_one, one_mul] at h
  rcases eq_or_ne (Nat.card (IotaGroup TraceFormulaSetupSanity.mu2 1) : ℂ) 0 with h0 | h0
  · rw [h0, div_zero] at h; norm_num at h
  · rw [div_eq_iff h0] at h
    apply card_iotaGroup_mu2_ne_one
    exact_mod_cast (by linear_combination (-1 / 3 : ℂ) * h :
      (Nat.card (IotaGroup TraceFormulaSetupSanity.mu2 1) : ℂ) = 1)

section Extension

variable {Ginf GS GSc : Type*} [Group GSc] {A₁ : Set (Ginf × (GS × GSc))}
  {K : Subgroup GSc} (hA : ∀ x y z, z ∈ K → (x, (y, z)) ∈ A₁ → (x, y) ∈ sNormOne A₁)

/-- `fχ_S = f` on `G(F_S)¹ × {1}`. -/
theorem sIndicatorExtension_apply_one (f : sNormOne A₁ → ℂ) (x : Ginf) (y : GS)
    (hp : (x, (y, (1 : GSc))) ∈ A₁) :
    sIndicatorExtension A₁ K hA f ⟨(x, (y, 1)), hp⟩ = f ⟨(x, y), hp⟩ :=
  dif_pos K.one_mem

/-- `fχ_S` vanishes off `G(F_S) × K^S`. -/
theorem sIndicatorExtension_apply_of_not_mem (f : sNormOne A₁ → ℂ) (p : A₁) (hp : p.1.2.2 ∉ K) :
    sIndicatorExtension A₁ K hA f p = 0 :=
  dif_neg hp

/-- `f ↦ fχ_S` is injective. -/
theorem sIndicatorExtension_injective : Function.Injective (sIndicatorExtension A₁ K hA) := by
  intro f g h
  funext q
  have e := sIndicatorExtension_apply_one hA f q.1.1 q.1.2 q.2
  have e' := sIndicatorExtension_apply_one hA g q.1.1 q.1.2 q.2
  exact e.symm.trans ((congrFun h _).trans e')

end Extension

/-- `G(F_S)¹` is the slice over `1`, not the projection: for
`A₁ = {x = 0} ∪ {z ≠ 1} ⊆ ℝ × (1 × ℤ)`, `G(F_S)¹ = {x = 0}`. -/
theorem sNormOne_example :
    sNormOne {p : ℝ × (Unit × Multiplicative ℤ) | p.1 = 0 ∨ p.2.2 ≠ 1} = {p | p.1 = 0} := by
  ext ⟨x, y⟩
  simp only [sNormOne, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, or_false]

/-- `(5·χ_S)(0, 1) = 5` for `A₁ = G(𝔸)`, `K^S = 1`. -/
theorem sIndicatorExtension_example :
    sIndicatorExtension (Set.univ : Set (ℝ × (Unit × Multiplicative ℤ))) ⊥
      (fun _ _ _ _ _ => trivial) (fun _ => 5) ⟨(0, ((), 1)), trivial⟩ = 5 :=
  sIndicatorExtension_apply_one (A₁ := Set.univ) (K := ⊥) (fun _ _ _ _ _ => trivial) _ 0 ()
    trivial

section Spaces

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [TopologicalSpace Ginf] [ChartedSpace H Ginf]
  {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] (A₁ : Set (Ginf × Gfin))

/-- `C_∅^∞ = 0`. -/
theorem supportedIn_empty : supportedIn 𝓜 A₁ ∅ = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 (funext fun x => ?_)
  exact congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hf).2) ⟨x, Set.notMem_empty x⟩

/-- `C_{G(𝔸)¹}^∞ = C_c^∞(G(𝔸)¹)`. -/
theorem supportedIn_univ :
    supportedIn 𝓜 A₁ Set.univ = normOneSmoothCompactSupport 𝓜 Ginf Gfin A₁ :=
  inf_eq_left.2 fun _ _ => LinearMap.mem_ker.2 (funext fun x => absurd (Set.mem_univ x.1) x.2)

/-- `C_Δ^∞` grows with `Δ`. -/
theorem supportedIn_mono {Δ Δ' : Set A₁} (h : Δ ⊆ Δ') : supportedIn 𝓜 A₁ Δ ≤ supportedIn 𝓜 A₁ Δ' :=
  fun _ hf => Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hf).1, LinearMap.mem_ker.2 (funext fun x =>
    congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hf).2) ⟨x.1, fun hx => x.2 (h hx)⟩)⟩

/-- `C_N^∞` grows with `N`. -/
theorem heightSupported_mono (ht : Ginf × Gfin → ℝ) {N N' : ℝ} (h : N ≤ N') :
    heightSupported 𝓜 A₁ ht N ≤ heightSupported 𝓜 A₁ ht N' :=
  supportedIn_mono 𝓜 A₁ fun _ hx => le_trans hx h

/-- For the constant height `1`, `C_0^∞ = C_c^∞(G(𝔸)¹)`. -/
theorem heightSupported_one_zero :
    heightSupported 𝓜 A₁ (fun _ => 1) 0 = normOneSmoothCompactSupport 𝓜 Ginf Gfin A₁ := by
  unfold heightSupported
  rw [← supportedIn_univ 𝓜 A₁]
  congr 1
  exact Set.eq_univ_of_forall fun _ => by simp only [Set.mem_ofPred_eq, Real.log_one, le_refl]

/-- For the constant height `1`, `Δ_{-1} = ∅` (`log 1 = 0 > -1`), so `C_{-1}^∞ = 0`. -/
theorem heightSupported_one_neg_one : heightSupported 𝓜 A₁ (fun _ => 1) (-1) = ⊥ := by
  unfold heightSupported
  rw [← supportedIn_empty 𝓜 A₁]
  congr 1
  exact Set.eq_empty_iff_forall_notMem.2 fun _ (h : Real.log 1 ≤ -1) => by
    rw [Real.log_one] at h
    norm_num at h

end Spaces

section SSpaces

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {Ginf : Type*} [TopologicalSpace Ginf] [ChartedSpace H Ginf]
  {GS GSc : Type*} [Group GS] [TopologicalSpace GS] [Group GSc] [TopologicalSpace GSc]
  (A₁ : Set (Ginf × (GS × GSc))) (K : Subgroup GSc)
  (hA : ∀ x y z, z ∈ K → (x, (y, z)) ∈ A₁ → (x, y) ∈ sNormOne A₁)

omit [TopologicalSpace GSc] in
/-- Every function in `C_c^∞(G(F_S)¹)` vanishes off `G(F_S) × K^S`. -/
theorem sTestFunctions_apply_of_not_mem {g : A₁ → ℂ} (hg : g ∈ sTestFunctions 𝓜 A₁ K hA)
    (p : A₁) (hp : p.1.2.2 ∉ K) : g p = 0 := by
  obtain ⟨f, -, rfl⟩ := hg
  exact sIndicatorExtension_apply_of_not_mem hA f p hp

/-- `C_∅^∞(G(F_S)¹) = 0`. -/
theorem sSupportedIn_empty : sSupportedIn 𝓜 A₁ K hA ∅ = ⊥ := by
  rw [sSupportedIn, supportedIn_empty, bot_inf_eq]

/-- `C_Δ^∞(G(F_S)¹) ⊆ C_c^∞(G(F_S)¹)`. -/
theorem sSupportedIn_le_sTestFunctions (Δ : Set A₁) :
    sSupportedIn 𝓜 A₁ K hA Δ ≤ sTestFunctions 𝓜 A₁ K hA :=
  inf_le_right

omit [TopologicalSpace GSc] in
/-- `f ↦ fχ_S` lands in `C_c^∞(G(F_S)¹)`: `fχ_S ∈ sTestFunctions` for `f ∈ C_c^∞(G(F_S)¹)`. -/
theorem sIndicatorExtension_mem_sTestFunctions {f : sNormOne A₁ → ℂ}
    (hf : f ∈ normOneSmoothCompactSupport 𝓜 Ginf GS (sNormOne A₁)) :
    sIndicatorExtension A₁ K hA f ∈ sTestFunctions 𝓜 A₁ K hA :=
  Submodule.mem_map_of_mem hf

/-- `C_{G(𝔸)¹}^∞(G(F_S)¹) = C_c^∞(G(𝔸)¹) ∩ C_c^∞(G(F_S)¹)`. -/
theorem sSupportedIn_univ :
    sSupportedIn 𝓜 A₁ K hA Set.univ =
      normOneSmoothCompactSupport 𝓜 Ginf (GS × GSc) A₁ ⊓ sTestFunctions 𝓜 A₁ K hA := by
  rw [sSupportedIn, supportedIn_univ]

end SSpaces

/-- The constant `5` on `G(𝔸) = ℝ × (1 × ℤ)` is not in `C_c^∞(G(F_S)¹)` for `K^S = 1`. -/
theorem const_not_mem_sTestFunctions :
    ((fun _ => 5) : ↥(Set.univ : Set (ℝ × (Unit × Multiplicative ℤ))) → ℂ) ∉
      sTestFunctions 𝓘(ℝ, ℝ) Set.univ ⊥ (fun _ _ _ _ _ => trivial) := fun h => by
  have := sTestFunctions_apply_of_not_mem 𝓘(ℝ, ℝ) _ _ _ h
    ⟨(0, ((), Multiplicative.ofAdd 1)), trivial⟩
    (by simp only [Subgroup.mem_bot, ofAdd_eq_one, one_ne_zero, not_false_eq_true])
  norm_num at this

/-- `G(𝔸)¹ = {0} × (1 × 1) ⊆ ℝ × (1 × 1)`, so `G(F_S)¹ = {0} × 1`. -/
abbrev sliceSet : Set (ℝ × (Unit × Unit)) := {0} ×ˢ Set.univ

/-- `hA` for `sliceSet`, `K^S = 1`. -/
theorem sliceSet_hA : ∀ x y z, z ∈ (⊤ : Subgroup Unit) → (x, (y, z)) ∈ sliceSet →
    (x, y) ∈ sNormOne sliceSet := fun x y _ _ h =>
  show (x, (y, (1 : Unit))) ∈ sliceSet from Set.mk_mem_prod (Set.mem_prod.1 h).1 trivial

/-- `C_c^∞(G(F_S)¹) ≠ 0`. On `G(𝔸)¹ = {0} × (1 × 1)`, `1·χ_S` (from the test function `1` on
`G(F_S)¹ = {0} × 1`) lies in `C_c^∞(G(F_S)¹)` and is nonzero (`1` at `(0, (1, 1))`). -/
theorem one_sIndicatorExtension_mem_sTestFunctions :
    sIndicatorExtension sliceSet ⊤ sliceSet_hA (fun _ => 1) ∈
        sTestFunctions 𝓘(ℝ, ℝ) sliceSet ⊤ sliceSet_hA ∧
      sIndicatorExtension sliceSet ⊤ sliceSet_hA (fun _ => 1) ≠ 0 := by
  refine ⟨sIndicatorExtension_mem_sTestFunctions 𝓘(ℝ, ℝ) sliceSet ⊤ sliceSet_hA
    TraceFormulaSetupSanity.one_mem_normOneSmoothCompactSupport, fun h => ?_⟩
  have e := sIndicatorExtension_apply_one sliceSet_hA (fun _ => 1) 0 ()
    (Set.mk_mem_prod rfl trivial)
  rw [h] at e
  exact zero_ne_one e

/-- `S_Δ⁰ ⊆ S` for every `S` adapted to `Δ`. -/
theorem minimalAdaptedSet_subset {X ι : Type*} [Group X] (GS KS : Finset ι → Subgroup X)
    {Δ : Set X} {S : Finset ι} (hS : ∃ D ⊆ (GS S : Set X), Δ = D * (KS S : Set X)) :
    minimalAdaptedSet GS KS Δ ⊆ S :=
  Set.iInter₂_subset S hS

/-- With `G(F_S) = X` and `K^S = 1` for every `S`, every `Δ` is adapted to `∅`:
`S_Δ⁰ = ∅`. -/
theorem minimalAdaptedSet_example :
    minimalAdaptedSet (X := Multiplicative ℤ) (ι := ℕ) (fun _ => ⊤) (fun _ => ⊥) {1} = ∅ :=
  Set.subset_empty_iff.1 (by
    simpa only [Finset.coe_empty] using minimalAdaptedSet_subset (X := Multiplicative ℤ)
      (fun _ => ⊤) (fun _ => ⊥) (Δ := {1}) (S := ∅)
      ⟨{1}, by simp only [Subgroup.coe_top, Set.subset_univ],
        by simp only [Subgroup.coe_bot, Set.singleton_mul_singleton, mul_one]⟩)

/-- With `G(F_S) = X` exactly when `true ∈ S` and `K^S = 1`, the `S` adapted to `Δ = X` are
those containing `true`, so `S_Δ⁰ = {true}` (neither `∅` nor the fallback `univ`). -/
theorem minimalAdaptedSet_bool :
    minimalAdaptedSet boolGS (fun _ => ⊥) (Set.univ : Set (Multiplicative ℤ)) = {true} := by
  ext i
  simp only [minimalAdaptedSet, Set.mem_iInter, adapted_boolGS_iff, Finset.mem_coe,
    Set.mem_singleton_iff]
  exact ⟨fun h => Finset.mem_singleton.1 (h {true} (Finset.mem_singleton_self _)),
    fun hi S hS => hi ▸ hS⟩

end TraceFormulaFineGeometricSanity

end
