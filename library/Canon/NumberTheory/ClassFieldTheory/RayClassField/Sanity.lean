import Canon.NumberTheory.ClassFieldTheory.RayClassField
import Canon.NumberTheory.ClassFieldTheory.IdeleNorm.Sanity
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField
open scoped commutatorElement

section MaximalAbelianSubextension

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Degenerate case: if `Gal(L/K)` is commutative, then `L' = L`.
Catalogue: nt-con-maximal-abelian-subextension. -/
theorem maximalAbelianSubextension_eq_top_of_comm (h : ∀ σ τ : Gal(L/K), σ * τ = τ * σ) :
    maximalAbelianSubextension K L = ⊤ := by
  have hc : commutator Gal(L/K) = ⊥ := by
    refine le_bot_iff.1 (Subgroup.commutator_le.2 fun σ _ τ _ => ?_)
    rw [commutatorElement_eq_one_iff_mul_comm.2 (h σ τ)]
    exact Subgroup.one_mem _
  rw [maximalAbelianSubextension, hc, IntermediateField.fixedField_bot]

/-- Characterisation: every subextension `E ⊆ L` normal over `K` with commutative `Gal(E/K)` lies in
`L'`.
Catalogue: nt-con-maximal-abelian-subextension. -/
theorem le_maximalAbelianSubextension (E : IntermediateField K L) [Normal K E]
    (hE : ∀ σ τ : Gal(E/K), σ * τ = τ * σ) : E ≤ maximalAbelianSubextension K L := by
  rw [maximalAbelianSubextension, IntermediateField.le_iff_le]
  refine Subgroup.commutator_le.2 fun σ _ τ _ => ?_
  have h1 : AlgEquiv.restrictNormalHom E ⁅σ, τ⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hE _ _
  exact (mem_fixingSubgroup_iff Gal(L/K)).2 fun x hx =>
    (AlgEquiv.restrictNormal_eq_one_iff E ⁅σ, τ⁆).1 h1 x hx

/-- Non-instance: if `Gal(L/K)` is not commutative, then `L' ≠ L`.
Catalogue: nt-con-maximal-abelian-subextension. -/
theorem maximalAbelianSubextension_ne_top (h : ∃ σ τ : Gal(L/K), σ * τ ≠ τ * σ) :
    maximalAbelianSubextension K L ≠ ⊤ := by
  intro hT
  obtain ⟨σ, τ, hστ⟩ := h
  have h1 := (IntermediateField.le_iff_le (commutator Gal(L/K)) ⊤).1 hT.ge
  rw [IntermediateField.fixingSubgroup_top] at h1
  apply hστ
  rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot]
  exact h1 (Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ))

end MaximalAbelianSubextension

section Geometric

/-- Degenerate case: the trivial extension `K / K` is geometric abelian.
Catalogue: nt-def-geometric-abelian-extension. -/
theorem isGeometricAbelianExtension_self (k K : Type*) [Field k] [Field K] [Algebra k K] :
    FunctionField.IsGeometricAbelianExtension K K k :=
  ⟨inferInstance, fun x _ => ⟨x, rfl⟩⟩

/-- Non-instance: the constant field extension `ℂ / ℝ` (constants `ℝ`) is abelian but not
geometric.
Catalogue: nt-def-geometric-abelian-extension. -/
theorem not_isGeometricAbelianExtension_real_complex :
    ¬ FunctionField.IsGeometricAbelianExtension ℝ ℂ ℝ := by
  rintro ⟨_, h⟩
  obtain ⟨r, hr⟩ := h Complex.I (Algebra.IsAlgebraic.isAlgebraic _)
  simp only [Complex.coe_algebraMap, Complex.ext_iff, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, zero_ne_one, and_false] at hr

end Geometric

section Unramified

variable (Ω : Type*) [Field Ω] (K : Type*) [Field K] [NumberField K] [Algebra K Ω]

/-- The Hilbert class field lies in the maximal abelian extension.
Catalogue: nt-con-hilbert-class-field-tower. -/
theorem hilbertClassField_le_maximalAbelianExtension (F : Type*) [Field F] [Algebra F Ω] :
    hilbertClassField Ω F ≤ maximalAbelianExtension F Ω :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun hA => iSup_le fun _ => iSup_le fun _ =>
    le_iSup_of_le L (le_iSup_of_le hF (le_iSup_of_le hA le_rfl))

/-- The Hilbert class field lies in `K_∅` (nothing ramifies, finite or infinite).
Catalogue: nt-con-hilbert-class-field-tower. -/
theorem hilbertClassField_le_maximalUnramifiedOutside :
    hilbertClassField Ω K ≤ maximalUnramifiedOutside Ω K ∅ ∅ :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun _ => iSup_le fun hP => iSup_le fun hI =>
    le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le (fun v _ P hP' hv => hP P hP' (by
      rintro rfl
      exact v.ne_bot (hv.over.trans (Ideal.under_bot _ _)))) <|
      le_iSup_of_le (fun w _ => hI.1 w) le_rfl

omit [NumberField K] in
/-- Degenerate case: the base of the tower is `K^(0) = K`.
Catalogue: nt-con-hilbert-class-field-tower. -/
theorem hilbertClassFieldTower_zero : hilbertClassFieldTower Ω K 0 = ⊥ := rfl

omit [NumberField K] in
/-- The tower increases: `K^(n) ⊆ K^(n+1)`.
Catalogue: nt-con-hilbert-class-field-tower. -/
theorem hilbertClassFieldTower_le_succ (n : ℕ) :
    hilbertClassFieldTower Ω K n ≤ hilbertClassFieldTower Ω K (n + 1) := fun x hx => by
  show x ∈ (hilbertClassField Ω (hilbertClassFieldTower Ω K n)).restrictScalars K
  rw [IntermediateField.mem_restrictScalars]
  exact (hilbertClassField Ω _).algebraMap_mem (⟨x, hx⟩ : hilbertClassFieldTower Ω K n)

omit [NumberField K] in
/-- Characterisation: every finite abelian extension of `K^(n)` inside `Ω`, unramified at all
primes and infinite places, lies in `K^(n+1)`.
Catalogue: nt-con-hilbert-class-field-tower. -/
theorem restrictScalars_le_hilbertClassFieldTower_succ (n : ℕ)
    (E : IntermediateField (hilbertClassFieldTower Ω K n) Ω)
    [hF : FiniteDimensional (hilbertClassFieldTower Ω K n) E]
    [hA : IsAbelianGalois (hilbertClassFieldTower Ω K n) E]
    (hP : ∀ P : Ideal (𝓞 E), P.IsPrime → P ≠ ⊥ →
      P.ramificationIdx (𝓞 (hilbertClassFieldTower Ω K n)) = 1)
    [hI : IsUnramifiedAtInfinitePlaces (hilbertClassFieldTower Ω K n) E] :
    E.restrictScalars K ≤ hilbertClassFieldTower Ω K (n + 1) := fun x hx => by
  show x ∈ (hilbertClassField Ω (hilbertClassFieldTower Ω K n)).restrictScalars K
  rw [IntermediateField.mem_restrictScalars] at hx ⊢
  exact (le_iSup_of_le E <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le hP <|
    le_iSup_of_le hI le_rfl : E ≤ hilbertClassField Ω _) hx

omit [NumberField K] in
/-- Degenerate case: with every prime allowed to ramify, `K_S` is all of an algebraic `Ω`.
Catalogue: nt-con-k-s-the-maximal-extension-of-k-unramified-outside-s. -/
theorem maximalUnramifiedOutside_univ [Algebra.IsAlgebraic K Ω] :
    maximalUnramifiedOutside Ω K Set.univ Set.univ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  exact (le_iSup_of_le K⟮x⟯ <| le_iSup_of_le this <|
    le_iSup_of_le (fun v hv => absurd (Set.mem_univ v) hv) <|
    le_iSup_of_le (fun w hw => absurd (Set.mem_univ _) hw) le_rfl :
      K⟮x⟯ ≤ maximalUnramifiedOutside Ω K Set.univ Set.univ)
    (IntermediateField.mem_adjoin_simple_self K x)

omit [NumberField K] in
/-- Allowing more ramification gives a larger field: `S ⊆ S'`, `T ⊆ T'` ⇒ `K_{S,T} ⊆ K_{S',T'}`.
Catalogue: nt-con-k-s-the-maximal-extension-of-k-unramified-outside-s. -/
theorem maximalUnramifiedOutside_mono {S S' : Set (HeightOneSpectrum (𝓞 K))}
    {T T' : Set (InfinitePlace K)} (hS : S ⊆ S') (hT : T ⊆ T') :
    maximalUnramifiedOutside Ω K S T ≤ maximalUnramifiedOutside Ω K S' T' :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun hR => iSup_le fun hI =>
    le_iSup_of_le L <| le_iSup_of_le hF <|
      le_iSup_of_le (fun v hv => hR v fun h => hv (hS h)) <|
      le_iSup_of_le (fun w hw => hI w fun h => hw (hT h)) le_rfl

end Unramified

section NormGroup

universe u

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L] [Algebra K L]

/-- Agreement: `Nm(C_L)` is the range of the idèle-class norm `C_L → C_K` induced by any norm map
`Nm_{L/K} : I_L → I_K`.
Catalogue: nt-def-norm-group-3. -/
theorem classNorm_range_eq_classNormGroup (Nm : IdeleGroup.NormMap K L) :
    Nm.classNorm.range = IdeleGroup.classNormGroup K L := by
  have key (b : IdeleGroup L) :
      IdeleGroup.toLocalUnits K (Nm.toHom b) = IdeleGroup.localNorm K L b :=
    Prod.ext (funext fun v => Nm.infinite_apply b v) (funext fun v => Nm.finite_apply b v)
  have inj : Function.Injective (IdeleGroup.toLocalUnits K) := by
    intro a a' h
    have h0 := congrArg Prod.fst h
    have h1 : a.1 = a'.1 := h0
    have h2 : ∀ v, a.2.1 v = a'.2.1 v := fun v => congrFun (congrArg Prod.snd h) v
    exact Prod.ext h1 (Subtype.ext (funext h2))
  ext c
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective d
    exact ⟨Nm.toHom b, ⟨b, (key b).symm⟩, hd⟩
  · rintro ⟨x, ⟨y, hy⟩, hx⟩
    have hxy : Nm.toHom y = x := inj ((key y).trans hy)
    refine ⟨QuotientGroup.mk y, ?_⟩
    rw [← hx, ← hxy]
    rfl

/-- The range of the idèle-class norm of a finite abelian extension is a norm group.
Catalogue: nt-def-norm-group-3. -/
theorem isNormGroup_classNorm_range [IsAbelianGalois K L] (Nm : IdeleGroup.NormMap K L) :
    IsNormGroup K Nm.classNorm.range :=
  ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    (classNorm_range_eq_classNormGroup K L Nm).symm⟩

/-- Degenerate case: `Nm(C_K) = C_K`, every idèle class of `K` is a norm from `K` itself.
Catalogue: nt-def-norm-group-3. -/
theorem classNormGroup_self : IdeleGroup.classNormGroup K K = ⊤ := by
  obtain ⟨N, -⟩ := IdeleGroup.NormMap.exists_toHom_eq_id_self (K := K)
  rw [← classNorm_range_eq_classNormGroup K K N, IdeleGroup.NormMap.classNorm_self]
  exact MonoidHom.range_eq_top.2 Function.surjective_id

end NormGroup

section ClassField

variable (K : Type*) [Field K] [NumberField K] (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The class field is inclusion-reversing: `N ⊆ N'` ⇒ the class field of `N'` lies in that of `N`.
Catalogue: nt-def-class-field-3. -/
theorem classField_antitone {N N' : Subgroup (IdeleGroup K ⧸ (IdeleGroup.principal K).range)}
    (h : N ≤ N') : classField K Ω N' ≤ classField K Ω N :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun hA => iSup_le fun hN =>
    le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le (h.trans hN) le_rfl

/-- A class field is abelian: it lies in `K^ab`.
Catalogue: nt-def-class-field-3. -/
theorem classField_le_maximalAbelianExtension
    (N : Subgroup (IdeleGroup K ⧸ (IdeleGroup.principal K).range)) :
    classField K Ω N ≤ maximalAbelianExtension K Ω :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun hA => iSup_le fun _ =>
    le_iSup_of_le L (le_iSup_of_le hF (le_iSup_of_le hA le_rfl))

/-- Every finite abelian `L ⊆ Ω` lies in the class field of its own norm group `Nm(C_L)`.
Catalogue: nt-def-class-field-3. -/
theorem le_classField_classNormGroup (L : IntermediateField K Ω) [hF : FiniteDimensional K L]
    [hA : IsAbelianGalois K L] :
    L ≤ classField K Ω (haveI := NumberField.of_module_finite K L;
      IdeleGroup.classNormGroup K L) :=
  le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le le_rfl le_rfl

/-- Degenerate case: the class field of the trivial subgroup is `K^ab` (inside `Ω`).
Catalogue: nt-def-class-field-3. -/
theorem classField_bot : classField K Ω ⊥ = maximalAbelianExtension K Ω :=
  le_antisymm (classField_le_maximalAbelianExtension K Ω ⊥) <|
    iSup_le fun L => iSup_le fun hF => iSup_le fun hA =>
      le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le bot_le le_rfl

/-- `m ∣ n` ⇒ `L_m ⊆ L_n` (`W_n ⊆ W_m`).
Catalogue: nt-def-ray-class-field. -/
theorem rayClassField_mono {m n : Modulus K} (h : m ∣ n) :
    m.rayClassField Ω ≤ n.rayClassField Ω := by
  have hf : m.finite ≤ n.finite := (show _ ∧ m.infinite ⊆ n.infinite from h).1
  have hi : m.infinite ⊆ n.infinite := (show m.finite ≤ n.finite ∧ _ from h).2
  have hW : n.ideleUnitCongrSubgroup ≤ m.ideleUnitCongrSubgroup := by
    rintro a ⟨⟨ha, ha'⟩, hs⟩
    refine ⟨⟨fun v hv => ?_, fun w hw hm => ha' w hw (hi hm)⟩, fun v hv => ?_⟩
    · have h' := ha v (hv.trans_le (hf v))
      exact ⟨h'.1, h'.2.trans (WithZero.exp_le_exp.2 (by have := hf v; omega))⟩
    · by_cases hn : v ∈ n.finite.support
      · exact adicCompletionIntegers.mem_units_iff_valued_eq_one.2
          (ha v (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hn))).1
      · exact hs v hn
  exact classField_antitone K Ω (Subgroup.map_mono hW)

/-- Every finite abelian `L ⊆ Ω` whose norm group contains the image of `W_m` lies in `L_m`.
Catalogue: nt-def-ray-class-field. -/
theorem le_rayClassField (m : Modulus K) (L : IntermediateField K Ω) [hF : FiniteDimensional K L]
    [hA : IsAbelianGalois K L]
    (hL : haveI := NumberField.of_module_finite K L;
      m.ideleUnitCongrSubgroup.map (QuotientGroup.mk' _) ≤ IdeleGroup.classNormGroup K L) :
    L ≤ m.rayClassField Ω :=
  le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le hL le_rfl

end ClassField

section Principalizing

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- Degenerate case: if `Cl(K)` is trivial (`h = 1`), every such `L` is `K`.
Catalogue: nt-con-an-explicit-extension-of-degree-dividing-h-principalizing-th. -/
theorem PrincipalizingRadicals.field_eq_bot [Subsingleton (ClassGroup (𝓞 K))]
    (d : PrincipalizingRadicals K Ω) : d.field = ⊥ := by
  refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  have h := d.root_pow i
  rw [Subsingleton.elim (ClassGroup.mk K (d.ideal i)) 1, orderOf_one, pow_one] at h
  rw [h]
  exact IntermediateField.algebraMap_mem ⊥ _

/-- Each `α_i` has an `h_i`-th root in `L`, so `a_i 𝒪_L = (α_i^{1/h_i})` is principal.
Catalogue: nt-con-an-explicit-extension-of-degree-dividing-h-principalizing-th. -/
theorem PrincipalizingRadicals.exists_root_mem_field (d : PrincipalizingRadicals K Ω) (i : d.ι) :
    ∃ y ∈ d.field, y ^ orderOf (ClassGroup.mk K (d.ideal i)) = algebraMap K Ω (d.gen i) :=
  ⟨d.root i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩, d.root_pow i⟩

/-- `L / K` is finite: each `α_i^{1/h_i}` is a root of `X^{h_i} - α_i`, `h_i > 0` as `Cl(K)` is
finite.
Catalogue: nt-con-an-explicit-extension-of-degree-dividing-h-principalizing-th. -/
theorem PrincipalizingRadicals.finiteDimensional_field (d : PrincipalizingRadicals K Ω) :
    FiniteDimensional K d.field := by
  refine IntermediateField.finiteDimensional_adjoin fun x ⟨i, hi⟩ => hi ▸ ?_
  have hpos : 0 < orderOf (ClassGroup.mk K (d.ideal i)) := orderOf_pos _
  refine ⟨Polynomial.X ^ orderOf (ClassGroup.mk K (d.ideal i)) - Polynomial.C (d.gen i : K),
    Polynomial.monic_X_pow_sub_C _ hpos.ne', ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, d.root_pow,
    sub_self]

end Principalizing

end
