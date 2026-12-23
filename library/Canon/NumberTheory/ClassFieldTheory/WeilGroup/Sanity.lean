import Canon.NumberTheory.ClassFieldTheory.WeilGroup

noncomputable section

open ValuativeRel Quaternion Topology

/-- In the Weil topology of `W` relative to `I`, the subgroup `I ∩ W` is open. -/
theorem Subgroup.isOpen_subgroupOf_weilTopology {G : Type*} [Group G] [TopologicalSpace G]
    (W I : Subgroup G) : IsOpen[W.weilTopology I] (I.subgroupOf W : Set W) := by
  refine IsOpen.mono ?_ (inf_le_right : W.weilTopology I ≤ _)
  let _ : TopologicalSpace (W ⧸ I.subgroupOf W) := ⊥
  have : DiscreteTopology (W ⧸ I.subgroupOf W) := ⟨rfl⟩
  have e : (I.subgroupOf W : Set W) =
      QuotientGroup.mk ⁻¹' {(QuotientGroup.mk 1 : W ⧸ I.subgroupOf W)} := by
    ext w
    simp [QuotientGroup.eq]
  rw [e]
  exact isOpen_induced (isOpen_discrete _)

/-- The inclusion `W ↪ G` is continuous for the Weil topology (it is finer than the subspace
topology). -/
theorem Subgroup.continuous_subtype_weilTopology {G : Type*} [Group G] [TopologicalSpace G]
    (W I : Subgroup G) : @Continuous W G (W.weilTopology I) _ (↑) :=
  continuous_inf_dom_left continuous_induced_dom

/-- `I ∩ W` keeps its subspace topology from `G`: the Weil topology and the topology of `G` induce
the same topology on it. -/
theorem Subgroup.induced_subgroupOf_weilTopology {G : Type*} [Group G] [TopologicalSpace G]
    (W I : Subgroup G) :
    TopologicalSpace.induced ((↑) : I.subgroupOf W → W) (W.weilTopology I) =
      TopologicalSpace.induced (fun x : I.subgroupOf W => ((x : W) : G)) ‹_› := by
  rw [Subgroup.weilTopology, induced_inf, induced_compose, induced_compose]
  have e : (QuotientGroup.mk : W → W ⧸ I.subgroupOf W) ∘ ((↑) : I.subgroupOf W → W) =
      fun _ => (QuotientGroup.mk 1 : W ⧸ I.subgroupOf W) :=
    funext fun x => QuotientGroup.eq.2 (by simp [x.2])
  rw [e, induced_const (t := ⊥), inf_top_eq]
  rfl

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The inertia group `I_K ∩ W_K` is open in the Weil group `W_K`. -/
theorem isOpen_inertia_weilTopology :
    IsOpen[weilTopology K Ks] ((IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup.subgroupOf
      (weilGroup K Ks) : Set (weilGroup K Ks)) :=
  Subgroup.isOpen_subgroupOf_weilTopology _ _

/-- `φ : W_K ↪ G_K` is continuous. -/
theorem continuous_weilTopology :
    @Continuous (weilGroup K Ks) (Ks ≃ₐ[K] Ks) (weilTopology K Ks) _ (↑) :=
  Subgroup.continuous_subtype_weilTopology _ _

/-- The topology instance of the type `W_K` is the Weil topology, not the Krull subspace
topology. -/
theorem instTopologicalSpaceWeilGroup_eq :
    (inferInstance : TopologicalSpace (WeilGroup K Ks)) = weilTopology K Ks :=
  rfl

/-- The inertia group `I_K ∩ W_K` keeps its profinite topology: the Weil topology and the Krull
topology of `G_K` induce the same topology on it (this excludes the discrete topology). -/
theorem induced_inertia_weilTopology :
    TopologicalSpace.induced
        ((↑) : (IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup.subgroupOf
          (weilGroup K Ks) → weilGroup K Ks) (weilTopology K Ks) =
      TopologicalSpace.induced
        (fun x : (IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup.subgroupOf
            (weilGroup K Ks) => (((x : weilGroup K Ks) : Ks ≃ₐ[K] Ks)))
        (inferInstance : TopologicalSpace (Ks ≃ₐ[K] Ks)) :=
  Subgroup.induced_subgroupOf_weilTopology _ _

/-- The projection `W_K' → W_K` is surjective with kernel `{1} × SL₂(ℂ)`. -/
theorem fst_weilDeligneGroup_surjective_ker :
    Function.Surjective (MonoidHom.fst (WeilGroup K Ks) (Matrix.SpecialLinearGroup (Fin 2) ℂ)) ∧
      (MonoidHom.fst (WeilGroup K Ks) (Matrix.SpecialLinearGroup (Fin 2) ℂ)).ker =
        (⊥ : Subgroup (WeilGroup K Ks)).prod ⊤ :=
  ⟨Prod.fst_surjective, by ext x; simp [Subgroup.mem_prod]⟩

/-- The Weil–Deligne group is strictly bigger than `W_K`: the projection to `W_K` has a
nontrivial kernel. -/
theorem exists_ne_one_fst_eq_one : ∃ x : WeilDeligneGroup K Ks, x.1 = 1 ∧ x ≠ 1 := by
  refine ⟨(1, ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩), rfl, fun h => ?_⟩
  have := congrArg (fun x : WeilDeligneGroup K Ks => (x.2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp at this

/-- The topology instance of `W_K' = W_K × SL₂(ℂ)` is the product of the Weil topology on `W_K`
and the subspace topology of `SL₂(ℂ) ⊆ M₂(ℂ)`. -/
theorem instTopologicalSpaceWeilDeligneGroup_eq :
    (inferInstance : TopologicalSpace (WeilDeligneGroup K Ks)) =
      @instTopologicalSpaceProd (WeilGroup K Ks) (Matrix.SpecialLinearGroup (Fin 2) ℂ)
        (weilTopology K Ks)
        (TopologicalSpace.induced
          (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ))
          inferInstance) :=
  rfl

end IsNonarchimedeanLocalField

namespace FunctionField

variable (Fq K Ks : Type*) [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K] [Field Ks]
  [Algebra K Ks] [Algebra Fq Ks] [IsScalarTower Fq K Ks]

/-- The geometric Galois group `Gal(K^s/Kk̄)` is contained in `W_K = Field.weilGroup Fq K Ks`. -/
theorem fixingSubgroup_le_weilGroup :
    (IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup ≤
      Field.weilGroup Fq K Ks := by
  intro σ hσ
  refine Subgroup.mem_comap.2 ⟨Multiplicative.ofAdd 0, AlgEquiv.ext fun x => Subtype.ext ?_⟩
  simp only [zpowersHom_apply, toAdd_ofAdd, zpow_zero, AlgEquiv.one_apply]
  exact (hσ ⟨x, IntermediateField.subset_adjoin K _ x.2⟩).symm

/-- The topology instance of the type `W_K` is the Weil topology. -/
theorem instTopologicalSpaceWeilGroup_eq :
    (inferInstance : TopologicalSpace (WeilGroup Fq K Ks)) = weilTopology Fq K Ks :=
  rfl

/-- The geometric Galois group `Gal(K^s/Kk̄) ∩ W_K` is open in `W_K`. -/
theorem isOpen_geometric_weilTopology :
    IsOpen[weilTopology Fq K Ks]
      ((IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup.subgroupOf
        (Field.weilGroup Fq K Ks) : Set (Field.weilGroup Fq K Ks)) :=
  Subgroup.isOpen_subgroupOf_weilTopology _ _

/-- `φ : W_K ↪ G_K` is continuous. -/
theorem continuous_weilTopology :
    @Continuous (Field.weilGroup Fq K Ks) (Ks ≃ₐ[K] Ks) (weilTopology Fq K Ks) _ (↑) :=
  Subgroup.continuous_subtype_weilTopology _ _

/-- The geometric Galois group `Gal(K^s/Kk̄) ∩ W_K` keeps its profinite topology: the Weil topology
and the Krull topology of `Gal(K^s/K)` induce the same topology on it (this excludes the discrete
topology). -/
theorem induced_geometric_weilTopology :
    TopologicalSpace.induced
        ((↑) : Subgroup.subgroupOf
            (IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup
            (Field.weilGroup Fq K Ks) → Field.weilGroup Fq K Ks) (weilTopology Fq K Ks) =
      TopologicalSpace.induced
        (fun x : Subgroup.subgroupOf
            (IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup
            (Field.weilGroup Fq K Ks) => (((x : Field.weilGroup Fq K Ks) : Ks ≃ₐ[K] Ks)))
        (inferInstance : TopologicalSpace (Ks ≃ₐ[K] Ks)) :=
  Subgroup.induced_subgroupOf_weilTopology _ _

end FunctionField

/-- The unit `j ∈ ℍ^×`. -/
def Real.unitJ : ℍ[ℝ]ˣ :=
  Units.mk0 ⟨0, 0, 1, 0⟩ fun h => by simpa using congrArg QuaternionAlgebra.imJ h

/-- The unit `1 + j ∈ ℍ^×`. -/
def Real.unitOneAddJ : ℍ[ℝ]ˣ :=
  Units.mk0 ⟨1, 0, 1, 0⟩ fun h => by simpa using congrArg QuaternionAlgebra.imJ h

/-- `j ∈ W_ℝ`: the Weil group of `ℝ` is not just `ℂ^×`. -/
theorem Real.unitJ_mem_weilGroup : Real.unitJ ∈ Real.weilGroup :=
  Or.inr ⟨rfl, rfl⟩

/-- `1 + j ∉ W_ℝ`: the Weil group of `ℝ` is not all of `ℍ^×`. -/
theorem Real.unitOneAddJ_not_mem_weilGroup : Real.unitOneAddJ ∉ Real.weilGroup := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact one_ne_zero h

/-- `φ_ℝ : W_ℝ → Gal(ℂ/ℝ)` is surjective with kernel `ℂ^×`, and `j ↦` complex
conjugation, so `W_ℝ/ℂ^× ≅ Gal(ℂ/ℝ)`. -/
theorem Real.weilGroupToGal_test :
    Function.Surjective Real.weilGroupToGal ∧
      (∀ w, Real.weilGroupToGal w = 1 ↔
        ((w : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ = 0 ∧ ((w : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK = 0) ∧
      Real.weilGroupToGal Real.weilGroupJ = Complex.conjAe := by
  have hc : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
    have := DFunLike.congr_fun h Complex.I
    norm_num [Complex.ext_iff] at this
  have hj : Real.weilGroupToGal Real.weilGroupJ = Complex.conjAe := by
    simp only [Real.weilGroupToGal, MonoidHom.coe_mk, OneHom.coe_mk]
    exact if_neg fun h => one_ne_zero h.1
  refine ⟨fun σ => ?_, fun w => ?_, hj⟩
  · rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
    · exact ⟨1, by
        rw [map_one]; exact AlgEquiv.ext fun x => by simpa using (DFunLike.congr_fun h x).symm⟩
    · exact ⟨Real.weilGroupJ, by
        rw [hj]; exact AlgEquiv.ext fun x => by simpa using (DFunLike.congr_fun h x).symm⟩
  · simp only [Real.weilGroupToGal, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false hc h

/-- `r_ℝ(-1) = [j]` in `W_ℝ^ab = W_{ℝ/ℝ}`. -/
theorem Real.weilReciprocity_neg_one :
    Real.weilReciprocity (-1) =
      (Real.weilGroupJ : Real.weilGroupToGal.RelativeWeilGroup ⊤) := by
  simp only [Real.weilReciprocity, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one]
  rw [if_pos (by norm_num)]
  congr 1
  refine Subtype.ext (Units.ext ?_)
  ext <;> simp [Real.weilGroupOfComplex]

/-- `W_{ℂ/ℂ} = ℂ^× = C_ℂ`: for `W = ℂ^×` over the trivial Galois group and `F = K`, the
relative Weil group is `W` itself. -/
theorem MonoidHom.relativeWeilGroup_complex_injective :
    Function.Injective (QuotientGroup.mk : ℂˣ → (1 : ℂˣ →* Unit).RelativeWeilGroup ⊤) := by
  have hc : (1 : ℂˣ →* Unit).weilCommutator ⊤ = ⊥ := by
    refine le_bot_iff.1 (Subgroup.topologicalClosure_minimal _ ?_ ?_)
    · exact le_of_eq (Subgroup.commutator_eq_bot_iff_le_centralizer.2 fun x _ =>
        Subgroup.mem_centralizer_iff.2 fun y _ => mul_comm y x)
    · rw [Subgroup.coe_bot]
      exact isClosed_singleton
  intro x y h
  rw [QuotientGroup.eq, hc, Subgroup.mem_bot] at h
  exact inv_mul_eq_one.1 h

/-- `ℤ` with `ℤˣ` acting by sign. -/
abbrev weilSignRep : Rep ℤ ℤˣ := Rep.of ((DistribMulAction.toModuleEnd ℤ ℤ).comp (Units.coeHom ℤ))

/-- The direct product extension `1 → ℤ → ℤ × ℤˣ → ℤˣ → 1`. -/
def signProdExt :
    GroupExtension (Multiplicative weilSignRep) (Multiplicative weilSignRep × ℤˣ) ℤˣ where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective _ _ h := congrArg Prod.fst h
  range_inl_eq_ker_rightHom := by
    ext ⟨a, u⟩
    simp [Subgroup.mem_prod, eq_comm]
  rightHom_surjective u := ⟨(1, u), rfl⟩

/-- The direct product `ℤ × ℤˣ` is not a Weil extension for the sign action, whatever the class:
conjugation does not induce the action. -/
theorem not_isWeilExtension_signProdExt (u : groupCohomology.H2 weilSignRep) :
    ¬ signProdExt.IsWeilExtension u := by
  rintro ⟨h, -⟩
  have := congrArg Prod.fst (h (1, -1) (1 : ℤ))
  simp [signProdExt, weilSignRep] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by simp)

/-- A Weil extension with a homomorphic section `t : Γ →* W` has class `0`: the factor set of any
section `s = a·t` is the coboundary of `a`. This tests the class clause `H2π A f = u`. -/
theorem isWeilExtension_split_imp_zero {Γ W : Type} [Group Γ] [Group W] {A : Rep ℤ Γ}
    (E : GroupExtension (Multiplicative A) W Γ) (t : Γ →* W) (ht : ∀ σ, E.rightHom (t σ) = σ)
    (u : groupCohomology.H2 A) (h : E.IsWeilExtension u) : u = 0 := by
  obtain ⟨hconj, s, f, hs, hf, rfl⟩ := h
  have hg : ∀ σ, ∃ a : A, E.inl (.ofAdd a) = s σ * (t σ)⁻¹ := fun σ => by
    have hm : s σ * (t σ)⁻¹ ∈ E.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, ht, mul_inv_cancel]
    rw [← E.range_inl_eq_ker_rightHom] at hm
    obtain ⟨a, ha⟩ := hm
    exact ⟨Multiplicative.toAdd a, ha⟩
  choose g hg using hg
  rw [groupCohomology.H2π_eq_zero_iff]
  refine ⟨g, funext fun p => E.inl_injective ?_⟩
  obtain ⟨σ, τ⟩ := p
  have hs' : ∀ σ, s σ = E.inl (.ofAdd (g σ)) * t σ := fun σ => by
    rw [hg, inv_mul_cancel_right]
  have hc := hconj (t σ) (g τ)
  rw [ht] at hc
  change E.inl (.ofAdd (A.ρ σ (g τ) - g (σ * τ) + g σ)) = E.inl (.ofAdd (f (σ, τ)))
  have e : E.inl (.ofAdd (g σ)) * t σ * (E.inl (.ofAdd (g τ)) * t τ) *
      (E.inl (.ofAdd (g (σ * τ))) * (t σ * t τ))⁻¹ =
      E.inl (.ofAdd (g σ)) * (t σ * E.inl (.ofAdd (g τ)) * (t σ)⁻¹) *
        (E.inl (.ofAdd (g (σ * τ))))⁻¹ := by group
  rw [hf, hs', hs', hs' (σ * τ), map_mul t, e, hc, ← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg,
    ← ofAdd_add, ← ofAdd_add]
  congr 2
  abel

/-- The images in the `Γ_i` of a compatible family `(w_i) ∈ lim W_i` are compatible under
`res`. -/
theorem WeilSystem.res_rightHom_weilGroup {ι : Type} [Preorder ι] (S : WeilSystem ι)
    (w : S.weilGroup) {i j : ι} (h : i ≤ j) :
    S.res h ((S.ext j).rightHom ((w : ∀ i, S.W i) j)) =
      (S.ext i).rightHom ((w : ∀ i, S.W i) i) := by
  rw [← S.rightHom_tr h, w.2 h]

/-- If the layers have a top element `F`, the limit is `W_{F/K}`: evaluation at `⊤` is bijective. -/
theorem WeilSystem.bijective_eval_top {ι : Type} [Preorder ι] [OrderTop ι] (S : WeilSystem ι) :
    Function.Bijective (fun w : S.weilGroup => (w : ∀ i, S.W i) ⊤) := by
  refine ⟨fun w w' h => Subtype.ext (funext fun i => ?_), fun x => ?_⟩
  · rw [← w.2 (le_top : i ≤ ⊤), ← w'.2 (le_top : i ≤ ⊤)]
    exact congrArg _ h
  · refine ⟨⟨fun i => S.tr (le_top : i ≤ ⊤) x, ?_⟩, S.tr_refl ⊤ x⟩
    intro i j h
    exact S.tr_tr h le_top x

/-- The limit is `W_{F/K}` as a topological group: with a top layer `F`, evaluation at `⊤` is a
homeomorphism from `lim W_i` (subspace topology of `∏ W_i`) onto `W_⊤`. -/
theorem WeilSystem.isHomeomorph_eval_top {ι : Type} [Preorder ι] [OrderTop ι]
    (S : WeilSystem ι) : IsHomeomorph (fun w : S.weilGroup => (w : ∀ i, S.W i) ⊤) :=
  isHomeomorph_iff_exists_inverse.2 ⟨(continuous_apply ⊤).comp continuous_subtype_val,
    fun x => ⟨fun i => S.tr (le_top : i ≤ ⊤) x, fun _ _ h => S.tr_tr h le_top x⟩,
    fun w => Subtype.ext (funext fun i => w.2 (le_top : i ≤ ⊤)), fun x => S.tr_refl ⊤ x,
    (continuous_pi fun _ => S.continuous_tr le_top).subtype_mk _⟩

namespace WeilSystemReal

/-- `Gal(ℂ/ℝ) = {1, conj}`. -/
theorem galC_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun x => by simpa using DFunLike.congr_fun h x)
  · exact Or.inr (AlgEquiv.ext fun x => by simpa using DFunLike.congr_fun h x)

/-- Complex conjugation is not the identity. -/
theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
  have := DFunLike.congr_fun h Complex.I
  norm_num [Complex.ext_iff] at this

/-- Complex conjugation is an involution. -/
theorem conjAe_mul_self : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) * Complex.conjAe = 1 :=
  AlgEquiv.ext fun x => by simp

/-- `Gal(ℝ/ℝ)` is trivial. -/
theorem galR_eq_one (σ : ℝ ≃ₐ[ℝ] ℝ) : σ = 1 :=
  AlgEquiv.ext fun x => by simpa using σ.commutes x

/-- The layers are ordered `false < true`. -/
theorem not_true_le_false : ¬ (true ≤ false) :=
  not_le.2 Bool.false_lt_true

/-- The `ℂ^×`-part of `W_ℝ`. -/
def IsC (q : ℍ[ℝ]) : Prop := q.imJ = 0 ∧ q.imK = 0

/-- The `ℂ^× j`-part of `W_ℝ`. -/
def IsJ (q : ℍ[ℝ]) : Prop := q.re = 0 ∧ q.imI = 0

/-- The underlying quaternion of an element of `W_ℝ`. -/
abbrev qt (w : Real.weilGroup) : ℍ[ℝ] := ((w : ℍ[ℝ]ˣ) : ℍ[ℝ])

theorem isC_or_isJ (w : Real.weilGroup) : IsC (qt w) ∨ IsJ (qt w) := w.2

theorem not_isC_and_isJ (w : Real.weilGroup) : ¬ (IsC (qt w) ∧ IsJ (qt w)) := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  refine (w : ℍ[ℝ]ˣ).ne_zero ?_
  ext <;> simp [h1, h2, h3, h4]

theorem isC_mul {a b : ℍ[ℝ]} (ha : IsC a) (hb : IsC b) : IsC (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isJ_mul_of_isC_isJ {a b : ℍ[ℝ]} (ha : IsC a) (hb : IsJ b) : IsJ (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isJ_mul_of_isJ_isC {a b : ℍ[ℝ]} (ha : IsJ a) (hb : IsC b) : IsJ (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

theorem isC_mul_of_isJ_isJ {a b : ℍ[ℝ]} (ha : IsJ a) (hb : IsJ b) : IsC (a * b) := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  constructor <;> simp [h1, h2, h3, h4]

/-- `A = ℂ^×` with the Galois action. -/
abbrev repC : Rep ℤ (ℂ ≃ₐ[ℝ] ℂ) := Rep.ofAlgebraAutOnUnits ℝ ℂ

/-- An element of `repC` as a unit of `ℂ`. -/
def toU (a : repC) : ℂˣ := Additive.toMul a

/-- A unit of `ℂ` as an element of `repC`. -/
def ofU (z : ℂˣ) : repC := Additive.ofMul z

@[simp] theorem toU_ofU (z : ℂˣ) : toU (ofU z) = z := rfl

theorem rho_ofU (g : ℂ ≃ₐ[ℝ] ℂ) (z : ℂˣ) : repC.ρ g (ofU z) = ofU (g • z) := rfl

theorem exists_ofU (a : repC) : ∃ z : ℂˣ, a = ofU z := ⟨toU a, rfl⟩

theorem ofU_add (y z : ℂˣ) : ofU y + ofU z = ofU (y * z) := rfl

/-- `ℂ^× ↪ W_ℝ`. -/
def inlC : Multiplicative repC →* Real.weilGroup where
  toFun a := ⟨Units.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toMonoidHom
    (Additive.toMul (Multiplicative.toAdd a)), Or.inl ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul (Units.map _) _ _)

@[simp] theorem qt_inlC (a : Multiplicative repC) :
    qt (inlC a) = ((Additive.toMul (Multiplicative.toAdd a) : ℂˣ) : ℂ) := rfl

open Classical in
/-- `W_ℝ → Gal(ℂ/ℝ)`: `ℂ^×` maps to `1`, `ℂ^× j` to complex conjugation. -/
def rightHomC : Real.weilGroup →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun w := if IsC (qt w) then 1 else Complex.conjAe
  map_one' := if_pos ⟨rfl, rfl⟩
  map_mul' a b := by
    have hab : ∀ c : Real.weilGroup, IsJ (qt c) → ¬ IsC (qt c) :=
      fun c hJ hC => not_isC_and_isJ c ⟨hC, hJ⟩
    rcases isC_or_isJ a with ha | ha <;> rcases isC_or_isJ b with hb | hb
    · have h : IsC (qt (a * b)) := isC_mul ha hb
      rw [if_pos ha, if_pos hb, if_pos h, one_mul]
    · rw [if_pos ha, if_neg (hab b hb),
        if_neg (hab (a * b) (isJ_mul_of_isC_isJ ha hb : IsJ (qt (a * b)))), one_mul]
    · rw [if_pos hb, if_neg (hab a ha),
        if_neg (hab (a * b) (isJ_mul_of_isJ_isC ha hb : IsJ (qt (a * b)))), mul_one]
    · have h : IsC (qt (a * b)) := isC_mul_of_isJ_isJ ha hb
      rw [if_neg (hab a ha), if_neg (hab b hb), if_pos h, conjAe_mul_self]

theorem rightHomC_of_isC {w : Real.weilGroup} (h : IsC (qt w)) : rightHomC w = 1 :=
  if_pos h

theorem rightHomC_of_isJ {w : Real.weilGroup} (h : IsJ (qt w)) :
    rightHomC w = Complex.conjAe :=
  if_neg fun hC => not_isC_and_isJ w ⟨hC, h⟩

/-- `j ∈ W_ℝ`. -/
def jW : Real.weilGroup := ⟨Real.unitJ, Real.unitJ_mem_weilGroup⟩

theorem qt_jW_mul_self : qt jW * qt jW = -1 := by
  have h1 : (qt jW).re = 0 := rfl
  have h2 : (qt jW).imI = 0 := rfl
  have h3 : (qt jW).imJ = 1 := rfl
  have h4 : (qt jW).imK = 0 := rfl
  ext <;> simp [h1, h2, h3, h4]

theorem rightHomC_jW : rightHomC jW = Complex.conjAe := rightHomC_of_isJ ⟨rfl, rfl⟩

/-- The extension `1 → ℂ^× → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
def extC : GroupExtension (Multiplicative repC) Real.weilGroup (ℂ ≃ₐ[ℝ] ℂ) where
  inl := inlC
  rightHom := rightHomC
  inl_injective a b h := by
    have h' : ((Additive.toMul (Multiplicative.toAdd a) : ℂˣ) : ℂ) =
        ((Additive.toMul (Multiplicative.toAdd b) : ℂˣ) : ℂ) := by
      have e := congrArg qt h
      simp only [qt_inlC] at e
      apply Complex.ext
      · simpa using congrArg QuaternionAlgebra.re e
      · simpa using congrArg QuaternionAlgebra.imI e
    exact Units.ext h'
  range_inl_eq_ker_rightHom := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact rightHomC_of_isC ⟨rfl, rfl⟩
    · intro hw
      have hC : IsC (qt w) := by
        by_contra hC
        have := rightHomC_of_isJ ((isC_or_isJ w).resolve_left hC)
        exact conjAe_ne_one (this.symm.trans hw)
      have hz : (⟨(qt w).re, (qt w).imI⟩ : ℂ) ≠ 0 := fun h0 => by
        refine (w : ℍ[ℝ]ˣ).ne_zero ?_
        have h1 := congrArg Complex.re h0
        have h2 := congrArg Complex.im h0
        simp only [Complex.zero_re, Complex.zero_im] at h1 h2
        ext <;> simp [h1, h2, hC.1, hC.2]
      refine ⟨Multiplicative.ofAdd (Additive.ofMul (Units.mk0 _ hz)), Subtype.ext (Units.ext ?_)⟩
      show ((⟨(qt w).re, (qt w).imI⟩ : ℂ) : ℍ[ℝ]) = qt w
      ext <;> simp [hC.1, hC.2]
  rightHom_surjective σ := by
    rcases galC_cases σ with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨jW, rightHomC_jW⟩

theorem qt_inlC_ofU (z : ℂˣ) : qt (inlC (.ofAdd (ofU z))) = ((z : ℂ) : ℍ[ℝ]) := rfl

/-- Conjugation in `W_ℝ` induces the Galois action on `ℂ^×`: `z' z = z z'`, `j z = z̄ j`. -/
theorem mul_inlC (w : Real.weilGroup) (a : repC) :
    w * inlC (.ofAdd a) = inlC (.ofAdd (repC.ρ (rightHomC w) a)) * w := by
  obtain ⟨z, hz⟩ := exists_ofU a
  rw [hz]
  rcases isC_or_isJ w with h | h
  · rw [rightHomC_of_isC h, map_one, Module.End.one_apply]
    refine Subtype.ext (Units.ext ?_)
    change qt w * qt (inlC (.ofAdd (ofU z))) = qt (inlC (.ofAdd (ofU z))) * qt w
    rw [qt_inlC_ofU]
    obtain ⟨h1, h2⟩ := h
    ext <;> simp [h1, h2] <;> ring
  · rw [rightHomC_of_isJ h, rho_ofU]
    refine Subtype.ext (Units.ext ?_)
    change qt w * qt (inlC (.ofAdd (ofU z))) =
      qt (inlC (.ofAdd (ofU (Complex.conjAe • z)))) * qt w
    rw [qt_inlC_ofU, qt_inlC_ofU]
    change qt w * ((z : ℂ) : ℍ[ℝ]) = ((Complex.conjAe (z : ℂ) : ℂ) : ℍ[ℝ]) * qt w
    rw [Complex.conjAe_coe]
    obtain ⟨h1, h2⟩ := h
    ext <;> simp [h1, h2] <;> ring

/-- The factor set of the section `1 ↦ 1`, `conj ↦ j`: `(conj, conj) ↦ j² = -1`, else `1`. -/
def fC (p : (ℂ ≃ₐ[ℝ] ℂ) × (ℂ ≃ₐ[ℝ] ℂ)) : repC :=
  open Classical in
  if p.1 = Complex.conjAe ∧ p.2 = Complex.conjAe then ofU (-1) else 0

theorem rho_fC (g : ℂ ≃ₐ[ℝ] ℂ) (p) : repC.ρ g (fC p) = fC p := by
  by_cases hp : p.1 = Complex.conjAe ∧ p.2 = Complex.conjAe
  · rw [fC, if_pos hp]
    rw [rho_ofU]
    congr 1
    exact Units.ext (by simp)
  · rw [fC, if_neg hp]
    exact map_zero _

theorem fC_mem_cocycles₂ : fC ∈ groupCohomology.cocycles₂ repC := by
  rw [groupCohomology.mem_cocycles₂_iff]
  intro g h j
  rw [rho_fC]
  rcases galC_cases g with rfl | rfl <;> rcases galC_cases h with rfl | rfl <;>
    rcases galC_cases j with rfl | rfl <;>
    simp [fC, conjAe_ne_one.symm, conjAe_mul_self]

/-- The factor set as a 2-cocycle. -/
def fCocC : groupCohomology.cocycles₂ repC := ⟨fC, fC_mem_cocycles₂⟩

/-- The fundamental class `u_{ℂ/ℝ} ∈ H²(Gal(ℂ/ℝ), ℂ^×)`: the class of `W_ℝ`. -/
def uC : groupCohomology.H2 repC := groupCohomology.H2π repC fCocC

open Classical in
/-- The section `1 ↦ 1`, `conj ↦ j`. -/
def sC (σ : ℂ ≃ₐ[ℝ] ℂ) : Real.weilGroup := if σ = 1 then 1 else jW

theorem isWeilExtension_extC : extC.IsWeilExtension uC := by
  refine ⟨fun w a => (mul_inv_eq_iff_eq_mul).2 (mul_inlC w a), sC, fCocC, fun σ => ?_,
    fun σ τ => ?_, rfl⟩
  · rcases galC_cases σ with rfl | rfl
    · simp [sC, extC]
    · simp [sC, extC, conjAe_ne_one, rightHomC_jW]
  · rcases galC_cases σ with rfl | rfl <;> rcases galC_cases τ with rfl | rfl
    · simp [sC, fCocC, fC, conjAe_ne_one.symm, extC]
    · simp [sC, fCocC, fC, conjAe_ne_one, conjAe_ne_one.symm, extC]
    · simp [sC, fCocC, fC, conjAe_ne_one, conjAe_ne_one.symm, extC]
    · have e1 : sC 1 = 1 := if_pos rfl
      have e2 : sC Complex.conjAe = jW := if_neg conjAe_ne_one
      have e3 : fCocC (Complex.conjAe, Complex.conjAe) = ofU (-1) := if_pos ⟨rfl, rfl⟩
      rw [conjAe_mul_self, e1, e2, inv_one, mul_one]
      refine Subtype.ext (Units.ext ?_)
      change qt (inlC (.ofAdd (fCocC (Complex.conjAe, Complex.conjAe)))) = qt jW * qt jW
      rw [e3, qt_inlC_ofU, qt_jW_mul_self]
      ext <;> simp

/-- `A = ℝ^×` over `Gal(ℝ/ℝ) = 1`. -/
abbrev repR : Rep ℤ (ℝ ≃ₐ[ℝ] ℝ) := Rep.ofAlgebraAutOnUnits ℝ ℝ

/-- `ℝ^× = A → W_{ℝ/ℝ} = ℝ^×`, the identity. -/
def inlR : Multiplicative repR →* ℝˣ where
  toFun a := Additive.toMul (Multiplicative.toAdd a)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inlR_surjective : Function.Surjective inlR :=
  fun x => ⟨Multiplicative.ofAdd (Additive.ofMul x), rfl⟩

/-- The trivial extension `1 → ℝ^× → ℝ^× → 1 → 1`. -/
def extR : GroupExtension (Multiplicative repR) ℝˣ (ℝ ≃ₐ[ℝ] ℝ) where
  inl := inlR
  rightHom := 1
  inl_injective _ _ h := h
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.one_apply, iff_true]
    exact inlR_surjective x
  rightHom_surjective σ := ⟨1, (galR_eq_one σ).symm⟩

/-- The class `u_{ℝ/ℝ} = 0 ∈ H²(1, ℝ^×)`. -/
def uR : groupCohomology.H2 repR := groupCohomology.H2π repR 0

theorem isWeilExtension_extR : extR.IsWeilExtension uR := by
  refine ⟨fun w a => ?_, fun _ => 1, 0, fun σ => (galR_eq_one σ).symm, fun σ τ => ?_, rfl⟩
  · change w * inlR (.ofAdd a) * w⁻¹ = inlR (.ofAdd (repR.ρ 1 a))
    rw [map_one, Module.End.one_apply, mul_comm, inv_mul_cancel_left]
  · change inlR (.ofAdd 0) = 1 * 1 * 1⁻¹
    rw [ofAdd_zero, map_one, inv_one, mul_one, mul_one]

/-- `q ↦ re² + i² - j² - k²`: `|z|²` on `ℂ^×`, `-|z|²` on `ℂ^× j`. -/
def normW (q : ℍ[ℝ]) : ℝ := q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2

theorem normW_ne_zero (w : Real.weilGroup) : normW (qt w) ≠ 0 := by
  have h0 : normSq (qt w) ≠ 0 := fun h => (w : ℍ[ℝ]ˣ).ne_zero (normSq_eq_zero.1 h)
  rw [normSq_def'] at h0
  rcases isC_or_isJ w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [normW, h1, h2] using h0
  · intro h
    apply h0
    simp only [normW, h1, h2] at h ⊢
    linarith

theorem normW_mul (a b : Real.weilGroup) : normW (qt (a * b)) = normW (qt a) * normW (qt b) := by
  change normW (qt a * qt b) = _
  rcases isC_or_isJ a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases isC_or_isJ b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp [normW, h1, h2, h3, h4] <;> ring

/-- The transition map `W_{ℂ/ℝ} → W_{ℝ/ℝ} = ℝ^×`. -/
def trN : Real.weilGroup →* ℝˣ where
  toFun w := Units.mk0 _ (normW_ne_zero w)
  map_one' := Units.ext (show normW (1 : ℍ[ℝ]) = 1 by simp [normW])
  map_mul' a b := Units.ext (normW_mul a b)

theorem continuous_qt : Continuous qt :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_normW : Continuous normW := by
  unfold normW
  exact (((Quaternion.continuous_re.pow 2).add (Quaternion.continuous_imI.pow 2)).sub
    (Quaternion.continuous_imJ.pow 2)).sub (Quaternion.continuous_imK.pow 2)

theorem continuous_trN : Continuous trN := by
  have hc : Continuous fun w : Real.weilGroup => normW (qt w) :=
    continuous_normW.comp continuous_qt
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  have e : (fun w : Real.weilGroup => ((trN w)⁻¹ : ℝˣ).val) =
      fun w => (normW (qt w))⁻¹ := funext fun w => rfl
  rw [e]
  exact hc.inv₀ normW_ne_zero

/-- `ℂ^×` is open in `W_ℝ`: it is the complement of the closed coset `ℂ^× j`. -/
theorem isOpen_range_inlC : IsOpen (Set.range extC.inl) := by
  have e : Set.range extC.inl = (qt ⁻¹' {q | IsJ q})ᶜ := by
    ext w
    change w ∈ (extC.inl.range : Set Real.weilGroup) ↔ _
    rw [extC.range_inl_eq_ker_rightHom, SetLike.mem_coe, MonoidHom.mem_ker]
    change rightHomC w = 1 ↔ ¬ IsJ (qt w)
    rcases isC_or_isJ w with h | h
    · exact ⟨fun _ hJ => not_isC_and_isJ w ⟨h, hJ⟩, fun _ => rightHomC_of_isC h⟩
    · rw [rightHomC_of_isJ h]
      exact ⟨fun h' => absurd h' conjAe_ne_one, fun h' => absurd h h'⟩
  rw [e]
  refine (IsClosed.preimage continuous_qt ?_).isOpen_compl
  exact (isClosed_eq Quaternion.continuous_re continuous_const).inter
    (isClosed_eq Quaternion.continuous_imI continuous_const)

/-- The Galois groups: `Gal(ℝ/ℝ)` at `false`, `Gal(ℂ/ℝ)` at `true`. -/
def Γb : Bool → Type
  | false => ℝ ≃ₐ[ℝ] ℝ
  | true => ℂ ≃ₐ[ℝ] ℂ

instance groupΓb : ∀ b, Group (Γb b)
  | false => inferInstanceAs (Group (ℝ ≃ₐ[ℝ] ℝ))
  | true => inferInstanceAs (Group (ℂ ≃ₐ[ℝ] ℂ))

/-- The modules: `ℝ^×` and `ℂ^×`. -/
def Ab : ∀ b, Rep ℤ (Γb b)
  | false => repR
  | true => repC

/-- The classes. -/
def uB : ∀ b, groupCohomology.H2 (Ab b)
  | false => uR
  | true => uC

/-- The relative Weil groups: `ℝ^×` and `W_ℝ`. -/
def Wb : Bool → Type
  | false => ℝˣ
  | true => Real.weilGroup

instance groupWb : ∀ b, Group (Wb b)
  | false => inferInstanceAs (Group ℝˣ)
  | true => inferInstanceAs (Group Real.weilGroup)

/-- The topologies: `ℝ^×` and `W_ℝ ⊆ ℍ^×`. -/
instance topWb : ∀ b, TopologicalSpace (Wb b)
  | false => inferInstanceAs (TopologicalSpace ℝˣ)
  | true => inferInstanceAs (TopologicalSpace Real.weilGroup)

instance isTopologicalGroupWb : ∀ b, IsTopologicalGroup (Wb b)
  | false => inferInstanceAs (IsTopologicalGroup ℝˣ)
  | true => inferInstanceAs (IsTopologicalGroup Real.weilGroup)

/-- The extensions. -/
def extB : ∀ b, GroupExtension (Multiplicative (Ab b)) (Wb b) (Γb b)
  | false => extR
  | true => extC

theorem isWeilExtension_extB : ∀ b, (extB b).IsWeilExtension (uB b)
  | false => isWeilExtension_extR
  | true => isWeilExtension_extC

theorem isOpen_range_extB : ∀ b, IsOpen (Set.range (extB b).inl)
  | false => by
    change IsOpen (Set.range inlR)
    rw [inlR_surjective.range_eq]
    exact isOpen_univ
  | true => isOpen_range_inlC

/-- Restriction `Gal(ℂ/ℝ) → Gal(ℝ/ℝ)`. -/
def resB : ∀ {i j : Bool}, i ≤ j → Γb j →* Γb i
  | false, false, _ => MonoidHom.id _
  | true, true, _ => MonoidHom.id _
  | false, true, _ => 1
  | true, false, h => absurd h not_true_le_false

/-- The transition maps. -/
def trB : ∀ {i j : Bool}, i ≤ j → Wb j →* Wb i
  | false, false, _ => MonoidHom.id _
  | true, true, _ => MonoidHom.id _
  | false, true, _ => trN
  | true, false, h => absurd h not_true_le_false

/-- The class `u_{ℂ/ℝ}` is nonzero: the factor set `j² = -1` is not a coboundary, since
`-1` is not a norm `z̄ z` from `ℂ^×`. -/
theorem uC_ne_zero : uC ≠ 0 := by
  intro h
  rw [uC, groupCohomology.H2π_eq_zero_iff] at h
  obtain ⟨g, hg⟩ := h
  have h11 := congrFun hg (1, 1)
  have hcc := congrFun hg (Complex.conjAe, Complex.conjAe)
  simp only [groupCohomology.d₁₂_hom_apply] at h11 hcc
  have f11 : fCocC (1, 1) = 0 := if_neg fun h => conjAe_ne_one h.1.symm
  have fcc : fCocC (Complex.conjAe, Complex.conjAe) = ofU (-1) := if_pos ⟨rfl, rfl⟩
  change _ = fCocC (1, 1) at h11
  change _ = fCocC (Complex.conjAe, Complex.conjAe) at hcc
  rw [f11, map_one, Module.End.one_apply, mul_one, sub_self, zero_add] at h11
  rw [fcc, conjAe_mul_self, h11, sub_zero] at hcc
  obtain ⟨z, hz⟩ := exists_ofU (g Complex.conjAe)
  rw [hz, rho_ofU, ofU_add] at hcc
  have hzz : Complex.conjAe (z : ℂ) * z = -1 :=
    congrArg (fun a : repC => ((toU a : ℂˣ) : ℂ)) hcc
  rw [Complex.conjAe_coe, mul_comm, Complex.mul_conj] at hzz
  have hre := congrArg Complex.re hzz
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith [Complex.normSq_nonneg (z : ℂ)]

end WeilSystemReal

namespace ComplementaryLemmas.WeilSystemReal

open _root_.WeilSystemReal

/-- The quaternion `√x` for `x > 0`, `√|x| j` for `x < 0`. -/
def sectionQ (x : ℝ) : ℍ[ℝ] := √x • (1 : ℍ[ℝ]) + √(-x) • qt jW

theorem sectionQ_eq (x : ℝ) : sectionQ x = ⟨√x, 0, √(-x), 0⟩ := by
  have h1 : (qt jW).re = 0 := rfl
  have h2 : (qt jW).imI = 0 := rfl
  have h3 : (qt jW).imJ = 1 := rfl
  have h4 : (qt jW).imK = 0 := rfl
  ext <;> simp [sectionQ, h1, h2, h3, h4]

theorem sectionQ_ne_zero (x : ℝˣ) : sectionQ x ≠ 0 := fun h => by
  rw [sectionQ_eq] at h
  have h1 : √(x : ℝ) = 0 := congrArg QuaternionAlgebra.re h
  have h2 : √(-(x : ℝ)) = 0 := congrArg QuaternionAlgebra.imJ h
  rw [Real.sqrt_eq_zero'] at h1 h2
  exact x.ne_zero (le_antisymm h1 (neg_nonpos.1 h2))

/-- The section `x ↦ √x`, `-x ↦ √x j` (`x > 0`) of the transition map. -/
def sectionN (x : ℝˣ) : Real.weilGroup := ⟨Units.mk0 (sectionQ x) (sectionQ_ne_zero x), by
  change (_ ∧ _) ∨ (_ ∧ _)
  rw [Units.val_mk0, sectionQ_eq]
  rcases le_total (x : ℝ) 0 with h | h
  · exact Or.inr ⟨Real.sqrt_eq_zero'.2 h, rfl⟩
  · exact Or.inl ⟨Real.sqrt_eq_zero'.2 (neg_nonpos.2 h), rfl⟩⟩

theorem trN_sectionN (x : ℝˣ) : trN (sectionN x) = x := Units.ext <| by
  change normW (sectionQ x) = x
  rw [sectionQ_eq]
  change √(x : ℝ) ^ 2 + 0 ^ 2 - √(-(x : ℝ)) ^ 2 - 0 ^ 2 = x
  rcases le_total (x : ℝ) 0 with h | h
  · rw [Real.sqrt_eq_zero'.2 h, Real.sq_sqrt (neg_nonneg.2 h)]
    ring
  · rw [Real.sqrt_eq_zero'.2 (neg_nonpos.2 h), Real.sq_sqrt h]
    ring

theorem continuous_sectionN : Continuous sectionN := by
  have hc : Continuous fun x : ℝˣ => sectionQ x :=
    (Units.continuous_val.sqrt.smul continuous_const).add
      (Units.continuous_val.neg.sqrt.smul continuous_const)
  exact (Units.continuous_iff.2 ⟨hc, hc.inv₀ sectionQ_ne_zero⟩).subtype_mk _

/-- The norm `W_ℝ → ℝ^×` is a quotient map: it has a continuous section. -/
theorem isQuotientMap_trN : Topology.IsQuotientMap trN :=
  .of_comp continuous_sectionN continuous_trN
    ((funext trN_sectionN : trN ∘ sectionN = id) ▸ .id)

theorem isQuotientMap_trB : ∀ {i j : Bool} (h : i ≤ j), Topology.IsQuotientMap (trB h)
  | false, false, _ => .id
  | true, true, _ => .id
  | false, true, _ => isQuotientMap_trN
  | true, false, h => absurd h not_true_le_false

/-- `Gal(ℝ/ℝ)` and `Gal(ℂ/ℝ)` are finite. -/
theorem finiteΓb : ∀ b, Finite (Γb b)
  | false => inferInstanceAs (Finite (ℝ ≃ₐ[ℝ] ℝ))
  | true => inferInstanceAs (Finite (ℂ ≃ₐ[ℝ] ℂ))

/-- The inclusion `ℝ^× ⊆ ℂ^×`. -/
def inclN : repR →+ repC where
  toFun a := ofU (Units.map (algebraMap ℝ ℂ).toMonoidHom (Additive.toMul a))
  map_zero' := congrArg ofU (map_one _)
  map_add' _ _ := congrArg ofU (map_mul _ _ _)

theorem toU_inclN (a : repR) : ((toU (inclN a) : ℂˣ) : ℂ) = ((Additive.toMul a : ℝˣ) : ℝ) := rfl

theorem injective_inclN : Function.Injective inclN := fun a b h => by
  have h1 : ((toU (inclN a) : ℂˣ) : ℂ) = ((toU (inclN b) : ℂˣ) : ℂ) := by rw [h]
  rw [toU_inclN, toU_inclN, Complex.ofReal_inj] at h1
  exact Units.ext h1

theorem ρ_inclN (σ : ℂ ≃ₐ[ℝ] ℂ) (a : repR) : repC.ρ σ (inclN a) = inclN (repR.ρ 1 a) := by
  rw [map_one, Module.End.one_apply]
  exact congrArg ofU (Units.ext (σ.commutes ((Additive.toMul a : ℝˣ) : ℝ)))

theorem exists_inclN_eq (a : repC) (ha : repC.ρ Complex.conjAe a = a) : ∃ b, inclN b = a := by
  have h1 : starRingEnd ℂ ((toU a : ℂˣ) : ℂ) = ((toU a : ℂˣ) : ℂ) :=
    congrArg (fun x : repC => ((toU x : ℂˣ) : ℂ)) ha
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h1
  have hr0 : r ≠ 0 := fun h0 => (toU a : ℂˣ).ne_zero (hr.trans (h0 ▸ Complex.ofReal_zero))
  exact ⟨Additive.ofMul (Units.mk0 r hr0), congrArg ofU (Units.ext hr.symm)⟩

/-- The inclusions of the modules. -/
def inclB : ∀ {i j : Bool}, i ≤ j → Ab i →+ Ab j
  | false, false, _ => AddMonoidHom.id _
  | true, true, _ => AddMonoidHom.id _
  | false, true, _ => inclN
  | true, false, h => absurd h not_true_le_false

theorem injective_inclB : ∀ {i j : Bool} (h : i ≤ j), Function.Injective (inclB h)
  | false, false, _ => Function.injective_id
  | true, true, _ => Function.injective_id
  | false, true, _ => injective_inclN
  | true, false, h => absurd h not_true_le_false

theorem ρ_inclB : ∀ {i j : Bool} (h : i ≤ j) (σ : Γb j) (a : Ab i),
    (Ab j).ρ σ (inclB h a) = inclB h ((Ab i).ρ (resB h σ) a)
  | false, false, _, _, _ => rfl
  | true, true, _, _, _ => rfl
  | false, true, _, σ, a => ρ_inclN σ a
  | true, false, h, _, _ => absurd h not_true_le_false

theorem exists_inclB_eq : ∀ {i j : Bool} (h : i ≤ j) (a : Ab j),
    (∀ σ ∈ (resB h).ker, (Ab j).ρ σ a = a) → ∃ b, inclB h b = a
  | false, false, _, a, _ => ⟨a, rfl⟩
  | true, true, _, a, _ => ⟨a, rfl⟩
  | false, true, _, a, ha => exists_inclN_eq a (ha _ (MonoidHom.mem_ker.2 rfl))
  | true, false, h, _, _ => absurd h not_true_le_false

/-- For `F_i = F_j` the group `W_{F_i}^c` is trivial, as `C_{F_i}` is abelian. -/
theorem ker_id_eq_weilCommutator {A W Γ : Type*} [CommGroup A] [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [T1Space W] [Group Γ] (E : GroupExtension A W Γ) :
    (MonoidHom.id W).ker = E.rightHom.weilCommutator (MonoidHom.id Γ).ker := by
  have h1 : (MonoidHom.id Γ).ker.comap E.rightHom = E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.comap_ker]
    rfl
  have h2 : ⁅E.inl.range, E.inl.range⁆ = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    rintro _ ⟨a, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  rw [MonoidHom.weilCommutator, h1, h2]
  exact SetLike.coe_injective (closure_singleton.symm)

/-- For `F_i = F_j` the transfer is the identity of `C_{F_i}`. -/
theorem extensionTransfer_ker_id {W Γ : Type} [Group Γ] [Finite Γ] [Group W] {A : Rep ℤ Γ}
    {E : GroupExtension (Multiplicative A) W Γ} {u : groupCohomology.H2 A}
    (hE : E.IsWeilExtension u) (w : (MonoidHom.id Γ).ker.comap E.rightHom) (b : A)
    (h : (w : W) = E.inl (.ofAdd b)) :
    ComplementaryLemmas.extensionTransfer E (MonoidHom.id Γ).ker w = .ofAdd b := by
  obtain ⟨w, hw⟩ := w
  obtain rfl : w = E.inl (.ofAdd b) := h
  rw [ComplementaryLemmas.extensionTransfer_inl hE]
  let _ : Unique (MonoidHom.id Γ).ker := ⟨⟨1⟩, fun σ => Subtype.ext σ.2⟩
  rw [finsum_unique]
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun (map_one A.ρ) b)

open scoped commutatorElement in
/-- An element of `ℂ^×` of norm `1` is a commutator `[j, v] = v̄/v` in `W_ℝ`. -/
theorem ker_trN : trN.ker = extC.rightHom.weilCommutator ⊤ := by
  refine le_antisymm (fun w hw => Subgroup.le_topologicalClosure _ ?_)
    (Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ => ?_)
      (isClosed_singleton.preimage continuous_trN))
  · have h1 : normW (qt w) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hw)
    rcases isC_or_isJ w with hC | hJ
    · obtain ⟨z, rfl⟩ : ∃ z : ℂˣ, inlC (.ofAdd (ofU z)) = w := by
        obtain ⟨a, ha⟩ : w ∈ extC.inl.range := by
          rw [extC.range_inl_eq_ker_rightHom]
          exact rightHomC_of_isC hC
        exact ⟨toU (Multiplicative.toAdd a), ha⟩
      have h2 : ‖(z : ℂ)‖ ^ 2 = 1 := by
        rw [← h1, qt_inlC_ofU, normW, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
          Quaternion.imK_coeComplex]
        ring
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1
        ((pow_eq_one_iff_of_nonneg (norm_nonneg (z : ℂ)) two_ne_zero).1 h2)
      let v : ℂˣ := Units.mk0 (Complex.exp ((-θ / 2 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
      have h3 : Complex.conjAe • v = z * v := Units.ext <| by
        change starRingEnd ℂ (Complex.exp ((-θ / 2 : ℝ) * Complex.I)) =
          z * Complex.exp ((-θ / 2 : ℝ) * Complex.I)
        rw [← Complex.exp_conj, ← hθ, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        congr 1
        push_cast
        ring
      have h4 := mul_inlC jW (ofU v)
      rw [rightHomC_jW, rho_ofU, h3, ← ofU_add, ofAdd_add, map_mul, mul_assoc] at h4
      have h5 : inlC (.ofAdd (ofU z)) = ⁅jW, inlC (.ofAdd (ofU v))⁆ := by
        rw [commutatorElement_def, h4]
        group
      rw [h5]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · obtain ⟨h2, h3⟩ := hJ
      rw [normW, h2, h3] at h1
      linarith [sq_nonneg (qt w).imJ, sq_nonneg (qt w).imK]
  · rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

open Classical in
theorem univ_gal [Fintype (⊤ : Subgroup (ℂ ≃ₐ[ℝ] ℂ))] :
    (Finset.univ : Finset (⊤ : Subgroup (ℂ ≃ₐ[ℝ] ℂ))) = {1, ⟨Complex.conjAe, trivial⟩} := by
  refine (Finset.eq_univ_iff_forall.2 fun σ => ?_).symm
  rcases galC_cases σ with h | h
  · exact Finset.mem_insert.2 (Or.inl (Subtype.ext h))
  · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Subtype.ext h)))

theorem one_ne_conjAe : (1 : (⊤ : Subgroup (ℂ ≃ₐ[ℝ] ℂ))) ≠ ⟨Complex.conjAe, trivial⟩ :=
  fun h => conjAe_ne_one (congrArg Subtype.val h).symm

/-- The transfer `W_ℝ → ℂ^×` maps `j` to `j² = -1`. -/
theorem extensionTransfer_jW :
    ComplementaryLemmas.extensionTransfer extC ⊤ ⟨jW, Subgroup.mem_comap.2 trivial⟩ =
      .ofAdd (ofU (-1)) := by
  classical
  have := Fintype.ofFinite (⊤ : Subgroup (ℂ ≃ₐ[ℝ] ℂ))
  have h1 : sC 1 = 1 := if_pos rfl
  have h2 : sC Complex.conjAe = jW := if_neg conjAe_ne_one
  rw [ComplementaryLemmas.extensionTransfer_eq_finprod extC ⊤ _ (fun σ => sC σ) (fun σ => ?_)
    (fun σ => .ofAdd (if σ = 1 then 0 else ofU (-1))) (fun σ => ?_), finprod_eq_prod_of_fintype,
    univ_gal, Finset.prod_pair one_ne_conjAe]
  · rw [if_pos rfl, if_neg one_ne_conjAe.symm, ofAdd_zero, one_mul]
  · rcases galC_cases σ with h | h
    · rw [h, h1, map_one]
    · rw [h, h2]
      exact rightHomC_jW
  · change jW * sC σ = sC (rightHomC jW * σ) * inlC (.ofAdd (if σ = 1 then 0 else ofU (-1)))
    rw [rightHomC_jW]
    rcases galC_cases σ with h | h
    · rw [if_pos (Subtype.ext h), h, h1, mul_one, mul_one, h2, ofAdd_zero, map_one, mul_one]
    · rw [if_neg fun h' => conjAe_ne_one (h.symm.trans (congrArg Subtype.val h')), h, h2,
        conjAe_mul_self, h1, one_mul]
      refine Subtype.ext (Units.ext ?_)
      change qt jW * qt jW = qt (inlC (.ofAdd (ofU (-1))))
      rw [qt_inlC_ofU, qt_jW_mul_self]
      ext <;> simp

/-- The norm `W_ℝ → ℝ^×` is the transfer `W_ℝ → ℂ^×`. -/
theorem transfer_trN {H : Subgroup (ℂ ≃ₐ[ℝ] ℂ)} (hH : H = ⊤) (w : H.comap extC.rightHom)
    (b : repR) (h : trN w = extR.inl (.ofAdd b)) :
    ComplementaryLemmas.extensionTransfer extC H w = .ofAdd (inclN b) := by
  subst hH
  classical
  have := Fintype.ofFinite (⊤ : Subgroup (ℂ ≃ₐ[ℝ] ℂ))
  have key : ∀ z : ℂˣ, ComplementaryLemmas.extensionTransfer extC ⊤
      ⟨extC.inl (.ofAdd (ofU z)), Subgroup.mem_comap.2 trivial⟩ =
        .ofAdd (inclN (Additive.ofMul (trN (extC.inl (.ofAdd (ofU z)))))) := fun z => by
    rw [ComplementaryLemmas.extensionTransfer_inl isWeilExtension_extC, finsum_eq_sum_of_fintype, univ_gal,
      Finset.sum_pair one_ne_conjAe]
    refine congrArg Multiplicative.ofAdd (congrArg ofU (Units.ext ?_))
    change (1 : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ) * starRingEnd ℂ z = (normW ((z : ℂ) : ℍ[ℝ]) : ℂ)
    rw [AlgEquiv.one_apply, Complex.mul_conj, Complex.normSq_apply, normW]
    simp [sq]
  obtain ⟨w, hw⟩ := w
  obtain rfl : Additive.ofMul (trN w) = b := congrArg Additive.ofMul h
  have hC : ∀ w, IsC (qt w) → ∃ z : ℂˣ, extC.inl (.ofAdd (ofU z)) = w := fun w hC => by
    obtain ⟨a, ha⟩ : w ∈ extC.inl.range := by
      rw [extC.range_inl_eq_ker_rightHom]
      exact rightHomC_of_isC hC
    exact ⟨toU (Multiplicative.toAdd a), ha⟩
  rcases isC_or_isJ w with h1 | h1
  · obtain ⟨z, rfl⟩ := hC w h1
    exact key z
  · obtain ⟨z, hz⟩ := hC (w * jW) (isC_mul_of_isJ_isJ h1 ⟨rfl, rfl⟩)
    have h2 := key z
    have h3 : inclN (Additive.ofMul (trN jW)) = ofU (-1) := congrArg ofU (Units.ext (by
      change ((normW (qt jW) : ℝ) : ℂ) = -1
      have h1 : (qt jW).re = 0 := rfl
      have h2 : (qt jW).imI = 0 := rfl
      have h3 : (qt jW).imJ = 1 := rfl
      have h4 : (qt jW).imK = 0 := rfl
      simp [normW, h1, h2, h3, h4]))
    have h4 : inclN (Additive.ofMul (trN (w * jW))) =
        inclN (Additive.ofMul (trN w)) + ofU (-1) :=
      (congrArg (fun x => inclN (Additive.ofMul x)) (map_mul trN w jW)).trans
        ((map_add inclN _ _).trans (congrArg _ h3))
    simp only [hz] at h2
    rw [h4, ofAdd_add, ← extensionTransfer_jW] at h2
    have h5 := map_mul (ComplementaryLemmas.extensionTransfer extC ⊤) ⟨w, hw⟩
      ⟨jW, Subgroup.mem_comap.2 trivial⟩
    rw [MulMemClass.mk_mul_mk, h2] at h5
    exact (mul_right_cancel h5).symm

end ComplementaryLemmas.WeilSystemReal

open WeilSystemReal ComplementaryLemmas.WeilSystemReal in
/-- The Weil system of the class formation `(Gal(ℂ/ℝ), ℂ^×)` over the layers `ℝ ⊆ ℂ`
(Milne, *Arithmetic duality theorems*, §8, Example 8.1(b) and case (d)): `W_{ℝ/ℝ} = ℝ^×`,
`W_{ℂ/ℝ} = W_ℝ ⊆ ℍ^×` with class `u_{ℂ/ℝ} ≠ 0` (`WeilSystemReal.uC_ne_zero`), usual topologies
(`ℂ^×` open in `W_ℝ`, the norm `W_ℝ → ℝ^×` continuous); its limit is `W_ℝ`.
Catalogue: nt-con-weil-group. -/
def WeilSystem.wsReal_prepWitness : WeilSystem Bool where
  Γ := Γb
  group := groupΓb
  finite := finiteΓb
  A := Ab
  u := uB
  W := Wb
  groupW := groupWb
  topW := topWb
  isTopologicalGroupW := isTopologicalGroupWb
  ext := extB
  isWeilExtension := isWeilExtension_extB
  isOpen_range_inl := isOpen_range_extB
  res := resB
  incl := inclB
  injective_incl := injective_inclB
  incl_incl := by
    intro i j l hij hjl a
    cases i <;> cases j <;> cases l
    · rfl
    · rfl
    · exact absurd hjl not_true_le_false
    · rfl
    · exact absurd hij not_true_le_false
    · exact absurd hij not_true_le_false
    · exact absurd hjl not_true_le_false
    · rfl
  ρ_incl := ρ_inclB
  exists_incl_eq := exists_inclB_eq
  tr := trB
  isQuotientMap_tr := isQuotientMap_trB
  ker_tr := by
    intro i j h
    cases i <;> cases j
    · exact ker_id_eq_weilCommutator extR
    · exact ker_trN.trans (congrArg _ MonoidHom.ker_one.symm)
    · exact absurd h not_true_le_false
    · exact ker_id_eq_weilCommutator extC
  transfer_tr := by
    intro i j h w b hw
    cases i <;> cases j
    · exact extensionTransfer_ker_id isWeilExtension_extR w b hw
    · exact transfer_trN MonoidHom.ker_one w b hw
    · exact absurd h not_true_le_false
    · exact extensionTransfer_ker_id isWeilExtension_extC w b hw
  rightHom_tr := by
    intro i j h w
    cases i <;> cases j
    · exact (galR_eq_one _).trans (galR_eq_one _).symm
    · exact (galR_eq_one _).trans (galR_eq_one _).symm
    · exact absurd h not_true_le_false
    · rfl
  tr_refl i w := by cases i <;> rfl
  tr_tr := by
    intro i j l hij hjl w
    cases i <;> cases j <;> cases l
    · rfl
    · rfl
    · exact absurd hjl not_true_le_false
    · rfl
    · exact absurd hij not_true_le_false
    · exact absurd hij not_true_le_false
    · exact absurd hjl not_true_le_false
    · rfl

/-- The limit of `WeilSystem.wsReal_prepWitness` is `W_ℝ` (its top layer). -/
theorem WeilSystem.bijective_eval_wsReal_prepWitness :
    Function.Bijective (fun w : WeilSystem.wsReal_prepWitness.weilGroup =>
      (w : ∀ i, WeilSystem.wsReal_prepWitness.W i) ⊤) :=
  WeilSystem.wsReal_prepWitness.bijective_eval_top

namespace ComplementaryLemmas

/-- `W_i` is the relative Weil group `W_j/W_{F_i}^c`, as a topological group. -/
theorem weilSystem_exists_isHomeomorph {ι : Type} [Preorder ι] (S : WeilSystem ι) {i j : ι}
    (h : i ≤ j) : ∃ e : (S.ext j).rightHom.RelativeWeilGroup (S.res h).ker →* S.W i,
      IsHomeomorph e ∧ ∀ w : S.W j, e w = S.tr h w := by
  let e : (S.ext j).rightHom.RelativeWeilGroup (S.res h).ker →* S.W i :=
    QuotientGroup.lift _ (S.tr h) (S.ker_tr h).ge
  have h1 : Continuous e := (S.continuous_tr h).quotient_lift _
  refine ⟨e, isHomeomorph_iff_isQuotientMap_injective.2 ⟨.of_comp continuous_quotient_mk' h1
    (S.isQuotientMap_tr h), (injective_iff_map_eq_one e).2 fun x hx => ?_⟩, fun _ => rfl⟩
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff w).2 ((S.ker_tr h).le hx)

/-- On `C_{F_j}` the transition `W_j → W_i` is the norm `a ↦ Σ_σ σa`, `σ ∈ Gal(F_j/F_i)`, with
values in `C_{F_i} ⊆ C_{F_j}`. -/
theorem weilSystem_tr_inl {ι : Type} [Preorder ι] (S : WeilSystem ι) {i j : ι}
    (h : i ≤ j) (a : S.A j) (b : S.A i) (hb : S.incl h b = ∑ᶠ σ : (S.res h).ker, (S.A j).ρ σ a) :
    S.tr h ((S.ext j).inl (.ofAdd a)) = (S.ext i).inl (.ofAdd b) := by
  have h1 : (S.ext j).rightHom ((S.ext j).inl (.ofAdd a)) = 1 := (S.ext j).rightHom_inl _
  obtain ⟨x, hx⟩ : S.tr h ((S.ext j).inl (.ofAdd a)) ∈ (S.ext i).inl.range := by
    rw [(S.ext i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker, S.rightHom_tr, h1, map_one]
  have h2 := S.transfer_tr h ⟨(S.ext j).inl (.ofAdd a), Subgroup.mem_comap.2 (h1 ▸ one_mem _)⟩
    (Multiplicative.toAdd x) hx.symm
  rw [extensionTransfer_inl (S.isWeilExtension j)] at h2
  rw [← hx, S.injective_incl h (hb.trans (Multiplicative.ofAdd.injective h2)), ofAdd_toAdd]

/-- For a sequence of extensions `F_0 ⊆ F_1 ⊆ ⋯` the Weil group `lim W_{F_i/K}` maps onto every
`W_{F_i/K}`. -/
theorem weilSystem_surjective_eval (S : WeilSystem ℕ) (i : ℕ) :
    Function.Surjective (fun w : S.weilGroup => (w : ∀ i, S.W i) i) := by
  intro x
  let y : ∀ k, S.W (i + k) := fun k => Nat.rec (motive := fun k => S.W (i + k)) x
    (fun k y => Function.surjInv (S.isQuotientMap_tr (Nat.le_succ (i + k))).surjective y) k
  have hy : ∀ k, S.tr (Nat.le_succ (i + k)) (y (k + 1)) = y k := fun k =>
    Function.surjInv_eq _ _
  have hy' : ∀ k l (h : k ≤ l), S.tr (Nat.add_le_add_left h i) (y l) = y k := by
    intro k l h
    induction l, h using Nat.le_induction with
    | base => exact S.tr_refl _ _
    | succ l h ih =>
      rw [← ih, ← hy l]
      exact (S.tr_tr _ _ _).symm
  refine ⟨⟨fun k => S.tr (Nat.le_add_left k i) (y k), fun k l h => ?_⟩, ?_⟩
  · change S.tr h (S.tr _ (y l)) = S.tr _ (y k)
    rw [S.tr_tr, ← hy' k l h, S.tr_tr]
  · exact hy' 0 i (Nat.zero_le i)

/-- An extension of `Γ` by the module `A` is a Weil extension: its factor sets are cocycles. -/
theorem exists_isWeilExtension {Γ W : Type} [Group Γ] [Group W] {A : Rep ℤ Γ}
    (E : GroupExtension (Multiplicative A) W Γ)
    (hE : ∀ (w : W) (a : A), w * E.inl (.ofAdd a) * w⁻¹ = E.inl (.ofAdd (A.ρ (E.rightHom w) a))) :
    ∃ u, E.IsWeilExtension u := by
  let s := Function.surjInv E.rightHom_surjective
  have hs : ∀ σ, E.rightHom (s σ) = σ := Function.surjInv_eq _
  have h1 : ∀ p : Γ × Γ, ∃ a : A,
      E.inl (.ofAdd a) = s p.1 * s p.2 * (s (p.1 * p.2))⁻¹ := fun p => by
    have : s p.1 * s p.2 * (s (p.1 * p.2))⁻¹ ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, hs,
        mul_inv_cancel]
    obtain ⟨a, ha⟩ := this
    exact ⟨Multiplicative.toAdd a, ha⟩
  choose f hf using h1
  have hcoc : f ∈ groupCohomology.cocycles₂ A := by
    rw [groupCohomology.mem_cocycles₂_iff]
    intro g h j
    apply Multiplicative.ofAdd.injective
    apply E.inl_injective
    have e1 : E.inl (.ofAdd (A.ρ g (f (h, j)))) = s g * E.inl (.ofAdd (f (h, j))) * (s g)⁻¹ := by
      rw [hE, hs]
    rw [add_comm (f (g * h, j)), ofAdd_add, ofAdd_add, map_mul, map_mul, e1, hf, hf, hf, hf,
      mul_assoc g]
    group
  exact ⟨groupCohomology.H2π A ⟨f, hcoc⟩, hE, s, ⟨f, hcoc⟩, hs, fun σ τ => hf (σ, τ), rfl⟩

namespace WeilSystemFinite

open Nat

/-- `Gal(F_n/F)` for the extension `F_n` of degree `n!` of a finite field `F`. -/
abbrev Gal (n : ℕ) : Type := Multiplicative (ZMod n !)

instance (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩

/-- The module `ℤ` of the class formation of a finite field. -/
abbrev mod (n : ℕ) : Rep ℤ (Gal n) := Rep.trivial ℤ (Gal n) ℤ

/-- `ℤ → ℤ`, `a ↦ n! a`. -/
def inl (n : ℕ) : Multiplicative (mod n) →* Multiplicative ℤ :=
  (AddMonoidHom.mulLeft ((n ! : ℕ) : ℤ)).toMultiplicative

/-- The extension `0 → ℤ → ℤ → ℤ/n! → 0`. -/
def ext (n : ℕ) : GroupExtension (Multiplicative (mod n)) (Multiplicative ℤ) (Gal n) where
  inl := inl n
  rightHom := (Int.castAddHom (ZMod n !)).toMultiplicative
  inl_injective a b h := mul_left_cancel₀ (M₀ := ℤ) (Nat.cast_ne_zero.2 n.factorial_ne_zero) h
  range_inl_eq_ker_rightHom := by
    ext w
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    refine Iff.trans ?_ (ZMod.intCast_zmod_eq_zero_iff_dvd (Multiplicative.toAdd w) n !).symm
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  rightHom_surjective := ZMod.intCast_surjective

theorem exists_isWeilExtension_ext (n : ℕ) : ∃ u, (ext n).IsWeilExtension u :=
  exists_isWeilExtension (ext n) fun w a => by
    rw [mul_comm w, mul_inv_cancel_right]
    rfl

/-- `Gal(F_n/F) → Gal(F_m/F)`, the reduction `ℤ/n! → ℤ/m!`. -/
def res {m n : ℕ} (h : m ≤ n) : Gal n →* Gal m :=
  (ZMod.castHom (factorial_dvd_factorial h) (ZMod m !)).toAddMonoidHom.toMultiplicative

theorem card_ker_res {m n : ℕ} (h : m ≤ n) : Nat.card (res h).ker * m ! = n ! := by
  have h1 : Function.Surjective (res h) := ZMod.castHom_surjective (factorial_dvd_factorial h)
  have h2 := (res h).ker.card_mul_index
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.2 h1, Subgroup.card_top,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod m !)),
    Nat.card_congr (Multiplicative.toAdd (α := ZMod n !)), Nat.card_zmod, Nat.card_zmod] at h2

theorem extensionTransfer_ext {m n : ℕ} (h : m ≤ n) (w : (res h).ker.comap (ext n).rightHom)
    (b : ℤ) (hw : (w : Multiplicative ℤ) = (ext m).inl (.ofAdd b)) :
    ComplementaryLemmas.extensionTransfer (ext n) (res h).ker w = .ofAdd b := by
  obtain ⟨w, hw'⟩ := w
  obtain rfl : w = (ext m).inl (.ofAdd b) := hw
  have := Fintype.ofFinite (res h).ker
  have h1 : (⟨(ext m).inl (.ofAdd b), hw'⟩ : (res h).ker.comap (ext n).rightHom) ^
      Nat.card (res h).ker = ⟨(ext n).inl (.ofAdd b), Subgroup.mem_comap.2
        ((ext n).rightHom_inl _ ▸ one_mem _)⟩ := Subtype.ext <| by
    change Nat.card (res h).ker • (((m ! : ℕ) : ℤ) * b) = ((n ! : ℕ) : ℤ) * b
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, card_ker_res h]
  have h2 := congrArg (ComplementaryLemmas.extensionTransfer (ext n) (res h).ker) h1
  rw [map_pow, ComplementaryLemmas.extensionTransfer_inl (exists_isWeilExtension_ext n).choose_spec,
    finsum_eq_sum_of_fintype] at h2
  have h3 : Nat.card (res h).ker • Multiplicative.toAdd (ComplementaryLemmas.extensionTransfer (ext n)
      (res h).ker ⟨(ext m).inl (.ofAdd b), hw'⟩) = Nat.card (res h).ker • b := by
    refine (congrArg Multiplicative.toAdd h2).trans ?_
    change ∑ _ : (res h).ker, b = _
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  exact congrArg Multiplicative.ofAdd (smul_right_injective ℤ Nat.card_pos.ne' h3)

/-- The Weil group of a finite field: all `W_{F_n/F}` are `ℤ`. -/
def weilSystem : WeilSystem ℕ where
  Γ := Gal
  A := mod
  u n := (exists_isWeilExtension_ext n).choose
  W _ := Multiplicative ℤ
  ext := ext
  isWeilExtension n := (exists_isWeilExtension_ext n).choose_spec
  isOpen_range_inl _ := isOpen_discrete _
  res := res
  incl _ := AddMonoidHom.id ℤ
  injective_incl _ := Function.injective_id
  incl_incl _ _ _ := rfl
  ρ_incl _ _ _ := rfl
  exists_incl_eq _ a _ := ⟨a, rfl⟩
  tr _ := MonoidHom.id _
  isQuotientMap_tr _ := .id
  ker_tr h := by
    rw [MonoidHom.weilCommutator, Subgroup.commutator_eq_bot_iff_le_centralizer.2 fun x _ =>
      Subgroup.mem_centralizer_iff.2 fun y _ => mul_comm y x]
    exact SetLike.coe_injective (closure_singleton.symm)
  rightHom_tr {i _} h w := congrArg Multiplicative.ofAdd
    (map_intCast (ZMod.castHom (factorial_dvd_factorial h) (ZMod i !)) _).symm
  transfer_tr h w b hw := extensionTransfer_ext h w b hw
  tr_refl _ _ := rfl
  tr_tr _ _ _ := rfl

/-- The Weil group of a finite field is `ℤ`. -/
theorem bijective_eval_weilSystem (n : ℕ) : Function.Bijective
    (fun w : weilSystem.weilGroup => ((w : ∀ i, weilSystem.W i) n : Multiplicative ℤ)) := by
  have h : ∀ (w : weilSystem.weilGroup) (i j : ℕ), i ≤ j →
      ((w : ∀ i, weilSystem.W i) j : Multiplicative ℤ) = (w : ∀ i, weilSystem.W i) i :=
    fun w i j h => w.2 h
  refine ⟨fun w w' h' => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun _ _ _ => rfl⟩,
    rfl⟩⟩
  exact ((h w 0 i (Nat.zero_le i)).trans (h w 0 n (Nat.zero_le n)).symm).trans
    (h'.trans ((h w' 0 n (Nat.zero_le n)).trans (h w' 0 i (Nat.zero_le i)).symm))

end WeilSystemFinite

end ComplementaryLemmas

/-- `W ⧸ ⊤` has one element. -/
local instance subsingletonQuotientTop {W : Type*} [Group W] :
    Subsingleton (W ⧸ (⊤ : Subgroup W)) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ => QuotientGroup.eq.2 trivial⟩

/-- `F = K`, `M'` a trivial module: `Cor : H¹(C_K, M') → H¹(W_{K/K}, M')` is the identity. -/
theorem Subgroup.corestriction_top {W M : Type*} [Group W] [AddCommGroup M]
    [DistribMulAction W M] (htriv : ∀ (w : W) (m : M), w • m = m)
    (s : W ⧸ (⊤ : Subgroup W) → W) (hs : ∀ x, (s x : W ⧸ ⊤) = x)
    (α : (⊤ : Subgroup W) →* Multiplicative M) (w : W) :
    (⊤ : Subgroup W).corestriction s hs α w = Multiplicative.toAdd (α ⟨w, trivial⟩) := by
  have key : ∀ (r : W) (h : r⁻¹ * w * r ∈ (⊤ : Subgroup W)),
      α ⟨r⁻¹ * w * r, h⟩ = α ⟨w, trivial⟩ := by
    intro r h
    rw [show (⟨r⁻¹ * w * r, h⟩ : (⊤ : Subgroup W)) = ⟨r, trivial⟩⁻¹ * ⟨w, trivial⟩ * ⟨r, trivial⟩
      from rfl, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have e : s ((w⁻¹ * s 1 : W) : W ⧸ (⊤ : Subgroup W)) = s 1 := congrArg s (Subsingleton.elim _ _)
  rw [Subgroup.corestriction, finsum_eq_single _ 1 (fun x hx => absurd (Subsingleton.elim x 1) hx)]
  simp only [e]
  rw [htriv, key]

/-- `Multiplicative ℤ` acting on `(ℤ/2)²` by swapping the coordinates. -/
local instance swapAction : DistribMulAction (Multiplicative ℤ) (ZMod 2 × ZMod 2) :=
  DistribMulAction.compHom _ (zpowersHom _ (LinearEquiv.prodComm ℤ (ZMod 2) (ZMod 2)))

/-- `Cor` carries the action of the coset representatives: for `C = W = ℤ` acting on `(ℤ/2)²` by
swapping, `α(1) = (1, 0)` and the representative `1`, `Cor(α)(1) = 1 · α(1) = (0, 1)`. -/
theorem Subgroup.corestriction_swap :
    (⊤ : Subgroup (Multiplicative ℤ)).corestriction (fun _ => Multiplicative.ofAdd 1)
      (fun _ => Subsingleton.elim _ _)
      ((zpowersHom _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))).comp
        (⊤ : Subgroup (Multiplicative ℤ)).subtype) (Multiplicative.ofAdd 1) = (0, 1) := by
  rw [Subgroup.corestriction, finsum_eq_single _ 1 (fun x hx => absurd (Subsingleton.elim x 1) hx)]
  decide

/-- `Multiplicative ℤ` acting trivially on `ℤ`. -/
local instance trivialIntAction : DistribMulAction (Multiplicative ℤ) ℤ where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- `Cor` sums over the cosets: for `W = ⟨t⟩ ≅ ℤ`, `C = ⟨t²⟩` of index 2 acting trivially on `ℤ`
and `α(t²) = 1`, `Cor(α)(t²) = 2` for any coset representatives `s`. -/
theorem Subgroup.corestriction_index_two
    (s : Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) → Multiplicative ℤ)
    (hs : ∀ x, (s x : Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) = x)
    [(Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).FiniteIndex]
    (α : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) →* Multiplicative ℤ)
    (hα : α ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩ = Multiplicative.ofAdd 1) :
    (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).corestriction s hs α
      (Multiplicative.ofAdd 2) = 2 := by
  have hmem : ∀ n : ℤ, Multiplicative.ofAdd n ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) ↔
      2 ∣ n := fun n => by
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← toAdd_ofAdd n, ← hk, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]⟩
  have hidx : (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).index = 2 := by
    refine Subgroup.index_eq_two_iff.2 ⟨Multiplicative.ofAdd 1, fun b => ?_⟩
    rw [← ofAdd_toAdd b, ← ofAdd_add, hmem, hmem]
    unfold Xor
    omega
  have key : ∀ (x : Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)))
      (p : (s x)⁻¹ * Multiplicative.ofAdd 2 * s (((Multiplicative.ofAdd 2)⁻¹ * s x :
        Multiplicative ℤ) : Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) ∈
          Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))),
      Multiplicative.toAdd (α ⟨_, p⟩) = 1 := fun x p => by
    have e : s (((Multiplicative.ofAdd 2)⁻¹ * s x : Multiplicative ℤ) :
        Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) = s x := by
      congr 1
      conv_rhs => rw [← hs x]
      rw [QuotientGroup.eq, mul_inv_rev, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subgroup.mem_zpowers _
    have e2 : (⟨_, p⟩ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) =
        ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩ :=
      Subtype.ext (by dsimp only; rw [e, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul])
    rw [e2, hα, toAdd_ofAdd]
  have : Fintype (Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) :=
    Fintype.ofFinite _
  rw [Subgroup.corestriction]
  refine (finsum_congr fun x => ?_).trans (?_ : ∑ᶠ _ : Multiplicative ℤ ⧸
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)), (1 : ℤ) = 2)
  · exact key x _
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← Subgroup.index, hidx]
  rfl

end
