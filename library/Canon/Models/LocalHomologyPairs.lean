import Canon.Models.MayerVietorisNatural
import Canon.AlgebraicTopology.SingularHomology.Excision

universe u

noncomputable section

open CategoryTheory Limits

namespace LocalHomologyPairs

section Abelian

variable {C : Type*} [Category C] [Abelian C]

/-- For `j ≫ i' = i`, the map of cokernels `X / A → X / A'` induced by the identity of `X`. -/
def cokRestr {X A A' : C} (i : A ⟶ X) (i' : A' ⟶ X) (j : A ⟶ A') (h : j ≫ i' = i) :
    cokernel i ⟶ cokernel i' :=
  cokernel.map i i' j (𝟙 X) (by rw [Category.comp_id, h])

/-- The map `X / A → X / A'` of `cokRestr` composed with `X → X / A` is `X → X / A'`. -/
theorem π_cokRestr {X A A' : C} (i : A ⟶ X) (i' : A' ⟶ X) (j : A ⟶ A') (h : j ≫ i' = i) :
    cokernel.π i ≫ cokRestr i i' j h = cokernel.π i' :=
  (cokernel.π_desc _ _ _).trans (Category.id_comp _)

variable {X A₀ A₁ A₂ S : C} {i₀ : A₀ ⟶ X} {i₁ : A₁ ⟶ X} {i₂ : A₂ ⟶ X} {s : S ⟶ X}
  {j₁ : A₀ ⟶ A₁} {j₂ : A₀ ⟶ A₂} {p₁ : A₁ ⟶ S} {p₂ : A₂ ⟶ S}

/-- The composite `X / A₀ → X / Aᵢ → X / S` does not depend on `i`. -/
theorem cokRestr_comp_eq (hj₁ : j₁ ≫ i₁ = i₀) (hj₂ : j₂ ≫ i₂ = i₀) (hp₁ : p₁ ≫ s = i₁)
    (hp₂ : p₂ ≫ s = i₂) : cokRestr i₀ i₁ j₁ hj₁ ≫ cokRestr i₁ s p₁ hp₁ =
      cokRestr i₀ i₂ j₂ hj₂ ≫ cokRestr i₂ s p₂ hp₂ := by
  refine coequalizer.hom_ext ?_
  change cokernel.π i₀ ≫ _ = cokernel.π i₀ ≫ _
  rw [← Category.assoc, π_cokRestr, π_cokRestr, ← Category.assoc, π_cokRestr, π_cokRestr]

/-- The cokernel row `X / A₀ → X / A₁ ⊞ X / A₂ → X / S` with maps `(c₁, c₂)` and `d₁ - d₂`. -/
abbrev cokRow (hj₁ : j₁ ≫ i₁ = i₀) (hj₂ : j₂ ≫ i₂ = i₀) (hp₁ : p₁ ≫ s = i₁)
    (hp₂ : p₂ ≫ s = i₂) : ShortComplex C :=
  ShortComplex.mk (biprod.lift (cokRestr i₀ i₁ j₁ hj₁) (cokRestr i₀ i₂ j₂ hj₂))
    (biprod.desc (cokRestr i₁ s p₁ hp₁) (-cokRestr i₂ s p₂ hp₂)) (by
      rw [biprod.lift_desc, Preadditive.comp_neg, cokRestr_comp_eq hj₁ hj₂ hp₁ hp₂,
        add_neg_cancel])

/-- A map `y : T → X` killed by `X → X / A` factors through `A → X` after a refinement. -/
theorem exists_of_comp_π_eq_zero {A T : C} (i : A ⟶ X) (y : T ⟶ X)
    (h : y ≫ cokernel.π i = 0) :
    ∃ (T' : C) (π : T' ⟶ T) (_ : Epi π) (a : T' ⟶ A), π ≫ y = a ≫ i :=
  (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements (cokernelIsCokernel i) y).1 h

/-- Let `A₀, A₁, A₂, S → X` be compatible maps with `S → X` a monomorphism, and let
`A₀ → A₁ ⊞ A₂ → S → 0` (maps `(j₁, -j₂)` and `p₁ + p₂`) be exact. Then the row of cokernels
`0 → X / A₀ → X / A₁ ⊞ X / A₂ → X / S → 0` is short exact. -/
theorem cokRow_shortExact (hj₁ : j₁ ≫ i₁ = i₀) (hj₂ : j₂ ≫ i₂ = i₀) (hp₁ : p₁ ≫ s = i₁)
    (hp₂ : p₂ ≫ s = i₂) (hs : Mono s) (hw : biprod.lift j₁ (-j₂) ≫ biprod.desc p₁ p₂ = 0)
    (hS : (ShortComplex.mk _ _ hw).Exact) (hp : Epi (biprod.desc p₁ p₂)) :
    (cokRow hj₁ hj₂ hp₁ hp₂).ShortExact := by
  have e₀ := π_cokRestr i₀ i₁ j₁ hj₁
  have e₀' := π_cokRestr i₀ i₂ j₂ hj₂
  have e₁ := π_cokRestr i₁ s p₁ hp₁
  have e₂ := π_cokRestr i₂ s p₂ hp₂
  have hm : Mono (biprod.lift (cokRestr i₀ i₁ j₁ hj₁) (cokRestr i₀ i₂ j₂ hj₂)) := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} x hx => ?_
    have h1 : x ≫ cokRestr i₀ i₁ j₁ hj₁ = 0 := by
      have := hx =≫ biprod.fst
      rwa [Category.assoc, biprod.lift_fst, zero_comp] at this
    have h2 : x ≫ cokRestr i₀ i₂ j₂ hj₂ = 0 := by
      have := hx =≫ biprod.snd
      rwa [Category.assoc, biprod.lift_snd, zero_comp] at this
    obtain ⟨T₁, π₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (cokernel.π i₀) x
    obtain ⟨T₂, π₂, _, a₁, ha₁⟩ := exists_of_comp_π_eq_zero i₁ y (by
      rw [← e₀, ← Category.assoc, ← hy, Category.assoc, h1, comp_zero])
    obtain ⟨T₃, π₃, _, a₂, ha₂⟩ := exists_of_comp_π_eq_zero i₂ (π₂ ≫ y) (by
      rw [← e₀', Category.assoc, ← Category.assoc y, ← hy]
      simp only [Category.assoc, h2, comp_zero])
    have h3 : (π₃ ≫ a₁) ≫ p₁ = a₂ ≫ p₂ := by
      rw [← cancel_mono s]
      simp only [Category.assoc, hp₁, hp₂]
      rw [← ha₁, ha₂]
    obtain ⟨T₄, π₄, _, a₀, ha₀⟩ := hS.exact_up_to_refinements (biprod.lift (π₃ ≫ a₁) (-a₂))
      (by
        change _ ≫ biprod.desc p₁ p₂ = 0
        rw [biprod.lift_desc, h3, Preadditive.neg_comp, add_neg_cancel])
    have h4 : π₄ ≫ π₃ ≫ a₁ = a₀ ≫ j₁ := by
      have := ha₀ =≫ biprod.fst
      rwa [Category.assoc, biprod.lift_fst, Category.assoc, biprod.lift_fst] at this
    have h5 : π₄ ≫ π₃ ≫ π₂ ≫ y = a₀ ≫ i₀ := by
      rw [ha₁, ← hj₁, ← Category.assoc a₀, ← h4]
      simp only [Category.assoc]
    rw [← cancel_epi (π₄ ≫ π₃ ≫ π₂ ≫ π₁), comp_zero]
    simp only [Category.assoc]
    rw [hy]
    have h6 : π₄ ≫ π₃ ≫ π₂ ≫ y ≫ cokernel.π i₀ = (π₄ ≫ π₃ ≫ π₂ ≫ y) ≫ cokernel.π i₀ := by
      simp only [Category.assoc]
    rw [h6, h5, Category.assoc, cokernel.condition, comp_zero]
  have he : Epi (biprod.desc (cokRestr i₁ s p₁ hp₁) (-cokRestr i₂ s p₂ hp₂)) := by
    have : Epi (cokRestr i₁ s p₁ hp₁) := epi_of_epi_fac e₁
    exact epi_of_epi_fac (biprod.inl_desc (cokRestr i₁ s p₁ hp₁) (-cokRestr i₂ s p₂ hp₂))
  refine { exact := ?_, mono_f := hm, epi_g := he }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  change x ≫ biprod.desc _ _ = 0 at hx
  have hx' : (x ≫ biprod.fst) ≫ cokRestr i₁ s p₁ hp₁ =
      (x ≫ biprod.snd) ≫ cokRestr i₂ s p₂ hp₂ := by
    rw [← sub_eq_zero, Category.assoc, Category.assoc, ← Preadditive.comp_sub]
    refine Eq.trans ?_ hx
    congr 1
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc, Preadditive.comp_sub, biprod.inl_fst_assoc, biprod.inl_snd_assoc,
        zero_comp, sub_zero]
    · rw [biprod.inr_desc, Preadditive.comp_sub, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        zero_comp, zero_sub]
  obtain ⟨T₁, π₁, _, y₁, hy₁⟩ := surjective_up_to_refinements_of_epi (cokernel.π i₁)
    (x ≫ biprod.fst)
  obtain ⟨T₂, π₂, _, y₂, hy₂⟩ := surjective_up_to_refinements_of_epi (cokernel.π i₂)
    (π₁ ≫ x ≫ biprod.snd)
  have k1 : (π₂ ≫ y₁) ≫ cokernel.π s =
      π₂ ≫ π₁ ≫ (x ≫ biprod.fst) ≫ cokRestr i₁ s p₁ hp₁ := by
    rw [← e₁, Category.assoc, ← Category.assoc y₁, ← hy₁]
    simp only [Category.assoc]
  have k2 : y₂ ≫ cokernel.π s = π₂ ≫ π₁ ≫ (x ≫ biprod.snd) ≫ cokRestr i₂ s p₂ hp₂ := by
    rw [← e₂, ← Category.assoc, ← hy₂]
    simp only [Category.assoc]
  obtain ⟨T₃, π₃, _, σ, hσ⟩ := exists_of_comp_π_eq_zero s (π₂ ≫ y₁ - y₂) (by
      rw [Preadditive.sub_comp, k1, k2, hx', sub_self])
  obtain ⟨T₄, π₄, _, b, hb⟩ := surjective_up_to_refinements_of_epi (biprod.desc p₁ p₂) σ
  have h6 : π₄ ≫ σ ≫ s = (b ≫ biprod.fst) ≫ i₁ + (b ≫ biprod.snd) ≫ i₂ := by
    rw [← Category.assoc, hb, biprod.desc_eq, ← hp₁, ← hp₂]
    simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_add]
  have h7 : π₄ ≫ π₃ ≫ π₂ ≫ y₁ = π₄ ≫ π₃ ≫ y₂ + π₄ ≫ σ ≫ s := by
    rw [← hσ, Preadditive.comp_sub, Preadditive.comp_sub, add_sub_cancel]
  have hz : π₄ ≫ π₃ ≫ π₂ ≫ y₁ - (b ≫ biprod.fst) ≫ i₁ =
      π₄ ≫ π₃ ≫ y₂ + (b ≫ biprod.snd) ≫ i₂ := by
    rw [h7, h6]
    abel
  refine ⟨T₄, π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance,
    (π₄ ≫ π₃ ≫ π₂ ≫ y₁ - (b ≫ biprod.fst) ≫ i₁) ≫ cokernel.π i₀, ?_⟩
  change _ = _ ≫ biprod.lift (cokRestr i₀ i₁ j₁ hj₁) (cokRestr i₀ i₂ j₂ hj₂)
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, biprod.lift_fst, e₀, Preadditive.sub_comp, cokernel.condition,
      comp_zero, sub_zero]
    rw [hy₁]
  · rw [hz]
    simp only [Category.assoc, biprod.lift_snd, e₀', Preadditive.add_comp, cokernel.condition,
      comp_zero, add_zero]
    rw [hy₂]

/-- `cokRestr` does not depend on the chosen factorization `j`. -/
theorem cokRestr_congr {X A A' : C} (i : A ⟶ X) (i' : A' ⟶ X) (j j' : A ⟶ A') (h : j ≫ i' = i)
    (h' : j' ≫ i' = i) : cokRestr i i' j h = cokRestr i i' j' h' :=
  coequalizer.hom_ext ((π_cokRestr i i' j h).trans (π_cokRestr i i' j' h').symm)

/-- Composition of the maps of cokernels: `X / A → X / A' → X / A''` is `X / A → X / A''`. -/
theorem cokRestr_comp {X A A' A'' : C} (i : A ⟶ X) (i' : A' ⟶ X) (i'' : A'' ⟶ X) (j : A ⟶ A')
    (j' : A' ⟶ A'') (h : j ≫ i' = i) (h' : j' ≫ i'' = i') :
    cokRestr i i' j h ≫ cokRestr i' i'' j' h' =
      cokRestr i i'' (j ≫ j') (by rw [Category.assoc, h', h]) := by
  refine coequalizer.hom_ext ?_
  change cokernel.π i ≫ _ = cokernel.π i ≫ _
  rw [← Category.assoc, π_cokRestr, π_cokRestr, π_cokRestr]

/-- `cokRestr` of the identity factorization is the identity. -/
theorem cokRestr_id {X A : C} (i : A ⟶ X) : cokRestr i i (𝟙 A) (Category.id_comp i) = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  change cokernel.π i ≫ _ = cokernel.π i ≫ _
  rw [π_cokRestr, Category.comp_id]

/-- For chain complexes: if `q : S → S'` is a quasi-isomorphism over `L` (`q ≫ s' = s`, both
monomorphisms), then `L / S → L / S'` is a quasi-isomorphism. -/
theorem quasiIso_cokRestr {K K' L : ChainComplex C ℕ} (s : K ⟶ L) (s' : K' ⟶ L) (hs : Mono s)
    (hs' : Mono s') (q : K ⟶ K') (h : q ≫ s' = s) (hq : QuasiIso q) :
    QuasiIso (cokRestr s s' q h) := by
  let φ : ShortComplex.mk s (cokernel.π s) (cokernel.condition s) ⟶
      ShortComplex.mk s' (cokernel.π s') (cokernel.condition s') :=
    { τ₁ := q
      τ₂ := 𝟙 L
      τ₃ := cokRestr s s' q h
      comm₁₂ := by rw [Category.comp_id, h]
      comm₂₃ := by rw [Category.id_comp]; exact (π_cokRestr s s' q h).symm }
  have : QuasiIso φ.τ₂ := inferInstanceAs (QuasiIso (𝟙 L))
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (SingularExcision.shortExact_cokernel s) (SingularExcision.shortExact_cokernel s')
    inferInstance this

end Abelian

section Local

open SingularExcision

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- Local homology `H_k(M, M ∖ K; R)` of the subset `K` of `M`, on Mathlib's singular chains. -/
abbrev LH (M : Type u) [TopologicalSpace M] (K : Set M) (k : ℕ) : ModuleCat.{u} R :=
  TopPair.singularHomology R (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))) k

/-- The inclusion of pairs `(M, M ∖ L) → (M, M ∖ K)` for `K ⊆ L`. -/
def pairRestrict {K L : Set M} (h : K ⊆ L) :
    TopPair.ofSubset (Lᶜ : Set (TopCat.of M)) ⟶ TopPair.ofSubset (Kᶜ : Set (TopCat.of M)) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Set.inclusion (Set.compl_subset_compl.2 h),
    continuous_inclusion (Set.compl_subset_compl.2 h)⟩) (by ext; rfl)

/-- The inclusion of pairs `(M, A) → (M, M ∖ x)` for `x ∉ A`. -/
def pairToPoint (A : Set M) (x : M) (hx : x ∉ A) :
    TopPair.ofSubset (X := TopCat.of M) A ⟶ TopPair.ofSubset (X := TopCat.of M) {x}ᶜ :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Set.inclusion fun y hy h =>
    hx (Set.mem_singleton_iff.1 h ▸ hy), continuous_inclusion _⟩) (by ext; rfl)

/-- The restriction `H_k(M, M ∖ L; R) → H_k(M, M ∖ K; R)` for `K ⊆ L`. -/
def restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) : LH R M L k →ₗ[R] LH R M K k :=
  (TopPair.singularHomologyMap R (pairRestrict h) k).hom

/-- The chain map `C(M ∖ K; R) → C(M; R)` of the inclusion. -/
abbrev complIncl (K : Set M) :=
  (TopCat.singularChainComplex R).map (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))).map

/-- The chain map `C(M ∖ L; R) → C(M ∖ K; R)` of the inclusion, for `K ⊆ L`. -/
abbrev complChains {K L : Set M} (h : K ⊆ L) :=
  (TopCat.singularChainComplex R).map (pairRestrict h).hom.left

/-- `C(M ∖ L) → C(M ∖ K) → C(M)` is `C(M ∖ L) → C(M)`. -/
theorem complChains_comp {K L : Set M} (h : K ⊆ L) :
    complChains R h ≫ complIncl R K = complIncl R L := by
  rw [← Functor.map_comp]
  rfl

/-- The restriction on relative chains `C(M, M ∖ L; R) → C(M, M ∖ K; R)` for `K ⊆ L`. -/
abbrev restrictChains {K L : Set M} (h : K ⊆ L) :
    cokernel (complIncl R L) ⟶ cokernel (complIncl R K) :=
  cokRestr _ _ (complChains R h) (complChains_comp R h)

/-- `restrict` is the homology of the chain-level restriction `restrictChains`. -/
theorem restrict_eq {K L : Set M} (h : K ⊆ L) (k : ℕ) :
    restrict R h k = (HomologicalComplex.homologyMap (restrictChains R h) k).hom := by
  rw [restrict, TopPair.singularHomologyMap]
  congr 2
  refine coequalizer.hom_ext ?_
  change cokernel.π (complIncl R L) ≫ _ = cokernel.π (complIncl R L) ≫ _
  refine (cokernel.π_desc _ _ _).trans (Eq.trans ?_ (π_cokRestr _ _ _ _).symm)
  exact (congrArg (fun φ => φ ≫ cokernel.π (complIncl R K))
    ((TopCat.singularChainComplex R).map_id (TopCat.of M))).trans (Category.id_comp _)

/-- Chain-level functoriality: `restrictChains` of `A ⊆ B ⊆ C` composes to that of `A ⊆ C`. -/
theorem restrictChains_comp {A B C : Set M} (h₁ : A ⊆ B) (h₂ : B ⊆ C) :
    restrictChains R h₂ ≫ restrictChains R h₁ = restrictChains R (h₁.trans h₂) :=
  (cokRestr_comp _ _ _ _ _ _ _).trans (cokRestr_congr _ _ _ _ _ _)

/-- Functoriality: restricting from `C` to `B` and then to `A` is restricting from `C` to `A`. -/
theorem restrict_comp {A B C : Set M} (h₁ : A ⊆ B) (h₂ : B ⊆ C) (k : ℕ) (a : LH R M C k) :
    restrict R h₁ k (restrict R h₂ k a) = restrict R (h₁.trans h₂) k a := by
  rw [restrict_eq, restrict_eq, restrict_eq, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← HomologicalComplex.homologyMap_comp, restrictChains_comp]

/-- Functoriality: the restriction from `K` to `K` is the identity. -/
theorem restrict_id (K : Set M) (k : ℕ) (a : LH R M K k) :
    restrict R (subset_refl K) k a = a := by
  have e : restrictChains R (subset_refl K) = 𝟙 _ :=
    (cokRestr_congr _ _ _ (𝟙 _) _ (Category.id_comp _)).trans (cokRestr_id _)
  rw [restrict_eq, e, HomologicalComplex.homologyMap_id]
  rfl

/-- The map `H_k(M, M ∖ K; R) → H_k(M, M ∖ x; R)` to the local homology at a point `x ∈ K`. -/
abbrev toPoint {K : Set M} {x : M} (hx : x ∈ K) (k : ℕ) : LH R M K k →ₗ[R] LH R M {x} k :=
  restrict R (Set.singleton_subset_iff.2 hx) k

/-- The map to a point is the homology map of the pair inclusion `pairToPoint`. -/
theorem toPoint_eq {K : Set M} {x : M} (hx : x ∈ K) (k : ℕ) :
    toPoint R hx k = (TopPair.singularHomologyMap R (pairToPoint Kᶜ x (not_not.2 hx)) k).hom :=
  rfl

/-- The chain map `C(M ∖ K; R) → C(M; R)` is a monomorphism. -/
instance mono_complIncl (K : Set M) : Mono (complIncl R K) :=
  mono_chainsIncl (ModuleCat.of R R) (TopCat.of M) Kᶜ

end Local

section RelativeRow

open SingularExcision MayerVietorisExact MayerVietorisNatural

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M] (K₁ K₂ : Set M)

/-- `M ∖ (K₁ ∪ K₂)` is homeomorphic to `(M ∖ K₁) ∩ (M ∖ K₂)` in the form `interIn` (a subspace
of `M ∖ K₂`) that the chain-level Mayer–Vietoris sequence uses. -/
def unionComplHomeo :
    ↥((K₁ ∪ K₂)ᶜ : Set M) ≃ₜ interIn (TopCat.of M) (K₁ᶜ : Set M) (K₂ᶜ : Set M) where
  toFun x := ⟨⟨x.1, fun h => x.2 (Or.inr h)⟩, fun h => x.2 (Or.inl h)⟩
  invFun y := ⟨y.1.1, fun h => h.elim y.2 y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The chain isomorphism `C(M ∖ (K₁ ∪ K₂)) ≅ C((M ∖ K₁) ∩ (M ∖ K₂))` of `unionComplHomeo`. -/
abbrev interIso :=
  (TopCat.singularChainComplex R).mapIso (TopCat.isoOfHomeo (X := TopCat.of ↥((K₁ ∪ K₂)ᶜ : Set M))
    (Y := TopCat.of (interIn (TopCat.of M) K₁ᶜ K₂ᶜ)) (unionComplHomeo K₁ K₂))

/-- The chain map `C(M ∖ (K₁ ∪ K₂)) → C((M ∖ K₁) ∩ (M ∖ K₂))` of `unionComplHomeo`. -/
abbrev interE := (interIso R K₁ K₂).hom

/-- The chain map `C(M ∖ (K₁ ∪ K₂)) → C(M ∖ K₁)` of the inclusion, through `interIn`. -/
abbrev mvJ₁ := interE R K₁ K₂ ≫ chainsInter (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ

/-- The chain map `C(M ∖ (K₁ ∪ K₂)) → C(M ∖ K₂)` of the inclusion, through `interIn`. -/
abbrev mvJ₂ := interE R K₁ K₂ ≫
  chainsIncl (ModuleCat.of R R) (TopCat.of ↥(K₂ᶜ : Set M)) (interIn (TopCat.of M) K₁ᶜ K₂ᶜ)

/-- `C(M ∖ (K₁ ∪ K₂)) → C(M ∖ K₁) → C(M)` is the inclusion of chains. -/
theorem mvJ₁_comp : mvJ₁ R K₁ K₂ ≫ complIncl R K₁ = complIncl R (K₁ ∪ K₂) := by
  change SSet.chainComplexMap (TopCat.toSSet.map _) _ ≫ SSet.chainComplexMap
    (TopCat.toSSet.map _) _ ≫ SSet.chainComplexMap (TopCat.toSSet.map _) _ =
      SSet.chainComplexMap (TopCat.toSSet.map _) _
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

/-- `C(M ∖ (K₁ ∪ K₂)) → C(M ∖ K₂) → C(M)` is the inclusion of chains. -/
theorem mvJ₂_comp : mvJ₂ R K₁ K₂ ≫ complIncl R K₂ = complIncl R (K₁ ∪ K₂) := by
  change SSet.chainComplexMap (TopCat.toSSet.map _) _ ≫ SSet.chainComplexMap
    (TopCat.toSSet.map _) _ ≫ SSet.chainComplexMap (TopCat.toSSet.map _) _ =
      SSet.chainComplexMap (TopCat.toSSet.map _) _
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

/-- The row `C(M, M ∖ (K₁ ∪ K₂)) → C(M, M ∖ K₁) ⊞ C(M, M ∖ K₂) → C(M) / C(M∖K₁ + M∖K₂)` of
relative chains, with maps `(restrict, restrict)` and the difference of the two quotient maps. -/
abbrev relRow : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  cokRow (mvJ₁_comp R K₁ K₂) (mvJ₂_comp R K₁ K₂)
    (chainsInl_comp_smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)
    (chainsInr_comp_smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)
/-- The first map of the row `A₀ → A₁ ⊞ A₂` is `interE` followed by the chain-level
Mayer–Vietoris map. -/
theorem lift_mvJ : biprod.lift (mvJ₁ R K₁ K₂) (-mvJ₂ R K₁ K₂) =
    interE R K₁ K₂ ≫ (mvSq R (X := M) K₁ᶜ K₂ᶜ).shortComplex.f :=
  biprod.hom_ext _ _ ((biprod.lift_fst _ _).trans ((congrArg (fun φ => interE R K₁ K₂ ≫ φ)
    (biprod.lift_fst _ _)).symm.trans (Category.assoc _ _ _).symm))
    ((biprod.lift_snd _ _).trans ((Preadditive.comp_neg _ _).symm.trans ((congrArg
      (fun φ => interE R K₁ K₂ ≫ φ) (biprod.lift_snd _ _)).symm.trans (Category.assoc _ _ _).symm)))

/-- **The relative Mayer–Vietoris row is short exact**:
`0 → C(M, M ∖ (K₁ ∪ K₂)) → C(M, M ∖ K₁) ⊞ C(M, M ∖ K₂) → C(M) / C(M∖K₁ + M∖K₂) → 0`, for any
subsets `K₁`, `K₂` of `M`. -/
theorem relMV_shortExact : (relRow R K₁ K₂).ShortExact := by
  have hS := mvSq_shortExact R (X := M) K₁ᶜ K₂ᶜ
  have := hS.epi_g
  have : Mono (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ) :=
    mono_chainComplexMap _ _ fun _ => Subtype.val_injective
  have hw : biprod.lift (mvJ₁ R K₁ K₂) (-mvJ₂ R K₁ K₂) ≫
      biprod.desc (chainsInl (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ)
        (chainsInr (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ) = 0 :=
    (congrArg (· ≫ _) (lift_mvJ R K₁ K₂)).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun φ => interE R K₁ K₂ ≫ φ)
        (mvSq R (X := M) K₁ᶜ K₂ᶜ).shortComplex.zero).trans comp_zero))
  refine cokRow_shortExact _ _ _ _ this hw ?_ hS.epi_g
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  obtain ⟨T', π, hπ, x₁, h⟩ := hS.exact.exact_up_to_refinements x hx
  refine ⟨T', π, hπ, x₁ ≫ (interIso R K₁ K₂).inv, h.trans ?_⟩
  exact ((congrArg (fun φ => x₁ ≫ φ) (Iso.inv_hom_id_assoc (interIso R K₁ K₂) _)).symm.trans
    (Category.assoc _ _ _).symm).trans (congrArg _ (lift_mvJ R K₁ K₂).symm)

end RelativeRow

section Small

open SingularExcision MayerVietorisNatural

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M] (K₁ K₂ : Set M)

/-- The inclusion `M ∖ (K₁ ∩ K₂) → M` as a continuous map. -/
abbrev valU : C(↥((K₁ ∩ K₂)ᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The map from the small simplices of `M ∖ (K₁ ∩ K₂)` (for the traces of `M ∖ K₁`, `M ∖ K₂`)
to the small simplices of `M` for `{M ∖ K₁, M ∖ K₂}`. -/
abbrev smallU := smallMap (valU K₁ K₂) (A := trace (K₁ ∩ K₂)ᶜ K₁ᶜ) (B := trace (K₁ ∩ K₂)ᶜ K₂ᶜ)
  (A' := K₁ᶜ) (B' := K₂ᶜ) (fun _ hx => hx) (fun _ hx => hx)

/-- A small simplex of `M` for `{M ∖ K₁, M ∖ K₂}` is the same as a small simplex of
`M ∖ (K₁ ∩ K₂)` for the traces: `smallU` is an isomorphism of simplicial sets. -/
theorem isIso_smallU : IsIso (smallU K₁ K₂) := by
  suffices h : ∀ n, IsIso ((smallU K₁ K₂).app n) from NatIso.isIso_of_isIso_app _
  intro n
  refine (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun σ => ?_⟩
  · exact Subtype.ext (toSSet_map_app_injective (TopCat.ofHom (valU K₁ K₂))
      Subtype.val_injective n (congrArg Subtype.val hab))
  · obtain ⟨σ, j, hj⟩ := σ
    have hU : Set.range ((TopCat.of M).toSSetObjEquiv n σ) ⊆ ((K₁ ∩ K₂)ᶜ : Set M) := by
      refine hj.trans ?_
      fin_cases j
      exacts [fun _ hx h => hx h.1, fun _ hx h => hx h.2]
    obtain ⟨τ, hτ⟩ := exists_simplex_of_range_subset (Y := TopCat.of M) ((K₁ ∩ K₂)ᶜ : Set M) σ hU
    refine ⟨⟨τ, j, ?_⟩, Subtype.ext hτ⟩
    rintro _ ⟨t, rfl⟩
    have ht : ((TopCat.of ↥((K₁ ∩ K₂)ᶜ : Set M)).toSSetObjEquiv n τ t).1 ∈
        Set.range ((TopCat.of M).toSSetObjEquiv n σ) := by
      rw [← hτ]
      exact ⟨t, rfl⟩
    have := hj ht
    fin_cases j
    exacts [this, this]

/-- The chain isomorphism between the small chains of `M ∖ (K₁ ∩ K₂)` (for the traces of
`M ∖ K₁`, `M ∖ K₂`) and the small chains of `M` for `{M ∖ K₁, M ∖ K₂}`. -/
abbrev smallChainIso :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapIso
    (@asIso _ _ _ _ (smallU K₁ K₂) (isIso_smallU K₁ K₂))

/-- The chain map from the small chains of `M` for `{M ∖ K₁, M ∖ K₂}` to `C(M ∖ (K₁ ∩ K₂))`. -/
abbrev smallToU := (smallChainIso R K₁ K₂).inv ≫
  TopCat.smallChainComplexι R (TopCat.of ↥((K₁ ∩ K₂)ᶜ : Set M))
    ![trace (K₁ ∩ K₂)ᶜ K₁ᶜ, trace (K₁ ∩ K₂)ᶜ K₂ᶜ]

/-- `smallToU` followed by `C(M ∖ (K₁ ∩ K₂)) → C(M)` is the inclusion of small chains. -/
theorem smallToU_comp : smallToU R K₁ K₂ ≫ complIncl R (K₁ ∩ K₂) =
    smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  change SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap (TopCat.toSSet.map _) _ =
    SSet.chainComplexMap _ _ ≫ SSet.chainComplexMap _ _
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map_comp (smallU K₁ K₂)
      (TopCat.smallSimplices (TopCat.of M) ![K₁ᶜ, K₂ᶜ]).ι))
  rfl

variable {K₁ K₂}

/-- For closed `K₁`, `K₂`, the traces of `M ∖ K₁` and `M ∖ K₂` cover `M ∖ (K₁ ∩ K₂)` by their
interiors. -/
theorem interior_trace_union (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    interior (trace (K₁ ∩ K₂)ᶜ K₁ᶜ) ∪ interior (trace (K₁ ∩ K₂)ᶜ K₂ᶜ) = Set.univ := by
  rw [(hK₁.isOpen_compl.preimage continuous_subtype_val).interior_eq,
    (hK₂.isOpen_compl.preimage continuous_subtype_val).interior_eq]
  exact Set.eq_univ_of_forall fun x => (not_and_or.1 x.2).elim Or.inl Or.inr

/-- For closed `K₁`, `K₂`, `smallToU` is a quasi-isomorphism (small chains theorem on
`M ∖ (K₁ ∩ K₂)`). -/
theorem quasiIso_smallToU (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    QuasiIso (smallToU R K₁ K₂) := by
  have h1 := SmallChains.quasiIso_smallChainComplexι R (TopCat.of ↥((K₁ ∩ K₂)ᶜ : Set M))
    ![trace (K₁ ∩ K₂)ᶜ K₁ᶜ, trace (K₁ ∩ K₂)ᶜ K₂ᶜ]
    (iUnion_interior_pair _ _ _ (interior_trace_union hK₁ hK₂))
  have h2 : QuasiIso (smallChainIso R K₁ K₂).inv := quasiIso_of_isIso _
  exact quasiIso_comp _ _

variable (K₁ K₂)

/-- The map `C(M) / C(M∖K₁ + M∖K₂) → C(M, M ∖ (K₁ ∩ K₂))` of relative chains. -/
abbrev relSmallMap :=
  cokRestr (smallChainsι (ModuleCat.of R R) (TopCat.of M) K₁ᶜ K₂ᶜ) (complIncl R (K₁ ∩ K₂))
    (smallToU R K₁ K₂) (smallToU_comp R K₁ K₂)

variable {K₁ K₂}

/-- For closed `K₁`, `K₂`, `C(M) / C(M∖K₁ + M∖K₂) → C(M, M ∖ (K₁ ∩ K₂))` is a
quasi-isomorphism. -/
theorem quasiIso_relSmallMap (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    QuasiIso (relSmallMap R K₁ K₂) :=
  quasiIso_cokRestr _ _ (mono_chainComplexMap _ _ fun _ => Subtype.val_injective)
    (mono_complIncl R _) _ _ (quasiIso_smallToU R hK₁ hK₂)

end Small

section RelMV

open SingularExcision MayerVietorisExact HomologicalComplex

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M] (K₁ K₂ : Set M)

/-- The map `a ↦ (a|K₁, a|K₂)`, `H_k(M | K₁ ∪ K₂) → H_k(M | K₁) × H_k(M | K₂)`, of the relative
Mayer–Vietoris sequence. -/
def relDiff (k : ℕ) : LH R M (K₁ ∪ K₂) k →ₗ[R] LH R M K₁ k × LH R M K₂ k :=
  LinearMap.prod (restrict R Set.subset_union_left k) (restrict R Set.subset_union_right k)

/-- The map `(a, b) ↦ a|K₁ ∩ K₂ − b|K₁ ∩ K₂`, `H_k(M | K₁) × H_k(M | K₂) → H_k(M | K₁ ∩ K₂)`, of
the relative Mayer–Vietoris sequence. -/
def relSum (k : ℕ) : LH R M K₁ k × LH R M K₂ k →ₗ[R] LH R M (K₁ ∩ K₂) k :=
  restrict R Set.inter_subset_left k ∘ₗ LinearMap.fst R _ _ -
    restrict R Set.inter_subset_right k ∘ₗ LinearMap.snd R _ _

/-- The relative Mayer–Vietoris sequence of `K₁`, `K₂` is exact, with some connecting map
`H_{k+1}(M | K₁ ∩ K₂) → H_k(M | K₁ ∪ K₂)`. -/
def RelMayerVietoris : Prop :=
  ∃ δ : ∀ k, LH R M (K₁ ∩ K₂) (k + 1) →ₗ[R] LH R M (K₁ ∪ K₂) k,
    ∀ k, Function.Exact (relDiff R K₁ K₂ k) (relSum R K₁ K₂ k) ∧
      Function.Exact (relSum R K₁ K₂ (k + 1)) (δ k) ∧ Function.Exact (δ k) (relDiff R K₁ K₂ k)

/-- The homology of the first term of the relative row is `H_k(M | K₁ ∪ K₂)` itself. -/
abbrev relUnionIso (k : ℕ) : (relRow R K₁ K₂).X₁.homology k ≅ LH R M (K₁ ∪ K₂) k := Iso.refl _

/-- The homology of the middle term of the relative row is `H_k(M | K₁) × H_k(M | K₂)`. -/
abbrev relMidIso (k : ℕ) :
    (relRow R K₁ K₂).X₂.homology k ≅ ModuleCat.of R (LH R M K₁ k × LH R M K₂ k) :=
  homologyBiprodIso R _ _ k

variable {K₁ K₂}

/-- For closed `K₁`, `K₂`, the homology of the last term of the relative row is
`H_k(M | K₁ ∩ K₂)`. -/
abbrev relSmallIso (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    (relRow R K₁ K₂).X₃.homology k ≅ LH R M (K₁ ∩ K₂) k :=
  @asIso _ _ _ _ (homologyMap (relSmallMap R K₁ K₂) k)
    ((quasiIsoAt_iff_isIso_homologyMap _ k).1 ((quasiIso_relSmallMap R hK₁ hK₂).quasiIsoAt k))

variable (K₁ K₂)

/-- Chain level: the first map of the relative row followed by the first projection is the
restriction from `K₁ ∪ K₂` to `K₁`. -/
theorem relRow_f_fst : (relRow R K₁ K₂).f ≫ biprod.fst = restrictChains R Set.subset_union_left :=
  (biprod.lift_fst _ _).trans (cokRestr_congr _ _ _ _ _ _)

/-- Chain level: the first map of the relative row followed by the second projection is the
restriction from `K₁ ∪ K₂` to `K₂`. -/
theorem relRow_f_snd :
    (relRow R K₁ K₂).f ≫ biprod.snd = restrictChains R Set.subset_union_right :=
  (biprod.lift_snd _ _).trans (cokRestr_congr _ _ _ _ _ _)

/-- Ladder square: `relDiff` is the homology of the first map of the relative row. -/
theorem relDiff_comp (k : ℕ) :
    relDiff R K₁ K₂ k ∘ₗ (relUnionIso R K₁ K₂ k).toLinearEquiv.toLinearMap =
      (relMidIso R K₁ K₂ k).toLinearEquiv.toLinearMap ∘ₗ
        (homologyMap (relRow R K₁ K₂).f k).hom := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · have e := (congrArg (fun φ => homologyMap (relRow R K₁ K₂).f k ≫ φ)
      (homologyBiprodIso_hom_fst R _ _ k)).trans ((homologyMap_comp _ _ k).symm.trans
        (congrArg (fun φ => homologyMap φ k) (relRow_f_fst R K₁ K₂)))
    change restrict R Set.subset_union_left k x = _
    rw [restrict_eq]
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ x) e).symm
  · have e := (congrArg (fun φ => homologyMap (relRow R K₁ K₂).f k ≫ φ)
      (homologyBiprodIso_hom_snd R _ _ k)).trans ((homologyMap_comp _ _ k).symm.trans
        (congrArg (fun φ => homologyMap φ k) (relRow_f_snd R K₁ K₂)))
    change restrict R Set.subset_union_right k x = _
    rw [restrict_eq]
    exact (congrArg (fun φ => ModuleCat.Hom.hom φ x) e).symm

variable {K₁ K₂}

/-- Chain level: the second map of the relative row followed by the comparison map to
`C(M, M ∖ (K₁ ∩ K₂))` is the difference of the two restrictions. -/
theorem relRow_g_relSmallMap : (relRow R K₁ K₂).g ≫ relSmallMap R K₁ K₂ =
    biprod.fst ≫ restrictChains R Set.inter_subset_left -
      biprod.snd ≫ restrictChains R Set.inter_subset_right := by
  refine biprod.hom_ext' _ _ ?_ ?_
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inl_desc _ _))).trans ?_
    refine ((cokRestr_comp _ _ _ _ _ _ _).trans (cokRestr_congr _ _ _ _ _
      (complChains_comp R Set.inter_subset_left))).trans ?_
    exact ((Preadditive.comp_sub _ _ _).trans ((congrArg₂ (· - ·) (biprod.inl_fst_assoc _)
      ((biprod.inl_snd_assoc _).trans zero_comp)).trans (sub_zero _))).symm
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (biprod.inr_desc _ _))).trans ?_
    refine (Preadditive.neg_comp _ _).trans ?_
    refine (congrArg Neg.neg ((cokRestr_comp _ _ _ _ _ _ _).trans
      (cokRestr_congr _ _ _ _ _ (complChains_comp R Set.inter_subset_right)))).trans ?_
    exact ((Preadditive.comp_sub _ _ _).trans ((congrArg₂ (· - ·)
      ((biprod.inr_fst_assoc _).trans zero_comp) (biprod.inr_snd_assoc _)).trans (zero_sub _))).symm

/-- Ladder square: for closed `K₁`, `K₂`, `relSum` is the homology of the second map of the
relative row. -/
theorem relSum_comp (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    relSum R K₁ K₂ k ∘ₗ (relMidIso R K₁ K₂ k).toLinearEquiv.toLinearMap =
      (relSmallIso R hK₁ hK₂ k).toLinearEquiv.toLinearMap ∘ₗ
        (homologyMap (relRow R K₁ K₂).g k).hom := by
  refine LinearMap.ext fun y => ?_
  have e1 := congrArg (fun φ => ModuleCat.Hom.hom φ y) (homologyBiprodIso_hom_fst R _ _ k)
  have e2 := congrArg (fun φ => ModuleCat.Hom.hom φ y) (homologyBiprodIso_hom_snd R _ _ k)
  have e3 : homologyMap (relRow R K₁ K₂).g k ≫ homologyMap (relSmallMap R K₁ K₂) k =
    homologyMap biprod.fst k ≫ homologyMap (restrictChains R Set.inter_subset_left) k -
      homologyMap biprod.snd k ≫ homologyMap (restrictChains R Set.inter_subset_right) k :=
    (homologyMap_comp _ _ k).symm.trans ((congrArg (fun φ => homologyMap φ k)
        (relRow_g_relSmallMap R)).trans ((homologyMap_sub _ _ k).trans
          (congrArg₂ (· - ·) (homologyMap_comp _ _ k) (homologyMap_comp _ _ k))))
  refine Eq.trans ?_ (congrArg (fun φ => ModuleCat.Hom.hom φ y) e3).symm
  change restrict R _ k _ - restrict R _ k _ = _
  rw [restrict_eq, restrict_eq]
  exact congrArg₂ (fun a b => (homologyMap (restrictChains R Set.inter_subset_left) k).hom a -
    (homologyMap (restrictChains R Set.inter_subset_right) k).hom b) e1 e2

/-- The connecting map `δ : H_{k+1}(M | K₁ ∩ K₂) → H_k(M | K₁ ∪ K₂)` of the relative
Mayer–Vietoris sequence, for closed `K₁`, `K₂`: the connecting map of the short exact relative
row, read through `relSmallIso`. -/
def relδ (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    LH R M (K₁ ∩ K₂) (k + 1) →ₗ[R] LH R M (K₁ ∪ K₂) k :=
  ((relSmallIso R hK₁ hK₂ (k + 1)).inv ≫ (relMV_shortExact R K₁ K₂).δ (k + 1) k rfl).hom

/-- Ladder square: `relδ` is the connecting map of the relative row. -/
theorem relδ_comp (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    relδ R hK₁ hK₂ k ∘ₗ (relSmallIso R hK₁ hK₂ (k + 1)).toLinearEquiv.toLinearMap =
      (relUnionIso R K₁ K₂ k).toLinearEquiv.toLinearMap ∘ₗ
        ((relMV_shortExact R K₁ K₂).δ (k + 1) k rfl).hom := by
  refine LinearMap.ext fun x => ?_
  exact congrArg (fun φ => ModuleCat.Hom.hom φ x)
    (Iso.hom_inv_id_assoc (relSmallIso R hK₁ hK₂ (k + 1))
      ((relMV_shortExact R K₁ K₂).δ (k + 1) k rfl))

/-- Exactness at `H_k(M | K₁) × H_k(M | K₂)` for closed `K₁`, `K₂`. -/
theorem relMV_exact_mid (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    Function.Exact (relDiff R K₁ K₂ k) (relSum R K₁ K₂ k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((relMV_shortExact R K₁ K₂).homology_exact₂ k)
  exact (Function.Exact.iff_of_ladder_linearEquiv (relDiff_comp R K₁ K₂ k)
    (relSum_comp R hK₁ hK₂ k)).2 hE

/-- Exactness at `H_{k+1}(M | K₁ ∩ K₂)` for closed `K₁`, `K₂`. -/
theorem relMV_exact_inter (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    Function.Exact (relSum R K₁ K₂ (k + 1)) (relδ R hK₁ hK₂ k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((relMV_shortExact R K₁ K₂).homology_exact₃ (k + 1) k rfl)
  exact (Function.Exact.iff_of_ladder_linearEquiv (relSum_comp R hK₁ hK₂ (k + 1))
    (relδ_comp R hK₁ hK₂ k)).2 hE

/-- Exactness at `H_k(M | K₁ ∪ K₂)` for closed `K₁`, `K₂`. -/
theorem relMV_exact_union (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (k : ℕ) :
    Function.Exact (relδ R hK₁ hK₂ k) (relDiff R K₁ K₂ k) := by
  have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((relMV_shortExact R K₁ K₂).homology_exact₁ (k + 1) k rfl)
  exact (Function.Exact.iff_of_ladder_linearEquiv (relδ_comp R hK₁ hK₂ k)
    (relDiff_comp R K₁ K₂ k)).2 hE

/-- **The relative Mayer–Vietoris sequence** (Hatcher, §3.3, proof of Lemma 3.27): for closed
`K₁`, `K₂ ⊆ M` and any commutative ring `R`, the sequence
`⋯ → H_{k+1}(M | K₁ ∩ K₂) →δ H_k(M | K₁ ∪ K₂) → H_k(M | K₁) × H_k(M | K₂) → H_k(M | K₁ ∩ K₂) → ⋯`
is exact, with maps `a ↦ (a|K₁, a|K₂)` and `(a, b) ↦ a| − b|`. Here `H_k(M | K)` is
`H_k(M, M ∖ K; R)`. -/
theorem relMayerVietoris (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    RelMayerVietoris R K₁ K₂ :=
  ⟨relδ R hK₁ hK₂, fun k => ⟨relMV_exact_mid R hK₁ hK₂ k, relMV_exact_inter R hK₁ hK₂ k,
    relMV_exact_union R hK₁ hK₂ k⟩⟩

/-- The relative Mayer–Vietoris sequence for compact `K₁`, `K₂` in a Hausdorff space `M`. -/
theorem relMayerVietoris_of_isCompact [T2Space M] (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    RelMayerVietoris R K₁ K₂ :=
  relMayerVietoris R hK₁.isClosed hK₂.isClosed

end RelMV

section Gluing

variable {R : Type u} [CommRing R] {M : Type u} [TopologicalSpace M] {K₁ K₂ : Set M}

variable (R) in
/-- `H_i(M, M ∖ K; R) = 0` for every `i > n`. -/
def VanishesAbove (n : ℕ) (K : Set M) : Prop :=
  ∀ i, n < i → ∀ a : LH R M K i, a = 0

variable (R) in
/-- A class of `H_n(M, M ∖ K; R)` is zero as soon as its image in `H_n(M, M ∖ x; R)` is zero
for every `x ∈ K`. -/
def DetectedByPoints (n : ℕ) (K : Set M) : Prop :=
  ∀ a : LH R M K n, (∀ x (hx : x ∈ K), restrict R (Set.singleton_subset_iff.2 hx) n a = 0) → a = 0

variable (R) in
/-- The gluing step: classes over `K₁` and `K₂` that agree over `K₁ ∩ K₂` come from exactly
one class over `K₁ ∪ K₂`. -/
def GluesUniquely (n : ℕ) (K₁ K₂ : Set M) : Prop :=
  ∀ μ₁ : LH R M K₁ n, ∀ μ₂ : LH R M K₂ n,
    restrict R Set.inter_subset_left n μ₁ = restrict R Set.inter_subset_right n μ₂ →
      ∃! μ : LH R M (K₁ ∪ K₂) n,
        restrict R Set.subset_union_left n μ = μ₁ ∧ restrict R Set.subset_union_right n μ = μ₂

/-- If the relative Mayer–Vietoris sequence of `K₁`, `K₂` is exact and
`H_{n+1}(M, M ∖ (K₁ ∩ K₂))` vanishes, then the map `a ↦ (a|K₁, a|K₂)` out of
`H_n(M, M ∖ (K₁ ∪ K₂))` is injective. -/
theorem relDiff_injective (hMV : RelMayerVietoris R K₁ K₂) {n : ℕ}
    (h0 : ∀ a : LH R M (K₁ ∩ K₂) (n + 1), a = 0) : Function.Injective (relDiff R K₁ K₂ n) := by
  obtain ⟨δ, hδ⟩ := hMV
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨b, rfl⟩ := ((hδ n).2.2 a).1 ha
  rw [h0 b, map_zero]

/-- Gluing: under the hypotheses of `relDiff_injective`, classes over `K₁` and `K₂` that agree
over `K₁ ∩ K₂` come from exactly one class over `K₁ ∪ K₂`. -/
theorem gluesUniquely (hMV : RelMayerVietoris R K₁ K₂) {n : ℕ}
    (h0 : ∀ a : LH R M (K₁ ∩ K₂) (n + 1), a = 0) : GluesUniquely R n K₁ K₂ := by
  intro μ₁ μ₂ h
  obtain ⟨δ, hδ⟩ := hMV
  have hz : relSum R K₁ K₂ n (μ₁, μ₂) = 0 := by
    rw [relSum, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, h, sub_self]
  obtain ⟨μ, hμ⟩ := ((hδ n).1 (μ₁, μ₂)).1 hz
  refine ⟨μ, Prod.ext_iff.1 hμ, fun ν hν => relDiff_injective ⟨δ, hδ⟩ h0 ?_⟩
  exact hμ.symm ▸ Prod.ext hν.1 hν.2

/-- Detection at points passes to `K₁ ∪ K₂` under the hypotheses of `relDiff_injective`. -/
theorem detectedByPoints_union (hMV : RelMayerVietoris R K₁ K₂) {n : ℕ}
    (h0 : ∀ a : LH R M (K₁ ∩ K₂) (n + 1), a = 0)
    (h₁ : DetectedByPoints R n K₁) (h₂ : DetectedByPoints R n K₂) :
    DetectedByPoints R n (K₁ ∪ K₂) := by
  intro a ha
  refine relDiff_injective hMV h0 ?_
  rw [map_zero]
  refine Prod.ext (h₁ _ fun x hx => ?_) (h₂ _ fun x hx => ?_)
  · exact (restrict_comp R _ _ n a).trans (ha x (Or.inl hx))
  · exact (restrict_comp R _ _ n a).trans (ha x (Or.inr hx))

/-- Vanishing above `n` passes to `K₁ ∪ K₂` when it holds for `K₁`, `K₂` and `K₁ ∩ K₂`. -/
theorem vanishesAbove_union (hMV : RelMayerVietoris R K₁ K₂) {n : ℕ}
    (h₁ : VanishesAbove R n K₁) (h₂ : VanishesAbove R n K₂)
    (h₁₂ : VanishesAbove R n (K₁ ∩ K₂)) : VanishesAbove R n (K₁ ∪ K₂) := by
  intro i hi a
  obtain ⟨δ, hδ⟩ := hMV
  have hd : relDiff R K₁ K₂ i a = 0 := Prod.ext (h₁ i hi _) (h₂ i hi _)
  obtain ⟨b, rfl⟩ := ((hδ i).2.2 a).1 hd
  rw [h₁₂ (i + 1) (by omega) b, map_zero]

end Gluing

end LocalHomologyPairs
