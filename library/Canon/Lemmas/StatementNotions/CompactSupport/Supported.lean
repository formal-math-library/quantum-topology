/-
Cohomology supported in the compact subsets of an open set, and inclusion–exclusion.
-/
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.Algebra.DirectLimitTop
import Canon.Lemmas.StatementNotions.CompactSupport.LimitExact

/-!
# Cohomology with supports in the compact subsets of an open set

For a subset `U` of a space `X` the limit of `H^q(X, X − K)` over the compact subsets `K` of `U`
is the cohomology with compact supports of `U` when `U` is open, and that of `X` when `U` is all
of it.  For two open subsets of a Hausdorff space the limits of the long exact sequences of two
triples have, by excision, one family of relative terms, so the Euler characteristics satisfy
inclusion and exclusion.

## Main definition

* `StatementNotions.supportedCohomology R A U q`.

## Main results

* `StatementNotions.hasEulerCharacteristic_supported_union`: inclusion and exclusion.
* `StatementNotions.nonempty_supported_univ_equiv_of_compactSpace`: a compact space.
-/

open TopologicalSpace Module Set

namespace StatementNotions

open AlgebraicTopology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Type) [AddCommGroup A]
  [Module R A]

/-- The identity maps a subset into a larger one. -/
theorem mapsTo_id_of_subset {S S' : Set X} (h : S' ⊆ S) :
    MapsTo (ContinuousMap.id X) S' S :=
  fun _ hx => h hx

/-- An inclusion of subspaces maps the part in a subset into the part in a larger one. -/
theorem mapsTo_inclusion_preimage {S S' T T' : Set X} (hS : S' ⊆ S) (hT : T' ⊆ T) :
    MapsTo (⟨Set.inclusion hS, continuous_inclusion hS⟩ : C(↥S', ↥S))
      (Subtype.val ⁻¹' T') (Subtype.val ⁻¹' T) :=
  fun _ hx => hT hx

/-- The inclusion of a subspace maps the part in a subset into that subset. -/
theorem mapsTo_restrict_preimage (S T : Set X) :
    MapsTo ((ContinuousMap.id X).restrict S) (Subtype.val ⁻¹' T) T :=
  fun _ hx => hx

/-- The map `H^n(X, S) → H^n(X, S')` of relative classes for `S' ⊆ S`. -/
noncomputable def restrictAbs (n : ℕ) {S S' : Set X} (h : S' ⊆ S) :
    relativeCohomology R X A S n →ₗ[R] relativeCohomology R X A S' n :=
  relativeCohomology.map R A n (ContinuousMap.id X) (mapsTo_id_of_subset h)

/-- The map `H^n(S, T) → H^n(S', T')` of relative classes for `S' ⊆ S` and `T' ⊆ T`. -/
noncomputable def restrictPair (n : ℕ) {S S' T T' : Set X} (hS : S' ⊆ S) (hT : T' ⊆ T) :
    relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n →ₗ[R]
      relativeCohomology R ↥S' A (Subtype.val ⁻¹' T') n :=
  relativeCohomology.map R A n
    (⟨Set.inclusion hS, continuous_inclusion hS⟩ : C(↥S', ↥S)) (mapsTo_inclusion_preimage hS hT)

/-- Restricting twice is restricting once. -/
theorem restrictAbs_restrictAbs (n : ℕ) {S S' S'' : Set X} (h : S' ⊆ S) (h' : S'' ⊆ S')
    (c : relativeCohomology R X A S n) :
    restrictAbs R A n h' (restrictAbs R A n h c) = restrictAbs R A n (h'.trans h) c :=
  relativeCohomology.map_map R A n _ _ _ _ c _

/-- Restricting to the same pair does nothing. -/
theorem restrictAbs_self (n : ℕ) {S : Set X} (h : S ⊆ S) (c : relativeCohomology R X A S n) :
    restrictAbs R A n h c = c := by
  rw [restrictAbs, relativeCohomology.map_id]
  rfl

/-- Restricting twice is restricting once. -/
theorem restrictPair_restrictPair (n : ℕ) {S S' S'' T T' T'' : Set X} (hS : S' ⊆ S)
    (hS' : S'' ⊆ S') (hT : T' ⊆ T) (hT' : T'' ⊆ T')
    (c : relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n) :
    restrictPair R A n hS' hT' (restrictPair R A n hS hT c) =
      restrictPair R A n (hS'.trans hS) (hT'.trans hT) c :=
  relativeCohomology.map_map R A n _ _ _ _ c _

/-- Restricting to the same pair does nothing. -/
theorem restrictPair_self (n : ℕ) {S T : Set X} (hS : S ⊆ S) (hT : T ⊆ T)
    (c : relativeCohomology R ↥S A (Subtype.val ⁻¹' T) n) :
    restrictPair R A n hS hT c = c := by
  have h : MapsTo (ContinuousMap.id ↥S) (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' T) := mapsTo_id _
  show relativeCohomology.map R A n (ContinuousMap.id ↥S) h c = c
  rw [relativeCohomology.map_id]
  rfl

variable {P : Type} [Preorder P]

/-- The groups `H^n(X, S p)` of an antitone family form a directed system. -/
instance directedSystem_restrictAbs (n : ℕ) {S : P → Set X} (hS : Antitone S) :
    DirectedSystem (fun p => relativeCohomology R X A (S p) n)
      (fun _ _ h => ⇑(restrictAbs R A n (hS h))) where
  map_self _ c := restrictAbs_self R A n _ c
  map_map _ _ _ _ _ c := restrictAbs_restrictAbs R A n _ _ c

/-- The groups `H^n(S p, T p)` of antitone families form a directed system. -/
instance directedSystem_restrictPair (n : ℕ) {S T : P → Set X} (hS : Antitone S)
    (hT : Antitone T) :
    DirectedSystem (fun p => relativeCohomology R ↥(S p) A (Subtype.val ⁻¹' T p) n)
      (fun _ _ h => ⇑(restrictPair R A n (hS h) (hT h))) where
  map_self _ c := restrictPair_self R A n _ _ c
  map_map _ _ _ _ _ c := restrictPair_restrictPair R A n _ _ _ _ c

section Limit

variable [DecidableEq P]

/-- The limit of `H^n(X, S p)`. -/
abbrev limitAbs {S : P → Set X} (hS : Antitone S) (n : ℕ) : Type :=
  Module.DirectLimit (fun p => relativeCohomology R X A (S p) n)
    (fun _ _ h => restrictAbs R A n (hS h))

/-- The limit of `H^n(S p, T p)`. -/
abbrev limitPair {S T : P → Set X} (hS : Antitone S) (hT : Antitone T) (n : ℕ) : Type :=
  Module.DirectLimit (fun p => relativeCohomology R ↥(S p) A (Subtype.val ⁻¹' T p) n)
    (fun _ _ h => restrictPair R A n (hS h) (hT h))

variable {S T : P → Set X} (hS : Antitone S) (hT : Antitone T) (hTS : ∀ p, T p ⊆ S p)

/-- The first map of the limit of the sequences of the triples. -/
noncomputable def limitInclusion (n : ℕ) : limitAbs R A hS n →ₗ[R] limitAbs R A hT n :=
  Module.DirectLimit.map (fun p => restrictAbs R A n (hTS p)) fun p q h =>
    LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, restrictAbs_restrictAbs]

/-- The second map of the limit of the sequences of the triples. -/
noncomputable def limitRestriction (n : ℕ) : limitAbs R A hT n →ₗ[R] limitPair R A hS hT n :=
  Module.DirectLimit.map (fun p => relativeCohomology.map R A n
      ((ContinuousMap.id X).restrict (S p)) (mapsTo_restrict_preimage (S p) (T p))) fun p q h =>
    LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, restrictAbs, restrictPair]
      have h' : MapsTo ((ContinuousMap.id X).restrict (S q)) (Subtype.val ⁻¹' T q) (T p) :=
        (mapsTo_id_of_subset (hT h)).comp (mapsTo_restrict_preimage (S q) (T q))
      exact (relativeCohomology.map_map R A n (ContinuousMap.id X)
        ((ContinuousMap.id X).restrict (S q)) _ _ c h').trans
        (relativeCohomology.map_map R A n ((ContinuousMap.id X).restrict (S p))
          ⟨Set.inclusion (hS h), continuous_inclusion (hS h)⟩ _ _ c h').symm

/-- The connecting map of the limit of the sequences of the triples. -/
noncomputable def limitConnecting (n : ℕ) :
    limitPair R A hS hT n →ₗ[R] limitAbs R A hS (n + 1) :=
  Module.DirectLimit.map
    (fun p => relativeCohomology.connecting R A (S p) (Subtype.val ⁻¹' T p) n) fun p q h =>
    LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, restrictAbs, restrictPair]
      exact (relativeCohomology.map_connecting R A (ContinuousMap.id X) (fun _ hx => hS h hx)
        ⟨Set.inclusion (hS h), continuous_inclusion (hS h)⟩ (fun _ => rfl)
        (fun _ hx => hT h hx) n c).symm

variable [IsDirectedOrder P] [Nonempty P]

/-- The first map is injective in degree zero. -/
theorem injective_limitInclusion_zero : Function.Injective (limitInclusion R A hS hT hTS 0) := by
  refine injective_directLimitMap _ _ fun p => ?_
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [restrictAbs, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff,
    mem_relativeCoboundaries_zero_iff] at hc
  change singularCochainMap R A 0 (ContinuousMap.id X) (φ : singularCochain X A 0) = 0 at hc
  rw [singularCochainMap_id, LinearMap.id_apply] at hc
  rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  exact hc

/-- The limit sequence is exact at the absolute terms of the smaller sets. -/
theorem exact_limitInclusion_limitRestriction (n : ℕ) :
    Function.Exact (limitInclusion R A hS hT hTS n) (limitRestriction R A hS hT n) := by
  refine exact_directLimitMap _ _ _ _ fun p c => ⟨fun hc => ?_, ?_⟩
  · obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A
      (S := S p) (T := T p) n (fun _ hx => hTS p hx) (fun _ hx => hx) c hc
    exact ⟨c', hc'⟩
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_restrict_map_id R A (S := S p) (T := T p) n _ _ c'

include hTS in
/-- The limit sequence is exact at the relative terms. -/
theorem exact_limitRestriction_limitConnecting (n : ℕ) :
    Function.Exact (limitRestriction R A hS hT n) (limitConnecting R A hS hT n) := by
  refine exact_directLimitMap _ _ _ _ fun p c => ⟨fun hc => ?_, ?_⟩
  · exact relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R A
      (S := S p) (T := T p) n (hTS p) _ c hc
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.connecting_map_restrict R A (S := S p) (T := T p) n _ c'

/-- The limit sequence is exact at the absolute terms of the larger sets. -/
theorem exact_limitConnecting_limitInclusion (n : ℕ) :
    Function.Exact (limitConnecting R A hS hT n) (limitInclusion R A hS hT hTS (n + 1)) := by
  refine exact_directLimitMap _ _ _ _ fun p c => ⟨fun hc => ?_, ?_⟩
  · exact relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R A
      (S := S p) (T := T p) n (fun _ hx => hTS p hx) c hc
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_id_connecting R A (S := S p) (T := T p) n _ c'

end Limit

section Supported

/-- The compact subsets of `U`. -/
abbrev CompactsIn (U : Set X) : Type :=
  {K : Compacts X // (K : Set X) ⊆ U}

/-- The compact subsets of `U` are directed. -/
instance isDirectedOrder_compactsIn (U : Set X) : IsDirectedOrder (CompactsIn U) :=
  ⟨fun K L => ⟨⟨K.1 ⊔ L.1, by simpa using union_subset K.2 L.2⟩, show K.1 ≤ K.1 ⊔ L.1 from
      le_sup_left,
    show L.1 ≤ K.1 ⊔ L.1 from le_sup_right⟩⟩

/-- There is a compact subset of `U`. -/
instance nonempty_compactsIn (U : Set X) : Nonempty (CompactsIn U) :=
  ⟨⟨⊥, by simp⟩⟩

/-- The complements of the compact subsets of `U` decrease. -/
theorem antitone_compl_compactsIn (U : Set X) :
    Antitone fun K : CompactsIn U => ((K.1 : Set X))ᶜ :=
  fun _ _ h => compl_subset_compl.2 (SetLike.coe_subset_coe.2 h)

open Classical in
/-- **Cohomology with supports in the compact subsets of `U`.** -/
abbrev supportedCohomology (U : Set X) (n : ℕ) : Type :=
  limitAbs R A (antitone_compl_compactsIn U) n

variable (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module K M] [DecidableEq P]
  [IsDirectedOrder P] [Nonempty P]

/-- A cofinal family of complements of compact subsets of `U` computes the cohomology with
supports in them. -/
theorem nonempty_limitAbs_equiv_supported {U : Set X} {S : P → Set X} (hS : Antitone S)
    (κ : P → CompactsIn U) (hκ : Monotone κ) (hcof : ∀ L, ∃ p, L ≤ κ p)
    (h : ∀ p, S p = ((κ p).1 : Set X)ᶜ) (n : ℕ) :
    Nonempty (limitAbs K M hS n ≃ₗ[K] supportedCohomology K M U n) := by
  classical
  obtain ⟨E, -⟩ := exists_directLimit_equiv_of_cofinal
    (fA := fun _ _ hle => restrictAbs K M n (antitone_compl_compactsIn U hle)) κ hκ hcof
    (fG := fun _ _ hle => restrictAbs K M n (hS hle))
    (fun p => restrictAbs K M n (h p).ge)
    (fun p => Function.bijective_iff_has_inverse.2
      ⟨restrictAbs K M n (h p).le, fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self],
        fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self]⟩)
    fun p q hpq c => by rw [restrictAbs_restrictAbs, restrictAbs_restrictAbs]
  exact ⟨E⟩

/-- Excision for two open sets: `H^n(S₁ ∪ S₂, S₂)` is `H^n(S₁, S₁ ∩ S₂)`. -/
theorem bijective_restrictPair_excision (n : ℕ) {S S₁ S₂ T : Set X} (h₁ : IsOpen S₁)
    (h₂ : IsOpen S₂) (hS : S = S₁ ∪ S₂) (hT : T = S₁ ∩ S₂) (hS' : S₁ ⊆ S) (hT' : T ⊆ S₂) :
    Function.Bijective (restrictPair K M n (S := S) (S' := S₁) (T := S₂) (T' := T) hS' hT') := by
  set ι : C(↥S₁, ↥S) := ⟨Set.inclusion hS', continuous_inclusion hS'⟩ with hι
  set W : Set ↥S₁ := Subtype.val ⁻¹' T with hWdef
  have hW : W = ι ⁻¹' (Subtype.val ⁻¹' S₂) := by
    ext x
    simp [hWdef, hι, hT]
  have hcov : interior (range ι) ∪ interior (Subtype.val ⁻¹' S₂ : Set ↥S) = univ := by
    have hr : range ι = (Subtype.val ⁻¹' S₁ : Set ↥S) := by
      simp only [hι, ContinuousMap.coe_mk, range_inclusion]
      rfl
    rw [hr, (h₁.preimage continuous_subtype_val).interior_eq,
      (h₂.preimage continuous_subtype_val).interior_eq]
    refine eq_univ_of_forall fun x => ?_
    have hx : (x : X) ∈ S₁ ∪ S₂ := hS ▸ x.2
    exact hx
  have key : ∀ (W' : Set ↥S₁), W' = ι ⁻¹' (Subtype.val ⁻¹' S₂) →
      ∀ hm : MapsTo ι W' (Subtype.val ⁻¹' S₂ : Set ↥S),
        Function.Bijective (relativeCohomology.map K M n ι hm) := by
    rintro _ rfl hm
    exact relativeCohomology.bijective_map_excision (R := K) (A := M) ι
        (Topology.IsEmbedding.inclusion hS')
      _ hcov n hm
  exact key W hW (mapsTo_inclusion_preimage hS' hT')

open Classical in
/-- **Inclusion and exclusion** for cohomology supported in the compact subsets of two open
subsets of a Hausdorff space. -/
theorem hasEulerCharacteristic_supported_union [T2Space X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) {a b c : ℤ} (ha : HasEulerCharacteristic K (supportedCohomology K M U) a)
    (hb : HasEulerCharacteristic K (supportedCohomology K M V) b)
    (hc : HasEulerCharacteristic K (supportedCohomology K M (U ∩ V)) c) :
    HasEulerCharacteristic K (supportedCohomology K M (U ∪ V)) (a + (b - c)) := by
  let Q := CompactsIn U × CompactsIn V
  have : IsDirectedOrder Q := ⟨fun p q => by
    obtain ⟨i, hi, hi'⟩ := exists_ge_ge p.1 q.1
    obtain ⟨j, hj, hj'⟩ := exists_ge_ge p.2 q.2
    exact ⟨(i, j), ⟨hi, hj⟩, ⟨hi', hj'⟩⟩⟩
  have : Nonempty Q := ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
  let S₁ : Q → Set X := fun p => (p.1.1 : Set X)ᶜ
  let S₂ : Q → Set X := fun p => (p.2.1 : Set X)ᶜ
  let S : Q → Set X := fun p => ((p.1.1 ⊓ p.2.1 : Compacts X) : Set X)ᶜ
  let T : Q → Set X := fun p => ((p.1.1 ⊔ p.2.1 : Compacts X) : Set X)ᶜ
  have hS₁ : Antitone S₁ := fun p q h => antitone_compl_compactsIn U h.1
  have hS₂ : Antitone S₂ := fun p q h => antitone_compl_compactsIn V h.2
  have hS : Antitone S := fun p q h =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 (inf_le_inf h.1 h.2))
  have hT : Antitone T := fun p q h =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 (sup_le_sup h.1 h.2))
  have hTS₁ : ∀ p, T p ⊆ S₁ p := fun p =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 le_sup_left)
  have hS₂S : ∀ p, S₂ p ⊆ S p := fun p =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 inf_le_right)
  have hS₁S : ∀ p, S₁ p ⊆ S p := fun p =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 inf_le_left)
  have hTS₂ : ∀ p, T p ⊆ S₂ p := fun p =>
    compl_subset_compl.2 (SetLike.coe_subset_coe.2 le_sup_right)
  -- the four absolute limits
  have e₁ : ∀ n, Nonempty (limitAbs K M hS₁ n ≃ₗ[K] supportedCohomology K M U n) :=
    nonempty_limitAbs_equiv_supported K M hS₁ Prod.fst (fun _ _ h => h.1)
      (fun L => ⟨(L, Classical.arbitrary _), le_rfl⟩) fun _ => rfl
  have e₂ : ∀ n, Nonempty (limitAbs K M hS₂ n ≃ₗ[K] supportedCohomology K M V n) :=
    nonempty_limitAbs_equiv_supported K M hS₂ Prod.snd (fun _ _ h => h.2)
      (fun L => ⟨(Classical.arbitrary _, L), le_rfl⟩) fun _ => rfl
  have eI : ∀ n, Nonempty (limitAbs K M hS n ≃ₗ[K] supportedCohomology K M (U ∩ V) n) :=
    nonempty_limitAbs_equiv_supported K M hS
      (fun p => ⟨p.1.1 ⊓ p.2.1, by simpa using inter_subset_inter p.1.2 p.2.2⟩)
      (fun p q h => show p.1.1 ⊓ p.2.1 ≤ q.1.1 ⊓ q.2.1 from inf_le_inf h.1 h.2)
      (fun L => ⟨(⟨L.1, L.2.trans inter_subset_left⟩, ⟨L.1, L.2.trans inter_subset_right⟩),
        show L.1 ≤ L.1 ⊓ L.1 from le_inf le_rfl le_rfl⟩) fun _ => rfl
  have eU : ∀ n, Nonempty (limitAbs K M hT n ≃ₗ[K] supportedCohomology K M (U ∪ V) n) :=
    nonempty_limitAbs_equiv_supported K M hT
      (fun p => ⟨p.1.1 ⊔ p.2.1, by simpa using union_subset_union p.1.2 p.2.2⟩)
      (fun p q h => show p.1.1 ⊔ p.2.1 ≤ q.1.1 ⊔ q.2.1 from sup_le_sup h.1 h.2)
      (fun L => by
        obtain ⟨K₁, K₂, h₁, h₂, hK₁, hK₂, hK⟩ := L.1.isCompact.binary_compact_cover hU hV L.2
        refine ⟨(⟨⟨K₁, h₁⟩, hK₁⟩, ⟨⟨K₂, h₂⟩, hK₂⟩), ?_⟩
        show L.1 ≤ (⟨K₁, h₁⟩ ⊔ ⟨K₂, h₂⟩ : Compacts X)
        exact SetLike.coe_subset_coe.1 (by simp [hK])) fun _ => rfl
  -- excision identifies the relative limits
  have eQ : ∀ n, Nonempty (limitPair K M hS hS₂ n ≃ₗ[K] limitPair K M hS₁ hT n) := fun n => by
    have hb : ∀ p, Function.Bijective (restrictPair K M n (hS₁S p) (hTS₂ p)) := fun p =>
      bijective_restrictPair_excision K M n p.1.1.isCompact.isClosed.isOpen_compl
        p.2.1.isCompact.isClosed.isOpen_compl (by simp [S, compl_inter])
        (by simp [T, compl_union]) _ _
    refine ⟨Module.DirectLimit.congr (fun p => LinearEquiv.ofBijective _ (hb p))
      fun p q h => LinearMap.ext fun x => ?_⟩
    show restrictPair K M n (hS₁S q) (hTS₂ q) (restrictPair K M n (hS h) (hS₂ h) x) =
      restrictPair K M n (hS₁ h) (hT h) (restrictPair K M n (hS₁S p) (hTS₂ p) x)
    rw [restrictPair_restrictPair, restrictPair_restrictPair]
  have hQ := HasEulerCharacteristic.right_of_exact
    (limitInclusion K M hS hS₂ hS₂S) (limitRestriction K M hS hS₂) (limitConnecting K M hS hS₂)
    (injective_limitInclusion_zero K M hS hS₂ hS₂S)
    (exact_limitInclusion_limitRestriction K M hS hS₂ hS₂S)
    (exact_limitRestriction_limitConnecting K M hS hS₂ hS₂S)
    (exact_limitConnecting_limitInclusion K M hS hS₂ hS₂S)
    (hc.congr fun n => (eI n).map LinearEquiv.symm) (hb.congr fun n => (e₂ n).map LinearEquiv.symm)
  exact (HasEulerCharacteristic.middle_of_exact
    (limitInclusion K M hS₁ hT hTS₁) (limitRestriction K M hS₁ hT) (limitConnecting K M hS₁ hT)
    (injective_limitInclusion_zero K M hS₁ hT hTS₁)
    (exact_limitInclusion_limitRestriction K M hS₁ hT hTS₁)
    (exact_limitRestriction_limitConnecting K M hS₁ hT hTS₁)
    (exact_limitConnecting_limitInclusion K M hS₁ hT hTS₁)
    (ha.congr fun n => (e₁ n).map LinearEquiv.symm) (hQ.congr eQ)).congr eU

omit [DecidableEq P] [IsDirectedOrder P] [Nonempty P] in
open Classical in
/-- In a compact space the cohomology supported in all compact sets is that relative to the empty
set. -/
theorem nonempty_supported_univ_equiv_of_compactSpace [CompactSpace X] (n : ℕ) :
    Nonempty (relativeCohomology K X M ∅ n ≃ₗ[K] supportedCohomology K M (univ : Set X) n) := by
  have ht : IsTop (⟨⊤, subset_univ _⟩ : CompactsIn (univ : Set X)) := fun L =>
    show L.1 ≤ ⊤ from le_top
  have h0 : (((⊤ : Compacts X) : Set X))ᶜ = (∅ : Set X) := by simp
  have := directedSystem_restrictAbs K M n (antitone_compl_compactsIn (univ : Set X))
  have hb := Module.DirectLimit.bijective_of_of_isTop (R := K)
    (f := fun (i j : CompactsIn (univ : Set X)) (h : i ≤ j) =>
      restrictAbs K M n (antitone_compl_compactsIn (univ : Set X) h)) ht
  exact ⟨(LinearEquiv.ofBijective (restrictAbs K M n h0.le)
      (Function.bijective_iff_has_inverse.2 ⟨restrictAbs K M n h0.ge,
        fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self],
        fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self]⟩)).trans
    (LinearEquiv.ofBijective (Module.DirectLimit.of K (CompactsIn (univ : Set X)) _ _ _) hb)⟩

end Supported

end StatementNotions
