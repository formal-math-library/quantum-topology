import Canon.Models.MayerVietorisExact

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex SingularExcision
  MayerVietorisExact

namespace MayerVietorisNatural

section Map

variable (R : Type u) [CommRing R] {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']

/-- The map `S → S'` of subspaces that a continuous `φ : X → X'` with `φ(S) ⊆ S'` restricts to,
as a morphism of `TopCat`. -/
abbrev restrictHom (φ : C(X, X')) {S : Set X} {S' : Set X'} (h : Set.MapsTo φ S S') :
    TopCat.of S ⟶ TopCat.of S' :=
  TopCat.ofHom ⟨h.restrict φ S S', φ.continuous.restrict h⟩

/-- The map `H_k(S; R) → H_k(S'; R)` induced by a continuous `φ : X → X'` with `φ(S) ⊆ S'`. -/
abbrev mapH (k : ℕ) (φ : C(X, X')) {S : Set X} {S' : Set X'} (h : Set.MapsTo φ S S') :
    H R k S ⟶ H R k S' :=
  (FR R k).map (restrictHom φ h)

/-- The map `H_k(X; R) → H_k(X'; R)` induced by a continuous `φ : X → X'`. -/
abbrev mapX (k : ℕ) (φ : C(X, X')) : H R k X ⟶ H R k X' :=
  (FR R k).map (TopCat.ofHom φ)

/-- Test: the identity of `X` induces the identity of `H_k(S; R)` for every `S ⊆ X`. -/
theorem mapH_id (k : ℕ) (S : Set X) :
    mapH R k (ContinuousMap.id X) (Set.mapsTo_id S) = 𝟙 (H R k S) :=
  (FR R k).map_id (TopCat.of S)

/-- Test: the identity of `X` induces the identity of `H_k(X; R)`. -/
theorem mapX_id (k : ℕ) : mapX R k (ContinuousMap.id X) = 𝟙 (H R k X) :=
  (FR R k).map_id (TopCat.of X)

variable (k : ℕ) (φ : C(X, X')) {S : Set X} {S' : Set X'} (h : Set.MapsTo φ S S')

/-- Square: `H_k(S) → H_k(X) → H_k(X')` equals `H_k(S) → H_k(S') → H_k(X')`. -/
theorem toSpace_mapX : toSpace R k S ≫ mapX R k φ = mapH R k φ h ≫ toSpace R k S' := by
  have e : (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of S ⟶ TopCat.of X) ≫
      TopCat.ofHom φ = restrictHom φ h ≫
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of S' ⟶ TopCat.of X') :=
    rfl
  exact ((FR R k).map_comp _ _).symm.trans
    ((congrArg (FR R k).map e).trans ((FR R k).map_comp _ _))

/-- Square: for `T ⊆ S` and `T' ⊆ S'` with `φ(T) ⊆ T'`, the inclusion `H_k(T) → H_k(S)`
followed by `φ` equals `φ` followed by `H_k(T') → H_k(S')`. -/
theorem inclH_mapH {T : Set X} {T' : Set X'} (hT : Set.MapsTo φ T T') (hS : T ⊆ S)
    (hS' : T' ⊆ S') : inclH R k hS ≫ mapH R k φ h = mapH R k φ hT ≫ inclH R k hS' :=
  ((FR R k).map_comp _ _).symm.trans ((FR R k).map_comp (restrictHom φ hT)
    (TopCat.ofHom ⟨Set.inclusion hS', continuous_inclusion hS'⟩))

variable {A B : Set X} {A' B' : Set X'} (hA : Set.MapsTo φ A A') (hB : Set.MapsTo φ B B')

/-- **Naturality of `mvSum`.** If `φ(A) ⊆ A'` and `φ(B) ⊆ B'`, then `φ` on `H_k(X)` after
`(a, b) ↦ a + b` equals `(a, b) ↦ a + b` after `φ` on `H_k(A) × H_k(B)`. -/
theorem mvSum_natural : (mapX R k φ).hom ∘ₗ mvSum R A B k =
    mvSum R A' B' k ∘ₗ (mapH R k φ hA).hom.prodMap (mapH R k φ hB).hom := by
  refine LinearMap.ext fun ⟨a, b⟩ => ?_
  refine (map_add (mapX R k φ).hom _ _).trans ?_
  exact congrArg₂ (· + ·)
    (congrArg (fun ψ => ModuleCat.Hom.hom ψ a) (toSpace_mapX R k φ hA))
    (congrArg (fun ψ => ModuleCat.Hom.hom ψ b) (toSpace_mapX R k φ hB))

/-- **Naturality of `mvDiff`.** If `φ(A) ⊆ A'` and `φ(B) ⊆ B'`, then `φ` on
`H_k(A) × H_k(B)` after `x ↦ (i x, -j x)` equals `x ↦ (i x, -j x)` after `φ` on `H_k(A ∩ B)`. -/
theorem mvDiff_natural : (mapH R k φ hA).hom.prodMap (mapH R k φ hB).hom ∘ₗ mvDiff R A B k =
    mvDiff R A' B' k ∘ₗ (mapH R k φ (hA.inter_inter hB)).hom := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · exact congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
      (inclH_mapH R k φ hA (hA.inter_inter hB) Set.inter_subset_left Set.inter_subset_left)
  · refine (map_neg (mapH R k φ hB).hom _).trans (congrArg Neg.neg ?_)
    exact congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
      (inclH_mapH R k φ hB (hA.inter_inter hB) Set.inter_subset_right Set.inter_subset_right)

/-- The map `A ∩ B → A' ∩ B'` induced by `φ`, on `A ∩ B` in the form `interIn` used by the
chain-level sequence (a subspace of `B`). -/
abbrev interMap : TopCat.of (interIn (TopCat.of X) A B) ⟶
    TopCat.of (interIn (TopCat.of X') A' B') :=
  TopCat.ofHom ⟨fun x => ⟨⟨φ x.1.1, hB x.1.2⟩, hA x.2⟩,
    ((φ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _⟩

/-- The map of small simplices `A+B → A'+B'` induced by `φ`: a simplex of `X` lying in `A`
(in `B`) is sent to a simplex of `X'` lying in `A'` (in `B'`). -/
def smallMap : smallSSet (TopCat.of X) A B ⟶ smallSSet (TopCat.of X') A' B' :=
  SSet.Subcomplex.lift ((TopCat.smallSimplices (TopCat.of X) ![A, B]).ι ≫
    TopCat.toSSet.map (TopCat.ofHom φ)) (by
      rintro n _ ⟨σ, rfl⟩
      obtain ⟨j, hj⟩ := σ.2
      refine ⟨j, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hm : Set.MapsTo φ (![A, B] j) (![A', B'] j) := by
        fin_cases j
        exacts [hA, hB]
      exact hm (hj ⟨t, rfl⟩))

/-- The morphism of chain-level Mayer–Vietoris sequences induced by `φ`:
`C(A ∩ B) → C(A' ∩ B')`, `C(A) ⊞ C(B) → C(A') ⊞ C(B')` and `C(A+B) → C(A'+B')`. -/
def mvSqMap : (mvSq R A B).shortComplex ⟶ (mvSq R A' B').shortComplex where
  τ₁ := SSet.chainComplexMap (TopCat.toSSet.map (interMap φ hA hB)) (ModuleCat.of R R)
  τ₂ := biprod.map (SSet.chainComplexMap (TopCat.toSSet.map (restrictHom φ hA)) _)
    (SSet.chainComplexMap (TopCat.toSSet.map (restrictHom φ hB)) _)
  τ₃ := SSet.chainComplexMap (smallMap φ hA hB) (ModuleCat.of R R)
  comm₁₂ := by
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [CommSq.shortComplex, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, SSet.chainComplexMap, ← Functor.map_comp]
      rfl
    · simp only [CommSq.shortComplex, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp,
        SSet.chainComplexMap, ← Functor.map_comp]
      rfl
  comm₂₃ := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [CommSq.shortComplex, biprod.inl_map_assoc, biprod.inl_desc,
        biprod.inl_desc_assoc, chainsInl, SSet.chainComplexMap, ← Functor.map_comp]
      rfl
    · simp only [CommSq.shortComplex, biprod.inr_map_assoc, biprod.inr_desc,
        biprod.inr_desc_assoc, chainsInr, SSet.chainComplexMap, ← Functor.map_comp]
      rfl

/-- Mathlib's `δ_naturality` for `mvSqMap`: the chain-level connecting maps commute with the
maps induced by `φ`. -/
theorem δ_mvSqMap :
    (mvSq_shortExact R A B).δ (k + 1) k rfl ≫ homologyMap (mvSqMap R φ hA hB).τ₁ k =
      homologyMap (mvSqMap R φ hA hB).τ₃ (k + 1) ≫ (mvSq_shortExact R A' B').δ (k + 1) k rfl :=
  HomologySequence.δ_naturality (mvSqMap R φ hA hB) _ _ (k + 1) k rfl

/-- Square for `isoSmall`: the comparison `H_k(A+B) ≅ H_k(X)` commutes with the maps induced
by `φ`, read with the inverse isomorphisms. -/
theorem isoSmall_inv_natural (h : interior A ∪ interior B = Set.univ)
    (h' : interior A' ∪ interior B' = Set.univ) :
    (isoSmall R A B h k).inv ≫ homologyMap (mvSqMap R φ hA hB).τ₃ k =
      mapX R k φ ≫ (isoSmall R A' B' h' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  have e : SSet.chainComplexMap (smallMap φ hA hB) (ModuleCat.of R R) ≫
      smallChainsι (ModuleCat.of R R) (TopCat.of X') A' B' =
      smallChainsι (ModuleCat.of R R) (TopCat.of X) A B ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom φ)) (ModuleCat.of R R) := by
    simp only [SSet.chainComplexMap, ← Functor.map_comp]
    rfl
  exact (homologyMap_comp _ _ k).symm.trans
    ((congrArg (fun ψ => homologyMap ψ k) e).trans (homologyMap_comp _ _ k))

/-- Square for `isoInter`: the identification of `H_k(interIn)` with `H_k(A ∩ B)` commutes
with the maps induced by `φ`. -/
theorem isoInter_natural :
    (isoInter R A B k).hom ≫ mapH R k φ (hA.inter_inter hB) =
      homologyMap (mvSqMap R φ hA hB).τ₁ k ≫ (isoInter R A' B' k).hom := by
  have e : (TopCat.isoOfHomeo (interHomeo A B)).hom ≫ restrictHom φ (hA.inter_inter hB) =
      interMap φ hA hB ≫ (TopCat.isoOfHomeo (interHomeo A' B')).hom := rfl
  refine ((FR R k).map_comp _ _).symm.trans ?_
  refine (congrArg (FR R k).map e).trans ?_
  refine ((FR R k).map_comp _ _).trans ?_
  exact congrArg (· ≫ (isoInter R A' B' k).hom) (FR_map_eq R (interMap φ hA hB) k)

/-- **Naturality of `mvδ`.** Let the interiors of `A, B` cover `X` and those of `A', B'` cover
`X'`, with `φ(A) ⊆ A'` and `φ(B) ⊆ B'`. Then `φ` on `H_k(A ∩ B)` after
`δ : H_{k+1}(X) → H_k(A ∩ B)` equals `δ' : H_{k+1}(X') → H_k(A' ∩ B')` after `φ` on
`H_{k+1}(X)`. -/
theorem mvδ_natural (h : interior A ∪ interior B = Set.univ)
    (h' : interior A' ∪ interior B' = Set.univ) :
    (mapH R k φ (hA.inter_inter hB)).hom ∘ₗ mvδ R A B h k =
      mvδ R A' B' h' k ∘ₗ (mapX R (k + 1) φ).hom := by
  have e : ((isoSmall R A B h (k + 1)).inv ≫ (mvSq_shortExact R A B).δ (k + 1) k rfl ≫
      (isoInter R A B k).hom) ≫ mapH R k φ (hA.inter_inter hB) =
      mapX R (k + 1) φ ≫ (isoSmall R A' B' h' (k + 1)).inv ≫
        (mvSq_shortExact R A' B').δ (k + 1) k rfl ≫ (isoInter R A' B' k).hom := by
    rw [Category.assoc, Category.assoc, isoInter_natural R k φ hA hB, ← Category.assoc
      ((mvSq_shortExact R A B).δ (k + 1) k rfl), δ_mvSqMap R k φ hA hB, Category.assoc,
      ← Category.assoc (isoSmall R A B h (k + 1)).inv,
      isoSmall_inv_natural R (k + 1) φ hA hB h h', Category.assoc]
  exact LinearMap.ext fun x => congrArg (fun ψ => ModuleCat.Hom.hom ψ x) e

/-- Test: for `φ = id`, `mvδ_natural` says `δ ∘ id = δ`: the map induced on `H_k(A ∩ B)` by the
identity is the identity (`mapH_id`). -/
theorem mvδ_natural_id (h : interior A ∪ interior B = Set.univ) :
    mvδ R A B h k ∘ₗ (mapX R (k + 1) (ContinuousMap.id X)).hom = mvδ R A B h k := by
  refine (mvδ_natural R k (ContinuousMap.id X) (Set.mapsTo_id A) (Set.mapsTo_id B) h h).symm.trans
    (LinearMap.ext fun x => ?_)
  exact congrArg (fun ψ => ModuleCat.Hom.hom ψ (mvδ R A B h k x)) (mapH_id R k (A ∩ B))

/-- Test: for `φ = id`, `mvSum_natural` says `id ∘ Σ = Σ ∘ (id × id)`, and both vertical maps are
identities (`mapX_id`, `mapH_id`). -/
theorem mvSum_natural_id :
    mvSum R A B k ∘ₗ (mapH R k (ContinuousMap.id X) (Set.mapsTo_id A)).hom.prodMap
      (mapH R k (ContinuousMap.id X) (Set.mapsTo_id B)).hom = mvSum R A B k := by
  refine (mvSum_natural R k (ContinuousMap.id X) (Set.mapsTo_id A) (Set.mapsTo_id B)).symm.trans
    (LinearMap.ext fun x => ?_)
  exact congrArg (fun ψ => ModuleCat.Hom.hom ψ (mvSum R A B k x)) (mapX_id R k)

end Map

section Nested

variable (R : Type u) [CommRing R] {Y : Type u} [TopologicalSpace Y] {A B A' B' : Set Y}

/-- The inclusion `↥(A ∪ B) → ↥(A' ∪ B')` for `A ⊆ A'` and `B ⊆ B'`, as a continuous map. -/
abbrev unionIncl (hA : A ⊆ A') (hB : B ⊆ B') : C(↥(A ∪ B), ↥(A' ∪ B')) :=
  ⟨Set.inclusion (Set.union_subset_union hA hB), continuous_inclusion _⟩

/-- The trace `S ∩ U` of `S ⊆ Y` on the subspace `U ⊆ Y`, as a subset of `↥U`. -/
abbrev trace (U S : Set Y) : Set U := Subtype.val ⁻¹' S

/-- For `S ⊆ S'`, the inclusion `↥(A ∪ B) → ↥(A' ∪ B')` maps the trace of `S` into the trace
of `S'`. -/
theorem mapsTo_trace (hA : A ⊆ A') (hB : B ⊆ B') {S S' : Set Y} (hS : S ⊆ S') :
    Set.MapsTo (unionIncl hA hB) (trace (A ∪ B) S) (trace (A' ∪ B') S') :=
  fun _ hx => hS hx

/-- For open `A`, `B ⊆ Y`, the interiors of the traces of `A` and `B` cover `↥(A ∪ B)`. -/
theorem isCover_union (hA : IsOpen A) (hB : IsOpen B) :
    interior (trace (A ∪ B) A) ∪ interior (trace (A ∪ B) B) = Set.univ :=
  interior_union_of_isOpen (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (Set.eq_univ_of_forall fun x => x.2)

variable (k : ℕ) (hA : A ⊆ A') (hB : B ⊆ B')

/-- **Nested covers, `mvSum`.** For `A ⊆ A'`, `B ⊆ B'` in `Y`, the inclusion
`↥(A ∪ B) → ↥(A' ∪ B')` commutes with `(a, b) ↦ a + b` of the two Mayer–Vietoris sequences
(covers: the traces of `A, B` and of `A', B'`). -/
theorem mvSum_natural_incl :
    (mapX R k (unionIncl hA hB)).hom ∘ₗ mvSum R (trace (A ∪ B) A) (trace (A ∪ B) B) k =
      mvSum R (trace (A' ∪ B') A') (trace (A' ∪ B') B') k ∘ₗ
        (mapH R k _ (mapsTo_trace hA hB hA)).hom.prodMap
          (mapH R k _ (mapsTo_trace hA hB hB)).hom :=
  mvSum_natural R k _ _ _

/-- **Nested covers, `mvDiff`.** For `A ⊆ A'`, `B ⊆ B'` in `Y`, the inclusion
`↥(A ∪ B) → ↥(A' ∪ B')` commutes with `x ↦ (i x, -j x)` of the two Mayer–Vietoris sequences. -/
theorem mvDiff_natural_incl :
    (mapH R k _ (mapsTo_trace hA hB hA)).hom.prodMap (mapH R k _ (mapsTo_trace hA hB hB)).hom ∘ₗ
        mvDiff R (trace (A ∪ B) A) (trace (A ∪ B) B) k =
      mvDiff R (trace (A' ∪ B') A') (trace (A' ∪ B') B') k ∘ₗ
        (mapH R k _ ((mapsTo_trace hA hB hA).inter_inter (mapsTo_trace hA hB hB))).hom :=
  mvDiff_natural R k _ _ _

/-- **Nested covers, `mvδ`.** For `A ⊆ A'`, `B ⊆ B'` in `Y` whose traces cover `↥(A ∪ B)` and
`↥(A' ∪ B')` (by interiors), the inclusion `↥(A ∪ B) → ↥(A' ∪ B')` commutes with the two
connecting maps `δ : H_{k+1}(A ∪ B) → H_k(A ∩ B)` and `δ' : H_{k+1}(A' ∪ B') → H_k(A' ∩ B')`. -/
theorem mvδ_natural_incl
    (h : interior (trace (A ∪ B) A) ∪ interior (trace (A ∪ B) B) = Set.univ)
    (h' : interior (trace (A' ∪ B') A') ∪ interior (trace (A' ∪ B') B') = Set.univ) :
    (mapH R k _ ((mapsTo_trace hA hB hA).inter_inter (mapsTo_trace hA hB hB))).hom ∘ₗ
        mvδ R (trace (A ∪ B) A) (trace (A ∪ B) B) h k =
      mvδ R (trace (A' ∪ B') A') (trace (A' ∪ B') B') h' k ∘ₗ
        (mapX R (k + 1) (unionIncl hA hB)).hom :=
  mvδ_natural R k _ (mapsTo_trace hA hB hA) (mapsTo_trace hA hB hB) h h'

end Nested

end MayerVietorisNatural
