import Canon.Models.LocalHomologyPairs
import Mathlib.Geometry.Manifold.ChartedSpace

universe u

noncomputable section

open CategoryTheory Limits LocalHomologyPairs

namespace LocalHomologyTransport

section Maps

variable (R : Type u) [CommRing R] {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P]

/-- The map of pairs `(M, M ∖ K) → (N, N ∖ L)` of a continuous `f : M → N` with
`f ⁻¹' L ⊆ K`. -/
def pairMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) :
    TopPair.ofSubset (Kᶜ : Set (TopCat.of M)) ⟶ TopPair.ofSubset (Lᶜ : Set (TopCat.of N)) :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom ⟨fun x => ⟨f x.1, fun hx => x.2 (h hx)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)

/-- The map `H_k(M, M ∖ K; R) → H_k(N, N ∖ L; R)` induced by a continuous `f : M → N` with
`f ⁻¹' L ⊆ K`. -/
def lhMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ) :
    LH R M K k →ₗ[R] LH R N L k :=
  (TopPair.singularHomologyMap R (pairMap f h) k).hom

/-- The map on relative homology of a composite of maps of pairs is the composite. -/
theorem singularHomologyMap_comp {P Q S : TopPair.{u}} (g : P ⟶ Q) (h : Q ⟶ S) (k : ℕ) :
    TopPair.singularHomologyMap R (g ≫ h) k =
      TopPair.singularHomologyMap R g k ≫ TopPair.singularHomologyMap R h k := by
  rw [TopPair.singularHomologyMap, TopPair.singularHomologyMap, TopPair.singularHomologyMap,
    ← HomologicalComplex.homologyMap_comp]
  congr 1
  refine coequalizer.hom_ext ?_
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [cokernel.π_desc, ← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
    ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Functoriality of `lhMap`: `g_* ∘ f_* = (g ∘ f)_*`, for any map `gf` equal to `g ∘ f`. -/
theorem lhMap_lhMap (f : C(M, N)) (g : C(N, P)) (gf : C(M, P)) (hgf : ∀ x, g (f x) = gf x)
    {K : Set M} {L : Set N} {Q : Set P} (hf : f ⁻¹' L ⊆ K) (hg : g ⁻¹' Q ⊆ L)
    (h : gf ⁻¹' Q ⊆ K) (k : ℕ) (a : LH R M K k) :
    lhMap R g hg k (lhMap R f hf k a) = lhMap R gf h k a := by
  obtain rfl : gf = g.comp f := ContinuousMap.ext fun x => (hgf x).symm
  rw [lhMap, lhMap, lhMap, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← singularHomologyMap_comp]
  rfl

/-- `restrict` is `lhMap` of the identity. -/
theorem restrict_eq_lhMap {K L : Set M} (h : K ⊆ L) (k : ℕ) :
    restrict R h k = lhMap R (ContinuousMap.id M) h k :=
  rfl

/-- A map equal to the identity induces the identity. -/
theorem lhMap_eq_self (f : C(M, M)) (hf : ∀ x, f x = x) {K : Set M} (h : f ⁻¹' K ⊆ K) (k : ℕ)
    (a : LH R M K k) : lhMap R f h k a = a := by
  obtain rfl : f = ContinuousMap.id M := ContinuousMap.ext hf
  exact restrict_id R K k a

/-- Naturality: `lhMap` followed by a restriction is `lhMap`. -/
theorem restrict_lhMap (f : C(M, N)) {K K' : Set M} {L L' : Set N} (h : f ⁻¹' L ⊆ K)
    (h' : f ⁻¹' L' ⊆ K') (hL : L' ⊆ L) (hK : K' ⊆ K) (k : ℕ) (a : LH R M K k) :
    restrict R hL k (lhMap R f h k a) = lhMap R f h' k (restrict R hK k a) :=
  (lhMap_lhMap R f (ContinuousMap.id N) f (fun _ => rfl) h hL (fun _ hx => hK (h' hx)) k
    a).trans (lhMap_lhMap R (ContinuousMap.id M) f f (fun _ => rfl) hK h' _ k a).symm

end Maps

section Homeo

variable (R : Type u) [CommRing R] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- For a homeomorphism `h` with `h '' K = L`, the preimage of `L` lies in `K`. -/
theorem preimage_subset_of_image_eq (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) :
    (h : C(M, N)) ⁻¹' L ⊆ K := by
  subst hKL
  rintro x ⟨y, hy, hxy⟩
  exact h.injective hxy ▸ hy

/-- For a homeomorphism `h` with `h '' K = L`, the preimage of `K` under `h.symm` lies in `L`. -/
theorem symm_preimage_subset_of_image_eq (h : M ≃ₜ N) {K : Set M} {L : Set N}
    (hKL : h '' K = L) : (h.symm : C(N, M)) ⁻¹' K ⊆ L :=
  fun y hy => hKL ▸ ⟨h.symm y, hy, h.apply_symm_apply y⟩

/-- `h_*` after `h.symm_*` is the identity, for a homeomorphism `h` with `h '' K = L`. -/
theorem lhMap_homeo_symm (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) (k : ℕ)
    (a : LH R N L k) : lhMap R (h : C(M, N)) (preimage_subset_of_image_eq h hKL) k
      (lhMap R (h.symm : C(N, M)) (symm_preimage_subset_of_image_eq h hKL) k a) = a :=
  (lhMap_lhMap R (h.symm : C(N, M)) (h : C(M, N)) (ContinuousMap.id N) h.apply_symm_apply _ _
    (fun _ hx => hx) k a).trans (restrict_id R L k a)

/-- `h.symm_*` after `h_*` is the identity, for a homeomorphism `h` with `h '' K = L`. -/
theorem lhMap_symm_homeo (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) (k : ℕ)
    (a : LH R M K k) : lhMap R (h.symm : C(N, M)) (symm_preimage_subset_of_image_eq h hKL) k
      (lhMap R (h : C(M, N)) (preimage_subset_of_image_eq h hKL) k a) = a :=
  (lhMap_lhMap R (h : C(M, N)) (h.symm : C(N, M)) (ContinuousMap.id M) h.symm_apply_apply _ _
    (fun _ hx => hx) k a).trans (restrict_id R K k a)

/-- **Homeomorphism invariance**: a homeomorphism `h : M ≃ₜ N` with `h '' K = L` induces
`H_k(M, M ∖ K; R) ≃ H_k(N, N ∖ L; R)`. The forward map is `lhMap` of `h`, the inverse `lhMap`
of `h.symm`. -/
def homeoEquiv (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) (k : ℕ) :
    LH R M K k ≃ₗ[R] LH R N L k where
  toLinearMap := lhMap R (h : C(M, N)) (preimage_subset_of_image_eq h hKL) k
  invFun := lhMap R (h.symm : C(N, M)) (symm_preimage_subset_of_image_eq h hKL) k
  left_inv := lhMap_symm_homeo R h hKL k
  right_inv := lhMap_homeo_symm R h hKL k

/-- The forward map of `homeoEquiv` is `lhMap` of the homeomorphism. -/
theorem homeoEquiv_apply (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) (k : ℕ)
    (a : LH R M K k) :
    homeoEquiv R h hKL k a = lhMap R (h : C(M, N)) (preimage_subset_of_image_eq h hKL) k a :=
  rfl

/-- `homeoEquiv` commutes with restriction from `K` to `K' ⊆ K`. -/
theorem homeoEquiv_restrict (h : M ≃ₜ N) {K K' : Set M} {L L' : Set N} (hKL : h '' K = L)
    (hKL' : h '' K' = L') (hK : K' ⊆ K) (hL : L' ⊆ L) (k : ℕ) (a : LH R M K k) :
    homeoEquiv R h hKL' k (restrict R hK k a) = restrict R hL k (homeoEquiv R h hKL k a) :=
  (restrict_lhMap R _ _ _ hL hK k a).symm

/-- `homeoEquiv` commutes with the maps to a point: `toPoint` at `x ∈ K` and at `h x ∈ L`. -/
theorem homeoEquiv_toPoint (h : M ≃ₜ N) {K : Set M} {L : Set N} (hKL : h '' K = L) {x : M}
    (hx : x ∈ K) (k : ℕ) (a : LH R M K k) :
    homeoEquiv R h (Set.image_singleton (f := h) (a := x)) k (toPoint R hx k a) =
      toPoint R (hKL ▸ Set.mem_image_of_mem h hx) k (homeoEquiv R h hKL k a) :=
  homeoEquiv_restrict R h hKL _ _ _ k a

end Homeo

section Open

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- The inclusion `U → M` of a subset, as a continuous map. -/
abbrev valMap (U : Set M) : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **Excision to an open set**: for `U` open and `closure K ⊆ U`, the inclusion
`(U, U ∖ K) → (M, M ∖ K)` is bijective on `H_k`. Here `K' = U ∩ K` as a subset of `U`. -/
theorem bijective_lhMap_val {U : Set M} (hU : IsOpen U) {K : Set M} (hK : closure K ⊆ U)
    {K' : Set U} (hK' : Subtype.val ⁻¹' K = K') (h : valMap U ⁻¹' K ⊆ K') (k : ℕ) :
    Function.Bijective (lhMap R (valMap U) h k) := by
  subst hK'
  have hc : interior (Kᶜ : Set (TopCat.of M)) ∪ interior U = Set.univ := by
    rw [interior_compl, hU.interior_eq]
    exact Set.eq_univ_of_forall fun x =>
      (em (x ∈ closure K)).elim (fun hx => Or.inr (hK hx)) Or.inl
  have := SingularExcision.isIso_singularHomologyMap_pairIncl R (TopCat.of M) Kᶜ U hc k
  exact (asIso (TopPair.singularHomologyMap R
    (SingularExcision.pairIncl (TopCat.of M) Kᶜ U) k)).toLinearEquiv.bijective

/-- **Excision to an open set**: `H_k(U, U ∖ K; R) ≃ H_k(M, M ∖ K; R)` for `U` open and
`closure K ⊆ U`; the map is induced by the inclusion `U → M`. -/
def openEquiv {U : Set M} (hU : IsOpen U) {K : Set M} (hK : closure K ⊆ U) (k : ℕ) :
    LH R U (Subtype.val ⁻¹' K) k ≃ₗ[R] LH R M K k :=
  LinearEquiv.ofBijective _ (bijective_lhMap_val R hU hK rfl (fun _ hx => hx) k)

/-- The map of `openEquiv` is `lhMap` of the inclusion. -/
theorem openEquiv_apply {U : Set M} (hU : IsOpen U) {K : Set M} (hK : closure K ⊆ U) (k : ℕ)
    (a : LH R U (Subtype.val ⁻¹' K) k) :
    openEquiv R hU hK k a = lhMap R (valMap U) (fun _ hx => hx) k a :=
  rfl

/-- `openEquiv` commutes with restriction from `K` to `K' ⊆ K`. -/
theorem openEquiv_restrict {U : Set M} (hU : IsOpen U) {K K' : Set M} (hK : closure K ⊆ U)
    (hK' : closure K' ⊆ U) (h : K' ⊆ K) (k : ℕ) (a : LH R U (Subtype.val ⁻¹' K) k) :
    openEquiv R hU hK' k (restrict R (Set.preimage_mono h) k a) =
      restrict R h k (openEquiv R hU hK k a) :=
  (restrict_lhMap R _ _ _ h _ k a).symm

/-- `openEquiv` for a closed `K ⊆ U`. -/
abbrev openEquivOfClosed {U : Set M} (hU : IsOpen U) {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U)
    (k : ℕ) : LH R U (Subtype.val ⁻¹' K) k ≃ₗ[R] LH R M K k :=
  openEquiv R hU (by rw [hK.closure_eq]; exact hKU) k

/-- `openEquiv` for a compact `K ⊆ U` in a Hausdorff space. -/
abbrev openEquivOfCompact [T2Space M] {U : Set M} (hU : IsOpen U) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) (k : ℕ) : LH R U (Subtype.val ⁻¹' K) k ≃ₗ[R] LH R M K k :=
  openEquivOfClosed R hU hK.isClosed hKU k

end Open

section Top

variable (R : Type u) [CommRing R] (M : Type u) [TopologicalSpace M]

/-- The chain map `C(M ∖ M; R) → C(M; R)` of the empty subspace is zero. -/
theorem complIncl_univ_eq_zero : complIncl R (Set.univ : Set M) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun i => Sigma.hom_ext _ _ fun σ => ?_
  obtain ⟨p⟩ := (inferInstance : Nonempty (stdSimplex ℝ (Fin (i + 1))))
  exact ((TopCat.toSSetObjEquiv _ _ σ p).2 (Set.mem_univ _)).elim

/-- The quotient map `C(M; R) → C(M, M ∖ M; R)` is an isomorphism. -/
instance isIso_π_univ : IsIso (cokernel.π (complIncl R (Set.univ : Set M))) :=
  cokernel.π_of_zero (complIncl_univ_eq_zero R M)

/-- **The top class**: `H_k(M, M ∖ M; R) ≃ H_k(M; R)`, since the complement of `M` is empty. The
inverse is the map induced by the quotient `C(M; R) → C(M, M ∖ M; R)`. -/
def univEquiv (k : ℕ) :
    LH R M Set.univ k ≃ₗ[R] ((TopCat.singularChainComplex R).obj (TopCat.of M)).homology k :=
  (asIso (HomologicalComplex.homologyMap
    (cokernel.π (complIncl R (Set.univ : Set M))) k)).toLinearEquiv.symm

/-- The inverse of `univEquiv` is the map induced by `C(M; R) → C(M, M ∖ M; R)`. -/
theorem univEquiv_symm_apply (k : ℕ)
    (z : ((TopCat.singularChainComplex R).obj (TopCat.of M)).homology k) :
    (univEquiv R M k).symm z = (HomologicalComplex.homologyMap
      (cokernel.π (complIncl R (Set.univ : Set M))) k).hom z :=
  rfl

/-- For `z ∈ H_k(M; R)` and `x ∈ M`, `toPoint` applied to the class of `z` in the relative
homology `H_k(M, M ∖ {x})` is the image of `z` under the map `H_k(M) → H_k(M, M ∖ {x})`, the
map in the shape of fundamental classes. -/
theorem toPoint_univEquiv_symm (x : M) (k : ℕ)
    (z : ((TopCat.singularChainComplex R).obj (TopCat.of M)).homology k) :
    toPoint R (Set.mem_univ x) k ((univEquiv R M k).symm z) =
      (HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex R).map
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).map)) k).hom z := by
  have h : {x} ⊆ (Set.univ : Set M) := Set.singleton_subset_iff.2 (Set.mem_univ x)
  have e := congrArg (fun φ => HomologicalComplex.homologyMap φ k)
    (π_cokRestr (complIncl R Set.univ) (complIncl R {x}) (complChains R h) (complChains_comp R h))
  rw [HomologicalComplex.homologyMap_comp] at e
  rw [toPoint, restrict_eq, univEquiv_symm_apply]
  exact congrArg (fun φ => φ.hom z) e

end Top

section Chart

variable (R : Type u) [CommRing R] {M F : Type u} [TopologicalSpace M] [TopologicalSpace F]
  (e : OpenPartialHomeomorph M F)

/-- A chart `e`, restricted to its source, as a continuous map into `F`. -/
def chartMap : C(e.source, F) :=
  ⟨fun w => e w.1, e.continuousOn.comp_continuous continuous_subtype_val fun w => w.2⟩

variable {e}

/-- For `A ⊆ e.source`, the points of the source that `e` sends into `e '' A` are those of `A`. -/
theorem chartMap_preimage {A : Set M} (hA : A ⊆ e.source) :
    chartMap e ⁻¹' (e '' A) = Subtype.val ⁻¹' A := by
  refine Set.Subset.antisymm ?_ fun w hw => Set.mem_image_of_mem e hw
  rintro w ⟨a, ha, hw⟩
  show w.1 ∈ A
  exact (e.injOn (hA ha) w.2 hw) ▸ ha

/-- For `A ⊆ e.source`, `e '' A = B` and `closure B ⊆ e.target`, the chart induces a bijection
`H_k(e.source, e.source ∖ A; R) → H_k(F, F ∖ B; R)`: a homeomorphism onto the target followed by
excision in `F`. -/
theorem bijective_lhMap_chart {A : Set M} {B : Set F} (hA : A ⊆ e.source) (hB : e '' A = B)
    (hBc : closure B ⊆ e.target) (h : chartMap e ⁻¹' B ⊆ Subtype.val ⁻¹' A) (k : ℕ) :
    Function.Bijective (lhMap R (chartMap e) h k) := by
  subst hB
  have hφ : e.toHomeomorphSourceTarget '' (Subtype.val ⁻¹' A) = Subtype.val ⁻¹' (e '' A) := by
    rw [← chartMap_preimage hA]
    exact e.toHomeomorphSourceTarget.image_preimage (Subtype.val ⁻¹' (e '' A))
  have key : lhMap R (chartMap e) h k = (lhMap R (valMap e.target) (fun _ hx => hx) k).comp
      (homeoEquiv R e.toHomeomorphSourceTarget hφ k).toLinearMap :=
    LinearMap.ext fun a => (lhMap_lhMap R _ _ _ (fun _ => rfl) _ _ h k a).symm
  rw [key]
  exact (bijective_lhMap_val R e.open_target hBc rfl _ k).comp
    (homeoEquiv R e.toHomeomorphSourceTarget hφ k).bijective

/-- **Chart transport**: for `closure A ⊆ e.source`, `e '' A = B` and `closure B ⊆ e.target`,
`H_k(M, M ∖ A; R) ≃ H_k(F, F ∖ B; R)`: excision to `e.source`, then `bijective_lhMap_chart`. -/
def chartEquiv {A : Set M} {B : Set F} (hA : closure A ⊆ e.source) (hB : e '' A = B)
    (hBc : closure B ⊆ e.target) (k : ℕ) : LH R M A k ≃ₗ[R] LH R F B k :=
  (openEquiv R e.open_source hA k).symm.trans (LinearEquiv.ofBijective _
    (bijective_lhMap_chart R (subset_closure.trans hA) hB hBc
      (hB ▸ (chartMap_preimage (subset_closure.trans hA)).subset) k))

/-- `chartEquiv` commutes with restriction from `A` to `A' ⊆ A` (and from `B` to `B'`). -/
theorem chartEquiv_restrict {A A' : Set M} {B B' : Set F} (hA : closure A ⊆ e.source)
    (hB : e '' A = B) (hBc : closure B ⊆ e.target) (hA' : closure A' ⊆ e.source)
    (hB' : e '' A' = B') (hBc' : closure B' ⊆ e.target) (hAA : A' ⊆ A) (hBB : B' ⊆ B) (k : ℕ)
    (a : LH R M A k) : chartEquiv R hA' hB' hBc' k (restrict R hAA k a) =
      restrict R hBB k (chartEquiv R hA hB hBc k a) := by
  obtain ⟨c, rfl⟩ := (openEquiv R e.open_source hA k).surjective a
  rw [← openEquiv_restrict R e.open_source hA hA' hAA k c, chartEquiv, chartEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply]
  exact (restrict_lhMap R _ _ _ hBB _ k c).symm

end Chart

section Lemma327

variable {R : Type u} [CommRing R] {M F : Type u} [TopologicalSpace M] [TopologicalSpace F]
  [T2Space M] [T2Space F] {e : OpenPartialHomeomorph M F}

omit [T2Space F] in
/-- For `x ∈ e.source`, the closure of `{x}` lies in the source. -/
theorem closure_singleton_subset_source {x : M} (hx : x ∈ e.source) :
    closure {x} ⊆ e.source := by
  rw [closure_singleton]
  exact Set.singleton_subset_iff.2 hx

omit [T2Space M] in
/-- For `x ∈ e.source`, the closure of `{e x}` lies in the target. -/
theorem closure_singleton_subset_target {x : M} (hx : x ∈ e.source) :
    closure {e x} ⊆ e.target := by
  rw [closure_singleton]
  exact Set.singleton_subset_iff.2 (e.map_source hx)

omit [T2Space F] in
/-- A compact `K ⊆ e.source` has its closure in the source. -/
theorem closure_subset_source {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source) :
    closure K ⊆ e.source := by
  rw [hK.isClosed.closure_eq]
  exact hKs

omit [T2Space M] in
/-- For a compact `K ⊆ e.source`, the closure of `e '' K` lies in the target. -/
theorem closure_image_subset_target {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source) :
    closure (e '' K) ⊆ e.target := by
  rw [(hK.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed.closure_eq]
  exact Set.image_subset_iff.2 fun x hx => e.map_source (hKs hx)

variable (R)

/-- The chart transport `H_k(M, M ∖ x; R) ≃ H_k(F, F ∖ e x; R)` at a point `x ∈ e.source`. -/
abbrev pointEquiv {x : M} (hx : x ∈ e.source) (k : ℕ) : LH R M {x} k ≃ₗ[R] LH R F {e x} k :=
  chartEquiv R (closure_singleton_subset_source hx) Set.image_singleton
    (closure_singleton_subset_target hx) k

/-- The chart transport `H_k(M, M ∖ K; R) ≃ H_k(F, F ∖ e K; R)` for a compact `K ⊆ e.source`. -/
abbrev compactEquiv {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source) (k : ℕ) :
    LH R M K k ≃ₗ[R] LH R F (e '' K) k :=
  chartEquiv R (closure_subset_source hK hKs) rfl (closure_image_subset_target hK hKs) k

/-- `compactEquiv` and `pointEquiv` commute with the restrictions to `x ∈ K` and to `e x`. -/
theorem compactEquiv_restrict {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source) {x : M}
    (hx : x ∈ K) (k : ℕ) (a : LH R M K k) :
    pointEquiv R (hKs hx) k (restrict R (Set.singleton_subset_iff.2 hx) k a) =
      restrict R (Set.singleton_subset_iff.2 (Set.mem_image_of_mem e hx)) k
        (compactEquiv R hK hKs k a) :=
  chartEquiv_restrict R _ _ _ _ _ _ _ _ k a

open Classical in
/-- The family of local classes on `F` carried by a family `μ` on `M` through the chart `e`: at
`y ∈ e.target` the image of `μ (e.symm y)`, and zero off the target. -/
def chartSection (e : OpenPartialHomeomorph M F) (n : ℕ) (μ : ∀ x : M, LH R M {x} n) (y : F) :
    LH R F {y} n :=
  if hy : y ∈ e.target then
    chartEquiv R (closure_singleton_subset_source (e.map_target hy))
      (by rw [Set.image_singleton, e.right_inv hy])
      (by rw [closure_singleton]; exact Set.singleton_subset_iff.2 hy) n (μ (e.symm y))
  else 0

/-- At `e x` for `x ∈ e.source`, `chartSection` is the image of `μ x`. -/
theorem chartSection_apply {n : ℕ} (μ : ∀ x : M, LH R M {x} n) {x : M} (hx : x ∈ e.source) :
    chartSection R e n μ (e x) = pointEquiv R hx n (μ x) := by
  have key : ∀ x' (_ : x' = x) (h₁ : closure {x'} ⊆ e.source) (h₂ : e '' {x'} = {e x})
      (h₃ : closure {e x} ⊆ e.target),
      chartEquiv R h₁ h₂ h₃ n (μ x') = pointEquiv R hx n (μ x) := by
    rintro _ rfl _ _ _
    rfl
  rw [chartSection, dif_pos (e.map_source hx)]
  exact key _ (e.left_inv hx) _ _ _

variable {R}

/-- Through a chart, `H_i(F, F ∖ e K) = 0` for `i > n` gives `H_i(M, M ∖ K) = 0` for `i > n`
(`K ⊆ e.source` compact). -/
theorem vanishesAbove_of_chart {n : ℕ} {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (h : VanishesAbove R n (e '' K)) : VanishesAbove R n K :=
  fun i hi a => (compactEquiv R hK hKs i).injective
    ((h i hi (compactEquiv R hK hKs i a)).trans (map_zero _).symm)

/-- Through a chart, detection at points of classes over `e '' K` gives detection at points of
classes over `K` (`K ⊆ e.source` compact). -/
theorem detectedByPoints_of_chart {n : ℕ} {K : Set M} (hK : IsCompact K) (hKs : K ⊆ e.source)
    (h : DetectedByPoints R n (e '' K)) : DetectedByPoints R n K := by
  intro a ha
  refine (compactEquiv R hK hKs n).injective ((h _ ?_).trans (map_zero _).symm)
  rintro _ ⟨x, hx, rfl⟩
  rw [← compactEquiv_restrict R hK hKs hx, ha x hx, map_zero]

end Lemma327

end LocalHomologyTransport
