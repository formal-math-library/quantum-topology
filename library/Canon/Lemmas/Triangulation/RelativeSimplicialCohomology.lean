/-
The integral cohomology of the faces outside a subcomplex is the relative singular cohomology.
-/
import Canon.Gauge.ReidemeisterTorsion
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Lattice
import Canon.Lemmas.RelativeCohomology.OutsideChains
import Canon.Lemmas.Triangulation.SimplexRange
import Canon.Lemmas.Triangulation.SimplicialSingularIso
import Canon.Lemmas.Triangulation.Subcomplex

/-!
# Cochains on the faces outside a subcomplex

Let `F` be a set of faces of a triangulation of a Hausdorff space `X` which contains every face
with a face in it, and let `S` be the union of the remaining simplices.  Restricting cochains to
the simplices of `F` induces an isomorphism from the relative singular cohomology `H^q(X, S; ℤ)`
to the cohomology of the cochains on `F` (`TriangulationB.exists_faceClass`).

## Main definitions

* `TriangulationB.faceSimplex`: a face in `F` as a simplex.
* `TriangulationB.restrictFaces`: the restriction of cochains to the faces in `F`.
* `TriangulationB.faceBoundary`: the boundary of the chains on the faces in `F`.
* `TriangulationB.outsideUnion`: the union of the simplices which are not in `F`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
open Gauge.IsReidemeisterTorsion (Face constCoboundary coboundaryInt)

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)

/-- The union of the simplices which are not in `F`. -/
abbrev outsideUnion (F : Finset (Finset (Fin T.numVertices))) : Set X :=
  ⋃ s ∈ T.faces \ (F : Set (Finset (Fin T.numVertices))), T.simplex s

/-- A face in `F` as a simplex of the triangulation. -/
def faceSimplex (q : ℕ) (s : Face F q) : T.Simplex q :=
  ⟨s.1, hF s.2.1, s.2.2⟩

/-- Distinct faces are distinct simplices. -/
theorem faceSimplex_injective (q : ℕ) : Function.Injective (T.faceSimplex hF q) :=
  fun s t h => Subtype.ext (show s.1 = t.1 from congrArg (fun u : T.Simplex q => u.1) h)

/-- The restriction of singular cochains to the faces in `F`. -/
def restrictFaces (A : Type*) [AddCommGroup A] (q : ℕ) :
    singularCochain X A q →ₗ[ℤ] (Face F q × Fin 1 → A) :=
  LinearMap.funLeft ℤ A fun a => (T.faceSimplex hF q a.1).toSSet

section Coboundary

variable {A : Type*} [CommRing A]

/-- A cochain on the faces in `F`, zero on the other simplices. -/
def extendFaces {q : ℕ} (z : Face F q × Fin 1 → A) (t : T.Simplex q) : A :=
  if h : t.1 ∈ F then z (⟨t.1, h, t.2.2⟩, 0) else 0

omit hF in
/-- As many vertices of a simplex precede its `i`-th vertex as `i`. -/
theorem card_filter_lt_vertex {d : ℕ} (s : T.Simplex d) (i : Fin (d + 1)) :
    (s.1.filter (· < s.vertex i)).card = i := by
  classical
  conv_lhs => arg 1; arg 2; rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2]
  rw [Finset.filter_map, Finset.card_map, ← Fin.card_Iio i]
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  rw [Finset.mem_filter, Finset.mem_Iio]
  exact ⟨fun h => s.vertex.lt_iff_lt.1 h.2, fun h => ⟨Finset.mem_univ j, s.vertex.lt_iff_lt.2 h⟩⟩

/-- The coboundary on the faces in `F` is the alternating sum over the faces. -/
theorem mulVec_constCoboundary_apply {q : ℕ} (z : Face F q × Fin 1 → A)
    (a : Face F (q + 1) × Fin 1) :
    (constCoboundary F A (q + 1) q).mulVec z a =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
        T.extendFaces z ((T.faceSimplex hF (q + 1) a.1).face i) := by
  classical
  set t := T.faceSimplex hF (q + 1) a.1
  simp only [Matrix.mulVec, dotProduct, constCoboundary, Gauge.IsReidemeisterTorsion.coboundary,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => rw [show a.1.1 = t.1 from rfl, ← Finset.map_orderEmbOfFin_univ t.1 t.2.2,
    Finset.sum_map, Finset.map_orderEmbOfFin_univ t.1 t.2.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := T.card_filter_lt_vertex t i
  simp only [Simplex.vertex] at hc
  simp only [RelEmbedding.coe_toEmbedding, Matrix.one_apply]
  rw [extendFaces, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  split_ifs with h
  · rw [Finset.sum_eq_single ((⟨(t.face i).1, h, (t.face i).2.2⟩, 0) : Face F q × Fin 1)]
    · simp [Simplex.face, Simplex.vertex, Subsingleton.elim a.2 0]
      congr 2
    · intro b _ hb
      rw [if_neg, zero_mul]
      exact fun e => hb (Prod.ext (Subtype.ext e) (Subsingleton.elim _ _))
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg, zero_mul]
    exact fun e => h (show t.1.erase _ ∈ F from e ▸ b.1.2.1)

/-- A cochain vanishing on the simplices outside `F` is on every simplex the extension of its
restriction. -/
theorem extendFaces_restrictFaces {q : ℕ} {φ : singularCochain X A q}
    (hφ : ∀ t : T.Simplex q, t.1 ∉ F → φ t.toSSet = 0) (t : T.Simplex q) :
    T.extendFaces (T.restrictFaces hF A q φ) t = φ t.toSSet := by
  rw [extendFaces]
  split_ifs with h
  · rfl
  · exact (hφ t h).symm

omit hF in
/-- A relative cochain vanishes on the simplices outside `F`. -/
theorem apply_toSSet_eq_zero_of_mem_relativeCochains {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {q : ℕ} {φ : singularCochain X M q}
    (hφ : φ ∈ relativeCochains R X M (T.outsideUnion F) q) (t : T.Simplex q) (ht : t.1 ∉ F) :
    φ t.toSSet = 0 :=
  mem_relativeCochains_iff_forall.1 hφ _ fun x =>
    Set.mem_biUnion (show t.1 ∈ T.faces \ (F : Set _) from ⟨t.2.1, ht⟩)
      ((Simplex.range_toSingular_eq_simplex t).le ⟨x, rfl⟩)

/-- **Restriction to the faces commutes with the coboundary of relative cochains.** -/
theorem mulVec_constCoboundary_restrictFaces {R : Type*} [CommRing R] [Module R A] {q : ℕ}
    {φ : singularCochain X A q} (hφ : φ ∈ relativeCochains R X A (T.outsideUnion F) q) :
    (constCoboundary F A (q + 1) q).mulVec (T.restrictFaces hF A q φ) =
      T.restrictFaces hF A (q + 1) (singularCoboundary R X A q φ) := by
  funext a
  rw [T.mulVec_constCoboundary_apply hF]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.extendFaces_restrictFaces hF (T.apply_toSSet_eq_zero_of_mem_relativeCochains hφ),
    Simplex.toSSet_δ]

end Coboundary

/-- The projection of simplicial chains to the faces in `F`. -/
def toFaces (q : ℕ) : (T.Simplex q →₀ ℤ) →ₗ[ℤ] (Face F q →₀ ℤ) :=
  Finsupp.lcomapDomain (T.faceSimplex hF q) (T.faceSimplex_injective hF q)

/-- The boundary of the chains on the faces in `F`. -/
def faceBoundary (q : ℕ) : (Face F (q + 1) →₀ ℤ) →ₗ[ℤ] (Face F q →₀ ℤ) :=
  T.toFaces hF q ∘ₗ T.simplicialBoundary q ∘ₗ Finsupp.lmapDomain ℤ ℤ (T.faceSimplex hF (q + 1))

/-- A chain on the faces in `F` as a chain of singular simplices outside the other simplices. -/
def faceToOutside (q : ℕ) : (Face F q →₀ ℤ) →ₗ[ℤ] (OutsideSimplex (T.outsideUnion F) q →₀ ℤ) :=
  toOutside (T.outsideUnion F) q ∘ₗ T.toSingularChain q ∘ₗ
    Finsupp.lmapDomain ℤ ℤ (T.faceSimplex hF q)

/-- The projection to the faces is onto. -/
theorem toFaces_surjective (q : ℕ) : Function.Surjective (T.toFaces hF q) :=
  (Finsupp.leftInverse_lcomapDomain_mapDomain _ (T.faceSimplex_injective hF q)).surjective

omit hF in
/-- The push-forward of chains of a subspace commutes with the boundary. -/
theorem mapDomain_restrict_singularBoundarySucc (S : Set X) (q : ℕ)
    (c : singularChain S (q + 1)) :
    Finsupp.mapDomain
        ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app (op ⦋q⦌))
        (singularBoundarySucc S q c) =
      singularBoundarySucc X q (Finsupp.mapDomain
        ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict S))).app
          (op ⦋q + 1⦌)) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.mapDomain_add, hx, hy]
  | single σ a =>
    simp only [singularBoundarySucc, Finsupp.mapDomain_single]
    erw [singularChainBoundary_single_succ, singularChainBoundary_single_succ]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    rfl

/-- **The chains on the faces in `F` have the relative singular homology.** -/
theorem isHomologyIso_faceToOutside [T2Space X]
    (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F) :
    LinearMap.IsHomologyIso (T.faceBoundary hF) (outsideBoundary (T.outsideUnion F))
      (T.faceToOutside hF) := by
  classical
  obtain ⟨S, i, hi, hrange, hsing⟩ := T.exists_subTriangulation
    (L := T.faces \ (F : Set (Finset (Fin T.numVertices)))) Set.sdiff_subset
    fun s hs t hts ht => ⟨T.down_closed s hs.1 t hts ht, fun h => hs.2 (hup t h s hs.1 hts)⟩
  let incl : ∀ q, singularChain ↥(T.outsideUnion F) q →ₗ[ℤ] singularChain X q := fun q =>
    Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map
      (TopCat.ofHom ((ContinuousMap.id X).restrict (T.outsideUnion F)))).app (op ⦋q⦌))
  have hincl : ∀ q, Function.Injective (incl q) :=
    fun q => mapDomain_map_injective _ Subtype.val_injective q
  have hfi : ∀ q x, incl q (S.toSingularChain q x) =
      T.toSingularChain q (Finsupp.lmapDomain ℤ ℤ (i q) x) := fun q x => by
    simp only [incl, toSingularChain, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    refine congrArg (Finsupp.mapDomain · x) (funext fun s => ?_)
    apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌)).injective
    simp only [Function.comp_apply, Simplex.toSSet, Equiv.apply_symm_apply]
    exact hsing q s
  have hdi : ∀ q x, Finsupp.lmapDomain ℤ ℤ (i q) (S.simplicialBoundary q x) =
      T.simplicialBoundary q (Finsupp.lmapDomain ℤ ℤ (i (q + 1)) x) := fun q x => by
    apply T.toSingularChain_injective q
    rw [← hfi, S.toSingularChain_simplicialBoundary, T.toSingularChain_simplicialBoundary, ← hfi]
    exact mapDomain_restrict_singularBoundarySucc _ q _
  have hmem : ∀ q (t : T.Simplex q), t.1 ∉ F ↔ ∃ s, i q s = t := fun q t => by
    rw [← hrange q t]
    exact ⟨fun h => ⟨t.2.1, h⟩, And.right⟩
  have hker : ∀ q, LinearMap.range (Finsupp.lmapDomain ℤ ℤ (i q)) =
      LinearMap.ker (T.toFaces hF q) := fun q => by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      refine LinearMap.mem_ker.2 (Finsupp.ext fun s => ?_)
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨s', h⟩ =>
        ((hmem q _).2 ⟨s', h⟩) s.2.1
    · refine ⟨Finsupp.comapDomain (i q) x (hi q).injOn, Finsupp.mapDomain_comapDomain _ (hi q) x ?_⟩
      intro t ht
      refine (hmem q t).1 fun htF => Finsupp.mem_support_iff.1 ht ?_
      exact DFunLike.congr_fun (LinearMap.mem_ker.1 hx) (⟨t.1, htF, t.2.2⟩ : Face F q)
  have hsect : ∀ q x, x - Finsupp.lmapDomain ℤ ℤ (T.faceSimplex hF q) (T.toFaces hF q x) ∈
      LinearMap.range (Finsupp.lmapDomain ℤ ℤ (i q)) := fun q x => by
    rw [hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (Finsupp.leftInverse_lcomapDomain_mapDomain _ (T.faceSimplex_injective hF q) _).symm
  have hjr : ∀ q, LinearMap.range (incl q) = LinearMap.ker (toOutside (T.outsideUnion F) q) :=
    fun q => (ker_toOutside _ q).symm
  refine LinearMap.IsHomologyIso.quotient T.isHomologyIso_toSingularChain
    S.isHomologyIso_toSingularChain (fun q => Finsupp.mapDomain_injective (hi q)) hincl
    (T.toFaces_surjective hF) (toOutside_surjective _) hker hjr hdi
    (mapDomain_restrict_singularBoundarySucc _) (fun q x => ?_)
    (fun q c => toOutside_singularChainBoundary _ q c) hfi (fun q x => ?_)
  · obtain ⟨y, hy⟩ := hsect (q + 1) x
    have h : T.toFaces hF q (T.simplicialBoundary q
        (Finsupp.lmapDomain ℤ ℤ (i (q + 1)) y)) = 0 := by
      rw [← hdi, ← LinearMap.mem_ker, ← hker]
      exact LinearMap.mem_range_self _ _
    rw [hy, map_sub, map_sub, sub_eq_zero] at h
    exact h
  · obtain ⟨y, hy⟩ := hsect q x
    have h : toOutside (T.outsideUnion F) q
        (T.toSingularChain q (Finsupp.lmapDomain ℤ ℤ (i q) y)) = 0 := by
      rw [← hfi, ← LinearMap.mem_ker, ← hjr]
      exact LinearMap.mem_range_self _ _
    rw [hy, map_sub, map_sub, sub_eq_zero] at h
    exact h

/-- The value of an integral cochain on the chains on the faces. -/
theorem linearCombination_faceBoundary {q : ℕ} (z : Face F q × Fin 1 → ℤ)
    (x : Face F (q + 1) →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun s => z (s, 0)) (T.faceBoundary hF q x) =
      Finsupp.linearCombination ℤ (fun s => coboundaryInt F q z (s, 0)) x := by
  classical
  have key : ∀ t : T.Simplex q, Finsupp.linearCombination ℤ (fun s => z (s, 0))
      (T.toFaces hF q (Finsupp.single t 1)) = T.extendFaces z t := fun t => by
    rw [toFaces, Finsupp.lcomapDomain_apply, extendFaces]
    split_ifs with h
    · have e : Finsupp.single t (1 : ℤ) =
          Finsupp.single (T.faceSimplex hF q ⟨t.1, h, t.2.2⟩) 1 := rfl
      simp only [e]
      erw [Finsupp.comapDomain_single]
      exact (Finsupp.linearCombination_single (R := ℤ) (v := fun s : Face F q => z (s, 0)) 1 _).trans
        (one_smul ℤ _)
    · rw [show Finsupp.comapDomain (T.faceSimplex hF q) (Finsupp.single t (1 : ℤ))
        (T.faceSimplex_injective hF q).injOn = 0 from Finsupp.ext fun s =>
          Finsupp.single_eq_of_ne fun e => h (show t.1 ∈ F from e ▸ s.2.1), map_zero]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, Finsupp.linearCombination_single,
      one_smul]
    congr 1
    rw [coboundaryInt, Matrix.mulVecLin_apply, T.mulVec_constCoboundary_apply hF, faceBoundary,
      LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, simplicialBoundary, Finsupp.linearCombination_single, one_smul,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, key]

/-- The coboundary on the faces of an up-closed set squares to zero. -/
theorem coboundaryInt_coboundaryInt [T2Space X] (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)
    (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces) (q : ℕ)
    (z : Face F q × Fin 1 → ℤ) : coboundaryInt F (q + 1) (coboundaryInt F q z) = 0 := by
  funext a
  have h := (T.linearCombination_faceBoundary hF (coboundaryInt F q z)
    (Finsupp.single a.1 1)).symm
  rw [← T.linearCombination_faceBoundary hF z, (T.isHomologyIso_faceToOutside hF hup).dP_dP,
    map_zero, Finsupp.linearCombination_single, one_smul] at h
  rwa [show a = (a.1, 0) from Prod.ext rfl (Subsingleton.elim _ _), Pi.zero_apply]

/-- The matrices of the coboundary on the faces of an up-closed set square to zero. -/
theorem constCoboundary_mul_constCoboundary [T2Space X]
    (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)
    (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces) (q : ℕ) :
    constCoboundary F ℤ (q + 2) (q + 1) * constCoboundary F ℤ (q + 1) q = 0 := by
  classical
  refine Matrix.ext_of_mulVec_single fun a => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  exact T.coboundaryInt_coboundaryInt hup hF q _

/-- The value of a restricted cochain on a chain on the faces. -/
theorem linearCombination_restrictFaces {q : ℕ} (φ : singularCochain X ℤ q)
    (x : Face F q →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun s => T.restrictFaces hF ℤ q φ (s, 0)) x =
      Finsupp.linearCombination ℤ φ (T.toSingularChain q
        (Finsupp.lmapDomain ℤ ℤ (T.faceSimplex hF q) x)) := by
  simp only [toSingularChain, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

omit hF in
/-- A relative cochain is a functional on the outside simplices. -/
theorem linearCombination_toOutside {S : Set X} {q : ℕ} {φ : singularCochain X ℤ q}
    (hφ : φ ∈ relativeCochains ℤ X ℤ S q) (c : singularChain X q) :
    Finsupp.linearCombination ℤ (fun σ : OutsideSimplex S q => φ σ) (toOutside S q c) =
      Finsupp.linearCombination ℤ φ c := by
  classical
  have h : toOutside S q (c - Finsupp.mapDomain Subtype.val (toOutside S q c)) = 0 := by
    rw [map_sub, toOutside, Finsupp.leftInverse_lcomapDomain_mapDomain _ Subtype.val_injective,
      sub_self]
  have h' := linearCombination_eq_zero_of_mem_relativeCochains hφ ((toOutside_eq_zero_iff S).1 h)
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at h'
  exact h'.symm

omit hF in
/-- A functional on the outside simplices is a relative cochain, whose coboundary is its
composite with the boundary. -/
theorem cochainOfLinearMap_toOutside {S : Set X} {q : ℕ}
    (ψ : (OutsideSimplex S q →₀ ℤ) →ₗ[ℤ] ℤ) :
    cochainOfLinearMap (ψ ∘ₗ toOutside S q) ∈ relativeCochains ℤ X ℤ S q ∧
      singularCoboundary ℤ X ℤ q (cochainOfLinearMap (ψ ∘ₗ toOutside S q)) =
        cochainOfLinearMap ((ψ ∘ₗ outsideBoundary S q) ∘ₗ toOutside S (q + 1)) := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun τ => ?_⟩
  · rw [cochainOfLinearMap, LinearMap.comp_apply,
      (toOutside_eq_zero_iff S).2 (single_mem_singularChainsIn_of_forall_mem σ hσ 1), map_zero]
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    exact congrArg ψ (toOutside_singularChainBoundary S q _)

/-- The restriction of a functional on the outside simplices. -/
theorem restrictFaces_cochainOfLinearMap {q : ℕ}
    (ψ : (OutsideSimplex (T.outsideUnion F) q →₀ ℤ) →ₗ[ℤ] ℤ) (a : Face F q × Fin 1) :
    T.restrictFaces hF ℤ q (cochainOfLinearMap (ψ ∘ₗ toOutside (T.outsideUnion F) q)) a =
      ψ (T.faceToOutside hF q (Finsupp.single a.1 1)) := by
  simp only [faceToOutside, toSingularChain, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rfl

variable [T2Space X] (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)

include hup in
/-- **Every cocycle on the faces is, up to a coboundary, the restriction of a relative cocycle.** -/
theorem exists_restrictFaces_sub_mem {q : ℕ} {z : Face F q × Fin 1 → ℤ}
    (hz : coboundaryInt F q z = 0) :
    ∃ φ ∈ relativeCocycles ℤ X ℤ (T.outsideUnion F) q,
      z - T.restrictFaces hF ℤ q φ ∈ Module.coboundariesInt (coboundaryInt F) q := by
  classical
  have h := T.isHomologyIso_faceToOutside hF hup
  have hP : Finsupp.linearCombination ℤ (fun s => z (s, 0)) ∘ₗ T.faceBoundary hF q = 0 :=
    LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, T.linearCombination_faceBoundary hF, hz]
      simp [Finsupp.linearCombination_apply]
  have key : ∀ ψ : (OutsideSimplex (T.outsideUnion F) q →₀ ℤ) →ₗ[ℤ] ℤ,
      ψ ∘ₗ outsideBoundary (T.outsideUnion F) q = 0 →
        cochainOfLinearMap (ψ ∘ₗ toOutside (T.outsideUnion F) q) ∈
          relativeCocycles ℤ X ℤ (T.outsideUnion F) q := fun ψ hψ => by
    refine ⟨(cochainOfLinearMap_toOutside ψ).1, LinearMap.mem_ker.2 ?_⟩
    rw [(cochainOfLinearMap_toOutside ψ).2, hψ]
    rfl
  have hsingle : ∀ (n : ℕ) (w : Face F n × Fin 1 → ℤ) (b : Face F n × Fin 1),
      w b = Finsupp.linearCombination ℤ (fun s => w (s, 0)) (Finsupp.single b.1 1) := fun n w b => by
    rw [Finsupp.linearCombination_single, one_smul]
    exact congrArg w (Prod.ext rfl (Subsingleton.elim _ _))
  cases q with
  | zero =>
    obtain ⟨ψ, hψ, e⟩ := h.exists_cocycle_zero _ hP
    refine ⟨_, key ψ hψ, (Submodule.mem_bot ℤ).2 (funext fun b => ?_)⟩
    rw [Pi.sub_apply, T.restrictFaces_cochainOfLinearMap hF, hsingle 0 z b, e]
    exact sub_self _
  | succ q =>
    obtain ⟨ψ, θ, hψ, e⟩ := h.exists_cocycle _ hP
    refine ⟨_, key ψ hψ, fun b => θ (Finsupp.single b.1 1), funext fun b => ?_⟩
    rw [Pi.sub_apply, T.restrictFaces_cochainOfLinearMap hF, hsingle (q + 1) z b, e,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, add_sub_cancel_left,
      hsingle (q + 1) (coboundaryInt F q _) b, ← T.linearCombination_faceBoundary hF]
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_) _
    simp

include hup in
/-- **A relative cocycle which restricts to a coboundary is a relative coboundary.** -/
theorem mem_relativeCoboundaries_of_restrictFaces_mem {q : ℕ} {φ : singularCochain X ℤ q}
    (hφ : φ ∈ relativeCocycles ℤ X ℤ (T.outsideUnion F) q)
    (hb : T.restrictFaces hF ℤ q φ ∈ Module.coboundariesInt (coboundaryInt F) q) :
    φ ∈ relativeCoboundaries ℤ X ℤ (T.outsideUnion F) q := by
  classical
  have h := T.isHomologyIso_faceToOutside hF hup
  let ψ : (OutsideSimplex (T.outsideUnion F) q →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun σ => φ σ
  have hψ : ∀ c, ψ (toOutside _ q c) = Finsupp.linearCombination ℤ φ c :=
    linearCombination_toOutside hφ.1
  have hψd : ψ ∘ₗ outsideBoundary (T.outsideUnion F) q = 0 := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, outsideBoundary, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (hψ _).trans ((linearCombination_singularCoboundary_eq (R := ℤ) q φ _).symm.trans (by
      rw [LinearMap.mem_ker.1 hφ.2]; simp))
  have hψf : ∀ x, ψ (T.faceToOutside hF q x) =
      Finsupp.linearCombination ℤ (fun s => T.restrictFaces hF ℤ q φ (s, 0)) x := fun x =>
    (hψ _).trans (T.linearCombination_restrictFaces hF φ x).symm
  have hsingle : ∀ σ, ψ (toOutside _ q (Finsupp.single σ 1)) = φ σ := fun σ => by
    rw [hψ, Finsupp.linearCombination_single, one_smul]
  cases q with
  | zero =>
    have h0 : ψ = 0 := h.eq_zero_of_comp_eq_zero hψd (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, hψf, (Submodule.mem_bot ℤ).1 hb]
      simp [Finsupp.linearCombination_apply])
    refine (Submodule.mem_bot ℤ).2 (funext fun σ => ?_)
    rw [← hsingle σ, h0]
    rfl
  | succ q =>
    obtain ⟨w, hw⟩ := hb
    obtain ⟨η, hη⟩ := h.exists_coboundary hψd
      (θ := Finsupp.linearCombination ℤ fun s => w (s, 0)) (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hψf,
          T.linearCombination_faceBoundary hF, hw])
    refine ⟨_, (cochainOfLinearMap_toOutside η).1, funext fun σ => ?_⟩
    rw [(cochainOfLinearMap_toOutside η).2, ← hη]
    exact hsingle σ

/-- The restriction of relative cocycles to cocycles on the faces. -/
def restrictCocycle (q : ℕ) :
    relativeCocycles ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ] LinearMap.ker (coboundaryInt F q) :=
  ((T.restrictFaces hF ℤ q).comp (Submodule.subtype _)).codRestrict _ fun φ => by
    rw [LinearMap.mem_ker, coboundaryInt, Matrix.mulVecLin_apply, LinearMap.comp_apply]
    exact (T.mulVec_constCoboundary_restrictFaces hF φ.2.1).trans
      ((congrArg _ (LinearMap.mem_ker.1 φ.2.2)).trans (map_zero _))

include hup in
/-- **The cohomology of the faces outside a subcomplex is the relative singular cohomology**: the
classes of the cocycles on the faces, compatibly with the restriction of singular cocycles. -/
theorem exists_faceClass :
    ∃ π : ∀ q, LinearMap.ker (coboundaryInt F q) →ₗ[ℤ]
        relativeCohomology ℤ X ℤ (T.outsideUnion F) q,
      (∀ q, Function.Surjective (π q)) ∧
      (∀ q, LinearMap.ker (π q) = (Module.coboundariesInt (coboundaryInt F) q).comap
        (LinearMap.ker (coboundaryInt F q)).subtype) ∧
      ∀ q φ, π q (T.restrictCocycle hF q φ) = Submodule.Quotient.mk φ := by
  classical
  let B := fun q => (Module.coboundariesInt (coboundaryInt F) q).comap
    (LinearMap.ker (coboundaryInt F q)).subtype
  have hker : ∀ q, LinearMap.ker ((B q).mkQ ∘ₗ T.restrictCocycle hF q) =
      (relativeCoboundaries ℤ X ℤ (T.outsideUnion F) q).submoduleOf
        (relativeCocycles ℤ X ℤ (T.outsideUnion F) q) := fun q => by
    ext φ
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hb => T.mem_relativeCoboundaries_of_restrictFaces_mem hF hup φ.2 hb, fun hφ => ?_⟩
    change T.restrictFaces hF ℤ q φ.1 ∈ Module.coboundariesInt (coboundaryInt F) q
    cases q with
    | zero =>
      rw [(Submodule.mem_bot ℤ).1 (show φ.1 ∈ (⊥ : Submodule ℤ _) from hφ), map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨η, hη, e⟩ := (show φ.1 ∈ Submodule.map _ _ from hφ)
      exact ⟨T.restrictFaces hF ℤ q η,
        (T.mulVec_constCoboundary_restrictFaces hF hη).trans (congrArg _ e)⟩
  have hsurj : ∀ q, Function.Surjective ((B q).mkQ ∘ₗ T.restrictCocycle hF q) := fun q y => by
    obtain ⟨z, rfl⟩ := (B q).mkQ_surjective y
    obtain ⟨φ, hφ, hsub⟩ := T.exists_restrictFaces_sub_mem hF hup (LinearMap.mem_ker.1 z.2)
    exact ⟨⟨φ, hφ⟩, ((Submodule.Quotient.eq (B q)).2
      (show z - T.restrictCocycle hF q ⟨φ, hφ⟩ ∈ B q from hsub)).symm⟩
  let e := fun q => (Submodule.quotEquivOfEq _ _ (hker q)).symm.trans
    (LinearMap.quotKerEquivOfSurjective _ (hsurj q))
  refine ⟨fun q => (e q).symm.toLinearMap ∘ₗ (B q).mkQ,
    fun q => (e q).symm.surjective.comp (B q).mkQ_surjective, fun q => ?_, fun q φ => ?_⟩
  · rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  · exact (e q).symm_apply_eq.2 rfl

end TriangulationB
