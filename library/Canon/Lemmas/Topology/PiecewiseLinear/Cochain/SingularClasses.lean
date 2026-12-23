/-
The cohomology of a pair of finite complexes is the singular cohomology of their polyhedra.
-/
import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.ListedCochains

/-!
# Alternating cochains and singular cohomology

The cohomology of a pair of finite complexes, computed by alternating cochains, is the singular
cohomology of their polyhedra.  The isomorphism restricts a singular cocycle to the affine
simplices, each with the order that a numbering of the vertices gives to it.

## Main results

* `SimplicialCochain.exists_cohomology_equiv`: for a triangulation by the complexes.
* `SimplicialCochain.exists_relativeCohomology_equiv`: for the polyhedra.
-/

open Geometry SimplicialComplex Equiv AlgebraicTopology
open Gauge.IsReidemeisterTorsion (Face)

noncomputable section

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K L : SimplicialComplex ℝ E}
  {X : Type} [TopologicalSpace X] {T : TriangulationB X} {Φ : Fin T.numVertices ↪ E} {n : ℕ}
  (hΦ : ∀ s, s ∈ T.faces ↔ s.map Φ ∈ K.faces) (hV : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range Φ)
  {F : Finset (Finset (Fin T.numVertices))}
  (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)
  (hL : ∀ s ∈ T.faces, s ∈ F ↔ s.map Φ ∉ L.faces) (hLK : L.faces ⊆ K.faces)

include hΦ hV hL hLK in
/-- A function on the simplices that vanishes on those of the smaller complex is a cochain of the
pair. -/
theorem listed_mem_cochains {f : T.Simplex n → ℝ} (hf : ∀ s, s.1 ∉ F → f s = 0) :
    listed Φ n f ∈ cochains K L n := by
  refine ⟨isAlternating_listed Φ f, fun v hv => listed_of_not hΦ f hv, fun v hv => ?_⟩
  obtain ⟨s, π, rfl⟩ := exists_comp_vertex_eq hΦ hV ⟨hv.1, hLK hv.2⟩
  rw [isAlternating_listed, listed_vertex, hf s fun h => ?_, mul_zero]
  have h' := ((isOrderedFace_comp_perm _ π).1 hv).2
  rw [image_vertex] at h'
  exact (hL _ s.2.1).1 h h'

include hΦ hV hL hLK in
/-- Restriction takes relative cochains to cochains of the pair of complexes. -/
theorem ofSingular_mem_cochains {φ : singularCochain X ℝ n}
    (hφ : φ ∈ relativeCochains ℝ X ℝ (T.outsideUnion F) n) : ofSingular Φ n φ ∈ cochains K L n :=
  listed_mem_cochains hΦ hV hL hLK (T.apply_toSSet_eq_zero_of_mem_relativeCochains hφ)

include hΦ hV hL hLK in
/-- Restriction takes relative coboundaries to coboundaries. -/
theorem ofSingular_mem_coboundaries {φ : singularCochain X ℝ (n + 1)}
    (hφ : φ ∈ relativeCoboundaries ℝ X ℝ (T.outsideUnion F) (n + 1)) :
    ofSingular Φ (n + 1) φ ∈ coboundaries K L n := by
  obtain ⟨η, hη, rfl⟩ := hφ
  have hb := ofSingular_mem_cochains hΦ hV hL hLK hη
  exact ⟨_, hb, fun v hv => ext_vertex hΦ hV (isAlternating_ofSingular _) hb.1.coboundary
    (fun s => (ofSingular_vertex _ s).trans (coboundary_ofSingular η s).symm) hv⟩

include hΦ hV hL hLK in
/-- Restriction takes relative cocycles to cocycles of the pair of complexes. -/
theorem ofSingular_mem_cocycles {φ : singularCochain X ℝ n}
    (hφ : φ ∈ relativeCocycles ℝ X ℝ (T.outsideUnion F) n) : ofSingular Φ n φ ∈ cocycles K L n := by
  refine ⟨ofSingular_mem_cochains hΦ hV hL hLK hφ.1, fun u hu => ?_⟩
  obtain ⟨s, π, rfl⟩ := exists_comp_vertex_eq hΦ hV hu
  rw [(isAlternating_ofSingular φ).coboundary]
  refine mul_eq_zero_of_right _ ((coboundary_ofSingular φ s).trans ?_)
  rw [LinearMap.mem_ker.1 hφ.2, Pi.zero_apply]

omit [DecidableEq E] in
include hF hL in
/-- A simplex with a face outside the smaller complex lies outside it. -/
theorem mem_of_subset : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F := fun s hs t ht h =>
  (hL t ht).2 fun htL => (hL s (hF hs)).1 hs (L.down_closed htL (Finset.map_subset_map.2 h)
    ((T.nonempty_of_mem s (hF hs)).map))

variable [T2Space X]

include hΦ hV hF hL hLK in
/-- **Every cocycle of the pair of complexes is, up to a coboundary, the restriction of a relative
singular cocycle.** -/
theorem exists_sub_ofSingular_mem {χ : (Fin (n + 2) → E) → ℝ} (hχ : χ ∈ cocycles K L (n + 1)) :
    ∃ φ ∈ relativeCocycles ℝ X ℝ (T.outsideUnion F) (n + 1),
      χ - ofSingular Φ (n + 1) φ ∈ coboundaries K L n := by
  classical
  have h := T.isHomologyIso_faceToOutside hF (mem_of_subset hF hL)
  have hP : faceValue Φ hF (n + 1) χ ∘ₗ T.faceBoundary hF (n + 1) = 0 := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, faceValue_faceBoundary hF hL hχ.1.2.2]
    simp [faceValue, Finsupp.linearCombination_apply, hχ.2 _ (isOrderedFace_vertex hΦ _)]
  obtain ⟨ψ, θ, hψ, e⟩ := h.exists_cocycle _ hP
  let φ : singularCochain X ℝ (n + 1) :=
    cochainOfLinearMap (ψ ∘ₗ toOutside (T.outsideUnion F) (n + 1))
  have hφ : φ ∈ relativeCochains ℝ X ℝ (T.outsideUnion F) (n + 1) :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => (congrArg ψ ((toOutside_eq_zero_iff _).2
      (single_mem_singularChainsIn_of_forall_mem σ hσ 1))).trans (map_zero ψ)
  let f (s : T.Simplex n) : ℝ := if h : s.1 ∈ F then θ (Finsupp.single ⟨s.1, h, s.2.2⟩ 1) else 0
  have hb := listed_mem_cochains hΦ hV hL hLK (f := f) fun s hs => dif_neg hs
  have hθ : faceValue Φ hF n (listed Φ n f) = θ := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    refine (faceValue_single hF _ s).trans ((listed_vertex Φ f _).trans (dif_pos s.2.1))
  refine ⟨φ, ⟨hφ, LinearMap.mem_ker.2 (funext fun τ => ?_)⟩, listed Φ n f, hb, fun v hv =>
    ext_vertex hΦ hV ?_ hb.1.coboundary (fun s => ?_) hv⟩
  · rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply,
      toOutside_singularChainBoundary]
    exact LinearMap.congr_fun hψ _
  · exact fun v π => by
      rw [Pi.sub_apply, Pi.sub_apply, hχ.1.1, isAlternating_ofSingular, mul_sub]
  · rw [Pi.sub_apply, ofSingular_vertex]
    by_cases hs : s.1 ∈ F
    · obtain ⟨s, rfl⟩ : ∃ t, T.faceSimplex hF (n + 1) t = s := ⟨⟨s.1, hs, s.2.2⟩, rfl⟩
      have h1 := LinearMap.congr_fun e (Finsupp.single s 1)
      have h2 := faceValue_faceBoundary hF hL hb.2.2 (Finsupp.single s 1)
      rw [faceValue_single, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        faceToOutside_single] at h1
      rw [hθ, faceValue_single] at h2
      rw [h1, ← h2]
      exact add_sub_cancel_left _ _
    · have hsL : L.IsOrderedFace (Φ ∘ s.vertex) := ⟨Φ.injective.comp s.vertex.injective, by
        rw [image_vertex]; exact not_not.1 (mt (hL _ s.2.1).2 hs)⟩
      rw [hχ.1.2.2 _ hsL, T.apply_toSSet_eq_zero_of_mem_relativeCochains hφ s hs, sub_zero]
      rw [coboundary_apply]
      exact (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
        (hb.2.2 _ (isOrderedFace_comp hsL Fin.succAbove_right_injective))).symm

include hΦ hF hL in
/-- **A relative singular cocycle whose restriction is a coboundary is a relative coboundary.** -/
theorem mem_relativeCoboundaries_of_ofSingular_mem {φ : singularCochain X ℝ (n + 1)}
    (hφ : φ ∈ relativeCocycles ℝ X ℝ (T.outsideUnion F) (n + 1))
    (hb : ofSingular Φ (n + 1) φ ∈ coboundaries K L n) :
    φ ∈ relativeCoboundaries ℝ X ℝ (T.outsideUnion F) (n + 1) := by
  classical
  obtain ⟨b, hb, e⟩ := hb
  have h := T.isHomologyIso_faceToOutside hF (mem_of_subset hF hL)
  let ψ : (OutsideSimplex (T.outsideUnion F) (n + 1) →₀ ℤ) →ₗ[ℤ] ℝ :=
    Finsupp.linearCombination ℤ fun σ => φ σ
  have hψ (c) : ψ (toOutside _ (n + 1) c) = Finsupp.linearCombination ℤ φ c :=
    linearCombination_toOutside hφ.1 c
  have hψd : ψ ∘ₗ outsideBoundary (T.outsideUnion F) (n + 1) = 0 := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, outsideBoundary, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (hψ _).trans ((linearCombination_singularCoboundary_eq (R := ℝ) _ φ _).symm.trans (by
      rw [LinearMap.mem_ker.1 hφ.2]; simp))
  have hψf : ψ ∘ₗ T.faceToOutside hF (n + 1) = faceValue Φ hF n b ∘ₗ T.faceBoundary hF n := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    have h1 := faceValue_faceBoundary hF hL hb.2.2 (Finsupp.single s 1)
    rw [faceValue_single, ← e _ (isOrderedFace_vertex hΦ _), ofSingular_vertex] at h1
    refine (congrArg ψ (faceToOutside_single hF s)).trans ((hψ _).trans (Eq.trans ?_ h1.symm))
    rw [Finsupp.linearCombination_single, one_smul]
  obtain ⟨η, hη⟩ := h.exists_coboundary hψd hψf
  refine ⟨cochainOfLinearMap (η ∘ₗ toOutside (T.outsideUnion F) n),
    mem_relativeCochains_iff_forall.2 fun σ hσ => (congrArg η ((toOutside_eq_zero_iff _).2
      (single_mem_singularChainsIn_of_forall_mem σ hσ 1))).trans (map_zero η),
    funext fun τ => ?_⟩
  rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply,
    toOutside_singularChainBoundary]
  refine (LinearMap.congr_fun hη _).symm.trans ((hψ _).trans ?_)
  rw [Finsupp.linearCombination_single, one_smul]

include hΦ hV hF hL hLK in
/-- **The relative singular cohomology is that of the pair of complexes**: restriction of cocycles
to the simplices induces an isomorphism. -/
theorem exists_cohomology_equiv :
    ∃ e : relativeCohomology ℝ X ℝ (T.outsideUnion F) (n + 1) ≃ₗ[ℝ] cohomology K L n,
      ∀ φ : relativeCocycles ℝ X ℝ (T.outsideUnion F) (n + 1), ∃ χ : cocycles K L (n + 1),
        e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ ∧
          ∀ s : T.Simplex (n + 1), χ.1 (Φ ∘ s.vertex) = φ.1 s.toSSet := by
  let R : relativeCocycles ℝ X ℝ (T.outsideUnion F) (n + 1) →ₗ[ℝ] cocycles K L (n + 1) :=
    (ofSingular Φ (n + 1)).restrict fun φ => ofSingular_mem_cocycles hΦ hV hL hLK
  let m : relativeCohomology ℝ X ℝ (T.outsideUnion F) (n + 1) →ₗ[ℝ] cohomology K L n :=
    Submodule.mapQ _ _ R fun φ hφ => ofSingular_mem_coboundaries hΦ hV hL hLK hφ
  have hm : Function.Bijective m := by
    refine ⟨(injective_iff_map_eq_zero m).2 fun c hc => ?_, fun c => ?_⟩
    · induction c using Submodule.Quotient.induction_on with | _ φ => ?_
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      exact mem_relativeCoboundaries_of_ofSingular_mem hΦ hF hL φ.2
        ((Submodule.Quotient.mk_eq_zero ((coboundaries K L n).comap _) (x := R φ)).1 hc)
    · induction c using Submodule.Quotient.induction_on with | _ χ => ?_
      obtain ⟨φ, hφ, h⟩ := exists_sub_ofSingular_mem hΦ hV hF hL hLK χ.2
      exact ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, (mk_eq_mk (φ := χ) (ψ := R ⟨φ, hφ⟩)).2 h |>.symm⟩
  exact ⟨LinearEquiv.ofBijective m hm, fun φ => ⟨R φ, rfl, ofSingular_vertex φ.1⟩⟩

section Polyhedron

open Set Checks.GluedSimplices AbstractSimplicialComplex CategoryTheory Simplicial Opposite
open SharedLemmasB.FiniteTriangulations (exists_homeomorph_polyhedron)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {N : ℕ} {Φ : Fin N ↪ E}

/-- The polyhedron of a complex with finitely many vertices is triangulated by the complex, for
every numbering of the vertices. -/
theorem exists_homeomorph_space (hΦ : range Φ = K.vertices) :
    ∃ (A : AbstractSimplicialComplex (Fin N)) (g : A.stdRealization ≃ₜ K.space),
      IsPlacement A K Φ ∧ (∀ s, s ∈ A.faces ↔ s.map Φ ∈ K.faces) ∧
        ∀ y, (g y : E) = ∑ v, y.1 v • Φ v := by
  classical
  let A : AbstractSimplicialComplex (Fin N) :=
    { faces := {s | s.map Φ ∈ K.faces}
      isRelLowerSet_faces := fun s hs => ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs),
        fun t hts ht => K.down_closed hs (Finset.map_subset_map.2 hts) ht.map⟩
      singleton_mem := fun v => by
        rw [mem_ofPred_eq, Finset.map_singleton]
        exact hΦ.le (mem_range_self v) }
  have hA : IsPlacement A K Φ := ⟨Φ.injective, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨e, he⟩ := exists_homeomorph_polyhedron hA
    have : CompactSpace A.stdRealization := inferInstance
    have hc : Continuous fun y => (⟨(e y).1, (e y).2⟩ : K.space) := by
      refine Continuous.subtype_mk ?_ _
      simp only [he]
      exact continuous_finsetSum _ fun v _ =>
        ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
    exact ⟨A, hc.homeoOfEquivCompactToT2 (f := e.toEquiv), hA, fun _ => Iff.rfl, he⟩
  · have h (x) (hx : x ∈ t) : ∃ v, Φ v = x :=
      hΦ.ge (K.down_closed ht (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
    have e : (t : Set E) = Φ '' (Finset.univ.filter (Φ · ∈ t) : Finset (Fin N)) := by
      ext x
      simp only [Finset.mem_coe, mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => (h x hx).imp fun v (hv : Φ v = x) => ⟨hv ▸ hx, hv⟩,
        fun ⟨v, hv, e⟩ => e ▸ hv⟩
    refine ⟨_, ?_, e⟩
    rw [← Finset.coe_map, Finset.coe_inj] at e
    show Finset.map Φ _ ∈ K.faces
    rwa [← e]
  · rintro ⟨s, hs, e⟩
    rw [← Finset.coe_map, Finset.coe_inj] at e
    exact e ▸ hs

/-- The combination of points with the coordinates of a point of a face. -/
theorem sum_map_smul {m k : ℕ} (g : Fin m → Fin k) (t : stdSimplex ℝ (Fin m)) (w : Fin k → E) :
    ∑ j, stdSimplex.map g t j • w j = ∑ i, t i • w (g i) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g fun i => t i • w (g i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The simplices of a triangulation of a polyhedron by the complex are affine. -/
theorem toSingular_apply {A : AbstractSimplicialComplex (Fin N)} {g : A.stdRealization ≃ₜ K.space}
    (hg : ∀ y, (g y : E) = ∑ v, y.1 v • Φ v) (s : (TriangulationB.ofHomeomorph A g).Simplex n)
    (t : stdSimplex ℝ (Fin (n + 1))) : (s.toSingular t : E) = ∑ i, t i • Φ (s.vertex i) :=
  (hg _).trans (sum_map_smul _ t Φ)

variable [DecidableEq E]

/-- **The relative singular cohomology of the polyhedra of a pair of complexes is that of the
pair**: the class of a singular cocycle `φ` goes to that of the alternating cocycle which has on
each face, listed in the order of the numbering `Φ` of the vertices, the value of `φ` on the affine
simplex with these vertices. -/
theorem exists_relativeCohomology_equiv (hΦ : range Φ = K.vertices) (hLK : L.faces ⊆ K.faces)
    (n : ℕ) :
    ∃ e : relativeCohomology ℝ K.space ℝ (Subtype.val ⁻¹' L.space) (n + 1) ≃ₗ[ℝ] cohomology K L n,
      ∀ φ : relativeCocycles ℝ K.space ℝ (Subtype.val ⁻¹' L.space) (n + 1),
        ∃ χ : cocycles K L (n + 1), e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk χ ∧
          ∀ f : Fin (n + 2) ↪o Fin N, K.IsOrderedFace (Φ ∘ f) →
            ∀ σ : (TopCat.toSSet.obj (TopCat.of K.space)) _⦋n + 1⦌,
              (∀ t, (TopCat.toSSetObjEquiv (TopCat.of K.space) (op ⦋n + 1⦌) σ t : E) =
                ∑ i, t i • Φ (f i)) → χ.1 (Φ ∘ f) = φ.1 σ := by
  classical
  obtain ⟨A, g, hP, hA, hg⟩ := exists_homeomorph_space hΦ
  let T : TriangulationB K.space := .ofHomeomorph A g
  let F : Finset (Finset (Fin N)) := {s | s.map Φ ∈ K.faces ∧ s.map Φ ∉ L.faces}
  have hF : (F : Set (Finset (Fin N))) ⊆ T.faces :=
    fun s hs => (hA s).2 (Finset.mem_filter.1 hs).2.1
  have hL (s) (hs : s ∈ T.faces) : s ∈ F ↔ s.map Φ ∉ L.faces :=
    ⟨fun h => (Finset.mem_filter.1 h).2.2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ s,
      (hA s).1 hs, h⟩⟩
  have hV (s) (hs : s ∈ K.faces) (x) (hx : x ∈ s) : x ∈ range Φ :=
    hΦ.ge (K.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
  have hS : T.outsideUnion F = Subtype.val ⁻¹' L.space := by
    ext x
    rw [mem_preimage, SimplicialComplex.mem_space_iff, mem_iUnion₂]
    constructor
    · rintro ⟨s, ⟨hs, hsF⟩, y, hy, rfl⟩
      refine ⟨s.map Φ, not_not.1 (mt (hL s hs).2 hsF), ?_⟩
      have hy1 : ∑ v ∈ s, y.1 v = 1 := hy.1.2 ▸
        Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hy.2 v hv
      rw [show (T.toHomeomorph y : E) = _ from hg y, Finset.coe_map,
        ← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [hy.2 v hv, zero_smul]]
      exact (convex_convexHull ℝ _).sum_mem (fun v _ => hy.1.1 v) hy1
        fun v hv => subset_convexHull ℝ _ (mem_image_of_mem Φ hv)
    · rintro ⟨t, ht, hx⟩
      obtain ⟨s, hs, e⟩ := (hP.2 t).1 (hLK ht)
      rw [e] at hx
      obtain ⟨z, hz⟩ := hP.mem_convexHull_iff.1 hx
      have h0 (v) (hv : v ∉ s) : coords z v = 0 := dif_neg hv
      have hc : coords z ∈ closedFace s := ⟨⟨coords_nonneg z, (sum_coords z) ▸
        (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => h0 v hv).symm⟩, h0⟩
      refine ⟨s, ⟨hs, fun h => (hL s hs).1 h ?_⟩, ⟨_, mem_iUnion₂.2 ⟨s, hs, hc⟩⟩, hc,
        Subtype.ext ((hg _).trans ((Finset.sum_subset (Finset.subset_univ s) fun v _ hv =>
          (congrArg (· • Φ v) (h0 v hv)).trans (zero_smul ℝ _)).symm.trans hz))⟩
      rw [← Finset.coe_map, Finset.coe_inj] at e
      exact e ▸ ht
  rw [← hS]
  obtain ⟨e, he⟩ := exists_cohomology_equiv (T := T) (Φ := Φ) (n := n) hA hV hF hL hLK
  refine ⟨e, fun φ => (he φ).imp fun χ h => ⟨h.1, fun f hf σ hσ => ?_⟩⟩
  let s : T.Simplex (n + 1) := ⟨Finset.univ.map f.toEmbedding, (hA _).2 (by
    rw [Finset.map_map, Finset.map_eq_image]; exact hf.2), by simp⟩
  have hs : f = s.vertex := Finset.orderEmbOfFin_unique' _ fun i => by simp [s]
  have hσs : s.toSSet = σ := by
    refine (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun t => Subtype.ext ?_)
    rw [toSingular_apply hg, ← hs]
    exact (hσ t).symm
  rw [hs, h.2, hσs]

end Polyhedron

end SimplicialCochain
