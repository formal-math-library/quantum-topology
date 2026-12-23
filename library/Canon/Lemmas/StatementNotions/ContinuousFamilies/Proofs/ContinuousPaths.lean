import Canon.Lemmas.StatementNotions.ChainPairing.Components
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Basic
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.LeaderRelations
import Canon.StatementNotions.PLBlobAction

/-!
# Actions of all singular chains on homeomorphisms

The chains of piecewise-linear families of homeomorphisms of a manifold `X` act on the blob
complexes of `X`.  Suppose that all singular chains on these homeomorphisms act, for every system of
fields, all local relations and all boundary conditions, and that a single homeomorphism acts as it
should.  Then two homeomorphisms of `X` that a continuous path joins are isotopic, that is, a
piecewise-linear family joins them as well.

For the proof the fields are the piecewise-linear maps to `X`, with the local relation of
`PLBlob.leaderCongruence`.  It distinguishes homeomorphisms that are not isotopic.

## Main results

* `PLBlob.isIsotopicToId_of_action`: an action of all singular chains makes the end of a continuous
  path isotopic to its start.
* `PLBlob.isIso_homologyMap_zero_of_action`: in other words, the inclusion of the chains of
  piecewise-linear families in all singular chains is an isomorphism on homology in degree zero.
-/

open CategoryTheory Function MeasureTheory MonoidalCategory Opposite Set Simplicial PLTopology
open StatementNotions.SimplicialMonoid StatementNotions.ChainPairing FieldTheoryResults.BlobAction
open scoped Manifold TensorProduct

universe w

noncomputable section

theorem stdSimplexHomeomorphUnitInterval_map_δ_zero (t : stdSimplex ℝ (Fin 1)) :
    stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom t) = 1 := by
  obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [stdSimplex.map_vertex]
  exact stdSimplexHomeomorphUnitInterval_one

theorem stdSimplexHomeomorphUnitInterval_map_δ_one (t : stdSimplex ℝ (Fin 1)) :
    stdSimplexHomeomorphUnitInterval
      (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom t) = 0 := by
  obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
  rw [stdSimplex.map_vertex]
  exact stdSimplexHomeomorphUnitInterval_zero

namespace PLBlob

variable {n : ℕ} {X : Manifold (n + 1)}

/-- The identity of `X`, as a field on `X`. -/
def identityField (X : Manifold (n + 1)) : (plMaps (n + 1) X.carrier).Field X :=
  ⟨id, isPL_id, le_rfl⟩

theorem map_identityField_apply (f : X.Homeo X) (p : X) :
    ((plMaps (n + 1) X.carrier).map f (identityField X)).1 p = f.symm p :=
  congrFun ((plMaps (n + 1) X.carrier).restricts_map_symm f (identityField X)) p

/-- **Isotopy classes.**  The local relation distinguishes homeomorphisms that are not isotopic, for
suitable functions on `X`. -/
theorem exists_leaderSetoid_isIsotopicToId (X : Manifold (n + 1)) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → X → ℝ), (∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (g i)) ∧
      ∀ f f' : X.Homeo X, (∀ p ∈ X.rim, f p = p) → (∀ p ∈ X.rim, f' p = p) →
        leaderSetoid g X ((plMaps (n + 1) X.carrier).map f' (identityField X))
          ((plMaps (n + 1) X.carrier).map f (identityField X)) →
        IsIsotopicToId (f'.trans f.symm : X.Homeo X) := by
  obtain ⟨ι, hι, g, hg, ε, hε, h⟩ := exists_forall_isIsotopicToId X
  refine ⟨ι, hι, g, hg, fun f f' hf hf' hff ↦ ?_⟩
  obtain ⟨θ, hθ, e, he, hle⟩ : ∃ θ : ι → ℝ, ‖θ‖ < ε ∧ ∃ e : X.Homeo X, IsIsotopicToId e ∧
      ∀ m, leaders g θ (f.symm (e m)) = leaders g θ (f'.symm m) := by
    obtain ⟨θ, ⟨e, he, h⟩, hθ⟩ :=
      (Measure.dense_of_ae hff.2).exists_mem_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
    exact ⟨θ, mem_ball_zero_iff.1 hθ, e, he, fun m ↦ by
      rw [← map_identityField_apply, ← map_identityField_apply, h]⟩
  have h1 : IsIsotopicToId (f'.trans (e.trans f.symm) : X.Homeo X) := by
    refine h θ hθ _ (fun b ↦ ?_) fun p ↦ ?_
    · simp only [PLHomeo.trans_apply]
      rw [hf' _ ⟨b, rfl⟩, he.apply_of_mem_rim ⟨b, rfl⟩]
      exact (congrArg f.symm (hf _ ⟨b, rfl⟩).symm).trans (f.symm_apply_apply _)
    · simp only [PLHomeo.trans_apply]
      rw [hle, f'.symm_apply_apply]
  have h2 := (FurtherNotions.AlexanderTrick.isIsotopicToId_conj he.symm f').trans h1
  convert h2 using 1
  exact PLHomeo.ext fun p ↦ by simp

variable {K : Type w} [CommRing K]

/-- The action of a homeomorphism on the blob complex maps a field to its image. -/
theorem homeoAction_fieldChains {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
    {c : S.Field X.boundary} (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
      (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)) (x : {x : S.Field X // S.bd x = c}) :
    ∃ h, HomologicalComplex.Hom.f (U.homeoAction {c} f) 0 (U.fieldChains c (Finsupp.single x 1)) =
      U.fieldChains c (Finsupp.single ⟨S.map f.1 x.1, h⟩ 1) := by
  have hC (y : S.Field X) (hy : S.bd y ∈ ({c} : Set _)) : S.bd (S.map f.1 y) ∈ ({c} : Set _) :=
    S.bd_map f.1 y ▸ (fixingSubgroup_le_stabilizer {c} f.2).subset (smul_mem_smul_set hy)
  refine ⟨hC x.1 x.2, ?_⟩
  rw [LocalRelations.fieldChains, Finsupp.linearCombination_single, one_smul,
    Finsupp.linearCombination_single, one_smul]
  exact LocalRelations.push_chain_of_isImage (h := .homeo f.1)
    (fun y hy ↦ ⟨S.map f.1 y, S.restricts_map f.1 y, hC y hy⟩)
      (LocalRelations.isDiagram_empty (by simp) x.2) (S.restricts_map f.1 x.1) nofun

/-- A homeomorphism, as a vertex of the space of homeomorphisms. -/
theorem homeoChainsInclusion_single (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)) :
    (homeoChainsInclusion K X).f 0 (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) =
      simplexChain K ((simplices.{0, w}.map (homeoMonoidInclusion X)).app (op ⦋0⦌)
        ⟨(homeoGroup.vertexEquiv X).symm f⟩) :=
  chainComplexMap_simplexChain K (simplices.{0, w}.map (homeoMonoidInclusion X)) _

section Action

variable [Nontrivial K]
  (H : ∀ (S : SystemOfFields (n + 1)) (U : LocalRelations S K) (C : Set (S.Field X.boundary)),
    ∃ e : (continuousHomeoAlgebra K X).X ⊗ U.blobComplex C ⟶ U.blobComplex C,
      ∀ (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
          (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier))
        (m : ℕ) (b : (U.blobComplex C).X m),
      e.f m ((HomologicalComplex.ιTensorObj (continuousHomeoAlgebra K X).X (U.blobComplex C) 0 m m
        (zero_add m)).hom ((homeoChainsInclusion K X).f 0
          (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) ⊗ₜ[K] b)) =
            HomologicalComplex.Hom.f (U.homeoAction C f) m b)
include H

/-- If all singular chains act, then homologous homeomorphisms are isotopic. -/
theorem isIsotopicToId_inv_mul_of_action {f g : fixingSubgroup (PLHomeo X.carrier X.carrier)
      (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)}
    (h : ∃ z, (continuousHomeoAlgebra K X).X.d 1 0 z =
      (homeoChainsInclusion K X).f 0
          (homeoChains.single K f.1 (Manifold.apply_incl_of_fixes f.2)) -
        (homeoChainsInclusion K X).f 0
          (homeoChains.single K g.1 (Manifold.apply_incl_of_fixes g.2))) :
    IsIsotopicToId (g⁻¹ * f).1 := by
  obtain ⟨ι, _, φ, hφ, hiso⟩ := exists_leaderSetoid_isIsotopicToId X
  let r := leaderCongruence (n := n) hφ
  let c := (plMaps (n + 1) X.carrier).bd (identityField X)
  let x : {x // (plMaps (n + 1) X.carrier).bd x = c} := ⟨identityField X, rfl⟩
  obtain ⟨e, he⟩ := H _ (r.relations K) {c}
  obtain ⟨z, hz⟩ := h
  obtain ⟨hf, hf'⟩ := homeoAction_fieldChains (r.relations K) f x
  obtain ⟨hg, hg'⟩ := homeoAction_fieldChains (r.relations K) g x
  let b := (r.relations K).fieldChains _ (Finsupp.single x 1)
  have hfix (f : fixingSubgroup (PLHomeo X.carrier X.carrier)
      (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier)) : ∀ p ∈ X.rim, f.1 p = p := by
    rintro _ ⟨p, rfl⟩
    exact Manifold.apply_incl_of_fixes f.2 p
  refine hiso g.1 f.1 (hfix g) (hfix f) (SystemOfFields.Congruence.of_sub_mem_range (r := r)
    (K := K) (x := ⟨_, hf⟩) (y := ⟨_, hg⟩) ⟨pairing e (add_zero 1) z b, ?_⟩)
  have h1 := pairing_leibniz e (add_zero 1) (zero_add 1) z b
  rw [dif_pos (by simp), dif_neg (by simp), smul_zero, add_zero] at h1
  refine h1.trans ((congrArg (fun a ↦ pairing e (zero_add 0) a b) hz).trans ?_)
  rw [map_sub, map_sub, LinearMap.sub_apply, ← hf', ← hg', ← he, ← he, pairing_apply,
    pairing_apply]

/-- **Continuous paths of homeomorphisms.**  If all singular chains act, then every continuous path
of homeomorphisms that fix the boundary, from the identity, ends at a homeomorphism that is isotopic
to the identity. -/
theorem isIsotopicToId_of_action {F : Icc (0 : ℝ) 1 → X.Homeo X}
    (hF : Continuous fun z : Icc (0 : ℝ) 1 × X ↦ F z.1 z.2) (h0 : ∀ x, F 0 x = x)
    (hb : ∀ t, ∀ x ∈ X.rim, F t x = x) : IsIsotopicToId (F 1) := by
  let f : fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier) :=
      ⟨F 1, fun x ↦ hb 1 x.1 ⟨⟨x.1.1, x.2⟩, rfl⟩⟩
  let σ : (simplices.{0, w}.obj (continuousHomeoMonoid X)) _⦋1⦌ :=
    ⟨continuousHomeoSimplices.mk (fun t ↦ F (stdSimplexHomeomorphUnitInterval t))
      (hF.comp ((stdSimplexHomeomorphUnitInterval.continuous.comp continuous_fst).prodMk
        continuous_snd)) (fun t ↦ (F _).isPL) (fun t ↦ EquivLike.bijective _)
          fun t x ↦ hb _ _ ⟨x, rfl⟩⟩
  have h := isIsotopicToId_inv_mul_of_action H (f := f) (g := 1) ⟨simplexChain K σ, ?_⟩
  · rwa [inv_one, one_mul] at h
  · refine (d_simplexChain K σ).trans ?_
    rw [homeoChainsInclusion_single, homeoChainsInclusion_single, Fin.sum_univ_two, Fin.val_zero,
      pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg]
    congr 2
    · exact ULift.ext _ _ (continuousHomeoSimplices.ext (funext fun t ↦ funext fun x ↦
        congr(F $(stdSimplexHomeomorphUnitInterval_map_δ_zero t) x)))
    · exact ULift.ext _ _ (continuousHomeoSimplices.ext (funext fun t ↦ funext fun x ↦
        congr(F $(stdSimplexHomeomorphUnitInterval_map_δ_one t) x).trans (h0 x)))

/-- **Homology in degree zero.**  If all singular chains act, then the chains of piecewise-linear
families have the same homology in degree zero as all singular chains. -/
theorem isIso_homologyMap_zero_of_action :
    IsIso (HomologicalComplex.homologyMap (homeoChainsInclusion K X) 0) := by
  refine SSet.isIso_homologyMap_zero (simplices.{0, w}.map (homeoMonoidInclusion X)) _
    ⟨fun a b h ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨⟨a⟩, rfl⟩ := a.mk_surjective
    obtain ⟨⟨b⟩, rfl⟩ := b.mk_surjective
    obtain ⟨f, rfl⟩ := (homeoGroup.vertexEquiv X).symm.surjective a
    obtain ⟨g, rfl⟩ := (homeoGroup.vertexEquiv X).symm.surjective b
    obtain ⟨F, hF, h0, h1, hb⟩ := isIsotopicToId_inv_mul_of_action H (f := f) (g := g) (by
      rw [homeoChainsInclusion_single, homeoChainsInclusion_single]
      exact SSet.exists_d_eq_simplexChain_sub K h)
    let σ : (simplices.{0, w}.obj (homeoMonoid X)) _⦋1⦌ :=
      ⟨homeoSimplices.mk (fun t ↦ g.1 ∘ F (stdSimplexHomeomorphUnitInterval t))
        (g.1.isPL.comp (hF.comp (isPL_prod_snd.prodMk
          (isPL_stdSimplexHomeomorphUnitInterval.comp isPL_prod_fst))))
        (fun t ↦ (EquivLike.bijective g.1).comp (EquivLike.bijective _)) fun t x ↦
          (congrArg g.1 (hb _ _ ⟨x, rfl⟩)).trans (Manifold.apply_incl_of_fixes g.2 x)⟩
    refine Eq.trans (congrArg SSet.π₀.mk ?_)
      ((SSet.π₀.sound (SSet.Edge.mk' σ)).symm.trans (congrArg SSet.π₀.mk ?_))
    · refine ULift.ext _ _ (homeoSimplices.ext (funext fun t ↦ funext fun x ↦ ?_))
      refine Eq.symm (congr(g.1 (F $(stdSimplexHomeomorphUnitInterval_map_δ_zero t) x)).trans ?_)
      exact (congrArg g.1 (h1 x)).trans (g.1.apply_symm_apply _)
    · refine ULift.ext _ _ (homeoSimplices.ext (funext fun t ↦ funext fun x ↦ ?_))
      exact congr(g.1 (F $(stdSimplexHomeomorphUnitInterval_map_δ_one t) x)).trans
        (congrArg g.1 (h0 x))
  · obtain ⟨⟨a⟩, rfl⟩ := a.mk_surjective
    obtain ⟨b, rfl⟩ := (bijective_homeoMonoidInclusion_vertices X).2 a
    exact ⟨.mk ⟨b⟩, rfl⟩

end Action

end PLBlob

end
