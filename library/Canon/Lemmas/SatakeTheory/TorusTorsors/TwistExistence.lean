import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineMaps
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.ClassicalLanglands.CurveBridge.ThetaCount
import Canon.Lemmas.SatakeTheory.TorusTorsors.CharacterPairs
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameOrders
import Canon.Lemmas.SatakeTheory.TorusTorsors.SectionDivisor

/-!
# Existence of twists

## Main results

* `LanglandsStatement.exists_torsor_orderAt_eq`: twists of a torsor of a split torus by divisors.
* `LanglandsStatement.CharacterPair.exists_isTwist`: twists by antidominant divisors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra TopologicalSpace
open AlgebraicGeometry.SplitTorus CurveBridge

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Twists of a torsor of a split torus** on a curve by divisors with values in the cocharacters:
both torsors have rational sections whose divisors differ by the given one. -/
theorem exists_torsor_orderAt_eq {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (F : SchemeTorsor (scheme k M) X) (D : (testScheme (.of k k) ⟶ X) →₀ (M →+ ℤ)) :
    ∃ (U : X.left.Opens) (_ : Nonempty U) (σ : openOver U ⟶ F.tot) (hσ : σ ≫ F.proj = openι U)
      (F' : SchemeTorsor (scheme k M) X) (σ' : openOver U ⟶ F'.tot)
      (hσ' : σ' ≫ F'.proj = openι U), ∀ (χ : M) (p : testScheme (.of k k) ⟶ X),
        (F'.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F' hσ' χ)
            (p.left (IsLocalRing.closedPoint k)) =
          (F.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F hσ χ)
            (p.left (IsLocalRing.closedPoint k)) + D p χ := by
  obtain ⟨U₀, h₀, σ₀, hσ₀⟩ := exists_local_sections F (genericPoint X.left)
  have : Nonempty U₀ := ⟨⟨_, h₀⟩⟩
  let S : Set X.left := ⋃ p ∈ D.support, {p.left (IsLocalRing.closedPoint k)}
  have hS : IsClosed S := D.support.finite_toSet.isClosed_biUnion fun p _ ↦ (curvePointEquiv X p).2
  have hSD {p : testScheme (.of k k) ⟶ X} (hp : p.left (IsLocalRing.closedPoint k) ∈ S) :
      p ∈ D.support := by
    simp only [S, Set.mem_iUnion, Set.mem_singleton_iff] at hp
    obtain ⟨q, hq, h⟩ := hp
    rwa [(curvePointEquiv X).injective (Subtype.ext h : curvePointEquiv X p = curvePointEquiv X q)]
  let U : X.left.Opens := U₀ ⊓ ⟨Sᶜ, hS.isOpen_compl⟩
  have : Nonempty U := by
    have := infinite_curvePoint X
    obtain ⟨p, hp⟩ :=
      ((finite_setOf_curvePoint_notMem U₀).union D.support.finite_toSet).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hp
    exact ⟨⟨_, hp.1, fun h ↦ hp.2 (hSD h)⟩⟩
  have hcl (y : X.left) (hy : y ∉ U) : IsClosed ({y} : Set X.left) :=
    (eq_genericPoint_or_isClosed X.hom y).resolve_left fun h ↦ hy (h ▸ genericPoint_mem U)
  have hdvr (y : X.left) (hy : y ∉ U) := isDiscreteValuationRing_stalk X.hom (hcl y hy)
  have hσ : (openRes (inf_le_left : U ≤ U₀) ≫ σ₀) ≫ F.proj = openι U := by
    rw [Category.assoc, hσ₀, openRes_openι]
  have hfin : (U : Set X.left)ᶜ.Finite :=
    (finite_compl_of_nonempty X.hom U (Set.nonempty_coe_sort.1 ‹_›)).subset fun y hy ↦ ⟨trivial, hy⟩
  obtain ⟨c, hc⟩ := (bijective_classOrder (M := M) (U := U) hfin hcl hdvr).2 fun y ↦
      haveI := hdvr y.1 y.2
      trivialisedOrder y.1 ⟨F, _, hσ⟩ + D ((curvePointEquiv X).symm ⟨y.1, hcl y.1 y.2⟩)
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  refine ⟨U, ‹_›, _, hσ, a.torsor, a.triv, a.triv_proj, fun χ p ↦ ?_⟩
  have := isDiscreteValuationRing_stalk X.hom (curvePointEquiv X p).2
  rw [coe_curvePointEquiv] at this
  rw [orderAt_sectionFrame, orderAt_sectionFrame]
  by_cases hp : p.left (IsLocalRing.closedPoint k) ∈ U
  · have hDp : D p = 0 := Finsupp.notMem_support_iff.1 fun h ↦
      hp.2 (Set.mem_biUnion (Finset.mem_coe.2 h) rfl)
    have h1 := classOrder_eq_zero hp a.toClass
    have h2 := classOrder_eq_zero hp
      (TrivialisedTorsor.toClass (⟨F, _, hσ⟩ : TrivialisedTorsor (scheme k M) (openInclusion U)))
    rw [classOrder_toClass] at h1 h2
    rw [h1, h2, hDp]
    rfl
  · have h1 := congrFun hc ⟨_, hp⟩
    have h2 : (curvePointEquiv X).symm ⟨_, hcl _ hp⟩ = p := (curvePointEquiv X).symm_apply_apply p
    rw [h2] at h1
    exact DFunLike.congr_fun h1 χ

/-- **Twists by antidominant divisors** exist. -/
theorem CharacterPair.exists_isTwist {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    (w : CharacterPair P X) {D : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)}
    (hD : ∀ p, P.IsDominant (D p)) : ∃ w', w.IsTwist w' (-D) := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨U, _, σ, hσ, F', σ', hσ', h⟩ := exists_torsor_orderAt_eq w.torsor (-D)
  choose φ hφ using fun α : P.simpleRoots ↦ exists_hom_app_eq X.hom
    (hasLineFrames_associatedBundle F' α.1) (hasLineFrames_canonicalBundle X.hom)
    (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame F' hσ' α.1))
    (s' := (w.map α).app U (sectionFrame w.torsor hσ α.1)) fun h0 x hx ↦ by
      obtain ⟨p, hp⟩ := (curvePointEquiv X).surjective ⟨x, hx⟩
      obtain rfl : p.left (IsLocalRing.closedPoint k) = x := congrArg Subtype.val hp
      have h1 : 0 ≤ D p α.1 := hD p α.1 (P.simpleRoots_subset α.2)
      rw [h α.1 p, orderAt_app (hasLineFrames_associatedBundle w.torsor α.1)
        (hasLineFrames_canonicalBundle X.hom) (fun h2 ↦ h0 (by rw [h2]; rfl))
        (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame w.torsor hσ α.1)),
        Finsupp.neg_apply, AddMonoidHom.neg_apply]
      omega
  exact ⟨⟨F', φ⟩, U, ‹_›, σ, hσ, σ', hσ', fun α ↦ (hφ α).symm, h⟩

end LanglandsStatement

end
