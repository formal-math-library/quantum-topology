import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.QuantumRep.OpensMap
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MarkedTransport
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured
import Canon.Published3.Surface.ColouredMappingClassGroup
import Canon.Published3.Surface.PunctureMap

/-!
# Mapping classes of punctured and of coloured surfaces

Let `M` be an oriented manifold without boundary, not necessarily compact, with marked points `P`.
The official mapping class group `Surface.Mod o P` is isomorphic to the group
`Canon.MappingClassGroup` of the proofs, by an isomorphism that keeps the representatives.  Under
this isomorphism

* the homomorphism `Canon.QuantumRep.restrictClass` to the mapping class group of the punctured
  manifold is the official one, `Published3.Surface.punctureMap`;
* the subgroup `Canon.QuantumRep.colourPreservingSubgroup` of the classes that preserve a colouring
  of the marked points is the official one, `Published3.Surface.colouredMod`.

## Main results

* `Published3.Links.Punctures.restrictClass_agreement`
* `Published3.Links.Punctures.colourPreservingSubgroup_agreement`
-/

open Function
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Published3.Links.Punctures

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The inverses of a smooth family of diffeomorphisms of a manifold without boundary form a smooth
family. -/
theorem contMDiff_symm_family (Φ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := by
  have hf : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun p : ℝ × M => (p.1, Φ p.1 p.2) :=
    contMDiff_fst.prodMk hΦ
  have hloc : IsLocalDiffeomorph (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      fun p : ℝ × M => (p.1, Φ p.1 p.2) := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hf q) ?_
    have hi := (Manifold.injective_mfderiv_iff_of_fst_eq (hf.mdifferentiableAt (by simp) (x := p))
      fun _ => rfl).2 ((Φ p.1).mfderivToContinuousLinearEquiv (by simp) p.2).injective
    obtain ⟨L, hL⟩ : ∃ L : ℝ × E →L[ℝ] ℝ × E, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (fun p : ℝ × M => (p.1, Φ p.1 p.2)) p = L := ⟨_, rfl⟩
    rw [hL] at hi ⊢
    exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩
  have hbij : Bijective fun p : ℝ × M => (p.1, Φ p.1 p.2) :=
    bijective_iff_has_inverse.2 ⟨fun p => (p.1, (Φ p.1).symm p.2), fun p => by simp,
      fun p => by simp⟩
  have h := contMDiff_snd.comp (hloc.diffeomorphOfBijective hbij).symm.contMDiff
  refine h.congr fun p => ?_
  have hp : hloc.diffeomorphOfBijective hbij (p.1, (Φ p.1).symm p.2) = p :=
    Prod.ext rfl ((Φ p.1).apply_symm_apply p.2)
  exact (congrArg Prod.snd ((hloc.diffeomorphOfBijective hbij).symm_apply_apply
    (p.1, (Φ p.1).symm p.2)).symm).trans (congrArg _ (congrArg _ hp))

section Groups

variable (o : Manifold.Orientation I M) {P : Set M}

/-- A self-homeomorphism is isotopic to the identity through diffeomorphisms that preserve the
totally disconnected set `P` exactly when it is smoothly isotopic to the identity relative to
`P`. -/
theorem smoothIsotopicThrough_iff (hP : IsTotallyDisconnected P) (f : M ≃ₜ M) :
    Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) f 1 ↔
      Canon.IsSmoothlyIsotopicToId I P f := by
  have hτ : ∀ a b : ℝ, ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      fun p : ℝ × M => (a + b * p.1, p.2) := fun a b =>
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  constructor
  · rintro ⟨F, hF, hs, h0, h1⟩
    let Φ : ℝ → (M ≃ₘ⟮I, I⟯ M) := fun t =>
      { toEquiv := (F (1 + -1 * t)).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF _)
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF _) }
    have hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := hs.comp (hτ 1 (-1))
    have hΦ0 : ∀ x, Φ 0 x = x := fun x => by
      change F (1 + -1 * 0) x = x
      rw [mul_zero, add_zero, h1]
      rfl
    refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ, contMDiff_symm_family Φ hΦ,
      fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x, fun t p hp => ?_,
      hΦ0, fun x => ?_⟩
    · have hsub : Set.range (fun t => Φ t p) ⊆ P := by
        rintro _ ⟨t, rfl⟩
        exact (hF (1 + -1 * t)).2.subset (Set.mem_image_of_mem _ hp)
      have hc : Continuous fun t => Φ t p :=
        hΦ.continuous.comp (continuous_id.prodMk continuous_const)
      exact (hP _ hsub (isPreconnected_range hc) ⟨t, rfl⟩ ⟨0, rfl⟩).trans (hΦ0 p)
    · change F (1 + -1 * 1) x = _
      rw [mul_one, add_neg_cancel, h0]
  · rintro ⟨F, G, hF, hG, hGF, hFG, hfix, h0, h1⟩
    have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
      fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
    have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
      fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
    let Φ : ℝ → M ≃ₜ M := fun t =>
      { toFun := fun x => F (1 + -1 * t, x)
        invFun := fun x => G (1 + -1 * t, x)
        left_inv := fun x => hGF _ x
        right_inv := fun x => hFG _ x
        continuous_toFun := (hFt _).continuous
        continuous_invFun := (hGt _).continuous }
    refine ⟨Φ, fun t => (Surface.mem_diffeoGroup_iff_other o P).2 ⟨⟨hFt _, hGt _⟩, ?_,
      (Set.image_congr fun x hx => hfix _ x hx).trans (Set.image_id _)⟩, hF.comp (hτ 1 (-1)),
      ?_, ?_⟩
    · refine Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := P) o.toOther
        ⟨fun p => F (0 + (1 + -1 * t) * p.1, p.2), fun p => G (0 + (1 + -1 * t) * p.1, p.2),
          hF.comp (hτ _ _), hG.comp (hτ _ _), fun _ x => hGF _ x, fun _ x => hFG _ x,
          fun _ p hp => hfix _ p hp, fun x => ?_, fun x => ?_⟩
      · simp only [mul_zero, add_zero, h0]
      · simp only [mul_one, zero_add]
        rfl
    · ext x
      change F (1 + -1 * 0, x) = _
      rw [mul_zero, add_zero, h1]
    · ext x
      change F (1 + -1 * 1, x) = _
      rw [mul_one, add_neg_cancel, h0]
      rfl

/-- The mapping class groups of a manifold without boundary with totally disconnected marked
points: the class of a diffeomorphism goes to its class. -/
def modEquiv (hP : IsTotallyDisconnected P) :
    Surface.Mod o P ≃* Canon.MappingClassGroup o.toOther P :=
  QuotientGroup.congr (Surface.smoothIsotopicToOne o P) (Canon.isotopicToIdSubgroup o.toOther P)
    (Surface.diffeoGroupEquivOther o P) (by
      ext g
      obtain ⟨f, rfl⟩ := (Surface.diffeoGroupEquivOther o P).surjective g
      refine Subgroup.mem_map_equiv.trans ?_
      rw [MulEquiv.symm_apply_apply]
      exact smoothIsotopicThrough_iff o hP (f : M ≃ₜ M))

/-- The identification keeps the representatives. -/
@[simp] theorem modEquiv_mk (hP : IsTotallyDisconnected P) (f : Surface.diffeoGroup o P) :
    modEquiv o hP (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther P (Surface.diffeoGroupEquivOther o P f) :=
  rfl

end Groups

section Punctures

variable [T1Space M] (o : Manifold.Orientation I M) (P : Finset M)

variable (I) in
/-- The two punctured manifolds have the same points: the complement of a finite set of points is
the complement of its closure. -/
def puncturedDiffeo :
    QuantumRep.punctured (P : Set M) ≃ₘ⟮I, I⟯ Canon.QuantumRep.puncturedOpens P where
  toFun x := ⟨x, fun h => x.2 (subset_closure h)⟩
  invFun x := ⟨x, fun h => x.2 (P.finite_toSet.isClosed.closure_eq ▸ h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val

omit [BoundarylessManifold I M] in
/-- The identification of the punctured manifolds preserves the orientation. -/
theorem isOrientationPreserving_puncturedDiffeo :
    Canon.IsOrientationPreserving (o.restrictOpens (QuantumRep.punctured (P : Set M))).toOther
      (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) (puncturedDiffeo I P) := by
  rw [← Manifold.Orientation.toOther_restrictOpens o (Canon.QuantumRep.puncturedOpens P)]
  exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
    (QuantumRep.preserves_opensMap (f := id) contMDiff_id (Manifold.Orientation.Preserves.id o)
      fun x => (puncturedDiffeo I P x).2)

/-- The mapping class groups of the punctured manifold. -/
def puncturedModEquiv :
    Surface.Mod (o.restrictOpens (QuantumRep.punctured (P : Set M)))
        (∅ : Set (QuantumRep.punctured (P : Set M))) ≃*
      Canon.MappingClassGroup (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P))
        (∅ : Set (Canon.QuantumRep.puncturedOpens P)) :=
  (modEquiv _ isTotallyDisconnected_empty).trans
    (Canon.MarkedTransport.classEquiv (puncturedDiffeo I P)
      (isOrientationPreserving_puncturedDiffeo o P) (Set.image_empty _))

/-- **Restriction to the punctured manifold.**  The homomorphism of the proofs from the mapping
class group of `M` with the marked points `P` to that of the punctured manifold is the official
one. -/
theorem restrictClass_agreement (φ : Surface.Mod o (P : Set M)) :
    Canon.QuantumRep.restrictClass o.toOther P
        (modEquiv o (totallyDisconnectedSpace_subtype_iff.1 inferInstance) φ) =
      puncturedModEquiv o P (Surface.punctureMap o (P : Set M) φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rfl

/-- **Coloured marked points.**  The subgroup of the proofs of the mapping classes that preserve
the colours of the marked points is the official one. -/
theorem colourPreservingSubgroup_agreement {C : Type*} (d : M → C) :
    (Surface.colouredMod o (P : Set M) d).map
        (modEquiv o (totallyDisconnectedSpace_subtype_iff.1 inferInstance)).toMonoidHom =
      Canon.QuantumRep.colourPreservingSubgroup o.toOther fun p : ↥(P : Set M) => d p := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (modEquiv o (P := (P : Set M))
    (totallyDisconnectedSpace_subtype_iff.1 inferInstance)).surjective ψ
  refine (Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])).trans
    ⟨?_, fun h => ?_⟩
  · rintro ⟨f, rfl, hf⟩ p
    exact hf p p.2
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, rfl, fun p hp => h ⟨p, hp⟩⟩

end Punctures

end Published3.Links.Punctures
