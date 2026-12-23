import Canon.Lemmas.Links3.Proofs.Surface.SmoothIsotopicToOne
import Canon.Manifold.MappingClassGroupRel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ForgetPuncture
import Canon.StableMappingClass.Forget

/-!
# Forgetting marked points

The homomorphism `Canon.QuantumRep.forgetPointsClass` forgets a finite set `P` of marked points of a
manifold, which the mapping classes may permute.  It is compared with an official homomorphism.

`StableMappingClass.forgetMarked` also forgets marked points that may be permuted.  On a compact
manifold without boundary the two mapping class groups with marked points are isomorphic, by an
isomorphism that keeps the representatives, and the two homomorphisms correspond to each other.

In the mapping class group relative to the inclusion of `P`, the diffeomorphisms have to fix the
inclusion; they need not preserve an orientation.  On a compact manifold the classes that fix
every marked point embed in this group, as the classes of the diffeomorphisms that preserve the
orientation.

## Main results

* `Published3.Links.MarkedPoints.forgetPointsClass_markedModEquiv`: the agreement of the two
  homomorphisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Permuted

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
  (o : Manifold.Orientation I M)

/-- The mapping class groups of a compact manifold without boundary with totally disconnected marked
points: the class of a diffeomorphism goes to its class. -/
def markedModEquiv {P : Set M} (hP : IsTotallyDisconnected P) :
    Surface.Mod o P ≃* Canon.MappingClassGroup o.toOther P :=
  QuotientGroup.congr (Surface.smoothIsotopicToOne o P) (Canon.isotopicToIdSubgroup o.toOther P)
    (Surface.diffeoGroupEquivOther o P) (by
      have key (f : Surface.diffeoGroup o P) : f ∈ Surface.smoothIsotopicToOne o P ↔
          Surface.diffeoGroupEquivOther o P f ∈ Canon.isotopicToIdSubgroup o.toOther P := by
        have h := smoothIsotopicToOne_iff o hP (f : M ≃ₜ M)
        rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.union_empty] at h
      ext g
      obtain ⟨f, rfl⟩ := (Surface.diffeoGroupEquivOther o P).surjective g
      rw [← key]
      exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply]))

/-- The identification keeps the representatives. -/
@[simp] theorem markedModEquiv_mk {P : Set M} (hP : IsTotallyDisconnected P)
    (f : Surface.diffeoGroup o P) :
    markedModEquiv o hP (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther P (Surface.diffeoGroupEquivOther o P f) :=
  rfl

/-- **Forgetting marked points that may be permuted.**  On a compact manifold without boundary, the
two homomorphisms that forget a finite set of marked points correspond to each other. -/
theorem forgetPointsClass_markedModEquiv (P : Finset M) (φ : Surface.Mod o (P : Set M)) :
    Canon.QuantumRep.forgetPointsClass o.toOther
        (markedModEquiv o (totallyDisconnectedSpace_subtype_iff.1 inferInstance) φ) =
      markedModEquiv o isTotallyDisconnected_empty
        (StableMappingClass.forgetMarked o (P : Set M) φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rfl

end Permuted

section Fixed

open Canon (MappingClassGroup markedDiffeomorphismGroup)

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism is isotopic to the identity through diffeomorphisms that fix the map `s` as
soon as it is isotopic to the identity relative to the image of `s`. -/
theorem smoothIsotopicThrough_of_isSmoothlyIsotopicToId {X : Type*} (s : X → M) {f : M ≃ₜ M}
    (h : Canon.IsSmoothlyIsotopicToId I (Set.range s) f) :
    Surface.SmoothIsotopicThrough I (Manifold.diffeoGroupRel I s) f 1 := by
  obtain ⟨F, G, hF, hG, hGF, hFG, hfix, h0, h1⟩ := h
  have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
    fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
    fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t =>
    { toFun := fun x => F (1 - t, x)
      invFun := fun x => G (1 - t, x)
      left_inv := fun x => hGF _ x
      right_inv := fun x => hFG _ x
      continuous_toFun := (hFt _).continuous
      continuous_invFun := (hGt _).continuous },
    fun t => ⟨hFt _, hGt _, funext fun x => hfix _ _ ⟨x, rfl⟩⟩,
    hF.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk
      contMDiff_snd), ?_, ?_⟩
  · ext x
    show F (1 - 0, x) = f x
    rw [sub_zero, h1]
  · ext x
    show F (1 - 1, x) = x
    rw [sub_self, h0]

/-- On a compact manifold a diffeomorphism is isotopic to the identity through diffeomorphisms that
fix the map `s` exactly when it is isotopic to the identity relative to the image of `s`. -/
theorem smoothIsotopicThrough_diffeoGroupRel_iff [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    {X : Type*} (s : X → M) {f : M ≃ₜ M} :
    Surface.SmoothIsotopicThrough I (Manifold.diffeoGroupRel I s) f 1 ↔
      Canon.IsSmoothlyIsotopicToId I (Set.range s) f := by
  refine ⟨?_, smoothIsotopicThrough_of_isSmoothlyIsotopicToId s⟩
  rintro ⟨F, hF, hs, h0, h1⟩
  let Φ : ℝ → (M ≃ₘ⟮I, I⟯ M) := fun t =>
    { toEquiv := (F (1 - t)).toEquiv
      contMDiff_toFun := (hF _).1
      contMDiff_invFun := (hF _).2.1 }
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × M => (1 - p.1, p.2)) :=
    (((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2 := hs.comp hτ
  refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ, Canon.contMDiff_symm_family Φ hΦ,
    fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x, ?_, fun x => ?_,
    fun x => ?_⟩
  · rintro t _ ⟨x, rfl⟩
    exact congrFun (hF (1 - t)).2.2 x
  · show F (1 - 0) x = x
    rw [sub_zero, h1]
    rfl
  · show F (1 - 1) x = f x
    rw [sub_self, h0]

variable [IsManifold I 1 M] (o : Canon.ManifoldOrientation I M) {P : Set M} {X : Type*} (s : X → M)
  (hs : Set.range s = P)

variable (P) in
/-- The mapping classes that fix every marked point. -/
abbrev pureClasses : Subgroup (MappingClassGroup o P) :=
  (MappingClassGroup.perm o P).ker

variable (P) in
/-- The diffeomorphisms that fix every marked point. -/
abbrev pureDiffeos : Subgroup (markedDiffeomorphismGroup o P) :=
  (MappingClassGroup.markedPerm o P).ker

variable (P) in
/-- The mapping class of a diffeomorphism that fixes every marked point. -/
def pureMk : pureDiffeos o P →* pureClasses o P :=
  ((MappingClassGroup.mk o P).comp (pureDiffeos o P).subtype).codRestrict _ fun f => f.2

variable (P) in
theorem pureMk_surjective : Function.Surjective (pureMk o P) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o P φ
  exact ⟨⟨f, hφ⟩, rfl⟩

/-- An orientation preserving diffeomorphism that fixes every marked point is a diffeomorphism
relative to every map `s` onto the marked points. -/
def relDiffeo : pureDiffeos o P →* Manifold.diffeoGroupRel I s where
  toFun f := ⟨(f : markedDiffeomorphismGroup o P), (f : markedDiffeomorphismGroup o P).2.1.1,
    (f : markedDiffeomorphismGroup o P).2.1.2,
    funext fun x => by
      have h := DFunLike.congr_fun (MonoidHom.mem_ker.1 f.2) ⟨s x, hs ▸ ⟨x, rfl⟩⟩
      exact congrArg Subtype.val h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ker_pureMk_le :
    (pureMk o P).ker ≤ ((QuotientGroup.mk' (Manifold.isotopicToOneRel I s)).comp
      (relDiffeo o s hs)).ker := by
  intro f hf
  subst hs
  exact (QuotientGroup.eq_one_iff _).2 (smoothIsotopicThrough_of_isSmoothlyIsotopicToId s
    (MappingClassGroup.mk_eq_one_iff.1 (congrArg Subtype.val hf)))

/-- The mapping class relative to a map `s` onto the marked points that is given by a mapping class
that fixes every marked point. -/
def relClass : pureClasses o P →* Manifold.MCGRel I s :=
  (pureMk o P).liftOfSurjective (pureMk_surjective o P) ⟨_, ker_pureMk_le o s hs⟩

@[simp] theorem relClass_pureMk (f : pureDiffeos o P) :
    relClass o s hs (pureMk o P f) = QuotientGroup.mk (relDiffeo o s hs f) :=
  MonoidHom.liftOfRightInverse_comp_apply ..

/-- On a compact manifold the mapping classes that fix every marked point embed in the mapping class
group relative to a map onto the marked points. -/
theorem relClass_injective [IsManifold I ∞ M] [CompactSpace M] [T2Space M] :
    Function.Injective (relClass o s hs) := by
  rw [injective_iff_map_eq_one]
  intro φ h
  obtain ⟨f, rfl⟩ := pureMk_surjective o P φ
  rw [relClass_pureMk, QuotientGroup.eq_one_iff] at h
  subst hs
  exact Subtype.ext (MappingClassGroup.mk_eq_one_iff.2
    ((smoothIsotopicThrough_diffeoGroupRel_iff s).1 h))

/-- The image consists of the classes of the diffeomorphisms that preserve the orientation. -/
theorem mk_mem_range_relClass_iff [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    (g : Manifold.diffeoGroupRel I s) :
    (QuotientGroup.mk g : Manifold.MCGRel I s) ∈ (relClass o s hs).range ↔
      Canon.IsOrientationPreserving o o (g : M ≃ₜ M) := by
  subst hs
  refine ⟨?_, fun hg => ?_⟩
  · rintro ⟨φ, h⟩
    obtain ⟨f, rfl⟩ := pureMk_surjective o _ φ
    rw [relClass_pureMk, QuotientGroup.eq] at h
    have hi := ((smoothIsotopicThrough_diffeoGroupRel_iff s).1 h).isOrientationPreserving o
    have hf := (f : markedDiffeomorphismGroup o (Set.range s)).2
    have hc := hf.2.1.comp hi (hf.1.1.mdifferentiable (by simp))
      (((relDiffeo o s rfl f)⁻¹ * g).2.1.mdifferentiable (by simp))
    convert hc using 1
    ext x
    exact (((f : markedDiffeomorphismGroup o (Set.range s)) : M ≃ₜ M).apply_symm_apply _).symm
  · have hfix : ∀ p ∈ Set.range s, (g : M ≃ₜ M) p = p := by
      rintro _ ⟨x, rfl⟩
      exact congrFun g.2.2.2 x
    let f : markedDiffeomorphismGroup o (Set.range s) := ⟨g, ⟨g.2.1, g.2.2.1⟩, hg,
      (Set.image_congr hfix).trans (Set.image_id' _)⟩
    have hf : f ∈ pureDiffeos o (Set.range s) :=
      Equiv.ext fun p => Subtype.ext (hfix p p.2)
    exact ⟨pureMk o _ ⟨f, hf⟩, relClass_pureMk o s rfl ⟨f, hf⟩⟩

end Fixed

end Published3.Links.MarkedPoints
