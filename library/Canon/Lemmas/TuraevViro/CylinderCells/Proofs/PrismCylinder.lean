/-
The prism over a triangulated surface as a decomposed cylinder.
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Lemmas.Triangulation.RealizationSupport
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderSum
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Linked
import Canon.Lemmas.TuraevViro.Simplicial.DrawnSurface
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismCompletion
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.StairCobordism
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.Staircase
import Canon.Lemmas.TuraevViro.Simplicial.StairOrientation

/-!
# The prism over a triangulated surface

The prism over a triangulated closed surface is a decomposition of the cylinder over this surface,
and its state sum is the operator of the cylinder.

## Main results

* `TuraevViro.hasCylinder_prism`
-/

universe w s v u

namespace TuraevViro

open ShortProofs.TuraevViroExtended hiding carrier
open BordismPresentation.StringNet BordismPresentation.StringNets Canon.Stellar Function
  PreAbstractSimplicialComplex Set
open scoped Manifold

/-- A complex in labels, with a cone over the part `B`. -/
theorem generated_closeUp_labelledFaces {V : Type} [DecidableEq V] [Finite V]
    {L : AbstractSimplicialComplex V} {B : Set (Finset V)} (hB : IsLowerSet B) (h₀ : ∅ ∈ B)
    {N : PreAbstractSimplicialComplex V} (hN : ∀ s, s ∈ N.faces ↔ s ∈ L.faces ∧ s ∈ B)
    (hne : N.faces.Nonempty) : generated (closeUp carrier B (labelledFaces L)) =
      (L.toPreAbstractSimplicialComplex.map (some ∘ baseLabel)).coneCompletion
        (N.map (some ∘ baseLabel)) none := by
  have hC : IsComplex (closeUp carrier B (labelledFaces L)) :=
    (isComplex_image (isComplex_baseFaces L) _).closeUp hB h₀
  have hcar (f : Finset V) : (f.image baseLabel).biUnion carrier = f := by
    rw [Finset.image_biUnion]
    simp only [carrier_baseLabel, Finset.biUnion_singleton_eq_self]
  have himg (f : Finset V) : f.image (some ∘ baseLabel) = (f.image baseLabel).image some :=
    Finset.image_image.symm
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => (mem_generated hC).trans ⟨?_, ?_⟩)
  · rintro ⟨hs, ⟨f, hf, hfs⟩, hsB⟩
    rw [← hfs, hcar] at hsB
    have hs' : f.image (some ∘ baseLabel) = s.erase none := by
      rw [himg, hfs, Finset.image_some_eraseNone]
    by_cases h : none ∈ s
    · refine .inr ⟨hs, ?_⟩
      obtain rfl | hf := hf
      · refine .inr ⟨?_, hne.image _⟩
        rw [← Finset.insert_erase h, ← hs', Finset.image_empty, insert_empty_eq]
      · exact .inl ⟨f, (hN f).2 ⟨hf, hsB h⟩, hs'⟩
    · rw [Finset.erase_eq_of_notMem h] at hs'
      obtain rfl | hf := hf
      · exact absurd hs' hs.ne_empty.symm
      · exact .inl ⟨f, hf, hs'⟩
  · have key {f : Finset V} (hf : f ∈ L.faces) {s : Finset (Option (Label V))}
        (hs : f.image (some ∘ baseLabel) = s.erase none) (h : none ∈ s → f ∈ B) :
        s ∈ closeUp carrier B (labelledFaces L) := by
      have hfs : f.image baseLabel = s.eraseNone := by
        rw [himg, ← Finset.image_some_eraseNone] at hs
        exact Finset.image_injective (Option.some_injective _) hs
      exact ⟨⟨f, .inr hf, hfs⟩, by rwa [← hfs, hcar]⟩
    rintro (⟨f, hf, rfl⟩ | ⟨hs, ⟨f, hf, hfs⟩ | ⟨rfl, -⟩⟩)
    · have h : none ∉ f.image (some ∘ baseLabel) := by simp
      exact ⟨(L.isRelLowerSet_faces hf).1.image _, key hf (Finset.erase_eq_of_notMem h).symm
        fun h' => absurd h' h⟩
    · exact ⟨hs, key ((hN f).1 hf).1 hfs fun _ => ((hN f).1 hf).2⟩
    · exact ⟨Finset.singleton_nonempty _, ⟨∅, .inl rfl, by simp⟩, fun _ => by simpa using h₀⟩

section Prism

variable {X : Type*} [TopologicalSpace X] {Q : TriangulationB X}

theorem image_mem_prismFaces {s : Finset (Fin Q.numVertices)} (hs : s ∈ Q.faces) :
    s.image (Fin.castAdd Q.numVertices) ∈ Q.prismFaces ∧
      s.image (Fin.natAdd Q.numVertices) ∈ Q.prismFaces := by
  have h := Q.map_castAdd_mem_prismFaces hs
  have h' := Q.map_natAdd_mem_prismFaces hs
  rw [Finset.map_eq_image] at h h'
  exact ⟨h, h'⟩

/-- The bottom and the top copy of a simplex in the prism. -/
theorem mk_mem_simplex_prismTriangulation {s : Finset (Fin Q.numVertices)} {x : X}
    (hx : x ∈ Q.simplex s) :
    (x, 0) ∈ Q.prismTriangulation.simplex (s.image (Fin.castAdd Q.numVertices)) ∧
      (x, 1) ∈ Q.prismTriangulation.simplex (s.image (Fin.natAdd Q.numVertices)) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have key {ι : Fin Q.numVertices → Fin (Q.numVertices + Q.numVertices)} (hι : Injective ι)
      (hmem : ∀ s ∈ Q.faces, s.image ι ∈ Q.prismFaces) {t : unitInterval}
      (ht : ∀ z : Q.prismComplex.stdRealization, (∀ i, z.1 (ι i) = y.1 i) →
        (∀ i, i ∉ range ι → z.1 i = 0) → Q.prismTriangulation.toHomeomorph z =
          (Q.toHomeomorph y, t)) :
      (Q.toHomeomorph y, t) ∈ Q.prismTriangulation.simplex (s.image ι) := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T := Q)
      (T' := Q.prismTriangulation) hι hmem y
    have h₁ (i) : z.1 (ι i) = y.1 i := (congrFun hz _).trans (hι.extend_apply _ _ _)
    have h₂ (i) (hi : i ∉ range ι) : z.1 i = 0 :=
      (congrFun hz _).trans (extend_apply' _ _ _ hi)
    refine ⟨z, ⟨Q.prismComplex.realization_subset_stdSimplex z.2, fun i hi => ?_⟩, ht z h₁ h₂⟩
    by_cases h : i ∈ range ι
    · obtain ⟨j, rfl⟩ := h
      exact (h₁ j).trans (hy.2 j fun hj => hi (Finset.mem_image_of_mem _ hj))
    · exact h₂ i h
  constructor
  · refine key (Fin.castAdd_injective _ _) (fun s hs => (image_mem_prismFaces hs).1)
      fun z h₁ h₂ => ?_
    have h₂ (i) := h₂ (Fin.natAdd _ i) fun ⟨j, hj⟩ => TriangulationB.castAdd_ne_natAdd j i hj
    refine Prod.ext (congrArg Q.toHomeomorph (Subtype.ext (funext fun i => ?_)))
      (Subtype.ext (show TriangulationB.prismHeight z.1 = 0 from
        Finset.sum_eq_zero fun i _ => h₂ i))
    exact (congrArg₂ (· + ·) (h₁ i) (h₂ i)).trans (add_zero _)
  · refine key (Fin.natAdd_injective _ _) (fun s hs => (image_mem_prismFaces hs).2)
      fun z h₁ h₂ => ?_
    have h₂ (i) := h₂ (Fin.castAdd _ i) fun ⟨j, hj⟩ => TriangulationB.castAdd_ne_natAdd i j hj.symm
    refine Prod.ext (congrArg Q.toHomeomorph (Subtype.ext (funext fun i => ?_)))
      (Subtype.ext ((Finset.sum_congr rfl fun i _ => h₁ i).trans
        (Q.complex.realization_subset_stdSimplex y.2).2))
    exact (congrArg₂ (· + ·) (h₂ i) (h₁ i)).trans (zero_add _)

theorem closure_inside_subset (s : Finset (Fin Q.numVertices)) :
    closure (Q.inside s) ⊆ Q.simplex s := by
  refine closure_minimal (fun x hx => ⟨Q.toHomeomorph.symm x,
    ⟨Q.complex.realization_subset_stdSimplex (Q.toHomeomorph.symm x).2,
      fun i hi => by_contra fun h => hi ((hx i).1 h)⟩, Q.toHomeomorph.apply_symm_apply x⟩)
    (Q.toHomeomorph.isClosed_image.2 ?_)
  exact (AbstractSimplicialComplex.isClosed_closedFace s).preimage continuous_subtype_val

end Prism

section

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {S : Type s} [TopologicalSpace S] [T2Space S] [Nonempty S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The prism over a triangulated closed surface** consists of the cells of a decomposed cylinder
with the operator of the cylinder as its state sum. -/
theorem hasCylinder_prism {Q : TriangulationB S} (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph)
    {B : Set (Finset (Fin Q.prismTriangulation.numVertices))} (hB : IsLowerSet B) (h₀ : ∅ ∈ B)
    (hB' : ∀ s ∈ Q.prismTriangulation.faces, s ∈ B ↔
      (∃ a ∈ Q.faces, a.image (Fin.castAdd Q.numVertices) = s) ∨
        ∃ a ∈ Q.faces, a.image (Fin.natAdd Q.numVertices) = s) :
    HasCylinder Q.prismTriangulation none (fun x => x.elim ∅ carrier)
      (fun X : DecomposedCylinder σ => IsCylinderSum r Dg X.source X.target X.cobordism)
      (generated (closeUp carrier B (labelledFaces Q.prismTriangulation.complex))) := by
  obtain ⟨P, D, Δ, h, hv⟩ := exists_isSimplicial σ hQ (Empty.elim : Empty → Fin Q.numVertices)
  obtain ⟨O, hO, hP⟩ := DiscClosure.exists_isOrientation_stair D
  obtain ⟨R, hs, ht⟩ := exists_relativeComplex_stair (K := Q.complex)
    Q.isClosedManifold_stdRealization D hO hP
  obtain ⟨τ, hτ, hτ', hc⟩ := exists_stairEquiv Q.complex
  let e (x : Fin (collapseCount (∅ : Finset (Fin Q.numVertices)))) :
      Option (Label (Fin (Q.numVertices + Q.numVertices))) := some (baseLabel (τ.symm x))
  have he : Injective e :=
    (Option.some_injective _).comp (baseLabel_injective.comp τ.symm.injective)
  obtain ⟨hK, O', hO', κ, out, hd, hends⟩ := R.exists_isSingularManifold he
    (p := none) fun _ => Option.some_ne_none _
  have heb (a) : e (R.source a) = some (baseLabel (Fin.castAdd _ a)) := by
    simp only [e, hs, ← hτ, Equiv.symm_apply_apply]
  have het (a) : e (R.target a) = some (baseLabel (Fin.natAdd _ a)) := by
    simp only [e, ht, ← hτ', Equiv.symm_apply_apply]
  -- the complex of the cobordism in labels
  have key : ((collapsePre ∅ Q.complex.toPreAbstractSimplicialComplex).map e).coneCompletion
      ((Q.complex.toPreAbstractSimplicialComplex.map R.source ⊔
        Q.complex.toPreAbstractSimplicialComplex.map R.target).map e) none =
      generated (closeUp carrier B (labelledFaces Q.prismTriangulation.complex)) := by
    let N : PreAbstractSimplicialComplex (Fin Q.prismTriangulation.numVertices) :=
      Q.complex.toPreAbstractSimplicialComplex.map (Fin.castAdd Q.numVertices) ⊔
        Q.complex.toPreAbstractSimplicialComplex.map (Fin.natAdd Q.numVertices)
    have hN (s) : s ∈ N.faces ↔ s ∈ Q.prismTriangulation.complex.faces ∧ s ∈ B := by
      refine ⟨fun hs => ?_, fun hs => (hB' s hs.1).1 hs.2⟩
      have hs' : s ∈ Q.prismTriangulation.faces := by
        obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hs
        exacts [(image_mem_prismFaces ha).1, (image_mem_prismFaces ha).2]
      exact ⟨hs', (hB' s hs').2 hs⟩
    have hne : N.faces.Nonempty := by
      obtain ⟨s, hs, -⟩ := Q.exists_mem_inside (Classical.arbitrary S)
      exact ⟨_, .inl ⟨s, hs, rfl⟩⟩
    refine (congrArg₂ (coneCompletion · · none) ?_ ?_).trans
      (generated_closeUp_labelledFaces hB h₀ hN hne).symm
    · have hm : collapsePre ∅ Q.complex.toPreAbstractSimplicialComplex =
          Q.prismComplex.toPreAbstractSimplicialComplex.map τ := by
        refine PreAbstractSimplicialComplex.ext (Set.ext fun s => (hc s).trans ⟨fun h => ?_, ?_⟩)
        · exact ⟨_, h, by simp [Finset.map_eq_image, Finset.image_image]⟩
        · rintro ⟨f, hf, rfl⟩
          have hf' : (f.image τ).map τ.symm.toEmbedding = f := by
            simp [Finset.map_eq_image, Finset.image_image]
          exact hf'.symm ▸ hf
      refine ((congrArg (·.map e) hm).trans (map_map_comp _ τ e)).trans
        (congrArg (Q.prismComplex.toPreAbstractSimplicialComplex.map ·) (funext fun x => ?_))
      exact congrArg (fun x => some (baseLabel x)) (τ.symm_apply_apply x)
    · have hm {f : Fin Q.numVertices → Fin (collapseCount (∅ : Finset (Fin Q.numVertices)))}
          {g : Fin Q.numVertices → Fin (Q.numVertices + Q.numVertices)}
          (h : ∀ a, e (f a) = some (baseLabel (g a))) :
          ((Q.complex.toPreAbstractSimplicialComplex.map f).map e).faces =
            ((Q.complex.toPreAbstractSimplicialComplex.map g).map (some ∘ baseLabel)).faces :=
        congrArg _ ((map_map_comp _ f e).trans ((congrArg _ (funext h)).trans
          (map_map_comp _ g (some ∘ baseLabel)).symm))
      exact PreAbstractSimplicialComplex.ext ((Set.image_union _ _ _).trans
        ((congrArg₂ (· ∪ ·) (hm heb) (hm het)).trans (Set.image_union _ _ _).symm))
  -- the triangle to the left of a dart
  have hcell (x) : Δ.cell (D.toMap.face x) '' unitSquare ⊆
      Q.simplex {x.1.1, x.1.2, (nextDart D.toMap x).1.2} := by
    rw [cell_image_eq_closure, (h.cell_image_eq x).2, hv, hv, hv]
    exact closure_inside_subset _
  have hu (f : Fin Q.numVertices → Fin (Q.numVertices + Q.numVertices)) (a b c) :
      ({a, b, c} : Finset (Fin Q.numVertices)).image f = {f a} ∪ {f b} ∪ {f c} := by
    ext
    simp
  let car (t : Option (Label (Fin (Q.numVertices + Q.numVertices))) × Option (Label _) ×
      Option (Label _)) : Finset (Fin (Q.numVertices + Q.numVertices)) :=
    t.1.elim ∅ carrier ∪ t.2.1.elim ∅ carrier ∪ t.2.2.elim ∅ carrier
  have hsource (x : Q.complex.Dart) : (((hO'.isPositiveOrder hK).darts none).flip
      (out (.inl x))).1 = (some (baseLabel (Fin.castAdd _ x.1.1)),
        some (baseLabel (Fin.castAdd _ x.1.2)),
        some (baseLabel (Fin.castAdd _ (nextDart D.toMap x).1.2))) := by
    have h (y) := congrArg Subtype.val (hd.flip_out (.inl y))
    have h₂ (y) := (congrArg (·.2.1) (h y)).trans ((hends (.inl (D.toMap.flip y))).2.trans (heb _))
    exact Prod.ext ((congrArg (·.1) (h x)).trans ((hends (.inl (D.toMap.flip x))).1.trans (heb _)))
      (Prod.ext (h₂ x) ((congrArg (·.1.2.1) (hd.hasEnds.isEnd_inl.step_apply x)).symm.trans
        (h₂ (nextDart D.toMap x))))
  have htarget (x : Q.complex.Dart) : (out (.inr x)).1 = (some (baseLabel (Fin.natAdd _ x.1.2)),
        some (baseLabel (Fin.natAdd _ x.1.1)),
        some (baseLabel (Fin.natAdd _ (nextDart D.toMap x).1.2))) := by
    have h₁ (y) := (hends (.inr y)).1.trans (het _)
    exact Prod.ext (h₁ x) (Prod.ext ((hends (.inr x)).2.trans (het _))
      ((congrArg (·.1.2.2) (hd.step_out (.inr x))).symm.trans (h₁ (nextDart D.toMap x))))
  refine (congrArg (HasCylinder _ _ _ _) key).mp (hasCylinder_iff.2 ⟨O', hK, hO',
    ⟨Δ, Δ, R.toCobordism⟩, ⟨κ, out, hd, ?_, ?_⟩, D.orientation, D.orientation, _,
    .product Δ _, isOperator_stair k r Dg R hs ht⟩)
  · rintro x _ ⟨z, hz, rfl⟩
    exact (congrArg (fun t => (z, 0) ∈ Q.prismTriangulation.simplex (car t)) (hsource x)).mpr
      ((congrArg (fun s => (z, 0) ∈ Q.prismTriangulation.simplex s) (hu _ _ _ _)).mp
        (mk_mem_simplex_prismTriangulation (hcell x hz)).1)
  · rintro x _ ⟨z, hz, rfl⟩
    exact (congrArg (fun t => (z, 1) ∈ Q.prismTriangulation.simplex (car t)) (htarget x)).mpr
      ((congrArg (fun s => (z, 1) ∈ Q.prismTriangulation.simplex s) (hu _ _ _ _)).mp
        (mk_mem_simplex_prismTriangulation (Finset.insert_comm x.1.1 x.1.2 _ ▸ hcell x hz)).2)

end

end TuraevViro
