import Canon.Lemmas.MainEquivalence.Action.InducedSections
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FamilySections

/-!
# Operators on the sections of families of bundles with connection

Let a functor from sheaves on a product `S × V` take exterior products with a given sheaf on `S` to
exterior products.  On the values at a family of bundles over `S`, operators have finite orbits over
the functions on `S` and on a chart of `V`, if on exterior products with the induced sheaf of the
chart they act through endomorphisms of this sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_family`: functors with values in modules.
* `SatakeTheory.MainEquivalence.exists_finset_of_product`: functors of exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open SatakeTheory.Tori
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {S V Y : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
  {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d) (hd' : leftFibrations (Hom.points d))
  {M : ColoursQCoh hm V} {a : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj M}
  (ha : (pullbackColourMap hm d).IsUniversalArrowTo a)
  {E E' : ColoursQCoh hm (prod S V)} [ExactPairing E E']
  (hE : toSkeleton E ∈ connectiveClasses _) (hE' : toSkeleton E' ∈ connectiveClasses _)

include hw hy hd hd' ha hE hE' in
/-- **Operators on the values at a family of bundles** have finite orbits. -/
theorem exists_finset_family {r : Set (M ⟶ M)}
    (hr : ∀ f : End (𝟙_ (ColoursQCoh hm Y)), ∃ g ∈ r, f ≫ a = a ≫ (pullbackColourMap hm d).map g)
    {D : Type*} [Ring D] {h : ColoursQCoh hm (prod S V) ⥤ ModuleCat D} [h.Additive]
    {N : Set (h.obj ((pullbackColourMap hm (prod.snd S V)).obj M))}
    (hN : ∀ n, n ∈ AddSubgroup.closure {z | ∃ g : M ⟶ M, ∃ n ∈ N,
      z = (h.map ((pullbackColourMap hm (prod.snd S V)).map g)).hom n})
    {e : (pullbackColourMap hm (prod.snd S V)).obj M ⊗ E ⟶ E}
    (he : Function.Surjective (h.map e).hom) {B Q : Set D}
    (hB : ∀ g ∈ r, ∃ b ∈ B, ∀ n ∈ N,
      (h.map ((pullbackColourMap hm (prod.snd S V)).map g)).hom n = b • n)
    (hQ : ∀ q ∈ Q, ∃ g : M ⟶ M, ∀ n ∈ N,
      q • n = (h.map ((pullbackColourMap hm (prod.snd S V)).map g)).hom n) (x : h.obj E) :
    ∃ s : Finset (h.obj E), ∀ q ∈ Q, q • x ∈ AddSubgroup.closure {z |
      ∃ c : End (𝟙_ (ColoursQCoh hm S)), ∃ b ∈ B, ∃ y ∈ s, z = (h.map (functionScalar
        (pulledFunction (pullbackColourMap hm (prod.fst S V)) c) E)).hom (b • y)} := by
  obtain ⟨n, p, i, hp⟩ := exists_dualBasis_tensor hw hy hd hd' ha hE hE'
  obtain ⟨m, g, hg⟩ := exists_span_family hw hy hd hd' ha hE hE' hr
  let F := pullbackColourMap hm (prod.snd S V)
  have hx := mem_closure_of_dualBasis (N := N) (fun n => AddSubgroup.closure_mono
    (by rintro _ ⟨g, n, hn, rfl⟩; exact ⟨F.map g, n, hn, rfl⟩) (hN n)) hp he x
  obtain ⟨s, hs⟩ := exists_finset_of_mem_closure (R := F.map '' r)
    (A := Set.range fun c =>
      functionScalar (pulledFunction (pullbackColourMap hm (prod.fst S V)) c) E)
    (B := B) (Q := Q) (g := g)
    (fun v => AddSubgroup.closure_mono (by
      rintro _ ⟨b, hb, j, c, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, j, _, ⟨c, rfl⟩, rfl⟩) (hg v))
    (by rintro _ ⟨g, hg, rfl⟩; exact hB g hg)
    (fun q hq => (hQ q hq).elim fun g hg => ⟨F.map g, hg⟩) hx
  refine ⟨s, fun q hq => AddSubgroup.closure_mono ?_ (hs q hq)⟩
  rintro _ ⟨_, ⟨c, rfl⟩, b, hb, y, hy, rfl⟩
  exact ⟨c, b, hb, y, hy, rfl⟩

variable {P : Type*} [Category* P] [Preadditive P] [MonoidalCategory P] {D : Type*} [Ring D]
  {H : P ⥤ ModuleCat D} [H.Additive] {Θ : ColoursQCoh hm V ⥤ P} [Θ.Monoidal]
  {G : ColoursQCoh hm (prod S V) ⥤ P} [G.Additive] {A K : P}
  (α : pullbackColourMap hm (prod.snd S V) ⋙ G ≅ Θ ⋙ tensorLeft A)
  (β : pullbackColourMap hm (prod.snd S V) ⋙ tensorRight E ⋙ G ≅ Θ ⋙ tensorLeft K)

include hw hy hd hd' ha hE hE' α β in
/-- **Operators on the values of a functor of exterior products** have finite orbits on the values
at a family of bundles. -/
theorem exists_finset_of_product {r : Set (M ⟶ M)}
    (hr : ∀ f : End (𝟙_ (ColoursQCoh hm Y)), ∃ g ∈ r, f ≫ a = a ≫ (pullbackColourMap hm d).map g)
    {e : M ⟶ 𝟙_ _} (he : IsIso (a ≫ (pullbackColourMap hm d).map e))
    {F : P} (hF : ∀ (L : P) (x : H.obj L), ∃ (f : F ⟶ L) (y : H.obj F), (H.map f).hom y = x)
    {F₀ : P} (i : F ≅ F₀ ⊗ Θ.obj M) {N : Set (H.obj (A ⊗ Θ.obj M))}
    (hN : ∀ n, n ∈ AddSubgroup.closure {z | ∃ g : M ⟶ M, ∃ n ∈ N, z = (H.map (A ◁ Θ.map g)).hom n})
    {B Q : Set D} (hB : ∀ g ∈ r, ∃ b ∈ B, ∀ n ∈ N, (H.map (A ◁ Θ.map g)).hom n = b • n)
    (hQ : ∀ q ∈ Q, ∃ g : M ⟶ M, ∀ n ∈ N, q • n = (H.map (A ◁ Θ.map g)).hom n)
    (x : H.obj (G.obj E)) :
    ∃ s : Finset (H.obj (G.obj E)), ∀ q ∈ Q, q • x ∈ AddSubgroup.closure {z |
      ∃ c : End (𝟙_ (ColoursQCoh hm S)), ∃ b ∈ B, ∃ y ∈ s, z = (H.map (G.map (functionScalar
        (pulledFunction (pullbackColourMap hm (prod.fst S V)) c) E))).hom (b • y)} := by
  let p := pullbackColourMap hm (prod.snd S V)
  obtain ⟨s, hs⟩ := exists_section_of_isUniversalArrowTo ha he
  -- the values at the induced sheaf
  let t := (H.mapIso (α.app M)).toLinearEquiv
  have ht (g : M ⟶ M) (n) :
      t ((H.map (G.map (p.map g))).hom n) = (H.map (A ◁ Θ.map g)).hom (t n) := by
    have h := congrArg (fun f => (H.map f).hom n) (α.hom.naturality g)
    simpa [t] using h
  have ht' (g : M ⟶ M) (n) :
      (H.map (G.map (p.map g))).hom n = t.symm ((H.map (A ◁ Θ.map g)).hom (t n)) := by
    rw [← ht, t.symm_apply_apply]
  refine exists_finset_family hw hy hd hd' ha hE hE' hr (h := G ⋙ H) (N := t ⁻¹' N)
    (e := p.map e ▷ E ≫ η p ▷ E ≫ (λ_ E).hom) (fun n => ?_) ?_ (fun g hg => ?_) (fun q hq => ?_) x
  · have h := AddSubgroup.mem_map_of_mem t.symm.toAddEquiv.toAddMonoidHom (hN (t n))
    rw [AddMonoidHom.map_closure, show t.symm.toAddEquiv.toAddMonoidHom (t n) = n from
      t.symm_apply_apply n] at h
    refine AddSubgroup.closure_mono ?_ h
    rintro _ ⟨_, ⟨g, n, hn, rfl⟩, rfl⟩
    refine ⟨g, t.symm n, Set.mem_preimage.2 ((t.apply_symm_apply n).symm ▸ hn), ?_⟩
    refine Eq.trans ?_ (ht' g _).symm
    rw [t.apply_symm_apply]
    rfl
  · exact surjective_map_whiskerRight hs i hF β
  · obtain ⟨b, hb, h⟩ := hB g hg
    refine ⟨b, hb, fun n hn => ?_⟩
    exact (ht' g n).trans (by rw [h _ hn, map_smul, t.symm_apply_apply])
  · obtain ⟨g, h⟩ := hQ q hq
    exact ⟨g, fun n hn => ((ht' g n).trans (by rw [← h _ hn, map_smul, t.symm_apply_apply])).symm⟩

end SatakeTheory.MainEquivalence
