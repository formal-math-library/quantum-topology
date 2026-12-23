/-
Descriptions of hierarchies, built one cut at a time.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Manifold3.Hierarchy
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation

/-!
# Descriptions of hierarchies, cut by cut

A description of a hierarchy of the space of a list, preceded by a witness surface of another
list recorded there whose cut manifold has that space, describes a hierarchy of the other space;
a list whose components are balls describes itself.

## Main results

* `NormalSurfaces.Haken.isListedVia_ofHomeomorph_usedComplex`.
* `NormalSurfaces.Haken.isHierarchyDescription_nil`.
* `NormalSurfaces.Haken.isHierarchyDescription_cons`.
-/

open Set Metric Topology Manifold3

namespace NormalSurfaces.Haken

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The complex on the used labels is written by its list, the vertices carrying their labels. -/
theorem isListedVia_ofHomeomorph_usedComplex (c : ℕ × List (List ℕ))
    (e : (usedComplex c).stdRealization ≃ₜ X) :
    (TriangulationB.ofHomeomorph (usedComplex c) e).IsListedVia c fun i => (labelAt i : ℕ) := by
  refine ⟨fun i j h => strictMono_labelAt h, fun i => Nat.lt_succ_iff.1 (labelAt i).isLt,
    fun l hl a ha hle => ?_, fun s => ?_⟩
  · obtain ⟨i, hi⟩ := exists_labelAt_eq (v := ⟨a, Nat.lt_succ_of_le hle⟩) hl ha
    exact ⟨i, congrArg Fin.val hi⟩
  · refine and_congr Iff.rfl (exists_congr fun l => and_congr Iff.rfl ?_)
    simp [Finset.subset_iff, memberNumbers]

/-- A set carried by a homeomorphism has the images of its pieces as pieces. -/
theorem pieces_image_homeomorph (e : X ≃ₜ Y) (A : Set X) :
    TriangulationB.pieces (e '' A) = (e '' ·) '' TriangulationB.pieces A := by
  ext C
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, e.image_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, mem_image_of_mem e hx, e.image_connectedComponentIn hx⟩

/-- A triangulation carried by a homeomorphism is written by the same list, and records the image
of a surface that it records. -/
theorem map_triangulation (e : X ≃ₜ Y) {T : TriangulationB X} {c : ℕ × List (List ℕ)}
    {ι : Fin T.numVertices → ℕ} (hι : T.IsListedVia c ι) :
    ({ T with toHomeomorph := T.toHomeomorph.trans e } : TriangulationB Y).IsListedVia c ι ∧
      ∀ w (S : Set X), IsRecordedBy T ι w S →
        IsRecordedBy ({ T with toHomeomorph := T.toHomeomorph.trans e } : TriangulationB Y) ι w
          (e '' S) := by
  refine ⟨hι, fun w S hS => ?_⟩
  obtain ⟨⟨hprop, hsub, hdisc⟩, hcount⟩ := hS
  let T' : TriangulationB Y := { T with toHomeomorph := T.toHomeomorph.trans e }
  have hsim : ∀ t, T'.simplex t = e '' T.simplex t := fun t => image_comp e T.toHomeomorph _
  have hpc : ∀ t, TriangulationB.pieces (e '' S ∩ T'.simplex t) =
      (e '' ·) '' TriangulationB.pieces (S ∩ T.simplex t) := fun t => by
    rw [hsim, ← image_inter e.injective, pieces_image_homeomorph]
  have hel : ∀ s k δ, T.IsElementaryDisc s k δ ↔ T'.IsElementaryDisc s k (e '' δ) := fun s k δ =>
    exists_congr fun φ => exists_congr fun a => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        ((image_eq_image e.injective).symm.trans
          (Iff.of_eq (congrArg (e '' δ = ·) (image_comp e T.toHomeomorph _).symm)))))))
  refine ⟨⟨hprop.image e, ?_, fun s => ⟨?_, fun δ hδ => ?_⟩⟩, fun s k => ?_⟩
  · refine (image_mono hsub).trans (subset_of_eq ?_)
    rw [image_iUnion]
    exact iUnion_congr fun s => (hsim s.1).symm
  · exact (hpc s.1).symm ▸ (hdisc s).1.image _
  · rw [hpc] at hδ
    obtain ⟨δ, hδ, rfl⟩ := hδ
    obtain ⟨k, hk⟩ := (hdisc s).2 δ hδ
    exact ⟨k, (hel s k δ).1 hk⟩
  · refine Eq.trans ?_ (hcount s k)
    change {δ | δ ∈ TriangulationB.pieces (e '' S ∩ T'.simplex s.1) ∧
      T'.IsElementaryDisc s k δ}.ncard = _
    rw [hpc, show {δ | δ ∈ (e '' ·) '' TriangulationB.pieces (S ∩ T.simplex s.1) ∧
        T'.IsElementaryDisc s k δ} = (e '' ·) ''
          {δ | δ ∈ TriangulationB.pieces (S ∩ T.simplex s.1) ∧
        T.IsElementaryDisc s k δ} by
      ext δ
      exact ⟨fun ⟨⟨γ, hγ, hδ⟩, hk⟩ => ⟨γ, ⟨hγ, (hel s k γ).2 (by subst hδ; exact hk)⟩, hδ⟩,
        fun ⟨γ, ⟨hγ, hk⟩, hδ⟩ => ⟨⟨γ, hγ, hδ⟩, hδ ▸ (hel s k γ).1 hk⟩⟩]
    exact ncard_image_of_injective _ (image_injective.2 e.injective)

/-- **A list whose components are balls** describes itself. -/
theorem isHierarchyDescription_nil {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (ho : Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)))
    (h : ∀ x : tetrahedraSpace c,
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsHierarchyDescription c ([c], [], []) := by
  refine ⟨0, fun _ => univ, Fin.elim0,
    ⟨⟨NormalSurfaces.compactSpace_tetrahedraSpace, hM, ho⟩, rfl, fun i => i.elim0, fun x _ => ?_⟩,
    fun _ => c, fun _ => (Homeomorph.Set.univ _).symm, by simp, rfl, rfl,
    ⟨rfl, fun _ => HEq.rfl⟩, fun i => i.elim0⟩
  rw [connectedComponentIn_univ]
  exact h x

/-- **One more cut in front.**  A witness surface of the space of `c`, recorded there, with a cut
manifold homeomorphic to the space of `d` by a recorded map, prolongs a description of a hierarchy of
the latter to one of the former. -/
theorem isHierarchyDescription_cons {c d : ℕ × List (List ℕ)} {S Z : Set (tetrahedraSpace c)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (ho : Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)))
    (hS : IsTopologicalHaken.IsWitness S) {w : List (List ℕ × ℕ × ℕ)} (hw : IsRecordedIn c w S)
    (hZ : IsCutAlong S Z) (e : tetrahedraSpace d ≃ₜ Z)
    {m : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    (hm : IsRecordedMap m fun x => (e x : tetrahedraSpace c))
    {cs : List (ℕ × List (List ℕ))} {ws : List (List (List ℕ × ℕ × ℕ))}
    {ms : List (List (List ℕ) × List (List ℕ) × List (List ℕ))}
    (h : IsHierarchyDescription d (cs, ws, ms)) :
    IsHierarchyDescription c (c :: cs, w :: ws, m :: ms) := by
  obtain ⟨n, X, Sf, ⟨-, h0, hstep, hball⟩, df, ef, hcs, hws, hms, ⟨rfl, hid⟩, hrec⟩ := h
  let f : tetrahedraSpace (df 0) → tetrahedraSpace c := fun x => (e x : tetrahedraSpace c)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfZ : f '' univ = Z := by
    rw [image_univ]
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let Xc : Fin (n + 2) → Set (tetrahedraSpace c) := Fin.cons univ fun i => f '' X i
  let Sc : Fin (n + 1) → Set (tetrahedraSpace c) := Fin.cons S fun i => f '' Sf i
  let dc : Fin (n + 2) → ℕ × List (List ℕ) := Fin.cons c df
  let E : ∀ i, X i ≃ₜ Xc i.succ := fun i => hf.homeomorphImage (X i)
  let ec : ∀ i, tetrahedraSpace (dc i) ≃ₜ Xc i :=
    Fin.cases (Homeomorph.Set.univ _).symm fun i => (ef i).trans (E i)
  have hE : ∀ i (A : Set (tetrahedraSpace (df 0))), A ⊆ X i →
      E i '' (Subtype.val ⁻¹' A) = Subtype.val ⁻¹' (f '' A) := fun i A hA => by
    ext p
    exact ⟨fun ⟨q, hq, hp⟩ => ⟨q, hq, congrArg Subtype.val hp⟩, fun ⟨a, ha, hp⟩ =>
      ⟨⟨a, hA ha⟩, ha, Subtype.ext hp⟩⟩
  have hval : ∀ A : Set (tetrahedraSpace c), (Homeomorph.Set.univ _).symm '' A =
      (Subtype.val ⁻¹' A : Set (univ : Set (tetrahedraSpace c))) := fun A => by
    ext p
    exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq, fun hp => ⟨p.1, hp, rfl⟩⟩
  refine ⟨n + 1, Xc, Sc,
    ⟨⟨NormalSurfaces.compactSpace_tetrahedraSpace, hM, ho⟩, rfl, fun i => ?_, fun z hz => ?_⟩, dc, ec,
    by simpa [dc, List.ofFn_succ] using hcs, by simpa using hws, by simpa using hms,
    ⟨rfl, fun _ => HEq.rfl⟩, fun i => ?_⟩
  · induction i using Fin.cases
    case zero =>
      refine ⟨subset_univ _, subset_univ _, ?_, hval S ▸
        ⟨hS.1.image_homeomorph _, hS.2.1.image_homeomorph _, hS.2.2.image _⟩, ?_⟩
      · obtain ⟨T, ι, -, -, hw⟩ := hw
        exact hw.1.1.1
      · change IsCutAlong (Subtype.val ⁻¹' S : Set (univ : Set (tetrahedraSpace c)))
          (Subtype.val ⁻¹' (f '' X 0))
        rw [h0, hfZ, ← hval S, ← hval Z]
        exact TorusFamily.isCutAlong_image _ hZ
    case succ i =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hstep i
      change f '' Sf i ⊆ f '' X i.castSucc ∧ f '' X i.succ ⊆ f '' X i.castSucc ∧
        IsCompact (f '' Sf i) ∧
        IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' (f '' Sf i) : Set (Xc i.castSucc.succ)) ∧
        IsCutAlong (Subtype.val ⁻¹' (f '' Sf i) : Set (Xc i.castSucc.succ))
          (Subtype.val ⁻¹' (f '' X i.succ))
      rw [← hE _ _ h1, ← hE _ _ h2]
      exact ⟨image_mono h1, image_mono h2, h3.image hf.continuous,
        ⟨h4.1.image_homeomorph _, h4.2.1.image_homeomorph _, h4.2.2.image _⟩,
        TorusFamily.isCutAlong_image _ h5⟩
  · rw [← Fin.succ_last] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    change x ∈ X (Fin.last n) at hx
    change Nonempty (connectedComponentIn (f '' X (Fin.last n)) (f x) ≃ₜ _)
    rw [← Manifold3.image_connectedComponentIn_of_isEmbedding hf hx]
    exact (hball x hx).map (hf.homeomorphImage _).symm.trans
  · induction i using Fin.cases
    case zero =>
      refine ⟨fun w' hw' => ?_, fun m' hm' => ?_⟩
      · obtain rfl : w = w' := by simpa using hw'
        exact hw
      · obtain rfl : m = m' := by simpa using hm'
        exact ⟨f, hm, fun x => congrArg f (eq_of_heq (hid x)).symm⟩
    case succ i =>
      obtain ⟨h1, h2⟩ := hrec i
      refine ⟨fun w' hw' => ?_, fun m' hm' => ?_⟩
      · have hset : {x | (ec i.castSucc.succ x : tetrahedraSpace c) ∈ f '' Sf i} =
            {x | (ef i.castSucc x : tetrahedraSpace (df 0)) ∈ Sf i} :=
          ext fun x => hf.injective.mem_set_image
        exact hset ▸ h1 w' (by simpa using hw')
      · obtain ⟨g, hg, hge⟩ := h2 m' (by simpa using hm')
        exact ⟨g, hg, fun x => congrArg f (hge x)⟩

end NormalSurfaces.Haken
