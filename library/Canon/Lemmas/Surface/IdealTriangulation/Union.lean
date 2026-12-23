/-
Smooth ideal triangulations of open subsets and of surfaces made of disjoint open pieces.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph

/-!
# Smooth ideal triangulations of a surface made of disjoint pieces

A smooth ideal triangulation is carried along a smooth orientation-preserving map face by face.
Hence, when a surface is the disjoint union of two open pieces, given as the ranges of two smooth
orientation-preserving open embeddings, smooth ideal triangulations of the two pieces give a
smooth ideal triangulation of the surface, with the faces and the edges of both.  By induction
the same holds for finitely many pairwise disjoint open subsets of a surface.  Smooth ideal
triangulations also pass between an open subset and its image under a map that is, on it, an
injective orientation-preserving local diffeomorphism.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_face_comp`: the face of a smooth ideal
  triangulation, followed by a smooth orientation-preserving map, is again a smooth positively
  oriented face.
* `Surface.IdealTriangulation.exists_isSmooth_of_isCompl`: the smooth ideal triangulation of a
  surface made of two triangulated pieces.
* `Surface.IdealTriangulation.exists_isSmooth_union`: the case of two disjoint open subsets.
* `Surface.IdealTriangulation.exists_isSmooth_iUnion`: the case of finitely many pairwise
  disjoint open subsets.
* `Surface.IdealTriangulation.exists_isSmooth_iff_of_image_eq`: an open subset and its image
  under an injective orientation-preserving local diffeomorphism have the same smooth ideal
  triangulations.
-/

open scoped Manifold ContDiff
open Set Module Topology TopologicalSpace

universe v w

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {F E F₁ E₁ F₂ E₂ : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]

/-- The face `f` of a smooth ideal triangulation of `S₁`, followed by a smooth map `j` to another
surface which preserves the orientations, satisfies the conditions that
`Surface.IdealTriangulation.IsSmooth` asks of a face: it is the restriction of a map of the plane
that is smooth on the plane triangle minus its vertices and whose differential there sends the
standard basis of the plane to a positive basis. -/
theorem IsSmooth.exists_face_comp {T₁ : IdealTriangulation S₁ F₁ E₁}
    {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} (h₁ : T₁.IsSmooth I o₁)
    {j : S₁ → S} (hj : ContMDiff I I ∞ j) (hp : o₁.Preserves o j) (hdim : finrank ℝ E' = 2)
    (f : F₁) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → S,
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = j (T₁.faceMap f ⟨planeToTriangle p, hp⟩)) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g (planeToTriangle ⁻¹' idealTriangle) ∧
      ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
        ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
          (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
            (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
          (b.reindex (finCongr hdim.symm)).orientation = o.toFun (g p) := by
  obtain ⟨hd, hf⟩ := h₁
  obtain ⟨g, hg, hsm, hb⟩ := hf f
  refine ⟨j ∘ g, fun p hp => ?_, hj.comp_contMDiffOn hsm, fun p hp' => ?_⟩
  · rw [Function.comp_apply, hg p hp]
  · obtain ⟨b, hb1, hb2⟩ := hb p hp'
    obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff o₁ o j).1 hp (g p)
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (j ∘ g)
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I I j (g p)).comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
            (planeToTriangle ⁻¹' idealTriangle) p) :=
      mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp))
        ((hsm p hp').mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp'))
    refine ⟨b.map A, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hA, hb1 i, hchain]
      rfl
    · change _ = o.toFun (j (g p))
      rw [← hAo, ← hb2, ← Basis.orientation_map]
      rfl

/-- **A surface made of two triangulated pieces.**  Let the surface `S` be the disjoint union of
the ranges of two smooth open embeddings `j₁ : S₁ → S` and `j₂ : S₂ → S` which preserve the
orientations.  Smooth ideal triangulations `T₁` of `S₁` and `T₂` of `S₂` give a smooth ideal
triangulation of `S` whose faces and edges are those of `T₁` and of `T₂`: its sides carry the
labels of `T₁` and `T₂`, and its face maps are those of `T₁` and `T₂` followed by `j₁` and
`j₂`. -/
theorem exists_isSmooth_of_isCompl {o : Manifold.Orientation I S}
    {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
    (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂) (hc : IsCompl (range j₁) (range j₂))
    (hs₁ : ContMDiff I I ∞ j₁) (hs₂ : ContMDiff I I ∞ j₂) (hp₁ : o₁.Preserves o j₁)
    (hp₂ : o₂.Preserves o j₂) {T₁ : IdealTriangulation S₁ F₁ E₁}
    {T₂ : IdealTriangulation S₂ F₂ E₂} (h₁ : T₁.IsSmooth I o₁) (h₂ : T₂.IsSmooth I o₂) :
    ∃ T : IdealTriangulation S (F₁ ⊕ F₂) (E₁ ⊕ E₂), T.IsSmooth I o ∧
      T.side = sumSide T₁.side T₂.side ∧
      (∀ f x, T.faceMap (Sum.inl f) x = j₁ (T₁.faceMap f x)) ∧
      ∀ f x, T.faceMap (Sum.inr f) x = j₂ (T₂.faceMap f x) := by
  have hinj : Function.Injective (Sum.elim j₁ j₂) := by
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (hj₁.injective hxy)
    · exact (disjoint_left.1 hc.disjoint ⟨x, rfl⟩ ⟨y, hxy.symm⟩).elim
    · exact (disjoint_left.1 hc.disjoint ⟨y, rfl⟩ ⟨x, hxy⟩).elim
    · exact congrArg Sum.inr (hj₂.injective hxy)
  have hsurj : Function.Surjective (Sum.elim j₁ j₂) := fun s => by
    have hs : s ∈ range j₁ ∪ range j₂ := hc.codisjoint.top_le trivial
    rcases hs with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  let e : S₁ ⊕ S₂ ≃ₜ S := (hj₁.sumElim hj₂ hinj).isEmbedding.toHomeomorphOfSurjective hsurj
  refine ⟨(T₁.sum T₂).congr e, ⟨h₁.1, ?_⟩, rfl, fun f x => rfl, fun f x => rfl⟩
  rintro (f | f)
  · exact h₁.exists_face_comp hs₁ hp₁ h₁.1 f
  · exact h₂.exists_face_comp hs₂ hp₂ h₁.1 f

section Opens

variable {o : Manifold.Orientation I S}

/-- **A surface made of two disjoint open pieces.**  If the open subset `U` of a surface is the
union of two disjoint open subsets `U₁` and `U₂`, then smooth ideal triangulations of `U₁` and of
`U₂`, for the restricted orientations, give a smooth ideal triangulation of `U` with the faces
and the edges of both. -/
theorem exists_isSmooth_union {U₁ U₂ U : Opens S} (hdisj : Disjoint (U₁ : Set S) U₂)
    (hU : (U : Set S) = (U₁ : Set S) ∪ U₂) {F₁ E₁ F₂ E₂ : Type*}
    {lam₁ : IdealTriangulation U₁ F₁ E₁} (h₁ : lam₁.IsSmooth I (o.restrictOpens U₁))
    {lam₂ : IdealTriangulation U₂ F₂ E₂} (h₂ : lam₂.IsSmooth I (o.restrictOpens U₂)) :
    ∃ lam : IdealTriangulation U (F₁ ⊕ F₂) (E₁ ⊕ E₂), lam.IsSmooth I (o.restrictOpens U) := by
  have hle₁ : U₁ ≤ U := fun x hx => by
    have h : x ∈ (U : Set S) := hU ▸ Or.inl hx
    exact h
  have hle₂ : U₂ ≤ U := fun x hx => by
    have h : x ∈ (U : Set S) := hU ▸ Or.inr hx
    exact h
  have hemb : ∀ {V : Opens S} (hle : V ≤ U), IsOpenEmbedding (Opens.inclusion hle) :=
    fun {V} hle => IsOpenEmbedding.of_comp _ U.isOpenEmbedding' V.isOpenEmbedding'
  have hpres : ∀ {V : Opens S} (hle : V ≤ U),
      (o.restrictOpens V).Preserves (o.restrictOpens U) (Opens.inclusion hle) := fun {V} hle =>
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
      (fun v => (contMDiff_inclusion (n := ∞) hle).mdifferentiableAt (by simp))
      (fun x _ => mdifferentiableAt_id) fun x _ => Manifold.Orientation.Preserves.id o x
  have hc : IsCompl (range (Opens.inclusion hle₁)) (range (Opens.inclusion hle₂)) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩
    · rintro x ⟨y, rfl⟩ ⟨z, hz⟩
      have hzy : (z : S) = y := congrArg (Subtype.val : U → S) hz
      exact disjoint_left.1 hdisj y.2 (hzy ▸ z.2)
    · have hx : (x : S) ∈ (U₁ : Set S) ∪ U₂ := hU ▸ x.2
      rcases hx with hx | hx
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨lam, hlam, -⟩ := exists_isSmooth_of_isCompl (hemb hle₁) (hemb hle₂) hc
    (contMDiff_inclusion hle₁) (contMDiff_inclusion hle₂) (hpres hle₁) (hpres hle₂) h₁ h₂
  exact ⟨lam, hlam⟩

/-- An empty surface has a smooth ideal triangulation: the one without faces. -/
theorem exists_isSmooth_of_isEmpty [IsEmpty S] (hdim : finrank ℝ E' = 2)
    (o : Manifold.Orientation I S) :
    ∃ lam : IdealTriangulation S PEmpty.{v + 1} PEmpty.{w + 1}, lam.IsSmooth I o := by
  have : IsEmpty
      (IdealRealization (fun f : PEmpty.{v + 1} => f.elim : _ → Fin 3 → PEmpty.{w + 1})) :=
    ⟨fun z => by
      obtain ⟨f, -⟩ := IdealRealization.exists_rep z
      exact f.elim⟩
  exact ⟨⟨fun f => f.elim, inferInstance, fun e => e.elim, fun p => p.1.elim, Homeomorph.empty⟩,
    hdim, fun f => f.elim⟩

/-- **A surface made of finitely many disjoint open pieces.**  If the open subset `U` of a
surface is the union of finitely many pairwise disjoint open subsets, each with a smooth ideal
triangulation for the restricted orientation, then `U` has a smooth ideal triangulation. -/
theorem exists_isSmooth_iUnion (hdim : finrank ℝ E' = 2) {ι : Type*} [Finite ι]
    (V : ι → Opens S) (hV : Pairwise (Function.onFun Disjoint fun i => (V i : Set S)))
    (U : Opens S) (hU : (U : Set S) = ⋃ i, (V i : Set S))
    (h : ∀ i, ∃ (F : Type v) (E : Type w) (lam : IdealTriangulation (V i) F E),
      lam.IsSmooth I (o.restrictOpens (V i))) :
    ∃ (F : Type v) (E : Type w) (lam : IdealTriangulation U F E),
      lam.IsSmooth I (o.restrictOpens U) := by
  revert V U
  refine Finite.induction_empty_option (P := fun ι => ∀ V : ι → Opens S,
    Pairwise (Function.onFun Disjoint fun i => (V i : Set S)) → ∀ U : Opens S,
    (U : Set S) = ⋃ i, (V i : Set S) →
    (∀ i, ∃ (F : Type v) (E : Type w) (lam : IdealTriangulation (V i) F E),
      lam.IsSmooth I (o.restrictOpens (V i))) →
    ∃ (F : Type v) (E : Type w) (lam : IdealTriangulation U F E),
      lam.IsSmooth I (o.restrictOpens U)) ?_ ?_ ?_ ι
  · intro α β e ih V hV U hU h
    refine ih (V ∘ e) (hV.comp_of_injective e.injective) U ?_ fun a => h (e a)
    rw [hU]
    exact (e.surjective.iUnion_comp fun i => (V i : Set S)).symm
  · intro V hV U hU h
    have : IsEmpty U := ⟨fun x => by
      have hx : (x : S) ∈ (U : Set S) := x.2
      rw [hU, iUnion_of_empty] at hx
      exact hx⟩
    obtain ⟨lam, hlam⟩ : ∃ lam : IdealTriangulation U PEmpty.{v + 1} PEmpty.{w + 1},
        lam.IsSmooth I (o.restrictOpens U) := exists_isSmooth_of_isEmpty hdim _
    exact ⟨_, _, lam, hlam⟩
  · intro α _ ih V hV U hU h
    let U' : Opens S := ⨆ a, V (some a)
    have hU' : (U' : Set S) = ⋃ a, (V (some a) : Set S) := Opens.coe_iSup _
    obtain ⟨F₂, E₂, lam₂, h₂⟩ := ih (fun a => V (some a))
      (hV.comp_of_injective (Option.some_injective α)) U' hU' fun a => h (some a)
    obtain ⟨F₁, E₁, lam₁, h₁⟩ := h none
    have hdisj : Disjoint (V none : Set S) U' := by
      rw [hU']
      exact disjoint_iUnion_right.2 fun a => hV (Option.some_ne_none a).symm
    have hUU : (U : Set S) = (V none : Set S) ∪ U' := by
      rw [hU, hU', iUnion_option]
    obtain ⟨lam, hlam⟩ := exists_isSmooth_union hdisj hUU h₁ h₂
    exact ⟨_, _, lam, hlam⟩

end Opens

section Transport

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I N}

/-- Let `j` be a map of oriented surfaces which, on the open subset `V`, is injective and an
orientation-preserving local diffeomorphism, and let `U` be the image of `V`.  Then a smooth
ideal triangulation of `V` gives one of `U`, and one of `U` gives one of `V`, with the same
faces and edges, for the restricted orientations. -/
theorem exists_isSmooth_iff_of_image_eq {j : S → N} {V : Opens S}
    {U : Opens N} (hj : ∀ x ∈ V, IsLocalDiffeomorphAt I I ∞ j x) (hinj : InjOn j V)
    (himg : j '' V = U) (hjo : ∀ x ∈ V, o.PreservesAt o' j x) :
    (∃ lam : IdealTriangulation V F E, lam.IsSmooth I (o.restrictOpens V)) ↔
      ∃ lam : IdealTriangulation U F E, lam.IsSmooth I (o'.restrictOpens U) := by
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens hj hinj himg
  have hp : (o.restrictOpens V).Preserves (o'.restrictOpens U) Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.contMDiff.mdifferentiableAt (by simp))
      (fun x hx => (hj x hx).mdifferentiableAt (by simp)) hjo
  have hp' : (o'.restrictOpens U).Preserves (o.restrictOpens V) Φ.symm :=
    hp.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
      (Φ.symm.contMDiff.mdifferentiable (by simp))
  exact ⟨fun ⟨lam, h⟩ => ⟨_, h.congr_diffeomorph Φ hp⟩,
    fun ⟨lam, h⟩ => ⟨_, h.congr_diffeomorph Φ.symm hp'⟩⟩

end Transport

end IdealTriangulation

end Surface
