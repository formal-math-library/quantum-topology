/-
A triangulated cylinder has the properties that moves carry over to its triangulation.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.EndLabels
import Canon.Lemmas.TuraevViro.CylinderCells.EndNames
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.FreeTriangles
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Linked

/-!
# The cylinders with the cells of a triangulation

A decomposed cylinder with the cells of a triangulation `T`, the ends of which are carried by `T`,
differs from a cylinder that is triangulated by `T` in the names of its darts and the speed of its
paths alone.  So the two have the same properties among those that are kept by the moves of Balsam
and Kirillov.

## Main results

* `TuraevViro.IsCylinderTriangulation.exists_hasDarts`: the darts of a triangulated cylinder.
* `TuraevViro.IsCylinderTriangulation.of_hasCylinder`,
  `TuraevViro.IsCylinderTriangulation.of_hasCylinder_closeUp`: its properties.
-/

namespace TuraevViro

open BordismPresentation.StringNet BordismPresentation.StringNets Canon.Stellar DecomposedCylinder
  Equiv Function PreAbstractSimplicialComplex Set
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)} {X Y : DecomposedCylinder σ}

/-- The triangles on the ends of a cylinder with carried ends. -/
theorem exists_isEndLabelling {P : Option (Fin T.numVertices) → Option (Fin T.numVertices) →
      Option (Fin T.numVertices) → Option (Fin T.numVertices) → Prop} (h : IsPositiveOrder P)
    {κ : (Σ p, X.cobordism.manifold.Dart p) → OrderedTriangle P none}
    {out : X.D ⊕ X.D' → OrderedTriangle P none}
    (hX : X.cobordism.HasDarts (h.darts none) κ out)
    (hc : X.IsCarried T (fun x => x.elim ∅ singleton) fun y => (out y).1) :
    ∃ ℓ : X.D ⊕ X.D' → Fin T.numVertices × Fin T.numVertices × Fin T.numVertices,
      X.IsEndLabelling T ℓ ∧ ∀ x, (out x).1 = (some (ℓ x).1, some (ℓ x).2.1, some (ℓ x).2.2) := by
  have hsome : ∀ x, ∃ t : Fin T.numVertices × Fin T.numVertices × Fin T.numVertices,
      (out x).1 = (some t.1, some t.2.1, some t.2.2) := fun x => by
    obtain ⟨⟨a, b, c⟩, ha, hb, hc, -⟩ := out x
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hb
    obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hc
    exact ⟨(a, b, c), rfl⟩
  choose ℓ hℓ using hsome
  have hflip : ∀ x, ((h.darts none).flip (out x)).1 =
      (some (ℓ (Sum.map X.M.flip X.M'.flip x)).1, some (ℓ (Sum.map X.M.flip X.M'.flip x)).2.1,
        some (ℓ (Sum.map X.M.flip X.M'.flip x)).2.2) := fun x => by rw [hX.flip_out, hℓ]
  refine ⟨ℓ, ⟨fun x e => ?_, fun x => ?_, fun x => ?_, fun x e => ?_, fun x => ?_, fun x => ?_⟩, hℓ⟩
  · obtain ⟨d, hd⟩ := (out x).2.2.2.2
    rw [hℓ] at hd
    exact h.ne hd (congrArg some e)
  · have := congrArg Subtype.val (hX.step_out x)
    rw [hℓ x] at this
    have h₁ := congrArg (·.1) this
    have h₂ := congrArg (·.2.1) this
    have h₃ := congrArg (·.2.2) this
    change (out _).1.2.1 = _ at h₁
    change (out _).1.2.2 = _ at h₂
    change (out _).1.1 = _ at h₃
    rw [hℓ] at h₁ h₂ h₃
    exact Prod.ext (Option.some_injective _ h₃)
      (Prod.ext (Option.some_injective _ h₁) (Option.some_injective _ h₂))
  · have := congrArg (·.1) (hflip x)
    change (out x).1.2.1 = _ at this
    rw [hℓ] at this
    exact (Option.some_injective _ this).symm
  · have := h.follows_flipTriangle (out x)
    change Follows P none _ _ _ ((h.darts none).flip (out x)).1.2.2 at this
    rw [hflip, hℓ, e] at this
    rcases this with ⟨hP, -⟩ | ⟨hP, hP'⟩
    · exact h.ne₃₄ hP rfl
    · exact h.not_swap hP (h.flip hP')
  · have := hc.source_cell x
    rwa [hℓ] at this
  · have := hc.target_cell x
    rwa [hℓ] at this

namespace IsCylinderTriangulation

variable {v : (Σ p, Y.cobordism.manifold.Dart p) → Fin 4 → Fin T.numVertices}
  (hY : IsCylinderTriangulation Y.source Y.target Y.cobordism T v)
  {ℓ : X.D ⊕ X.D' → Fin T.numVertices × Fin T.numVertices × Fin T.numVertices}
  (hX : X.IsEndLabelling T ℓ)
include hY hX

/-- Triangles with the same vertices are at the same height. -/
theorem isLeft_eq {x : X.D ⊕ X.D'} {y : Y.D ⊕ Y.D'}
    (e : ({(ℓ x).1} ∪ {(ℓ x).2.1} ∪ {(ℓ x).2.2} : Finset (Fin T.numVertices)) =
      {v (Y.cobordism.side y).1 0, v (Y.cobordism.side y).1 1, v (Y.cobordism.side y).1 2}) :
    x.isLeft = y.isLeft := by
  have hz : (0 : ℂ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · have := hX.isCarried.source_cell x ⟨0, hz, rfl⟩
    rw [e, hY.target_cell] at this
    obtain ⟨z, -, hz⟩ := this
    exact absurd (congrArg Prod.snd hz) (by simp)
  · have := hX.isCarried.target_cell x ⟨0, hz, rfl⟩
    rw [e, hY.source_cell] at this
    obtain ⟨z, -, hz⟩ := this
    exact absurd (congrArg Prod.snd hz) (by simp)
  · rfl

variable {L : PreAbstractSimplicialComplex (Option (Fin T.numVertices))} (hL : L.IsSingularManifold)
  (hLT : ∀ s : Finset (Fin T.numVertices), s.image some ∈ L.faces ↔ s ∈ T.faces)
  {P : Set (Fin 4 → Option (Fin T.numVertices))} (hP : L.IsOrientation P)
  (hℓ : ∀ a b c, ![some a, some b, some c, none] ∈ P ↔ ∃ x, ℓ x = (a, b, c))
include hL hLT hP hℓ

/-- Every side of a 2-cell at the ends of `X` is one for `Y`. -/
theorem exists_side_eq (x : X.D ⊕ X.D') : ∃ y, x.isLeft = y.isLeft ∧
    (ℓ x).1 = v (Y.cobordism.side y).1 1 ∧ (ℓ x).2.1 = v (Y.cobordism.side y).1 0 := by
  obtain ⟨d, hd, h2, h01⟩ := hY.isTriangulation.exists_glue_eq hL hLT hP ((hℓ _ _ _).2 ⟨x, rfl⟩)
  obtain ⟨y, hy⟩ := Y.cobordism.side.surjective ⟨d, not_not.2 hd⟩
  have hy : (Y.cobordism.side y).1 = d := congrArg Subtype.val hy
  have hxy : x.isLeft = y.isLeft := hY.isLeft_eq hX (by
    rw [hy]
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    grind)
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨y, hxy, by rw [hy, h1], by rw [hy, h0]⟩
  · refine ⟨Sum.map Y.M.flip Y.M'.flip y, by rw [hxy]; cases y <;> rfl, ?_, ?_⟩
    · exact (h0.symm.trans (by rw [← hy])).trans (hY.isEndLabelling.flip_fst y).symm
    · exact (h1.symm.trans (by rw [← hy])).trans (hY.isEndLabelling.flip_snd y).symm

variable [T2Space S]

/-- The ends at the height `0`. -/
theorem source_eq_of_eq {x : X.D} {y : Y.D}
    (h₁ : (ℓ (.inl x)).1 = v (Y.cobordism.side (.inl y)).1 1)
    (h₂ : (ℓ (.inl x)).2.1 = v (Y.cobordism.side (.inl y)).1 0) :
    (ℓ (.inl x)).2.2 = v (Y.cobordism.side (.inl y)).1 2 ∧
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Y.source.arc y (φ t) = X.source.arc x t := by
  refine hY.source_eq hX (fun x => ?_) h₁ h₂
  obtain ⟨y | y, hy, h⟩ := hY.exists_side_eq hX hL hLT hP hℓ (.inl x)
  exacts [⟨y, h⟩, absurd hy (by simp)]

/-- The ends at the height `1`. -/
theorem target_eq_of_eq {x : X.D'} {y : Y.D'}
    (h₁ : (ℓ (.inr x)).1 = v (Y.cobordism.side (.inr y)).1 1)
    (h₂ : (ℓ (.inr x)).2.1 = v (Y.cobordism.side (.inr y)).1 0) :
    (ℓ (.inr x)).2.2 = v (Y.cobordism.side (.inr y)).1 2 ∧
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
        MapsTo φ (Icc 0 1) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, Y.target.arc y (φ t) = X.target.arc x t := by
  refine hY.target_eq hX (fun x => ?_) h₁ h₂
  obtain ⟨y | y, hy, h⟩ := hY.exists_side_eq hX hL hLT hP hℓ (.inr x)
  exacts [absurd hy (by simp), ⟨y, h⟩]

/-- The 2-cell on one side of a side. -/
theorem snd_snd_eq {x : X.D ⊕ X.D'} {y : Y.D ⊕ Y.D'} (hxy : x.isLeft = y.isLeft)
    (h₁ : (ℓ x).1 = v (Y.cobordism.side y).1 1) (h₂ : (ℓ x).2.1 = v (Y.cobordism.side y).1 0) :
    (ℓ x).2.2 = v (Y.cobordism.side y).1 2 := by
  rcases x with x | x <;> rcases y with y | y
  · exact (hY.source_eq_of_eq hX hL hLT hP hℓ h₁ h₂).1
  · simp at hxy
  · simp at hxy
  · exact (hY.target_eq_of_eq hX hL hLT hP hℓ h₁ h₂).1

/-- The free darts are positive. -/
theorem comp_side_mem (y : Y.D ⊕ Y.D') : some ∘ v (Y.cobordism.side y).1 ∈ P := by
  have hT := hY.isTriangulation
  have hE := hY.isEndLabelling
  set d := (Y.cobordism.side y).1 with hd
  by_contra hn
  have hm := ((isOrientation_comp_some (K := T.complex) hLT hP).comp_swap_mem_iff
    (hT.injective_apply d) (hT.mem_faces d) (i := 0) (j := 1) (by decide)).2 hn
  obtain ⟨x, hx⟩ := (hℓ _ _ _).1 (hT.vec_none_mem hL hLT hP (not_not.1 (Y.cobordism.side y).2)
    (.inr ⟨rfl, rfl⟩) ((vec_some_eq (v d ∘ swap 0 1)).symm ▸ hm))
  have hxy : x.isLeft = y.isLeft := hY.isLeft_eq hX (by
    rw [hx]
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc])
  refine hE.flip_ne y ((hY.snd_snd_eq hX hL hLT hP hℓ (x := x)
    (y := Sum.map Y.M.flip Y.M'.flip y) ?_ ?_ ?_).symm.trans (by rw [hx]))
  · rw [hxy]
    cases y <;> rfl
  · rw [hx]
    exact (hE.flip_fst y).symm
  · rw [hx]
    exact (hE.flip_snd y).symm

/-- All darts are positive. -/
theorem comp_mem (d : Σ p, Y.cobordism.manifold.Dart p) : some ∘ v d ∈ P :=
  hY.isTriangulation.mem_of_forall_isCycle (fun _ hz => hY.eq_zero_of_isCycle hz)
    (isOrientation_comp_some (K := T.complex) hLT hP) (fun d hd => by
      obtain ⟨y, hy⟩ := Y.cobordism.side.surjective ⟨d, not_not.2 hd⟩
      have := hY.comp_side_mem hX hL hLT hP hℓ y
      rwa [hy] at this) d

/-- **The darts of a triangulated cylinder** are the triangles of the triangulation. -/
theorem exists_hasDarts : ∃ κ out, Y.cobordism.HasDarts ((hP.isPositiveOrder hL).darts none) κ out ∧
    ∀ y, (out y).1 = (some (v (Y.cobordism.side y).1 1), some (v (Y.cobordism.side y).1 0),
      some (v (Y.cobordism.side y).1 2)) := by
  have hT := hY.isTriangulation
  have hpos : ∀ d, ![some (v d 0), some (v d 1), some (v d 2), some (v d 3)] ∈ P := fun d =>
    (vec_some_eq (v d)).symm ▸ hY.comp_mem hX hL hLT hP hℓ d
  have hsome := Option.some_injective (Fin T.numVertices)
  have hP' := isOrientation_comp_some (K := T.complex) hLT hP
  let h := hP.isPositiveOrder hL
  let κ : (Σ p, Y.cobordism.manifold.Dart p) →
      OrderedTriangle (fun a b c d => ![a, b, c, d] ∈ P) none := fun d =>
    ⟨(some (v d 0), some (v d 1), some (v d 2)), by simp, by simp, by simp, some (v d 3), hpos d⟩
  have hinj : Injective κ := fun d d' e => by
    have e := congrArg Subtype.val e
    exact hT.eq_of_side_eq d d' (hsome (congrArg (·.1) e)) (hsome (congrArg (·.2.1) e))
      (hsome (congrArg (·.2.2) e))
  have hfree : ∀ d, Y.cobordism.manifold.glue d = d →
      ![some (v d 1), some (v d 0), some (v d 2), none] ∈ P := fun d hd =>
    hT.vec_none_mem hL hLT hP hd (.inl ⟨rfl, rfl⟩) (hpos d)
  have hglue : ∀ d, Y.cobordism.manifold.toCellGluing.IsInterior d →
      κ (Y.cobordism.manifold.glue d) = (h.darts none).glue (κ d) := fun d hd => by
    obtain ⟨h0, h1, h2⟩ := (hT.glue_eq_iff d _ (Ne.symm hd)).1 rfl
    exact Subtype.ext (Prod.ext (congrArg some h0) (Prod.ext (congrArg some h1) (congrArg some h2)))
  have hκ : range κ = (h.darts none).outerᶜ := by
    ext t
    constructor
    · rintro ⟨d, rfl⟩ ht
      exact Option.some_ne_none _ (h.eq (hpos d) ht)
    · intro ht
      obtain ⟨⟨a, b, c⟩, ha, hb, hc, e, he⟩ := t
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ha
      obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hb
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hc
      obtain _ | e := e
      · exact absurd he ht
      have hr : some ∘ ![a, b, c, e] ∈ P := (congrArg (· ∈ P) (vec_some_eq ![a, b, c, e])).mp he
      obtain ⟨hi, hf⟩ := hP'.1 _ hr
      obtain ⟨d, hd | hd⟩ := hT.exists_eq_or_eq hi hf
      · exact ⟨d, Subtype.ext (by simp only [κ, hd]; rfl)⟩
      · exact absurd hr ((hP'.comp_swap_mem_iff hi hf (by decide)).1
          (hd ▸ hY.comp_mem hX hL hLT hP hℓ d))
  refine ⟨κ, fun y => (h.darts none).glue (κ (Y.cobordism.side y).1), ?_, fun y => rfl⟩
  refine ⟨hinj, hκ, ?_, fun d => ?_, fun d => ?_, hglue, fun y => rfl, fun y => ?_⟩
  · ext t
    constructor
    · rintro ⟨y, rfl⟩
      exact hfree _ (not_not.1 (Y.cobordism.side y).2)
    · intro ht
      obtain ⟨d, hd⟩ := hκ.superset ((h.darts none).glue_notMem t ht)
      have hd' : ¬ Y.cobordism.manifold.toCellGluing.IsInterior d := fun hi =>
        hκ.subset ⟨_, hglue d hi⟩ (by rwa [hd, (h.darts none).glue_glue])
      obtain ⟨y, hy⟩ := Y.cobordism.side.surjective ⟨d, hd'⟩
      exact ⟨y, by simp only [hy, hd, (h.darts none).glue_glue]⟩
  · refine Subtype.ext ((Eq.trans ?_ (h.val_flip_darts (t := κ d) (d := some (v d 3))
      (.inl ⟨hpos d, Option.some_ne_none _⟩)).symm))
    simp only [κ, hT.flip_apply]
    rfl
  · refine Subtype.ext ?_
    simp only [κ, hT.step_apply]
    rfl
  · have hE := hY.isEndLabelling
    have h₁ := hE.flip_fst y
    have h₂ := hE.flip_snd y
    have h₃ := hfree _ (not_not.1 (Y.cobordism.side (Sum.map Y.M.flip Y.M'.flip y)).2)
    simp only at h₁ h₂
    rw [h₁, h₂] at h₃
    refine Subtype.ext ((h.val_flip_darts (t := (h.darts none).glue (κ (Y.cobordism.side y).1))
      (.inr ⟨hfree _ (not_not.1 (Y.cobordism.side y).2), h.flip h₃⟩)).trans ?_)
    change (some _, some _, some _) = (some _, some _, some _)
    rw [h₁, h₂]

omit hX hL hP hℓ in
/-- **The last step of the chain.** -/
theorem of_hasCylinder [Nonempty S] {q : DecomposedCylinder σ → Prop}
    (hq : ∀ X Y, Erases X Y → (q X ↔ q Y))
    (h : HasCylinder T none (fun x => x.elim ∅ singleton) q L) : q Y := by
  obtain ⟨P, hL, hP, X, κ, out, hX, hc, hqX⟩ := h
  have hpos := hP.isPositiveOrder hL
  obtain ⟨ℓ, hE, hℓ⟩ := exists_isEndLabelling _ hX hc
  have hsome := Option.some_injective (Fin T.numVertices)
  have hout : ∀ a b c, ![some a, some b, some c, none] ∈ P ↔ ∃ x, ℓ x = (a, b, c) := by
    refine fun a b c => ⟨fun hm => ?_, ?_⟩
    · let t : OrderedTriangle (fun a b c d => ![a, b, c, d] ∈ P) none :=
        ⟨(some a, some b, some c), by simp, by simp, by simp, none, hm⟩
      obtain ⟨x, hx⟩ : t ∈ range out := hX.range_out ▸ hm
      have := hℓ x
      rw [hx] at this
      exact ⟨x, Prod.ext (hsome (congrArg (·.1) this)).symm (Prod.ext
        (hsome (congrArg (·.2.1) this)).symm (hsome (congrArg (·.2.2) this)).symm)⟩
    · rintro ⟨x, hx⟩
      have : out x ∈ _ := hX.range_out.subset ⟨x, rfl⟩
      change ![(out x).1.1, (out x).1.2.1, (out x).1.2.2, none] ∈ P at this
      rwa [hℓ, hx] at this
  obtain ⟨κ', out', hD, hout'⟩ := hY.exists_hasDarts hE hL hLT hP hout
  have hval : ∀ {x y}, out x = out' y → ℓ x = (v (Y.cobordism.side y).1 1,
      v (Y.cobordism.side y).1 0, v (Y.cobordism.side y).1 2) := fun {x y} e => by
    have := congrArg Subtype.val e
    rw [hℓ, hout'] at this
    exact Prod.ext (hsome (congrArg (·.1) this)) (Prod.ext
      (hsome (congrArg (·.2.1) this)) (hsome (congrArg (·.2.2) this)))
  have key : ∀ y, ∃ x, out x = out' y ∧ x.isLeft = y.isLeft := fun y => by
    obtain ⟨x, hx⟩ : out' y ∈ range out := hX.range_out ▸ hD.range_out ▸ ⟨y, rfl⟩
    refine ⟨x, hx, hY.isLeft_eq hE ?_⟩
    rw [hval hx]
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hφ : ∀ y : Y.D, ∃ x : X.D, out (.inl x) = out' (.inl y) := fun y => by
    obtain ⟨x | x, hx, hy⟩ := key (.inl y)
    exacts [⟨x, hx⟩, absurd hy (by simp)]
  have hφ' : ∀ y : Y.D', ∃ x : X.D', out (.inr x) = out' (.inr y) := fun y => by
    obtain ⟨x | x, hx, hy⟩ := key (.inr y)
    exacts [absurd hy (by simp), ⟨x, hx⟩]
  choose φ hφ using hφ
  choose φ' hφ' using hφ'
  have := hP.finite_orderedTriangle hL none
  obtain ⟨z⟩ := ‹Nonempty S›
  have : Nonempty X.D := ⟨(X.M.face_surjective (exists_cell_eq X.source z).choose).choose⟩
  have : Nonempty X.D' := ⟨(X.M'.face_surjective (exists_cell_eq X.target z).choose).choose⟩
  have hXY := eqvGen_of_hasDarts hX hD (φ := φ) (φ' := φ')
    (fun y => by cases y; exacts [(hφ _).symm, (hφ' _).symm])
    (fun y => (hY.source_eq_of_eq hE hL hLT hP hout (by rw [hval (hφ y)]) (by rw [hval (hφ y)])).2)
    fun y => (hY.target_eq_of_eq hE hL hLT hP hout (by rw [hval (hφ' y)]) (by rw [hval (hφ' y)])).2
  exact (iff_of_eqvGen hq hXY).1 hqX

omit hX hL hLT hP hℓ in
/-- **A triangulated cylinder has the properties of its triangulation.** -/
theorem of_hasCylinder_closeUp [Nonempty S] {q : DecomposedCylinder σ → Prop}
    (hq : ∀ X Y, Erases X Y → (q X ↔ q Y)) {B : Set (Finset (Fin T.numVertices))}
    (hB : IsLowerSet B) (h₀ : ∅ ∈ B) (h : HasCylinder T none (fun x => x.elim ∅ carrier) q
      (generated (closeUp carrier B (labelledFaces T.complex)))) : q Y := by
  have hC : IsComplex (closeUp singleton B (baseFaces T.complex)) :=
    (isComplex_baseFaces _).closeUp hB h₀
  rw [labelledFaces, closeUp_image (car := singleton) (e := baseLabel) fun x _ => rfl,
    generated_image hC, hasCylinder_map_iff (p := none) (car := fun x => x.elim ∅ singleton)] at h
  · refine hY.of_hasCylinder (fun s => ?_) hq h
    rw [mem_generated hC, Finset.image_nonempty, closeUp, mem_ofPred_eq,
      Finset.eraseNone_image_some]
    exact ⟨fun hs => hs.2.1.resolve_left hs.1.ne_empty,
      fun hs => ⟨T.nonempty_of_mem s hs, .inr hs, fun hn => by simp at hn⟩⟩
  · exact (Option.map_injective baseLabel_injective).injOn
  · simp
  · rintro (_ | x) -
    exacts [rfl, rfl]

end IsCylinderTriangulation

end TuraevViro
