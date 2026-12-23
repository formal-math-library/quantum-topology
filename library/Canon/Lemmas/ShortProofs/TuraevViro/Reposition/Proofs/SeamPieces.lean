/-
The parts of a triangulated surface glued along a prism as parts for the turns of a spine.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedGlue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum

/-!
# The parts of a glued surface

In a triangulation glued along a prism between two rims each of the two parts is a full
subcomplex, and so is each half of a part that is a disjoint union.  With orientations that agree
they are parts for the turns of a spine.  Off the seam the triangles at an edge of a part belong
to the part.

## Main results

* `IsTurnPart.of_positive`: a full subcomplex with the orientations of the surface is a part.
* `IsPrismGlued.full_of_rim_left`, `IsPrismGlued.full_of_rim_right`: the parts are full.
* `IsPrismGlued.exists_seamParts`: **the three parts of a seamed tree**: they are parts, apart,
  and own the triangles at their edges off the seam.
-/

open Set Function TriangulationB PreAbstractSimplicialComplex TuraevViro.Surfaces DefectTQFT
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A full subcomplex whose positive orderings are positive in the surface is a part of it. -/
theorem IsTurnPart.of_positive {n n₁ : ℕ} {ι ι₁ : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {S : _root_.TuraevViro.DiscClosure K P v} {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
    {i : Fin n₁ → Fin n} (hi : StrictMono i) (hmem : ∀ s, s.image i ∈ K.faces ↔ s ∈ K₁.faces)
    (hC : IsCoherent K P) (hC₁ : IsCoherent K₁ P₁)
    (hpos : ∀ a b c, ![a, b, c] ∈ P₁ → ![i a, i b, i c] ∈ P) : IsTurnPart S S₁ i where
  strictMono := hi
  image_mem s hs := (hmem s).2 hs
  orientation t := orientation_iff_of_map hC hC₁ hpos t.2.2.2
  full s hs := (hmem s).1 hs

end ShortProofs.TuraevViroExtended

namespace ShortProofs.TuraevViro.IsPrismGlued

open ShortProofs.TuraevViroExtended

variable {m : ℕ} {X XA XR Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
  [TopologicalSpace XR] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {C : TriangulationB X} {A : TriangulationB XA} {R : TriangulationB XR} {T : TriangulationB Y}
  {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
  {jA : XA → X} {jR : XR → X} {jT : PrismSpace m Y → X}
  {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
  (h : IsPrismGlued C A R T a b jA jR jT gA gR)
include h

/-- The first part is full when the rim maps simplices of the middle into it. -/
theorem full_of_rim_left (ha : ∀ t ∈ T.faces, t.image a ∈ A.faces)
    (s : Finset (Fin A.numVertices)) : s.image gA ∈ C.faces ↔ s ∈ A.faces := by
  refine ⟨fun hs => ?_, fun hs => (h.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)⟩
  have hne : ∀ y, gR y ∉ s.image gA := fun y hy => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hy
    exact (h.lt x y).ne' hx
  rcases (h.faces_iff _).1 hs with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · exact Finset.image_injective h.strictMono_left.injective e ▸ ht
  · obtain ⟨y, hy⟩ := R.nonempty_of_mem t ht
    exact absurd (e ▸ Finset.mem_image_of_mem gR hy) (hne y)
  · have hlow : ∀ x ∈ t, bandVertex gA gR a b x = gA (a (prismProj _ x)) := fun x hx => by
      induction x using Fin.addCases with
      | left z => rw [bandVertex, Fin.addCases_left, prismProj_castAdd]; rfl
      | right z =>
        have hx' := e ▸ Finset.mem_image_of_mem (bandVertex gA gR a b) hx
        rw [bandVertex, Fin.addCases_right] at hx'
        exact absurd hx' (hne _)
    have hs' : s = (t.image (prismProj _)).image a :=
      Finset.image_injective h.strictMono_left.injective (e.symm.trans (by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x hx => hlow x hx))
    exact hs' ▸ ha _ ht.1

/-- The second part is full when the rim maps simplices of the middle into it. -/
theorem full_of_rim_right (hb : ∀ t ∈ T.faces, t.image b ∈ R.faces)
    (s : Finset (Fin R.numVertices)) : s.image gR ∈ C.faces ↔ s ∈ R.faces := by
  refine ⟨fun hs => ?_, fun hs => (h.faces_iff _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩))⟩
  have hne : ∀ x, gA x ∉ s.image gR := fun x hx => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
    exact (h.lt x y).ne hy
  rcases (h.faces_iff _).1 hs with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · obtain ⟨x, hx⟩ := A.nonempty_of_mem t ht
    exact absurd (e ▸ Finset.mem_image_of_mem gA hx) (hne x)
  · exact Finset.image_injective h.strictMono_right.injective e ▸ ht
  · have hup : ∀ x ∈ t, bandVertex gA gR a b x = gR (b (prismProj _ x)) := fun x hx => by
      induction x using Fin.addCases with
      | left z =>
        have hx' := e ▸ Finset.mem_image_of_mem (bandVertex gA gR a b) hx
        rw [bandVertex, Fin.addCases_left] at hx'
        exact absurd hx' (hne _)
      | right z => rw [bandVertex, Fin.addCases_right, prismProj_natAdd]; rfl
    have hs' : s = (t.image (prismProj _)).image b :=
      Finset.image_injective h.strictMono_right.injective (e.symm.trans (by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x hx => hup x hx))
    exact hs' ▸ hb _ ht.1

/-- Off the rim the triangles at a vertex of the first part belong to it. -/
theorem own_left {x : Fin A.numVertices} (hx : x ∉ Set.range a) {s : Finset (Fin C.numVertices)}
    (hs : s ∈ C.faces) (hxs : gA x ∈ s) : ∃ t ∈ A.faces, x ∈ t ∧ t.image gA = s := by
  rcases (h.faces_iff _).1 hs with ⟨t, ht, e⟩ | ⟨t, -, e⟩ | ⟨t, -, e⟩
  · obtain ⟨x', hx', e'⟩ := Finset.mem_image.1 (e.symm ▸ hxs)
    exact ⟨t, ht, h.strictMono_left.injective e' ▸ hx', e⟩
  · obtain ⟨y, -, e'⟩ := Finset.mem_image.1 (e.symm ▸ hxs)
    exact absurd e' (h.lt x y).ne
  · obtain ⟨y, -, e'⟩ := Finset.mem_image.1 (e.symm ▸ hxs)
    induction y using Fin.addCases with
    | left z =>
      rw [bandVertex, Fin.addCases_left] at e'
      exact absurd ⟨z, h.strictMono_left.injective e'⟩ hx
    | right z =>
      rw [bandVertex, Fin.addCases_right] at e'
      exact absurd e' (h.lt _ _).ne

/-- Off the rim the triangles at a vertex of the second part belong to it. -/
theorem own_right {y : Fin R.numVertices} (hy : y ∉ Set.range b) {s : Finset (Fin C.numVertices)}
    (hs : s ∈ C.faces) (hys : gR y ∈ s) : ∃ t ∈ R.faces, t.image gR = s := by
  rcases (h.faces_iff _).1 hs with ⟨t, -, e⟩ | ⟨t, ht, e⟩ | ⟨t, -, e⟩
  · obtain ⟨x, -, e'⟩ := Finset.mem_image.1 (e.symm ▸ hys)
    exact absurd e' (h.lt x y).ne'
  · exact ⟨t, ht, e⟩
  · obtain ⟨x, -, e'⟩ := Finset.mem_image.1 (e.symm ▸ hys)
    induction x using Fin.addCases with
    | left z =>
      rw [bandVertex, Fin.addCases_left] at e'
      exact absurd e' (h.lt _ _).ne'
    | right z =>
      rw [bandVertex, Fin.addCases_right] at e'
      exact absurd ⟨z, h.strictMono_right.injective e'⟩ hy

/-- **The three parts of a seamed tree.**  The second part and the two halves of the first are
parts for the turns; they are apart, and the third vertex of a triangle at a vertex off the seam
of one of them is in it. -/
theorem exists_seamParts {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {T₁ : TriangulationB X₁} {T₂ : TriangulationB X₂} {eA : X₁ ⊕ X₂ ≃ₜ XA}
    {i₁ : Fin T₁.numVertices → Fin A.numVertices} {i₂ : Fin T₂.numVertices → Fin A.numVertices}
    (hA : IsSumTriangulation A T₁ T₂ eA i₁ i₂) (ha : ∀ t ∈ T.faces, t.image a ∈ A.faces)
    (hb : ∀ t ∈ T.faces, t.image b ∈ R.faces) {ι ι₀ ι₁ ι₂ : Type}
    {P : Set (Fin 3 → Fin C.numVertices)} {v : ι → Fin C.numVertices}
    {P₀ : Set (Fin 3 → Fin R.numVertices)} {v₀ : ι₀ → Fin R.numVertices}
    {P₁ : Set (Fin 3 → Fin T₁.numVertices)} {v₁ : ι₁ → Fin T₁.numVertices}
    {P₂ : Set (Fin 3 → Fin T₂.numVertices)} {v₂ : ι₂ → Fin T₂.numVertices}
    (S : _root_.TuraevViro.DiscClosure C.complex.toPreAbstractSimplicialComplex P v)
    (S₀ : _root_.TuraevViro.DiscClosure R.complex.toPreAbstractSimplicialComplex P₀ v₀)
    (S₁ : _root_.TuraevViro.DiscClosure T₁.complex.toPreAbstractSimplicialComplex P₁ v₁)
    (S₂ : _root_.TuraevViro.DiscClosure T₂.complex.toPreAbstractSimplicialComplex P₂ v₂)
    (hC : IsCoherent C.complex.toPreAbstractSimplicialComplex P)
    (hC₀ : IsCoherent R.complex.toPreAbstractSimplicialComplex P₀)
    (hC₁ : IsCoherent T₁.complex.toPreAbstractSimplicialComplex P₁)
    (hC₂ : IsCoherent T₂.complex.toPreAbstractSimplicialComplex P₂)
    (hp₀ : ∀ x y z, ![x, y, z] ∈ P₀ → ![gR x, gR y, gR z] ∈ P)
    (hp₁ : ∀ x y z, ![x, y, z] ∈ P₁ → ![gA (i₁ x), gA (i₁ y), gA (i₁ z)] ∈ P)
    (hp₂ : ∀ x y z, ![x, y, z] ∈ P₂ → ![gA (i₂ x), gA (i₂ y), gA (i₂ z)] ∈ P) :
    (IsTurnPart S S₀ gR ∧ IsTurnPart S S₁ (gA ∘ i₁) ∧ IsTurnPart S S₂ (gA ∘ i₂)) ∧
      ((∀ x y, gR x ≠ gA (i₁ y)) ∧ (∀ x y, gR x ≠ gA (i₂ y)) ∧
        ∀ x y, gA (i₁ x) ≠ gA (i₂ y)) ∧
      (∀ x x' w, x ∉ Set.range b → ({gR x, gR x', w} : Finset _) ∈ C.faces →
        w ∈ Set.range gR) ∧
      (∀ x x' w, i₁ x ∉ Set.range a → ({gA (i₁ x), gA (i₁ x'), w} : Finset _) ∈ C.faces →
        w ∈ Set.range (gA ∘ i₁)) ∧
      ∀ x x' w, i₂ x ∉ Set.range a → ({gA (i₂ x), gA (i₂ x'), w} : Finset _) ∈ C.faces →
        w ∈ Set.range (gA ∘ i₂) := by
  have hfull₁ : ∀ s : Finset (Fin T₁.numVertices),
      s.image (gA ∘ i₁) ∈ C.faces ↔ s ∈ T₁.faces := fun s => by
    rw [← Finset.image_image, h.full_of_rim_left ha, hA.image_left_mem_iff]
  have hfull₂ : ∀ s : Finset (Fin T₂.numVertices),
      s.image (gA ∘ i₂) ∈ C.faces ↔ s ∈ T₂.faces := fun s => by
    rw [← Finset.image_image, h.full_of_rim_left ha, hA.image_right_mem_iff]
  refine ⟨⟨.of_positive h.strictMono_right (h.full_of_rim_right hb) hC hC₀ hp₀,
      .of_positive (h.strictMono_left.comp hA.strictMono_left) hfull₁ hC hC₁ hp₁,
      .of_positive (h.strictMono_left.comp hA.strictMono_right) hfull₂ hC hC₂ hp₂⟩,
    ⟨fun x y => (h.lt _ _).ne, fun x y => (h.lt _ _).ne,
      fun x y e => hA.ne x y (h.strictMono_left.injective e)⟩,
    fun x x' w hx hs => ?_, fun x x' w hx hs => ?_, fun x x' w hx hs => ?_⟩
  · obtain ⟨t, -, e⟩ := h.own_right hx hs (by simp)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (e.symm ▸ (by simp : w ∈ ({gR x, gR x', w} : Finset _)))
    exact ⟨y, hy⟩
  · obtain ⟨t, ht, hxt, e⟩ := h.own_left hx hs (by simp)
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.1
      (e.symm ▸ (by simp : w ∈ ({gA (i₁ x), gA (i₁ x'), w} : Finset _)))
    rcases (hA.faces_iff t).1 ht with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hyt
      exact ⟨z, hy⟩
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hxt
      exact absurd hz.symm (hA.ne _ _)
  · obtain ⟨t, ht, hxt, e⟩ := h.own_left hx hs (by simp)
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.1
      (e.symm ▸ (by simp : w ∈ ({gA (i₂ x), gA (i₂ x'), w} : Finset _)))
    rcases (hA.faces_iff t).1 ht with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hxt
      exact absurd hz (hA.ne _ _)
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hyt
      exact ⟨z, hy⟩

end ShortProofs.TuraevViro.IsPrismGlued
