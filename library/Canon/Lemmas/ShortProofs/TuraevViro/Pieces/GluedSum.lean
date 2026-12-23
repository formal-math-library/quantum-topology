/-
Two parts joined by a prism, and their disjoint unions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.PrismParts

/-!
# Disjoint unions of triangulations glued along prisms

A triangulation glued from two parts and the prism between rims of them is, when the parts and
the rim are disjoint unions, the disjoint union of the two triangulations glued from the summands.

## Main definitions

* `ShortProofs.TuraevViro.IsPrismGlued`: two parts and the prism between them, with their points.

## Main results

* `ShortProofs.TuraevViro.IsPrismGlued.exists_isSumTriangulation`: the disjoint union.
-/

open Set Function TriangulationB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open _root_.TuraevViro

/-- The vertices of the prism between two parts. -/
def bandVertex {n l nA nR : ℕ} (gA : Fin nA → Fin n) (gR : Fin nR → Fin n) (a : Fin l → Fin nA)
    (b : Fin l → Fin nR) : Fin (l + l) → Fin n :=
  Fin.addCases (gA ∘ a) (gR ∘ b)

variable {m : ℕ} {X XA XR Y : Type*} [TopologicalSpace X] [TopologicalSpace XA] 
  [TopologicalSpace XR]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- `C` is made of `A`, of `R` before it and of the prism over `T` from the rim `a` to the rim
`b`; `jA`, `jR` and `jT` are the embeddings of the three spaces. -/
structure IsPrismGlued (C : TriangulationB X) (A : TriangulationB XA) (R : TriangulationB XR)
    (T : TriangulationB Y) (a : Fin T.numVertices → Fin A.numVertices)
    (b : Fin T.numVertices → Fin R.numVertices) (jA : XA → X) (jR : XR → X)
    (jT : PrismSpace m Y → X) (gA : Fin A.numVertices → Fin C.numVertices)
    (gR : Fin R.numVertices → Fin C.numVertices) : Prop where
  strictMono_left : StrictMono gA
  strictMono_right : StrictMono gR
  rim_left : Injective a
  rim_right : Injective b
  lt : ∀ x y, gR y < gA x
  cover : ∀ v, v ∈ range gA ∨ v ∈ range gR
  faces_iff : ∀ s, s ∈ C.faces ↔ (∃ t ∈ A.faces, t.image gA = s) ∨
    (∃ t ∈ R.faces, t.image gR = s) ∨ ∃ t ∈ T.prismFaces, t.image (bandVertex gA gR a b) = s
  point_left : ∀ (x : stdSimplex ℝ (Fin A.numVertices))
    (hx : (x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization)
    (hy : (stdSimplex.map gA x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
    C.toHomeomorph ⟨_, hy⟩ = jA (A.toHomeomorph ⟨_, hx⟩)
  point_right : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
    (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
    (hy : (stdSimplex.map gR x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
    C.toHomeomorph ⟨_, hy⟩ = jR (R.toHomeomorph ⟨_, hx⟩)
  point_band : ∀ (x : stdSimplex ℝ (Fin (T.numVertices + T.numVertices)))
    (hx : (x : Fin (T.numVertices + T.numVertices) → ℝ) ∈ T.prismComplex.stdRealization)
    (hy : (stdSimplex.map (bandVertex gA gR a b) x : Fin C.numVertices → ℝ) ∈
      C.complex.stdRealization),
    C.toHomeomorph ⟨_, hy⟩ = jT ((prismCylinder (m := m) T).toHomeomorph ⟨_, hx⟩)

/-- A face of the prism over a part is one of the prism over the whole. -/
theorem image_prismVertex_mem {Y' : Type*} [TopologicalSpace Y'] {T : TriangulationB Y}
    {S : TriangulationB Y'} {f : Fin T.numVertices → Fin S.numVertices}
    (hf : ∀ t ∈ T.faces, MonotoneOn f (t : Set (Fin T.numVertices)))
    (hmem : ∀ s ∈ T.faces, s.image f ∈ S.faces) {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ T.prismFaces) : s.image (prismVertex f) ∈ S.prismFaces := by
  refine ⟨?_, fun u w hu hw => ?_⟩
  · rw [Finset.image_image, show prismProj S.numVertices ∘ prismVertex f =
      f ∘ prismProj T.numVertices from funext fun v => by
        induction v using Fin.addCases <;> simp only [Function.comp_apply, prismVertex_castAdd,
          prismVertex_natAdd, prismProj_castAdd, prismProj_natAdd], ← Finset.image_image]
    exact hmem _ hs.1
  · obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, hyw⟩ := Finset.mem_image.1 hw
    induction x using Fin.addCases with
    | left x =>
      rw [prismVertex_castAdd] at hxu
      exact absurd (congrArg Fin.val hxu) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)
    | right x =>
      induction y using Fin.addCases with
      | left y =>
        rw [prismVertex_natAdd] at hxu
        rw [prismVertex_castAdd] at hyw
        rw [← Fin.natAdd_injective _ _ hxu, ← Fin.castAdd_injective _ _ hyw]
        refine hf _ hs.1 ?_ ?_ (hs.2 x y hx hy)
        · exact Finset.mem_image.2 ⟨_, hy, prismProj_castAdd _ _⟩
        · exact Finset.mem_image.2 ⟨_, hx, prismProj_natAdd _ _⟩
      | right y =>
        rw [prismVertex_natAdd] at hyw
        exact absurd (congrArg Fin.val hyw) (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)

/-- A face of the prism over the whole on one part comes from the prism over the part. -/
theorem exists_prismFace_of_subset {Y' : Type*} [TopologicalSpace Y'] {T : TriangulationB Y}
    {S : TriangulationB Y'} {f : Fin T.numVertices → Fin S.numVertices} (hf : StrictMono f)
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces)
    {s : Finset (Fin (S.numVertices + S.numVertices))} (hs : s ∈ S.prismFaces)
    (hts : t.image f = s.image (prismProj S.numVertices)) :
    ∃ t' ∈ T.prismFaces, t'.image (prismVertex f) = s := by
  classical
  have hv : ∀ v ∈ s, ∃ x, prismVertex f x = v := fun v hv => by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (hts.ge (Finset.mem_image_of_mem (prismProj _) hv))
    induction v using Fin.addCases with
    | left v =>
      rw [prismProj_castAdd] at hu
      exact ⟨Fin.castAdd _ u, (prismVertex_castAdd f u).trans (congrArg _ hu)⟩
    | right v =>
      rw [prismProj_natAdd] at hu
      exact ⟨Fin.natAdd _ u, (prismVertex_natAdd f u).trans (congrArg _ hu)⟩
  let t' := Finset.univ.filter fun x => prismVertex f x ∈ s
  have ht' : t'.image (prismVertex f) = s := Finset.ext fun v => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 hx).2
    · obtain ⟨x, rfl⟩ := hv v h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  refine ⟨t', ⟨?_, fun u w hu hw => ?_⟩, ht'⟩
  · convert ht using 1
    refine Finset.image_injective hf.injective ?_
    rw [hts, ← ht', Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun v _ => ?_
    induction v using Fin.addCases <;> simp only [Function.comp_apply, prismVertex_castAdd,
      prismVertex_natAdd, prismProj_castAdd, prismProj_natAdd]
  · refine hf.le_iff_le.1 (hs.2 _ _ ?_ ?_)
    · exact prismVertex_natAdd f u ▸ (Finset.mem_filter.1 hu).2
    · exact prismVertex_castAdd f w ▸ (Finset.mem_filter.1 hw).2

variable {X₁ X₂ XA₁ XA₂ XR₁ XR₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace XA₁] [TopologicalSpace XA₂] [TopologicalSpace XR₁] [TopologicalSpace XR₂]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₂]

namespace IsPrismGlued

variable {C : TriangulationB X} {A : TriangulationB XA} {R : TriangulationB XR}
  {T : TriangulationB Y} {a : Fin T.numVertices → Fin A.numVertices}
  {b : Fin T.numVertices → Fin R.numVertices} {jA : XA → X} {jR : XR → X}
  {jT : PrismSpace m Y → X} {gA : Fin A.numVertices → Fin C.numVertices}
  {gR : Fin R.numVertices → Fin C.numVertices} (h : IsPrismGlued C A R T a b jA jR jT gA gR)
  {C₁ : TriangulationB X₁} {A₁ : TriangulationB XA₁} {R₁ : TriangulationB XR₁}
  {T₁ : TriangulationB Y₁} {a₁ : Fin T₁.numVertices → Fin A₁.numVertices}
  {b₁ : Fin T₁.numVertices → Fin R₁.numVertices} {jA₁ : XA₁ → X₁} {jR₁ : XR₁ → X₁}
  {jT₁ : PrismSpace m Y₁ → X₁} {gA₁ : Fin A₁.numVertices → Fin C₁.numVertices}
  {gR₁ : Fin R₁.numVertices → Fin C₁.numVertices}
  (h₁ : IsPrismGlued C₁ A₁ R₁ T₁ a₁ b₁ jA₁ jR₁ jT₁ gA₁ gR₁)
  {pA : Fin A₁.numVertices → Fin A.numVertices} {pR : Fin R₁.numVertices → Fin R.numVertices}
  {pT : Fin T₁.numVertices → Fin T.numVertices}

include h₁ in
/-- The vertices of a band are told apart. -/
theorem bandVertex_injective : Injective (bandVertex gA₁ gR₁ a₁ b₁) := by
  intro u w huw
  induction u using Fin.addCases <;> induction w using Fin.addCases <;>
    simp only [bandVertex, Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at huw
  · exact congrArg _ (h₁.rim_left (h₁.strictMono_left.injective huw))
  · exact absurd huw.symm (h₁.lt _ _).ne
  · exact absurd huw (h₁.lt _ _).ne
  · exact congrArg _ (h₁.rim_right (h₁.strictMono_right.injective huw))

include h₁ in
/-- A map given on the two parts exists. -/
theorem exists_vertexMap : ∃ f : Fin C₁.numVertices → Fin C.numVertices,
    (∀ x, f (gA₁ x) = gA (pA x)) ∧ ∀ y, f (gR₁ y) = gR (pR y) := by
  have hbij : Bijective (Sum.elim gA₁ gR₁) :=
    ⟨h₁.strictMono_left.injective.sumElim h₁.strictMono_right.injective
      fun x y => (h₁.lt x y).ne',
     fun v => (h₁.cover v).elim (fun ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩) fun ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩⟩
  let e := Equiv.ofBijective _ hbij
  refine ⟨fun v => Sum.elim (gA ∘ pA) (gR ∘ pR) (e.symm v), fun x => ?_, fun y => ?_⟩
  · exact congrArg (Sum.elim (gA ∘ pA) (gR ∘ pR)) (e.symm_apply_apply (Sum.inl x))
  · exact congrArg (Sum.elim (gA ∘ pA) (gR ∘ pR)) (e.symm_apply_apply (Sum.inr y))

variable {f : Fin C₁.numVertices → Fin C.numVertices}
  (hfA : ∀ x, f (gA₁ x) = gA (pA x)) (hfR : ∀ y, f (gR₁ y) = gR (pR y))

include h h₁ hfA hfR in
/-- The map increases when it does on the parts. -/
theorem strictMono_vertexMap (hpA : StrictMono pA) (hpR : StrictMono pR) : StrictMono f := by
  intro u v huv
  rcases h₁.cover u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases h₁.cover v with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [hfA, hfA]
    exact h.strictMono_left (hpA (h₁.strictMono_left.lt_iff_lt.1 huv))
  · exact absurd huv (h₁.lt x y).asymm
  · rw [hfR, hfA]
    exact h.lt _ _
  · rw [hfR, hfR]
    exact h.strictMono_right (hpR (h₁.strictMono_right.lt_iff_lt.1 huv))

include hfA hfR in
/-- The map on the bands. -/
theorem vertexMap_comp_bandVertex (hpa : ∀ u, a (pT u) = pA (a₁ u))
    (hpb : ∀ u, b (pT u) = pR (b₁ u)) :
    f ∘ bandVertex gA₁ gR₁ a₁ b₁ = bandVertex gA gR a b ∘ prismVertex pT := funext fun v => by
  induction v using Fin.addCases <;>
    simp only [Function.comp_apply, bandVertex, prismVertex, Fin.addCases_left,
      Fin.addCases_right, hfA, hfR, hpa, hpb]

variable (hpa : ∀ u, a (pT u) = pA (a₁ u)) (hpb : ∀ u, b (pT u) = pR (b₁ u))

include h h₁ hfA hfR hpa hpb in
/-- A face of a summand is one of the whole. -/
theorem image_vertexMap_mem (hA : ∀ s ∈ A₁.faces, s.image pA ∈ A.faces)
    (hR : ∀ s ∈ R₁.faces, s.image pR ∈ R.faces) (hT : ∀ s ∈ T₁.faces, s.image pT ∈ T.faces)
    (hpT : ∀ t ∈ T₁.faces, MonotoneOn pT (t : Set (Fin T₁.numVertices))) {s : Finset (Fin C₁.numVertices)} (hs : s ∈ C₁.faces) :
    s.image f ∈ C.faces := by
  rcases (h₁.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine (h.faces_iff _).2 (Or.inl ⟨_, hA t ht, ?_⟩)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hfA x).symm
  · refine (h.faces_iff _).2 (Or.inr (Or.inl ⟨_, hR t ht, ?_⟩))
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hfR x).symm
  · refine (h.faces_iff _).2 (Or.inr (Or.inr ⟨_, image_prismVertex_mem hpT hT ht, ?_⟩))
    rw [Finset.image_image, Finset.image_image, vertexMap_comp_bandVertex hfA hfR hpa hpb]

include h h₁ hfA hfR hpa hpb in
/-- The points of a summand in the whole, when the embeddings correspond. -/
theorem point_vertexMap {φA : XA₁ → XA} {φR : XR₁ → XR} {φT : Y₁ → Y} {Φ : X₁ → X}
    (hpAinj : Injective pA) (hpRinj : Injective pR) (hpTinj : Injective pT)
    (hpT : ∀ t ∈ T₁.faces, MonotoneOn pT (t : Set (Fin T₁.numVertices)))
    (hA : ∀ s ∈ A₁.faces, s.image pA ∈ A.faces) (hR : ∀ s ∈ R₁.faces, s.image pR ∈ R.faces)
    (hT : ∀ s ∈ T₁.faces, s.image pT ∈ T.faces)
    (hAp : ∀ (x : stdSimplex ℝ (Fin A₁.numVertices))
      (hx : (x : Fin A₁.numVertices → ℝ) ∈ A₁.complex.stdRealization)
      (hy : (stdSimplex.map pA x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization),
      A.toHomeomorph ⟨_, hy⟩ = φA (A₁.toHomeomorph ⟨_, hx⟩))
    (hRp : ∀ (x : stdSimplex ℝ (Fin R₁.numVertices))
      (hx : (x : Fin R₁.numVertices → ℝ) ∈ R₁.complex.stdRealization)
      (hy : (stdSimplex.map pR x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      R.toHomeomorph ⟨_, hy⟩ = φR (R₁.toHomeomorph ⟨_, hx⟩))
    (hTp : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map pT x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      T.toHomeomorph ⟨_, hy⟩ = φT (T₁.toHomeomorph ⟨_, hx⟩))
    (hΦA : ∀ p, Φ (jA₁ p) = jA (φA p)) (hΦR : ∀ p, Φ (jR₁ p) = jR (φR p))
    (hΦT : ∀ t y, Φ (jT₁ (toPrismSpace m Y₁ (t, y))) = jT (toPrismSpace m Y (t, φT y)))
    (x : stdSimplex ℝ (Fin C₁.numVertices))
    (hx : (x : Fin C₁.numVertices → ℝ) ∈ C₁.complex.stdRealization)
    (hy : (stdSimplex.map f x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization) :
    C.toHomeomorph ⟨_, hy⟩ = Φ (C₁.toHomeomorph ⟨_, hx⟩) := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  rcases (h₁.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h₁.strictMono_left.injective hxs
    obtain rfl : stdSimplex.map gA₁ z = x := Subtype.ext hzx
    have hw : (stdSimplex.map pA z : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, hA t ht, map_mem_closedFace hpAinj hz⟩
    have e : stdSimplex.map f (stdSimplex.map gA₁ z) = stdSimplex.map gA (stdSimplex.map pA z) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
        show f ∘ gA₁ = gA ∘ pA from funext hfA]
    rw [h₁.point_left z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, hΦA, ← hAp z _ hw,
      ← h.point_left _ hw (e ▸ hy)]
    exact congrArg C.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h₁.strictMono_right.injective hxs
    obtain rfl : stdSimplex.map gR₁ z = x := Subtype.ext hzx
    have hw : (stdSimplex.map pR z : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization :=
      mem_iUnion₂.2 ⟨_, hR t ht, map_mem_closedFace hpRinj hz⟩
    have e : stdSimplex.map f (stdSimplex.map gR₁ z) = stdSimplex.map gR (stdSimplex.map pR z) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
        show f ∘ gR₁ = gR ∘ pR from funext hfR]
    rw [h₁.point_right z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, hΦR, ← hRp z _ hw,
      ← h.point_right _ hw (e ▸ hy)]
    exact congrArg C.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes (bandVertex_injective h₁) hxs
    obtain rfl : stdSimplex.map (bandVertex gA₁ gR₁ a₁ b₁) z = x := Subtype.ext hzx
    have hw : (stdSimplex.map (prismVertex pT) z : Fin (T.numVertices + T.numVertices) → ℝ) ∈
        T.prismComplex.stdRealization :=
      mem_iUnion₂.2 ⟨_, image_prismVertex_mem hpT hT ht,
        map_mem_closedFace (prismVertex_injective hpTinj) hz⟩
    have e : stdSimplex.map f (stdSimplex.map (bandVertex gA₁ gR₁ a₁ b₁) z) =
        stdSimplex.map (bandVertex gA gR a b) (stdSimplex.map (prismVertex pT) z) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
        vertexMap_comp_bandVertex hfA hfR hpa hpb]
    have hz' : (z : Fin (T₁.numVertices + T₁.numVertices) → ℝ) ∈ T₁.prismComplex.stdRealization :=
      mem_iUnion₂.2 ⟨t, ht, hz⟩
    refine (congrArg C.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e) : (⟨_, hy⟩ :
      C.complex.stdRealization) = ⟨_, e ▸ hy⟩)).trans ?_
    refine (h.point_band _ hw (e ▸ hy)).trans ?_
    rw [prismCylinder_map hpTinj hTp z hz' hw,
      h₁.point_band z hz' hx, ← hΦT]
    exact congrArg (Φ ∘ jT₁) ((toPrismSpace m Y₁).apply_symm_apply _)

end IsPrismGlued

/-- **The glued union is the union of the glued.** -/
theorem IsPrismGlued.exists_isSumTriangulation {C : TriangulationB X} {A : TriangulationB XA}
    {R : TriangulationB XR} {T : TriangulationB Y} {a : Fin T.numVertices → Fin A.numVertices}
    {b : Fin T.numVertices → Fin R.numVertices} {jA : XA → X} {jR : XR → X}
    {jT : PrismSpace m Y → X} {gA : Fin A.numVertices → Fin C.numVertices}
    {gR : Fin R.numVertices → Fin C.numVertices} (h : IsPrismGlued C A R T a b jA jR jT gA gR)
    {C₁ : TriangulationB X₁} {A₁ : TriangulationB XA₁} {R₁ : TriangulationB XR₁}
    {T₁ : TriangulationB Y₁} {a₁ : Fin T₁.numVertices → Fin A₁.numVertices}
    {b₁ : Fin T₁.numVertices → Fin R₁.numVertices} {jA₁ : XA₁ → X₁} {jR₁ : XR₁ → X₁}
    {jT₁ : PrismSpace m Y₁ → X₁} {gA₁ : Fin A₁.numVertices → Fin C₁.numVertices}
    {gR₁ : Fin R₁.numVertices → Fin C₁.numVertices}
    (h₁ : IsPrismGlued C₁ A₁ R₁ T₁ a₁ b₁ jA₁ jR₁ jT₁ gA₁ gR₁)
    {C₂ : TriangulationB X₂} {A₂ : TriangulationB XA₂} {R₂ : TriangulationB XR₂}
    {T₂ : TriangulationB Y₂} {a₂ : Fin T₂.numVertices → Fin A₂.numVertices}
    {b₂ : Fin T₂.numVertices → Fin R₂.numVertices} {jA₂ : XA₂ → X₂} {jR₂ : XR₂ → X₂}
    {jT₂ : PrismSpace m Y₂ → X₂} {gA₂ : Fin A₂.numVertices → Fin C₂.numVertices}
    {gR₂ : Fin R₂.numVertices → Fin C₂.numVertices}
    (h₂ : IsPrismGlued C₂ A₂ R₂ T₂ a₂ b₂ jA₂ jR₂ jT₂ gA₂ gR₂)
    {eA : XA₁ ⊕ XA₂ ≃ₜ XA} {pA : Fin A₁.numVertices → Fin A.numVertices}
    {qA : Fin A₂.numVertices → Fin A.numVertices} (hA : IsSumTriangulation A A₁ A₂ eA pA qA)
    {eR : XR₁ ⊕ XR₂ ≃ₜ XR} {pR : Fin R₁.numVertices → Fin R.numVertices}
    {qR : Fin R₂.numVertices → Fin R.numVertices} (hR : IsSumTriangulation R R₁ R₂ eR pR qR)
    {eT : Y₁ ⊕ Y₂ ≃ₜ Y} {pT : Fin T₁.numVertices → Fin T.numVertices}
    {qT : Fin T₂.numVertices → Fin T.numVertices} (hT : IsSumTriangulation T T₁ T₂ eT pT qT)
    (hpa : ∀ u, a (pT u) = pA (a₁ u)) (hpb : ∀ u, b (pT u) = pR (b₁ u))
    (hqa : ∀ u, a (qT u) = qA (a₂ u)) (hqb : ∀ u, b (qT u) = qR (b₂ u)) (q : X₁ ⊕ X₂ ≃ₜ X)
    (hA₁ : ∀ p, q (Sum.inl (jA₁ p)) = jA (eA (Sum.inl p)))
    (hA₂ : ∀ p, q (Sum.inr (jA₂ p)) = jA (eA (Sum.inr p)))
    (hR₁ : ∀ p, q (Sum.inl (jR₁ p)) = jR (eR (Sum.inl p)))
    (hR₂ : ∀ p, q (Sum.inr (jR₂ p)) = jR (eR (Sum.inr p)))
    (hT₁ : ∀ t y, q (Sum.inl (jT₁ (toPrismSpace m Y₁ (t, y)))) =
      jT (toPrismSpace m Y (t, eT (Sum.inl y))))
    (hT₂ : ∀ t y, q (Sum.inr (jT₂ (toPrismSpace m Y₂ (t, y)))) =
      jT (toPrismSpace m Y (t, eT (Sum.inr y)))) :
    ∃ f g, IsSumTriangulation C C₁ C₂ q f g ∧ (∀ x, f (gA₁ x) = gA (pA x)) ∧
      (∀ y, f (gR₁ y) = gR (pR y)) ∧ (∀ x, g (gA₂ x) = gA (qA x)) ∧
      ∀ y, g (gR₂ y) = gR (qR y) := by
  obtain ⟨f, hfA, hfR⟩ := h₁.exists_vertexMap (gA := gA) (gR := gR) (pA := pA) (pR := pR)
  obtain ⟨g, hgA, hgR⟩ := h₂.exists_vertexMap (gA := gA) (gR := gR) (pA := qA) (pR := qR)
  have mA₁ : ∀ s ∈ A₁.faces, s.image pA ∈ A.faces := fun s => (hA.image_left_mem_iff s).2
  have mA₂ : ∀ s ∈ A₂.faces, s.image qA ∈ A.faces := fun s => (hA.image_right_mem_iff s).2
  have mR₁ : ∀ s ∈ R₁.faces, s.image pR ∈ R.faces := fun s => (hR.image_left_mem_iff s).2
  have mR₂ : ∀ s ∈ R₂.faces, s.image qR ∈ R.faces := fun s => (hR.image_right_mem_iff s).2
  have mT₁ : ∀ s ∈ T₁.faces, s.image pT ∈ T.faces := fun s => (hT.image_left_mem_iff s).2
  have mT₂ : ∀ s ∈ T₂.faces, s.image qT ∈ T.faces := fun s => (hT.image_right_mem_iff s).2
  refine ⟨f, g, ⟨h.strictMono_vertexMap h₁ hfA hfR hA.strictMono_left hR.strictMono_left,
    h.strictMono_vertexMap h₂ hgA hgR hA.strictMono_right hR.strictMono_right, fun x y => ?_,
    fun w => ?_, fun s => ⟨fun hs => ?_, ?_⟩, fun x hx hy => ?_, fun x hx hy => ?_⟩,
    hfA, hfR, hgA, hgR⟩
  · rcases h₁.cover x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases h₂.cover y with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hfA, hgA]; exact fun e => hA.ne _ _ (h.strictMono_left.injective e)
    · rw [hfA, hgR]; exact (h.lt _ _).ne'
    · rw [hfR, hgA]; exact (h.lt _ _).ne
    · rw [hfR, hgR]; exact fun e => hR.ne _ _ (h.strictMono_right.injective e)
  · rcases h.cover w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rcases hA.cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨_, hfA y⟩
      · exact Or.inr ⟨_, hgA y⟩
    · rcases hR.cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ⟨_, hfR y⟩
      · exact Or.inr ⟨_, hgR y⟩
  · rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases (hA.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · refine Or.inl ⟨_, (h₁.faces_iff _).2 (Or.inl ⟨u, hu, rfl⟩), ?_⟩
        rw [Finset.image_image, Finset.image_image, show f ∘ gA₁ = gA ∘ pA from funext hfA]
      · refine Or.inr ⟨_, (h₂.faces_iff _).2 (Or.inl ⟨u, hu, rfl⟩), ?_⟩
        rw [Finset.image_image, Finset.image_image, show g ∘ gA₂ = gA ∘ qA from funext hgA]
    · rcases (hR.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · refine Or.inl ⟨_, (h₁.faces_iff _).2 (Or.inr (Or.inl ⟨u, hu, rfl⟩)), ?_⟩
        rw [Finset.image_image, Finset.image_image, show f ∘ gR₁ = gR ∘ pR from funext hfR]
      · refine Or.inr ⟨_, (h₂.faces_iff _).2 (Or.inr (Or.inl ⟨u, hu, rfl⟩)), ?_⟩
        rw [Finset.image_image, Finset.image_image, show g ∘ gR₂ = gR ∘ qR from funext hgR]
    · rcases (hT.faces_iff _).1 ht.1 with ⟨u, hu, hus⟩ | ⟨u, hu, hus⟩
      · obtain ⟨u', hu', rfl⟩ := exists_prismFace_of_subset hT.strictMono_left hu ht hus
        refine Or.inl ⟨_, (h₁.faces_iff _).2 (Or.inr (Or.inr ⟨u', hu', rfl⟩)), ?_⟩
        rw [Finset.image_image, Finset.image_image,
          IsPrismGlued.vertexMap_comp_bandVertex hfA hfR hpa hpb]
      · obtain ⟨u', hu', rfl⟩ := exists_prismFace_of_subset hT.strictMono_right hu ht hus
        refine Or.inr ⟨_, (h₂.faces_iff _).2 (Or.inr (Or.inr ⟨u', hu', rfl⟩)), ?_⟩
        rw [Finset.image_image, Finset.image_image,
          IsPrismGlued.vertexMap_comp_bandVertex hgA hgR hqa hqb]
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact h.image_vertexMap_mem h₁ hfA hfR hpa hpb mA₁ mR₁ mT₁
        (fun _ _ => hT.strictMono_left.monotone.monotoneOn _) ht
    · exact h.image_vertexMap_mem h₂ hgA hgR hqa hqb mA₂ mR₂ mT₂
        (fun _ _ => hT.strictMono_right.monotone.monotoneOn _) ht
  · exact h.point_vertexMap h₁ hfA hfR hpa hpb (Φ := q ∘ Sum.inl) hA.strictMono_left.injective
      hR.strictMono_left.injective hT.strictMono_left.injective
      (fun _ _ => hT.strictMono_left.monotone.monotoneOn _) mA₁ mR₁ mT₁ hA.point_left hR.point_left
      hT.point_left hA₁ hR₁ hT₁ x hx hy
  · exact h.point_vertexMap h₂ hgA hgR hqa hqb (Φ := q ∘ Sum.inr) hA.strictMono_right.injective
      hR.strictMono_right.injective hT.strictMono_right.injective
      (fun _ _ => hT.strictMono_right.monotone.monotoneOn _) mA₂ mR₂ mT₂ hA.point_right hR.point_right
      hT.point_right hA₂ hR₂ hT₂ x hx hy

end ShortProofs.TuraevViro
