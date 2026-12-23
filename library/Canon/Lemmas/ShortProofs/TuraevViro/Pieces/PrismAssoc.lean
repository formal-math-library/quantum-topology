/-
The two groupings of three parts joined by two prisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum

/-!
# Nested prism gluings

Three triangulations joined by two prisms, in the two groupings, are one triangulation: when a
map of the spaces carries the three parts and the two prisms of one to those of the other, the
correspondence of the vertices increases, respects the faces and lies over the map.

## Main results

* `ShortProofs.TuraevViro.IsPrismGlued.point_map`: the points of a glued triangulation under a
  map of the vertices, from those of the parts and of the prism.
* `ShortProofs.TuraevViro.IsPrismGlued.exists_nested_assoc`: the two groupings.
-/

open Set Function TriangulationB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open _root_.TuraevViro

namespace IsPrismGlued

variable {m : ℕ} {X XA XR Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
  [TopologicalSpace XR] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {C : TriangulationB X} {A : TriangulationB XA} {R : TriangulationB XR} {T : TriangulationB Y}
  {a : Fin T.numVertices → Fin A.numVertices} {b : Fin T.numVertices → Fin R.numVertices}
  {jA : XA → X} {jR : XR → X} {jT : PrismSpace m Y → X}
  {gA : Fin A.numVertices → Fin C.numVertices} {gR : Fin R.numVertices → Fin C.numVertices}
  (h : IsPrismGlued C A R T a b jA jR jT gA gR)

include h in
/-- Points carried into the second part and then into the whole. -/
theorem point_right_comp {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {Z : Type*}
    {pt : K.stdRealization → Z} {f : Fin n → Fin R.numVertices} (hf : Injective f)
    (hmem : ∀ s ∈ K.faces, s.image f ∈ R.faces) {φ : Z → XR}
    (hφ : ∀ (x : stdSimplex ℝ (Fin n)) (hx : (x : Fin n → ℝ) ∈ K.stdRealization)
      (hy : (stdSimplex.map f x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      R.toHomeomorph ⟨_, hy⟩ = φ (pt ⟨_, hx⟩))
    (x : stdSimplex ℝ (Fin n)) (hx : (x : Fin n → ℝ) ∈ K.stdRealization)
    (hy : (stdSimplex.map (gR ∘ f) x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization) :
    C.toHomeomorph ⟨_, hy⟩ = jR (φ (pt ⟨_, hx⟩)) := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  have hm : (stdSimplex.map f x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization :=
    mem_iUnion₂.2 ⟨_, hmem s hs, map_mem_closedFace hf hxs⟩
  have e : stdSimplex.map gR (stdSimplex.map f x) = stdSimplex.map (gR ∘ f) x :=
    stdSimplex.map_comp_apply _ _ _
  rw [← hφ x hx hm, ← h.point_right _ hm (e.symm ▸ hy)]
  exact congrArg C.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e.symm))

include h in
/-- A map of the vertices carries the points of a glued triangulation when it does those of the
two parts and of the prism. -/
theorem point_map {Z : Type*} [TopologicalSpace Z] {S : TriangulationB Z}
    {σ : Fin C.numVertices → Fin S.numVertices} {Φ : X → Z}
    (hA : ∀ (x : stdSimplex ℝ (Fin A.numVertices))
      (hx : (x : Fin A.numVertices → ℝ) ∈ A.complex.stdRealization)
      (hy : (stdSimplex.map (σ ∘ gA) x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (jA (A.toHomeomorph ⟨_, hx⟩)))
    (hR : ∀ (x : stdSimplex ℝ (Fin R.numVertices))
      (hx : (x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization)
      (hy : (stdSimplex.map (σ ∘ gR) x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (jR (R.toHomeomorph ⟨_, hx⟩)))
    (hT : ∀ (x : stdSimplex ℝ (Fin (T.numVertices + T.numVertices)))
      (hx : (x : Fin (T.numVertices + T.numVertices) → ℝ) ∈ T.prismComplex.stdRealization)
      (hy : (stdSimplex.map (σ ∘ bandVertex gA gR a b) x : Fin S.numVertices → ℝ) ∈
        S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (jT ((prismCylinder (m := m) T).toHomeomorph ⟨_, hx⟩)))
    (x : stdSimplex ℝ (Fin C.numVertices))
    (hx : (x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization)
    (hy : (stdSimplex.map σ x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization) :
    S.toHomeomorph ⟨_, hy⟩ = Φ (C.toHomeomorph ⟨_, hx⟩) := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h.strictMono_left.injective hxs
    obtain rfl : stdSimplex.map gA z = x := Subtype.ext hzx
    have e : stdSimplex.map σ (stdSimplex.map gA z) = stdSimplex.map (σ ∘ gA) z :=
      stdSimplex.map_comp_apply _ _ _
    rw [h.point_left z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, ← hA z _ (e ▸ hy)]
    exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h.strictMono_right.injective hxs
    obtain rfl : stdSimplex.map gR z = x := Subtype.ext hzx
    have e : stdSimplex.map σ (stdSimplex.map gR z) = stdSimplex.map (σ ∘ gR) z :=
      stdSimplex.map_comp_apply _ _ _
    rw [h.point_right z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, ← hR z _ (e ▸ hy)]
    exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h.bandVertex_injective hxs
    obtain rfl : stdSimplex.map (bandVertex gA gR a b) z = x := Subtype.ext hzx
    have e : stdSimplex.map σ (stdSimplex.map (bandVertex gA gR a b) z) =
        stdSimplex.map (σ ∘ bandVertex gA gR a b) z :=
      stdSimplex.map_comp_apply _ _ _
    rw [h.point_band z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, ← hT z _ (e ▸ hy)]
    exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))

include h in
/-- A face of the first part is one of the whole. -/
theorem image_left_mem {t : Finset (Fin A.numVertices)} (ht : t ∈ A.faces) :
    t.image gA ∈ C.faces :=
  (h.faces_iff _).2 (Or.inl ⟨t, ht, rfl⟩)

include h in
/-- A face of the second part is one of the whole. -/
theorem image_right_mem {t : Finset (Fin R.numVertices)} (ht : t ∈ R.faces) :
    t.image gR ∈ C.faces :=
  (h.faces_iff _).2 (Or.inr (Or.inl ⟨t, ht, rfl⟩))

include h in
/-- A face of the prism is one of the whole. -/
theorem image_band_mem {t : Finset (Fin (T.numVertices + T.numVertices))}
    (ht : t ∈ T.prismFaces) : t.image (bandVertex gA gR a b) ∈ C.faces :=
  (h.faces_iff _).2 (Or.inr (Or.inr ⟨t, ht, rfl⟩))

end IsPrismGlued

/-- **The two groupings of three parts joined by two prisms** are one triangulation, over a map
of the spaces which carries the parts and the prisms to each other. -/
theorem IsPrismGlued.exists_nested_assoc {m : ℕ} {XP XQ XS Y Y' X₁₂ X₂₃ X₁ X₂ : Type*}
    [TopologicalSpace XP] [TopologicalSpace XQ] [TopologicalSpace XS] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y'] [TopologicalSpace X₁₂] [TopologicalSpace X₂₃]
    [TopologicalSpace X₁] [TopologicalSpace X₂]
    {P : TriangulationB XP} {Q : TriangulationB XQ} {S : TriangulationB XS}
    {TB : TriangulationB Y} {TE : TriangulationB Y'} {C₁₂ : TriangulationB X₁₂}
    {C₂₃ : TriangulationB X₂₃} {C₁ : TriangulationB X₁} {C₂ : TriangulationB X₂}
    {a₁ : Fin TB.numVertices → Fin P.numVertices} {b₁ : Fin TB.numVertices → Fin Q.numVertices}
    {a₂ : Fin TE.numVertices → Fin Q.numVertices} {b₂ : Fin TE.numVertices → Fin S.numVertices}
    {a₃ : Fin TE.numVertices → Fin C₁₂.numVertices}
    {b₄ : Fin TB.numVertices → Fin C₂₃.numVertices}
    {jP : XP → X₁₂} {jQ : XQ → X₁₂} {jT : PrismSpace m Y → X₁₂}
    {gA : Fin P.numVertices → Fin C₁₂.numVertices} {gR : Fin Q.numVertices → Fin C₁₂.numVertices}
    {lQ : XQ → X₂₃} {lS : XS → X₂₃} {lT : PrismSpace m Y' → X₂₃}
    {hA : Fin Q.numVertices → Fin C₂₃.numVertices} {hR : Fin S.numVertices → Fin C₂₃.numVertices}
    {JP : X₁₂ → X₁} {JS : XS → X₁} {JT : PrismSpace m Y' → X₁}
    {GA : Fin C₁₂.numVertices → Fin C₁.numVertices} {GR : Fin S.numVertices → Fin C₁.numVertices}
    {KP : XP → X₂} {KQ : X₂₃ → X₂} {KT : PrismSpace m Y → X₂}
    {HA : Fin P.numVertices → Fin C₂.numVertices} {HR : Fin C₂₃.numVertices → Fin C₂.numVertices}
    (h₁₂ : IsPrismGlued C₁₂ P Q TB a₁ b₁ jP jQ jT gA gR)
    (h₂₃ : IsPrismGlued C₂₃ Q S TE a₂ b₂ lQ lS lT hA hR)
    (h₁ : IsPrismGlued C₁ C₁₂ S TE a₃ b₂ JP JS JT GA GR)
    (h₂ : IsPrismGlued C₂ P C₂₃ TB a₁ b₄ KP KQ KT HA HR)
    (ha₃ : ∀ u, a₃ u = gR (a₂ u)) (hb₄ : ∀ u, b₄ u = hA (b₁ u)) (Φ : X₁ → X₂)
    (hP : ∀ x, Φ (JP (jP x)) = KP x) (hQ : ∀ x, Φ (JP (jQ x)) = KQ (lQ x))
    (hS : ∀ x, Φ (JS x) = KQ (lS x)) (hT : ∀ x, Φ (JP (jT x)) = KT x)
    (hT' : ∀ x, Φ (JT x) = KQ (lT x)) :
    ∃ τ : Fin C₁.numVertices ≃ Fin C₂.numVertices, StrictMono τ ∧
      (∀ x, τ (GA (gA x)) = HA x) ∧ (∀ x, τ (GA (gR x)) = HR (hA x)) ∧
      (∀ x, τ (GR x) = HR (hR x)) ∧ (∀ s, s.image τ ∈ C₂.faces ↔ s ∈ C₁.faces) ∧
      ∀ (x : stdSimplex ℝ (Fin C₁.numVertices))
        (hx : (x : Fin C₁.numVertices → ℝ) ∈ C₁.complex.stdRealization)
        (hy : (stdSimplex.map τ x : Fin C₂.numVertices → ℝ) ∈ C₂.complex.stdRealization),
        C₂.toHomeomorph ⟨_, hy⟩ = Φ (C₁.toHomeomorph ⟨_, hx⟩) := by
  classical
  obtain ⟨κ, hκA, hκR⟩ := h₁₂.exists_vertexMap (gA := HA) (gR := HR)
    (pA := (id : Fin P.numVertices → _)) (pR := hA)
  obtain ⟨σ, hσA, hσS⟩ := h₁.exists_vertexMap
    (gA := (id : Fin C₂.numVertices → Fin C₂.numVertices)) (gR := HR) (pA := κ) (pR := hR)
  have hκ : StrictMono κ :=
    h₂.strictMono_vertexMap h₁₂ hκA hκR strictMono_id h₂₃.strictMono_left
  have hlt : ∀ y x, HR (hR y) < κ x := fun y x => by
    rcases h₁₂.cover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [hκA]
      exact h₂.lt _ _
    · rw [hκR]
      exact h₂.strictMono_right (h₂₃.lt _ _)
  have hmono : StrictMono σ := fun u v huv => by
    rcases h₁.cover u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases h₁.cover v with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hσA, hσA]
      exact hκ (h₁.strictMono_left.lt_iff_lt.1 huv)
    · exact absurd huv (h₁.lt x y).asymm
    · rw [hσS, hσA]
      exact hlt x y
    · rw [hσS, hσS]
      exact h₂.strictMono_right (h₂₃.strictMono_right (h₁.strictMono_right.lt_iff_lt.1 huv))
  have eA : ∀ x, σ (GA (gA x)) = HA x := fun x => (hσA _).trans (hκA x)
  have eQ : ∀ x, σ (GA (gR x)) = HR (hA x) := fun x => (hσA _).trans (hκR x)
  have hsurj : Surjective σ := fun w => by
    rcases h₂.cover w with ⟨p, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨_, eA p⟩
    · rcases h₂₃.cover c with ⟨q, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨_, eQ q⟩
      · exact ⟨_, hσS s⟩
  have fA : (σ ∘ GA) ∘ gA = HA := funext eA
  have fQ : (σ ∘ GA) ∘ gR = HR ∘ hA := funext eQ
  have fS : σ ∘ GR = HR ∘ hR := funext hσS
  have fB : (σ ∘ GA) ∘ bandVertex gA gR a₁ b₁ = bandVertex HA HR a₁ b₄ := funext fun v => by
    induction v using Fin.addCases <;>
      simp only [Function.comp_apply, bandVertex, Fin.addCases_left, Fin.addCases_right, eA, eQ,
        hb₄]
  have fE : σ ∘ bandVertex GA GR a₃ b₂ = HR ∘ bandVertex hA hR a₂ b₂ := funext fun v => by
    induction v using Fin.addCases <;>
      simp only [Function.comp_apply, bandVertex, Fin.addCases_left, Fin.addCases_right, ha₃, eQ,
        hσS]
  let τ := Equiv.ofBijective σ ⟨hmono.injective, hsurj⟩
  refine ⟨τ, hmono, eA, eQ, hσS, fun s => ⟨fun hs => ?_, fun hs => ?_⟩, ?_⟩
  · change s.image σ ∈ C₂.faces at hs
    suffices hcov : ∃ s' ∈ C₁.faces, s'.image σ = s.image σ by
      obtain ⟨s', hs', he⟩ := hcov
      exact Finset.image_injective hmono.injective he ▸ hs'
    rcases (h₂.faces_iff _).1 hs with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩ <;> rw [← he]
    · refine ⟨_, h₁.image_left_mem (h₁₂.image_left_mem ht), ?_⟩
      rw [Finset.image_image, Finset.image_image, fA]
    · rcases (h₂₃.faces_iff _).1 ht with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · refine ⟨_, h₁.image_left_mem (h₁₂.image_right_mem hv), ?_⟩
        rw [Finset.image_image, Finset.image_image, Finset.image_image, fQ]
      · refine ⟨_, h₁.image_right_mem hv, ?_⟩
        rw [Finset.image_image, Finset.image_image, fS]
      · refine ⟨_, h₁.image_band_mem hv, ?_⟩
        rw [Finset.image_image, Finset.image_image, fE]
    · refine ⟨_, h₁.image_left_mem (h₁₂.image_band_mem ht), ?_⟩
      rw [Finset.image_image, Finset.image_image, fB]
  · show s.image σ ∈ C₂.faces
    rcases (h₁.faces_iff _).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases (h₁₂.faces_iff _).1 ht with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
        rw [Finset.image_image, Finset.image_image]
      · rw [fA]
        exact h₂.image_left_mem hv
      · rw [fQ, ← Finset.image_image]
        exact h₂.image_right_mem (h₂₃.image_left_mem hv)
      · rw [fB]
        exact h₂.image_band_mem hv
    · rw [Finset.image_image, fS, ← Finset.image_image]
      exact h₂.image_right_mem (h₂₃.image_right_mem ht)
    · rw [Finset.image_image, fE, ← Finset.image_image]
      exact h₂.image_right_mem (h₂₃.image_band_mem ht)
  · refine h₁.point_map (σ := σ) (h₁₂.point_map (σ := σ ∘ GA) (Φ := Φ ∘ JP) ?_ ?_ ?_) ?_ ?_
    · intro x hx
      rw [fA]
      intro hy
      exact (h₂.point_left x hx hy).trans (hP _).symm
    · intro x hx
      rw [fQ]
      intro hy
      exact (h₂.point_right_comp h₂₃.strictMono_left.injective
        (fun _ => h₂₃.image_left_mem) h₂₃.point_left x hx hy).trans (hQ _).symm
    · intro x hx
      rw [fB]
      intro hy
      exact (h₂.point_band x hx hy).trans (hT _).symm
    · intro x hx
      rw [fS]
      intro hy
      exact (h₂.point_right_comp h₂₃.strictMono_right.injective
        (fun _ => h₂₃.image_right_mem) h₂₃.point_right x hx hy).trans (hS _).symm
    · intro x hx
      rw [fE]
      intro hy
      exact (h₂.point_right_comp h₂₃.bandVertex_injective
        (fun _ => h₂₃.image_band_mem) h₂₃.point_band x hx hy).trans (hT' _).symm

end ShortProofs.TuraevViro
