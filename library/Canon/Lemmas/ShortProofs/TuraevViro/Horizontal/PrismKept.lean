/-
The kept part of two triangulations glued along prisms with one second part.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SubTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum

/-!
# The kept part of triangulations glued along prisms

Two triangulations glued along a prism from different first parts and one second part, the prism
over one triangulation of the middle space, have one triangulation of the space made of the
second part and of the prism: its vertices are those of the second part, then those of the rim.

## Main results

* `ShortProofs.TuraevViro.IsPrismGlued.exists_keptPart`: the common triangulation.
-/

open Set Function TriangulationB DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open _root_.TuraevViro ShortProofs.TuraevViroExtended

/-- Maps which agree on the vertices of two points carry them to one point. -/
theorem map_eq_map_of_vertices {l r n n' : ℕ} {k : Fin l → Fin n} {g : Fin r → Fin n}
    {k' : Fin l → Fin n'} {g' : Fin r → Fin n'} (hk : Injective k) (hg : Injective g)
    (hk' : Injective k') (hg' : Injective g') (H : ∀ v y, k v = g y → k' v = g' y)
    {x : stdSimplex ℝ (Fin l)} {y : stdSimplex ℝ (Fin r)}
    (he : stdSimplex.map k x = stdSimplex.map g y) :
    stdSimplex.map k' x = stdSimplex.map g' y := by
  have hval : ∀ v w, k v = g w → x v = y w := fun v w h => by
    rw [← map_apply_injective hk x v, he, h, map_apply_injective hg]
  have hx : ∀ v, x v ≠ 0 → ∃ w, k v = g w := fun v hv => by
    rw [← map_apply_injective hk x v, he] at hv
    obtain ⟨w, hw, -⟩ := exists_of_map_ne_zero hv
    exact ⟨w, hw.symm⟩
  have hy : ∀ w, y w ≠ 0 → ∃ v, k v = g w := fun w hw => by
    rw [← map_apply_injective hg y w, ← he] at hw
    obtain ⟨v, hv, -⟩ := exists_of_map_ne_zero hw
    exact ⟨v, hv⟩
  refine stdSimplex.ext (funext fun i => ?_)
  show stdSimplex.map k' x i = stdSimplex.map g' y i
  by_cases hi : stdSimplex.map k' x i = 0
  · rw [hi]
    by_contra h0
    obtain ⟨w, rfl, hw⟩ := exists_of_map_ne_zero (Ne.symm h0)
    obtain ⟨v, hv⟩ := hy w hw
    rw [← H v w hv, map_apply_injective hk', hval v w hv] at hi
    exact hw hi
  · obtain ⟨v, rfl, hv⟩ := exists_of_map_ne_zero hi
    obtain ⟨w, hw⟩ := hx v hv
    rw [map_apply_injective hk', hval v w hw, H v w hw, map_apply_injective hg']

/-- Maps which agree on vertices have one image of a simplex. -/
theorem image_eq_image_of_vertices {l r n n' : ℕ} {k : Fin l → Fin n} {g : Fin r → Fin n}
    {k' : Fin l → Fin n'} {g' : Fin r → Fin n'} (H : ∀ v y, k v = g y → k' v = g' y)
    {s : Finset (Fin l)} {t : Finset (Fin r)} (he : s.image k = t.image g) :
    s.image k' = t.image g' := by
  ext i
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hw'⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem k hv)
    exact ⟨w, hw, (H v w hw'.symm).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem g hw)
    exact ⟨v, hv, H v w hv'⟩

variable {m : ℕ} {X X' XA XA' XR Y Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace XA] [TopologicalSpace XA'] [TopologicalSpace XR] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [TopologicalSpace Z]

namespace IsPrismGlued

variable {C : TriangulationB X} {A : TriangulationB XA} {C' : TriangulationB X'}
  {A' : TriangulationB XA'} {R : TriangulationB XR} {T : TriangulationB Y}
  {a : Fin T.numVertices → Fin A.numVertices} {a' : Fin T.numVertices → Fin A'.numVertices}
  {b : Fin T.numVertices → Fin R.numVertices} {jA : XA → X} {jA' : XA' → X'}
  {jR : XR → X} {jR' : XR → X'} {jT : PrismSpace m Y → X} {jT' : PrismSpace m Y → X'}
  {gA : Fin A.numVertices → Fin C.numVertices} {gA' : Fin A'.numVertices → Fin C'.numVertices}
  {gR : Fin R.numVertices → Fin C.numVertices} {gR' : Fin R.numVertices → Fin C'.numVertices}

open Classical in
/-- **The common triangulation of the second part and the prism.** -/
theorem exists_keptPart [CompactSpace Z] [T2Space X]
    (h : IsPrismGlued C A R T a b jA jR jT gA gR)
    (h' : IsPrismGlued C' A' R T a' b jA' jR' jT' gA' gR') {z : Z → X} {z' : Z → X'}
    {zR : XR → Z} {zT : PrismSpace m Y → Z} (hz : Continuous z) (hzi : Injective z)
    (hR : jR = z ∘ zR) (hR' : jR' = z' ∘ zR) (hT : jT = z ∘ zT) (hT' : jT' = z' ∘ zT)
    (hcover : ∀ w, w ∈ range zR ∨ w ∈ range zT) (ha : StrictMono a) (ha' : StrictMono a') :
    ∃ (K : TriangulationB Z) (k : Fin K.numVertices → Fin C.numVertices)
      (k' : Fin K.numVertices → Fin C'.numVertices),
      StrictMono k ∧ StrictMono k' ∧
      (∀ s ∈ K.faces, s.image k ∈ C.faces) ∧ (∀ s ∈ K.faces, s.image k' ∈ C'.faces) ∧
      (∀ (x : stdSimplex ℝ (Fin K.numVertices))
        (hx : (x : Fin K.numVertices → ℝ) ∈ K.complex.stdRealization)
        (hy : (stdSimplex.map k x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
        C.toHomeomorph ⟨_, hy⟩ = z (K.toHomeomorph ⟨_, hx⟩)) ∧
      (∀ (x : stdSimplex ℝ (Fin K.numVertices))
        (hx : (x : Fin K.numVertices → ℝ) ∈ K.complex.stdRealization)
        (hy : (stdSimplex.map k' x : Fin C'.numVertices → ℝ) ∈ C'.complex.stdRealization),
        C'.toHomeomorph ⟨_, hy⟩ = z' (K.toHomeomorph ⟨_, hx⟩)) ∧
      (∀ v, k v ∉ range gA → ∀ u, k v < gA u) ∧ (∀ v, k' v ∉ range gA' → ∀ u, k' v < gA' u) ∧
      (∀ y, ∃ v, k v = gR y ∧ k' v = gR' y) ∧
      ∀ u, ∃ v, k v = gA (a u) ∧ k' v = gA' (a' u) := by
  let β := bandVertex gA gR a b
  let β' := bandVertex gA' gR' a' b
  have hβ : Injective β := h.bandVertex_injective
  have hβ' : Injective β' := h'.bandVertex_injective
  have hprism : ∀ t ∈ T.prismFaces, ∀ t' ⊆ t, t'.Nonempty → t' ∈ T.prismFaces :=
    fun t ht t' hsub hne => (T.prismComplex.isRelLowerSet_faces ht).2 hsub hne
  let F : Set (Finset (Fin C.numVertices)) :=
    {s | (∃ t ∈ R.faces, t.image gR = s) ∨ ∃ t ∈ T.prismFaces, t.image β = s}
  have hFC : ∀ s ∈ F, s ∈ C.faces := fun s hs => (h.faces_iff s).2 (Or.inr hs)
  have hdown : ∀ s ∈ F, ∀ t : Finset (Fin C.numVertices), t ⊆ s → t.Nonempty → t ∈ F := by
    rintro s (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) u hu hne <;>
      obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hu
    · exact Or.inl ⟨t', R.down_closed t ht t' ht' (Finset.image_nonempty.1 hne), rfl⟩
    · exact Or.inr ⟨t', hprism t ht t' ht' (Finset.image_nonempty.1 hne), rfl⟩
  -- the points of the two parts
  have hptR : ∀ (y : stdSimplex ℝ (Fin R.numVertices))
      (hy : (y : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      ∃ hy' : (stdSimplex.map gR y : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization,
        C.toHomeomorph ⟨_, hy'⟩ = z (zR (R.toHomeomorph ⟨_, hy⟩)) := fun y hy => by
    have hm := map_mem_stdRealization (K := R.complex) (L := C.complex)
      h.strictMono_right.injective (fun s hs => hFC _ (Or.inl ⟨s, hs, rfl⟩)) (x := y) hy
    exact ⟨hm, (h.point_right y hy hm).trans (congrFun hR _)⟩
  have hptT : ∀ (y : stdSimplex ℝ (Fin (T.numVertices + T.numVertices)))
      (hy : (y : Fin (T.numVertices + T.numVertices) → ℝ) ∈ T.prismComplex.stdRealization),
      ∃ hy' : (stdSimplex.map β y : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization,
        C.toHomeomorph ⟨_, hy'⟩ =
          z (zT ((prismCylinder (m := m) T).toHomeomorph ⟨_, hy⟩)) := fun y hy => by
    have hm := map_mem_stdRealization (K := T.prismComplex) (L := C.complex)
      hβ (fun s hs => hFC _ (Or.inr ⟨s, hs, rfl⟩)) (x := y) hy
    exact ⟨hm, (h.point_band y hy hm).trans (congrFun hT _)⟩
  have hsame : ∀ {p q : stdSimplex ℝ (Fin C.numVertices)}
      {hp : (p : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization}
      {hq : (q : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization},
      C.toHomeomorph ⟨_, hp⟩ = C.toHomeomorph ⟨_, hq⟩ → p = q := fun e =>
    stdSimplex.ext (congrArg (fun w : C.complex.stdRealization => (w : Fin C.numVertices → ℝ))
      (C.toHomeomorph.injective e))
  have hrange : ∀ (p : stdSimplex ℝ (Fin C.numVertices))
      (hp : (p : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
      C.toHomeomorph ⟨_, hp⟩ ∈ range z ↔ carrier p ∈ F := by
    refine fun p hp => ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      rcases hcover w with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨⟨y, hy⟩, rfl⟩ := R.toHomeomorph.surjective q
        obtain ⟨hy', he⟩ := hptR ⟨y, R.complex.realization_subset_stdSimplex hy⟩ hy
        refine Or.inl ⟨_, (mem_stdRealization_iff R.complex
          ⟨y, R.complex.realization_subset_stdSimplex hy⟩).1 hy, ?_⟩
        rw [← carrier_map h.strictMono_right.injective, ← hsame (hw.symm.trans he.symm)]
      · obtain ⟨⟨y, hy⟩, rfl⟩ := (prismCylinder (m := m) T).toHomeomorph.surjective q
        obtain ⟨hy', he⟩ := hptT ⟨y, T.prismComplex.realization_subset_stdSimplex hy⟩ hy
        refine Or.inr ⟨_, (mem_stdRealization_iff T.prismComplex
          ⟨y, T.prismComplex.realization_subset_stdSimplex hy⟩).1 hy, ?_⟩
        rw [← carrier_map hβ, ← hsame (hw.symm.trans he.symm)]
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · obtain ⟨y, hy, rfl⟩ := exists_map_eq_of_carrier h.strictMono_right.injective he.symm
        obtain ⟨hy', e⟩ := hptR y ((mem_stdRealization_iff _ _).2 (hy ▸ ht))
        exact ⟨_, e.symm⟩
      · obtain ⟨y, hy, rfl⟩ := exists_map_eq_of_carrier hβ he.symm
        obtain ⟨hy', e⟩ := hptT y ((mem_stdRealization_iff _ _).2 (hy ▸ ht))
        exact ⟨_, e.symm⟩
  obtain ⟨K, k, hk, hkr, hkf, hpt⟩ := exists_subTriangulation C hz hzi F hFC hdown hrange
  -- a vertex of the kept part is one of the second part or one of the rim
  have hcases : ∀ v, (∃ y, k v = gR y) ∨ ∃ u, k v = gA (a u) := fun v => by
    rcases (hkf {v}).1 (K.singleton_mem v) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩ <;>
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (ht.symm.subset (Finset.mem_image_of_mem k
        (Finset.mem_singleton_self v)))
    · exact Or.inl ⟨x, hx.symm⟩
    · induction x using Fin.addCases with
      | left u => exact Or.inr ⟨u, hx.symm.trans (Fin.addCases_left u)⟩
      | right u => exact Or.inl ⟨_, hx.symm.trans (Fin.addCases_right u)⟩
  have hψ : ∀ v, ∃ v', (∀ y, k v = gR y → v' = gR' y) ∧
      ∀ u, k v = gA (a u) → v' = gA' (a' u) := fun v => by
    rcases hcases v with ⟨y, hy⟩ | ⟨u, hu⟩
    · exact ⟨gR' y, fun y' e => congrArg gR' (h.strictMono_right.injective (hy.symm.trans e)),
        fun u e => absurd (hy.symm.trans e) (h.lt _ _).ne⟩
    · exact ⟨gA' (a' u), fun y e => absurd (e.symm.trans hu) (h.lt _ _).ne,
        fun u' e => congrArg (gA' ∘ a')
          (ha.injective (h.strictMono_left.injective (hu.symm.trans e)))⟩
  choose k' hkR hkA using hψ
  have hk' : StrictMono k' := fun v w hvw => by
    rcases hcases v with ⟨y, hy⟩ | ⟨u, hu⟩ <;> rcases hcases w with ⟨y', hy'⟩ | ⟨u', hu'⟩
    · rw [hkR v y hy, hkR w y' hy']
      exact h'.strictMono_right (h.strictMono_right.lt_iff_lt.1 (hy' ▸ hy ▸ hk hvw))
    · rw [hkR v y hy, hkA w u' hu']
      exact h'.lt _ _
    · exact absurd (hy' ▸ hu ▸ hk hvw) (h.lt _ _).not_gt
    · rw [hkA v u hu, hkA w u' hu']
      exact h'.strictMono_left (ha' (ha.lt_iff_lt.1
        (h.strictMono_left.lt_iff_lt.1 (hu' ▸ hu ▸ hk hvw))))
  have hkβ : ∀ v x, k v = β x → k' v = β' x := fun v x e => by
    induction x using Fin.addCases with
    | left u =>
      simp only [β, β', bandVertex, Fin.addCases_left, Function.comp_apply] at e ⊢
      exact hkA v u e
    | right u =>
      simp only [β, β', bandVertex, Fin.addCases_right, Function.comp_apply] at e ⊢
      exact hkR v _ e
  have himg' : ∀ s ∈ K.faces, s.image k' ∈ C'.faces := fun s hs => (h'.faces_iff _).2 <| by
    rcases (hkf s).1 hs with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · exact Or.inr (Or.inl ⟨t, ht, (image_eq_image_of_vertices hkR he.symm).symm⟩)
    · exact Or.inr (Or.inr ⟨t, ht, (image_eq_image_of_vertices hkβ he.symm).symm⟩)
  have hlift : ∀ i, {i} ∈ F → ∃ v, k v = i := fun i hi => (hkr i).2 hi
  refine ⟨K, k, k', hk, hk', fun s hs => hFC _ ((hkf s).1 hs), himg',
    fun x hx hy => (hpt x hx).choose_spec, fun x hx hy => ?_, fun v hv u => ?_, fun v hv u => ?_,
    fun y => ?_, fun u => ?_⟩
  · obtain ⟨hx', he⟩ := hpt x hx
    rcases (hkf _).1 ((mem_stdRealization_iff _ x).1 hx) with ⟨t, ht, hte⟩ | ⟨t, ht, hte⟩ <;>
      rw [← carrier_map hk.injective] at hte
    · obtain ⟨y, hyt, hyx⟩ := exists_map_eq_of_carrier h.strictMono_right.injective hte.symm
      have hym : (y : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (hyt ▸ ht)
      obtain ⟨hy', e⟩ := hptR y hym
      have hK : K.toHomeomorph ⟨_, hx⟩ = zR (R.toHomeomorph ⟨_, hym⟩) := by
        refine hzi (he.symm.trans (Eq.trans ?_ e))
        exact congrArg C.toHomeomorph (Subtype.ext
          (congrArg (fun p : stdSimplex ℝ (Fin C.numVertices) => p.1) hyx.symm))
      rw [hK]
      have hmap := map_eq_map_of_vertices hk.injective h.strictMono_right.injective hk'.injective
        h'.strictMono_right.injective hkR hyx.symm
      refine Eq.trans ?_ ((h'.point_right y hym (hmap ▸ hy)).trans (congrFun hR' _))
      exact congrArg C'.toHomeomorph (Subtype.ext
        (congrArg (fun p : stdSimplex ℝ (Fin C'.numVertices) => p.1) hmap))
    · obtain ⟨y, hyt, hyx⟩ := exists_map_eq_of_carrier hβ hte.symm
      have hym : (y : Fin (T.numVertices + T.numVertices) → ℝ) ∈ T.prismComplex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (hyt ▸ ht)
      obtain ⟨hy', e⟩ := hptT y hym
      have hK : K.toHomeomorph ⟨_, hx⟩ =
          zT ((prismCylinder (m := m) T).toHomeomorph ⟨_, hym⟩) := by
        refine hzi (he.symm.trans (Eq.trans ?_ e))
        exact congrArg C.toHomeomorph (Subtype.ext
          (congrArg (fun p : stdSimplex ℝ (Fin C.numVertices) => p.1) hyx.symm))
      rw [hK]
      have hmap := map_eq_map_of_vertices hk.injective hβ hk'.injective hβ' hkβ hyx.symm
      refine Eq.trans ?_ ((h'.point_band y hym (hmap ▸ hy)).trans (congrFun hT' _))
      exact congrArg C'.toHomeomorph (Subtype.ext
        (congrArg (fun p : stdSimplex ℝ (Fin C'.numVertices) => p.1) hmap))
  · rcases h.cover (k v) with hA | ⟨y, hy⟩
    exacts [absurd hA hv, hy ▸ h.lt u y]
  · rcases h'.cover (k' v) with hA | ⟨y, hy⟩
    exacts [absurd hA hv, hy ▸ h'.lt u y]
  · obtain ⟨v, hv⟩ := hlift (gR y) (Or.inl ⟨{y}, R.singleton_mem y, Finset.image_singleton _ _⟩)
    exact ⟨v, hv, hkR v y hv⟩
  · obtain ⟨v, hv⟩ := hlift (gA (a u)) (Or.inr ⟨{Fin.castAdd _ u},
      T.prismComplex.singleton_mem _, by simp [β, bandVertex]⟩)
    exact ⟨v, hv, hkA v u hv⟩

end IsPrismGlued

end ShortProofs.TuraevViro
