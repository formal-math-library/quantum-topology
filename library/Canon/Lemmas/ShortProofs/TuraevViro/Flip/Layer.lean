/-
A tetrahedron layered on boundary triangles of a triangulated manifold.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Cone

/-!
# Layering a simplex on the boundary

The facets of a simplex `A ∪ B` opposite to the vertices `A` lie in the boundary of a triangulated
compact manifold.  Covered by the simplex, they leave a triangulation of the manifold in which
the facets opposite to the vertices `B` are in the boundary, parametrised in any prescribed way,
and the rest of the boundary keeps its points.  The simplex becomes the segments that hang below
the old facets, and these are absorbed by a collar.

## Main results

* `exists_layered_triangulation`: the triangulation.
-/

open Set AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {A B : Finset (Fin n)}

/-- The direction across a simplex `A ∪ B` from the facets opposite `A` to those opposite `B`. -/
def acrossVec (A B : Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ B then (A.card : ℝ) else 0) - if i ∈ A then (B.card : ℝ) else 0

/-- The coordinates of a simplex moved across it. -/
def acrossMove (A B : Finset (Fin n)) (x : Fin n → ℝ) (r : ℝ) : Fin n → ℝ :=
  x + r • acrossVec A B

/-- How far a point can be moved across a simplex towards the facets opposite `A`. -/
def acrossHeight {A : Finset (Fin n)} (hA : A.Nonempty) (B : Finset (Fin n)) (x : Fin n → ℝ) :
    ℝ :=
  A.inf' hA x / B.card

/-- The move in the other direction. -/
theorem acrossMove_symm (x : Fin n → ℝ) (r : ℝ) : acrossMove B A x r = acrossMove A B x (-r) := by
  funext i
  simp only [acrossMove, acrossVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Two moves make one. -/
theorem acrossMove_add (x : Fin n → ℝ) (r r' : ℝ) :
    acrossMove A B (acrossMove A B x r) r' = acrossMove A B x (r + r') := by
  simp [acrossMove, add_smul, add_assoc]

/-- The move by nothing. -/
theorem acrossMove_zero (x : Fin n → ℝ) : acrossMove A B x 0 = x := by simp [acrossMove]

/-- A height is nonnegative where the coordinates are. -/
theorem acrossHeight_nonneg (hA : A.Nonempty) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ acrossHeight hA B x :=
  div_nonneg (Finset.le_inf' _ _ fun i _ => hx i) (Nat.cast_nonneg _)

/-- The height is continuous. -/
theorem continuous_acrossHeight (hA : A.Nonempty) : Continuous (acrossHeight hA B) :=
  (Continuous.finset_inf'_apply hA fun i _ => continuous_apply i).div_const _

/-- The height is zero on the facets opposite `A`. -/
theorem acrossHeight_eq_zero (hA : A.Nonempty) {x : Fin n → ℝ}
    (hx : x ∈ facetsOpposite (A ∪ B) A) : acrossHeight hA B x = 0 := by
  obtain ⟨hx, i, hi, h0⟩ := hx
  have : A.inf' hA x = 0 :=
    le_antisymm ((Finset.inf'_le _ hi).trans h0.le) (Finset.le_inf' _ _ fun j _ => hx.1.1 j)
  simp [acrossHeight, this]

/-- The height is at most each coordinate. -/
theorem mul_acrossHeight_le (hA : A.Nonempty) (hB : B.Nonempty) (x : Fin n → ℝ) {i : Fin n}
    (hi : i ∈ A) : acrossHeight hA B x * B.card ≤ x i := by
  rw [acrossHeight, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hB.card_pos.ne')]
  exact Finset.inf'_le _ hi

section

variable (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)

include hAB

/-- A moved point at the two kinds of vertices. -/
theorem acrossMove_apply (x : Fin n → ℝ) (r : ℝ) :
    (∀ i ∈ A, acrossMove A B x r i = x i - r * B.card) ∧
      (∀ i ∈ B, acrossMove A B x r i = x i + r * A.card) ∧
      ∀ i ∉ A ∪ B, acrossMove A B x r i = x i := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · simp [acrossMove, acrossVec, hi, Finset.disjoint_left.1 hAB hi, sub_eq_add_neg]
  · simp [acrossMove, acrossVec, hi, Finset.disjoint_right.1 hAB hi]
  · simp only [Finset.mem_union, not_or] at hi
    simp [acrossMove, acrossVec, hi.1, hi.2]

/-- A moved point stays in the simplex while its coordinates stay nonnegative. -/
theorem acrossMove_mem {x : Fin n → ℝ} (hx : x ∈ closedFace (A ∪ B)) {r : ℝ}
    (ha : ∀ i ∈ A, r * B.card ≤ x i) (hb : ∀ i ∈ B, 0 ≤ x i + r * A.card) :
    acrossMove A B x r ∈ closedFace (A ∪ B) := by
  obtain ⟨e1, e2, e3⟩ := acrossMove_apply hAB x r
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => (e3 i hi).trans (hx.2 i hi)⟩
  · by_cases hi : i ∈ A ∪ B
    · rcases Finset.mem_union.1 hi with h | h
      · rw [e1 i h]; linarith [ha i h]
      · rw [e2 i h]; exact hb i h
    · rw [e3 i hi, hx.2 i hi]
  · have h := sum_eq_one_of_mem_closedFace hx
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B))
      fun i _ hi => (e3 i hi).trans (hx.2 i hi), Finset.sum_union hAB,
      Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    rw [Finset.sum_union hAB] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith

include hA hB

/-- The height of a moved point. -/
theorem acrossHeight_acrossMove (x : Fin n → ℝ) (r : ℝ) :
    acrossHeight hA B (acrossMove A B x r) = acrossHeight hA B x - r := by
  have hc : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.card_pos.ne'
  have h : A.inf' hA (acrossMove A B x r) = A.inf' hA x - r * B.card := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i hi => ?_)
    · obtain ⟨i, hi, he⟩ := A.exists_mem_eq_inf' hA x
      exact (Finset.inf'_le _ hi).trans_eq (by rw [(acrossMove_apply hAB x r).1 i hi, he])
    · rw [(acrossMove_apply hAB x r).1 i hi]
      linarith [Finset.inf'_le x hi]
  rw [acrossHeight, h, acrossHeight, sub_div, mul_div_assoc, div_self hc, mul_one]

/-- A point moved by its height lands on the facets opposite `A`. -/
theorem acrossMove_height_mem {x : Fin n → ℝ} (hx : x ∈ closedFace (A ∪ B)) :
    acrossMove A B x (acrossHeight hA B x) ∈ facetsOpposite (A ∪ B) A := by
  have h0 := acrossHeight_nonneg hA (B := B) hx.1.1
  refine ⟨acrossMove_mem hAB hx (fun i hi => mul_acrossHeight_le hA hB x hi)
    fun i _ => add_nonneg (hx.1.1 i) (by positivity), ?_⟩
  obtain ⟨i, hi, he⟩ := A.exists_mem_eq_inf' hA x
  refine ⟨i, hi, ?_⟩
  rw [(acrossMove_apply hAB x _).1 i hi, acrossHeight, he,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hB.card_pos.ne'), sub_self]

/-- Across and back. -/
theorem acrossMove_back {y : Fin n → ℝ} (hy : y ∈ facetsOpposite (A ∪ B) A) (r : ℝ) :
    acrossMove A B (acrossMove B A y r) (acrossHeight hA B (acrossMove B A y r)) = y := by
  rw [acrossMove_symm (A := A) (B := B) y, acrossHeight_acrossMove hA hB hAB,
    acrossHeight_eq_zero hA hy, acrossMove_add]
  simp [acrossMove_zero]

/-- **A map of the boundary of a simplex**: the identity on the facets opposite `A` and
prescribed, through the projection to them, on those opposite `B`. -/
theorem exists_boundaryMap {φ : (Fin n → ℝ) → Fin n → ℝ}
    (hφ : ContinuousOn φ (facetsOpposite (A ∪ B) B))
    (hbij : BijOn φ (facetsOpposite (A ∪ B) B) (facetsOpposite (A ∪ B) A))
    (hside : ∀ x ∈ facetsOpposite (A ∪ B) B, x ∈ facetsOpposite (A ∪ B) A → φ x = x) :
    ∃ Ψ : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn Ψ (closedFace (A ∪ B)) ∧
      BijOn Ψ (closedFace (A ∪ B)) (closedFace (A ∪ B)) ∧
      (∀ x ∈ facetsOpposite (A ∪ B) A, Ψ x = x) ∧
      ∀ x ∈ facetsOpposite (A ∪ B) B,
        Ψ x = acrossMove B A (φ x) (acrossHeight hB A (φ x)) := by
  classical
  set s := A ∪ B with hs
  set D := facetsOpposite s A with hD
  set U := facetsOpposite s B with hU
  have hbdry : facetsOpposite s s = D ∪ U := by
    ext x
    simp only [facetsOpposite, hD, hU, mem_union, mem_ofPred_eq, hs, Finset.mem_union, or_and_right,
      exists_or, and_or_left]
  let lift : (Fin n → ℝ) → Fin n → ℝ := fun y => acrossMove B A y (acrossHeight hB A y)
  let proj : (Fin n → ℝ) → Fin n → ℝ := fun z => acrossMove A B z (acrossHeight hA B z)
  have hlift : ∀ y ∈ D, lift y ∈ U := fun y hy => by
    have h := acrossMove_height_mem hB hA hAB.symm (by rw [Finset.union_comm]; exact hy.1)
    rwa [Finset.union_comm] at h
  have hproj : ∀ y ∈ D, proj (lift y) = y := fun y hy => acrossMove_back hA hB hAB hy _
  have hlift0 : ∀ z ∈ U, ∃ y ∈ D, lift y = z := fun z hz =>
    ⟨proj z, acrossMove_height_mem hA hB hAB hz.1,
      acrossMove_back hB hA hAB.symm (by rwa [Finset.union_comm]) _⟩
  let ψ : (Fin n → ℝ) → Fin n → ℝ := fun x => if x ∈ D then x else lift (φ x)
  have hψD : ∀ x ∈ D, ψ x = x := fun x hx => if_pos hx
  have hψU : ∀ x ∈ U, ψ x = lift (φ x) := fun x hx => by
    by_cases h : x ∈ D
    · have h0 : acrossHeight hB A x = 0 := acrossHeight_eq_zero hB (by rwa [Finset.union_comm])
      rw [hψD x h, hside x hx h]
      simp [lift, h0, acrossMove_zero]
    · exact if_neg h
  have hDc : IsClosed D := isClosed_facetsOpposite _ _
  have hUc : IsClosed U := isClosed_facetsOpposite _ _
  have hliftc : Continuous lift :=
    continuous_id.add ((continuous_acrossHeight hB).smul continuous_const)
  have hcont : ContinuousOn ψ (facetsOpposite s s) := by
    rw [hbdry]
    exact (continuousOn_id.congr hψD).union_of_isClosed
      ((hliftc.comp_continuousOn hφ).congr hψU) hDc hUc
  have hne : (facetsOpposite s s).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨Pi.single a 1, ⟨single_mem_stdSimplex ℝ a, fun i hi => Pi.single_eq_of_ne
      (fun e => hi (by simp [hs, e, ha])) _⟩, b, by simp [hs, hb], Pi.single_eq_of_ne
      (fun e : b = a => Finset.disjoint_left.1 hAB ha (e ▸ hb)) _⟩
  have hbij' : BijOn ψ (facetsOpposite s s) (facetsOpposite s s) := by
    rw [hbdry]
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun z hz => ?_⟩
    · rcases hx with h | h
      · rw [hψD x h]; exact Or.inl h
      · rw [hψU x h]; exact Or.inr (hlift _ (hbij.mapsTo h))
    · have cross : ∀ p ∈ D, ∀ q ∈ U, ψ p = ψ q → p = q := fun p hp q hq h => by
        rw [hψD p hp, hψU q hq] at h
        have hp' : p ∈ U := h ▸ hlift _ (hbij.mapsTo hq)
        have h1 : lift (φ p) = lift (φ q) := by rw [← hψU p hp', hψD p hp, h]
        have h2 := congrArg proj h1
        rw [hproj _ (hbij.mapsTo hp'), hproj _ (hbij.mapsTo hq)] at h2
        exact hbij.injOn hp' hq h2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rwa [hψD x hx, hψD y hy] at h
      · exact cross x hx y hy h
      · exact (cross y hy x hx h.symm).symm
      · rw [hψU x hx, hψU y hy] at h
        have h2 := congrArg proj h
        rw [hproj _ (hbij.mapsTo hx), hproj _ (hbij.mapsTo hy)] at h2
        exact hbij.injOn hx hy h2
    · rcases hz with hz | hz
      · exact ⟨z, Or.inl hz, hψD z hz⟩
      · obtain ⟨y, hy, rfl⟩ := hlift0 z hz
        obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
        exact ⟨x, Or.inr hx, hψU x hx⟩
  obtain ⟨Ψ, h1, h2, h3⟩ :=
    exists_bijOn_closedFace (hA.mono Finset.subset_union_left) hne hcont hbij'
  exact ⟨Ψ, h1, h2, fun x hx => (h3 (hbdry ▸ Or.inl hx)).trans (hψD x hx),
    fun x hx => (h3 (hbdry ▸ Or.inr hx)).trans (hψU x hx)⟩

end

variable {X : Type*} [TopologicalSpace X]

open TopManifold in
/-- **A simplex layered on boundary facets.**  In a triangulated compact manifold let `A` be no
simplex, let the facets of `A ∪ B` opposite to `A` be simplices in the boundary, and let them
contain every boundary point with weight at all of `B`.  Then the complex with the simplex `A ∪ B`
added triangulates the manifold, with any given parametrisation `g` of these facets by those
opposite to `B` that agrees on their rim, with the same points on the rest of the boundary and on
any closed set `F` off the boundary. -/
theorem exists_layered_triangulation {m : ℕ} [NeZero m] [CompactSpace X]
    (hX : IsTopologicalManifold m X) (T : TriangulationB X) {A B : Finset (Fin T.numVertices)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hfacet : ∀ i ∈ A, (A ∪ B).erase i ∈ T.faces) (hnew : A ∉ T.faces)
    (hbottom : ∀ x, x.1 ∈ closedFace (A ∪ B) → T.toHomeomorph x ∈ boundary m X)
    (hboundary : ∀ x, T.toHomeomorph x ∈ boundary m X → (∀ i ∈ B, x.1 i ≠ 0) →
      x.1 ∈ closedFace (A ∪ B))
    (g : (Fin T.numVertices → ℝ) → X)
    (hg : ContinuousOn g (facetsOpposite (A ∪ B) B))
    (hginj : InjOn g (facetsOpposite (A ∪ B) B))
    (hgim : g '' facetsOpposite (A ∪ B) B = T.toHomeomorph '' {x | x.1 ∈ closedFace (A ∪ B)})
    (hside : ∀ x, x.1 ∈ facetsOpposite (A ∪ B) B → g x.1 = T.toHomeomorph x)
    {F : Set X} (hF : IsClosed F) (hFb : Disjoint F (boundary m X)) :
    ∃ T' : TriangulationB X, ∃ e : T'.numVertices = T.numVertices,
      (∀ s, s ∈ T'.faces ↔ s.image (Fin.cast e) ∈ T.faces ∨
        s.Nonempty ∧ s.image (Fin.cast e) ⊆ A ∪ B) ∧
      (∀ y : ↥(⋃ s ∈ T'.faces, closedFace s), ∀ x : ↥(⋃ s ∈ T.faces, closedFace s),
        (∀ i, y.1 i = x.1 (Fin.cast e i)) → T.toHomeomorph x ∈ boundary m X →
        (∃ i ∈ B, x.1 i = 0) → T'.toHomeomorph y = T.toHomeomorph x) ∧
      (∀ y : ↥(⋃ s ∈ T'.faces, closedFace s), ∀ x : ↥(⋃ s ∈ T.faces, closedFace s),
        (∀ i, y.1 i = x.1 (Fin.cast e i)) → T.toHomeomorph x ∈ F →
          T'.toHomeomorph y = T.toHomeomorph x) ∧
      ∀ y : ↥(⋃ s ∈ T'.faces, closedFace s),
        (fun i => y.1 (Fin.cast e.symm i)) ∈ facetsOpposite (A ∪ B) B →
        T'.toHomeomorph y = g fun i => y.1 (Fin.cast e.symm i) := by
  classical
  set s : Finset (Fin T.numVertices) := A ∪ B with hs
  let R : Set (Fin T.numVertices → ℝ) := ⋃ t ∈ T.faces, closedFace t
  have hRD : ∀ x ∈ facetsOpposite s A, x ∈ R := fun x ⟨hx, i, hi, h0⟩ =>
    mem_biUnion (hfacet i hi) ⟨hx.1, fun j hj => by
      by_cases hji : j = i
      · rw [hji, h0]
      · exact hx.2 j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)⟩
  have hRs : ∀ x ∈ R, x ∈ closedFace s → x ∈ facetsOpposite s A := fun x hx hxs => by
    refine ⟨hxs, ?_⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    by_contra! h
    exact hnew (T.down_closed t ht A (fun i hi => by_contra fun hit => h i hi (hxt.2 i hit)) hA)
  have : Nonempty X := by
    obtain ⟨a, -⟩ := hA
    exact ⟨T.toHomeomorph ⟨_, mem_biUnion (T.singleton_mem a)
      (show Pi.single a (1 : ℝ) ∈ closedFace {a} from ⟨single_mem_stdSimplex ℝ a,
        fun i hi => Pi.single_eq_of_ne (by simpa using hi) _⟩)⟩⟩
  let j : (Fin T.numVertices → ℝ) → X := fun x =>
    if h : x ∈ R then T.toHomeomorph ⟨x, h⟩ else Classical.arbitrary X
  have hj : ∀ x (h : x ∈ R), j x = T.toHomeomorph ⟨x, h⟩ := fun x h => dif_pos h
  have hjc : ContinuousOn j R := continuousOn_iff_continuous_domRestrict.2
    (T.toHomeomorph.continuous.congr fun x => (hj x.1 x.2).symm)
  let k : X → Fin T.numVertices → ℝ := fun z => (T.toHomeomorph.symm z).1
  have hkc : Continuous k := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  have hkj : ∀ x ∈ R, k (j x) = x := fun x h => by simp [k, hj x h]
  have hkR : ∀ z, k z ∈ R := fun z => (T.toHomeomorph.symm z).2
  have hnn : ∀ x ∈ R, ∀ i, 0 ≤ x i := fun x hx => by
    obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 hx
    exact ht.1.1
  let φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun x => k (g x)
  have hφ : BijOn φ (facetsOpposite s B) (facetsOpposite s A) := by
    refine ⟨fun x hx => ?_, fun x hx y hy h => hginj hx hy
      (T.toHomeomorph.symm.injective (Subtype.ext h)), fun y hy => ?_⟩
    · obtain ⟨z, hz, hzx⟩ := hgim.subset (mem_image_of_mem g hx)
      refine hRs _ (hkR _) ?_
      show k (g x) ∈ _
      rw [← hzx]
      simpa [k] using hz
    · obtain ⟨x, hx, hxy⟩ := hgim.superset
        (show T.toHomeomorph ⟨y, hRD y hy⟩ ∈ _ from mem_image_of_mem _ hy.1)
      exact ⟨x, hx, by simp [φ, k, hxy]⟩
  obtain ⟨Ψ, hΨc, hΨ, hΨD, hΨU⟩ := exists_boundaryMap hA hB hAB (φ := φ)
    (hkc.comp_continuousOn hg) hφ fun x hx h => by
      show k (g x) = x
      rw [hside ⟨x, hRD x h⟩ hx]
      simp [k]
  let f : X → ℝ := fun z => -acrossHeight hB A (k z)
  obtain ⟨ε, hε, hεF⟩ := exists_homeomorph_underGraph_fixing hX (f := f)
    ((continuous_acrossHeight hB).comp hkc).neg
    (fun z => neg_nonpos.2 (acrossHeight_nonneg hB (hnn _ (hkR z)))) hF
    fun y hy => absurd hy.2 (Set.disjoint_left.1 hFb hy.1)
  have hf : ∀ x ∈ R, f (j x) = -acrossHeight hB A x := fun x hx => by
    show -acrossHeight hB A (k (j x)) = _
    rw [hkj x hx]
  let u : (Fin T.numVertices → ℝ) → ℝ := acrossHeight hA B
  let P₀ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ :=
    fun z => acrossMove A B z (u z)
  have hP₀ : ∀ z ∈ closedFace s, P₀ z ∈ facetsOpposite s A := fun z hz =>
    acrossMove_height_mem hA hB hAB hz
  -- the map to the manifold with segments hung below the old facets
  let P : (Fin T.numVertices → ℝ) → X × ℝ := fun x =>
    if x ∈ R then (j x, 0) else (j (P₀ (Ψ x)), -u (Ψ x))
  have hPR : ∀ x ∈ R, P x = (j x, 0) := fun x hx => if_pos hx
  have hPs : ∀ x ∈ closedFace s, P x = (j (P₀ (Ψ x)), -u (Ψ x)) := fun x hx => by
    by_cases h : x ∈ R
    · have h' := hRs x h hx
      rw [hPR x h, hΨD x h']
      simp [P₀, u, acrossHeight_eq_zero hA h', acrossMove_zero]
    · exact if_neg h
  have hPu : ∀ x ∈ R ∪ closedFace s, P x ∈ underGraph (boundary m X) f := fun x hx => by
    by_cases h : x ∈ R
    · rw [hPR x h]; exact Or.inl rfl
    have hxs := hx.resolve_left h
    rw [hPs x hxs]
    have hz := hΨ.mapsTo hxs
    have hy := hP₀ _ hz
    refine Or.inr ⟨?_, ?_, neg_nonpos.2 (acrossHeight_nonneg hA hz.1.1)⟩
    · show j (P₀ (Ψ x)) ∈ _
      rw [hj _ (hRD _ hy)]; exact hbottom _ hy.1
    · show f (j (P₀ (Ψ x))) ≤ -u (Ψ x)
      rw [hf _ (hRD _ hy), show P₀ (Ψ x) = acrossMove B A (Ψ x) (-u (Ψ x)) by
        rw [acrossMove_symm, neg_neg], acrossHeight_acrossMove hB hA hAB.symm]
      linarith [acrossHeight_nonneg hB (B := A) hz.1.1]
  have hRc : IsClosed R :=
    (toFinite T.faces).isClosed_biUnion fun t _ => isClosed_closedFace t
  have hPc : ContinuousOn P (R ∪ closedFace s) := by
    refine ((hjc.prodMk continuousOn_const).congr hPR).union_of_isClosed (ContinuousOn.congr ?_ hPs)
      hRc (isClosed_closedFace s)
    have huc : Continuous u := continuous_acrossHeight hA
    have hP₀c : Continuous P₀ := continuous_id.add (huc.smul continuous_const)
    exact (hjc.comp (hP₀c.comp_continuousOn hΨc)
      fun x hx => hRD _ (hP₀ _ (hΨ.mapsTo hx))).prodMk (huc.comp_continuousOn hΨc).neg
  have hPinj : InjOn P (R ∪ closedFace s) := by
    have cross : ∀ x ∈ R, ∀ y ∈ R ∪ closedFace s, P x = P y → y ∈ R := fun x hx y hy h => by
      by_contra hyR
      have hys := hy.resolve_left hyR
      rw [hPR x hx, hPs y hys] at h
      have h0 : u (Ψ y) = 0 := by simpa using (Prod.mk.inj h).2.symm
      have hz := hΨ.mapsTo hys
      have hzD : Ψ y ∈ facetsOpposite s A := by
        have := hP₀ _ hz
        rwa [show P₀ (Ψ y) = Ψ y by simp [P₀, h0, acrossMove_zero]] at this
      refine hyR (hRD y ?_)
      rwa [hΨ.injOn hys hzD.1 (hΨD _ hzD).symm]
    intro x hx y hy h
    by_cases hxR : x ∈ R
    · have hyR := cross x hxR y hy h
      rw [hPR x hxR, hPR y hyR] at h
      rw [← hkj x hxR, ← hkj y hyR, (Prod.mk.inj h).1]
    · have hyR : y ∉ R := fun hyR => hxR (cross y hyR x hx h.symm)
      have hxs := hx.resolve_left hxR
      have hys := hy.resolve_left hyR
      rw [hPs x hxs, hPs y hys] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h2' : u (Ψ x) = u (Ψ y) := neg_injective h2
      have h1' := congrArg k h1
      rw [hkj _ (hRD _ (hP₀ _ (hΨ.mapsTo hxs))), hkj _ (hRD _ (hP₀ _ (hΨ.mapsTo hys)))] at h1'
      refine hΨ.injOn hxs hys ?_
      simpa [P₀, acrossMove, h2'] using h1'
  have hPsurj : ∀ z ∈ underGraph (boundary m X) f, ∃ x ∈ R ∪ closedFace s, P x = z := by
    rintro ⟨z, r⟩ (hr | ⟨hz, hfr, hr⟩)
    · refine ⟨k z, Or.inl (hkR z), ?_⟩
      rw [hPR _ (hkR z)]
      exact Prod.ext (by simp [hj _ (hkR z), k]) (Eq.symm hr)
    rcases eq_or_lt_of_le hr with rfl | hr
    · refine ⟨k z, Or.inl (hkR z), ?_⟩
      rw [hPR _ (hkR z)]
      simp [hj _ (hkR z), k]
    set y := k z with hy
    have hzy : j y = z := by simp [hj _ (hkR z), hy, k]
    have hfy : -acrossHeight hB A y ≤ r := by rw [← hf y (hkR z), hzy]; exact hfr
    have hpos : ∀ i ∈ B, 0 ≤ y i + r * A.card ∧ y i ≠ 0 := fun i hi => by
      have h1 := mul_acrossHeight_le hB hA y hi
      have h2 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
      exact ⟨by nlinarith, by nlinarith⟩
    have hyD : y ∈ facetsOpposite s A :=
      hRs y (hkR z) (hboundary (T.toHomeomorph.symm z) (by simpa using hz)
        fun i hi => (hpos i hi).2)
    have hw : acrossMove A B y r ∈ closedFace s := acrossMove_mem hAB hyD.1
      (fun i _ => (mul_nonpos_of_nonpos_of_nonneg hr.le (Nat.cast_nonneg _)).trans (hyD.1.1.1 i))
      fun i hi => (hpos i hi).1
    obtain ⟨x, hx, hxw⟩ := hΨ.surjOn hw
    refine ⟨x, Or.inr hx, ?_⟩
    rw [hPs x hx, hxw]
    have hu : u (acrossMove A B y r) = -r := by
      simp [u, acrossHeight_acrossMove hA hB hAB, acrossHeight_eq_zero hA hyD]
    refine Prod.ext ?_ (by simp [hu])
    show j (P₀ _) = z
    rw [show P₀ (acrossMove A B y r) = y by simp [P₀, hu, acrossMove_add, acrossMove_zero], hzy]
  let K : AbstractSimplicialComplex (Fin T.numVertices) :=
    { faces := T.faces ∪ {t | t.Nonempty ∧ t ⊆ s}
      isRelLowerSet_faces := by
        rintro t (ht | ⟨ht, hts⟩)
        · exact ⟨T.nonempty_of_mem t ht, fun v hv hne => Or.inl (T.down_closed t ht v hv hne)⟩
        · exact ⟨ht, fun v hv hne => Or.inr ⟨hne, hv.trans hts⟩⟩
      singleton_mem := fun v => Or.inl (T.singleton_mem v) }
  have hreal : K.stdRealization = R ∪ closedFace s := by
    refine Subset.antisymm (iUnion₂_subset fun t ht x hx => ?_) (union_subset ?_ ?_)
    · rcases ht with ht | ⟨-, hts⟩
      · exact Or.inl (mem_biUnion ht hx)
      · exact Or.inr ⟨hx.1, fun i hi => hx.2 i fun h => hi (hts h)⟩
    · exact iUnion₂_subset fun t ht x hx => mem_biUnion (show t ∈ K.faces from Or.inl ht) hx
    · exact fun x hx => mem_biUnion
        (show s ∈ K.faces from Or.inr ⟨hA.mono Finset.subset_union_left, subset_rfl⟩) hx
  have hmem : ∀ y : K.stdRealization, y.1 ∈ R ∪ closedFace s := fun y => hreal.subset y.2
  have : CompactSpace K.stdRealization := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [hreal]
    exact ((toFinite T.faces).isCompact_biUnion fun t _ => isCompact_closedFace t).union
      (isCompact_closedFace s)
  have : T2Space X := hX.t2Space
  let θ : K.stdRealization → underGraph (boundary m X) f := fun y => ⟨P y.1, hPu _ (hmem y)⟩
  have hθ : Function.Bijective θ := by
    refine ⟨fun x y h => Subtype.ext (hPinj (hmem x) (hmem y) (congrArg Subtype.val h)),
      fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := hPsurj z.1 z.2
    exact ⟨⟨x, hreal.superset hx⟩, Subtype.ext hxz⟩
  have hθc : Continuous θ :=
    (hPc.comp_continuous continuous_subtype_val hmem).subtype_mk _
  let h₁ : K.stdRealization ≃ₜ X :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hθ) hθc).trans ε
  refine ⟨TriangulationB.ofHomeomorph K h₁, rfl, fun t => by simp [K, hs],
    fun y x hyx hx ⟨i, hi, h0⟩ => ?_, fun y x hyx hxF => ?_, fun y hy => ?_⟩
  · have hxy : y.1 = x.1 := funext fun i => hyx i
    have hP' : P y.1 = (T.toHomeomorph x, 0) := by rw [hxy, hPR _ x.2, hj _ x.2]
    have hb : (θ y).1.1 ∈ boundary m X ∧ (θ y).1.2 = f (θ y).1.1 := by
      show (P y.1).1 ∈ _ ∧ (P y.1).2 = f (P y.1).1
      rw [hP']
      refine ⟨hx, ?_⟩
      show (0 : ℝ) = f (T.toHomeomorph x)
      rw [← hj x.1 x.2, hf _ x.2]
      have h1 : acrossHeight hB A x.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        ((Finset.inf'_le _ hi).trans h0.le) (Nat.cast_nonneg _)
      linarith [acrossHeight_nonneg hB (B := A) (hnn _ x.2)]
    show ε (θ y) = _
    rw [hε _ hb.1 hb.2]
    exact congrArg Prod.fst hP'
  · have hxy : y.1 = x.1 := funext fun i => hyx i
    have hP' : P y.1 = (T.toHomeomorph x, 0) := by rw [hxy, hPR _ x.2, hj _ x.2]
    show ε (θ y) = _
    rw [show θ y = ⟨(T.toHomeomorph x, 0), Or.inl rfl⟩ from Subtype.ext hP', hεF _ hxF]
  · have hy' : y.1 ∈ facetsOpposite s B := hy
    show ε (θ y) = g y.1
    set y₀ := φ y.1 with hy0
    have hyD : y₀ ∈ facetsOpposite s A := hφ.mapsTo hy'
    have hu : u (Ψ y.1) = acrossHeight hB A y₀ := by
      rw [hΨU _ hy', ← hy0, acrossMove_symm]
      simp [u, acrossHeight_acrossMove hA hB hAB, acrossHeight_eq_zero hA hyD]
    have hBy : P₀ (Ψ y.1) = y₀ := by
      show acrossMove A B _ (u _) = _
      rw [hu, hΨU _ hy', ← hy0, acrossMove_symm, acrossMove_add, add_neg_cancel, acrossMove_zero]
    have hgy : j y₀ = g y.1 := by simp [hy0, φ, k, hj _ (hkR (g y.1))]
    have hP' : P y.1 = (g y.1, -acrossHeight hB A y₀) := by
      rw [hPs _ hy'.1, hBy, hu, hgy]
    have hb : (θ y).1.1 ∈ boundary m X ∧ (θ y).1.2 = f (θ y).1.1 := by
      show (P y.1).1 ∈ _ ∧ (P y.1).2 = f (P y.1).1
      rw [hP']
      refine ⟨?_, ?_⟩
      · show g y.1 ∈ _
        rw [← hgy, hj _ (hRD _ hyD)]
        exact hbottom _ hyD.1
      · show -acrossHeight hB A y₀ = f (g y.1)
        rw [← hgy, hf _ (hRD _ hyD)]
    rw [hε _ hb.1 hb.2]
    exact congrArg Prod.fst hP'

end ShortProofs.TuraevViroExtended
