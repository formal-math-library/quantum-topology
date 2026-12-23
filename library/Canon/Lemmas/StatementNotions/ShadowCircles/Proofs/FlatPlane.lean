/-
A projective plane with a disc on a line, flat in four-space.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Proofs.Fans
import Canon.Lemmas.StatementNotions.ShadowCircles.SwappedSheets
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models

/-!
# A projective plane with a disc, flat in four-space

The projective plane with six vertices is embedded in `ℝ⁴`: five of them span a simplex that has the
sixth one inside.  A flat triangle is glued to it along a line.  The polyhedron is locally flat.

## Main definitions

* `StatementNotions.ShadowCircles.flatPlane`: the complex in `ℝ⁴`.

## Main results

* `StatementNotions.ShadowCircles.isFlatSimpleSubpolyhedron_flatPlane`: it is flat.
-/

noncomputable section

open Set Function Topology HandleCalculus.Shadow Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.TriangleModel FurtherTheory.ShadowFrames

namespace StatementNotions.ShadowCircles

/-- Six points of `ℝ⁴`, the third inside the simplex on the others, and the centre of the first
three. -/
def planePoint : Fin 7 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], 0, ![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, -1, -1, -1],
    ![1 / 3, 1 / 3, 0, 0]]

/-- The simplices on these points meet in common faces alone. -/
theorem injOn_planePoint :
    InjOn (Finsupp.linearCombination ℝ planePoint) planeWithDisc.space := by
  have hs : ∀ w ∈ planeWithDisc.space, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ((w 0 = 0 ∧ w 6 = 0) ∨ (w 1 = 0 ∧ w 6 = 0) ∨ w 3 = 0 ∨ w 4 = 0 ∨ w 5 = 0) ∧
        (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) := fun w hw => by
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hw
    obtain ⟨s, ⟨-, t, ht, hst⟩, -, -, h⟩ := (mem_space_onFinsupp _ w).1 hw
    have key : ∀ t ∈ planeTriangles, ((0 ∉ t ∧ 6 ∉ t) ∨ (1 ∉ t ∧ 6 ∉ t) ∨ 3 ∉ t ∨ 4 ∉ t ∨ 5 ∉ t) ∧
        (0 ∉ t ∨ 1 ∉ t ∨ 2 ∉ t) := by decide +kernel
    have h' : ∀ i, i ∉ t → w i = 0 := fun i hi => h i fun his => hi (hst his)
    refine ⟨h0, h1, ?_, ?_⟩
    · exact (key t ht).1.imp (fun a => ⟨h' _ a.1, h' _ a.2⟩) (Or.imp (fun a => ⟨h' _ a.1, h' _ a.2⟩)
        (Or.imp (h' _) (Or.imp (h' _) (h' _))))
    · exact (key t ht).2.imp (h' _) (Or.imp (h' _) (h' _))
  intro w hw w' hw' he
  obtain ⟨h0, h1, h2, h3⟩ := hs w hw
  obtain ⟨h0', h1', h2', h3'⟩ := hs w' hw'
  have e : ∀ i, ∑ j, w j * planePoint j i = ∑ j, w' j * planePoint j i := fun i => by
    have := congrFun he i
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using this
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [Fin.sum_univ_succ, planePoint] at e0 e1 e2 e3 h1 h1'
  have n := fun i => And.intro (h0 i) (h0' i)
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  have n3 := n 3
  have n4 := n 4
  have n5 := n 5
  have n6 := n 6
  have h5 : w 5 = w' 5 := by
    refine le_antisymm ?_ ?_
    · rcases h2 with a | a | a | a | a <;> linarith
    · rcases h2' with a | a | a | a | a <;> linarith
  have h6 : w 6 = w' 6 := by
    refine le_antisymm ?_ ?_
    · rcases h3' with a | a | a <;> linarith
    · rcases h3 with a | a | a <;> linarith
  ext i
  fin_cases i <;> simp <;> linarith

/-- The edges opposite to a point in the triangles round it: those of the plane in cyclic order, and
those of the disc. -/
def planeLink : Fin 7 → Finset (Fin 7 × Fin 7) :=
  ![{(2, 4), (4, 5), (5, 1), (1, 3), (3, 2), (2, 6), (6, 1)},
    {(2, 4), (4, 3), (3, 0), (0, 5), (5, 2), (2, 6), (6, 0)},
    {(0, 3), (3, 5), (5, 1), (1, 4), (4, 0), (0, 6), (6, 1)},
    {(4, 5), (5, 2), (2, 0), (0, 1), (1, 4)}, {(5, 0), (0, 2), (2, 1), (1, 3), (3, 5)},
    {(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)}, {(0, 1), (1, 2), (2, 0)}]

/-- The triangles round a point. -/
theorem mem_planeTriangles_iff : ∀ i j k : Fin 7, {i, j, k} ∈ planeTriangles ↔
    (j, k) ∈ planeLink i ∨ (k, j) ∈ planeLink i := by
  decide +kernel

/-- A sector has no direction. -/
theorem sector_comm {E : Type*} [AddCommGroup E] [Module ℝ E] (u w : E) :
    sector u w = sector w u := by
  ext z
  constructor <;> rintro ⟨a, b, ha, hb, rfl⟩ <;> exact ⟨b, a, hb, ha, add_comm _ _⟩

/-- The sectors at a point. -/
theorem mem_vertexSectors_planeTriangles_iff {p : Fin 7 → Fin 4 → ℝ} {i : Fin 7} {z : Fin 4 → ℝ} :
    z ∈ vertexSectors planeTriangles p i ↔
      ∃ e ∈ planeLink i, z ∈ sector (p e.1 - p i) (p e.2 - p i) := by
  simp only [vertexSectors, mem_planeTriangles_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨j, k, h | h, hz⟩
    · exact ⟨(j, k), h, hz⟩
    · exact ⟨(k, j), h, sector_comm (p j - p i) _ ▸ hz⟩
  · rintro ⟨⟨j, k⟩, h, hz⟩
    exact ⟨j, k, .inl h, hz⟩

/-- A sector cut in two. -/
theorem sector_union_sector {E : Type*} [AddCommGroup E] [Module ℝ E] {u v w : E} {c : ℝ}
    (hc : 0 < c) (h : v = c • (u + w)) : sector u v ∪ sector v w = sector u w := by
  subst h
  ext z
  constructor
  · rintro (⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩)
    · exact ⟨a + b * c, b * c, by positivity, by positivity, by module⟩
    · exact ⟨a * c, a * c + b, by positivity, by positivity, by module⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    rcases le_total a b with h | h
    · refine .inr ⟨a / c, b - a, by positivity, by linarith, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
      module
    · refine .inl ⟨a - b, b / c, by linarith, by positivity, ?_⟩
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
      module

/-- Four vectors are independent if the only relation is trivial. -/
theorem linearIndependent_planePoint {i x y x' y' : Fin 7}
    (h : ∀ a b c d : ℝ, (∀ l, a * (planePoint x l - planePoint i l) +
      b * (planePoint y l - planePoint i l) + c * (planePoint x' l - planePoint i l) +
      d * (planePoint y' l - planePoint i l) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    LinearIndependent ℝ ![planePoint x - planePoint i, planePoint y - planePoint i,
      planePoint x' - planePoint i, planePoint y' - planePoint i] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  obtain ⟨h0, h1, h2, h3⟩ := h (g 0) (g 1) (g 2) (g 3) fun l => by
    simpa [Fin.sum_univ_four] using congrFun hg l
  intro i
  fin_cases i <;> assumption

/-- A point of the plane off the line. -/
theorem hasGermIn_of_planeLink {i x d y x' y' : Fin 7} {m n : ℝ}
    (h : planeLink i = {(x, d), (d, y), (y, x'), (x', y'), (y', x)}) (hm : 0 < m) (hn : 0 < n)
    (hi : ∀ a b c d : ℝ, (∀ l, a * (planePoint x l - planePoint i l) +
      b * (planePoint y l - planePoint i l) + c * (planePoint x' l - planePoint i l) +
      d * (planePoint y' l - planePoint i l) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hd : ∀ l, planePoint d l - planePoint i l + (planePoint x' l - planePoint i l) +
      (planePoint y' l - planePoint i l) = (m - 2) * (planePoint x l - planePoint i l) +
        (n - 2) * (planePoint y l - planePoint i l))
    {z : Fin 4 → ℝ} (hz : z ∈ vertexSectors planeTriangles planePoint i) :
    HasGermIn closedModels (vertexSectors planeTriangles planePoint i) z := by
  have e : vertexSectors planeTriangles planePoint i = fan (planePoint x - planePoint i)
      (planePoint d - planePoint i) (planePoint y - planePoint i) (planePoint x' - planePoint i)
      (planePoint y' - planePoint i) := by
    ext z
    rw [mem_vertexSectors_planeTriangles_iff, h]
    simp [fan, or_assoc]
  rw [e] at hz ⊢
  exact hasGermIn_fan (linearIndependent_planePoint hi) hm hn (funext hd) hz

/-- A point of the line. -/
theorem hasGermIn_of_planeLink_of_line {i x d y x' y' : Fin 7} {m n : ℝ}
    (h : planeLink i = {(x, d), (d, y), (y, x'), (x', y'), (y', x), (x, 6), (6, x')}) (hm : 0 < m)
    (hn : 0 < n)
    (hi : ∀ a b c d : ℝ, (∀ l, a * (planePoint x l - planePoint i l) +
      b * (planePoint y l - planePoint i l) + c * (planePoint x' l - planePoint i l) +
      d * (planePoint y' l - planePoint i l) = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    (hd : ∀ l, planePoint d l - planePoint i l + (planePoint x' l - planePoint i l) +
      (planePoint y' l - planePoint i l) = (m - 2) * (planePoint x l - planePoint i l) +
        (n - 2) * (planePoint y l - planePoint i l))
    (h6 : ∀ l, planePoint 6 l - planePoint i l =
      3⁻¹ * (planePoint x l - planePoint i l + (planePoint x' l - planePoint i l)))
    {z : Fin 4 → ℝ} (hz : z ∈ vertexSectors planeTriangles planePoint i) :
    HasGermIn closedModels (vertexSectors planeTriangles planePoint i) z := by
  have e : vertexSectors planeTriangles planePoint i = fan (planePoint x - planePoint i)
      (planePoint d - planePoint i) (planePoint y - planePoint i) (planePoint x' - planePoint i)
      (planePoint y' - planePoint i) ∪
        sector (planePoint x - planePoint i) (planePoint x' - planePoint i) := by
    have h6' : planePoint 6 - planePoint i =
        (3⁻¹ : ℝ) • (planePoint x - planePoint i + (planePoint x' - planePoint i)) := funext h6
    ext z
    rw [← sector_union_sector (by norm_num) h6', mem_vertexSectors_planeTriangles_iff, h]
    simp [fan, or_assoc]
  rw [e] at hz ⊢
  exact hasGermIn_fan_union (linearIndependent_planePoint hi) hm hn (funext hd) hz

/-- The polyhedron at the vertices. -/
theorem hasGermIn_vertexSectors : ∀ (i : Fin 7) {z : Fin 4 → ℝ},
    z ∈ vertexSectors planeTriangles planePoint i →
      HasGermIn closedModels (vertexSectors planeTriangles planePoint i) z
  | 0, z, hz => by
    refine hasGermIn_of_planeLink_of_line (x := 2) (d := 4) (y := 5) (x' := 1) (y' := 3) (m := 7)
      (n := 1) rfl (by norm_num) (by norm_num) ?_ ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
  | 1, z, hz => by
    refine hasGermIn_of_planeLink_of_line (x := 2) (d := 4) (y := 3) (x' := 0) (y' := 5) (m := 7)
      (n := 1) rfl (by norm_num) (by norm_num) ?_ ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
  | 2, z, hz => by
    refine hasGermIn_of_planeLink_of_line (x := 0) (d := 3) (y := 5) (x' := 1) (y' := 4) (m := 1)
      (n := 1) rfl (by norm_num) (by norm_num) ?_ ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
    · simp [Fin.forall_fin_succ, planePoint]
  | 3, z, hz => by
    refine hasGermIn_of_planeLink (x := 4) (d := 5) (y := 2) (x' := 0) (y' := 1) (m := 1)
      (n := 7) rfl (by norm_num) (by norm_num) ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
  | 4, z, hz => by
    refine hasGermIn_of_planeLink (x := 5) (d := 0) (y := 2) (x' := 1) (y' := 3) (m := 1)
      (n := 7) rfl (by norm_num) (by norm_num) ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
  | 5, z, hz => by
    refine hasGermIn_of_planeLink (x := 0) (d := 1) (y := 2) (x' := 3) (y' := 4) (m := 1)
      (n := 7) rfl (by norm_num) (by norm_num) ?_ ?_ hz
    · simp [Fin.forall_fin_succ, planePoint]
      grind
    · simp [Fin.forall_fin_succ, planePoint]
      norm_num
  | 6, z, hz => by
    have e : vertexSectors planeTriangles planePoint 6 = {y | y 2 = 0 ∧ y 3 = 0} := by
      ext y
      rw [mem_vertexSectors_planeTriangles_iff]
      simp [planeLink, mem_sector_iff, Fin.forall_fin_succ, planePoint]
      constructor
      · rintro (⟨a, -, b, -, -, -, h⟩ | ⟨a, -, b, -, -, -, h⟩ | ⟨a, -, b, -, -, -, h⟩) <;> exact h
      · intro h
        rcases le_total 0 (2 * y 0 + y 1) with h1 | h1 <;>
          rcases le_total 0 (y 0 + 2 * y 1) with h2 | h2
        · exact .inl ⟨_, h1, _, h2, by ring, by ring, h⟩
        · exact .inr (.inr ⟨-(y 0 + 2 * y 1), by linarith, y 0 - y 1, by linarith, by ring,
            by ring, h⟩)
        · exact .inr (.inl ⟨y 1 - y 0, by linarith, -(2 * y 0 + y 1), by linarith, by ring,
            by ring, h⟩)
        · rcases le_total (y 0) (y 1) with h3 | h3
          · exact .inr (.inl ⟨y 1 - y 0, by linarith, -(2 * y 0 + y 1), by linarith, by ring,
              by ring, h⟩)
          · exact .inr (.inr ⟨-(y 0 + 2 * y 1), by linarith, y 0 - y 1, by linarith, by ring,
              by ring, h⟩)
    rw [e] at hz ⊢
    exact hasGermIn_plane hz

/-- A compact polyhedron in `ℝ⁴` with closed germs is flat in its neighbourhoods. -/
theorem isFlatSimpleSubpolyhedron_of_hasGermIn {X W : Set (Fin 4 → ℝ)} (hne : X.Nonempty)
    (hX : IsCompactPolyhedron X) (h : ∀ x ∈ X, HasGermIn closedModels X x)
    (hW : ∀ x ∈ X, W ∈ 𝓝 x) : IsFlatSimpleSubpolyhedron X W := by
  have key : ∀ x ∈ X, ∃ m ∈ closedModels, IsLocalModel X W m x := fun x hx => by
    obtain ⟨C, m, hm, hC, hg⟩ := h x hx
    exact ⟨m, hm, hC.isLocalModel hg (hW x hx)⟩
  refine ⟨⟨hne, hX, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨m, hm, hloc⟩ := key x hx
    have hk := hloc.isPLPointOfKind (isCompactPolyhedron_models (closedModels_subset hm)).1
      (isCompactPolyhedron_models (closedModels_subset hm)).2 fun y hy => mem_of_mem_nhds (hW y hy)
    rcases hm with rfl | rfl | rfl
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
  · obtain ⟨m, hm, g, hg, h0, hsub, hn, hiff⟩ := key x hx
    refine ⟨g, m, hm, hg, h0, hsub, hn, fun p hp => ?_⟩
    rw [hiff p hp]
    simp [and_comm]

/-- The projective plane with the disc, in `ℝ⁴`. -/
def flatPlane : SimplicialComplex ℝ (Fin 4 → ℝ) :=
  planeWithDisc.imageOfInjOn (Finsupp.linearCombination ℝ planePoint) injOn_planePoint

/-- The complex lies on the seven points. -/
theorem isListed_flatPlane : IsListed flatPlane planeTriangles planePoint := by
  have e : ∀ i, Finsupp.linearCombination ℝ planePoint (pt i) = planePoint i := fun i => by
    simp [pt]
  have hp : ∀ i, pt i ∈ planeWithDisc.space := fun i => convexHull_subset_space
    ((image_mem_faces planeTriangles {i}).2 (by revert i; decide)) (subset_convexHull ℝ _ (by simp))
  refine ⟨fun i j h => pt_injective (injOn_planePoint ?_ ?_ (by rw [e, e, h])), fun s => ?_⟩
  · exact hp i
  · exact hp j
  · rw [flatPlane, mem_faces_imageOfInjOn]
    simp only [mem_faces_iff, exists_exists_and_eq_and, Finset.image_image]
    simp only [Function.comp_def, e]

/-- It has finitely many faces. -/
theorem finite_faces_flatPlane : flatPlane.faces.Finite :=
  (finite_faces planeTriangles).image _

/-- The projective plane with the disc is flat in its neighbourhoods. -/
theorem isFlatSimpleSubpolyhedron_flatPlane {W : Set (Fin 4 → ℝ)}
    (hW : ∀ x ∈ flatPlane.space, W ∈ 𝓝 x) : IsFlatSimpleSubpolyhedron flatPlane.space W := by
  refine isFlatSimpleSubpolyhedron_of_hasGermIn ?_ ⟨_, finite_faces_flatPlane, rfl⟩ ?_ hW
  · rw [flatPlane, space_imageOfInjOn]
    refine Nonempty.image _ ⟨pt 0, SimplicialComplex.convexHull_subset_space
      ((image_mem_faces planeTriangles {0}).2 (by decide)) (subset_convexHull ℝ _ (by simp))⟩
  · intro x hx
    have hx' := hx
    rw [flatPlane, space_imageOfInjOn] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hw
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun i => w i) (by simp [h1])
    have h := eventually_mem_iff_mem_vertexSectors card_planeTriangles injOn_planePoint hw hi
    refine HasGermIn.comap (isPLAut_translateBy (planePoint i)) (hasGermIn_vertexSectors i
      (h.self_of_nhds.1 (mem_image_of_mem _ hw))) ?_
    rw [flatPlane, space_imageOfInjOn]
    exact h

end StatementNotions.ShadowCircles
