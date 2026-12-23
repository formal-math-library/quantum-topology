/-
A shadow of the Hopf link.
-/
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedFrames
import Canon.Lemmas.StatementNotions.ShadowLinks.ListedRegions
import Canon.StatementNotions.ShadowWeight

/-!
# A shadow of the Hopf link

Three regions meet at the circle `0 1 2`: a disc, and two annuli between the circle and the
components of the boundary.

## Main definitions

* `StatementNotions.ShadowLinks.HopfLink.triangles`: the triangles.

## Main results

* `StatementNotions.ShadowLinks.IsRegionTable.keepsSheets`: three regions at each circle edge.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel SpineModels
  FurtherTheory FurtherTheory.ShadowFrames

namespace StatementNotions.ShadowLinks

variable {n : ℕ} {Δ : Finset (Finset (Fin n))}

/-- The triangles at an edge. -/
theorem mem_edgeTriangles_iff (hΔ : ∀ t ∈ Δ, t.card = 3) {i j : Fin n} {s : Finset (Fin n → ℝ)} :
    s ∈ edgeTriangles (listed Δ) (corner i) (corner j) ↔
      ∃ t ∈ Δ.filter fun t => i ∈ t ∧ j ∈ t, t.image corner = s := by
  have hL := isListed_listed Δ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs, h3, hs'⟩
    obtain ⟨t, ht, rfl⟩ := hL.exists_image_eq hΔ hs h3
    exact ⟨t, ⟨ht, by simpa only [corner_injective.mem_finset_image] using hs'⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hi, hj⟩, rfl⟩
    exact ⟨(hL.image_mem_faces t).2 ⟨⟨i, hi⟩, t, ht, subset_rfl⟩,
      by rw [Finset.card_image_of_injective _ corner_injective, hΔ t ht],
      Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj⟩

/-- **Sheets in different regions** are not permuted. -/
theorem IsRegionTable.keepsSheets {c : Finset (Fin n) → Fin 3} {L : Fin 3 → List (Finset (Fin n))}
    (h : IsRegionTable Δ c L) (hc : ∀ i, ∀ j ∈ nbrs Δ i,
      (Δ.filter fun t => i ∈ t ∧ j ∈ t).card = 3 ∧
        (Δ.filter fun t => i ∈ t ∧ j ∈ t).image c = Finset.univ) : KeepsSheets (listed Δ) := by
  have hcol := fun t ht => h.faceColour_eq id 0 (t := t) ht
  refine ⟨fun _ t => faceColour (id ∘ h.regionsEquiv) 0 t, fun w _ => ⟨fun s t =>
    h.eq_of_sameCorner hcol, fun x hx => ⟨?_, fun _ _ => rfl⟩⟩⟩
  obtain ⟨i, j, rfl, rfl, hij⟩ := ((isListed_listed Δ).isSingularEdge_iff h.card_eq w x).1 hx
  have hj := hc i j (by simpa [nbrs] using hij)
  refine ⟨fun _ _ => trivial, fun _ h1 _ h2 e => ?_, fun r _ => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (mem_edgeTriangles_iff h.card_eq).1 h1
    obtain ⟨t, ht, rfl⟩ := (mem_edgeTriangles_iff h.card_eq).1 h2
    have hinj := Finset.card_image_iff.1 ((congrArg Finset.card hj.2).trans hj.1.symm)
    exact congrArg _ (hinj hs ht ((hcol s (Finset.mem_filter.1 hs).1).symm.trans
      (e.trans (hcol t (Finset.mem_filter.1 ht).1))))
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (hj.2 ▸ Finset.mem_univ r)
    exact ⟨_, (mem_edgeTriangles_iff h.card_eq).2 ⟨t, ht, rfl⟩, hcol t (Finset.mem_filter.1 ht).1⟩

namespace HopfLink

/-- The triangles of the disc and of the two annuli, in positive orders. -/
def region : Fin 3 → List (Fin 9 × Fin 9 × Fin 9) :=
  ![[(0, 1, 2)],
    [(0, 1, 3), (1, 4, 3), (1, 2, 4), (2, 5, 4), (2, 0, 5), (0, 3, 5)],
    [(0, 1, 6), (1, 7, 6), (1, 2, 7), (2, 8, 7), (2, 0, 8), (0, 6, 8)]]

/-- The triangles. -/
def triangles : Finset (Finset (Fin 9)) :=
  ((region 0 ++ region 1 ++ region 2).map fun p => {p.1, p.2.1, p.2.2}).toFinset

/-- The positive orders of the triangles. -/
def positive : Finset (Fin 9 × Fin 9 × Fin 9) :=
  ((region 0 ++ region 1 ++ region 2).flatMap fun p =>
    [p, (p.2.1, p.2.2, p.1), (p.2.2, p.1, p.2.1)]).toFinset

/-- The region of a triangle. -/
def regionOf (t : Finset (Fin 9)) : Fin 3 :=
  if 3 ∈ t ∨ 4 ∈ t ∨ 5 ∈ t then 1 else if 6 ∈ t ∨ 7 ∈ t ∨ 8 ∈ t then 2 else 0

/-- The vertices of the components of the boundary. -/
def boundary : Fin 3 → Finset (Fin 9) :=
  ![∅, {3, 4, 5}, {6, 7, 8}]

/-- The third vertices of the triangles at the germs. -/
def side : Fin 9 → Fin 9 → Fin 3 → Fin 9
  | 0, 1 => ![2, 3, 6]
  | 1, 0 => ![6, 3, 2]
  | 1, 2 => ![0, 4, 7]
  | 2, 1 => ![7, 4, 0]
  | 2, 0 => ![1, 5, 8]
  | 0, 2 => ![8, 5, 1]
  | _, _ => 0

/-- The germs at the vertices of the circle. -/
def pair : Fin 9 → Fin 2 → Fin 9
  | 0 => ![1, 2]
  | 1 => ![2, 0]
  | 2 => ![0, 1]
  | _ => 0

attribute [local instance 10000] Nat.decidableForallFin Finset.decidableDforallFinset
  List.decidableBAll

/-- The regions are oriented by the positive orders. -/
theorem isOrientationTable : IsOrientationTable triangles positive := by
  constructor <;> decide +kernel

/-- The tables of the germs are a frame. -/
theorem isFrameTable : IsFrameTable triangles side (fun i j => pair i 0 = j ∧ i < 3) pair 0 := by
  constructor <;> decide +kernel

/-- The disc and the annuli are the regions. -/
theorem isRegionTable : IsRegionTable triangles regionOf
    fun r => (region r).map fun p => {p.1, p.2.1, p.2.2} := by
  constructor <;> decide +kernel

/-- The vertices of the boundary of each region. -/
theorem mem_boundary_iff : ∀ r i, i ∈ boundary r ↔
    ∃ t ∈ triangles, (regionOf t = r ∧ i ∈ t) ∧
      ∃ j ∈ t, i ≠ j ∧ triangles.filter (fun s => i ∈ s ∧ j ∈ s) = {t} := by
  decide +kernel

/-- The circle keeps its sheets, which lie in three regions. -/
theorem keepsSheets : KeepsSheets (listed triangles) :=
  isRegionTable.keepsSheets (by decide +kernel)

/-- The singular edges are those of the circle. -/
theorem isSingularEdge_iff (i j : Fin 9) :
    (listed triangles).IsSingularEdge (corner i) (corner j) ↔ i ≠ j ∧ i < 3 ∧ j < 3 := by
  rw [(isListed_listed _).isSingularEdge_iff isRegionTable.card_eq,
    ← (by decide +kernel : ∀ i j, j ∈ nbrs triangles i ↔ i ≠ j ∧ i < 3 ∧ j < 3)]
  simp [corner_injective.eq_iff, nbrs]

/-- The singular edges form one circle. -/
theorem circle {w x : Fin 9 → ℝ} (h : (listed triangles).IsSingularEdge w x) :
    w ∈ singularComponent (listed triangles) (corner 0) ∧
      ((listed triangles).branches w).ncard = 2 := by
  have hL := isListed_listed triangles
  obtain ⟨i, j, rfl, rfl, -⟩ := (hL.isSingularEdge_iff isRegionTable.card_eq w x).1 h
  obtain ⟨-, hi, -⟩ := (isSingularEdge_iff i j).1 h
  rw [hL.ncard_branches isRegionTable.card_eq]
  refine ⟨?_, (by decide +kernel : ∀ i < 3, (nbrs triangles i).card = 2) i hi⟩
  obtain rfl | h0 := eq_or_ne i 0
  exacts [.refl, .single ((isSingularEdge_iff 0 i).2 ⟨h0.symm, by decide, hi⟩)]

/-- The Euler characteristics of the disc and of the annuli. -/
theorem regionEuler_eq (Y : Regions (listed triangles).space) :
    regionEuler (listed triangles) Y.1 = ![1, 0, 0] (isRegionTable.regionsEquiv Y) := by
  have h := isRegionTable.two_mul_regionEuler Y
  rw [(by decide +kernel : ∀ r, (∑ t ∈ triangles with regionOf t = r,
    (2 - ((t.powersetCard 2).filter fun u => degree triangles u = 2).card : ℤ)) =
      2 * ![1, 0, 0] r)] at h
  omega

/-- The triangles at the first edge of the circle. -/
theorem isOrderedFace (l : Fin 3) :
    (listed triangles).IsOrderedFace ![corner 0, corner 1, corner (![2, 3, 6] l)] := by
  refine ((isListed_listed triangles).isOrderedFace_iff _).2 ⟨![0, 1, ![2, 3, 6] l], ?_, ?_⟩
  · ext m : 1
    fin_cases m <;> rfl
  · revert l
    decide +kernel

/-- The legs at the first edge of the circle. -/
theorem germLeg_eq {ι : Type*} {col : Finset (Fin 9 → ℝ) → ι} {φ : Fin 3 → ι}
    (hcol : ∀ t ∈ triangles, col (t.image corner) = φ (regionOf t)) (l : Fin 3) :
    germLeg isOrientationTable.orientation col (corner 0) (corner 1) (corner (![2, 3, 6] l)) =
      (φ l, true) := by
  have h := (by decide +kernel : ∀ l, (0 : Fin 9) ≠ ![2, 3, 6] l ∧ (1 : Fin 9) ≠ ![2, 3, 6] l ∧
    {0, 1, ![2, 3, 6] l} ∈ triangles ∧ regionOf {0, 1, ![2, 3, 6] l} = l ∧
      (0, 1, ![2, 3, 6] l) ∈ positive) l
  rw [isOrientationTable.germLeg_eq hcol (by decide) h.1 h.2.1 h.2.2.1, h.2.2.2.1,
    decide_eq_true h.2.2.2.2]

end HopfLink

end StatementNotions.ShadowLinks

end
