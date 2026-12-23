import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Cone
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Shift
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Handles

/-!
# The handles of the three pieces as solid cylinders

The handle of an edge above height `1/2`, and the part of the side of a triangle below height `2/5`,
are solid cylinders whose side lies on that height and whose ends lie on the cells. Shifted from
height `2/5` to height `3/5`, the band of a triangle becomes the band there.

## Main definitions

* `Canon.ChainMail.triangleBelow`: the side of a triangle below height `2/5`.

## Main results

* `Canon.ChainMail.exists_edgeCylinder`, `Canon.ChainMail.exists_triangleCylinder`
-/

open Set Metric

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The side of a triangle below height `2/5`, of width `3/32`. -/
def triangleBelow (T : OrientedSingularManifold V) (s : T.Simplex 2) : Set (Space T) :=
  lowSet T (2 / 5) ∩ triangleSide T (3 / 32) s

/-- A map of the cylinder extended to the plane times the line. -/
theorem exists_continuousOn_extension {X : Type*} [TopologicalSpace X] [Nonempty X]
    {σ : closedBall (0 : ℂ × ℝ) 1 → X} (hσ : Continuous σ) :
    ∃ S : ℂ × ℝ → X, ContinuousOn S (closedBall 0 1) ∧ ∀ p, S p.1 = σ p := by
  classical
  let S : ℂ × ℝ → X := fun v =>
    if h : v ∈ closedBall (0 : ℂ × ℝ) 1 then σ ⟨v, h⟩ else Classical.arbitrary X
  have hS : ∀ p : closedBall (0 : ℂ × ℝ) 1, S p.1 = σ p := fun p => dif_pos p.2
  refine ⟨S, ?_, hS⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact hσ.congr fun p => (hS p).symm

/-- The side of the solid cylinder is where the disc coordinate is on the circle. -/
theorem mem_cylinderSide_iff {v : ℂ × ℝ} (hv : v ∈ closedBall (0 : ℂ × ℝ) 1) :
    v ∈ cylinderSide ↔ ‖v.1‖ = 1 :=
  ⟨fun h => h.1, fun h => ⟨h, (norm_snd_le v).trans (mem_closedBall_zero_iff.1 hv)⟩⟩

/-- A map of the cylinder read on the plane times the line. -/
theorem exists_cylinder {X : Type*} [TopologicalSpace X] [Nonempty X]
    {σ : closedBall (0 : ℂ × ℝ) 1 → X} (hσ : Continuous σ) (hi : Function.Injective σ) :
    ∃ S : ℂ × ℝ → X, ContinuousOn S (closedBall 0 1) ∧ InjOn S (closedBall 0 1) ∧
      S '' closedBall 0 1 = range σ ∧ ∀ v (hv : v ∈ closedBall 0 1), S v = σ ⟨v, hv⟩ := by
  obtain ⟨S, hS, hSσ⟩ := exists_continuousOn_extension hσ
  have hS' : ∀ v (hv : v ∈ closedBall (0 : ℂ × ℝ) 1), S v = σ ⟨v, hv⟩ := fun v hv => hSσ ⟨v, hv⟩
  refine ⟨S, hS, fun v hv w hw h => ?_, ?_, hS'⟩
  · rw [hS' v hv, hS' w hw] at h
    exact congrArg Subtype.val (hi h)
  · ext x
    exact ⟨fun ⟨v, hv, e⟩ => ⟨⟨v, hv⟩, (hS' v hv).symm.trans e⟩,
      fun ⟨p, e⟩ => ⟨p.1, p.2, (hSσ p).trans e⟩⟩

/-- The handle of an edge is a solid cylinder with side on height `1/2` and ends on the cells of
the vertices. -/
theorem exists_edgeCylinder (e : T.Simplex 1) {φ : Circle → Space T} (hc : Continuous φ)
    (hi : Function.Injective φ) (hr : range φ = edgeRing T e) :
    ∃ S : ℂ × ℝ → Space T, ContinuousOn S (closedBall 0 1) ∧ InjOn S (closedBall 0 1) ∧
      S '' closedBall 0 1 = handle T (Sum.inl e) ∧
      (∀ v ∈ closedBall 0 1, S v ∈ lowSet T (1 / 2) ↔ v ∈ cylinderSide) ∧
      ∀ v ∈ closedBall 0 1, (∃ w, S v ∈ vertexCell T w) ↔ |v.2| = 1 := by
  obtain ⟨σ, hσc, hσi, hσr, hσl, hσw, -⟩ := exists_edgeHandleMap e hc hi hr
  have : Nonempty (Space T) := ⟨φ 1⟩
  obtain ⟨S, hS, hSi, hSr, hS'⟩ := exists_cylinder hσc hσi
  refine ⟨S, hS, hSi, hSr.trans hσr, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hS' v hv, hσl, mem_cylinderSide_iff hv]
  · rw [hS' v hv]
    exact hσw ⟨v, hv⟩

/-- The side of a triangle below height `2/5` is a solid cylinder with side on that height and
ends on the cells of the tetrahedra. -/
theorem exists_triangleCylinder (s : T.Simplex 2) {φ : Circle → Space T}
    (hc : Continuous φ) (hi : Function.Injective φ) (hr : range φ = triangleRing T s) :
    ∃ S : ℂ × ℝ → Space T, ContinuousOn S (closedBall 0 1) ∧ InjOn S (closedBall 0 1) ∧
      S '' closedBall 0 1 = triangleBelow T s ∧
      (∀ v ∈ closedBall 0 1, S v ∈ highSet T (2 / 5) ↔ v ∈ cylinderSide) ∧
      ∀ v ∈ closedBall 0 1, (∃ t, S v ∈ tetCell T t) ↔ |v.2| = 1 := by
  obtain ⟨σ, hσc, hσi, hσr, hσh, hσw⟩ := exists_triangleHandleMap s hc hi hr
    (c := 2 / 5) (δ := 3 / 32) (by norm_num) (by norm_num) (by norm_num)
  have : Nonempty (Space T) := ⟨φ 1⟩
  obtain ⟨S, hS, hSi, hSr, hS'⟩ := exists_cylinder hσc hσi
  refine ⟨S, hS, hSi, hSr.trans hσr, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hS' v hv, hσh, mem_cylinderSide_iff hv]
  · rw [hS' v hv, ← hσw ⟨v, hv⟩]
    have hlow : σ ⟨v, hv⟩ ∈ lowSet T (2 / 5) := (hσr ▸ mem_range_self _ :
      σ ⟨v, hv⟩ ∈ lowSet T (2 / 5) ∩ triangleSide T (3 / 32) s).1
    exact exists_congr fun t => and_iff_right hlow

/-- The band of a triangle at height `2/5` is shifted onto the band at height `3/5`. -/
theorem levelShift_image_triangleBelow [Nontrivial V] (s : T.Simplex 2) {φ : ℝ → ℝ}
    (hφ : φ (2 / 5) = 3 / 5) :
    levelShift φ '' (triangleBelow T s ∩ highSet T (2 / 5)) = band T (Sum.inr s) := by
  have hlevel : ∀ {c : ℝ}, c < 1 → ∀ x : Space T, x ∈ lowSet T c → x ∈ highSet T c →
      height x = c := fun {c} hc x hl hh =>
    le_antisymm ((mem_lowSet_iff_cutHeight hc x).1 hl) ((mem_highSet_iff_cutHeight hc.le x).1 hh)
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, ⟨⟨hl, hs⟩, hh⟩, rfl⟩
    have hx := hlevel (by norm_num) x hl hh
    have hh' := height_levelShift (φ := φ) (x := x) (by rw [hx]; norm_num) (by rw [hx]; norm_num)
      (by rw [hx, hφ]; norm_num) (by rw [hx, hφ]; norm_num)
    rw [hx, hφ] at hh'
    refine ⟨⟨(mem_lowSet_iff_cutHeight (by norm_num) _).2 hh'.le,
      (mem_highSet_iff_cutHeight (by norm_num) _).2 hh'.ge⟩, ?_⟩
    exact levelShift_mem_triangleSide (by rw [hx]; norm_num) (by rw [hx]; norm_num)
      (by rw [hx, hφ]; norm_num) (by rw [hx, hφ]; norm_num) (by rw [hx, hφ]; norm_num) hs
  · obtain ⟨⟨hl, hh⟩, hs⟩ := hx
    have hx := hlevel (by norm_num) x hl hh
    have hh' := height_levelShift (φ := fun _ => 2 / 5) (x := x) (by rw [hx]; norm_num)
      (by rw [hx]; norm_num) (by norm_num) (by norm_num)
    refine ⟨levelShift (fun _ => 2 / 5) x, ⟨⟨(mem_lowSet_iff_cutHeight (by norm_num) _).2 hh'.le,
      levelShift_mem_triangleSide (by rw [hx]; norm_num) (by rw [hx]; norm_num)
        (by norm_num) (by norm_num) (by rw [hx]; norm_num) hs⟩,
      (mem_highSet_iff_cutHeight (by norm_num) _).2 hh'.ge⟩, ?_⟩
    exact levelShift_levelShift (by rw [hx]; norm_num) (by rw [hx]; norm_num) (by norm_num)
      (by norm_num) (by rw [hφ, hx])

end Canon.ChainMail

end
