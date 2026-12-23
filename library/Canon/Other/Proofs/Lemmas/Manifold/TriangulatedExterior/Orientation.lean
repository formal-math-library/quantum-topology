import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Lift
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Manifold.Tube

/-!
# Orientation of a triangulated exterior

Signs of the orders of the vertices of tetrahedra, opposite across a common triangle, give an
orientation mod 2 of a complex of tetrahedra. So a triangulated space that maps injectively into an
orientable three-manifold, such as the exterior of a tube in the sphere, has oriented tetrahedra.

## Main results

* `Canon.TriangleSurface.IsTetrahedralOrientation.exists_isOrientation`
* `Canon.Triangulation.exists_isOrientation_of_injective`
* `Canon.exists_isOrientation_tetraComplex`
-/

open Set

namespace Canon

namespace TriangleSurface

variable {V α : Type*} [LinearOrder V] [DecidableEq α] {Q : Finset (Finset α)}
  {P : α → α → α → α → Prop}

/-- Signs of the orders of the vertices, read on increasing orders, orient the tetrahedra. -/
theorem IsTetrahedralOrientation.exists_isOrientation (hP : IsTetrahedralOrientation Q P)
    (K : TetraComplex V) (f : V ↪ α) (hf : ∀ s ∈ K.tets, s.map f ∈ Q) :
    ∃ ε, K.IsOrientation ε := by
  classical
  let ε : Finset V → ZMod 2 := fun s =>
    if h : s.card = 4 then
      if P (f (s.orderEmbOfFin h 0)) (f (s.orderEmbOfFin h 1)) (f (s.orderEmbOfFin h 2))
        (f (s.orderEmbOfFin h 3)) then 0 else 1
    else 0
  refine ⟨ε, fun F hF s hs t ht hne => ?_⟩
  -- the sign of an increasing order
  have hε : ∀ {x y z w : V}, x < y → y < z → z < w → ({x, y, z, w} : Finset V) ∈ K.tets →
      ε {x, y, z, w} = if P (f x) (f y) (f z) (f w) then 0 else 1 := by
    intro x y z w hxy hyz hzw hmem
    have hc := K.card_of_mem _ hmem
    have hu : ![x, y, z, w] = ({x, y, z, w} : Finset V).orderEmbOfFin hc :=
      Finset.orderEmbOfFin_unique hc (fun i => by fin_cases i <;> simp)
        (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simpa)
    simp only [ε, dif_pos hc, ← hu]
    rfl
  obtain ⟨s₀, -, -, hFc⟩ := K.mem_triangles.1 hF
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c, a < b ∧ b < c ∧ ({a, b, c} : Finset V) = F :=
    ⟨F.orderEmbOfFin hFc 0, F.orderEmbOfFin hFc 1, F.orderEmbOfFin hFc 2,
      (F.orderEmbOfFin hFc).strictMono (by decide), (F.orderEmbOfFin hFc).strictMono (by decide), by
        conv_rhs => rw [← F.image_orderEmbOfFin_univ hFc]
        rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl]
        simp⟩
  have hac := hab.trans hbc
  -- the sign of a tetrahedron with that of the triangle is the sign of the triangle and the apex
  have key : ∀ s ∈ K.tetsAt {a, b, c}, ∃ r ∉ ({a, b, c} : Finset V), s = insert r {a, b, c} ∧
      ({f a, f b, f c, f r} : Finset α) ∈ Q ∧
      ε s + TetraComplex.faceSign s {a, b, c} = if P (f a) (f b) (f c) (f r) then 1 else 0 := by
    intro s hs
    obtain ⟨hst, hsub⟩ := Finset.mem_filter.1 hs
    obtain ⟨r, hr, rfl⟩ := exists_eq_insert hsub (by rw [K.card_of_mem s hst, hFc])
    have hra : r ≠ a := fun e => hr (by simp [e])
    have hrb : r ≠ b := fun e => hr (by simp [e])
    have hrc : r ≠ c := fun e => hr (by simp [e])
    have hQ : ({f a, f b, f c, f r} : Finset α) ∈ Q := by
      convert hf _ hst using 1
      ext x
      simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨r, hr, rfl, hQ, ?_⟩
    have hdiff : (insert r {a, b, c} : Finset V) \ {a, b, c} = {r} := by
      rw [Finset.insert_sdiff_of_notMem _ hr, Finset.sdiff_self]
      rfl
    have hsign : TetraComplex.faceSign (insert r {a, b, c}) {a, b, c} =
        (if a < r then 1 else 0) + ((if b < r then 1 else 0) + (if c < r then 1 else 0)) := by
      rw [TetraComplex.faceSign, hdiff, Finset.sum_singleton, Finset.sum_insert
        (by simp [hab.ne, hac.ne]), Finset.sum_insert (by simp [hbc.ne]), Finset.sum_singleton]
    have hperm : ∀ {x y z w : α}, (∀ u, (u = x ∨ u = y ∨ u = z ∨ u = w) ↔
        (u = f a ∨ u = f b ∨ u = f c ∨ u = f r)) → ({x, y, z, w} : Finset α) ∈ Q := fun h => by
      convert hQ using 1
      ext u
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h u
    rw [hsign]
    rcases lt_trichotomy r a with h | h | h
    · rw [hε h hab hbc hst]
      have h1 := hP.swap_fst (f a) (f r) (f b) (f c) (hperm fun u => by tauto)
      have h2 := hP.swap_mid (f a) (f b) (f r) (f c) (hperm fun u => by tauto)
      have h3 := hP.swap_last (f a) (f b) (f c) (f r) hQ
      simp only [h.not_gt, (h.trans hab).not_gt, (h.trans hac).not_gt, if_false, h1, h2, h3,
        ite_not, not_not]
      split_ifs <;> decide
    · exact absurd h hra
    rcases lt_trichotomy r b with h' | h' | h'
    · rw [Finset.insert_comm, hε h h' hbc (Finset.insert_comm r a {b, c} ▸ hst)]
      have h2 := hP.swap_mid (f a) (f b) (f r) (f c) (hperm fun u => by tauto)
      have h3 := hP.swap_last (f a) (f b) (f c) (f r) hQ
      simp only [h, h'.not_gt, (h'.trans hbc).not_gt, if_true, if_false, h2, h3, not_not]
      split_ifs <;> decide
    · exact absurd h' hrb
    rcases lt_trichotomy r c with h'' | h'' | h''
    · have he : (insert r {a, b, c} : Finset V) = {a, b, r, c} := by
        rw [Finset.insert_comm r a, Finset.insert_comm r b]
      rw [he, hε hab h' h'' (he ▸ hst)]
      have h3 := hP.swap_last (f a) (f b) (f c) (f r) hQ
      simp only [h, h', h''.not_gt, if_true, if_false, h3, ite_not]
      split_ifs <;> decide
    · exact absurd h'' hrc
    · have he : (insert r {a, b, c} : Finset V) = {a, b, c, r} := by
        rw [Finset.insert_comm r a, Finset.insert_comm r b, Finset.pair_comm r c]
      rw [he, hε hab hbc h'' (he ▸ hst)]
      simp only [h, h', h'', if_true]
      split_ifs <;> decide
  obtain ⟨r, -, rfl, hrQ, hεs⟩ := key s hs
  obtain ⟨r', -, rfl, hr'Q, hεt⟩ := key t ht
  have hopp := hP.opposite _ _ _ _ _ hrQ hr'Q fun e => hne (by rw [f.injective e])
  rw [hεs, hεt]
  simp only [hopp]
  split_ifs <;> decide

end TriangleSurface

namespace Triangulation

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The tetrahedra of a triangulated space with a continuous injection into an orientable
three-manifold have an orientation. -/
theorem exists_isOrientation_of_injective (T : Triangulation M) (hX : IsOrientableManifold 3 X)
    {g : M → X} (hg : Continuous g) (hi : Function.Injective g) :
    ∃ ε, T.tetraComplex.IsOrientation ε := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ => 0, fun F hF s hs t ht hne => ?_⟩
    obtain ⟨hst, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, hfaces, -⟩ := Finset.mem_filter.1 hst
    obtain ⟨v, hv⟩ := (T.complex.isRelLowerSet_faces hfaces).1
    have hvS : unitVertex v ∈ T.geometricComplex.space :=
      Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, ⟨s, hfaces, rfl⟩,
        subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hv))⟩
    exact (hM.false (T.spaceHomeo ⟨_, hvS⟩)).elim
  obtain ⟨p⟩ := hM
  let ρ : (Fin T.numVertices → ℝ) → X := fun x =>
    if hx : x ∈ T.geometricComplex.space then g (T.spaceHomeo ⟨x, hx⟩) else g p
  have hρ : ∀ x (hx : x ∈ T.geometricComplex.space), ρ x = g (T.spaceHomeo ⟨x, hx⟩) :=
    fun x hx => dif_pos hx
  have hc : ContinuousOn ρ T.geometricComplex.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.comp T.spaceHomeo.continuous).congr fun x => (hρ x x.2).symm
  have hρi : InjOn ρ T.geometricComplex.space := fun x hx y hy h => by
    rw [hρ x hx, hρ y hy] at h
    exact congrArg Subtype.val (T.spaceHomeo.injective (hi h))
  obtain ⟨P, hP⟩ :=
    SphereTheorem.exists_tetrahedralOrientation hX T.finite_faces_geometricComplex hc hρi
  refine hP.exists_isOrientation T.tetraComplex unitVertex fun s hs => ?_
  obtain ⟨-, hfaces, hcard⟩ := Finset.mem_filter.1 hs
  exact (mem_topFaces _).2 ⟨⟨s, hfaces, rfl⟩, by rw [Finset.card_map, hcard]⟩

end Triangulation

/-- The tetrahedra of a triangulated exterior of a tube in the three-sphere have an orientation. -/
theorem exists_isOrientation_tetraComplex {τ : SolidTorus → SphereThree}
    (T : Triangulation (knotExterior τ)) : ∃ ε, T.tetraComplex.IsOrientation ε :=
  T.exists_isOrientation_of_injective isOrientableManifold_sphere continuous_subtype_val
    Subtype.val_injective

end Canon
