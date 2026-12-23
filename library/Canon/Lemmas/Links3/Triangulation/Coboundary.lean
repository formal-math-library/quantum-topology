/-
The vertices of an H-triangulation as points of the space.
-/
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Published3.Triangulation.Coboundary

/-!
# Vertices of H-triangulations

Two vertices of tetrahedra are one vertex of the triangulation exactly when they are one point of
the space. So functions of the vertices are the restrictions of functions of the points, and the
colourings that represent one cohomology class are those that differ by coboundaries.

## Main statements

* `Published3.HTriangulation.vertex_eq_iff`: vertices of the triangulation as points of the space.
* `Published3.HTriangulation.exists_forall_vertex_eq`: functions of the vertices as functions of the
  points.
* `Published3.HTriangulation.represents_iff_addCoboundary`: the colourings that represent a class.
-/

namespace Published3.HTriangulation

open TuraevViro QuantumHyperbolic SpineCalculus

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

/-- The vertices of the triangulation that a point of a tetrahedron is: one, if the point is a
vertex of the tetrahedron, and none otherwise. -/
def verticesAt (H : HTriangulation M L)
    (p : Σ t : H.tri.Tet, TuraevViro.truncatedTetrahedron (H.tri.ideal t)) : Set H.tri.Vertex :=
  {v | ∃ a, (p.2 : Fin 4 → ℝ) = Pi.single a 1 ∧ vertex H p.1 a = v}

/-- Glued points are the same vertices. -/
theorem verticesAt_eq_of_glueStep
    {p q : Σ t : H.tri.Tet, TuraevViro.truncatedTetrahedron (H.tri.ideal t)}
    (h : GlueStep H.tri.side H.tri.perm H.tri.ideal p q) : verticesAt H p = verticesAt H q := by
  obtain ⟨t, x⟩ := p
  obtain ⟨u, y⟩ := q
  obtain ⟨f, rfl, hx, rfl, hy⟩ := h
  dsimp only at hx hy
  have hv (a : Fin 4) (ha : (x : Fin 4 → ℝ) = Pi.single a 1) :
      vertex H (H.tri.side (f, true)).1 (H.tri.perm f a) = vertex H (H.tri.side (f, false)).1 a :=
    vertex_perm H f fun h => by simp [ha, ← h] at hx
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨H.tri.perm f a, ?_, hv a ha⟩
    dsimp only at ha ⊢
    rw [hy, ha]
    funext i
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  · rintro ⟨b, hb, rfl⟩
    have ha : (x : Fin 4 → ℝ) = Pi.single ((H.tri.perm f).symm b) 1 := by
      dsimp only at hb
      funext i
      have := congrFun (hy.symm.trans hb) (H.tri.perm f i)
      simpa [Pi.single_apply, Equiv.eq_symm_apply] using this
    refine ⟨_, ha, ?_⟩
    dsimp only
    rw [← hv _ ha, Equiv.apply_symm_apply]

/-- Two vertices of tetrahedra are one vertex of the triangulation exactly when they are one point.
-/
theorem vertex_eq_iff {t u : H.tri.Tet} {a b : Fin 4} :
    vertex H t a = vertex H u b ↔
      corner H.tri H.quasiRegular.1 t a = corner H.tri H.quasiRegular.1 u b := by
  constructor
  · refine QuotInvariant.apply_eq_of_mk_eq
      (f := fun x : {x : H.tri.Tet × Fin 4 // ¬H.tri.ideal x.1 x.2} =>
        corner H.tri H.quasiRegular.1 x.1.1 x.1.2) ?_
    rintro ⟨⟨t, a⟩, ht⟩ ⟨⟨u, b⟩, hu⟩ ⟨f, rfl, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (cornerPoint_perm H.quasiRegular f ha).symm
  · intro h
    have h1 := QuotInvariant.apply_eq_of_mk_eq (f := verticesAt H)
      (fun p q => verticesAt_eq_of_glueStep) (H.tri.homeo.injective h)
    obtain ⟨c, hc, hv⟩ := h1.subset ⟨a, rfl, rfl⟩
    have hcb : c = b := by
      by_contra hne
      have := congrFun hc b
      simp [Ne.symm hne] at this
    rw [← hv, hcb]

variable {G : Type*} [AddCommGroup G]

/-- Every function of the vertices is the restriction of a function of the points. -/
theorem exists_forall_vertex_eq (c : H.tri.Vertex → G) :
    ∃ d : M → G, ∀ t a, d (corner H.tri H.quasiRegular.1 t a) = c (vertex H t a) := by
  classical
  refine ⟨fun x => if h : ∃ p : H.tri.Tet × Fin 4, corner H.tri H.quasiRegular.1 p.1 p.2 = x then
    c (vertex H h.choose.1 h.choose.2) else 0, fun t a => ?_⟩
  have h : ∃ p : H.tri.Tet × Fin 4, corner H.tri H.quasiRegular.1 p.1 p.2 =
      corner H.tri H.quasiRegular.1 t a := ⟨(t, a), rfl⟩
  exact (dif_pos h).trans (congrArg c (vertex_eq_iff.2 h.choose_spec))

/-- The colourings that represent a class are those that differ from one of them by a coboundary. -/
theorem represents_iff_addCoboundary {Φ Φ' : H.Colouring G} {φ : FirstCohomologyClass M G}
    (h : Φ.Represents φ) : Φ'.Represents φ ↔ ∃ c, Φ' = addCoboundary Φ c := by
  obtain ⟨ψ, rfl, rfl⟩ := exists_cocycleColouring_eq h
  constructor
  · intro h'
    obtain ⟨d, rfl⟩ := exists_gauge_cocycleColouring_eq h'
    refine ⟨Quot.lift (fun x => d (corner H.tri H.quasiRegular.1 x.1.1 x.1.2)) fun x y hxy => ?_,
      colouring_ext fun t a b => rfl⟩
    exact congrArg d (vertex_eq_iff.1 (Quot.sound hxy))
  · rintro ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := exists_forall_vertex_eq c
    have : addCoboundary (cocycleColouring H ψ) c = cocycleColouring H (ψ.gauge d) :=
      colouring_ext fun t a b => by
        rw [cocycleColouring_gauge_value, hd, hd]
        rfl
    rw [this]
    exact cocycleColouring_represents H (ψ.toClass_gauge d)

end Published3.HTriangulation
