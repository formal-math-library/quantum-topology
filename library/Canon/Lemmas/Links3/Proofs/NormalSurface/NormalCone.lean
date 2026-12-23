import Canon.Bridge.Proofs.NormalSurface.VertexSolution

/-!
# The normal cone of a triangulation and its minimal vertex solutions

The official vectors of normal coordinates have an entry for each tetrahedron and each of the seven
numbered types of discs in it; those of `Canon.Triangulation` have an entry for each set of vertices
that a disc may cut off.  The two index sets are in bijection, and under this bijection the official
cone `NormalSurface.hakenCone` is the cone `Canon.Triangulation.normalCone`, and the minimal vertex
solutions are the same.

## Main results

* `Published3.Links.NormalCone.mem_hakenCone_iff`: the cones agree.
* `Published3.Links.NormalCone.isMinimalVertexSolution_iff`,
  `exists_eq_of_isMinimalVertexSolution`: the minimal vertex solutions agree.
-/

noncomputable section

namespace Published3.Links.NormalCone

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- The numbered disc types of the tetrahedra of a triangulation, as the sets of vertices that the
discs cut off. -/
def discTypeEquiv :
    {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7 ≃ T.NormalDiscType :=
  (T.toTriangulationB (.refl M)).discTypeEquiv (.refl M)

/-- The tetrahedron of a disc type. -/
theorem tetrahedron_discTypeEquiv
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    (discTypeEquiv T i).tetrahedron = i.1 := rfl

/-- The vertices that a disc type cuts off. -/
theorem part_discTypeEquiv
    (i : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7) :
    (discTypeEquiv T i).part = NormalSurface.discCut i.1 i.2 := rfl

/-- **The normal cones agree**: a real vector lies in the cone `Canon.Triangulation.normalCone`
exactly when it lies in the official cone, after the renaming of the disc types. -/
theorem mem_hakenCone_iff (x : T.NormalDiscType → ℝ) :
    x ∘ discTypeEquiv T ∈ NormalSurface.hakenCone T.complex ↔ x ∈ T.normalCone :=
  (T.toTriangulationB (.refl M)).mem_hakenCone_iff_mem_normalCone (.refl M) x

/-- **The minimal vertex solutions agree**: a vector of natural numbers is a minimal vertex solution
in one sense exactly when it is one in the other, after the renaming of the disc types. -/
theorem isMinimalVertexSolution_iff (v : T.NormalDiscType → ℕ) :
    NormalSurface.IsMinimalVertexSolution (NormalSurface.hakenCone T.complex)
      (fun i => (v (discTypeEquiv T i) : ℤ)) ↔ T.IsMinimalVertexSolution v := by
  refine ⟨fun ⟨hv0, hF, hdiv⟩ => ?_, fun h => TriangulationB.isMinimalVertexSolution_of_toOther
    (T := T.toTriangulationB (.refl M)) (e := .refl M) h⟩
  set e := discTypeEquiv T
  let w : T.NormalDiscType → ℝ := fun d => (v d : ℝ)
  have hw : (fun i => (((v (e i) : ℕ) : ℤ) : ℝ)) = w ∘ e := funext fun i => by simp [w]
  rw [hw] at hF
  have hray : ∀ y, y ∈ PointedCone.hull ℝ {w ∘ e} ↔ ∃ r : ℝ, 0 ≤ r ∧ r • (w ∘ e) = y := fun y => by
    rw [PointedCone.hull, Submodule.mem_span_singleton]
    exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  have hback : ∀ {x y : T.NormalDiscType → ℝ}, x ∘ e = y ∘ e → x = y := fun h =>
    e.surjective.injective_comp_right h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  have hpos : (0 : ℝ) < v (e i₀) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hi₀ (by simp [h])
  refine ⟨⟨fun h => hi₀ (by simp [h]), ?_, fun x hx y hy hxy => ?_⟩, fun u hu ⟨c, hc⟩ d => ?_⟩
  · exact (mem_hakenCone_iff T w).1 (hF.le ((hray _).2 ⟨1, zero_le_one, one_smul _ _⟩))
  · obtain ⟨r, -, hr⟩ := (hray _).1 (hF.mem_of_add_mem_left ((mem_hakenCone_iff T x).2 hx)
      ((mem_hakenCone_iff T y).2 hy) ((hray _).2 ⟨1, zero_le_one, by
        rw [one_smul, ← show x + y = w from hxy]; rfl⟩))
    exact ⟨r, hback hr.symm⟩
  · have hc0 : 0 ≤ c := by
      have h : (u (e i₀) : ℝ) = c * v (e i₀) := congrFun hc (e i₀)
      exact nonneg_of_mul_nonneg_left (h ▸ Nat.cast_nonneg _) hpos
    obtain ⟨m, hm⟩ := hdiv (fun i => (u (e i) : ℤ)) (by
      rw [hw]
      exact (hray _).2 ⟨c, hc0, funext fun i => by simpa [w] using (congrFun hc (e i)).symm⟩)
    have hm' : ∀ d, u d = m * v d := fun d => by
      have h := congrFun hm (e.symm d)
      simp only [Equiv.apply_symm_apply, Pi.smul_apply, nsmul_eq_mul] at h
      exact_mod_cast h
    have hm0 : m ≠ 0 := fun h => hu (funext fun d => by simp [hm', h])
    rw [hm']
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm0)

/-- Every official minimal vertex solution is a vector of natural numbers, and so one of those in
the other sense. -/
theorem exists_eq_of_isMinimalVertexSolution
    {w : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7 → ℤ}
    (hw : NormalSurface.IsMinimalVertexSolution (NormalSurface.hakenCone T.complex) w) :
    ∃ v, T.IsMinimalVertexSolution v ∧ w = fun i => (v (discTypeEquiv T i) : ℤ) := by
  have h0 : ∀ i, 0 ≤ w i := fun i => by
    have h : (0 : ℝ) ≤ w i := (hw.2.1.le (PointedCone.subset_hull rfl)).1 i
    exact_mod_cast h
  have h : w = fun i => (((w ((discTypeEquiv T).symm (discTypeEquiv T i))).toNat : ℕ) : ℤ) :=
    funext fun i => by rw [Equiv.symm_apply_apply, Int.toNat_of_nonneg (h0 i)]
  exact ⟨fun d => (w ((discTypeEquiv T).symm d)).toNat,
    (isMinimalVertexSolution_iff T _).1 (h ▸ hw), h⟩

end Published3.Links.NormalCone
