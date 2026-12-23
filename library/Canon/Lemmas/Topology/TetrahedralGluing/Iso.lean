/-
Homeomorphisms of glued spaces from isomorphisms of gluings.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Isomorphic gluings have homeomorphic spaces

A combinatorial isomorphism of gluings of tetrahedra induces a homeomorphism of the glued spaces
which carries vertices to vertices.  Isomorphism of gluings is an equivalence.
-/

namespace TetrahedralGluing

universe u v w

variable {σ : Type u} {σ' : Type v} {σ'' : Type w}
  {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'} {N : TetrahedralGluing σ''}

/-- The points of the standard tetrahedron with permuted coordinates: the coordinate at `c` of
the result is the coordinate of `x` at `π c`. -/
def relabelPoint (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (x : Fin 4 → ℝ) (π c), fun c => x.2.1 (π c),
    (Equiv.sum_comp π (x : Fin 4 → ℝ)).trans x.2.2⟩

/-- The value of a relabelled point. -/
@[simp]
theorem relabelPoint_apply (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    (relabelPoint π x : Fin 4 → ℝ) c = (x : Fin 4 → ℝ) (π c) :=
  rfl

/-- Relabelling the coordinates is continuous. -/
theorem continuous_relabelPoint (π : Equiv.Perm (Fin 4)) : Continuous (relabelPoint π) :=
  (continuous_pi fun c => (continuous_apply (π c)).comp continuous_subtype_val :
    Continuous fun (x : stdSimplex ℝ (Fin 4)) (c : Fin 4) => (x : Fin 4 → ℝ) (π c)).subtype_mk _

/-- Every gluing is isomorphic to itself. -/
theorem IsIso.refl (K : TetrahedralGluing σ) : K.IsIso K :=
  ⟨Equiv.refl σ, fun _ => 1, fun f => ⟨by simp, by simp⟩⟩

/-- Isomorphism of gluings is symmetric. -/
theorem IsIso.symm (h : K.IsIso L) : L.IsIso K := by
  obtain ⟨e, π, hπ⟩ := h
  refine ⟨e.symm, fun t => (π (e.symm t))⁻¹, fun f => ?_⟩
  obtain ⟨t, a⟩ := f
  have h := hπ (e.symm t, (π (e.symm t))⁻¹ a)
  simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_inv] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [h.1]
    simp
  · rw [h.1, h.2]
    simp [mul_assoc]

/-- Isomorphism of gluings is transitive. -/
theorem IsIso.trans (h : K.IsIso L) (h' : L.IsIso N) : K.IsIso N := by
  obtain ⟨e, π, hπ⟩ := h
  obtain ⟨d, ρ, hρ⟩ := h'
  refine ⟨e.trans d, fun t => ρ (e t) * π t, fun f => ?_⟩
  obtain ⟨h1, h2⟩ := hρ (e f.1, π f.1 f.2)
  rw [(hπ f).1] at h1 h2
  refine ⟨h1, ?_⟩
  rw [Equiv.trans_apply, Equiv.Perm.mul_apply, h2, (hπ f).2, mul_inv_rev]
  simp [mul_assoc]

/-- The map of glued spaces induced by a map of the tetrahedra and a relabelling of their
vertices that carry every pairing of the source to one of the target. -/
theorem glued_relabel {e : σ → σ'} {π : σ → Equiv.Perm (Fin 4)}
    (hπ : ∀ f : σ × Fin 4,
      L.partner (e f.1, π f.1 f.2) = (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
        L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹)
    {p q : Σ _ : σ, stdSimplex ℝ (Fin 4)} (h : K.Glued p q) :
    L.Glued ⟨e p.1, relabelPoint (π p.1)⁻¹ p.2⟩ ⟨e q.1, relabelPoint (π q.1)⁻¹ q.2⟩ := by
  obtain ⟨a, ha, hq, hc⟩ := h
  obtain ⟨h1, h2⟩ := hπ (p.1, a)
  refine ⟨π p.1 a, by simpa using ha, ?_, fun c => ?_⟩
  · rw [h1, hq]
  · rw [h2, hq]
    simpa using hc ((π p.1)⁻¹ c)

/-- A relabelling that carries one gluing to another gives a homeomorphism of the glued spaces,
with the relabelled coordinates, carrying the vertices exactly onto the vertices. -/
theorem exists_homeomorph_of_relabel {e : σ ≃ σ'} {π : σ → Equiv.Perm (Fin 4)}
    (hπ : ∀ f : σ × Fin 4,
      L.partner (e f.1, π f.1 f.2) = (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
        L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹) :
    ∃ φ : K.space ≃ₜ L.space,
      (∀ p, φ (Quot.mk _ p) = Quot.mk _ ⟨e p.1, relabelPoint (π p.1)⁻¹ p.2⟩) ∧
      φ '' Set.range (fun x : σ × Fin 4 => K.vertex x.1 x.2) =
        Set.range (fun x : σ' × Fin 4 => L.vertex x.1 x.2) := by
  set π' : σ' → Equiv.Perm (Fin 4) := fun t => (π (e.symm t))⁻¹ with hπ'
  have hinv : ∀ f : σ' × Fin 4,
      K.partner (e.symm f.1, π' f.1 f.2) =
          (e.symm (L.partner f).1, π' (L.partner f).1 (L.partner f).2) ∧
        K.vertexMap (e.symm f.1, π' f.1 f.2) = π' (L.partner f).1 * L.vertexMap f * (π' f.1)⁻¹ := by
    rintro ⟨t, a⟩
    have h := hπ (e.symm t, (π (e.symm t))⁻¹ a)
    simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_inv] at h
    simp only [hπ', Equiv.Perm.coe_inv]
    refine ⟨?_, ?_⟩
    · rw [h.1]
      simp
    · rw [h.1, h.2]
      simp [mul_assoc]
  let φ : K.space → L.space := Quot.map (fun p => ⟨e p.1, relabelPoint (π p.1)⁻¹ p.2⟩)
    fun p q hpq => glued_relabel hπ hpq
  let ψ : L.space → K.space := Quot.map (fun p => ⟨e.symm p.1, relabelPoint (π' p.1)⁻¹ p.2⟩)
    fun p q hpq => glued_relabel hinv hpq
  refine ⟨⟨⟨φ, ψ, fun x => ?_, fun x => ?_⟩, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · induction x using Quot.ind with
    | mk p =>
      obtain ⟨t, x⟩ := p
      refine congrArg (Quot.mk _) ?_
      simp only [hπ', inv_inv]
      rw [Sigma.mk.injEq]
      refine ⟨e.symm_apply_apply t, heq_of_eq ?_⟩
      ext c
      simp
  · induction x using Quot.ind with
    | mk p =>
      obtain ⟨t, x⟩ := p
      refine congrArg (Quot.mk _) ?_
      simp only [hπ', inv_inv]
      rw [Sigma.mk.injEq]
      refine ⟨e.apply_symm_apply t, heq_of_eq ?_⟩
      ext c
      simp
  · exact continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
      (continuous_sigmaMk (σ := fun _ : σ' => stdSimplex ℝ (Fin 4)) (i := e t)).comp
        (continuous_relabelPoint ((π t)⁻¹))))
  · exact continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
      (continuous_sigmaMk (σ := fun _ : σ => stdSimplex ℝ (Fin 4)) (i := e.symm t)).comp
        (continuous_relabelPoint ((π' t)⁻¹))))
  · have hv : ∀ t a, φ (K.vertex t a) = L.vertex (e t) (π t a) := by
      intro t a
      refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq ?_))
      ext c
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(e x.1, π x.1 x.2), (hv x.1 x.2).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨K.vertex (e.symm x.1) ((π (e.symm x.1))⁻¹ x.2), ⟨(_, _), rfl⟩, ?_⟩
      change φ (K.vertex (e.symm x.1) ((π (e.symm x.1))⁻¹ x.2)) = L.vertex x.1 x.2
      rw [hv]
      simp

/-- An isomorphism of gluings gives a homeomorphism of the glued spaces carrying the vertices
exactly onto the vertices. -/
theorem IsIso.exists_homeomorph (h : K.IsIso L) :
    ∃ φ : K.space ≃ₜ L.space,
      φ '' Set.range (fun x : σ × Fin 4 => K.vertex x.1 x.2) =
        Set.range (fun x : σ' × Fin 4 => L.vertex x.1 x.2) :=
  let ⟨_, _, hπ⟩ := h
  let ⟨φ, _, hφ⟩ := exists_homeomorph_of_relabel hπ
  ⟨φ, hφ⟩

end TetrahedralGluing
