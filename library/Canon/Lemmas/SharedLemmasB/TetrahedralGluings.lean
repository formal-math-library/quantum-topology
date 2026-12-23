/-
Triangulations by glued tetrahedra are gluings of tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors

/-!
# Two forms of gluing tetrahedra

`TuraevViro.GluedTetrahedra M` is a triangulation of the space `M`: it lists the faces with their
two sides, and allows ideal vertices.  `TetrahedralGluing τ` is a gluing of the tetrahedra in `τ`
that tells for each side to which other side it is glued.  Without ideal vertices the two are the
same.

## Main results

* `existsUnique_hasSamePairings`: glued tetrahedra have exactly one gluing with the same pairings.
* `exists_homeomorph`: without ideal vertices the space of this gluing is the triangulated space.
* `hasSamePairings_ofGluing`: every gluing of finitely many tetrahedra is that of a triangulation.
* `exists_forall_not_ideal_iff`: the spaces with a triangulation by glued tetrahedra without ideal
  vertices are the spaces of the gluings of finitely many tetrahedra.
-/

namespace SharedLemmasB.TetrahedralGluings

open TuraevViro

section Pairings

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Equiv.Perm (Fin 4)}
  {ideal : Tet → Fin 4 → Prop} {g : TetrahedralGluing Tet}
  (h : ∀ f, g.partner (side (f, false)) = side (f, true) ∧ g.vertexMap (side (f, false)) = perm f)

include h

/-- From the second side of a face the gluing goes back to the first side. -/
theorem partner_side_true (f : Face) :
    g.partner (side (f, true)) = side (f, false) ∧ g.vertexMap (side (f, true)) = (perm f)⁻¹ := by
  rw [← (h f).1, g.partner_partner, g.vertexMap_partner, (h f).2]
  exact ⟨rfl, rfl⟩

/-- Two points are glued by the gluing exactly when one step over a face leads from one of them to
the other one. -/
theorem glued_iff (p q : Σ t : Tet, truncatedTetrahedron (ideal t)) :
    g.Glued ⟨p.1, p.2.1, p.2.2.1⟩ ⟨q.1, q.2.1, q.2.2.1⟩ ↔
      GlueStep side perm ideal p q ∨ GlueStep side perm ideal q p := by
  have hapex (f : Face) : perm f (side (f, false)).2 = (side (f, true)).2 := by
    rw [← (h f).2, g.vertexMap_self, (h f).1]
  constructor
  · rintro ⟨a, ha, hq, hc⟩
    obtain ⟨⟨f, _ | _⟩, hf⟩ := side.surjective (p.1, a)
    · refine .inl ⟨f, by rw [hf], by rw [hf]; exact ha, ?_, funext fun c => ?_⟩
      · rw [← hq, ← (h f).1, hf]
      · have := hc ((perm f).symm c)
        rwa [← hf, (h f).2, Equiv.apply_symm_apply] at this
    · have h1 := partner_side_true h f
      rw [hf] at h1
      refine .inr ⟨f, by rw [← hq, h1.1], ?_, by rw [hf], funext fun c => ?_⟩
      · have := hc a
        rw [g.vertexMap_self (p.1, a), h1.1] at this
        exact this.trans ha
      · have := hc c
        rw [h1.2] at this
        exact this.symm
  · rintro (⟨f, hp, h0, hq, hc⟩ | ⟨f, hq, h0, hp, hc⟩)
    · refine ⟨(side (f, false)).2, h0, ?_, fun c => ?_⟩
      · rw [show (p.1, (side (f, false)).2) = side (f, false) from Prod.ext hp rfl, (h f).1]
        exact hq.symm
      · rw [show (p.1, (side (f, false)).2) = side (f, false) from Prod.ext hp rfl, (h f).2]
        exact (congrFun hc _).trans (congrArg _ (Equiv.symm_apply_apply _ _))
    · have h1 := partner_side_true h f
      refine ⟨(side (f, true)).2, ?_, ?_, fun c => ?_⟩
      · have := congrFun hc (side (f, true)).2
        rw [Function.comp_apply, ← hapex, Equiv.symm_apply_apply] at this
        rw [← hapex]
        exact this.trans h0
      · rw [show (p.1, (side (f, true)).2) = side (f, true) from Prod.ext hp rfl, h1.1]
        exact hq.symm
      · rw [show (p.1, (side (f, true)).2) = side (f, true) from Prod.ext hp rfl, h1.2]
        exact (congrFun hc c).symm

/-- Without ideal vertices the two glued spaces are the same. -/
def homeomorph (hi : ∀ t a, ¬ ideal t a) : g.space ≃ₜ GluedSpace side perm ideal where
  toFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, p.2.1, p.2.2, fun a ha => (hi _ a ha).elim⟩)
    fun p q hpq => ((glued_iff h ⟨p.1, p.2.1, p.2.2, fun a ha => (hi _ a ha).elim⟩
      ⟨q.1, q.2.1, q.2.2, fun a ha => (hi _ a ha).elim⟩).1 hpq).elim (Quot.sound ·)
        fun h' => (Quot.sound h').symm
  invFun := Quot.lift (fun p => Quot.mk _ ⟨p.1, p.2.1, p.2.2.1⟩)
    fun p q hpq => Quot.sound ((glued_iff h p q).2 (.inl hpq))
  left_inv := by rintro ⟨p⟩; rfl
  right_inv := by rintro ⟨p⟩; rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val)))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun t =>
    continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val)))

end Pairings

variable {M : Type*} [TopologicalSpace M]

/-- Glued tetrahedra have exactly one gluing with the same pairings. -/
theorem existsUnique_hasSamePairings (T : GluedTetrahedra M) : ∃! g, T.HasSamePairings g := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have hp : g'.partner = g.partner := funext fun s => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective s
    · rw [(hg f).1, (hg' f).1]
    · rw [(partner_side_true hg f).1, (partner_side_true hg' f).1]
  have hv : g'.vertexMap = g.vertexMap := funext fun s => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective s
    · rw [(hg f).2, (hg' f).2]
    · rw [(partner_side_true hg f).2, (partner_side_true hg' f).2]
  cases g
  cases g'
  simp only at hp hv
  subst hp hv
  rfl

/-- Without ideal vertices the space of the gluing is the triangulated space, by the homeomorphism
of the triangulation. -/
theorem exists_homeomorph {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}
    (h : T.HasSamePairings g) (hi : ∀ t a, ¬ T.ideal t a) :
    ∃ φ : g.space ≃ₜ M, ∀ (t : T.Tet) (x : stdSimplex ℝ (Fin 4)), φ (Quot.mk _ ⟨t, x⟩) =
      T.homeo (Quot.mk _ ⟨t, x.1, x.2, fun a ha => (hi t a ha).elim⟩) :=
  ⟨(homeomorph h hi).trans T.homeo, fun _ _ => rfl⟩

variable {τ : Type} [Fintype τ] (g : TetrahedralGluing τ)

/-- The sides that come first in their pair, for a numbering of all sides: they stand for the
faces. -/
def FirstSide : Type :=
  {s : τ × Fin 4 // Fintype.equivFin (τ × Fin 4) s < Fintype.equivFin (τ × Fin 4) (g.partner s)}

noncomputable instance : Fintype (FirstSide g) :=
  Fintype.ofInjective (fun s : FirstSide g => s.1) Subtype.val_injective

open Classical in
/-- Every side is the first or the second one of exactly one pair. -/
noncomputable def sideEquiv : FirstSide g × Bool ≃ τ × Fin 4 where
  toFun z := if z.2 then g.partner z.1.1 else z.1.1
  invFun s :=
    if h : Fintype.equivFin (τ × Fin 4) s < Fintype.equivFin (τ × Fin 4) (g.partner s) then
      (⟨s, h⟩, false)
    else (⟨g.partner s, by
      rw [g.partner_partner]
      exact lt_of_le_of_ne (not_lt.1 h) fun e =>
        g.partner_ne s ((Fintype.equivFin (τ × Fin 4)).injective e)⟩, true)
  left_inv := by
    rintro ⟨⟨s, hs⟩, _ | _⟩
    · simp [hs]
    · simp [g.partner_partner, not_lt.2 hs.le]
  right_inv s := by
    dsimp only
    by_cases h : Fintype.equivFin (τ × Fin 4) s < Fintype.equivFin (τ × Fin 4) (g.partner s) <;>
      simp [h, g.partner_partner]

/-- The triangulation of a space to which the space of a gluing is homeomorphic. -/
noncomputable def ofGluing (e : g.space ≃ₜ M) : GluedTetrahedra M where
  Tet := τ
  Face := FirstSide g
  side := sideEquiv g
  perm s := g.vertexMap s.1
  perm_apex s := g.vertexMap_self s.1
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := (homeomorph (side := sideEquiv g) (fun _ => ⟨rfl, rfl⟩) fun _ _ => id).symm.trans e

/-- The triangulation of a gluing has the pairings of the gluing. -/
theorem hasSamePairings_ofGluing (e : g.space ≃ₜ M) : (ofGluing g e).HasSamePairings g :=
  fun _ => ⟨rfl, rfl⟩

/-- A space has a triangulation by glued tetrahedra without ideal vertices exactly when it is the
space of a gluing of finitely many tetrahedra. -/
theorem exists_forall_not_ideal_iff : (∃ T : GluedTetrahedra M, ∀ t a, ¬ T.ideal t a) ↔
    ∃ (τ : Type) (_ : Finite τ) (g : TetrahedralGluing τ), Nonempty (g.space ≃ₜ M) := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
    exact ⟨T.Tet, inferInstance, g, ⟨(exists_homeomorph hg hT).choose⟩⟩
  · rintro ⟨τ, _, g, ⟨e⟩⟩
    have := Fintype.ofFinite τ
    exact ⟨ofGluing g e, fun _ _ => id⟩

end SharedLemmasB.TetrahedralGluings
