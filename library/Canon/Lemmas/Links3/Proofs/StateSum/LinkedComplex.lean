/-
Complexes of tetrahedra with a link as gluings of tetrahedra with a link.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Mates
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Published3.Triangulation.BubbleMove

/-!
# The linked gluing of a complex of tetrahedra

A `SpineCalculus.TetComplex` is given by glued tetrahedra, with names for their edges and vertices
that the gluings keep, and a set of named edges as link.  Forgetting the names leaves the official
`Published3.LinkedGluing.Data`.  Where different edges or vertices that the gluings make have
different names, as in a triangulation, nothing is lost.

## Main definitions

* `Published3.Links.LinkedComplexes.gluing`: the glued tetrahedra of a complex.
* `Published3.Links.LinkedComplexes.linked`: the same with the link.
* `Published3.Links.LinkedComplexes.IsGlued`: the edges and vertices are those the gluings make.
-/

open Equiv SpineCalculus TuraevViro

noncomputable section

namespace Published3.Links.LinkedComplexes

section Gluing

variable {τ X : Type} (g : TetrahedralGluing τ) {t t' : τ} {a b c a' b' : Fin 4}

/-- The ends of an edge may be exchanged. -/
theorem edge_comm (t : τ) (a b : Fin 4) (h : a ≠ b) : g.edge t b a h.symm = g.edge t a b h :=
  congrArg (fun e : TetrahedronEdge => (Quot.mk g.EdgeGlued (t, e) : g.Edge))
    (Subtype.ext Sym2.eq_swap)

/-- An edge is glued to one of the tetrahedron across each face at it. -/
theorem edge_across {ρ : Perm (Fin 4)} (h : a ≠ b) (ha : a ≠ c) (hb : b ≠ c)
    (ht : (g.partner (t, c)).1 = t') (hρ : g.vertexMap (t, c) = ρ) :
    g.edge t' (ρ a) (ρ b) (ρ.injective.ne h) = g.edge t a b h := by
  subst ht hρ
  exact (Quot.sound ⟨c, fun hc => (Sym2.mem_iff.1 hc).elim (ha ·.symm) (hb ·.symm), rfl, rfl⟩).symm

/-- A vertex is glued to one of the tetrahedron across each face at it. -/
theorem vertex_across {ρ : Perm (Fin 4)} (h : a ≠ c) (ht : (g.partner (t, c)).1 = t')
    (hρ : g.vertexMap (t, c) = ρ) : g.vertex t' (ρ a) = g.vertex t a := by
  subst ht hρ
  exact (g.vertex_eq_vertex_iff ((g.partner (t, c)).1, g.vertexMap (t, c) a) (t, a)).2
    (g.endPair_map h.symm h.symm)

variable {g}

/-- A pair of corners is glued to one of the tetrahedron across each face at it. -/
theorem endPair_across {ρ : Perm (Fin 4)} (ha : a ≠ c) (hb : b ≠ c)
    (ht : (g.partner (t, c)).1 = t') (hρ : g.vertexMap (t, c) = ρ) :
    g.endPair (t', ρ a, ρ b) = g.endPair (t, a, b) := by
  subst ht hρ
  exact g.endPair_map ha.symm hb.symm

/-- What is the same on glued pairs of corners depends on their class only. -/
theorem eq_of_endPair_eq {F : τ → Fin 4 → Fin 4 → X}
    (hg : ∀ t a b c, a ≠ c → b ≠ c →
      F (g.partner (t, c)).1 (g.vertexMap (t, c) a) (g.vertexMap (t, c) b) = F t a b)
    (e : g.endPair (t, a, b) = g.endPair (t', a', b')) : F t a b = F t' a' b' := by
  refine congrArg (Quot.lift (fun x : τ × Fin 4 × Fin 4 => F x.1 x.2.1 x.2.2) ?_) e
  rintro ⟨t, a, b⟩ _ ⟨c, ha, hb, rfl⟩
  exact (hg t a b c ha.symm hb.symm).symm

/-- What is the same on glued vertices depends on the vertex only. -/
theorem eq_of_vertex_eq {F : τ → Fin 4 → X}
    (hg : ∀ t a c, a ≠ c → F (g.partner (t, c)).1 (g.vertexMap (t, c) a) = F t a)
    (e : g.vertex t a = g.vertex t' a') : F t a = F t' a' :=
  eq_of_endPair_eq (F := fun t a _ => F t a) (fun t a _ c ha _ => hg t a c ha)
    ((g.vertex_eq_vertex_iff (t, a) (t', a')).1 e)

/-- What is the same on glued edges depends on the edge only. -/
theorem eq_of_edge_eq {F : τ → Fin 4 → Fin 4 → X} (hF : ∀ t a b, F t b a = F t a b)
    (hg : ∀ t a b c, a ≠ b → a ≠ c → b ≠ c →
      F (g.partner (t, c)).1 (g.vertexMap (t, c) a) (g.vertexMap (t, c) b) = F t a b)
    {h : a ≠ b} {h' : a' ≠ b'} (e : g.edge t a b h = g.edge t' a' b' h') :
    F t a b = F t' a' b' := by
  refine congrArg (Quot.lift (fun x : τ × TetrahedronEdge =>
    Sym2.lift ⟨F x.1, fun a b => hF x.1 b a⟩ x.2.1) ?_) e
  rintro ⟨t, ⟨s, hs⟩⟩ ⟨t', ⟨s', hs'⟩⟩ ⟨c, hc, rfl, hm⟩
  induction s using Sym2.ind with
  | _ a b =>
    obtain rfl : s' = s(g.vertexMap (t, c) a, g.vertexMap (t, c) b) := hm
    rw [Sym2.mem_iff, not_or] at hc
    exact (hg t a b c (fun h => hs (Sym2.mk_isDiag_iff.2 h)) (Ne.symm hc.1) (Ne.symm hc.2)).symm

/-- Two pairs of corners span one edge when they are glued up to their order. -/
theorem edge_eq_iff {h : a ≠ b} {h' : a' ≠ b'} : g.edge t a b h = g.edge t' a' b' h' ↔
    g.endPair (t, a, b) = g.endPair (t', a', b') ∨
      g.endPair (t, a, b) = g.endPair (t', b', a') := by
  have key : ∀ {a b a' b'} (h : a ≠ b) (h' : a' ≠ b'),
      g.endPair (t, a, b) = g.endPair (t', a', b') → g.edge t a b h = g.edge t' a' b' h' := by
    intro a b a' b' h h' e
    have := eq_of_endPair_eq (F := fun t a b => if h : a ≠ b then some (g.edge t a b h) else none)
      (fun t a b c ha hb => by
        by_cases h : a = b
        · simp [h]
        · rw [dif_pos h, dif_pos ((g.vertexMap (t, c)).injective.ne h),
            edge_across g h ha hb rfl rfl]) e
    rw [dif_pos h, dif_pos h'] at this
    exact Option.some_injective _ this
  refine ⟨fun e => ?_, fun e => e.elim (key h h') fun e => ?_⟩
  · have := eq_of_edge_eq (F := fun t a b => s(g.endPair (t, a, b), g.endPair (t, b, a)))
      (fun _ _ _ => Sym2.eq_swap) (fun t a b c h ha hb => congrArg₂ (s(·, ·))
        (g.endPair_map ha.symm hb.symm) (g.endPair_map hb.symm ha.symm)) e
    rcases Sym2.eq_iff.1 this with h | h
    exacts [.inl h.1, .inr h.1]
  · exact (key h (Ne.symm h') e).trans (edge_comm g _ _ _ _)

/-- Every edge is one of a tetrahedron. -/
theorem exists_edge_eq (e : g.Edge) : ∃ t a b h, g.edge t a b h = e := by
  obtain ⟨⟨t, ⟨s, hs⟩⟩, rfl⟩ := Quot.exists_rep e
  induction s using Sym2.ind with
  | _ a b => exact ⟨t, a, b, fun h => hs (Sym2.mk_isDiag_iff.2 h), rfl⟩

end Gluing

section Iso

variable {τ σ ρ : Type} {K : LinkedGluing.Data τ} {L : LinkedGluing.Data σ}
  {N : LinkedGluing.Data ρ}

/-- Isomorphism of gluings with links is symmetric. -/
theorem isIso_symm (h : K.IsIso L) : L.IsIso K := by
  obtain ⟨e, π, hπ, hl⟩ := h
  refine ⟨e.symm, fun t => (π (e.symm t))⁻¹, fun f => ?_, fun t k l h => ?_⟩
  · obtain ⟨t, a⟩ := f
    have h := hπ (e.symm t, (π (e.symm t))⁻¹ a)
    simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_inv] at h ⊢
    rw [h.1, h.2]
    simp [mul_assoc]
  · obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨k, rfl⟩ := (π t).surjective k
    obtain ⟨l, rfl⟩ := (π t).surjective l
    simpa using (hl t k l fun h' => h (congrArg _ h')).symm

/-- Isomorphism of gluings with links is transitive. -/
theorem isIso_trans (h : K.IsIso L) (h' : L.IsIso N) : K.IsIso N := by
  obtain ⟨e, π, hπ, hl⟩ := h
  obtain ⟨d, ρ, hρ, hl'⟩ := h'
  refine ⟨e.trans d, fun t => ρ (e t) * π t, fun f => ?_, fun t k l h =>
    (hl' _ _ _ ((π t).injective.ne h)).trans (hl t k l h)⟩
  obtain ⟨h1, h2⟩ := hρ (e f.1, π f.1 f.2)
  rw [(hπ f).1] at h1 h2
  refine ⟨h1, ?_⟩
  rw [Equiv.trans_apply, Equiv.Perm.mul_apply, h2, (hπ f).2, mul_inv_rev]
  simp [mul_assoc]

end Iso

section Complex

/-- The tetrahedra of a complex with their faces glued in pairs. -/
def gluing (K : TetComplex) : TetrahedralGluing K.Tet where
  partner := K.mate
  vertexMap := K.gluing
  partner_partner := K.mate_mate
  partner_ne := K.mate_ne
  vertexMap_self := K.gluing_apex
  vertexMap_partner x := eq_inv_of_mul_eq_one_left (K.gluing_mate_mul x)

variable {K : TetComplex} {t t' : K.Tet} {a b a' b' : Fin 4} {h : a ≠ b} {h' : a' ≠ b'}

/-- An edge that the gluings make has one name. -/
theorem edge_eq_of_eq (e : (gluing K).edge t a b h = (gluing K).edge t' a' b' h') :
    K.edge t a b = K.edge t' a' b' :=
  eq_of_edge_eq K.edge_symm (fun t a b c h ha hb => (K.vertex_gluing (t, c) b hb).2 a ha h) e

/-- A vertex that the gluings make has one name. -/
theorem vertex_eq_of_eq (e : (gluing K).vertex t a = (gluing K).vertex t' a') :
    K.vertex t a = K.vertex t' a' :=
  eq_of_vertex_eq (fun t a c h => (K.vertex_gluing (t, c) a h).1) e

/-- Glued tetrahedra isomorphic to those of a complex get names for their edges. -/
theorem edge_eq_of_iso {τ : Type} {g : TetrahedralGluing τ} {e : τ ≃ K.Tet} {π : τ → Perm (Fin 4)}
    (hπ : ∀ f : τ × Fin 4,
      K.mate (e f.1, π f.1 f.2) = (e (g.partner f).1, π (g.partner f).1 (g.partner f).2) ∧
        K.gluing (e f.1, π f.1 f.2) = π (g.partner f).1 * g.vertexMap f * (π f.1)⁻¹)
    {t t' : τ} (he : g.edge t a b h = g.edge t' a' b' h') :
    K.edge (e t) (π t a) (π t b) = K.edge (e t') (π t' a') (π t' b') := by
  refine eq_of_edge_eq (F := fun t a b => K.edge (e t) (π t a) (π t b))
    (fun t a b => K.edge_symm _ _ _) (fun t a b c h ha hb => ?_) he
  obtain ⟨h1, h2⟩ := hπ (t, c)
  have h3 := (K.vertex_gluing (e t, π t c) (π t b) ((π t).injective.ne hb)).2 (π t a)
    ((π t).injective.ne ha) ((π t).injective.ne h)
  rw [h1, h2] at h3
  simpa using h3

variable (K)

/-- The glued tetrahedra of a complex with its link. -/
def linked : LinkedGluing.Data K.Tet :=
  ⟨gluing K, {e | ∃ t a b h, K.edge t a b ∈ K.link ∧ (gluing K).edge t a b h = e}⟩

/-- The edges of a complex in its link. -/
@[simp]
theorem edge_mem_link_iff (t : K.Tet) (a b : Fin 4) (h : a ≠ b) :
    (linked K).1.edge t a b h ∈ (linked K).2 ↔ K.edge t a b ∈ K.link :=
  ⟨fun ⟨_, _, _, _, hl, e⟩ => edge_eq_of_eq e ▸ hl, fun hl => ⟨t, a, b, h, hl, rfl⟩⟩

/-- The edges and the vertices of a complex are those that the gluings make. -/
structure IsGlued : Prop where
  /-- Two edges of tetrahedra have one name only when they are glued. -/
  edge_eq : ∀ t a b h t' a' b' h', K.edge t a b = K.edge t' a' b' →
    (gluing K).edge t a b h = (gluing K).edge t' a' b' h'
  /-- Two vertices of tetrahedra have one name only when they are glued. -/
  vertex_eq : ∀ t a t' a', K.vertex t a = K.vertex t' a' →
    (gluing K).vertex t a = (gluing K).vertex t' a'

end Complex

end Published3.Links.LinkedComplexes
