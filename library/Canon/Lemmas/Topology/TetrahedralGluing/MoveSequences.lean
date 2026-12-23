/-
2–3 moves under isomorphisms of gluings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.IdealMoves
import Mathlib.Data.Fintype.EquivFin

/-!
# Moves and isomorphisms of gluings

A 2–3 move is invariant under isomorphism on both sides, and every gluing of finitely many
tetrahedra is isomorphic to one indexed by an initial segment of the natural numbers, so
sequences of moves can be followed on gluings alone.
-/

universe v w

namespace TetrahedralGluing

variable {σ σ' ρ ρ' : Type v} {A : TetrahedralGluing σ} {B : TetrahedralGluing σ'}
  {A' : TetrahedralGluing ρ} {B' : TetrahedralGluing ρ'}

/-- A 2–3 move may be followed on isomorphic gluings. -/
theorem IsTwoThreeMove.congr (h : A.IsTwoThreeMove B) (hA : A.IsIso A') (hB : B.IsIso B') :
    A'.IsTwoThreeMove B' := by
  obtain ⟨τ, A₀, B₀, hm, hA₀, hB₀⟩ := h
  exact ⟨τ, A₀, B₀, hm, hA.symm.trans hA₀, hB.symm.trans hB₀⟩

/-- The gluing `A` carried along a bijection of the tetrahedra. -/
def reindex {σ' : Type w} (A : TetrahedralGluing σ) (e : σ ≃ σ') : TetrahedralGluing σ' where
  partner f := (e (A.partner (e.symm f.1, f.2)).1, (A.partner (e.symm f.1, f.2)).2)
  vertexMap f := A.vertexMap (e.symm f.1, f.2)
  partner_partner f := by simp [A.partner_partner]
  partner_ne f hf := by
    simp only [Prod.ext_iff] at hf
    exact A.partner_ne (e.symm f.1, f.2) (Prod.ext (e.eq_symm_apply.2 hf.1) hf.2)
  vertexMap_self f := A.vertexMap_self _
  vertexMap_partner f := by simp [A.vertexMap_partner]

/-- Carrying a gluing along a bijection gives an isomorphic gluing. -/
theorem isIso_reindex {σ' : Type w} (A : TetrahedralGluing σ) (e : σ ≃ σ') : A.IsIso (A.reindex e) :=
  ⟨e, fun _ => 1, fun f => ⟨by simp [reindex], by simp [reindex]⟩⟩

/-- A gluing of finitely many tetrahedra is isomorphic to one indexed by an initial segment of
the natural numbers. -/
theorem exists_isIso_fin {σ : Type v} [Finite σ] (A : TetrahedralGluing σ) :
    ∃ (n : ℕ) (B : TetrahedralGluing (Fin n)), A.IsIso B :=
  ⟨_, _, A.isIso_reindex (Finite.equivFin σ)⟩

end TetrahedralGluing
