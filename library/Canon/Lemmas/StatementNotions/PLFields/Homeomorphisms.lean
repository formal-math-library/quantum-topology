import Canon.Lemmas.StatementNotions.PLFields.CollarHomotopy
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Homeomorphisms, extended isotopies and boundary values

A family of submodules of the combinations of fields that is preserved by all homeomorphisms is
mapped onto itself by them.  Extended isotopic fields have the same boundary value.
-/

universe w

open Set

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k : ℕ} (S : SystemOfFields n)

theorem map_map_symm {X Y : Manifold k} (e : X.Homeo Y) (x : S.Field Y) :
    S.map e (S.map e.symm x) = x := by
  rw [← S.map_trans, show e.symm.trans e = .refl _ from PLHomeo.ext fun p => e.apply_symm_apply p,
    S.map_refl]

variable {S}

/-- The collar image of a field is obtained by collapsing the collar. -/
theorem exists_restricts_collapse {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : IsCollarImage S x x') :
    ∃ ρ : M → M, (∀ b, ρ (M.incl b) = M.incl b) ∧ S.Restricts ρ x x' := by
  obtain ⟨C, y, e, hy, he, hl, hr⟩ := h
  obtain ⟨ρ, hρl, hρr⟩ := C.exists_collapse
  obtain ⟨z, hx, hz⟩ := S.exists_sum C.isSum x e
  refine ⟨ρ, C.collapse_incl hρl hρr, S.restricts_glue C.glue
    (S.restricts_sum C.isSum hx hz hl hr) (S.restricts_sum C.isSum hx hz ?_ ?_)⟩
  · rw [show (ρ ∘ C.glue.proj) ∘ C.inl = id from funext hρl]
    exact S.restricts_id x
  · rw [show (ρ ∘ C.glue.proj) ∘ C.inr = (M.incl ∘ C.base) ∘ C.proj from funext hρr]
    exact S.restricts_comp hy he

/-- Collar maps keep the boundary value. -/
theorem bd_eq_of_isCollarImage {M : Manifold (k + 1)} {x x' : S.Field M}
    (h : IsCollarImage S x x') : S.bd x = S.bd x' := by
  obtain ⟨ρ, hρ, h⟩ := exists_restricts_collapse h
  have h' := S.restricts_comp h (S.restricts_bd x')
  rw [show ρ ∘ M.incl = M.incl from funext hρ] at h'
  exact S.restricts_incl_iff.1 h'

/-- Extended isotopies keep the boundary value. -/
theorem bd_eq_of_extendedIsotopic {X : Manifold (k + 1)} {x y : S.Field X}
    (h : ExtendedIsotopic S x y) : S.bd x = S.bd y := by
  induction h with
  | rel x y h =>
    obtain ⟨e, ⟨H, -, -, h1, hb⟩, he⟩ | h := h
    · have h2 : e ∘ X.incl = X.incl := funext fun b => (h1 _).symm.trans (hb 1 _ (mem_range_self b))
      exact (S.restricts_incl_iff.1 (h2 ▸ S.restricts_comp he (S.restricts_bd x))).symm
    · exact bd_eq_of_isCollarImage h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- If all homeomorphisms map relations to relations, they map them onto the relations. -/
theorem map_lmapDomain_eq {K : Type w} [CommRing K]
    {rel : ∀ B : Manifold (k + 1), S.Field B.boundary → Submodule K (S.Field B →₀ K)}
    (h : ∀ {B B' : Manifold (k + 1)} (e : B.Homeo B') {b u}, u ∈ rel B b →
      u.mapDomain (S.map e) ∈ rel B' (S.map e.boundary b)) {B B' : Manifold (k + 1)}
    (e : B.Homeo B') (b : S.Field B.boundary) :
    (rel B b).map (Finsupp.lmapDomain K K (S.map e)) = rel B' (S.map e.boundary b) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun u hu => h e hu) fun u hu => ?_
  refine ⟨u.mapDomain (S.map e.symm), ?_, ?_⟩
  · have h' := h (B := B') (B' := B) e.symm hu
    rwa [show S.map (Manifold.Homeo.boundary (X := B') (Y := B) e.symm) (S.map e.boundary b) = b
      from S.map_map_symm (X := B'.boundary) (Y := B.boundary) e.boundary.symm b] at h'
  · rw [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      show S.map e ∘ S.map e.symm = id from funext (S.map_map_symm e), Finsupp.mapDomain_id]

end PLBlob.SystemOfFields

end
