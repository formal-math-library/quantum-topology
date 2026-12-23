/-
Arches at a vertex with a pillow for its star.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ArchPosition
import Canon.Lemmas.Topology.TetrahedralGluing.VertexPillow

/-!
# Arches at the corner of a pillow

Two tetrahedra glued along three faces around a common corner fill the link of its vertex with
two triangles.  Then all edges at the vertex have equivalent archings.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- Archings at the first two edges of the corner `3` of a pillow. -/
theorem archEquivalent_vertexPillow_one {τ : Type} (C : Context τ (Fin 2)) :
    (vertexPillow.assemble C).ArchEquivalent (.inr 0, 3, 0) (.inr 0, 3, 1) := by
  intro σ₁ σ₂ L L' hL hL'
  have hT : IsTable 4 2
      [407, 198, 335, 168, 126, 102, 240, 72, 30, 311, 144, 359, 225, 57, 273, 408, 9, 360] := by
    decide +kernel
  have hU : IsTable 4 2
      [403, 198, 307, 168, 126, 102, 240, 72, 30, 331, 144, 355, 61, 229, 277, 408, 13, 360] := by
    decide +kernel
  have hP : vertexPillow.IsArchedAt (ofTable 4 2 _ hT) 0
      (swap 0 1 * swap 1 2 * swap 2 3) twoArchEquiv := by
    revert hT
    decide +kernel
  have hQ : vertexPillow.IsArchedAt (ofTable 4 2 _ hU) 0
      (swap 0 2 * swap 2 3) twoArchEquiv := by
    revert hU
    decide +kernel
  exact ((hL.moveEquivalent (hP.isArching C (by decide) (by decide))).trans
    (vertexPillow_isPath.moveEquivalent hT hU _ _)).trans
      ((hQ.isArching C (by decide) (by decide)).moveEquivalent hL')

end Patch

variable {σ : Type}

/-- Two tetrahedra read as a patch with two tetrahedra after relabelling. -/
theorem exists_relabel_eq_pair (K : TetrahedralGluing σ) {t t' : σ} (h : t ≠ t')
    (ρ ρ' : Perm (Fin 4)) (P : Patch (Fin 2) (Fin 2))
    (hP : ∀ f g : Fin 2 × Fin 4, P.partner (.inl f) = .inl g →
      K.partner (![t, t'] f.1, (![ρ, ρ'] f.1)⁻¹ f.2) = (![t, t'] g.1, (![ρ, ρ'] g.1)⁻¹ g.2) ∧
        K.vertexMap (![t, t'] f.1, (![ρ, ρ'] f.1)⁻¹ f.2) =
          (![ρ, ρ'] g.1)⁻¹ * P.map (.inl f) * ![ρ, ρ'] f.1) :
    ∃ (τ : Type) (e : σ ≃ τ ⊕ Fin 2) (π : σ → Perm (Fin 4)) (C : Context τ (Fin 2)),
      K.relabel e π = P.assemble C ∧ e t = .inr 0 ∧ π t = ρ := by
  classical
  let e : σ ≃ {s : σ // s ≠ t ∧ s ≠ t'} ⊕ Fin 2 :=
    { toFun := fun s => if h0 : s = t then .inr 0 else if h1 : s = t' then .inr 1
        else .inl ⟨s, h0, h1⟩
      invFun := Sum.elim Subtype.val ![t, t']
      left_inv := fun s => by
        dsimp only
        split_ifs with h0 h1 <;> simp [*]
      right_inv := fun x => by
        rcases x with ⟨s, h0, h1⟩ | i
        · simp [h0, h1]
        · fin_cases i <;> simp [h.symm] }
  let π : σ → Perm (Fin 4) := fun s => if s = t then ρ else if s = t' then ρ' else 1
  have hπ : ∀ i, π (![t, t'] i) = ![ρ, ρ'] i := by
    intro i
    fin_cases i <;> simp [π, h.symm]
  have he : ∀ i, e (![t, t'] i) = .inr i := fun i => e.apply_symm_apply (.inr i)
  obtain ⟨C, hC⟩ := P.exists_eq_assemble (K.relabel e π) fun f g hfg => by
    have hs : e.symm (.inr f.1) = ![t, t'] f.1 := rfl
    obtain ⟨k1, k2⟩ := hP f g hfg
    simp only [relabel, hs, hπ, k1, k2, he]
    simp [mul_assoc]
  exact ⟨_, e, π, C, hC, he 0, hπ 0⟩

/-- Where two tetrahedra make a pillow at a corner, edges there have equivalent archings. -/
theorem archEquivalent_of_pillow (K : TetrahedralGluing σ) {t t' : σ} (h : t ≠ t')
    {a i j : Fin 4} (hai : a ≠ i) (haj : a ≠ j) (M : Perm (Fin 4))
    (hK : ∀ c, c ≠ a → K.partner (t, c) = (t', M c) ∧ K.vertexMap (t, c) = M) :
    K.ArchEquivalent (t, a, i) (t, a, j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact ArchEquivalent.refl K _
  have key : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
      ∃ ρ : Perm (Fin 4), ρ a = 3 ∧ ρ i = 0 ∧ ρ j = 1 := by decide
  obtain ⟨ρ, h0, h1, h2⟩ := key a i j hai haj hij
  have faces : ∀ f g : Fin 2 × Fin 4, Patch.vertexPillow.partner (.inl f) = .inl g →
      g = (1 - f.1, f.2) ∧ f.2 ≠ 3 ∧ Patch.vertexPillow.map (.inl f) = 1 := by
    decide +kernel
  obtain ⟨τ, e, π, C, hC, e0, p0⟩ :=
    K.exists_relabel_eq_pair h ρ (ρ * M⁻¹) Patch.vertexPillow fun f g hfg => by
      obtain ⟨rfl, hf, hm⟩ := faces f g hfg
      obtain ⟨s, c⟩ := f
      have hc : ρ⁻¹ c ≠ a := fun e => hf (by rw [← h0, ← e]; simp)
      obtain ⟨k1, k2⟩ := hK _ hc
      rw [hm]
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · simp only [Fin.isValue, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, k1, k2]
        simp [mul_inv_rev, mul_assoc]
      · have k : K.partner (t', M (ρ⁻¹ c)) = (t, ρ⁻¹ c) ∧ K.vertexMap (t', M (ρ⁻¹ c)) = M⁻¹ := by
          rw [← k1, K.partner_partner, K.vertexMap_partner, k2]
          exact ⟨rfl, rfl⟩
        simpa [mul_inv_rev, mul_assoc] using k
  refine ArchEquivalent.of_relabel (e := e) (π := π) ?_
  rw [hC]
  simpa [pairMap, e0, p0, h0, h1, h2] using Patch.archEquivalent_vertexPillow_one C

end TetrahedralGluing
