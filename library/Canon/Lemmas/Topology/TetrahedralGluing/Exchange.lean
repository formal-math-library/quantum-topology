/-
Exchanging a patch inside another.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.PatchUnion

/-!
# Patches inside patches

Two patches whose pairings differ exactly as two inner patches with common ports do are, in
every surrounding, the two inner patches in one surrounding.  For patches on explicitly given
tetrahedra the hypotheses are checked by evaluation.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

variable {B γ αX αY BX τ : Type} {P₀ : Patch (γ ⊕ αX) B} {Q₀ : Patch (γ ⊕ αY) B}
  {X : Patch αX BX} {Y : Patch αY BX}

/-- When a patch contains an inner patch and another differs from it by a second inner patch with
the same ports, both are, in every surrounding, the two inner patches in one surrounding. -/
theorem exists_assemble_eq
    (hX : ∀ i g, X.partner (.inl i) = .inl g →
      P₀.partner (.inl (.inr i.1, i.2)) = .inl (.inr g.1, g.2) ∧
        P₀.map (.inl (.inr i.1, i.2)) = X.map (.inl i))
    (hY : ∀ i g, Y.partner (.inl i) = .inl g →
      Q₀.partner (.inl (.inr i.1, i.2)) = .inl (.inr g.1, g.2) ∧
        Q₀.map (.inl (.inr i.1, i.2)) = Y.map (.inl i))
    (hpair : ∀ z z' : γ × Fin 4 ⊕ BX, P₀.partner (.inl (X.embed z).1) = .inl (X.embed z').1 →
      Q₀.partner (.inl (Y.embed z).1) = .inl (Y.embed z').1 ∧
        Q₀.map (.inl (Y.embed z).1) = (Y.embed z').2 * (X.embed z').2⁻¹ *
          P₀.map (.inl (X.embed z).1) * (X.embed z).2 * (Y.embed z).2⁻¹)
    (hport : ∀ b (z : γ × Fin 4 ⊕ BX), P₀.partner (.inr b) = .inl (X.embed z).1 →
      Q₀.partner (.inr b) = .inl (Y.embed z).1 ∧
        Q₀.map (.inr b) = (Y.embed z).2 * (X.embed z).2⁻¹ * P₀.map (.inr b))
    (C : Context τ B) :
    ∃ C' : Context (τ ⊕ γ) BX,
      (P₀.assemble C).reindex (sumAssoc τ γ αX).symm = X.assemble C' ∧
        (Q₀.assemble C).reindex (sumAssoc τ γ αY).symm = Y.assemble C' := by
  set K := (P₀.assemble C).reindex (sumAssoc τ γ αX).symm with hK
  have inner : ∀ {α' : Type} {R : Patch (γ ⊕ α') B} {Z : Patch α' BX},
      (∀ i g, Z.partner (.inl i) = .inl g →
        R.partner (.inl (.inr i.1, i.2)) = .inl (.inr g.1, g.2) ∧
          R.map (.inl (.inr i.1, i.2)) = Z.map (.inl i)) →
      ∀ i g, Z.partner (.inl i) = .inl g →
        ((R.assemble C).reindex (sumAssoc τ γ α').symm).partner (.inr i.1, i.2) =
            (.inr g.1, g.2) ∧
          ((R.assemble C).reindex (sumAssoc τ γ α').symm).vertexMap (.inr i.1, i.2) =
            Z.map (.inl i) := by
    intro α' R Z hR i g hig
    obtain ⟨h1, h2⟩ := hR i g hig
    obtain ⟨k1, k2⟩ := R.assemble_inner C h1
    simp only [reindex, Equiv.symm_symm, sumAssoc_apply_inr]
    rw [k1, k2]
    exact ⟨by simp, h2⟩
  obtain ⟨C', hC'⟩ := X.exists_eq_assemble K (inner hX)
  refine ⟨C', hC', Y.eq_assemble C' _ (inner hY) fun z => ?_⟩
  obtain ⟨k1, k2⟩ := X.assemble_embed C' z
  rw [← hC'] at k1 k2
  -- a face of the surroundings is a face outside, or a face of the named patch
  let S : ∀ {α' : Type} (_ : Patch α' BX), (τ ⊕ γ) × Fin 4 ⊕ BX →
      ((τ ⊕ (γ ⊕ α')) × Fin 4) × Perm (Fin 4) := fun {α'} Z y =>
    ((sumAssoc τ γ α' (Z.embed y).1.1, (Z.embed y).1.2), (Z.embed y).2)
  have hS : ∀ y : (τ ⊕ γ) × Fin 4 ⊕ BX, (∃ t a, (S X y).1 = (.inl t, a) ∧ (S Y y).1 = (.inl t, a) ∧
      (S X y).2 = 1 ∧ (S Y y).2 = 1) ∨ ∃ y₀ : γ × Fin 4 ⊕ BX,
        y = y₀.map (fun f => (.inr f.1, f.2)) id := by
    rintro (⟨t | g, a⟩ | b)
    exacts [.inl ⟨t, a, rfl, rfl, rfl, rfl⟩, .inr ⟨.inl (g, a), rfl⟩, .inr ⟨.inr b, rfl⟩]
  have hlift : ∀ {α' : Type} (Z : Patch α' BX) (y₀ : γ × Fin 4 ⊕ BX),
      S Z (y₀.map (fun f => (.inr f.1, f.2)) id) =
        ((.inr (Z.embed y₀).1.1, (Z.embed y₀).1.2), (Z.embed y₀).2) := by
    rintro α' Z (f | b) <;> simp [S, embed]
  have hcut : ∀ {y : (τ ⊕ γ) × Fin 4 ⊕ BX} {x : τ × Fin 4 ⊕ B},
      (S X y).1 = (P₀.embed x).1 → (Q₀.embed x).1 = (S Y y).1 ∧
        (Q₀.embed x).2 * (P₀.embed x).2⁻¹ = (S Y y).2 * (S X y).2⁻¹ := by
    intro y x hyx
    rcases hS y with ⟨t, a, e1, e2, e3, e4⟩ | ⟨y₀, rfl⟩
    · rcases x with f | b
      · rw [e1] at hyx
        rw [e2, e3, e4]
        simp only [embed, Prod.mk.injEq, Sum.inl.injEq] at hyx
        simp [embed, hyx.1, hyx.2]
      · simp [e1, embed] at hyx
    · rcases x with f | b
      · simp [hlift, embed] at hyx
      simp only [hlift] at hyx ⊢
      have hface : P₀.portFace b = (X.embed y₀).1 := by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hyx
        exact Prod.ext (Sum.inr_injective h1).symm h2.symm
      have hpb : P₀.partner (.inr b) = .inl (X.embed y₀).1 := by rw [← P₀.inl_portFace, hface]
      obtain ⟨q1, q2⟩ := hport b y₀ hpb
      have hf : Q₀.portFace b = (Y.embed y₀).1 :=
        Sum.inl_injective ((Q₀.inl_portFace b).trans q1)
      refine ⟨?_, ?_⟩
      · change ((Sum.inr (Q₀.portFace b).1 : τ ⊕ (γ ⊕ αY)), (Q₀.portFace b).2) = _
        rw [hf]
      · change Q₀.map (.inr b) * (P₀.map (.inr b))⁻¹ = _
        rw [q2]
        simp
  have hPS : ∀ y, K.partner (X.embed y).1 =
      (((sumAssoc τ γ αX).symm ((P₀.assemble C).partner (S X y).1).1),
        ((P₀.assemble C).partner (S X y).1).2) ∧
      K.vertexMap (X.embed y).1 = (P₀.assemble C).vertexMap (S X y).1 := fun y => by
    simp [K, reindex, S]
  have hback : (P₀.assemble C).partner (S X z).1 = (S X (C'.partner z)).1 := by
    have := (hPS z).1.symm.trans k1
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    refine Prod.ext ?_ h2
    simp only at h1
    simp only [S]
    rw [← h1, Equiv.apply_symm_apply]
  have hmap : (P₀.assemble C).vertexMap (S X z).1 =
      (S X (C'.partner z)).2 * C'.map z * (S X z).2⁻¹ := (hPS z).2.symm.trans k2
  have hgoal : (Q₀.assemble C).partner (S Y z).1 = (S Y (C'.partner z)).1 ∧
      (Q₀.assemble C).vertexMap (S Y z).1 =
        (S Y (C'.partner z)).2 * C'.map z * (S Y z).2⁻¹ := by
    rcases hc : P₀.classify (S X z).1 with ⟨x, p⟩ | ⟨g, p⟩
    · have hx : (P₀.embed x).1 = (S X z).1 := (congrArg Prod.fst (P₀.embed_of_classify hc) :)
      obtain ⟨a1, a2⟩ := P₀.assemble_embed C x
      rw [hx] at a1 a2
      obtain ⟨b1, b2⟩ := hcut hx.symm
      obtain ⟨c1, c2⟩ := hcut (hback.symm.trans a1)
      obtain ⟨d1, d2⟩ := Q₀.assemble_embed C x
      rw [b1, c1] at d1
      rw [b1] at d2
      refine ⟨d1, d2.trans ?_⟩
      rw [mul_inv_eq_iff_eq_mul] at b2 c2
      rw [b2, c2]
      have := a2.symm.trans hmap
      rw [mul_inv_eq_iff_eq_mul] at this
      calc _ = (S Y (C'.partner z)).2 * (S X (C'.partner z)).2⁻¹ *
            ((P₀.embed (C.partner x)).2 * C.map x) * (P₀.embed x).2⁻¹ * (S X z).2 *
              (S Y z).2⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [this]; simp [mul_assoc]
    · rcases hS z with ⟨t, a, e1, -, -, -⟩ | ⟨y₀, hy₀⟩
      · simp [e1, classify] at hc
      subst hy₀
      simp only [hlift, classify] at hc
      rcases hp0 : P₀.partner (.inl (X.embed y₀).1) with k | b
      swap
      · simp [hp0] at hc
      obtain ⟨a1, a2⟩ := P₀.assemble_inner C hp0
      simp only [hlift] at hback hmap ⊢
      rw [a1] at hback
      rw [a2] at hmap
      rcases hS (C'.partner (y₀.map (fun f => (.inr f.1, f.2)) id)) with
        ⟨t, a, e1, -, -, -⟩ | ⟨y₁, hy₁⟩
      · simp [e1] at hback
      rw [hy₁, hlift] at hback hmap ⊢
      simp only [Prod.mk.injEq, Sum.inr.injEq] at hback
      have hk : k = (X.embed y₁).1 := Prod.ext hback.1 hback.2
      subst hk
      obtain ⟨q1, q2⟩ := hpair y₀ y₁ hp0
      obtain ⟨b1, b2⟩ := Q₀.assemble_inner C q1
      refine ⟨b1, b2.trans (q2.trans ?_)⟩
      rw [hmap]
      simp [mul_assoc]
  obtain ⟨g1, g2⟩ := hgoal
  simp only [reindex, S] at g1 g2 ⊢
  exact ⟨by simp [g1], g2⟩

end Patch

end TetrahedralGluing
