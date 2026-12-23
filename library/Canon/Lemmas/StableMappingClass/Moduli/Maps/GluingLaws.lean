/-
The laws of gluing stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.CohomologicalFieldTheory
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps

/-!
# The modular gluing data of the moduli spaces

Relabelling and gluing satisfy the laws of modular gluing data: both sides of each law are
presented by the same surface with the same pairs and the same marked points.

## Main definitions

* `gluingData`: the moduli spaces with relabelling and gluing.
-/

open Function Set Topology Filter CategoryTheory
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' g'' g₁ n₁ g₂ n₂ g₃ n₃ g₁₂ m₁₂ g₂₃ m₂₃ g₂' : ℕ}

section Surfaces

variable {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]

variable (X Y) in
/-- The two summands of a disjoint union may be exchanged. -/
theorem exists_biholomorph_sumSwap :
    ∃ f : RiemannSurface.Biholomorph (X ⊕ Y) (Y ⊕ X), ⇑f.toEquiv = Sum.swap := by
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : Y → Y ⊕ X) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : X → Y ⊕ X) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  have hs : (Sum.swap : X ⊕ Y → Y ⊕ X) = Sum.elim Sum.inr Sum.inl := by
    funext x
    cases x <;> rfl
  exact exists_biholomorph_of_bijective (hs ▸ mdifferentiable_sumElim hr hl)
    (Homeomorph.sumComm X Y).isOpenEmbedding (Equiv.sumComm X Y).bijective

variable (X Y Z) in
/-- Disjoint unions may be regrouped. -/
theorem exists_biholomorph_sumAssoc :
    ∃ f : RiemannSurface.Biholomorph ((X ⊕ Y) ⊕ Z) (X ⊕ (Y ⊕ Z)),
      ⇑f.toEquiv = Equiv.sumAssoc X Y Z := by
  have hl₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : X → X ⊕ (Y ⊕ Z)) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : Y ⊕ Z → X ⊕ (Y ⊕ Z)) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  have hl₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : Y → Y ⊕ Z) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : Z → Y ⊕ Z) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  have hs : ⇑(Equiv.sumAssoc X Y Z) =
      Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr) := by
    funext x
    rcases x with (x | x) | x <;> rfl
  exact exists_biholomorph_of_bijective
    (hs ▸ mdifferentiable_sumElim (mdifferentiable_sumElim hl₁ (hr₁.comp hl₂)) (hr₁.comp hr₂))
    (Homeomorph.sumAssoc X Y Z).isOpenEmbedding (Equiv.sumAssoc X Y Z).bijective

end Surfaces

/-- A block permutation sends a label of the first block by the first permutation. -/
theorem permCongr_symm_castAdd (σ : Equiv.Perm (Fin n₁)) (τ : Equiv.Perm (Fin n₂))
    (i : Fin n₁) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)).symm (Fin.castAdd n₂ i) =
      Fin.castAdd n₂ (σ.symm i) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- A block permutation sends a label of the second block by the second permutation. -/
theorem permCongr_symm_natAdd (σ : Equiv.Perm (Fin n₁)) (τ : Equiv.Perm (Fin n₂))
    (i : Fin n₂) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)).symm (Fin.natAdd n₁ i) =
      Fin.natAdd n₁ (τ.symm i) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- The cycle of an interval below its top. -/
theorem cycleIcc_apply_val {m : ℕ} (i j k : Fin m) (h : k < j) :
    ((Fin.cycleIcc i j k : Fin m) : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  have : NeZero m := ⟨by have := k.isLt; omega⟩
  split_ifs with hk
  · rw [Fin.cycleIcc_of_lt (Fin.lt_def.2 hk)]
  · rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.2 (by omega)) h]
    exact Fin.val_add_one_of_lt' (by have := Fin.lt_def.1 h; have := j.isLt; omega)

/-- A label of a block sum lies in the first block below its size. -/
theorem finSumFinEquiv_symm_of_lt {j : Fin (n₁ + n₂)} (h : (j : ℕ) < n₁) :
    finSumFinEquiv.symm j = Sum.inl ⟨j, h⟩ := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- A label of a block sum lies in the second block from the size of the first on. -/
theorem finSumFinEquiv_symm_of_le {j : Fin (n₁ + n₂)} (h : n₁ ≤ (j : ℕ)) :
    finSumFinEquiv.symm j = Sum.inr ⟨j - n₁, by have := j.isLt; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  ext
  simp
  omega

/-- A permutation fixes a label that both of two exchanges leave alone. -/
theorem symm_swap_mul_swap_apply {m : ℕ} {a b c d x : Fin m} (ha : x ≠ a) (hb : x ≠ b)
    (hc : x ≠ c) (hd : x ≠ d) : (Equiv.swap a b * Equiv.swap c d).symm x = x := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc hd,
    Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Relabelling by the identity. -/
theorem relabelMap_one (x : StableNodalCurve.Moduli g n) : relabelMap g 1 x = x := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨D, h, hD⟩ := exists_presented_relabelMap (isPresented_self C) 1
  exact h.trans (hD.mk_eq (isPresented_self C) rfl fun _ => rfl)

/-- Relabelling is a left action. -/
theorem relabelMap_mul (σ τ : Equiv.Perm (Fin n)) (x : StableNodalCurve.Moduli g n) :
    relabelMap g (σ * τ) x = relabelMap g σ (relabelMap g τ x) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨D, h, hD⟩ := exists_presented_relabelMap (isPresented_self C) (σ * τ)
  obtain ⟨E, h₁, hE⟩ := exists_presented_relabelMap (isPresented_self C) τ
  obtain ⟨F, h₂, hF⟩ := exists_presented_relabelMap hE σ
  rw [h, h₁, h₂]
  exact hD.mk_eq hF rfl fun _ => rfl

/-- Separating gluing is equivariant. -/
theorem relabelMap_glueSepMap (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂)) (x : StableNodalCurve.Moduli g₁ (n₁ + 1))
    (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    glueSepMap h h' (relabelMap g₁ (finSumFinEquiv.permCongr (σ₁.sumCongr 1)) x,
        relabelMap g₂ (finSumFinEquiv.permCongr (σ₂.sumCongr 1)) y) =
      relabelMap g ((finSumFinEquiv.trans (finCongr h')).permCongr (σ₁.sumCongr σ₂))
        (glueSepMap h h' (x, y)) := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨A', hA', pA'⟩ := exists_presented_relabelMap (isPresented_self A)
    (finSumFinEquiv.permCongr (σ₁.sumCongr (1 : Equiv.Perm (Fin 1))))
  obtain ⟨B', hB', pB'⟩ := exists_presented_relabelMap (isPresented_self B)
    (finSumFinEquiv.permCongr (σ₂.sumCongr (1 : Equiv.Perm (Fin 1))))
  obtain ⟨L, hL, pL⟩ := exists_presented_glueSepMap pA' pB' h h'
  obtain ⟨S, hS, pS⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨R, hR, pR⟩ := exists_presented_relabelMap pS
    ((finSumFinEquiv.trans (finCongr h')).permCongr (σ₁.sumCongr σ₂))
  rw [hA', hB', hL, hS, hR]
  subst h'
  refine pL.mk_eq pR ?_ fun j => ?_
  · rw [show Fin.last n₁ = Fin.natAdd n₁ (0 : Fin 1) from rfl,
      show Fin.last n₂ = Fin.natAdd n₂ (0 : Fin 1) from rfl, permCongr_symm_natAdd,
      permCongr_symm_natAdd]
    rfl
  · refine j.addCases (fun a => ?_) fun b => ?_
    · have h₁ := permCongr_symm_castAdd σ₁ σ₂ a
      simp only [finCongr_refl, Equiv.trans_refl, Fin.cast_eq_self, h₁,
        finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      exact congrArg (fun i => Sum.inl (A.mark i))
        (permCongr_symm_castAdd σ₁ (1 : Equiv.Perm (Fin 1)) a)
    · have h₁ := permCongr_symm_natAdd σ₁ σ₂ b
      simp only [finCongr_refl, Equiv.trans_refl, Fin.cast_eq_self, h₁,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      exact congrArg (fun i => Sum.inr (B.mark i))
        (permCongr_symm_castAdd σ₂ (1 : Equiv.Perm (Fin 1)) b)

/-- Non-separating gluing is equivariant. -/
theorem relabelMap_glueNonsepMap (h : g' + 1 = g) (σ : Equiv.Perm (Fin n))
    (x : StableNodalCurve.Moduli g' (n + 2)) :
    glueNonsepMap h
        (relabelMap g' (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2)))) x) =
      relabelMap g σ (glueNonsepMap h x) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', h₁, p₁⟩ := exists_presented_relabelMap (isPresented_self C)
    (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))))
  obtain ⟨L, h₂, p₂⟩ := exists_presented_glueNonsepMap p₁ h
  obtain ⟨S, h₃, p₃⟩ := exists_presented_glueNonsepMap (isPresented_self C) h
  obtain ⟨R, h₄, p₄⟩ := exists_presented_relabelMap p₃ σ
  rw [h₁, h₂, h₃, h₄]
  refine p₂.mk_eq p₄ ?_ fun j => ?_
  · rw [show (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) from rfl,
      show Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) from rfl, permCongr_symm_natAdd,
      permCongr_symm_natAdd]
    rfl
  · exact congrArg C.mark (permCongr_symm_castAdd σ (1 : Equiv.Perm (Fin 2)) j)

/-- The two ends of a non-separating node may be exchanged. -/
theorem glueNonsepMap_swap (h : g' + 1 = g) (x : StableNodalCurve.Moduli g' (n + 2)) :
    glueNonsepMap h (relabelMap g' (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) x) =
      glueNonsepMap h x := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', h₁, p₁⟩ := exists_presented_relabelMap (isPresented_self C)
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
  obtain ⟨L, h₂, p₂⟩ := exists_presented_glueNonsepMap p₁ h
  obtain ⟨R, h₃, p₃⟩ := exists_presented_glueNonsepMap (isPresented_self C) h
  rw [h₁, h₂, h₃]
  refine p₂.mk_eq p₃ ?_ fun j => ?_
  · simp [Sym2.eq_swap]
  · rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]

/-- The factors of a separating gluing may be exchanged. -/
theorem glueSepMap_comm (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hc : g₂ + g₁ = g)
    (hc' : n₂ + n₁ = n) (x : StableNodalCurve.Moduli g₁ (n₁ + 1))
    (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    glueSepMap h h' (x, y) =
      relabelMap g ((finSumFinEquiv.trans (finCongr hc')).symm.trans
        ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr h'))))
        (glueSepMap hc hc' (y, x)) := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨L, hL, pL⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨S, hS, pS⟩ := exists_presented_glueSepMap (isPresented_self B) (isPresented_self A) hc hc'
  obtain ⟨R, hR, pR⟩ := exists_presented_relabelMap pS
    ((finSumFinEquiv.trans (finCongr hc')).symm.trans
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr h'))))
  rw [hL, hS, hR]
  obtain ⟨f, hf⟩ := exists_biholomorph_sumSwap B.carrier A.carrier
  subst h'
  refine pL.mk_eq (pR.map f) ?_ fun j => ?_
  · rw [image_union, image_union, image_singleton, union_comm (Sym2.map f.toEquiv '' _)]
    simp only [hf, ← image_comp, comp_def, Sym2.map_map, Sym2.map_mk, Sum.swap_inl, Sum.swap_inr]
    rw [Sym2.eq_swap]
  · refine j.addCases (fun a => ?_) fun b => ?_ <;> simp [hf]

/-- Two non-separating gluings commute. -/
theorem glueNonsepMap_glueNonsepMap (h₁ : g'' + 1 = g') (h₂ : g' + 1 = g)
    (x : StableNodalCurve.Moduli g'' (n + 2 + 2)) :
    glueNonsepMap h₂ (glueNonsepMap h₁ (relabelMap g''
        (Equiv.swap ⟨n, by omega⟩ ⟨n + 2, by omega⟩ *
          Equiv.swap ⟨n + 1, by omega⟩ ⟨n + 3, by omega⟩) x)) =
      glueNonsepMap h₂ (glueNonsepMap h₁ x) := by
  set τ : Equiv.Perm (Fin (n + 2 + 2)) := Equiv.swap ⟨n, by omega⟩ ⟨n + 2, by omega⟩ *
    Equiv.swap ⟨n + 1, by omega⟩ ⟨n + 3, by omega⟩ with hτ
  have e₁ : τ.symm (Fin.last (n + 2)).castSucc = (Fin.last n).castSucc.castSucc.castSucc := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  have e₂ : τ.symm (Fin.last (n + 2 + 1)) = (Fin.last (n + 1)).castSucc.castSucc := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  have e₃ : τ.symm (Fin.last n).castSucc.castSucc.castSucc = (Fin.last (n + 2)).castSucc := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  have e₄ : τ.symm (Fin.last (n + 1)).castSucc.castSucc = Fin.last (n + 2 + 1) := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self C) τ
  obtain ⟨L₁, k₂, p₂⟩ := exists_presented_glueNonsepMap p₁ h₁
  obtain ⟨L, k₃, p₃⟩ := exists_presented_glueNonsepMap p₂ h₂
  obtain ⟨R₁, k₄, p₄⟩ := exists_presented_glueNonsepMap (isPresented_self C) h₁
  obtain ⟨R, k₅, p₅⟩ := exists_presented_glueNonsepMap p₄ h₂
  rw [k₁, k₂, k₃, k₄, k₅]
  refine p₃.mk_eq p₅ ?_ fun j => congrArg C.mark (symm_swap_mul_swap_apply ?_ ?_ ?_ ?_)
  · rw [e₁, e₂, e₃, e₄, union_right_comm]
  all_goals exact Fin.ne_of_val_ne (by simp; omega)

/-- A separating and a non-separating gluing commute. -/
theorem glueSepMap_glueNonsepMap (h : g₁ + g₂ = g₁₂) (h' : n₁ + (n₂ + 2) = n + 2)
    (hg : g₁₂ + 1 = g) (hg₂ : g₂ + 1 = g₂') (hg' : g₁ + g₂' = g) (hn : n₁ + n₂ = n)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 2 + 1)) :
    glueNonsepMap hg (glueSepMap h h' (x, y)) =
      glueSepMap hg' hn (x, glueNonsepMap (n := n₂ + 1) hg₂ (relabelMap g₂
        (Equiv.swap ⟨n₂, by omega⟩ ⟨n₂ + 1, by omega⟩ *
          Equiv.swap ⟨n₂ + 1, by omega⟩ ⟨n₂ + 2, by omega⟩) y)) := by
  set τ : Equiv.Perm (Fin (n₂ + 1 + 2)) := Equiv.swap ⟨n₂, by omega⟩ ⟨n₂ + 1, by omega⟩ *
    Equiv.swap ⟨n₂ + 1, by omega⟩ ⟨n₂ + 2, by omega⟩ with hτ
  have e₁ : τ.symm (Fin.last (n₂ + 1)).castSucc = ⟨n₂, by omega⟩ := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  have e₂ : τ.symm (Fin.last (n₂ + 1 + 1)) = ⟨n₂ + 1, by omega⟩ := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  have e₃ : τ.symm (Fin.last n₂).castSucc.castSucc = Fin.last (n₂ + 2) := by
    simp [hτ, Equiv.symm_apply_eq, Equiv.swap_apply_def, Fin.ext_iff]
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨L, k₂, p₂⟩ := exists_presented_glueNonsepMap p₁ hg
  obtain ⟨B', k₃, p₃⟩ := exists_presented_relabelMap (isPresented_self B) τ
  obtain ⟨R₁, k₄, p₄⟩ := exists_presented_glueNonsepMap (n := n₂ + 1) p₃ hg₂
  obtain ⟨R, k₅, p₅⟩ := exists_presented_glueSepMap (isPresented_self A) p₄ hg' hn
  rw [k₁, k₂, k₃, k₄, k₅]
  subst hn
  have f₁ : finSumFinEquiv.symm (Fin.cast h'.symm (Fin.last (n₁ + n₂)).castSucc) =
      Sum.inr (⟨n₂, by omega⟩ : Fin (n₂ + 2)) := by
    rw [Equiv.symm_apply_eq]; ext; simp
  have f₂ : finSumFinEquiv.symm (Fin.cast h'.symm (Fin.last (n₁ + n₂ + 1))) =
      Sum.inr (⟨n₂ + 1, by omega⟩ : Fin (n₂ + 2)) := by
    rw [Equiv.symm_apply_eq]; ext; simp; omega
  refine p₂.mk_eq p₅ ?_ fun j => ?_
  · simp only [f₁, f₂, e₁, e₂, e₃, Sum.elim_inr, image_union, image_singleton, Sym2.map_mk,
      Fin.castSucc_mk]
    ac_rfl
  · refine j.addCases (fun a => ?_) fun b => ?_
    · have q : finSumFinEquiv.symm (Fin.cast h'.symm (Fin.castAdd n₂ a).castSucc.castSucc) =
          Sum.inl a := by
        rw [Equiv.symm_apply_eq]; ext; simp
      rw [q]
      simp
    · have q : finSumFinEquiv.symm (Fin.cast h'.symm (Fin.natAdd n₁ b).castSucc.castSucc) =
          Sum.inr b.castSucc.castSucc := by
        rw [Equiv.symm_apply_eq]; ext; simp
      rw [q]
      simp only [Sum.elim_inr, Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd]
      refine congrArg (fun i => Sum.inr (B.mark i)) (symm_swap_mul_swap_apply ?_ ?_ ?_ ?_).symm
      all_goals exact Fin.ne_of_val_ne (by simp; omega)

/-- A separating and a non-separating gluing of the same two components commute. -/
theorem glueSepMap_glueNonsepMap_cross (h : g₁ + g₂ = g₁₂)
    (h' : n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 2) (hg : g₁₂ + 1 = g)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1 + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1 + 1)) :
    glueNonsepMap (n := n₁ + n₂) hg
        (relabelMap g₁₂ (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩)⁻¹
          (glueSepMap h h' (x, y))) =
      glueNonsepMap (n := n₁ + n₂) hg
        (relabelMap g₁₂ (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩)⁻¹
          (glueSepMap h h' (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))) x,
            relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) y))) := by
  set c : Equiv.Perm (Fin (n₁ + n₂ + 2)) :=
    Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩ with hc
  have c₁ : finSumFinEquiv.symm (Fin.cast h'.symm (c (Fin.last (n₁ + n₂)).castSucc)) =
      Sum.inl (Fin.last n₁) := by
    rw [hc, show (Fin.last (n₁ + n₂)).castSucc = (⟨n₁ + n₂, by omega⟩ : Fin (n₁ + n₂ + 2))
      from rfl, Fin.cycleIcc_of_last (Fin.le_def.2 (by simp)), Equiv.symm_apply_eq]
    ext; simp
  have c₂ : finSumFinEquiv.symm (Fin.cast h'.symm (c (Fin.last (n₁ + n₂ + 1)))) =
      Sum.inr (Fin.last n₂) := by
    rw [hc, Fin.cycleIcc_of_gt (Fin.lt_def.2 (by simp)), Equiv.symm_apply_eq]
    ext; simp
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨L₂, k₂, p₂⟩ := exists_presented_relabelMap p₁ c⁻¹
  obtain ⟨L, k₃, p₃⟩ := exists_presented_glueNonsepMap p₂ hg
  obtain ⟨A', k₄, p₄⟩ := exists_presented_relabelMap (isPresented_self A)
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨B', k₅, p₅⟩ := exists_presented_relabelMap (isPresented_self B)
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R₁, k₆, p₆⟩ := exists_presented_glueSepMap p₄ p₅ h h'
  obtain ⟨R₂, k₇, p₇⟩ := exists_presented_relabelMap p₆ c⁻¹
  obtain ⟨R, k₈, p₈⟩ := exists_presented_glueNonsepMap p₇ hg
  rw [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈]
  refine p₃.mk_eq p₈ ?_ fun j => ?_
  · simp only [Equiv.Perm.inv_def, Equiv.symm_symm, c₁, c₂, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [union_right_comm]
  · have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (n₁ + n₂ + 2)) ⟨n₁ + n₂, by omega⟩
      j.castSucc.castSucc (Fin.lt_def.2 (by simp))
    rw [← hc] at hv
    simp only [Fin.val_castSucc] at hv
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    by_cases hj : (j : ℕ) < n₁
    · rw [if_pos hj] at hv
      rw [finSumFinEquiv_symm_of_lt (show (Fin.cast h'.symm (c j.castSucc.castSucc) : ℕ) < n₁ + 1
        by simp [hv]; omega)]
      simp only [Sum.elim_inl]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [hv]; omega))
        (Fin.ne_of_val_ne (by simp [hv]; omega))]
    · rw [if_neg hj] at hv
      rw [finSumFinEquiv_symm_of_le (show n₁ + 1 ≤ (Fin.cast h'.symm (c j.castSucc.castSucc) : ℕ)
        by simp [hv]; omega)]
      simp only [Sum.elim_inr]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [hv]; omega))
        (Fin.ne_of_val_ne (by simp [hv]; omega))]

/-- Two separating gluings commute. -/
theorem glueSepMap_assoc (hA : g₁ + g₂ = g₁₂) (hA' : n₁ + (n₂ + 1) = m₁₂ + 1)
    (hB : g₁₂ + g₃ = g) (hB' : m₁₂ + n₃ = n) (hC : g₂ + g₃ = g₂₃)
    (hC' : n₂ + 1 + n₃ = m₂₃ + 1) (hD : g₁ + g₂₃ = g) (hD' : n₁ + m₂₃ = n)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1 + 1))
    (z : StableNodalCurve.Moduli g₃ (n₃ + 1)) :
    glueSepMap hB hB' (glueSepMap hA hA' (x, y), z) =
      glueSepMap hD hD' (x, relabelMap g₂₃ (Fin.cycleIcc ⟨n₂, by omega⟩ (Fin.last m₂₃))⁻¹
        (glueSepMap hC hC'
          (relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) y, z))) := by
  set c : Equiv.Perm (Fin (m₂₃ + 1)) := Fin.cycleIcc ⟨n₂, by omega⟩ (Fin.last m₂₃) with hc
  have c₁ : finSumFinEquiv.symm (Fin.cast hC'.symm (c (Fin.last m₂₃))) =
      Sum.inl (Fin.last n₂) := by
    rw [hc, Fin.cycleIcc_of_last (Fin.le_last _), Equiv.symm_apply_eq]
    ext; simp
  have a₁ : finSumFinEquiv.symm (Fin.cast hA'.symm (Fin.last m₁₂)) =
      Sum.inr (Fin.last n₂) := by
    rw [Equiv.symm_apply_eq]; ext; simp
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨E, rfl⟩ := exists_mk_eq z
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B)
    hA hA'
  obtain ⟨L, k₂, p₂⟩ := exists_presented_glueSepMap p₁ (isPresented_self E) hB hB'
  obtain ⟨B', k₃, p₃⟩ := exists_presented_relabelMap (isPresented_self B)
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R₁, k₄, p₄⟩ := exists_presented_glueSepMap p₃ (isPresented_self E) hC hC'
  obtain ⟨R₂, k₅, p₅⟩ := exists_presented_relabelMap p₄ c⁻¹
  obtain ⟨R, k₆, p₆⟩ := exists_presented_glueSepMap (isPresented_self A) p₅ hD hD'
  rw [k₁, k₂, k₃, k₄, k₅, k₆]
  obtain ⟨f, hf⟩ := exists_biholomorph_sumAssoc A.carrier B.carrier E.carrier
  refine (p₂.map f).mk_eq p₆ ?_ fun j => ?_
  · simp only [hf, a₁, c₁, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right, image_union, image_singleton, ← image_comp,
      comp_def, Sym2.map_map, Sym2.map_mk, Sum.elim_inl, Sum.elim_inr, Equiv.sumAssoc_apply_inl_inl,
      Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr]
    ac_rfl
  · subst hB'
    refine j.addCases (fun i => ?_) fun e => ?_
    · simp only [Function.comp_apply, hf, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd,
        Sum.elim_inl]
      by_cases hi : (i : ℕ) < n₁
      · rw [finSumFinEquiv_symm_of_lt (show (Fin.cast hA'.symm i.castSucc : ℕ) < n₁ by simpa),
          finSumFinEquiv_symm_of_lt (show (Fin.cast hD'.symm (Fin.castAdd n₃ i) : ℕ) < n₁ by
            simpa)]
        rfl
      · rw [finSumFinEquiv_symm_of_le (show n₁ ≤ (Fin.cast hA'.symm i.castSucc : ℕ) by simp; omega),
          finSumFinEquiv_symm_of_le (show n₁ ≤ (Fin.cast hD'.symm (Fin.castAdd n₃ i) : ℕ) by
            simp; omega)]
        simp only [Sum.elim_inr, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
        have hv := cycleIcc_apply_val (⟨n₂, by omega⟩ : Fin (m₂₃ + 1)) (Fin.last m₂₃)
          (⟨i - n₁, by have := i.isLt; omega⟩ : Fin m₂₃).castSucc (Fin.castSucc_lt_last _)
        rw [← hc] at hv
        simp only [Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd] at hv ⊢
        simp only [Fin.castSucc_mk] at hv
        rw [if_pos (by have := i.isLt; omega)] at hv
        rw [finSumFinEquiv_symm_of_lt (show _ < n₂ + 1 by
          simp only [Fin.val_cast, Fin.castSucc_mk]; rw [hv]; have := i.isLt; omega)]
        simp only [Sum.elim_inl, Equiv.sumAssoc_apply_inl_inr]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [hv]; have := i.isLt; omega))
          (Fin.ne_of_val_ne (by simp [hv]; have := i.isLt; omega))]
        exact congrArg (fun q => Sum.inr (Sum.inl (B.mark q))) (Fin.ext (by simp [hv]))
    · simp only [Function.comp_apply, hf, Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr]
      rw [finSumFinEquiv_symm_of_le (show n₁ ≤ (Fin.cast hD'.symm (Fin.natAdd m₁₂ e) : ℕ) by
        simp; omega)]
      simp only [Sum.elim_inr, Equiv.Perm.inv_def, Equiv.symm_symm, Fin.val_cast, Fin.val_natAdd]
      have hv := cycleIcc_apply_val (⟨n₂, by omega⟩ : Fin (m₂₃ + 1)) (Fin.last m₂₃)
        (⟨m₁₂ + e - n₁, by have := e.isLt; omega⟩ : Fin m₂₃).castSucc (Fin.castSucc_lt_last _)
      rw [← hc] at hv
      simp only [Fin.val_castSucc] at hv
      simp only [Fin.castSucc_mk] at hv
      rw [if_neg (by omega)] at hv
      rw [finSumFinEquiv_symm_of_le (show n₂ + 1 ≤ _ by
        simp only [Fin.val_cast, Fin.castSucc_mk]; rw [hv]; omega)]
      simp only [Sum.elim_inr, Equiv.sumAssoc_apply_inr]
      exact congrArg (fun q => Sum.inr (Sum.inr (E.mark q)))
        (Fin.ext (by simp [hv]; omega))

/-- **The moduli spaces with relabelling and gluing.** -/
def gluingData : ModularGluingData.{1} where
  space g n := TopCat.of (StableNodalCurve.Moduli g n)
  relabel {g _} σ := TopCat.ofHom (relabelMap g σ)
  glueSep h h' := TopCat.ofHom (glueSepMap h h')
  glueNonsep h := TopCat.ofHom (glueNonsepMap h)
  relabel_one g n := by
    ext x
    exact relabelMap_one x
  relabel_mul g n σ τ := by
    ext x
    exact relabelMap_mul σ τ x
  relabel_glueSep h h' σ₁ σ₂ := by
    ext ⟨x, y⟩
    exact relabelMap_glueSepMap h h' σ₁ σ₂ x y
  relabel_glueNonsep h σ := by
    ext x
    exact relabelMap_glueNonsepMap h σ x
  glueNonsep_swap h := by
    ext x
    exact glueNonsepMap_swap h x
  glueSep_comm h h' hc hc' := by
    ext ⟨x, y⟩
    exact glueSepMap_comm h h' hc hc' x y
  glueNonsep_glueNonsep h₁ h₂ := by
    ext x
    exact glueNonsepMap_glueNonsepMap h₁ h₂ x
  glueSep_glueNonsep h h' hg hg₂ hg' hn := by
    ext ⟨x, y⟩
    exact glueSepMap_glueNonsepMap h h' hg hg₂ hg' hn x y
  glueSep_glueNonsep_cross h h' hg := by
    ext ⟨x, y⟩
    exact glueSepMap_glueNonsepMap_cross h h' hg x y
  glueSep_assoc hA hA' hB hB' hC hC' hD hD' := by
    ext ⟨⟨x, y⟩, z⟩
    exact glueSepMap_assoc hA hA' hB hB' hC hC' hD hD' x y z

end StableMappingClass.Moduli
