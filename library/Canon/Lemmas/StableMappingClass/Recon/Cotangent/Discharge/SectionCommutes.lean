/-
Sections of the forgetful maps commute with gluing.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws

/-!
# Sections and gluing

Gluing a sphere with two new points at a point of a curve commutes with gluing the curve at other
points: the section at a point of a glued curve is the section at that point of the piece carrying
it, followed by gluing with the new point on that piece.

Route: the section of a presented curve is presented by the disjoint union with the sphere, so
both sides are presented by the same surface, up to regrouping the summands.

## Main definitions

* `StableMappingClass.Recon.moduliSection`: the section at a point, on the spaces of stable curves.

## Main results

* `moduliSection_glueSepMap_left`, `moduliSection_glueSepMap_right`,
  `moduliSection_glueNonsepMap`.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g g' g₁ g₂ m n₁ n₂ : ℕ}

/-- The section at the point `i`, gluing the sphere `q` there. -/
def moduliSection (g : ℕ) {m : ℕ} (i : Fin (m + 1)) (q : StableNodalCurve.Moduli 0 3) :
    C(StableNodalCurve.Moduli g (m + 1), StableNodalCurve.Moduli g (m + 2)) :=
  (relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)).comp
    ((glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).comp
      ((relabelMap g (Equiv.swap i (Fin.last m))).prodMk (ContinuousMap.const _ q)))

section Surfaces

variable {X Y Z : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z]

variable (X Y Z) in
/-- The last two of three summands may be exchanged. -/
theorem exists_biholomorph_sumRightComm :
    ∃ f : RiemannSurface.Biholomorph ((X ⊕ Y) ⊕ Z) ((X ⊕ Z) ⊕ Y),
      ⇑f.toEquiv = Sum.elim (Sum.map Sum.inl id) (fun z => Sum.inl (Sum.inr z)) := by
  obtain ⟨a, ha⟩ := exists_biholomorph_sumAssoc X Y Z
  obtain ⟨b, hb⟩ := exists_biholomorph_sumAssoc X Z Y
  obtain ⟨s, hs⟩ := exists_biholomorph_sumSwap Y Z
  have hl : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inl : X → X ⊕ (Z ⊕ Y)) :=
    (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero
  have hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Sum.inr : Z ⊕ Y → X ⊕ (Z ⊕ Y)) :=
    (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero
  obtain ⟨c, hc⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim hl (hr.comp s.mdifferentiable_toFun))
    ((Homeomorph.refl X).sumCongr (biholHomeomorph s)).isOpenEmbedding
    ((Homeomorph.refl X).sumCongr (biholHomeomorph s)).bijective
  refine ⟨biholTrans (biholTrans a c) (biholSymm b), funext fun w => ?_⟩
  refine b.toEquiv.injective ((b.toEquiv.apply_symm_apply _).trans ?_)
  rcases w with (x | y) | z <;> simp [biholTrans, ha, hb, hc, hs]

/-- **A presentation of the section**: the sphere is glued at the point `i`, whose label moves
to it along with the new one. -/
theorem exists_presented_moduliSection {C : StableNodalCurve g (m + 1)} {S : StableNodalCurve 0 3}
    {P : Set (Sym2 X)} {Q : Set (Sym2 Y)} {a : Fin (m + 1) → X} {b : Fin 3 → Y}
    (hC : IsPresented C P a) (hS : IsPresented S Q b) (i : Fin (m + 1)) :
    ∃ D, moduliSection g i (.mk S) (.mk C) = .mk D ∧
      IsPresented D (Sym2.map Sum.inl '' P ∪ Sym2.map Sum.inr '' Q ∪
          {s(Sum.inl (a i), Sum.inr (b 2))})
        (update (Fin.snoc (fun j => Sum.inl (a j)) (Sum.inr (b 1)) : Fin (m + 2) → X ⊕ Y)
          i.castSucc (Sum.inr (b 0))) := by
  obtain ⟨C', h₁, p₁⟩ := exists_presented_relabelMap hC (Equiv.swap i (Fin.last m))
  obtain ⟨G, h₂, p₂⟩ := exists_presented_glueSepMap (g := g) (n := m + 2) (n₁ := m) (n₂ := 2)
    p₁ hS (Nat.add_zero g) rfl
  obtain ⟨D, h₃, e, he, hme⟩ :=
    exists_presented_relabelMap p₂ (Equiv.swap i.castSucc (Fin.last m).castSucc)
  refine ⟨D, ?_, e, ?_, fun j => (hme j).trans (congrArg e.toEquiv ?_)⟩
  · simp only [moduliSection, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.const_apply]
    rw [h₁, h₂, h₃]
  · rw [← he, Equiv.symm_swap, Equiv.swap_apply_right]
    rfl
  · simp only [Equiv.symm_swap, Fin.cast_eq_self]
    have hzero : (finSumFinEquiv (m := m) (n := 2)).symm (Fin.last m).castSucc =
        Sum.inr (0 : Fin 2) := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)
    induction j using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last _).ne',
        update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last,
        show (finSumFinEquiv (m := m) (n := 2)).symm (Fin.last (m + 1)) = Sum.inr 1 by
          rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
      rfl
    | cast j =>
      rcases eq_or_ne j i with rfl | hji
      · rw [Equiv.swap_apply_left, update_self, hzero]
        rfl
      · rw [update_of_ne ((Fin.castSucc_injective _).ne hji), Fin.snoc_castSucc]
        have key : ∀ (k : Fin (m + 1)) (hk : k ≠ Fin.last m),
            (finSumFinEquiv (m := m) (n := 2)).symm k.castSucc =
              Sum.inl ⟨k, Fin.val_lt_last hk⟩ := fun k hk => by
          rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)
        rw [(Fin.castSucc_injective (m + 1)).swap_apply, key _ fun hl => hji
          ((Equiv.swap i (Fin.last m)).injective (hl.trans (Equiv.swap_apply_left i _).symm))]
        exact congrArg (fun k => Sum.inl (a k)) (Equiv.swap_apply_self _ _ _)

end Surfaces

/-- **The section at a point of the first factor of a separating gluing.** -/
theorem moduliSection_glueSepMap_left (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + 1 + n₂ = m + 2) (i : Fin n₁) (q : StableNodalCurve.Moduli 0 3)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    moduliSection g (Fin.cast h' (Fin.castAdd n₂ i)) q (glueSepMap h h' (x, y)) =
      relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)))⁻¹
        (glueSepMap h h'' (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
          (moduliSection g₁ i.castSucc q x), y)) := by
  set c : Equiv.Perm (Fin (m + 2)) := Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)) with hc
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨S, rfl⟩ := exists_mk_eq q
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨L, k₂, p₂⟩ :=
    exists_presented_moduliSection p₁ (isPresented_self S) (Fin.cast h' (Fin.castAdd n₂ i))
  obtain ⟨A₁, k₃, p₃⟩ :=
    exists_presented_moduliSection (isPresented_self A) (isPresented_self S) i.castSucc
  obtain ⟨A₂, k₄, p₄⟩ := exists_presented_relabelMap p₃
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨R₁, k₅, p₅⟩ := exists_presented_glueSepMap p₄ (isPresented_self B) h h''
  obtain ⟨R, k₆, p₆⟩ := exists_presented_relabelMap p₅ c⁻¹
  rw [k₁, k₂, k₃, k₄, k₅, k₆]
  obtain ⟨f, hf⟩ := exists_biholomorph_sumRightComm A.carrier B.carrier S.carrier
  have hne : (Fin.last n₁).castSucc ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by simp; omega)
  refine (p₂.map f).mk_eq p₆ ?_ fun j => ?_
  · simp only [hf, Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd,
      Equiv.symm_swap, Equiv.swap_apply_right, update_of_ne hne, Fin.snoc_castSucc, image_union,
      image_singleton, ← image_comp, comp_def, Sym2.map_map, Sym2.map_mk, Sum.elim_inl,
      Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq]
    ac_rfl
  · simp only [Function.comp_apply, hf, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    induction j using Fin.lastCases with
    | last =>
      rw [hc, Fin.cycleIcc_of_last (Fin.le_last _), update_of_ne (Fin.castSucc_lt_last _).ne',
        Fin.snoc_last,
        show finSumFinEquiv.symm (Fin.cast h''.symm (⟨n₁, by omega⟩ : Fin (m + 2))) =
          Sum.inl (Fin.last n₁) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [
        Equiv.swap_apply_left, update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last]
    | cast j =>
      have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
        j.castSucc (Fin.castSucc_lt_last j)
      rw [← hc] at hv
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
      induction j using Fin.addCases with
      | left k =>
        have hk : finSumFinEquiv.symm (Fin.cast h''.symm
            (c (Fin.cast h' (Fin.castAdd n₂ k)).castSucc)) = Sum.inl k.castSucc := by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega
        rw [hk, Sum.elim_inl, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega))]
        rcases eq_or_ne k i with rfl | hki
        · rw [update_self, update_self]
          rfl
        · rw [update_of_ne (Fin.ne_of_val_ne (by simpa using Fin.val_ne_of_ne hki)),
            Fin.snoc_castSucc,
            update_of_ne (Fin.ne_of_val_ne (by simpa using Fin.val_ne_of_ne hki)),
            Fin.snoc_castSucc]
          simp
      | right k =>
        have hk : finSumFinEquiv.symm (Fin.cast h''.symm
            (c (Fin.cast h' (Fin.natAdd n₁ k)).castSucc)) = Sum.inr k := by
          rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega
        rw [hk, update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.snoc_castSucc]
        simp

/-- **The section at a point of the second factor of a separating gluing.** -/
theorem moduliSection_glueSepMap_right (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + (n₂ + 1) = m + 2) (i : Fin n₂) (q : StableNodalCurve.Moduli 0 3)
    (x : StableNodalCurve.Moduli g₁ (n₁ + 1)) (y : StableNodalCurve.Moduli g₂ (n₂ + 1)) :
    moduliSection g (Fin.cast h' (Fin.natAdd n₁ i)) q (glueSepMap h h' (x, y)) =
      glueSepMap h h'' (x, relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
        (moduliSection g₂ i.castSucc q y)) := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨S, rfl⟩ := exists_mk_eq q
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨L, k₂, p₂⟩ :=
    exists_presented_moduliSection p₁ (isPresented_self S) (Fin.cast h' (Fin.natAdd n₁ i))
  obtain ⟨B₁, k₃, p₃⟩ :=
    exists_presented_moduliSection (isPresented_self B) (isPresented_self S) i.castSucc
  obtain ⟨B₂, k₄, p₄⟩ := exists_presented_relabelMap p₃
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R, k₅, p₅⟩ := exists_presented_glueSepMap (isPresented_self A) p₄ h h''
  rw [k₁, k₂, k₃, k₄, k₅]
  obtain ⟨f, hf⟩ := exists_biholomorph_sumAssoc A.carrier B.carrier S.carrier
  have hne : (Fin.last n₂).castSucc ≠ i.castSucc.castSucc := Fin.ne_of_val_ne (by simp; omega)
  refine (p₂.map f).mk_eq p₅ ?_ fun j => ?_
  · simp only [hf, Fin.cast_cast, Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd,
      Equiv.symm_swap, Equiv.swap_apply_right, update_of_ne hne, Fin.snoc_castSucc, image_union,
      image_singleton, ← image_comp, comp_def, Sym2.map_map, Sym2.map_mk, Sum.elim_inr,
      Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr]
    ac_rfl
  · simp only [Function.comp_apply, hf, Equiv.symm_swap]
    induction j using Fin.lastCases with
    | last =>
      rw [update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last,
        show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.last (m + 1))) =
          Sum.inr (Fin.last n₂) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp)]
      simp only [Sum.elim_inr]
      rw [Equiv.swap_apply_left, update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last]
      rfl
    | cast j =>
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast h' j' = j := ⟨Fin.cast h'.symm j, Fin.ext rfl⟩
      induction j using Fin.addCases with
      | left k =>
        rw [update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.snoc_castSucc,
          show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.cast h' (Fin.castAdd n₂ k)).castSucc) =
            Sum.inl k by rw [Equiv.symm_apply_eq]; ext; simp]
        simp
      | right k =>
        rw [show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.cast h' (Fin.natAdd n₁ k)).castSucc) =
            Sum.inr k.castSucc by rw [Equiv.symm_apply_eq]; ext; simp, Sum.elim_inr,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega))]
        rcases eq_or_ne k i with rfl | hki
        · rw [update_self, update_self]
          rfl
        · rw [update_of_ne (Fin.ne_of_val_ne (by simpa using Fin.val_ne_of_ne hki)),
            Fin.snoc_castSucc,
            update_of_ne (Fin.ne_of_val_ne (by simpa using Fin.val_ne_of_ne hki)),
            Fin.snoc_castSucc]
          simp

/-- **The section at a point of a non-separating gluing.** -/
theorem moduliSection_glueNonsepMap (h : g' + 1 = g) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (x : StableNodalCurve.Moduli g' (m + 1 + 2)) :
    moduliSection g i q (glueNonsepMap h x) =
      glueNonsepMap (n := m + 2) h (relabelMap g'
        (Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 1 + 2)))
        (moduliSection g' (m := m + 2) i.castSucc.castSucc q x)) := by
  set τ : Equiv.Perm (Fin (m + 1 + 2 + 1)) :=
    Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 1 + 2)) with hτ
  have e₁ : τ.symm (Fin.last (m + 2)).castSucc = (Fin.last (m + 1)).castSucc.castSucc := by
    rw [Equiv.symm_apply_eq]
    refine (Fin.ext ?_).symm
    rw [hτ, cycleIcc_apply_val _ _ _ (Fin.lt_def.2 (by simp))]
    simp
  have e₂ : τ.symm (Fin.last (m + 2 + 1)) = (Fin.last (m + 2)).castSucc := by
    rw [Equiv.symm_apply_eq]
    refine (Fin.ext ?_).symm
    rw [hτ, cycleIcc_apply_val _ _ _ (Fin.lt_def.2 (by simp))]
    simp
  have e₃ : τ.symm (Fin.last (m + 1)).castSucc.castSucc = Fin.last (m + 2 + 1) := by
    rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_last (Fin.le_last _)]
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨S, rfl⟩ := exists_mk_eq q
  obtain ⟨L₁, k₁, p₁⟩ := exists_presented_glueNonsepMap (isPresented_self A) h
  obtain ⟨L, k₂, p₂⟩ := exists_presented_moduliSection p₁ (isPresented_self S) i
  obtain ⟨A₁, k₃, p₃⟩ := exists_presented_moduliSection (m := m + 2) (isPresented_self A)
    (isPresented_self S) i.castSucc.castSucc
  obtain ⟨A₂, k₄, p₄⟩ := exists_presented_relabelMap p₃ τ
  obtain ⟨R, k₅, p₅⟩ := exists_presented_glueNonsepMap (n := m + 2) p₄ h
  rw [k₁, k₂, k₃, k₄, k₅]
  refine p₂.mk_eq p₅ ?_ fun j => ?_
  · rw [e₁, e₂, update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.snoc_castSucc,
      update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.snoc_castSucc, image_union,
      image_singleton, Sym2.map_mk]
    ac_rfl
  · induction j using Fin.lastCases with
    | last =>
      rw [e₃, update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last,
        update_of_ne (Fin.castSucc_lt_last _).ne', Fin.snoc_last]
    | cast j =>
      rw [show τ.symm j.castSucc.castSucc.castSucc = j.castSucc.castSucc.castSucc by
        rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_lt (Fin.lt_def.2 (by simp; omega))]]
      rcases eq_or_ne j i with rfl | hji
      · rw [update_self, update_self]
      · rw [update_of_ne ((Fin.castSucc_injective _).ne hji), Fin.snoc_castSucc,
          update_of_ne (by simpa using hji), Fin.snoc_castSucc]

end StableMappingClass.Recon
