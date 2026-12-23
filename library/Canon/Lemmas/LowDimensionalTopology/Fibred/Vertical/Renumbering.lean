/-
Renumbered vertices modelled on vertical codes.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Moves
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Renumbering

/-!
# Renumberings of vertical models

A renumbering of a vertex modelled on a vertical code is modelled on the code with the numbers of
the ends and of the mirrors pulled back, circle by circle.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalModel.of_renumbering`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g r n n' : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ} {full' : Fin n' → Bool} {len' : Fin n' → ℕ}

/-- The same data at the same circles give the same group with the same ends. -/
theorem exists_verticalGroup_cast (hn : n' = n) (hf : full' = full ∘ Fin.cast hn)
    (hl : len' = len ∘ Fin.cast hn) :
    ∃ κ : VerticalGroup ε g α β full' len' ≃* VerticalGroup ε g α β full len,
      (∀ x, MirrorGroup.parity _ (κ x) = MirrorGroup.parity _ x) ∧
      κ (vIncl fibre) = vIncl fibre ∧
      (∀ j y, κ (verticalTorusEnd j y) = verticalTorusEnd (Fin.cast hn j) y) ∧
      ∀ (j : Fin n') (i : Fin (len' j)), ∃ i' : Fin (len (Fin.cast hn j)), (i' : ℕ) = i ∧
        κ (vMirror ⟨j, i⟩) = vMirror ⟨Fin.cast hn j, i'⟩ ∧
        ∀ y, κ (verticalAnnulusEnd i.pos (i : ℕ) y) =
          verticalAnnulusEnd i'.pos (i' : ℕ) y := by
  subst hn hf hl
  exact ⟨MulEquiv.refl _, fun x => rfl, rfl, fun j y => rfl,
    fun j i => ⟨i, rfl, rfl, fun y => rfl⟩⟩

/-- The shape passes to the same data at the same circles. -/
theorem IsVerticalShape.of_cast (hn : n' = n) (hf : full' = full ∘ Fin.cast hn)
    (hl : len' = len ∘ Fin.cast hn) (h : IsVerticalShape ε g α β full len) :
    IsVerticalShape ε g α β full' len' := by
  subst hn hf hl
  exact h

universe u

variable {G G' : Type u} [Group G] [Group G']

/-- **A renumbering of a vertical model is a vertical model.** -/
theorem IsVerticalModel.of_renumbering {c : VerticalCode} {Y : MarkedVertex G'}
    {e : c.Group ≃* G'} (h : IsVerticalModel c Y e) (hfib : Y.fibre = e (vIncl fibre))
    {X : MarkedVertex G} {ψ : G ≃* G'} {σ τ : ℕ → ℕ} (hR : X.IsRenumbering Y ψ σ τ)
    (hends : Y.ends.Nodup) (hmirrors : Y.mirrors.Nodup) :
    ∃ (c' : VerticalCode) (e' : c'.Group ≃* G),
      IsVerticalModel c' X e' ∧ X.fibre = e' (vIncl fibre) ∧
        ∀ j : Fin c'.numCircles, ¬ Chained c'.full c'.len j →
          ∃ j₀, ¬ Chained c.full c.len j₀ ∧ c'.full j = c.full j₀ ∧
            σ (c'.endNum j 0) = c.endNum j₀ 0 := by
  classical
  have hσ : ∀ k, ∃ a, k ∈ c.allEnds → a ∈ X.ends ∧ σ a = k := fun k => by
    by_cases hk : k ∈ c.allEnds
    · rw [← h.mem_ends, ← hR.ends_eq, List.mem_map] at hk
      exact hk.imp fun a ha _ => ha
    · exact ⟨0, fun h' => absurd h' hk⟩
  have hτ : ∀ k, ∃ a, k ∈ c.allMirrors → a ∈ X.mirrors ∧ τ a = k := fun k => by
    by_cases hk : k ∈ c.allMirrors
    · rw [← h.mem_mirrors, ← hR.mirrors_eq, List.mem_map] at hk
      exact hk.imp fun a ha _ => ha
    · exact ⟨0, fun h' => absurd h' hk⟩
  choose s hs using hσ
  choose t ht using hτ
  have hinj : ∀ a ∈ X.ends, ∀ b ∈ X.ends, σ a = σ b → a = b :=
    List.inj_on_of_nodup_map (hR.ends_eq ▸ hends)
  have hinjm : ∀ a ∈ X.mirrors, ∀ b ∈ X.mirrors, τ a = τ b → a = b :=
    List.inj_on_of_nodup_map (hR.mirrors_eq ▸ hmirrors)
  let rel : VerticalCircle → VerticalCircle :=
    Sum.map (Prod.map s (Option.map t)) (List.map s)
  let c' : VerticalCode := (c.1, c.2.1, c.2.2.map rel)
  have hn : c'.numCircles = c.numCircles := List.length_map _
  have hcirc : ∀ j : Fin c'.numCircles, c'.circle j = rel (c.circle (Fin.cast hn j)) := fun j => by
    rw [VerticalCode.circle, List.getD_eq_getElem _ _ j.isLt, VerticalCode.circle,
      List.getD_eq_getElem _ _ (Fin.cast hn j).isLt]
    exact List.getElem_map _
  have hrelM : ∀ x, circleMirror (rel x) = (circleMirror x).map t := by
    rintro (⟨a, _ | b⟩ | l) <;> rfl
  have hrelE : ∀ x, circleEnds (rel x) = (circleEnds x).map s := by
    rintro (⟨a, o⟩ | l) <;> rfl
  have hrelL : ∀ x, circleLen (rel x) = circleLen x := by
    rintro (⟨a, _ | b⟩ | l) <;> simp [rel, circleLen]
  have hf : c'.full = c.full ∘ Fin.cast hn := funext fun j => by
    simp [VerticalCode.full, hcirc, hrelM]
  have hl : c'.len = c.len ∘ Fin.cast hn := funext fun j => by
    simp [VerticalCode.len, hcirc, hrelL]
  have hallE : c'.allEnds = c.allEnds.map s := by
    simp only [VerticalCode.allEnds, c', List.flatMap_map, hrelE, List.map_flatMap]
  have hallM : c'.allMirrors = c.allMirrors.map t := by
    simp only [VerticalCode.allMirrors, c', List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun x _ => hrelM x
  have hnum : ∀ (j : Fin c'.numCircles) (i : ℕ),
      i < (circleEnds (c.circle (Fin.cast hn j))).length →
      c'.endNum j i = s (c.endNum (Fin.cast hn j) i) := fun j i hi => by
    rw [VerticalCode.endNum, VerticalCode.endNum, hcirc, hrelE,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
  have hvalid : c'.IsValid := by
    refine ⟨IsVerticalShape.of_cast hn hf hl h.valid.shape, fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rcases y with p | l
      · simp [rel]
      · have := h.valid.chain_ne _ hy
        simpa [rel] using this
    · rw [hallE]
      refine h.valid.nodup.map_on fun a ha b hb hab => ?_
      rw [← (hs a ha).2, hab, (hs b hb).2]
    · rw [hallM]
      refine h.valid.nodup_mirrors.map_on fun a ha b hb hab => ?_
      rw [← (ht a ha).2, hab, (ht b hb).2]
  obtain ⟨κ, hκp, hκf, hκt, hκi⟩ := exists_verticalGroup_cast (ε := c.1.1) (g := c.1.2)
    (α := c.orders) (β := c.invariants) hn hf hl
  let e₀ : c'.Group ≃* G' := κ.trans e
  refine ⟨c', e₀.trans ψ.symm, ⟨hvalid, fun x => ?_, fun k => ?_, fun k => ?_, fun j hj => ?_,
    fun j i hji => ?_, fun j k hk i => ?_⟩, ?_, fun j hj => ?_⟩
  · rw [← hR.parity_eq]
    change Y.parity (ψ (ψ.symm (e (κ x)))) = _
    rw [MulEquiv.apply_symm_apply, h.parity]
    exact hκp x
  · rw [hallE, List.mem_map]
    refine ⟨fun hk => ⟨σ k, ?_, ?_⟩, ?_⟩
    · rw [← h.mem_ends, ← hR.ends_eq]
      exact List.mem_map_of_mem hk
    · have hm : σ k ∈ c.allEnds := by
        rw [← h.mem_ends, ← hR.ends_eq]
        exact List.mem_map_of_mem hk
      exact hinj _ (hs _ hm).1 _ hk (hs _ hm).2
    · rintro ⟨a, ha, rfl⟩
      exact (hs a ha).1
  · rw [hallM, List.mem_map]
    refine ⟨fun hk => ⟨τ k, ?_, ?_⟩, ?_⟩
    · rw [← h.mem_mirrors, ← hR.mirrors_eq]
      exact List.mem_map_of_mem hk
    · have hm : τ k ∈ c.allMirrors := by
        rw [← h.mem_mirrors, ← hR.mirrors_eq]
        exact List.mem_map_of_mem hk
      exact hinjm _ (ht _ hm).1 _ hk (ht _ hm).2
    · rintro ⟨a, ha, rfl⟩
      exact (ht a ha).1
  · have hj' : ¬ Chained c.full c.len (Fin.cast hn j) := by
      simpa [Chained, hf, hl] using hj
    obtain ⟨m, hm, w, hw⟩ := h.torus _ hj'
    have hmem := VerticalCode.endNum_zero_mem h.valid hj'
    obtain ⟨hk, hσk⟩ := hs _ hmem
    have := hR.mark_eq _ hk
    rw [hσk, hm] at this
    rcases hX : X.mark (s (c.endNum (Fin.cast hn j) 0)) with m' | m' <;> rw [hX] at this
    swap
    · exact absurd this Sum.inl_ne_inr
    refine ⟨m', ?_, ψ.symm w, fun y => ψ.injective ?_⟩
    · rw [hnum j 0 (by rw [(VerticalCode.length_circleEnds h.valid _).2 hj']; exact one_pos)]
      exact hX
    · have := DFunLike.congr_fun (Sum.inl_injective this) y
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
      change ψ (m' y) = ψ (ψ.symm w * ψ.symm (e (κ (verticalTorusEnd j y))) * (ψ.symm w)⁻¹)
      rw [← this, hw, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      exact congrArg (fun z => w * e z * w⁻¹) (hκt j y).symm
  · obtain ⟨i', hi', -, hκa⟩ := hκi j i
    have hji' : c.full (Fin.cast hn j) = false := by simpa [hf] using hji
    obtain ⟨m, hm, w, hw⟩ := h.pair _ i' hji'
    have hmem := VerticalCode.endNum_pair_mem h.valid hji' i'
    obtain ⟨hk, hσk⟩ := hs _ hmem
    have := hR.mark_eq _ hk
    rw [hσk, hm] at this
    rcases hX : X.mark (s (c.endNum (Fin.cast hn j) i')) with m' | m' <;> rw [hX] at this
    · exact absurd this Sum.inr_ne_inl
    refine ⟨m', ?_, ψ.symm w, fun y => ψ.injective ?_⟩
    · rw [← hi', hnum j i' (by
        rw [(VerticalCode.length_circleEnds h.valid _).1 ⟨hji', i'.pos⟩]; exact i'.isLt)]
      exact hX
    · have := DFunLike.congr_fun (Sum.inr_injective this) y
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
      change ψ (m' y) =
        ψ (ψ.symm w * ψ.symm (e (κ (verticalAnnulusEnd i.pos (i : ℕ) y))) * (ψ.symm w)⁻¹)
      rw [← this, hw, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      exact congrArg (fun z => w * e z * w⁻¹) (hκa y).symm
  · obtain ⟨i', -, hκm, -⟩ := hκi j i
    rw [hcirc, hrelM, Option.map_eq_some_iff] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    obtain ⟨hk, hτa⟩ := ht a (VerticalCode.mirror_mem ha)
    have h1 := h.mirror _ a ha i'
    rw [← hτa, hR.mirror_eq _ hk] at h1
    have h2 := ψ.symm.toMonoidHom.map_isConj h1
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h2
    change IsConj (ψ.symm (e (κ (vMirror ⟨j, i⟩)))) _
    exact hκm ▸ h2
  · change X.fibre = ψ.symm (e (κ (vIncl fibre)))
    rw [MulEquiv.eq_symm_apply, ← hR.fibre_eq, hfib]
    exact congrArg e hκf.symm
  · have hj' : ¬ Chained c.full c.len (Fin.cast hn j) := by
      simpa [Chained, hf, hl] using hj
    refine ⟨Fin.cast hn j, hj', by simp [hf], ?_⟩
    rw [hnum j 0 (by rw [(VerticalCode.length_circleEnds h.valid _).2 hj']; exact one_pos)]
    exact (hs _ (VerticalCode.endNum_zero_mem h.valid hj')).2

end LowDimensionalTopology.Fibred
