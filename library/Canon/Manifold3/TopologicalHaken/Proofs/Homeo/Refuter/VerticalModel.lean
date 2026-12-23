/-
Marked vertices modelled on vertical codes are standard vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalStandard

/-!
# Vertices modelled on vertical codes

The conditions on a standard vertex pass from a model to any vertex with its parity, its fibre or
the inverse of that, and ends marked by conjugates of the model's.  So a vertex modelled on a
vertical code is standard with its glued ends, as long as no end at a mirror is glued.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardVertex.of_model`.
* `LowDimensionalTopology.Refuter.isStandardVertex_verticalModel`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Splitting DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {G H : Type} [Group G] [Group H]

/-- A conjugate marking of an end: its group, its injectivity and its parities. -/
theorem exists_conj_of_isConjMark {m : MarkedEnd G} {μ : MarkedEnd H} {e : H ≃* G}
    {P : G →* Multiplicative (ZMod 2)} {Q : H →* Multiplicative (ZMod 2)}
    (hP : ∀ y, P (e y) = Q y)
    (h : (∃ a a', m = .inl a ∧ μ = .inl a' ∧ IsConjMark a a' e) ∨
      ∃ a a', m = .inr a ∧ μ = .inr a' ∧ IsConjMark a a' e) :
    (∃ x, ∀ z, z ∈ m.range ↔ e.symm (x⁻¹ * z * x) ∈ μ.range) ∧
      (μ.Injective → m.Injective) ∧ (IsEvenEnd Q μ → IsEvenEnd P m) := by
  have key : ∀ {A : Type} [Group A] {a : A →* G} {a' : A →* H}, IsConjMark a a' e →
      (∃ x, ∀ z, z ∈ a.range ↔ e.symm (x⁻¹ * z * x) ∈ a'.range) ∧
        (Function.Injective a' → Function.Injective a) ∧ ∀ y, P (a y) = Q (a' y) := by
    rintro A _ a a' ⟨x, hx⟩
    refine ⟨⟨x, fun z => ⟨fun ⟨y, hy⟩ => ⟨y, ?_⟩, fun ⟨y, hy⟩ => ⟨y, ?_⟩⟩⟩,
      fun hinj y y' hyy => hinj (e.injective ?_), fun y => ?_⟩
    · rw [← hy, hx, show x⁻¹ * (x * e (a' y) * x⁻¹) * x = e (a' y) by group, e.symm_apply_apply]
    · rw [hx, hy, e.apply_symm_apply]
      group
    · rw [hx, hx] at hyy
      exact mul_left_cancel (mul_right_cancel hyy)
    · rw [hx, map_mul, map_mul, map_inv, hP]
      exact mul_inv_cancel_comm _ _
  rcases h with ⟨a, a', rfl, rfl, hc⟩ | ⟨a, a', rfl, rfl, hc⟩ <;>
    obtain ⟨hr, hi, hp⟩ := key hc
  · exact ⟨hr, hi, fun hev y => (hp y).trans (hev y)⟩
  · exact ⟨hr, hi, fun hev => ⟨fun t => (hp _).trans (hev.1 t), fun i => (hp _).trans (hev.2 i)⟩⟩

/-- **A rigid standard vertex passes to a vertex modelled on it.** -/
theorem IsStandardVertex.of_model {Y : MarkedVertex H} {X : MarkedVertex G} {small : Prop}
    (h : IsStandardVertex Y small) (hsmall : ¬small) (e : H ≃* G)
    (hP : ∀ y, X.parity (e y) = Y.parity y)
    (hfib : X.fibre = e Y.fibre ∨ X.fibre = (e Y.fibre)⁻¹)
    (hends : ∀ k ∈ X.ends, k ∈ Y.ends ∧
      ((∃ a a', X.mark k = .inl a ∧ Y.mark k = .inl a' ∧ IsConjMark a a' e) ∨
        ∃ a a', X.mark k = .inr a ∧ Y.mark k = .inr a' ∧ IsConjMark a a' e)) :
    IsStandardVertex X small where
  fibre_conj g := by
    obtain ⟨y, rfl⟩ := e.surjective g
    rcases hfib with hF | hF <;> rcases h.fibre_conj y with hy | hy <;>
      simp only [hF, ← map_mul, ← map_inv, ← conj_inv, hy, inv_inv, true_or, or_true]
  torsionFree a ha hfin := by
    obtain ⟨y, rfl⟩ := e.surjective a
    rw [h.torsionFree y (by rw [← hP, ha])
      (by simpa using e.symm.toMonoidHom.isOfFinOrder hfin), map_one]
  injective k hk :=
    (exists_conj_of_isConjMark hP (hends k hk).2).2.1 (h.injective k (hends k hk).1)
  evenEnd k hk :=
    (exists_conj_of_isConjMark hP (hends k hk).2).2.2 (h.evenEnd k (hends k hk).1)
  star _ := by
    choose x hx using fun k hk => (exists_conj_of_isConjMark hP (hends k hk).2).1
    intro k hk k' hk' g hg a ha hga hev
    set y := e.symm ((x k hk)⁻¹ * g * x k' hk') with hy
    have hα := (hx k hk a).1 ha
    have hα' := (hx k' hk' _).1 hga
    have hy₁ : k = k' → y ∉ (Y.mark k).range := fun he hyr => by
      subst he
      exact hg rfl ((hx k hk g).2 hyr)
    have hy₂ : y⁻¹ * e.symm ((x k hk)⁻¹ * a * x k hk) * y ∈ (Y.mark k').range := by
      convert hα' using 1
      simp only [hy, ← map_mul, ← map_inv]
      congr 1
      group
    have hy₃ : Y.parity (e.symm ((x k hk)⁻¹ * a * x k hk)) = 1 := by
      rw [← hP, e.apply_symm_apply, map_mul, map_mul, map_inv, hev, mul_one, inv_mul_cancel]
    obtain ⟨n, hn, j, hj⟩ :=
      h.star hsmall k (hends k hk).1 k' (hends k' hk').1 y hy₁ _ hα hy₂ hy₃
    have hsign : ∃ i : ℤ, x k hk * e Y.fibre * (x k hk)⁻¹ = X.fibre ^ i := by
      obtain ⟨z, hz⟩ := e.surjective (x k hk)
      rw [← hz, ← map_inv, ← map_mul, ← map_mul]
      rcases h.fibre_conj z with hy' | hy' <;> rw [hy'] <;> rcases hfib with hF | hF
      exacts [⟨1, by rw [hF, zpow_one]⟩, ⟨-1, by rw [hF]; group⟩,
        ⟨-1, by rw [hF, map_inv]; group⟩, ⟨1, by rw [hF, map_inv, zpow_one]⟩]
    obtain ⟨i, hi⟩ := hsign
    refine ⟨n, hn, i * j, ?_⟩
    have h1 := congrArg e hj
    rw [map_pow, e.apply_symm_apply, map_zpow] at h1
    rw [zpow_mul, ← hi, conj_zpow, ← h1, ← conj_pow]
    simp [mul_assoc]
  rigid _ := by
    have hker : Y.parity.ker.map e.toMonoidHom = X.parity.ker := by
      ext g
      obtain ⟨y, rfl⟩ := e.surjective g
      simp [MonoidHom.mem_ker, hP]
    exact (h.rigid hsmall).congr ((Y.parity.ker.equivMapOfInjective _ e.injective).trans
      (MulEquiv.subgroupCongr hker))
  small_end hs := absurd hs hsmall
  small_squares hs := absurd hs hsmall

/-- Tori at different circles without chains are different. -/
theorem circle_eq_of_verticalTorusEnd_eq {c : VerticalCode} (hc : c.IsValid)
    {j j' : Fin c.numCircles} (hj : c.len j = 0) (hj' : c.len j' = 0)
    (h : (verticalTorusEnd j : TorusEnd →* c.Group) = verticalTorusEnd j') : j = j' := by
  have hn : ∀ {k}, c.len k = 0 → ¬ Chained c.full c.len k := fun hk hC =>
    absurd hC.2 (by omega)
  have hmem : (periph j : BorderedGroup c.1.1 c.1.2 c.numCircles c.orders c.invariants) ∈
      peripheralSubgroup j' := by
    have h1 : vIncl (periph j) ∈ (verticalTorusEnd j : TorusEnd →* c.Group).range := by
      rw [range_verticalTorusEnd]
      exact ⟨_, periph_mem_peripheralSubgroup j, rfl⟩
    rw [h, range_verticalTorusEnd] at h1
    obtain ⟨b, hb, hbb⟩ := h1
    rwa [MirrorGroup.injective_incl _ hbb] at hb
  exact (hc.shape.malnormal (hn hj) (hn hj') one_ne_zero (b := 1) (q := 0) (by simpa)).1

/-- Pairs at different positions are different. -/
theorem position_eq_of_verticalAnnulusEnd_eq {c : VerticalCode} {j j' : Fin c.numCircles}
    {i : Fin (c.len j)} {i' : Fin (c.len j')}
    (h : (verticalAnnulusEnd i.pos (i : ℕ) : AnnulusEnd →* c.Group) =
      verticalAnnulusEnd i'.pos (i' : ℕ)) : (⟨j, i⟩ : Σ j, Fin (c.len j)) = ⟨j', i'⟩ := by
  have h1 := DFunLike.congr_fun h ((1, sr 0) : AnnulusEnd)
  rw [verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_zero, chainRefl_eq_reflection,
    chainRefl_eq_reflection] at h1
  have hw : ∀ s, MirrorGroup.word (MirrorGroup.reflection
      (reflectionSubgroup c.1.1 c.1.2 c.orders c.invariants c.full c.len) s) = [s] := fun s => by
    conv_lhs => rw [← mul_one (MirrorGroup.reflection _ s), MirrorGroup.word_reflection_mul,
      ← map_one (MirrorGroup.incl _), MirrorGroup.word_incl]
    rfl
  have h2 := congrArg MirrorGroup.word h1
  rw [hw, hw, List.cons.injEq] at h2
  simpa [chainIndex_natCast] using congrArg Sigma.fst h2.1

/-- **A vertex modelled on a vertical code is standard** with its glued ends, none at a mirror. -/
theorem isStandardVertex_verticalModel {c : VerticalCode} {X : MarkedVertex G} {e : c.Group ≃* G}
    {small : Prop} (h : IsVerticalModel c X e) (hsmall : ¬small)
    (hfib : X.fibre = e (vIncl fibre) ∨ X.fibre = (e (vIncl fibre))⁻¹) {glued : List ℕ}
    (hglued : ∀ j, (circleMirror (c.circle j)).isSome → c.endNum j 0 ∉ glued) :
    IsStandardVertex { X with ends := X.ends.filter fun k => decide (k ∈ glued) } small := by
  classical
  have hcases : ∀ k ∈ X.ends.filter (fun k => decide (k ∈ glued)),
      (∃ j : Fin c.numCircles, c.len j = 0 ∧ k = c.endNum j 0) ∨
        ∃ j, ∃ i : Fin (c.len j), c.full j = false ∧ k = c.endNum j i := by
    intro k hk
    rw [List.mem_filter, decide_eq_true_eq, h.mem_ends] at hk
    obtain ⟨x, hx, hkx⟩ := List.mem_flatMap.1 hk.1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hcirc : c.circle j = c.2.2[j] := List.getD_eq_getElem _ _ hj
    rcases hcase : c.2.2[j] with ⟨a, o⟩ | l <;> rw [hcase] at hkx hcirc
    · simp only [circleEnds, Sum.elim_inl, List.mem_singleton] at hkx
      have hnum : k = c.endNum j 0 := by simp [VerticalCode.endNum, hcirc, circleEnds, hkx]
      cases o with
      | none => exact Or.inl ⟨⟨j, hj⟩, by simp [VerticalCode.len, hcirc, circleLen], hnum⟩
      | some b => exact absurd (hnum ▸ hk.2) (hglued j (by simp [hcirc, circleMirror]))
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hkx
      simp only [circleEnds, Sum.elim_inr, id_eq] at hi
      refine Or.inr ⟨⟨j, hj⟩, ⟨i, by simpa [VerticalCode.len, hcirc, circleLen] using hi⟩,
        by simp [VerticalCode.full, hcirc, circleMirror], ?_⟩
      simp [VerticalCode.endNum, hcirc, circleEnds, List.getElem?_eq_getElem hi]
  let μ : ℕ → MarkedEnd c.Group := fun k =>
    if hk : ∃ j : Fin c.numCircles, c.len j = 0 ∧ k = c.endNum j 0 then
      .inl (verticalTorusEnd hk.choose)
    else if hk : ∃ j, ∃ i : Fin (c.len j), c.full j = false ∧ k = c.endNum j i then
      .inr (verticalAnnulusEnd hk.choose_spec.choose.pos (hk.choose_spec.choose : ℕ))
    else .inl 1
  have hμ : ∀ k ∈ X.ends.filter (fun k => decide (k ∈ glued)),
      (∃ j, c.len j = 0 ∧ k = c.endNum j 0 ∧ μ k = .inl (verticalTorusEnd j)) ∨
        ∃ j, ∃ i : Fin (c.len j), c.full j = false ∧ k = c.endNum j i ∧
          μ k = .inr (verticalAnnulusEnd i.pos (i : ℕ)) := fun k hk => by
    by_cases h1 : ∃ j : Fin c.numCircles, c.len j = 0 ∧ k = c.endNum j 0
    · exact Or.inl ⟨_, h1.choose_spec.1, h1.choose_spec.2, dif_pos h1⟩
    · have h2 := (hcases k hk).resolve_left h1
      exact Or.inr ⟨_, _, h2.choose_spec.choose_spec.1, h2.choose_spec.choose_spec.2,
        (dif_neg h1).trans (dif_pos h2)⟩
  refine IsStandardVertex.of_model (Y := ⟨MirrorGroup.parity _, μ,
    X.ends.filter fun k => decide (k ∈ glued), fun _ => 1, [], vIncl fibre⟩)
    (isStandardVertex_vertical h.valid.shape hsmall rfl rfl (fun k hk => ?_) ?_) hsmall e
    h.parity hfib fun k hk => ⟨hk, ?_⟩
  · rcases hμ k hk with ⟨j, hj, -, hm⟩ | ⟨j, i, hf, -, hm⟩
    exacts [Or.inl ⟨j, hj, hm⟩, Or.inr ⟨j, i, hf, hm⟩]
  · intro k hk k' hk' he
    rcases hμ k hk with ⟨j, hj, rfl, hm⟩ | ⟨j, i, hf, rfl, hm⟩ <;>
      rcases hμ k' hk' with ⟨j', hj', rfl, hm'⟩ | ⟨j', i', hf', rfl, hm'⟩ <;>
      change μ _ = μ _ at he <;> rw [hm, hm'] at he
    · rw [circle_eq_of_verticalTorusEnd_eq h.valid hj hj' (Sum.inl.inj he)]
    · exact (Sum.inl_ne_inr he).elim
    · exact (Sum.inr_ne_inl he).elim
    · exact congrArg (fun p : Σ j, Fin (c.len j) => c.endNum p.1 p.2)
        (position_eq_of_verticalAnnulusEnd_eq (Sum.inr.inj he))
  · rcases hμ k hk with ⟨j, hj, rfl, hm⟩ | ⟨j, i, hf, rfl, hm⟩
    · obtain ⟨m, hX, hc⟩ := h.torus j fun hC => absurd hC.2 (by omega)
      exact Or.inl ⟨m, _, hX, hm, hc⟩
    · obtain ⟨m, hX, hc⟩ := h.pair j i hf
      exact Or.inr ⟨m, _, hX, hm, hc⟩

end LowDimensionalTopology.Refuter
