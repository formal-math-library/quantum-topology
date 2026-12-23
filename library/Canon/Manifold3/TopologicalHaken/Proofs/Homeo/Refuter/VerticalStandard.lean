/-
The vertical fibred vertices are standard vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.MirrorEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Standard
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# Vertical standard vertices

A vertical vertex, marked by the parity of its reflections, by its fibre and by ends that are
tori without reflections or neighbouring pairs in chains, different ends with different marks,
is a rigid standard vertex: two of these ends share only the fibre.  The ends at mirrors are not
counted.

## Main results

* `LowDimensionalTopology.Refuter.isStandardVertex_vertical`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Splitting DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- **The even part of a vertical vertex is rigid.** -/
theorem isRigid_vertical_even (h : IsVerticalShape ε g α β full len) :
    IsRigid ↥(MirrorGroup.parity (reflectionSubgroup ε g α β full len)).ker := by
  refine isRigid_of_normal_cyclic ⟨vIncl fibre, MirrorGroup.parity_incl _ _⟩ (fun m hm => ?_)
    (fun y => ?_) ?_
  · exact vIncl_fibre_zpow_eq_one h.bordered h.ne_zero (by simpa using congrArg Subtype.val hm)
  · exact (conj_vIncl_fibre_eq (y : VerticalGroup ε g α β full len)).imp
      (fun e => Subtype.ext e) fun e => Subtype.ext e
  · obtain ⟨a, b, ha, hb, hab⟩ := h.exists_not_commute_sq
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hc => hab (congrArg Subtype.val hc)⟩

/-- **A vertical vertex is standard** with the tori and the pairs in chains as ends. -/
theorem isStandardVertex_vertical (h : IsVerticalShape ε g α β full len)
    {X : MarkedVertex (VerticalGroup ε g α β full len)} {small : Prop} (hsmall : ¬small)
    (hπ : X.parity = MirrorGroup.parity _) (hfib : X.fibre = vIncl fibre)
    (hends : ∀ e ∈ X.ends, (∃ j, len j = 0 ∧ X.mark e = .inl (verticalTorusEnd j)) ∨
      ∃ j, ∃ i : Fin (len j),
        full j = false ∧ X.mark e = .inr (verticalAnnulusEnd i.pos (i : ℕ)))
    (hmark : ∀ e ∈ X.ends, ∀ e' ∈ X.ends, X.mark e = X.mark e' → e = e') :
    IsStandardVertex X small where
  fibre_conj y := by
    rw [hfib]
    exact conj_vIncl_fibre_eq y
  torsionFree a ha hfin := by
    rw [hπ] at ha
    exact eq_one_of_isOfFinOrder_even h.bordered h.ne_zero h.coprime ha hfin
  injective e he := by
    rcases hends e he with ⟨j, hj, hm⟩ | ⟨j, i, hf, hm⟩
    · rw [hm]
      exact injective_verticalTorusEnd
        fun p q hpq => h.periph_fibre_indep (fun hc => absurd hc.2 (by omega)) hpq
    · rw [hm]
      exact injective_verticalAnnulusEnd i.pos _ h.ne_zero hf (h.periph_period ⟨hf, i.pos⟩)
  evenEnd e he := by
    rw [hπ]
    rcases hends e he with ⟨j, -, hm⟩ | ⟨j, i, -, hm⟩
    · rw [hm]
      exact parity_verticalTorusEnd j
    · rw [hm]
      exact ⟨fun t => (parity_verticalAnnulusEnd i.pos _ t 0).1,
        fun k => (parity_verticalAnnulusEnd i.pos _ 1 k).2⟩
  star _ e he e' he' x hx a ha hxa hev := by
    suffices hz : a ∈ Subgroup.zpowers (vIncl fibre : VerticalGroup ε g α β full len) by
      obtain ⟨k, hk⟩ := hz
      exact ⟨1, one_pos, k, by rw [pow_one, hfib]; exact hk.symm⟩
    rw [hπ] at hev
    rcases hends e he with ⟨j, hj, hm⟩ | ⟨j, i, hf, hm⟩ <;>
      rcases hends e' he' with ⟨j', hj', hm'⟩ | ⟨j', i', hf', hm'⟩ <;>
      rw [hm] at ha <;> rw [hm'] at hxa
    · have hc : ∀ {k : Fin n}, len k = 0 → ¬ Chained full len k := fun hk hc =>
        absurd hc.2 (by omega)
      refine mem_zpowers_of_torus_meet_torus ?_ (hc hj')
        (fun p q hpq => h.periph_fibre_indep (hc hj) hpq)
        (fun k hk b p q hp hb => h.malnormal (hc hj) hk hp hb) (fun hjj => ?_) ha hxa
      · cases hf : full j
        · rfl
        · exact absurd (h.full_len j hf) (by omega)
      · subst hjj
        have := hx (hmark e he e' he' (hm.trans hm'.symm))
        rwa [hm] at this
    · exact mem_zpowers_of_torus_meet_annulus i'.pos _ ha hxa
    · exact mem_zpowers_of_annulus_meet_torus i.pos _ ha hxa
    · refine mem_zpowers_of_annulus_meet_annulus i.pos i'.pos hf hf'
        (h.periph_period ⟨hf, i.pos⟩) (h.periph_period ⟨hf', i'.pos⟩) i.isLt i'.isLt
        (fun hjj hii => ?_) ha hxa hev
      subst hjj
      obtain rfl : i = i' := Fin.ext hii
      have := hx (hmark e he e' he' (hm.trans hm'.symm))
      rwa [hm] at this
  rigid _ := by
    rw [hπ]
    exact isRigid_vertical_even h
  small_end hs := absurd hs hsmall
  small_squares hs := absurd hs hsmall

end LowDimensionalTopology.Refuter
