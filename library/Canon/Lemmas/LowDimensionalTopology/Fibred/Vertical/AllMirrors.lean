/-
The mirrors of vertical vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.MirrorEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors

/-!
# All mirrors of a vertical vertex

The even part of a vertical vertex has no torsion, so its odd involutions are the conjugates of
the reflections of the model.  Those along chains lie in annular ends, and their even centralisers
are powers of the fibre.  Those at full circles are mirrors, and their even centralisers are
conjugates of the toral ends of their circles, each of which is centralised by its normaliser.

## Main results

* `LowDimensionalTopology.Fibred.IsVerticalModel.hasAllMirrors`.
* `LowDimensionalTopology.Fibred.IsVerticalModel.hasMirrorPlaces`.
-/

open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems DihedralGroup

namespace LowDimensionalTopology.Fibred

namespace IsVerticalModel

variable {G : Type*} [Group G] {c : VerticalCode} {X : MarkedVertex G} {e : c.Group ≃* G}

/-- An odd involution is conjugate to a reflection of the model. -/
theorem exists_isConj_vMirror (h : IsVerticalModel c X e) {x : G} (hx : x * x = 1)
    (hodd : X.parity x ≠ 1) : ∃ p, IsConj (e (vMirror p)) x := by
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨p, hp⟩ := MirrorGroup.exists_isConj_mirror_of_isOfFinOrder h.valid.shape.torsionFree
    (isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, e.injective (by rw [pow_two, map_mul, hx, map_one])⟩)
    (fun h1 => hodd (by rw [h1, map_one, map_one]))
  exact ⟨p, e.toMonoidHom.map_isConj hp⟩

/-- **A vertical vertex has all mirrors.** -/
theorem hasAllMirrors (h : IsVerticalModel c X e) : HasAllMirrors X := by
  intro x hx hodd
  obtain ⟨⟨j, i⟩, hp⟩ := h.exists_isConj_vMirror hx hodd
  cases hf : c.full j
  · obtain ⟨m, hm, y, hy⟩ := h.pair j i hf
    refine Or.inr ⟨c.endNum j i,
      (h.mem_ends _).2 (List.mem_flatMap.2 ⟨_, VerticalCode.circle_mem j, ?_⟩),
      by rw [hm]; rfl, m (1, sr 0), by rw [hm]; exact ⟨_, rfl⟩, ?_⟩
    · have key : ∀ (o : VerticalCircle) (k : ℕ), k < circleLen o →
          (circleMirror o).isSome = false → k < (circleEnds o).length := by
        rintro (⟨a, _ | b⟩ | l) k <;> simp [circleLen, circleEnds, circleMirror]
      have hlt := key _ _ i.isLt hf
      rw [VerticalCode.endNum, List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem _
    · rw [hy, verticalAnnulusEnd_sr_zero, chainRefl_natCast]
      exact hp.symm.trans (isConj_iff.2 ⟨y, rfl⟩)
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hf
    exact Or.inl ⟨k, (h.mem_mirrors _).2 (List.mem_filterMap.2 ⟨_, VerticalCode.circle_mem j, hk⟩),
      hp.symm.trans (h.mirror j k hk i)⟩

/-- The even centraliser of a conjugate of a reflection of the model. -/
theorem commute_and_parity_iff (h : IsVerticalModel c X e) {x w : G}
    {p : Σ j, Fin (c.len j)} (hw : w * e (vMirror p) * w⁻¹ = x) (z : G) :
    (Commute z x ∧ X.parity z = 1) ↔ e.symm (w⁻¹ * z * w) ∈
      (reflectionSubgroup c.1.1 c.1.2 c.orders c.invariants c.full c.len p).map vIncl := by
  rw [← MirrorGroup.commute_and_parity_iff, ← h.parity, e.apply_symm_apply]
  have hpar : X.parity (w⁻¹ * z * w) = X.parity z := by
    rw [map_mul, map_mul, map_inv, mul_comm _ (X.parity z), inv_mul_cancel_right]
  rw [hpar]
  refine and_congr_left fun _ => ?_
  rw [commute_iff_eq, commute_iff_eq, ← e.injective.eq_iff, map_mul e, map_mul e,
    e.apply_symm_apply, ← hw]
  constructor <;> intro hc
  · calc w⁻¹ * z * w * e (vMirror p) = w⁻¹ * (z * (w * e (vMirror p) * w⁻¹)) * w := by group
      _ = _ := by rw [hc]; group
  · calc z * (w * e (vMirror p) * w⁻¹) = w * (w⁻¹ * z * w * e (vMirror p)) * w⁻¹ := by group
      _ = _ := by rw [hc]; group

/-- **The reflections of a vertical vertex centralised by surfaces have places.** -/
theorem hasMirrorPlaces (h : IsVerticalModel c X e) : HasMirrorPlaces X := by
  intro x hx hodd g hg hsurface
  obtain ⟨⟨j, i⟩, hp⟩ := h.exists_isConj_vMirror hx hodd
  obtain ⟨w, hw⟩ := isConj_iff.1 hp
  have hC := h.commute_and_parity_iff hw
  cases hf : c.full j
  · exfalso
    obtain ⟨ψ⟩ := hsurface
    simp only [reflectionSubgroup, hf, Bool.false_eq_true, if_false, MonoidHom.map_zpowers]
      at hC
    have hmem : ∀ z, z ∈ Subgroup.centralizer {x} ⊓ X.parity.ker ↔
        Commute z x ∧ X.parity z = 1 := fun z => by
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_ker]
      rfl
    refine (isEmpty_surface_equiv_of_zpowers (t := (⟨w * e (vIncl fibre) * w⁻¹,
      (hmem _).2 ((hC _).2 ⟨1, ?_⟩)⟩ : ↥(Subgroup.centralizer {x} ⊓ X.parity.ker))) ?_
      hg).false ψ
    · refine e.injective ?_
      show e (vIncl fibre ^ (1 : ℤ)) = _
      rw [zpow_one, e.apply_symm_apply]
      group
    · rintro ⟨z, hz⟩
      obtain ⟨k, hk⟩ := (hC z).1 ((hmem z).1 hz)
      refine ⟨k, Subtype.ext ?_⟩
      have hk' : e (vIncl fibre) ^ k = w⁻¹ * z * w := by
        rw [← map_zpow]
        exact (congrArg e hk).trans (e.apply_symm_apply _)
      simp only [SubgroupClass.coe_zpow, conj_zpow, hk']
      group
  · have hj : ¬ Chained c.full c.len j := fun hc => by simpa [hf] using hc.1
    obtain ⟨m, hm, a, ha⟩ := h.torus j hj
    simp only [reflectionSubgroup, hf, if_true, ← range_verticalTorusEnd] at hC
    have hrange : ∀ z, z ∈ m.range ↔
        e.symm (a⁻¹ * z * a) ∈ (verticalTorusEnd j : TorusEnd →* c.Group).range := fun z =>
      ⟨fun ⟨v, hv⟩ => ⟨v, e.injective (by rw [e.apply_symm_apply, ← hv, ha]; group)⟩,
        fun ⟨v, hv⟩ => ⟨v, by rw [ha, hv, e.apply_symm_apply]; group⟩⟩
    refine Or.inr ⟨c.endNum j 0, m, w * a⁻¹,
      (h.mem_ends _).2 (List.mem_flatMap.2 ⟨_, VerticalCode.circle_mem j, ?_⟩), hm, ?_,
      fun z => ?_, ?_⟩
    · have key : ∀ o : VerticalCircle, (circleMirror o).isSome → 0 < (circleEnds o).length := by
        rintro (⟨a, _ | b⟩ | l) <;> simp [circleEnds, circleMirror]
      rw [VerticalCode.endNum, List.getD_eq_getElem _ _ (key _ hf)]
      exact List.getElem_mem _
    · intro u v huv
      rw [ha, ha] at huv
      exact injective_verticalTorusEnd (fun p q => h.valid.shape.periph_fibre_indep hj)
        (e.injective (mul_left_cancel (mul_right_cancel huv)))
    · rw [hrange, hC,
        show a⁻¹ * ((w * a⁻¹)⁻¹ * z * (w * a⁻¹)) * a = w⁻¹ * z * w by group]
    · intro q hq z hz
      obtain ⟨v, rfl⟩ := hz
      set q' := e.symm (a⁻¹ * q * a) with hq'
      have hconj : ∀ u, q' * verticalTorusEnd j u * q'⁻¹ =
          e.symm (a⁻¹ * (q * m u * q⁻¹) * a) := fun u => e.injective (by
        rw [map_mul, map_mul, map_inv, hq', e.apply_symm_apply, e.apply_symm_apply, ha]
        group)
      obtain ⟨u, hu⟩ := (hrange _).1 (hq _ ⟨Multiplicative.ofAdd ![1, 0], rfl⟩)
      rw [← hconj] at hu
      have hb : MirrorGroup.toBase _ q' * (periph j ^ (1 : ℤ) * fibre ^ (0 : ℤ)) *
          (MirrorGroup.toBase _ q')⁻¹ ∈ peripheralSubgroup j := by
        have := congrArg (MirrorGroup.toBase _) hu
        simp only [verticalTorusEnd, MonoidHom.comp_apply, map_mul, map_inv,
          MirrorGroup.toBase_incl] at this
        rw [mem_peripheralSubgroup]
        refine ⟨u.toAdd 0, u.toAdd 1, ?_⟩
        rw [show periph j ^ (1 : ℤ) * fibre ^ (0 : ℤ) = periphHom j (Multiplicative.ofAdd ![1, 0])
          from rfl, ← this]
        rfl
      obtain ⟨-, hmem⟩ := h.valid.shape.malnormal hj hj one_ne_zero hb
      obtain ⟨b, hbeq⟩ : ∃ b, periphHom j b = MirrorGroup.toBase _ q' := by
        obtain ⟨p, k, hpk⟩ := mem_peripheralSubgroup.1 hmem
        exact ⟨Multiplicative.ofAdd ![p, k], by simp [periphHom, hpk]⟩
      obtain ⟨u', hu'⟩ := (hrange _).1 (hq _ ⟨v, rfl⟩)
      rw [← hconj] at hu'
      have hfix : u' = v := by
        have := congrArg (MirrorGroup.toBase _) hu'
        simp only [verticalTorusEnd, MonoidHom.comp_apply, map_mul, map_inv,
          MirrorGroup.toBase_incl, ← hbeq] at this
        rw [← map_mul, ← map_inv, ← map_mul, mul_comm b v, mul_inv_cancel_right] at this
        exact injective_verticalTorusEnd (full := c.full) (len := c.len)
          (fun p q => h.valid.shape.periph_fibre_indep hj) (congrArg vIncl this)
      rw [hfix, hconj] at hu'
      have := congrArg e hu'
      rw [e.apply_symm_apply] at this
      calc q * m v * q⁻¹ = a * (a⁻¹ * (q * m v * q⁻¹) * a) * a⁻¹ := by group
        _ = m v := by rw [← this, ← ha v]

end IsVerticalModel

end LowDimensionalTopology.Fibred
