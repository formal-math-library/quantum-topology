/-
Horizontal vertices against vertices of other kinds.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Standard
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds

/-!
# Horizontal vertices are of no other kind

No element of a horizontal vertex other than the identity is kept or inverted by all
conjugations and commutes with the reflections, as a large base has no such element.  So no
isomorphism that keeps the parities joins it with a vertex that has one, in particular with a
vertical vertex, whose fibre commutes with every reflection.

## Main results

* `LowDimensionalTopology.Fibred.IsHorizontalVertex.not_keepsParity_of_commute`,
  `LowDimensionalTopology.Fibred.IsHorizontalVertex.not_keepsParity_vertical`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {G G' : Type} [Group G] [Group G'] {X : MarkedVertex G} {X' : MarkedVertex G'}
  {ε : Bool} {g n : ℕ} {es ms : List ℕ} {e : G ≃* HorizontalGroup ε g n}

/-- A large base has no element other than the identity that all conjugations keep or invert. -/
theorem eq_one_of_conj_base (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ))
    {f : HorizontalBase ε g n} (hf : ∀ b, b * f * b⁻¹ = f ∨ b * f * b⁻¹ = f⁻¹) : f = 1 := by
  let j : Fin n := ⟨0, hL.bordered⟩
  -- the square of a circle commutes with it
  have h2 : f * basePeriph j ^ (2 : ℤ) * f⁻¹ = basePeriph j ^ (2 : ℤ) := by
    have key : basePeriph j ^ (2 : ℤ) * f * (basePeriph j ^ (2 : ℤ))⁻¹ = f := by
      have e2 : basePeriph j ^ (2 : ℤ) * f * (basePeriph j ^ (2 : ℤ))⁻¹ =
          MulAut.conj (basePeriph j) (MulAut.conj (basePeriph j) f) := by
        rw [MulAut.conj_apply, MulAut.conj_apply, zpow_two]
        group
      have e1 : MulAut.conj (basePeriph j) f = f ∨ MulAut.conj (basePeriph j) f = f⁻¹ :=
        hf (basePeriph j)
      rcases e1 with h | h
      · rw [e2, h, h]
      · rw [e2, h, map_inv, h, inv_inv]
    calc f * basePeriph j ^ (2 : ℤ) * f⁻¹
        = (basePeriph j ^ (2 : ℤ) * f * (basePeriph j ^ (2 : ℤ))⁻¹) * basePeriph j ^ (2 : ℤ) *
            f⁻¹ := by rw [key]
      _ = _ := by group
  obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1 (eq_and_mem_of_conj_basePeriph hL two_ne_zero h2).2
  by_contra hne
  obtain ⟨b, hb⟩ := exists_notMem_zpowers_basePeriph hL j
  have hp0 : p ≠ 0 := fun h0 => hne (by rw [← hp, h0, zpow_zero])
  obtain ⟨q, hq⟩ : ∃ q : ℤ, b * basePeriph j ^ p * b⁻¹ = basePeriph j ^ q := by
    rw [hp]
    rcases hf b with h | h <;> rw [h, ← hp]
    exacts [⟨p, rfl⟩, ⟨-p, (zpow_neg _ _).symm⟩]
  exact hb (eq_and_mem_of_conj_basePeriph hL hp0 hq).2

/-- **An element that every conjugation keeps or inverts and every reflection centralises
excludes the horizontal model.** -/
theorem IsHorizontalVertex.not_keepsParity_of_commute (h : IsHorizontalVertex X ε g n es ms e)
    {t : G'} (ht : t ≠ 1) (htp : X'.parity t = 1)
    (hinv : ∀ a, a * t * a⁻¹ = t ∨ a * t * a⁻¹ = t⁻¹)
    (hcomm : ∀ a, a * a = 1 → X'.parity a ≠ 1 → Commute t a) :
    (∀ ψ, ¬ KeepsParity X X' ψ) ∧ ∀ ψ, ¬ KeepsParity X' X ψ := by
  suffices key : ∀ ψ, ¬ KeepsParity X X' ψ from
    ⟨key, fun ψ hψ => key ψ.symm fun a => by rw [← hψ, ψ.apply_symm_apply]⟩
  intro ψ hψ
  let Φ : HorizontalGroup ε g n ≃* G' := e.symm.trans ψ
  have hpar : ∀ x, X'.parity (Φ x) = horizontalParity x := fun x => by
    show X'.parity (ψ (e.symm x)) = _
    rw [hψ, h.parity, e.apply_symm_apply]
  set x := Φ.symm t
  have hx : horizontalParity x = 1 := by rw [← hpar, Φ.apply_symm_apply, htp]
  have hc : Commute x (horizontalMirror 0) := by
    have h1 := (hcomm (Φ (horizontalMirror 0)) (by
      rw [← map_mul, horizontalMirror, ← map_mul, sr_mul_self, map_one, map_one]) (by
      rw [hpar, parity_horizontalMirror]; decide)).map Φ.symm
    simpa using h1
  obtain ⟨hl, -⟩ := (commute_horizontalMirror_iff 0 hx).1 hc
  refine ht (Φ.symm.injective ?_)
  rw [map_one]
  refine SemidirectProduct.ext hl (eq_one_of_conj_base h.large fun b => ?_)
  have hb := hinv (Φ (SemidirectProduct.inr b))
  refine hb.imp (fun hb => ?_) fun hb => ?_ <;>
    simpa [x] using congrArg (fun w => (Φ.symm w).right) hb

/-- **A horizontal vertex is not vertical.** -/
theorem IsHorizontalVertex.not_keepsParity_vertical {ε' : Bool} {g' r n' : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ} {full : Fin n' → Bool} {len : Fin n' → ℕ}
    (h : IsHorizontalVertex X ε g n es ms e) (hn : 0 < n') (hα : ∀ i, α i ≠ 0)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (e' : VerticalGroup ε' g' α β full len ≃* G')
    (hpar : ∀ x, X'.parity (e' x) = MirrorGroup.parity _ x) :
    (∀ ψ, ¬ KeepsParity X X' ψ) ∧ ∀ ψ, ¬ KeepsParity X' X ψ := by
  refine h.not_keepsParity_of_commute (t := e' (vIncl SeifertBordered.fibre)) (fun ht => ?_)
    (by rw [hpar, MirrorGroup.parity_incl]) (fun a => ?_) fun a ha hodd => ?_
  · refine one_ne_zero (vIncl_fibre_zpow_eq_one (ε := ε') (g := g') (β := β) (full := full)
      (len := len) (k := 1) hn hα ?_)
    rw [zpow_one]
    exact e'.injective (ht.trans e'.map_one.symm)
  · obtain ⟨a, rfl⟩ := e'.surjective a
    simp only [← map_inv, ← map_mul, e'.injective.eq_iff]
    exact conj_vIncl_fibre_eq a
  · obtain ⟨a, rfl⟩ := e'.surjective a
    refine Commute.map ?_ e'
    obtain ⟨p, hp⟩ := MirrorGroup.exists_isConj_mirror_of_isOfFinOrder
      (fun _ => SeifertBordered.eq_one_of_isOfFinOrder hn hα hco) (x := a)
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos,
        e'.injective (by rw [pow_two, map_mul, ha, map_one])⟩)
      (fun ha1 => hodd (by rw [ha1, map_one, map_one]))
    obtain ⟨c, hc⟩ := isConj_iff.1 hp
    have hm : Commute (vIncl SeifertBordered.fibre : VerticalGroup ε' g' α β full len)
        (vMirror p) :=
      MirrorGroup.commute_mirror _ (fibre_mem_reflectionSubgroup p)
    have hm' := hm.map (MulAut.conj c)
    simp only [MulAut.conj_apply, hc] at hm'
    rcases conj_vIncl_fibre_eq c with h1 | h1 <;> rw [h1] at hm'
    exacts [hm', inv_inv (vIncl SeifertBordered.fibre : VerticalGroup ε' g' α β full len) ▸
        hm'.inv_left]

end LowDimensionalTopology.Fibred
