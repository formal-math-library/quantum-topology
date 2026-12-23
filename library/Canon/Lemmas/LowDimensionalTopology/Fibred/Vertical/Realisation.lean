/-
Isomorphisms of vertical vertices from marked isomorphisms of their bordered groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Canon.Lemmas.LowDimensionalTopology.Mirror.Transport
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation

/-!
# Isomorphisms of vertical vertices

A marked isomorphism of the bordered groups, a matching of the kinds of the circles and a shift
along every chain give an isomorphism of the vertical groups.  Its matrix at a torus is
`!![a, 0; k, s * u]` and its signs at a pair of a chain are `s * u` and `a`, where `u` is the
character of the conjugating element at the circle.

## Main results

* `LowDimensionalTopology.Fibred.exists_verticalIso`: the isomorphism.
* `LowDimensionalTopology.Fibred.comp_verticalTorusEnd`, `LowDimensionalTopology.Fibred.comp_verticalAnnulusEnd`: what
  it does at the ends.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems
open DihedralGroup

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'}
  {σ : Fin n ≃ Fin n'} {a : Fin n → ℤˣ} {k : Fin n → ℤ}
  {y : Fin n → BorderedGroup ε' g' n' α' β'} {s : ℤˣ}

/-- A marked isomorphism keeps the subgroup of the fibre. -/
theorem IsMarked.map_zpowers_fibre_mem_iff (h : IsMarked φ σ a k y s)
    {x : BorderedGroup ε g n α β} :
    φ x ∈ Subgroup.zpowers (fibre : BorderedGroup ε' g' n' α' β') ↔
      x ∈ Subgroup.zpowers fibre := by
  simp only [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(s : ℤ) * m, φ.injective ?_⟩
    rw [map_zpow, h.map_fibre, ← zpow_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul, hm]
  · rintro ⟨m, rfl⟩
    exact ⟨(s : ℤ) * m, by rw [map_zpow, h.map_fibre, ← zpow_mul]⟩

/-- The fibre of the target, read behind a conjugating element. -/
theorem conj_map_fibre_of_eq (hh : φ fibre = fibre ^ (s : ℤ))
    (z : BorderedGroup ε' g' n' α' β') :
    z⁻¹ * φ fibre * z = fibre ^ ((s * sign z : ℤˣ) : ℤ) := by
  calc z⁻¹ * φ fibre * z = (z⁻¹ * fibre * z⁻¹⁻¹) ^ (s : ℤ) := by
        rw [hh, conj_zpow, inv_inv]
    _ = _ := by
        rw [conj_fibre_bordered, map_inv, Int.units_inv_eq_self, ← zpow_mul, Units.val_mul,
          mul_comm (s : ℤ)]

/-- An isomorphism that keeps the fibre and one circle up to twist carries the boundary subgroup
onto a conjugate of the boundary subgroup. -/
theorem conj_map_mem_iff_of_eq (hh : φ fibre = fibre ^ (s : ℤ)) {j : Fin n} {j' : Fin n'}
    {z : BorderedGroup ε' g' n' α' β'} {p : ℤˣ} {q : ℤ}
    (hj : φ (periph j) = z * (periph j' ^ (p : ℤ) * fibre ^ q) * z⁻¹)
    (x : BorderedGroup ε g n α β) :
    z⁻¹ * φ x * z ∈ peripheralSubgroup j' ↔ x ∈ peripheralSubgroup j := by
  let f : BorderedGroup ε g n α β →* BorderedGroup ε' g' n' α' β' :=
    (MulAut.conj z⁻¹).toMonoidHom.comp φ.toMonoidHom
  have hf : Function.Injective f := (MulAut.conj z⁻¹).injective.comp φ.injective
  have hfx : ∀ x, f x = z⁻¹ * φ x * z := fun x => by simp [f]
  suffices H : (peripheralSubgroup j).map f = peripheralSubgroup j' by
    rw [← hfx, ← H, Subgroup.mem_map_iff_mem hf]
  set e : ℤ := ((s * sign z : ℤˣ) : ℤ)
  have hc : f (periph j) = periph j' ^ (p : ℤ) * fibre ^ q := by
    rw [hfx, hj]
    group
  have hh : f fibre = fibre ^ e := (hfx _).trans (conj_map_fibre_of_eq hh z)
  rw [peripheralSubgroup, MonoidHom.map_closure, Set.image_pair, hc, hh]
  set c : BorderedGroup ε' g' n' α' β' := periph j'
  set t : BorderedGroup ε' g' n' α' β' := fibre
  set K := Subgroup.closure {c ^ (p : ℤ) * t ^ q, t ^ e}
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro x (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (show c ∈ ({c, t} : Set _) by simp)) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (show t ∈ ({c, t} : Set _) by simp)) _)
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (show t ∈ ({c, t} : Set _) by simp)) _
  · have ht : t ∈ K := by
      have := zpow_mem (Subgroup.subset_closure (Or.inr rfl) : t ^ e ∈ K) e
      rwa [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at this
    rintro x (rfl | rfl)
    · have h₁ : c ^ (p : ℤ) ∈ K := by
        have := mul_mem (Subgroup.subset_closure (Or.inl rfl) : c ^ (p : ℤ) * t ^ q ∈ K)
          (inv_mem (zpow_mem ht q))
        rwa [mul_inv_cancel_right] at this
      have := zpow_mem h₁ (p : ℤ)
      rwa [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at this
    · exact ht

/-- **A marked isomorphism carries boundary subgroups onto conjugates of boundary subgroups.** -/
theorem IsMarked.conj_map_mem_iff (h : IsMarked φ σ a k y s) (j : Fin n)
    (x : BorderedGroup ε g n α β) :
    (y j)⁻¹ * φ x * y j ∈ peripheralSubgroup (σ j) ↔ x ∈ peripheralSubgroup j :=
  conj_map_mem_iff_of_eq h.map_fibre (h.map_periph j) x

end LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {full : Fin n → Bool} {full' : Fin n' → Bool} {len : Fin n → ℕ}
  {len' : Fin n' → ℕ}

/-- The index of an integer is congruent to it. -/
theorem coe_chainIndex {j : Fin n} (h : 0 < len j) (i : ℤ) :
    ((chainIndex h i : ℕ) : ℤ) = i % len j :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

/-- An element is fixed by the index. -/
theorem chainIndex_natCast {j : Fin n} (h : 0 < len j) (i : Fin (len j)) :
    chainIndex h (i : ℤ) = i :=
  Fin.ext (by
    have := coe_chainIndex h (i : ℤ)
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)] at this
    exact_mod_cast this)

/-- Congruent integers have one index. -/
theorem chainIndex_eq_of_dvd {j : Fin n} (h : 0 < len j) {i i' : ℤ}
    (hd : (len j : ℤ) ∣ i' - i) : chainIndex h i = chainIndex h i' :=
  Fin.ext (by
    have e : i % (len j : ℤ) = i' % (len j : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.2
      (Int.emod_eq_zero_of_dvd (by rw [← neg_sub]; exact dvd_neg.2 hd))
    have := (coe_chainIndex h i).trans (e.trans (coe_chainIndex h i').symm)
    exact_mod_cast this)

/-- A direction and a shift as a bijection of the indices of chains of one length. -/
def chainShift {j : Fin n} {j' : Fin n'} (hl : len' j' = len j) (a : ℤˣ) (t : ℤ) :
    Fin (len j) ≃ Fin (len' j') where
  toFun i := chainIndex (hl.symm ▸ i.pos) ((a : ℤ) * i + t)
  invFun i := chainIndex (hl ▸ i.pos) ((a : ℤ) * (i - t))
  left_inv i := by
    refine (chainIndex_eq_of_dvd (i' := (i : ℤ)) _ ?_).trans (chainIndex_natCast i.pos i)
    rw [coe_chainIndex]
    have h₁ := Int.emod_add_mul_ediv ((a : ℤ) * i + t) (len' j' : ℤ)
    rw [show (len' j' : ℤ) = len j by exact_mod_cast hl] at h₁ ⊢
    have ha : (a : ℤ) * a = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    exact ⟨(a : ℤ) * (((a : ℤ) * i + t) / len j), by
      linear_combination (-(a : ℤ)) * h₁ - (i : ℤ) * ha⟩
  right_inv i := by
    refine (chainIndex_eq_of_dvd (i' := (i : ℤ)) _ ?_).trans (chainIndex_natCast i.pos i)
    rw [coe_chainIndex]
    have h₁ := Int.emod_add_mul_ediv ((a : ℤ) * ((i : ℤ) - t)) (len j : ℤ)
    rw [show (len j : ℤ) = len' j' by exact_mod_cast hl.symm] at h₁ ⊢
    have ha : (a : ℤ) * a = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    exact ⟨(a : ℤ) * ((a : ℤ) * ((i : ℤ) - t) / len' j'), by
      linear_combination (-(a : ℤ)) * h₁ - ((i : ℤ) - t) * ha⟩

/-- The image of a pair under a direction and a shift. -/
def endShift (a : ℤˣ) (t i : ℤ) : ℤ := if a = 1 then i + t else t - i - 1

/-- The circle and a chain, moved along the chain. -/
theorem chainRefl_conj_zpow {j : Fin n} (h : 0 < len j) (i q m : ℤ) :
    vIncl (periph j ^ q * fibre ^ m) * (chainRefl h i : VerticalGroup ε g α β full len) *
      (vIncl (periph j ^ q * fibre ^ m))⁻¹ = chainRefl h (i + q * len j) := by
  rw [chainRefl_add_length, map_mul, map_zpow vIncl fibre]
  calc _ = vIncl (periph j ^ q) * ((vIncl fibre) ^ m * chainRefl h i *
        ((vIncl fibre) ^ m)⁻¹) * (vIncl (periph j ^ q))⁻¹ := by group
    _ = _ := by rw [((commute_fibre_chainRefl h i).zpow_left m).eq, mul_inv_cancel_right]

variable {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'} {σ : Fin n ≃ Fin n'}
  {a : Fin n → ℤˣ} {k : Fin n → ℤ} {y : Fin n → BorderedGroup ε' g' n' α' β'} {s : ℤˣ}

/-- **Marked isomorphisms extend to the vertical groups**, with any shift along every chain. -/
theorem exists_verticalIso (hm : IsMarked φ σ a k y s) (hfull : ∀ j, full' (σ j) = full j)
    (hlen : ∀ j, len' (σ j) = len j) (t : Fin n → ℤ) :
    ∃ Ψ : VerticalGroup ε g α β full len ≃* VerticalGroup ε' g' α' β' full' len',
      (∀ x, Ψ (vIncl x) = vIncl (φ x)) ∧
      (∀ j (h : 0 < len j) (i : ℤ), Ψ (chainRefl h i) = vIncl (y j) *
        chainRefl (show 0 < len' (σ j) by rw [hlen]; exact h) ((a j : ℤ) * i + t j) *
          (vIncl (y j))⁻¹) ∧
      ∀ x, MirrorGroup.parity _ (Ψ x) = MirrorGroup.parity _ x := by
  let ρ : (Σ j, Fin (len j)) ≃ Σ j', Fin (len' j') :=
    Equiv.sigmaCongr σ fun j => chainShift (hlen j) (a j) (t j)
  let c : (Σ j, Fin (len j)) → BorderedGroup ε' g' n' α' β' := fun p =>
    y p.1 * periph (σ p.1) ^ (((a p.1 : ℤ) * (p.2 : ℕ) + t p.1) / (len' (σ p.1) : ℤ))
  have hρ : ∀ p, ρ p = ⟨σ p.1, chainShift (hlen p.1) (a p.1) (t p.1) p.2⟩ := fun p => rfl
  have key : ∀ p x, x ∈ reflectionSubgroup ε g α β full len p ↔
      (c p)⁻¹ * φ x * c p ∈ reflectionSubgroup ε' g' α' β' full' len' (ρ p) := by
    rintro ⟨j, i⟩ x
    rw [hρ]
    simp only [reflectionSubgroup, hfull]
    rcases hf : full j with _ | _
    · simp only [Bool.false_eq_true, if_false]
      rw [← hm.map_zpowers_fibre_mem_iff]
      exact ((normal_zpowers_fibre_bordered (ε := ε') (g := g') (n := n') (α := α')
        (β := β')).mem_comm_iff.trans (by rw [mul_inv_cancel_left])).symm
    · simp only [if_true]
      rw [← hm.conj_map_mem_iff j]
      set q := ((a j : ℤ) * (i : ℕ) + t j) / (len' (σ j) : ℤ)
      have hz : (periph (σ j) : BorderedGroup ε' g' n' α' β') ^ q ∈
          peripheralSubgroup (σ j) :=
        Subgroup.zpow_mem _ (periph_mem_peripheralSubgroup _) _
      rw [show (c ⟨j, i⟩)⁻¹ * φ x * c ⟨j, i⟩ =
        (periph (σ j) ^ q)⁻¹ * ((y j)⁻¹ * φ x * y j) * periph (σ j) ^ q by simp only [c, q]; group,
        Subgroup.mul_mem_cancel_right _ hz, Subgroup.mul_mem_cancel_left _ (inv_mem hz)]
  obtain ⟨Ψ, hΨi, hΨm, -⟩ := MirrorGroup.exists_mulEquiv φ ρ c key
  refine ⟨Ψ, hΨi, fun j h i => ?_, fun x => ?_⟩
  · have h' : 0 < len' (σ j) := by rw [hlen]; exact h
    set u := (chainIndex h i : Fin (len j))
    have hu : i = (u : ℤ) + i / len j * len j := by
      rw [coe_chainIndex]
      exact (Int.emod_add_ediv_mul i _).symm
    have hm' : Ψ (vMirror ⟨j, u⟩) =
        vIncl (y j) * chainRefl h' ((a j : ℤ) * (u : ℕ) + t j) * (vIncl (y j))⁻¹ := by
      rw [hΨm, hρ]
      simp only [c, map_mul, chainRefl]
      rw [show chainIndex h' ((a j : ℤ) * (u : ℕ) + t j) = chainShift (hlen j) (a j) (t j) u from
        rfl]
      group
    have hq : ∀ q : ℤ, Ψ (vIncl (periph j ^ q)) = vIncl (y j) *
        vIncl (periph (σ j) ^ ((a j : ℤ) * q) * fibre ^ (k j * q)) * (vIncl (y j))⁻¹ := fun q => by
      rw [hΨi, map_zpow, hm.map_periph, conj_zpow,
        ((commute_periph_fibre (σ j)).zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, map_mul,
        map_mul, map_inv]
    rw [chainRefl, map_mul, map_mul, map_inv, hm', hq]
    have e := chainRefl_conj_zpow (ε := ε') (g := g') (α := α') (β := β') (full := full') h'
      ((a j : ℤ) * (u : ℕ) + t j) ((a j : ℤ) * (i / len j)) (k j * (i / len j))
    rw [show (a j : ℤ) * (u : ℕ) + t j + (a j : ℤ) * (i / len j) * (len' (σ j) : ℤ) =
      (a j : ℤ) * i + t j by
        rw [hlen]
        conv_rhs => rw [hu]
        ring] at e
    rw [← e]
    group
  · have hΨ : Ψ.toMonoidHom = MirrorGroup.map φ.toMonoidHom ρ c fun p x hx => (key p x).1 hx :=
      MirrorGroup.hom_ext (MonoidHom.ext fun x => by simp [MirrorGroup.map, hΨi])
        fun p => by simp [MirrorGroup.map, hΨm]
    exact (congrArg _ (DFunLike.congr_fun hΨ x)).trans (MirrorGroup.parity_map _ _ _ _ x)

variable {Ψ : VerticalGroup ε g α β full len →* VerticalGroup ε' g' α' β' full' len'}

/-- **The matrix at a torus.** -/
theorem comp_verticalTorusEnd (hm : IsMarked φ σ a k y s)
    (hΨ : ∀ x, Ψ (vIncl x) = vIncl (φ x)) (j : Fin n) :
    Ψ.comp (verticalTorusEnd j) = (MulAut.conj (vIncl (y j))).toMonoidHom.comp
      ((verticalTorusEnd (σ j)).comp
        (torusMap !![(a j : ℤ), 0; k j, ((s * sign (y j) : ℤˣ) : ℤ)])) := by
  refine MonoidHom.ext fun v => ?_
  have hy : φ fibre = y j * fibre ^ ((s * sign (y j) : ℤˣ) : ℤ) * (y j)⁻¹ := by
    rw [← conj_map_fibre_of_eq hm.map_fibre (y j)]
    group
  simp only [MonoidHom.comp_apply, verticalTorusEnd, hΨ, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, ← map_inv, ← map_mul]
  congr 1
  show φ (periph j ^ v.toAdd 0 * fibre ^ v.toAdd 1) = _ * (periph (σ j) ^
    (torusMap _ v).toAdd 0 * fibre ^ (torusMap _ v).toAdd 1) * _
  rw [map_mul, map_zpow, map_zpow, hm.map_periph, hy, conj_zpow, conj_zpow,
    ((commute_periph_fibre (σ j)).zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  simp only [torusMap_apply, toAdd_ofAdd, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, zero_mul, add_zero]
  rw [zpow_add]
  group

/-- A homomorphism of the annular model is known on the centre and the first pair. -/
theorem annulusEnd_hom_ext_pair {G : Type*} [Group G] {f f' : AnnulusEnd →* G}
    (hc : f (Multiplicative.ofAdd 1, 1) = f' (Multiplicative.ofAdd 1, 1))
    (h₀ : f (1, sr 0) = f' (1, sr 0)) (h₁ : f (1, sr 1) = f' (1, sr 1)) : f = f' := by
  refine annulusEnd_hom_ext (fun t => ?_) fun i => ?_
  · rw [show ((t, 1) : AnnulusEnd) = (Multiplicative.ofAdd 1, 1) ^ t.toAdd by
      ext <;> simp [← ofAdd_zsmul], map_zpow, map_zpow, hc]
  · obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    rw [show ((1, sr (Int.cast i)) : AnnulusEnd) = (1, sr 0) * ((1, sr 0) * (1, sr 1)) ^ i by
      simp, map_mul, map_mul, map_zpow, map_zpow, map_mul, map_mul, h₀, h₁]

/-- The circle moves the pairs by the length of the chain. -/
theorem verticalAnnulusEnd_add_length {j : Fin n} (h : 0 < len j) (i q : ℤ) :
    (verticalAnnulusEnd h (i + q * len j) : _ →* VerticalGroup ε g α β full len) =
      (MulAut.conj (vIncl (periph j ^ q))).toMonoidHom.comp (verticalAnnulusEnd h i) := by
  refine annulusEnd_hom_ext_pair ?_ ?_ ?_ <;>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      verticalAnnulusEnd_central, verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one]
  · rw [map_zpow vIncl (periph j),
      ((((commute_periph_fibre j).map vIncl).zpow_left q).zpow_right _).eq, mul_inv_cancel_right]
  · exact chainRefl_add_length h i q
  · rw [show i + q * (len j : ℤ) + 1 = i + 1 + q * len j by ring]
    exact chainRefl_add_length h _ q

/-- **The signs at a pair.** -/
theorem comp_verticalAnnulusEnd (hm : IsMarked φ σ a k y s)
    (hΨ : ∀ x, Ψ (vIncl x) = vIncl (φ x)) {j : Fin n} (h : 0 < len j) (h' : 0 < len' (σ j))
    {t : ℤ} (hr : ∀ i : ℤ, Ψ (chainRefl h i) =
      vIncl (y j) * chainRefl h' ((a j : ℤ) * i + t) * (vIncl (y j))⁻¹) (i : ℤ) :
    Ψ.comp (verticalAnnulusEnd h i) = (MulAut.conj (vIncl (y j))).toMonoidHom.comp
      ((verticalAnnulusEnd h' (endShift (a j) t i)).comp
        (annulusMap (s * sign (y j)) (a j))) := by
  refine annulusEnd_hom_ext_pair ?_ ?_ ?_
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      verticalAnnulusEnd_central, annulusMap_apply, map_one, toAdd_zpow, toAdd_ofAdd, zpow_one,
      hΨ, smul_eq_mul, mul_one]
    rw [← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← conj_map_fibre_of_eq hm.map_fibre (y j)]
    congr 1
    group
  all_goals
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one, annulusMap_apply, one_zpow, hr]
    rcases Int.units_eq_one_or (a j) with ha | ha <;>
      simp only [ha, endShift, pairMap, MonoidHom.coe_mk, OneHom.coe_mk, if_true,
        if_neg (show (-1 : ℤˣ) ≠ 1 by decide), sub_zero, sub_self, verticalAnnulusEnd_sr_zero,
        verticalAnnulusEnd_sr_one, Units.val_one, Units.val_neg] <;>
      congr 3 <;> ring

end LowDimensionalTopology.Fibred
