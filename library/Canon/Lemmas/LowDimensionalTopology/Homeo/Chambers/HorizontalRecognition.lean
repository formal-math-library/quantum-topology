/-
A chamber whose even mirror group is a bordered group with inverted fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.HorizontalGroup
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.CyclicWord
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares

/-!
# The base of a horizontal chamber

Let the even part of the mirror group of a torsion free group be a large bordered Seifert group
with a mirror inverting the fibre.  In the free product of the cones and the circles no nontrivial
finite cyclic subgroup is normal, so the fibre generates the kernel of the retraction and there are
no cones: the group is that of the base, the subgroups of the mirrors the kernel of its character.

## Main results

* `LowDimensionalTopology.SeifertBordered.IsLarge.mem_zpowers_fibre_of_normal`.
* `LowDimensionalTopology.MirrorGroup.exists_horizontalBase`.

This file contains auxiliary lemmas only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Fibred Monoid

noncomputable section

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **A normal cyclic subgroup over the fibre is the fibre** over a large base. -/
theorem IsLarge.mem_zpowers_fibre_of_normal (hL : IsLarge ε g n α)
    {u : BorderedGroup ε g n α β} (hu : (Subgroup.zpowers u).Normal) {k : ℤ} (hk : k ≠ 0)
    (huk : u ^ k ∈ Subgroup.zpowers fibre) : u ∈ Subgroup.zpowers fibre := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, hρ, hker, -⟩ := exists_toFreeProduct ε g m α β
  rw [← hker, MonoidHom.mem_ker] at huk ⊢
  by_contra hne
  have hnt : ∃ x y : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit), x ≠ y := by
    cases ε
    · have hg := hL.crosscap rfl
      by_cases hg1 : g = 1
      · have h := hL.projective rfl hg1
        rcases r with _ | r
        · exact ⟨.inr (.inr (⟨0, hg⟩, ())), .inr (.inl ⟨0, by omega⟩), by simp⟩
        · exact ⟨.inr (.inr (⟨0, hg⟩, ())), .inl 0, by simp⟩
      · exact ⟨.inr (.inr (⟨0, hg⟩, ())), .inr (.inr (⟨1, by omega⟩, ())), by simp⟩
    · rcases Nat.eq_zero_or_pos g with hg | hg
      · have h := hL.sphere rfl hg
        rcases r with _ | _ | r
        · exact ⟨.inr (.inl ⟨0, by omega⟩), .inr (.inl ⟨1, by omega⟩), by simp⟩
        · exact ⟨.inl 0, .inr (.inl ⟨0, by omega⟩), by simp⟩
        · exact ⟨.inl 0, .inl 1, by simp⟩
      · exact ⟨.inr (.inr (⟨0, hg⟩, true)), .inr (.inr (⟨0, hg⟩, false)), by simp⟩
  obtain ⟨i₀, -, -⟩ := id hnt
  have : Nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) := ⟨i₀⟩
  have hfin : IsOfFinOrder (ρ u) := by
    rw [← orderOf_pos_iff, Nat.pos_iff_ne_zero]
    intro h
    rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, h, Nat.cast_zero, zero_dvd_iff] at huk
    exact hk huk
  obtain ⟨x, a, X, hX⟩ := CoprodI.exists_conj_of_isOfFinOrder hfin
  have ha : a ≠ 1 := fun h => hne (by rw [hX, h, map_one, mul_one, mul_inv_cancel])
  obtain ⟨X', rfl⟩ := hρ X
  -- the factor is invariant under conjugation
  have hconj : ∀ y : FactorProduct ε g m α, y ∈ (CoprodI.of
      (M := fun l => Multiplicative (ZMod (factorOrder ε g m α l))) (i := x)).range := fun y => by
    obtain ⟨Y, rfl⟩ := hρ y
    have hmem := hu.conj_mem u (Subgroup.mem_zpowers u) (X' * Y * X'⁻¹)
    obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h := congrArg ρ he
    simp only [map_mul, map_inv, map_zpow, hX] at h
    refine (FreeProduct.eq_and_mem_range_of_conj
      (G := fun l => Multiplicative (ZMod (factorOrder ε g m α l))) (b := a ^ e) ha ?_).2
    rw [map_zpow]
    refine (MulAut.conj (ρ X')).injective ?_
    simp only [MulAut.conj_apply]
    rw [← conj_zpow, h]
    group
  obtain ⟨y₁, y₂, hy⟩ := hnt
  obtain ⟨z, hz⟩ : ∃ z, z ≠ x := by
    by_contra! h
    exact hy ((h y₁).trans (h y₂).symm)
  obtain ⟨b, hb⟩ := hconj (factorUnit z)
  have h1 := congrArg (CoprodI.lift (Pi.mulSingle
    (M := fun l => Multiplicative (ZMod (factorOrder ε g m α l)) →*
      Multiplicative (ZMod (factorOrder ε g m α z))) z (MonoidHom.id _))) hb
  rw [factorUnit, CoprodI.lift_of, CoprodI.lift_of, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (Ne.symm hz), MonoidHom.one_apply, MonoidHom.id_apply] at h1
  refine factorGen_ne_one (ε := ε) (g := g) (m := m) (α := α) (x := z) ?_ h1.symm
  rcases z with i | z
  · have := hL.two_le i
    simp only [factorOrder, Sum.elim_inl]
    omega
  · simp [factorOrder]

/-- The cone generators do not lie over the fibre. -/
theorem cone_notMem_zpowers_fibre (hn : 0 < n) (hα : ∀ i, 2 ≤ α i) (i : Fin r) :
    (PresentedGroup.of (some (cone (Fin.castAdd n i))) : BorderedGroup ε g n α β) ∉
      Subgroup.zpowers fibre := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, -, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  rw [← hker, MonoidHom.mem_ker]
  intro h
  have h1 := congrArg (CoprodI.lift (Pi.mulSingle
    (M := fun l => Multiplicative (ZMod (factorOrder ε g m α l)) →*
      Multiplicative (ZMod (factorOrder ε g m α (.inl i)))) (.inl i) (MonoidHom.id _)))
    ((hρ (.inl i)).symm.trans h)
  rw [factorUnit, CoprodI.lift_of, Pi.mulSingle_eq_same, MonoidHom.id_apply] at h1
  refine factorGen_ne_one (ε := ε) (g := g) (m := m) (α := α) (x := .inl i) ?_
    (h1.trans (map_one _))
  have := hα i
  simp only [factorOrder, Sum.elim_inl]
  omega

end LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G} {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ}
  {β : Fin r → ℤ}

/-- **The base of a horizontal chamber.** -/
theorem exists_horizontalBase (hG : ∀ x : G, IsOfFinOrder x → x = 1)
    (e : ↥(parity H).ker ≃* BorderedGroup ε g n α β) (hL : IsLarge ε g n α) {j₀ : ι}
    (hinv : mirror H j₀ * (e.symm fibre : MirrorGroup H) * mirror H j₀ =
      (e.symm fibre : MirrorGroup H)⁻¹) :
    r = 0 ∧ ∃ φ : G ≃* HorizontalBase ε g n, Nonempty (ι ≃ Fin (numMirrors ε)) ∧
      (∀ i, H i = (baseChar.comp φ.toMonoidHom).ker) ∧
      (∀ j, φ (toBase H (e.symm (periph j) : MirrorGroup H)) = basePeriph j) ∧
      ∀ a : ↥(parity H).ker, toBase H a = 1 → e a ∈ Subgroup.zpowers fibre := by
  have hα : ∀ i, α i ≠ 0 := fun i => by
    have := hL.two_le i
    omega
  set t : MirrorGroup H := ((e.symm fibre : ↥(parity H).ker) : MirrorGroup H) with ht
  have hsq : ∀ x : G, x * x = 1 → x = 1 := fun x h =>
    hG x (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, h]⟩)
  have ht0 : toBase H t = 1 := eq_one_of_inverted hsq hinv
  have htev : parity H t = 1 := (e.symm fibre).2
  have hfib1 : (fibre : BorderedGroup ε g n α β) ≠ 1 := fun h =>
    one_ne_zero (fibre_zpow_eq_one (q := 1) hα hL.bordered (by rw [zpow_one, h]))
  have htne : t ≠ 1 := fun h => hfib1 (by
    rw [← e.apply_symm_apply fibre, show e.symm fibre = 1 from Subtype.ext h, map_one])
  have hK : ∀ x : ↥(parity H).ker, (x : MirrorGroup H) * t * (x : MirrorGroup H)⁻¹ = t ∨
      (x : MirrorGroup H) * t * (x : MirrorGroup H)⁻¹ = t⁻¹ := fun x => by
    have h := congrArg (fun y => ((e.symm y : ↥(parity H).ker) : MirrorGroup H))
      (conj_fibre_bordered (e x))
    simp only [map_mul, map_inv, map_zpow, e.symm_apply_apply, Subgroup.coe_mul,
      Subgroup.coe_inv, SubgroupClass.coe_zpow] at h
    rw [← ht] at h
    rcases Int.units_eq_one_or (sign (e x)) with hs | hs <;> rw [hs] at h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have hm : (mirror H j₀)⁻¹ = mirror H j₀ := inv_eq_of_mul_eq_one_right (mirror_mul_self H _)
  have hnorm : ∀ x, x * t * x⁻¹ = t ∨ x * t * x⁻¹ = t⁻¹ := fun x => by
    by_cases hx : parity H x = 1
    · exact hK ⟨x, hx⟩
    · have hx' : parity H (x * mirror H j₀) = 1 := by
        rw [map_mul, parity_mirror]
        revert hx
        generalize parity H x = p
        revert p
        decide
      have e1 : x * t * x⁻¹ = (x * mirror H j₀) * t⁻¹ * (x * mirror H j₀)⁻¹ := by
        rw [← hinv, mul_inv_rev, hm]
        simp [mul_assoc, ← mul_assoc (mirror H j₀) (mirror H j₀), mirror_mul_self]
      rw [e1, ← conj_inv]
      rcases hK ⟨_, hx'⟩ with h | h <;> rw [h] <;> simp
  obtain ⟨a, b, hab, hall⟩ := exists_two_letters ht0 htev htne
    (reflection_conj_eq_inv ht0 htev htne hnorm)
  -- the retraction of the bordered group
  let π : BorderedGroup ε g n α β →* G :=
    (toBase H).comp ((parity H).ker.subtype.comp e.symm.toMonoidHom)
  have hinclev : ∀ x : G, incl H x ∈ (parity H).ker := fun x => parity_incl H x
  have hsurj : Function.Surjective π := fun x =>
    ⟨e ⟨incl H x, hinclev x⟩, by simp [π]⟩
  let τ : ↥(parity H).ker := ⟨reflection H a * reflection H b, by
    rw [MonoidHom.mem_ker, map_mul, parity_reflection, parity_reflection]
    decide⟩
  have hkerπ : π.ker = Subgroup.zpowers (e τ) := by
    refine le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.2 ?_)
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
        (mem_zpowers_of_two_letters hall (x := (e.symm x : MirrorGroup H)) hx (e.symm x).2)
      refine ⟨k, ?_⟩
      show e τ ^ k = x
      rw [← map_zpow, show τ ^ k = e.symm x from Subtype.ext (by simp [τ, hk]), e.apply_symm_apply]
    · simp [π, τ, reflection]
  have hfibker : π fibre = 1 := ht0
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (hkerπ ▸ MonoidHom.mem_ker.2 hfibker : fibre ∈ Subgroup.zpowers (e τ))
  have hu : e τ ∈ Subgroup.zpowers fibre := hL.mem_zpowers_fibre_of_normal
    (hkerπ ▸ π.normal_ker) (k := k) (fun h0 => hfib1 (by rw [← hk, h0, zpow_zero]))
    (hk ▸ Subgroup.mem_zpowers _)
  have hkerF : ∀ x, π x = 1 → x ∈ Subgroup.zpowers fibre := fun x hx =>
    Subgroup.zpowers_le.2 hu (hkerπ ▸ MonoidHom.mem_ker.2 hx : x ∈ Subgroup.zpowers (e τ))
  obtain rfl : r = 0 := by
    by_contra hr
    let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    refine cone_notMem_zpowers_fibre hL.bordered hL.two_le i (hkerF _ (hG _ ?_))
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨α i, Nat.pos_of_ne_zero (hα i), ?_⟩
    have h := congrArg π (show PresentedGroup.mk (borderedRels ε g n α β) _ = 1 from
      PresentedGroup.one_of_mem (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    rw [map_mul, map_pow, map_zpow, map_mul, map_pow, map_zpow, map_one,
      show PresentedGroup.mk (borderedRels ε g n α β) fibreGen = fibre from rfl, hfibker,
      one_zpow, mul_one] at h
    exact h
  obtain rfl : α = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : β = Fin.elim0 := funext fun i => i.elim0
  refine ⟨rfl, ?_⟩
  let ψ : HorizontalBase ε g n →* G := π.comp baseSection
  have hψq : ∀ y, ψ (baseQuot y) = π y := eq_of_fibre_eq_one π hfibker
  have hbij : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hkerF _ hx)
      rw [← baseQuot_section x, ← hq, map_zpow, baseQuot_fibre, one_zpow]
    · obtain ⟨y, rfl⟩ := hsurj y
      exact ⟨_, hψq y⟩
  let φ : G ≃* HorizontalBase ε g n := (MulEquiv.ofBijective ψ hbij).symm
  have hφψ : ∀ y, φ (ψ y) = y := fun y => (MulEquiv.ofBijective ψ hbij).symm_apply_apply y
  have hH : ∀ i, H i = (baseChar.comp φ.toMonoidHom).ker := fun i => by
    refine Subgroup.ext fun x => ?_
    rw [← commute_incl_iff_of_two_letters hab hall x i, MonoidHom.mem_ker]
    set c := e ⟨incl H x, hinclev x⟩
    have hsign : sign c = baseChar (φ x) := by
      obtain ⟨y, rfl⟩ := hbij.2 x
      rw [hφψ, ← sign_baseSection]
      obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hkerF ((baseSection y)⁻¹ * c) (by
        rw [map_mul, map_inv]
        simp [π, c, ψ]))
      rw [show c = baseSection y * fibre ^ q by rw [hq, mul_inv_cancel_left], map_mul, map_zpow,
        sign_fibre, one_zpow, mul_one]
    calc Commute (incl H x) (reflection H a * reflection H b) ↔ Commute c (e τ) := by
          refine ⟨fun h => (show Commute (⟨incl H x, hinclev x⟩ : ↥(parity H).ker) τ from
            Subtype.ext h).map e.toMonoidHom, fun h => ?_⟩
          have := (h.map e.symm.toMonoidHom).map (parity H).ker.subtype
          simpa [c, τ] using this
      _ ↔ Commute c fibre := by
          refine ⟨fun h => hk ▸ h.zpow_right k, fun h => ?_⟩
          obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 hu
          exact hq ▸ h.zpow_right q
      _ ↔ baseChar (φ x) = 1 := by
          rw [← hsign, commute_iff_eq, ← mul_inv_eq_iff_eq_mul, conj_fibre_bordered]
          rcases Int.units_eq_one_or (sign c) with hs | hs <;> rw [hs]
          · simp
          · refine iff_of_false (fun h => ?_) (by decide)
            refine two_ne_zero (fibre_zpow_eq_one (ε := ε) (g := g) (n := n)
              (β := (Fin.elim0 : Fin 0 → ℤ)) (q := 2) hα hL.bordered ?_)
            rw [zpow_two]
            nth_rw 1 [← h]
            simp
  have hσ : Nonempty (ι ≃ Fin (numMirrors ε)) := by
    rcases card_mirrors hab hall with ⟨j, hj, hidx⟩ | ⟨j, k', hjk, hι, hHj, -⟩ <;> cases ε
    · have : Unique ι := ⟨⟨j⟩, hj⟩
      exact ⟨Equiv.ofUnique ι (Fin 1)⟩
    · rw [hH, show (baseChar.comp φ.toMonoidHom : G →* ℤˣ) = 1 from
        MonoidHom.ext fun x => baseChar_eq_one_of_orientable _, MonoidHom.ker_one,
        Subgroup.index_top] at hidx
      omega
    · rw [hH] at hHj
      have h := hHj.ge (Subgroup.mem_top (φ.symm (PresentedGroup.of
        (Sum.inr (⟨0, hL.crosscap rfl⟩, ())))))
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        φ.apply_symm_apply] at h
      exact absurd ((PresentedGroup.toGroup.of _).symm.trans h) (by simp [baseSign])
    · refine ⟨(Equiv.ofBijective ![j, k'] ⟨fun p q => ?_, fun i => ?_⟩).symm⟩
      · fin_cases p <;> fin_cases q <;> simp [hjk, Ne.symm hjk]
      · rcases hι i with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  exact ⟨φ, hσ, hH, fun j => by rw [← hφψ (basePeriph j)]; simp [ψ, π, baseSection_periph],
    fun a ha => hkerF (e a) (by simpa [π] using ha)⟩

end LowDimensionalTopology.MirrorGroup
