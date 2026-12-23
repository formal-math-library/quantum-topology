/-
The members of the isomorphisms of small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallFamilies
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallRigid
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers
import Canon.Lemmas.GroupTheory.TreeSpelling.SurfaceGroup

/-!
# Members at small vertices

A Klein vertex is marked by its end and has no mirror.  A Moebius vertex is marked by its end and
the class of its reflections.  Their lists of members are the four signs and the four signs with
the mirror.  Two vertices whose ends have different models have the empty list.

## Main definitions

* `LowDimensionalTopology.Fibred.signMembers`.

## Main results

* `LowDimensionalTopology.Fibred.IsKleinVertex.isMemberList`,
  `LowDimensionalTopology.Fibred.IsMoebiusVertex.isMemberList`.
* `LowDimensionalTopology.Fibred.isMemberList_nil_of_kind`.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing DihedralGroup Multiplicative

namespace LowDimensionalTopology.Fibred

universe u

variable {G G' : Type u} [Group G] [Group G'] {X : MarkedVertex G} {X' : MarkedVertex G'}

/-- The members of signs at one end, with the images of the mirrors. -/
def signMembers (e e' : ℕ) (m : List (ℕ × ℕ)) : List Member :=
  (signFamilies e e').map fun F => (F, m)

/-- The members of signs are primitive recursive. -/
theorem primrec_signMembers :
    Primrec fun p : (ℕ × ℕ) × List (ℕ × ℕ) => signMembers p.1.1 p.1.2 p.2 :=
  Primrec.list_map (primrec_signFamilies.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst)) (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

/-- The values of a family of signs. -/
theorem agrees_of_mem_signFamilies {e e' : ℕ} {F : Family} (hF : F ∈ signFamilies e e') :
    ∃ s d : ℤˣ, ∀ x σ M, Agrees F x σ M ↔ σ e = e' ∧ M e = signMatrix s d := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hF
  simp only [signData, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨p, hp, rfl⟩ := hl
  simp only [agrees_constFamily_iff, List.forall_mem_singleton]
  rcases hp with rfl | rfl | rfl | rfl
  exacts [⟨1, 1, by simp [signMatrix, const]⟩, ⟨1, -1, by simp [signMatrix, const]⟩,
    ⟨-1, 1, by simp [signMatrix, const]⟩, ⟨-1, -1, by simp [signMatrix, const]⟩]

/-- A matrix of signs is the value of one of the families. -/
theorem exists_mem_signFamilies (e e' : ℕ) (s d : ℤˣ) {σ : ℕ → ℕ}
    {M : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hσ : σ e = e') (hM : M e = signMatrix s d) :
    ∃ F ∈ signFamilies e e', Agrees F [] σ M := by
  refine ⟨constFamily [((e, e'), (((s : ℤ), 0), (0, (d : ℤ))))], List.mem_map_of_mem ?_,
    agrees_constFamily_iff.2 (by simp [hσ, hM, signMatrix, const])⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> simp [signData]

/-- A commutative group is not that of a closed surface of genus two or more. -/
theorem isEmpty_equiv_surface_of_commute {H : Type u} [Group H] (h : ∀ a b : H, Commute a b)
    {g : ℕ} (hg : 2 ≤ g) :
    IsEmpty (H ≃* PresentedGroup {Port.SurfaceWord.orientableWord g}) :=
  ⟨fun ψ => by
    obtain ⟨a, b, hab⟩ := TreeSpelling.exists_not_commute_orientableWord hg
    refine hab ?_
    obtain ⟨a', rfl⟩ := ψ.surjective (a : PresentedGroup {Port.SurfaceWord.orientableWord g})
    obtain ⟨b', rfl⟩ := ψ.surjective (b : PresentedGroup {Port.SurfaceWord.orientableWord g})
    exact (h a' b').map ψ⟩

/-- **The members of signs form a member list** when signs are exactly what is realised at the
end and every isomorphism carries the mirrors as listed. -/
theorem isMemberList_signMembers {e e' : ℕ} {m : List (ℕ × ℕ)} (he : X.ends = [e])
    (he' : X'.ends = [e'])
    (hreal : ∀ s d : ℤˣ, ∃ ψ : G ≃* G', KeepsParity X X' ψ ∧
      (X.mark e).ActsBy ψ.toMonoidHom (X'.mark e') (signMatrix s d))
    (hsign : ∀ (ψ : G ≃* G') M, (X.mark e).ActsBy ψ.toMonoidHom (X'.mark e') M →
      ∃ s d, M = signMatrix s d)
    (hmir : ∀ (ψ : G ≃* G') M, (X.mark e).ActsBy ψ.toMonoidHom (X'.mark e') M →
      ∀ j ∈ X.mirrors, ∃ j' ∈ X'.mirrors, (j, j') ∈ m ∧ IsConj (ψ (X.mirror j)) (X'.mirror j'))
    (hfun : ∀ j j₁ j₂, (j, j₁) ∈ m → (j, j₂) ∈ m → j₁ = j₂)
    (hsmall : ∀ j ∈ X.mirrors,
      ∀ a b : ↥(Subgroup.centralizer {X.mirror j} ⊓ X.parity.ker), Commute a b) :
    IsMemberList X X' (signMembers e e' m) fun _ _ => True := by
  have hD : Describes _ [e] (signFamilies e e') :=
    describes_signFamilies e e' (P := fun M => ∃ s d, M = signMatrix s d) fun M => Iff.rfl
  have hk : ∀ k ∈ signMembers e e' m, k.1 ∈ signFamilies e e' ∧ k.2 = m := fun k hk => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hk
    exact ⟨hF, rfl⟩
  refine ⟨fun k h => hD.bounded _ (hk k h).1, fun k h => hD.nodup _ (hk k h).1,
    fun k h i => he ▸ hD.mem_ends _ (hk k h).1 i, ?_, ?_, ?_,
    fun k h j j₁ j₂ h₁ h₂ => hfun j j₁ j₂ ((hk k h).2 ▸ h₁) ((hk k h).2 ▸ h₂),
    fun i k _ => Or.inr fun j hj g hg => isEmpty_equiv_surface_of_commute (hsmall j hj) hg⟩
  · intro ψ σ M _ hact
    obtain ⟨hσ, hA⟩ := hact e (by simp [he])
    rw [he', List.mem_singleton] at hσ
    rw [hσ] at hA
    obtain ⟨s, d, hM⟩ := hsign ψ _ hA
    obtain ⟨F, hF, hx⟩ := exists_mem_signFamilies e e' s d hσ hM
    obtain ⟨i, hi⟩ := List.getElem?_of_mem
      (List.mem_map_of_mem (f := fun F => ((F, m) : Member)) hF)
    exact ⟨i, _, hi, trivial, ⟨⟨[], hx⟩, hact, hmir ψ _ hA⟩⟩
  · intro i k h x σ M hx
    obtain ⟨hF, hm⟩ := hk k (List.mem_of_getElem? h)
    obtain ⟨s, d, hiff⟩ := agrees_of_mem_signFamilies hF
    obtain ⟨hσ, hM⟩ := (hiff x σ M).1 hx
    obtain ⟨ψ, hψ, hA⟩ := hreal s d
    refine ⟨ψ, hψ, trivial, ⟨⟨x, hx⟩, fun i hi => ?_, hm ▸ hmir ψ _ hA⟩⟩
    rw [he, List.mem_singleton] at hi
    subst hi
    rw [hσ, hM, he']
    exact ⟨List.mem_singleton_self _, hA⟩
  · intro k h x x' σ σ' M M' hx hx' i hi
    rw [he, List.mem_singleton] at hi
    subst hi
    obtain ⟨s, d, hiff⟩ := agrees_of_mem_signFamilies (hk k h).1
    obtain ⟨h1, h2⟩ := (hiff x σ M).1 hx
    obtain ⟨h3, h4⟩ := (hiff x' σ' M').1 hx'
    exact ⟨h1.trans h3.symm, by rw [h2, h4], fun _ => h2.trans h4.symm⟩

namespace IsKleinVertex

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {a t : G} {a' t' : G'}

/-- **The members of two Klein vertices.** -/
theorem isMemberList (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) (h' : IsKleinVertex ι'.range a' t') (ha' : ι' firstVec = a')
    (ht' : ι' secondVec = t' * t') {e e' : ℕ} (he : X.ends = [e]) (he' : X'.ends = [e'])
    (hm : X.mark e = .inl ι) (hm' : X'.mark e' = .inl ι') (hmir : X.mirrors = [])
    (hp : ∀ g, X.parity g = 1) (hp' : ∀ g, X'.parity g = 1) :
    IsMemberList X X' (signMembers e e' []) fun _ _ => True := by
  refine isMemberList_signMembers he he' (fun s d => ?_) (fun ψ M hA => ?_) (by simp [hmir])
    (by simp) (by simp [hmir])
  · obtain ⟨ψ, hψ⟩ := (h.exists_actsBy_iff ha ht h' ha' ht' _).2 ⟨s, d, rfl⟩
    refine ⟨ψ, fun g => by rw [hp, hp'], ?_⟩
    rw [hm, hm']
    exact ⟨by simp [signMatrix, Matrix.det_fin_two_of, s.isUnit, d.isUnit,
      -Units.isUnit_units_mul], hψ⟩
  · rw [hm, hm'] at hA
    exact (h.exists_actsBy_iff ha ht h' ha' ht' M).1 ⟨ψ, hA.2⟩

end IsKleinVertex

namespace IsMoebiusVertex

variable {ι : AnnulusEnd →* G} {ι' : AnnulusEnd →* G'} {g : G} {g' : G'}

/-- The reflections of a Moebius vertex are conjugate. -/
theorem isConj_reflection (h : IsMoebiusVertex ι g) (d : ℤˣ) :
    IsConj (ι (1, sr 0)) (ι (1, pairMap d (sr 0))) := by
  rcases Int.units_eq_one_or d with rfl | rfl
  · rw [show pairMap 1 (sr 0) = sr 0 by simp [pairMap]]
  · refine isConj_iff.2 ⟨g, ?_⟩
    rw [h.conj]
    simp [annulusMap_apply, pairMap]

/-- The even part of the centraliser of a reflection is the centre of the end. -/
theorem centralizer_inf_ker (h : IsMoebiusVertex ι g) {p : G →* Multiplicative (ZMod 2)}
    (hc : p (ι (ofAdd 1, 1)) = 1) (hr : p (ι (1, sr 0)) ≠ 1) :
    Subgroup.centralizer {ι (1, sr 0)} ⊓ p.ker = Subgroup.zpowers (ι (ofAdd 1, 1)) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨hxc, hxp⟩ := Subgroup.mem_inf.1 hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hxc
    rw [MonoidHom.mem_ker] at hxp
    have hcen : ∀ t : Multiplicative ℤ, ι (t, 1) = ι (ofAdd 1, 1) ^ t.toAdd := fun t => by
      rw [← map_zpow]
      congr 1
      ext <;> simp [← ofAdd_zsmul]
    by_cases hxE : x ∈ ι.range
    · obtain ⟨⟨t, i | i⟩, rfl⟩ := hxE
      · rw [← map_mul, ← map_mul] at hxc
        have e := congrArg Prod.snd (h.injective hxc)
        simp only [Prod.mk_mul_mk, r_mul_sr, sr_mul_r, DihedralGroup.sr.injEq] at e
        have hi : i = 0 := by simp only [ZMod] at *; omega
        refine ⟨t.toAdd, ?_⟩
        rw [hi, r_zero]
        exact (hcen t).symm
      · rw [← map_mul, ← map_mul] at hxc
        have e := congrArg Prod.snd (h.injective hxc)
        simp only [Prod.mk_mul_mk, sr_mul_sr, DihedralGroup.r.injEq] at e
        have hi : i = 0 := by simp only [ZMod] at *; omega
        rw [hi, show ((t, sr 0) : AnnulusEnd) = (t, 1) * (1, sr 0) by simp, map_mul, map_mul,
          hcen, map_zpow, hc, one_zpow, one_mul] at hxp
        exact absurd hxp hr
    · obtain ⟨⟨t, y⟩, hy⟩ := mul_inv_mem_of_index_two h.index_eq h.not_mem hxE
      have e : ι (1, sr 0) = ι ((t, y) * annulusMap 1 (-1) (1, sr 0) * (t, y)⁻¹) := by
        rw [map_mul, map_mul, map_inv, hy, ← h.conj]
        calc ι (1, sr 0) = x * ι (1, sr 0) * x⁻¹ := by rw [hxc, mul_inv_cancel_right]
          _ = _ := by group
      have e' := congrArg Prod.snd (h.injective e)
      rcases y with i | i <;>
        simp [annulusMap_apply, pairMap] at e' <;>
        simp only [ZMod] at * <;> omega
  · refine Subgroup.zpowers_le.2 (Subgroup.mem_inf.2 ⟨?_, hc⟩)
    rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul]
    simp

/-- **The members of two Moebius vertices.** -/
theorem isMemberList (h : IsMoebiusVertex ι g) (h' : IsMoebiusVertex ι' g') {e e' j j' : ℕ}
    (he : X.ends = [e]) (he' : X'.ends = [e']) (hm : X.mark e = .inr ι)
    (hm' : X'.mark e' = .inr ι') (hj : X.mirrors = [j]) (hj' : j' ∈ X'.mirrors)
    (hr : X.mirror j = ι (1, sr 0)) (hr' : X'.mirror j' = ι' (1, sr 0))
    (hodd : ∀ i, X.parity (ι (1, sr i)) ≠ 1) (hodd' : ∀ i, X'.parity (ι' (1, sr i)) ≠ 1)
    (hg : X.parity g = X'.parity g') :
    IsMemberList X X' (signMembers e e' [(j, j')]) fun _ _ => True := by
  have hz : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b := by decide
  have hsq : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  refine isMemberList_signMembers he he' (fun s d => ?_) (fun ψ M hA => ?_) (fun ψ M hA => ?_)
    (by simp +contextual) ?_
  · obtain ⟨ψ, -, hψ, hψg⟩ := h.exists_equiv_annulusMap h' s d
    have hι : ∀ y, ψ (ι y) = ι' (annulusMap s d y) := DFunLike.congr_fun hψ
    refine ⟨ψ, ?_, ?_⟩
    · have hall : X'.parity.comp ψ.toMonoidHom = X.parity := by
        have hgs : X'.parity (g' ^ (s : ℤ)) = X.parity g := by
          rcases Int.units_eq_one_or s with rfl | rfl
          · simp [hg]
          · rw [Units.val_neg, Units.val_one, zpow_neg_one, map_inv, hg,
              inv_eq_of_mul_eq_one_right (hsq _)]
        refine hom_ext_of_index_two h.index_eq h.not_mem ?_ (by simp [hψg, hgs])
        rintro _ ⟨y, rfl⟩
        refine DFunLike.congr_fun (f := (X'.parity.comp ψ.toMonoidHom).comp ι)
          (g := X.parity.comp ι) (annulusEnd_hom_ext (fun t => ?_) fun i => ?_) y
        · have ht : ι (t, 1) = (g * g) ^ t.toAdd := by
            rw [h.sq_eq, ← map_zpow]
            congr 1
            ext <;> simp [← ofAdd_zsmul]
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ht, map_zpow, map_mul, hψg,
            hsq, one_zpow]
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hι]
          rw [annulusMap_apply, one_zpow]
          rcases Int.units_eq_one_or d with rfl | rfl
          · exact hz _ _ (by simpa [pairMap] using hodd' i) (hodd i)
          · exact hz _ _ (by simpa [pairMap] using hodd' (1 - i)) (hodd i)
      exact DFunLike.congr_fun hall
    · rw [hm, hm']
      exact ⟨⟨s, d, rfl⟩, 1, fun y => by
        rw [annulusMatrixMap_signMatrix, one_mul, inv_one, mul_one]
        exact hι y⟩
  · rw [hm, hm'] at hA
    exact hA.1
  · rw [hm, hm'] at hA
    obtain ⟨⟨s, d, rfl⟩, x, hx⟩ := hA
    intro i hi
    rw [hj, List.mem_singleton] at hi
    subst hi
    refine ⟨j', hj', List.mem_singleton_self _, ?_⟩
    rw [hr, hr']
    have e0 : ψ (ι (1, sr 0)) = x * ι' (1, pairMap d (sr 0)) * x⁻¹ := by
      have := hx (1, sr 0)
      rwa [annulusMatrixMap_signMatrix, annulusMap_apply, one_zpow] at this
    rw [e0]
    exact (isConj_iff.2 ⟨x⁻¹, by group⟩).trans (h'.isConj_reflection d).symm
  · intro i hi
    rw [hj, List.mem_singleton] at hi
    subst hi
    have hc : X.parity (ι (ofAdd 1, 1)) = 1 := by rw [← h.sq_eq, map_mul, hsq]
    rw [hr, h.centralizer_inf_ker hc (hodd 0)]
    exact fun a b => Subtype.ext (Subgroup.mem_zpowers_iff.1 a.2 |>.elim fun k hk =>
      Subgroup.mem_zpowers_iff.1 b.2 |>.elim fun l hl => by
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hk, ← hl, (Commute.refl _).zpow_zpow k l |>.eq])

end IsMoebiusVertex

namespace IsMirroredCusp

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {r : G} {r' : G'}

/-- The group of a mirrored cusp is commutative. -/
theorem commute_all (h : IsMirroredCusp ι.range r) (x y : G) : Commute x y := by
  have key : ∀ x, ∃ e ∈ ι.range, x = e ∨ x = e * r := fun x => by
    by_cases hx : x ∈ ι.range
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨_, mul_inv_mem_of_index_two h.index_eq h.not_mem hx,
        Or.inr (by rw [inv_mul_cancel_right])⟩
  obtain ⟨a, ha, rfl | rfl⟩ := key x <;> obtain ⟨b, hb, rfl | rfl⟩ := key y
  · exact commute_of_mem ha hb
  · exact (commute_of_mem ha hb).mul_right (h.commute _ ha).symm
  · exact (commute_of_mem ha hb).mul_left (h.commute _ hb)
  · exact ((commute_of_mem ha hb).mul_left (h.commute _ hb)).mul_right
      ((h.commute _ ha).symm.mul_left (Commute.refl r))

end IsMirroredCusp

/-- Vertices whose ends have different models have no members. -/
theorem isMemberList_nil_of_kind {lies : ℕ → G ≃* G' → Prop} {e : ℕ} (he : e ∈ X.ends)
    (h : ∀ e' ∈ X'.ends, (X.mark e).isRight ≠ (X'.mark e').isRight) :
    IsMemberList X X' [] lies :=
  isMemberList_nil fun ψ σ M _ hact => by
    obtain ⟨hσ, hA⟩ := hact e he
    have hk := h _ hσ
    rcases hm : X.mark e with m | m <;> rcases hm' : X'.mark (σ e) with m' | m' <;>
      simp only [hm, hm', MarkedEnd.ActsBy, Sum.isRight_inl, Sum.isRight_inr, ne_eq,
        not_true_eq_false] at hA hk

end LowDimensionalTopology.Fibred
