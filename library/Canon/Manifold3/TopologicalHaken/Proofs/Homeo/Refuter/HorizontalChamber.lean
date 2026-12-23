/-
Models of the vertices of horizontal chambers.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.HorizontalRecognition
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalVertexModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled

/-!
# Models of horizontal chambers

In a rigid splitting let the stabiliser of a vertex that is not small be a mirror group whose even
part is a bordered Seifert group, with the boundary subgroups fixing one neighbour in each orbit,
and let a mirror invert the fibre.  Then the base is large without cones, every mirror fixes
these neighbours, as two edges at the vertex share only the fibre, and the vertex has the model of
a horizontal vertex.

## Main results

* `LowDimensionalTopology.Refuter.exists_horizontalKindModel`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Splitting MulAction DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {W : Type} [MulAction O W] {T : SimpleGraph W} {small : Set W}
  {fib : W → O} {χ : O →* Multiplicative (ZMod 2)}

/-- **A horizontal chamber gives a horizontal model.** -/
theorem exists_horizontalKindModel (h : IsRigidSplitting χ.ker T small fib) {w : W}
    (hw : w ∉ small) {G ι : Type} [Group G] {H : ι → Subgroup G}
    (Φ : MirrorGroup H ≃* stabilizer O w) (hΦ : ∀ a, χ (Φ a : O) = MirrorGroup.parity H a)
    {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} (hn : 0 < n)
    (hα : ∀ i, 2 ≤ α i) (hg : ε = false → g ≠ 0)
    (e : ↥(MirrorGroup.parity H).ker ≃* BorderedGroup ε g n α β)
    (hfib : (Φ (e.symm fibre : MirrorGroup H) : O) = fib w ∨
      (Φ (e.symm fibre : MirrorGroup H) : O) = (fib w)⁻¹)
    (y : Fin n → W) (hadj : ∀ j, T.Adj w (y j))
    (hfix : ∀ (j : Fin n) (a : ↥(MirrorGroup.parity H).ker),
      (Φ (a : MirrorGroup H) : O) • y j = y j ↔ e a ∈ peripheralSubgroup j)
    (hinj : ∀ (j j' : Fin n) (a : ↥(MirrorGroup.parity H).ker),
      (Φ (a : MirrorGroup H) : O) • y j = y j' → j = j')
    (hcover : ∀ z, T.Adj w z →
      ∃ j, ∃ a : ↥(MirrorGroup.parity H).ker, (Φ (a : MirrorGroup H) : O) • y j = z)
    {j₀ : ι} (hinv : MirrorGroup.mirror H j₀ * (e.symm fibre : MirrorGroup H) *
      MirrorGroup.mirror H j₀ = (e.symm fibre : MirrorGroup H)⁻¹) :
    ∃ M : VertexModel T χ w, IsHorizontalKindModel M ∧
      (∀ sm : Prop, ¬ sm → IsStandardVertex { M.vertex with ends := M.glued } sm) ∧
      ∃ i k : ℤ, i ≠ 0 ∧ k ≠ 0 ∧ M.fibreVal ^ i = fib w ^ k := by
  set m := MirrorGroup.mirror H j₀ with hm
  set t : MirrorGroup H := ((e.symm fibre : ↥(MirrorGroup.parity H).ker) : MirrorGroup H) with ht
  have hev : ∀ a : ↥(MirrorGroup.parity H).ker, (Φ (a : MirrorGroup H) : O) ∈ χ.ker := fun a =>
    (hΦ _).trans a.2
  have hG : ∀ x : G, IsOfFinOrder x → x = 1 := fun x hx => by
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1
      (((stabilizer O w).subtype.comp (Φ.toMonoidHom.comp (MirrorGroup.incl H))).isOfFinOrder hx)
    have h1 := h.torsionFree _ ((hΦ _).trans (MirrorGroup.parity_incl H x)) k hk hk1
    exact MirrorGroup.injective_incl H ((map_one (MirrorGroup.incl H)).symm ▸
      Φ.injective ((Subtype.ext h1).trans (map_one Φ).symm))
  -- the base is large
  have hL : IsLarge ε g n α := by
    refine (isLarge_or_commute_sq (β := β) hn hα hg).resolve_right fun hall => ?_
    obtain ⟨⟨a, b, hab⟩, -⟩ := h.rigid w hw
    have hpre : ∀ c : ↥(stabilizer O w ⊓ χ.ker),
        ∃ c' : ↥(MirrorGroup.parity H).ker, (Φ (c' : MirrorGroup H) : O) = c := fun c => by
      refine ⟨⟨Φ.symm ⟨c, c.2.1⟩, ?_⟩, by rw [Φ.apply_symm_apply]⟩
      rw [MonoidHom.mem_ker, ← hΦ, Φ.apply_symm_apply]
      exact c.2.2
    obtain ⟨a', ha⟩ := hpre a
    obtain ⟨b', hb⟩ := hpre b
    refine hab (Subtype.ext ?_)
    have h1 := ((hall (e a') (e b')).map e.symm.toMonoidHom).map
      ((stabilizer O w).subtype.comp (Φ.toMonoidHom.comp (MirrorGroup.parity H).ker.subtype))
    simpa [← ha, ← hb] using h1.eq
  obtain ⟨rfl, φ, ⟨σ⟩, hH, hper, hker⟩ := MirrorGroup.exists_horizontalBase hG e hL hinv
  obtain rfl : α = Fin.elim0 := funext fun i => i.elim0
  obtain ⟨E, hEpar, hEm, hEi, hEend⟩ := MirrorGroup.exists_horizontalEquiv_of_mirrors
    (fun he => Nat.pos_of_ne_zero (hg he)) φ σ hH
  have hfib' : ∃ s : ℤ, s ≠ 0 ∧ (Φ t : O) = fib w ^ s := hfib.elim
    (fun e1 => ⟨1, one_ne_zero, e1.trans (zpow_one _).symm⟩)
    fun e1 => ⟨-1, by omega, e1.trans (zpow_neg_one _).symm⟩
  -- the even elements that fix a neighbour
  have hev' : ∀ j (a : ↥(MirrorGroup.parity H).ker), e a ∈ peripheralSubgroup j ↔
      MirrorGroup.toBase H a ∈ Subgroup.zpowers (φ.symm (basePeriph j)) := fun j a => by
    have hp : MirrorGroup.toBase H (e.symm (periph j) : MirrorGroup H) =
        φ.symm (basePeriph j) := φ.eq_symm_apply.2 (hper j)
    have hf : MirrorGroup.toBase H (e.symm fibre : MirrorGroup H) = 1 :=
      MirrorGroup.eq_one_of_inverted
        (fun x hx => hG x (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hx]⟩)) hinv
    rw [mem_peripheralSubgroup]
    refine ⟨fun ⟨p, q, hpq⟩ => ⟨p, ?_⟩, fun ⟨p, hpq⟩ => ?_⟩
    · have h1 := congrArg (fun z => MirrorGroup.toBase H (e.symm z : MirrorGroup H)) hpq
      simp only [map_mul, map_zpow, Subgroup.coe_mul, SubgroupClass.coe_zpow, hp, hf, one_zpow,
        mul_one, e.symm_apply_apply] at h1
      exact h1
    · obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hker ((e.symm (periph j) ^ p)⁻¹ * a) (by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_zpow, map_mul, map_inv,
          map_zpow, hp]
        exact inv_mul_eq_one.2 hpq))
      refine ⟨p, q, ?_⟩
      rw [hq, map_mul, map_inv, map_zpow, e.apply_symm_apply, mul_inv_cancel_left]
  -- a mirror fixes the neighbours
  have hmm : m * m = 1 := MirrorGroup.mirror_mul_self H j₀
  have hmw : (Φ m : O) • w = w := (Φ m).2
  have hmy : ∀ j, (Φ m : O) • y j = y j := fun j => by
    by_contra hne
    set p := e.symm (periph j) with hp
    have hfix0 : (Φ (p : MirrorGroup H) : O) • y j = y j :=
      (hfix j p).2 (mem_peripheralSubgroup.2 ⟨1, 0, by simp [hp]⟩)
    have hc : MirrorGroup.parity H (m * (p : MirrorGroup H) * m) = 1 := by
      rw [map_mul, map_mul, MirrorGroup.parity_mirror, show MirrorGroup.parity H _ = 1 from p.2]
      decide
    have hfix1 : (Φ (m * (p : MirrorGroup H) * m) : O) • y j = y j :=
      (hfix j ⟨_, hc⟩).2 ((hev' j _).2 (by
        simp only [map_mul, hm, MirrorGroup.toBase_mirror, one_mul, mul_one]
        exact ⟨1, (zpow_one _).trans (φ.symm_apply_eq.2 (hper j).symm)⟩))
    have hfix2 : (Φ (p : MirrorGroup H) : O) • (Φ m : O) • y j = (Φ m : O) • y j := by
      conv_rhs => rw [← hfix1]
      rw [smul_smul, smul_smul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul, ← map_mul,
        ← mul_assoc, ← mul_assoc, hmm, one_mul]
    have hadj' : T.Adj w ((Φ m : O) • y j) := by
      have := h.preservesAdj (Φ m : O) (hadj j)
      rwa [hmw] at this
    obtain ⟨N, hN, k, hk⟩ := h.star w hw (hadj j) hadj' (Ne.symm hne) _ (hev p) hfix0 (Φ _).2 hfix2
    obtain ⟨s, hs, hts⟩ := hfib'
    have h1 : (Φ ((p : MirrorGroup H) ^ ((N : ℤ) * s)) : O) = (Φ (t ^ k) : O) := by
      simp only [map_zpow, SubgroupClass.coe_zpow, hts]
      rw [zpow_mul, zpow_natCast, hk, ← zpow_mul, ← zpow_mul, mul_comm]
    have h2 : (periph j : BorderedGroup ε g n Fin.elim0 β) ^ ((N : ℤ) * s) = fibre ^ k := by
      have h3 : p ^ ((N : ℤ) * s) = e.symm fibre ^ k :=
        Subtype.ext (by simpa [ht] using Φ.injective (Subtype.ext h1))
      simpa [hp] using congrArg e h3
    refine mul_ne_zero (Int.ofNat_ne_zero.2 hN.ne') hs ?_
    exact (periph_fibre_zpow_eq_one (q := -k) (fun i => i.elim0) (.inr hL)
      (by rw [h2, ← zpow_add, add_neg_cancel, zpow_zero])).1
  -- all elements that fix a neighbour
  have hsplit : ∀ a : MirrorGroup H, ∃ a' : ↥(MirrorGroup.parity H).ker,
      (a = a' ∨ a = a' * m) ∧ MirrorGroup.toBase H a = MirrorGroup.toBase H a' := fun a => by
    by_cases ha : MirrorGroup.parity H a = 1
    · exact ⟨⟨a, ha⟩, .inl rfl, rfl⟩
    · have ha' : MirrorGroup.parity H (a * m) = 1 := by
        rw [map_mul, MirrorGroup.parity_mirror]
        revert ha
        generalize MirrorGroup.parity H a = q
        revert q
        decide
      exact ⟨⟨a * m, ha'⟩, .inr (by rw [mul_assoc, hmm, mul_one]), by simp [hm]⟩
  have hall : ∀ j (a : MirrorGroup H), (Φ a : O) • y j = y j ↔
      MirrorGroup.toBase H a ∈ Subgroup.zpowers (φ.symm (basePeriph j)) := fun j a => by
    obtain ⟨a', ha, hb⟩ := hsplit a
    rw [hb, ← hev', ← hfix]
    rcases ha with rfl | rfl
    · rfl
    · rw [map_mul, Subgroup.coe_mul, mul_smul, hmy]
  let eH : HorizontalGroup ε g n ≃* stabilizer O w := E.symm.trans Φ
  have hval : ∀ a, eH (E a) = Φ a := fun a => congrArg Φ (E.symm_apply_apply a)
  have hpar : ∀ a, χ (eH a : O) = horizontalParity a := fun a => by
    obtain ⟨b, rfl⟩ := E.surjective a
    rw [hval, hEpar, hΦ]
  obtain ⟨M, -, hglued, -, hV, hstd⟩ := exists_vertexModel_horizontal hL eH hpar y hadj
    (fun j a => by
      obtain ⟨b, rfl⟩ := E.surjective a
      rw [hEend, hval, hall])
    (fun j j' a ha => by
      obtain ⟨b, rfl⟩ := E.surjective a
      rw [hval] at ha
      obtain ⟨a', ha', -⟩ := hsplit b
      rcases ha' with rfl | rfl
      · exact hinj j j' a' ha
      · rw [map_mul, Subgroup.coe_mul, mul_smul, hmy] at ha
        exact hinj j j' a' ha)
    fun z hz => by
      obtain ⟨j, a, ha⟩ := hcover z hz
      exact ⟨j, E a, by rw [hval, ha]⟩
  refine ⟨M, ⟨hglued.trans hV.ends.symm, ε, g, n, _, hV.ends.symm ▸ hV.mirrors.symm ▸ hV⟩, hstd,
    ?_⟩
  -- the fibres
  obtain ⟨b, hb⟩ := E.surjective horizontalFibre
  have hval' : M.fibreVal = (Φ b : O) := by
    have h1 := hV.fibre
    rw [← hb] at h1
    rw [VertexModel.fibreVal, ← hval b, ← h1]
    simp
  have hbev : MirrorGroup.parity H b = 1 := by
    rw [← hEpar, hb]
    rfl
  have hb0 : MirrorGroup.toBase H b = 1 := by
    have hright : SemidirectProduct.rightHom.comp E.toMonoidHom =
        φ.toMonoidHom.comp (MirrorGroup.toBase H) :=
      MirrorGroup.hom_ext (MonoidHom.ext fun x => by simp [hEi])
        fun i => by simp [hEm, horizontalMirror]
    have h1 := DFunLike.congr_fun hright b
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hb] at h1
    exact φ.injective (by rw [map_one, ← h1]; rfl)
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hker ⟨b, hbev⟩ hb0)
  obtain ⟨s, hs, hts⟩ := hfib'
  have h5 : b = t ^ q := by
    have := congrArg (fun z => ((e.symm z : ↥(MirrorGroup.parity H).ker) : MirrorGroup H)) hq
    simpa [ht] using this.symm
  refine ⟨1, s * q, one_ne_zero, mul_ne_zero hs fun hq0 => ?_, ?_⟩
  · rw [h5, hq0, zpow_zero, map_one] at hb
    -- the rotation is not trivial
    have h7 : (DihedralGroup.r 1 : DihedralGroup 0) = DihedralGroup.r 0 :=
      congrArg (fun a : HorizontalGroup ε g n => a.left) hb.symm
    rw [DihedralGroup.r.injEq] at h7
    exact one_ne_zero h7
  · rw [zpow_one, hval', h5, map_zpow, SubgroupClass.coe_zpow, hts, zpow_mul]

end LowDimensionalTopology.Refuter
