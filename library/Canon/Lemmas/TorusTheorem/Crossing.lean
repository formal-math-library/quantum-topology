/-
The planes crossing a given plane.
-/
import Canon.Lemmas.TorusTheorem.Plane

/-!
# The planes crossing a given plane

Two planes crossing a plane `Z` meet its group on one axis and have their ends on it. If their
ends are on the same sides then their parts inside `Z` are comparable: half of the ends of a
plane do not bound. It follows that the stabiliser of a crossing pair is the same for all pairs
through `Z`.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- A translate of a set that lies in its translate by an element with a power fixing it is the
set itself. -/
theorem smul_eq_of_subset_smul {S : Set W} {x : G} {n : ℕ} (hn : n ≠ 0) (h : S ⊆ x • S)
    (hfix : x ^ n • S = S) : x • S = S := by
  have hmono : ∀ k : ℕ, x • S ⊆ x ^ (k + 1) • S := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]
    | succ k ih =>
      refine ih.trans ?_
      rw [pow_succ x (k + 1), mul_smul]
      exact smul_set_mono h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact subset_antisymm ((hmono k).trans hfix.le) h

namespace IsPlane

variable {A B B' : Subgroup G} {Z D E : Set W} (hP : IsPlaneSystem G W)
include hP

/-- A plane crossing `Z` meets the group of `Z` on the axis of every other such plane. -/
theorem inf_le_zpowers_of_crosses (h : IsPlane A Z) (hD : IsPlane B D) (hE : IsPlane B' E)
    (hX : Crosses Z E) (F : Frame A) {m : ℤ} (hm : m ≠ 0) (hmc : F.a ^ m ∈ A ⊓ B)
    (hle : A ⊓ B ≤ Subgroup.zpowers F.a) (h₁ : F.EndIn D) (h₂ : F.flip.EndIn Dᶜ) :
    A ⊓ B' ≤ Subgroup.zpowers F.a := by
  intro x hx
  by_contra hxa
  obtain ⟨i, j, rfl⟩ := F.exists_elt hx.1
  have hj : j ≠ 0 := fun h0 => hxa (Subgroup.mem_zpowers_iff.2 ⟨i, by rw [h0, F.a_zpow]⟩)
  have hjj : (1 : ℤ) ≤ j * j := by nlinarith [mul_self_pos.2 hj]
  -- the powers of `x` carry each point to both sides of `D`
  have up : ∀ u, ∃ g ∈ B', g • u ∈ D := fun u => by
    obtain ⟨N, hN⟩ := h₁ u
    refine ⟨F.elt i j ^ (j * |N|), B'.zpow_mem hx.2 _, ?_⟩
    rw [F.elt_zpow]
    refine hN _ _ ?_
    nlinarith [le_abs_self N, abs_nonneg N]
  have down : ∀ u, ∃ g ∈ B', g • u ∉ D := fun u => by
    obtain ⟨N, hN⟩ := h₂ u
    refine ⟨F.elt i j ^ (-(j * |N|)), B'.zpow_mem hx.2 _, ?_⟩
    rw [F.elt_zpow]
    simpa [Frame.flip_elt] using hN (i * -(j * |N|)) (-(j * -(j * |N|)))
      (by nlinarith [le_abs_self N, abs_nonneg N])
  obtain ⟨u, hu⟩ := hE.nonempty
  obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem E).1 hE.ne_univ
  obtain ⟨g₁, hg₁, hu₁⟩ := up u
  obtain ⟨g₂, hg₂, hu₂⟩ := down u
  obtain ⟨g₃, hg₃, hv₃⟩ := up v
  obtain ⟨g₄, hg₄, hv₄⟩ := down v
  have hDE : Crosses D E := ⟨⟨g₁ • u, hu₁, (hE.isCut.smul_mem hg₁ u).2 hu⟩,
    ⟨g₃ • v, hv₃, fun e => hv ((hE.isCut.smul_mem hg₃ v).1 e)⟩,
    ⟨g₂ • u, (hE.isCut.smul_mem hg₂ u).2 hu, hu₂⟩,
    (ne_univ_iff_exists_notMem _).2 ⟨g₄ • v,
      fun e => e.elim hv₄ fun e => hv ((hE.isCut.smul_mem hg₄ v).1 e)⟩⟩
  obtain ⟨FD, m', hm', hc, -, -, -⟩ := hD.exists_frame_of_crosses hP hE hDE
  obtain ⟨FE⟩ := hE.frame
  -- a common element of `D` and `E` centralises a subgroup of finite index of the group of `Z`
  set A₁ := Subgroup.closure {F.a ^ m, F.elt i j}
  have hA₁ : A₁ ≤ A :=
    (Subgroup.closure_le A).2 (insert_subset hmc.1 (singleton_subset_iff.2 hx.1))
  have hi : A₁.relIndex A ≠ 0 := F.relIndex_ne_zero hm (Subgroup.subset_closure (by simp)) hj
    (Subgroup.subset_closure (mem_insert_of_mem _ rfl))
  have hcent : A₁ ≤ Subgroup.centralizer {FD.a ^ m'} := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    · exact (FD.commute hmc.2 hc.1).eq
    · exact (FE.commute hx.2 hc.2).eq
  have hcZ : FD.a ^ m' ∈ MulAction.stabilizer G Z := by
    obtain ⟨S, hS, ⟨FS⟩, hSi⟩ := F.exists_common (B := A₁) (by rwa [inf_eq_right.2 hA₁])
    obtain ⟨eS⟩ := FS.nonempty_mulEquiv
    have key := hP.smul_mem_iff S eS Z (h.isCut.of_relIndex_ne_zero (hS.trans inf_le_left) hSi)
      (FD.a ^ m') fun y hy =>
        (Subgroup.mem_centralizer_singleton_iff.1 (hcent (hS hy).2)).symm
    rw [MulAction.mem_stabilizer_iff]
    ext w
    rw [mem_smul_set_iff_inv_smul_mem, ← key, smul_inv_smul]
  obtain ⟨k, hk, -, hkA⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero h.relIndex_stabilizer_ne_zero
      (⟨_, hcZ⟩ : MulAction.stabilizer G Z)
  have hkA' : (FD.a ^ m') ^ k ∈ A := by simpa [Subgroup.mem_subgroupOf] using hkA
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hle ⟨hkA', B.pow_mem hc.1 k⟩)
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zpow_zero, ← zpow_natCast, ← zpow_mul, FD.a_zpow] at hl
    have := (FD.elt_injective (hl.symm.trans FD.elt_zero.symm)).1
    rcases mul_eq_zero.1 this with e | e <;> omega
  have hiAE : (A ⊓ B').relIndex A ≠ 0 :=
    F.relIndex_ne_zero hl0 ⟨A.zpow_mem F.a_mem l, hl ▸ B'.pow_mem hc.2 k⟩ hj hx
  rcases h.eq_or_eq_compl hP hE hiAE with e | e
  exacts [hX.ne_compl.1 e, hX.ne_compl.2 e]

/-- The two ends of the axis of a crossing plane lie on different sides of every plane crossing
`Z`, and a power of the axis lies in the group of this plane. -/
theorem endIn_of_crosses (h : IsPlane A Z) (hE : IsPlane B' E) (hX : Crosses Z E) (F : Frame A)
    (hle : A ⊓ B' ≤ Subgroup.zpowers F.a) :
    (∃ n : ℤ, n ≠ 0 ∧ F.a ^ n ∈ A ⊓ B') ∧
      ((F.EndIn E ∧ F.flip.EndIn Eᶜ) ∨ (F.EndIn Eᶜ ∧ F.flip.EndIn E)) := by
  obtain ⟨F', m', hm', hc, -, -, -⟩ := h.exists_frame_of_crosses hP hE hX
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hle hc)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zpow_zero, F'.a_zpow] at hn
    exact hm' (F'.elt_injective (hn.symm.trans F'.elt_zero.symm)).1
  have hnc : F.a ^ n ∈ A ⊓ B' := hn ▸ hc
  have : IsCyclic ↥(A ⊓ B') :=
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  refine ⟨⟨n, hn0, hnc⟩, ?_⟩
  rcases F.endIn_or_endIn_compl hE.isCut hle with h₁ | h₁ <;>
    rcases F.flip.endIn_or_endIn_compl hE.isCut (hle : A ⊓ B' ≤ Subgroup.zpowers F.flip.a) with
      h₂ | h₂
  · exact (h.not_crosses hP hE.compl (fun w => F.cosetFinite_of_endIn hn0 hnc
      (by simpa using h₁) (by simpa using h₂) w) hX.compl_right).elim
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩
  · exact (h.not_crosses hP hE (fun w => F.cosetFinite_of_endIn hn0 hnc h₁ h₂ w) hX).elim

/-- Half of the ends of a plane do not bound: a corner of three planes in which only one of them
contributes, outside finitely many cosets of a cyclic subgroup, is empty. -/
theorem inter_eq_empty_of_half {U V : Set W} (hZ : IsCut A Z) (hU : IsCut B U)
    (hV : IsPlane B' V) (F : Frame B') {k : ℤ} (hk : k ≠ 0) {C : Subgroup G} [IsCyclic C]
    (hkC : F.a ^ k ∈ C) (hCA : C ≤ A) (hCB : C ≤ B) (hCB' : C ≤ B')
    (hA : B' ⊓ A ≤ Subgroup.zpowers F.a) (hB : B' ⊓ B ≤ Subgroup.zpowers F.a)
    (havA : ∀ u, CosetFinite C {x | x ∈ A ∧ x • u ∈ U ∩ V})
    (havB : ∀ u, CosetFinite C {x | x ∈ B ∧ x • u ∈ Z ∩ V}) (hVZ : ¬ V ⊆ Z) :
    Z ∩ U ∩ V = ∅ := by
  classical
  set Q := Z ∩ U ∩ V with hQ
  have hcomm : ∀ y ∈ B', ∀ c ∈ C, Commute y c := fun y hy c hc => F.commute hy (hCB' hc)
  have hsep : ∀ u u', CosetFinite C
      {g | ¬(g • u ∈ Q ↔ g • u' ∈ Q) ∧ (g • u ∈ V ↔ g • u' ∈ V)} := by
    intro u u'
    obtain ⟨T, hT⟩ := hZ.2 u u'
    obtain ⟨T', hT'⟩ := hU.2 u u'
    refine ((CosetFinite.biUnion T fun f _ =>
      ((havA (f • u)).union (havA (f • u'))).mul_right f).union (CosetFinite.biUnion T' fun f _ =>
      ((havB (f • u)).union (havB (f • u'))).mul_right f)).mono fun g hg => ?_
    obtain ⟨hgQ, hgV⟩ := hg
    have hgen : ∀ (f : G) (v : W), (g * f⁻¹) • f • v = g • v := fun f v => by
      rw [smul_smul, inv_mul_cancel_right]
    by_cases hgZ : g • u ∈ Z ↔ g • u' ∈ Z
    · have hgU : ¬(g • u ∈ U ↔ g • u' ∈ U) := fun e =>
        hgQ (and_congr (and_congr hgZ e) hgV)
      obtain ⟨f, hf, hgf⟩ := hT' g hgU
      refine Or.inr (mem_iUnion₂.2 ⟨f, hf, ?_⟩)
      by_cases hu : g • u ∈ Q
      · exact Or.inl ⟨hgf, by rw [hgen]; exact ⟨hu.1.1, hu.2⟩⟩
      · have hu' : g • u' ∈ Q := by_contra fun e => hgQ (iff_of_false hu e)
        exact Or.inr ⟨hgf, by rw [hgen]; exact ⟨hu'.1.1, hu'.2⟩⟩
    · obtain ⟨f, hf, hgf⟩ := hT g hgZ
      refine Or.inl (mem_iUnion₂.2 ⟨f, hf, ?_⟩)
      by_cases hu : g • u ∈ Q
      · exact Or.inl ⟨hgf, by rw [hgen]; exact ⟨hu.1.2, hu.2⟩⟩
      · have hu' : g • u' ∈ Q := by_contra fun e => hgQ (iff_of_false hu e)
        exact Or.inr ⟨hgf, by rw [hgen]; exact ⟨hu'.1.2, hu'.2⟩⟩
  have hQC : ∀ c ∈ C, ∀ w, c • w ∈ Q ↔ w ∈ Q := fun c hc w => and_congr
    (and_congr (hZ.smul_mem (hCA hc) w) (hU.smul_mem (hCB hc) w))
    (hV.isCut.smul_mem (hCB' hc) w)
  have hinv : ∀ y ∈ B', Q ⊆ y • Q := by
    intro y hy
    -- far along either end the set is empty
    have hend : ∀ F' : Frame B', B' ⊓ A ≤ Subgroup.zpowers F'.a →
        B' ⊓ B ≤ Subgroup.zpowers F'.a → F'.EndIn (Q \ y • Q)ᶜ := by
      intro F' hA' hB'
      have out : ∀ {S : Set W}, Q ⊆ S → F'.EndIn Sᶜ → F'.EndIn (Q \ y • Q)ᶜ :=
        fun hS hE => hE.mono (compl_subset_compl.2 (sdiff_subset.trans hS))
      rcases F'.endIn_or_endIn_compl hZ hA' with hz | hz
      swap
      · exact out (inter_subset_left.trans inter_subset_left) hz
      rcases F'.endIn_or_endIn_compl hU hB' with hu | hu
      swap
      · exact out (inter_subset_left.trans inter_subset_right) hu
      intro w
      obtain ⟨N, hN⟩ := hz.inter hu w
      obtain ⟨i₁, j₁, hij⟩ := F'.exists_elt (B'.inv_mem hy)
      refine ⟨max N (N - j₁), fun i j hj hw => hw.2 ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem]
      refine ⟨?_, (hV.isCut.smul_mem (B'.inv_mem hy) _).2 hw.1.2⟩
      rw [smul_smul, hij, F'.elt_mul]
      exact hN _ _ (by omega)
    have hcut : IsCut C (Q \ y • Q) := by
      refine ⟨fun c hc w => ?_, fun w w' => ?_⟩
      · simp only [mem_sdiff, mem_smul_set_iff_inv_smul_mem]
        rw [hQC c hc, smul_smul, ((hcomm y hy c hc).inv_left).eq, mul_smul, hQC c hc]
      have hR : ∀ u, CosetFinite C {x | x ∈ B' ∧ x • u ∈ Q \ y • Q} := fun u =>
        F.cosetFinite_of_endIn hk hkC (hend F hA hB) (hend F.flip hA hB) u
      obtain ⟨T, hT⟩ := hV.isCut.2 w w'
      refine ((hsep w w').union (((hsep w w').mul_left (hcomm y hy)).union
        (CosetFinite.biUnion T fun f _ =>
          ((hR (f • w)).union (hR (f • w'))).mul_right f))).mono fun g hg => ?_
      by_cases hgV : g • w ∈ V ↔ g • w' ∈ V
      · by_cases hgQ : g • w ∈ Q ↔ g • w' ∈ Q
        · refine Or.inr (Or.inl ⟨fun e => hg ?_, ?_⟩)
          · simp only [mem_sdiff, mem_smul_set_iff_inv_smul_mem]
            rw [smul_smul, smul_smul]
            exact and_congr hgQ (not_congr e)
          · simp only [mul_smul]
            rw [hV.isCut.smul_mem (B'.inv_mem hy), hV.isCut.smul_mem (B'.inv_mem hy)]
            exact hgV
        · exact Or.inl ⟨hgQ, hgV⟩
      · obtain ⟨f, hf, hgf⟩ := hT g hgV
        refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨f, hf, ?_⟩))
        have hgen : ∀ v : W, (g * f⁻¹) • f • v = g • v := fun v => by
          rw [smul_smul, inv_mul_cancel_right]
        by_cases hu : g • w ∈ Q \ y • Q
        · exact Or.inl ⟨hgf, by rw [hgen]; exact hu⟩
        · exact Or.inr ⟨hgf, by
            rw [hgen]; exact by_contra fun e => hg (iff_of_false hu e)⟩
    rcases hP.eq_empty_or_univ C _ hcut with he | he
    · exact sdiff_eq_empty.1 he
    · exact absurd (univ_subset_iff.1 fun w _ => ((he.ge (mem_univ w)).1).2) hV.ne_univ
  have hQinv : ∀ y ∈ B', ∀ w, y • w ∈ Q ↔ w ∈ Q := fun y hy w =>
    ⟨fun hw => by simpa [mem_smul_set_iff_inv_smul_mem] using hinv y hy hw,
      fun hw => by simpa [mem_smul_set_iff_inv_smul_mem] using hinv y⁻¹ (B'.inv_mem hy) hw⟩
  have hQcut : IsCut B' Q := by
    refine ⟨hQinv, fun u u' => ?_⟩
    refine ((((hsep u u').le hCB').union (hV.isCut.2 u u'))).mono fun g hg => ?_
    by_cases hgV : g • u ∈ V ↔ g • u' ∈ V
    · exact Or.inl ⟨hg, hgV⟩
    · exact Or.inr hgV
  by_contra hne
  obtain ⟨e⟩ := F.nonempty_mulEquiv
  rcases hP.eq_or_eq_compl B' e V Q hV.isCut hQcut hV.nonempty hV.ne_univ
    (nonempty_iff_ne_empty.2 hne) (fun e => hV.ne_univ
      (univ_subset_iff.1 (e.ge.trans inter_subset_right))) with he | he
  · exact hVZ fun v hv => ((he.ge hv).1).1
  · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 hne
    exact (he.le hv) hv.2

/-- Planes crossing `Z` with the ends on the same sides have comparable parts inside `Z`. -/
theorem subset_or_subset_of_endIn (h : IsPlane A Z) (hD : IsPlane B D) (hE : IsPlane B' E)
    (hXD : Crosses Z D) (hXE : Crosses Z E) (F : Frame A) {m : ℤ} (hm : m ≠ 0)
    (hmD : F.a ^ m ∈ A ⊓ B) (hmE : F.a ^ m ∈ A ⊓ B') (hleD : A ⊓ B ≤ Subgroup.zpowers F.a)
    (hleE : A ⊓ B' ≤ Subgroup.zpowers F.a) (hD₁ : F.EndIn D) (hD₂ : F.flip.EndIn Dᶜ)
    (hE₁ : F.EndIn E) (hE₂ : F.flip.EndIn Eᶜ) : Z ∩ D ⊆ E ∨ Z ∩ E ⊆ D := by
  obtain ⟨F₀⟩ := hD.frame
  obtain ⟨e⟩ := F₀.nonempty_mulEquiv
  have hW : Nonempty W := ⟨h.nonempty.some⟩
  rcases exists_frame_or_relIndex_ne_zero e (inf_le_left : B ⊓ B' ≤ B) with ⟨F', hle⟩ | hi
  swap
  · rcases hD.eq_or_eq_compl hP hE hi with he | he
    · exact Or.inl fun w hw => he ▸ hw.2
    · exact absurd (he ▸ hE₁) hD₁.not_compl
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hle ⟨hmD.2, hmE.2⟩)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero, F.a_zpow] at hk
    exact hm (F.elt_injective (hk.symm.trans F.elt_zero.symm)).1
  set C := Subgroup.zpowers (F.a ^ m) with hC
  have hCA : C ≤ A := Subgroup.zpowers_le.2 hmD.1
  have hCB : C ≤ B := Subgroup.zpowers_le.2 hmD.2
  have hCB' : C ≤ B' := Subgroup.zpowers_le.2 hmE.2
  have hkC : F'.a ^ k ∈ C := hk ▸ Subgroup.mem_zpowers _
  -- the axis of the second frame is the axis of the first
  have hleA : B ⊓ A ≤ Subgroup.zpowers F'.a := by
    intro x hx
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hleD ⟨hx.2, hx.1⟩)
    refine F'.mem_zpowers_of_zpow_mem hx.1 hm ?_
    rw [← zpow_mul, mul_comm, zpow_mul]
    exact Subgroup.zpow_mem _ (hk ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k) l
  obtain ⟨-, hends⟩ := hD.endIn_of_crosses hP h hXD.symm F' hleA
  obtain ⟨F', hk', hleA', hle', hZ₁, hZ₂⟩ : ∃ F' : Frame B, F'.a ^ k ∈ C ∧
      B ⊓ A ≤ Subgroup.zpowers F'.a ∧ B ⊓ B' ≤ Subgroup.zpowers F'.a ∧
      F'.EndIn Z ∧ F'.flip.EndIn Zᶜ := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨F', hkC, hleA, hle, h1, h2⟩
    · refine ⟨F'.flip, hkC, hleA, hle, h2, fun w => (h1 w).imp fun N hN i j hj => ?_⟩
      simpa [Frame.flip_elt] using hN i j hj
  have havoid : ∀ {S : Set W}, F.EndIn Sᶜ → F.flip.EndIn Sᶜ →
      ∀ u, CosetFinite C {x | x ∈ A ∧ x • u ∈ S} := fun h1 h2 u =>
    F.cosetFinite_of_endIn hm (Subgroup.mem_zpowers _) h1 h2 u
  have havoid' : ∀ {S : Set W}, F'.EndIn Sᶜ → F'.flip.EndIn Sᶜ →
      ∀ u, CosetFinite C {x | x ∈ B ∧ x • u ∈ S} := fun h1 h2 u =>
    F'.cosetFinite_of_endIn hk0 hk' h1 h2 u
  obtain ⟨FE⟩ := hE.frame
  obtain ⟨eE⟩ := FE.nonempty_mulEquiv
  rcases exists_frame_or_relIndex_ne_zero eE (inf_le_left : B' ⊓ B ≤ B') with ⟨FE, hleB⟩ | hi
  swap
  · rcases hE.eq_or_eq_compl hP hD hi with he | he
    · exact Or.inl fun w hw => he ▸ hw.2
    · exact absurd (he ▸ hD₁) hE₁.not_compl
  obtain ⟨kE, hkE⟩ := Subgroup.mem_zpowers_iff.1 (hleB ⟨hmE.2, hmD.2⟩)
  have hkE0 : kE ≠ 0 := by
    rintro rfl
    rw [zpow_zero, F.a_zpow] at hkE
    exact hm (F.elt_injective (hkE.symm.trans F.elt_zero.symm)).1
  have hkEC : FE.a ^ kE ∈ C := hkE ▸ Subgroup.mem_zpowers _
  have hleAE : B' ⊓ A ≤ Subgroup.zpowers FE.a := by
    intro x hx
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hleE ⟨hx.2, hx.1⟩)
    refine FE.mem_zpowers_of_zpow_mem hx.1 hm ?_
    rw [← zpow_mul, mul_comm, zpow_mul]
    exact Subgroup.zpow_mem _ (hkE ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) kE) l
  rcases F'.endIn_or_endIn_compl hE.isCut hle' with he | he
  · left
    have hQ := inter_eq_empty_of_half hP h.isCut hD.isCut hE.compl FE hkE0 hkEC hCA hCB hCB'
      hleAE hleB
      (havoid (hE₁.mono fun w hw hw' => hw'.2 hw) (hD₂.mono fun w hw hw' => hw hw'.1))
      (havoid' (he.mono fun w hw hw' => hw'.2 hw) (hZ₂.mono fun w hw hw' => hw hw'.1))
      (fun hs => hXE.2.2.2 (univ_subset_iff.1 fun w _ =>
        (em (w ∈ E)).elim Or.inr fun e => Or.inl (hs e)))
    exact fun w hw => by_contra fun hwE => eq_empty_iff_forall_notMem.1 hQ w ⟨hw, hwE⟩
  · right
    have hQ := inter_eq_empty_of_half hP h.isCut hD.compl.isCut hE FE hkE0 hkEC hCA hCB hCB'
      hleAE hleB
      (havoid (hD₁.mono fun w hw hw' => hw'.1 hw) (hE₂.mono fun w hw hw' => hw hw'.2))
      (havoid' (he.mono fun w hw hw' => hw hw'.2) (hZ₂.mono fun w hw hw' => hw hw'.1))
      (fun hs => by
        obtain ⟨w, hw⟩ := hXE.2.2.1
        exact hw.2 (hs hw.1))
    exact fun w hw => by_contra fun hwD =>
      eq_empty_iff_forall_notMem.1 hQ w ⟨⟨hw.1, hwD⟩, hw.2⟩

end IsPlane

end TorusTheorem
