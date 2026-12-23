/-
Planes: the nontrivial cuts for free abelian subgroups of rank two.
-/
import Canon.Lemmas.TorusTheorem.Ends

/-!
# Planes and when they cross

A plane is a nontrivial cut for a free abelian subgroup of rank two. Two planes cross when each
side of one meets each side of the other. If one plane avoids a side of the other in all but
finitely many cosets of the common subgroup, they do not cross; so the groups of crossing planes
meet in an infinite cyclic group, and the ends of each lie on different sides of the other.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- A nontrivial cut for a framed subgroup. -/
structure IsPlane (A : Subgroup G) (Z : Set W) : Prop where
  frame : Nonempty (Frame A)
  isCut : IsCut A Z
  nonempty : Z.Nonempty
  ne_univ : Z ≠ univ

/-- Each side of one set meets each side of the other. -/
def Crosses (Z D : Set W) : Prop :=
  (Z ∩ D).Nonempty ∧ (Z \ D).Nonempty ∧ (D \ Z).Nonempty ∧ (Z ∪ D) ≠ univ

/-- Crossing is symmetric. -/
theorem Crosses.symm {Z D : Set W} (h : Crosses Z D) : Crosses D Z :=
  ⟨inter_comm Z D ▸ h.1, h.2.2.1, h.2.1, union_comm Z D ▸ h.2.2.2⟩

/-- No set crosses itself. -/
theorem not_crosses_self (Z : Set W) : ¬ Crosses Z Z := fun h => by
  obtain ⟨w, hw, hw'⟩ := h.2.1
  exact hw' hw

/-- A set crosses the other side as well. -/
theorem Crosses.compl_right {Z D : Set W} (h : Crosses Z D) : Crosses Z Dᶜ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 h4
  obtain ⟨v, hv⟩ := h3
  refine ⟨h2, by simpa [sdiff_eq] using h1, ⟨w, fun hd => hw (Or.inr hd),
    fun hz => hw (Or.inl hz)⟩, (ne_univ_iff_exists_notMem _).2 ⟨v, ?_⟩⟩
  rintro (hz | hd)
  exacts [hv.2 hz, hd hv.1]

/-- A set crosses neither itself nor the other side of itself. -/
theorem Crosses.ne_compl {Z D : Set W} (h : Crosses Z D) : D ≠ Z ∧ D ≠ Zᶜ :=
  ⟨fun e => not_crosses_self Z (e ▸ h), fun e => h.2.2.2 (e ▸ union_compl_self Z)⟩

/-- Translates of crossing sets cross. -/
theorem Crosses.smul {Z D : Set W} (h : Crosses Z D) (g : G) : Crosses (g • Z) (g • D) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← smul_set_inter]; exact h1.smul_set
  · rw [← smul_set_sdiff]; exact h2.smul_set
  · rw [← smul_set_sdiff]; exact h3.smul_set
  · rw [← smul_set_union]
    exact fun e => h4 (by
      rw [← inv_smul_smul g (Z ∪ D), e, smul_set_univ])

/-- A framed subgroup meeting another in a subgroup of finite index has a framed subgroup in
common with it, of finite index in it. -/
theorem Frame.exists_common {A B : Subgroup G} (F : Frame A) (h : (A ⊓ B).relIndex A ≠ 0) :
    ∃ S : Subgroup G, S ≤ A ⊓ B ∧ Nonempty (Frame S) ∧ S.relIndex A ≠ 0 := by
  have hpow : ∀ x ∈ A, ∃ n : ℤ, n ≠ 0 ∧ x ^ n ∈ A ⊓ B := fun x hx => by
    obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h (⟨x, hx⟩ : A)
    refine ⟨n, by omega, A.zpow_mem hx _, ?_⟩
    simpa [Subgroup.mem_subgroupOf, zpow_natCast] using hmem
  obtain ⟨m, hm, hma⟩ := hpow F.a F.a_mem
  obtain ⟨n, hn, hnb⟩ := hpow F.b F.b_mem
  let f : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun p => F.elt (m * p.toAdd.1) (n * p.toAdd.2)
      map_one' := by simp [F.elt_zero]
      map_mul' := fun p q => by simp [F.elt_mul, mul_add] }
  refine ⟨f.range, ?_, ⟨?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    show F.elt _ _ ∈ _
    rw [Frame.elt, zpow_mul, zpow_mul]
    exact (A ⊓ B).mul_mem ((A ⊓ B).zpow_mem hma _) ((A ⊓ B).zpow_mem hnb _)
  · have he : ∀ i j : ℤ, F.elt m 0 ^ i * F.elt 0 n ^ j = F.elt (m * i) (n * j) := fun i j => by
      rw [F.elt_zpow, F.elt_zpow, F.elt_mul]; simp
    exact
      { a := F.elt m 0
        b := F.elt 0 n
        a_mem := ⟨Multiplicative.ofAdd (1, 0), by simp [f]⟩
        b_mem := ⟨Multiplicative.ofAdd (0, 1), by simp [f]⟩
        comm := F.commute (F.elt_mem _ _) (F.elt_mem _ _)
        exists_eq := by
          rintro _ ⟨p, rfl⟩
          exact ⟨p.toAdd.1, p.toAdd.2, (he _ _).symm⟩
        unique := fun i j hij => by
          rw [he] at hij
          obtain ⟨h1, h2⟩ := F.unique _ _ hij
          exact ⟨(mul_eq_zero.1 h1).resolve_left hm, (mul_eq_zero.1 h2).resolve_left hn⟩ }
  · exact F.relIndex_ne_zero hm ⟨Multiplicative.ofAdd (1, 0), by simp [f, F.a_zpow]⟩
      (i := 0) (j := n) hn ⟨Multiplicative.ofAdd (0, 1), by simp [f]⟩

/-- An intersection of finite index in one framed subgroup has finite index in the other. -/
theorem Frame.relIndex_inf_ne_zero {A B : Subgroup G} (F : Frame A) (F' : Frame B)
    (h : (A ⊓ B).relIndex A ≠ 0) : (A ⊓ B).relIndex B ≠ 0 := by
  obtain ⟨S, hS, ⟨FS⟩, -⟩ := F.exists_common h
  obtain ⟨e⟩ := F'.nonempty_mulEquiv
  obtain ⟨eS⟩ := FS.nonempty_mulEquiv
  exact fun h0 => relIndex_ne_zero_of_equiv e eS (hS.trans inf_le_right)
    (Subgroup.relIndex_eq_zero_of_le_left hS h0)

namespace IsPlane

variable {A B : Subgroup G} {Z D : Set W}

/-- The other side of a plane is a plane. -/
theorem compl (h : IsPlane A Z) : IsPlane A Zᶜ :=
  ⟨h.frame, h.isCut.compl, nonempty_compl.2 h.ne_univ,
    fun e => h.nonempty.ne_empty (compl_univ_iff.1 e)⟩

/-- A translate of a plane is a plane. -/
theorem smul (h : IsPlane A Z) (g : G) :
    IsPlane (A.map (MulAut.conj g).toMonoidHom) (g • Z) :=
  ⟨h.frame.map fun F => F.conj g, h.isCut.smul g, h.nonempty.smul_set, fun e => h.ne_univ (by
    rw [← inv_smul_smul g Z, e, smul_set_univ])⟩

/-- The subgroup of a plane fixes it. -/
theorem le_stabilizer (h : IsPlane A Z) : A ≤ MulAction.stabilizer G Z :=
  fun _ ha => h.isCut.smul_eq ha

/-- The subgroup of a plane has finite index in its stabiliser. -/
theorem relIndex_stabilizer_ne_zero (h : IsPlane A Z) :
    A.relIndex (MulAction.stabilizer G Z) ≠ 0 := by
  obtain ⟨w, hw⟩ := h.nonempty
  obtain ⟨w', hw'⟩ := (ne_univ_iff_exists_notMem Z).1 h.ne_univ
  obtain ⟨F, hF⟩ := h.isCut.2 w w'
  refine relIndex_ne_zero_of_cover F.finite_toSet fun g hg => ?_
  refine hF g fun e => hw' ?_
  have hiff : ∀ u, g • u ∈ Z ↔ u ∈ Z := fun u => by
    conv_lhs => rw [← MulAction.mem_stabilizer_iff.1 hg]
    exact smul_mem_smul_set_iff
  exact (hiff w').1 (e.1 ((hiff w).2 hw))

variable (hP : IsPlaneSystem G W)
include hP

/-- Planes whose groups are commensurable are the same or the two sides of one. -/
theorem eq_or_eq_compl (h : IsPlane A Z) (h' : IsPlane B D)
    (hi : (A ⊓ B).relIndex A ≠ 0) : D = Z ∨ D = Zᶜ := by
  obtain ⟨F⟩ := h.frame
  obtain ⟨F'⟩ := h'.frame
  obtain ⟨S, hS, ⟨FS⟩, hSA⟩ := F.exists_common hi
  obtain ⟨eS⟩ := FS.nonempty_mulEquiv
  obtain ⟨eB⟩ := F'.nonempty_mulEquiv
  have hSB := relIndex_ne_zero_of_equiv eB eS (hS.trans inf_le_right)
  exact hP.eq_or_eq_compl S eS Z D (h.isCut.of_relIndex_ne_zero (hS.trans inf_le_left) hSA)
    (h'.isCut.of_relIndex_ne_zero (hS.trans inf_le_right) hSB) h.nonempty h.ne_univ
    h'.nonempty h'.ne_univ

/-- A plane that is met by another in finitely many cosets of their common subgroup on one side
lies on one side of it. -/
theorem subset_or_subset_compl (h : IsPlane A Z) (h' : IsPlane B D)
    [IsCyclic ↥(A ⊓ B)] (havoid : ∀ w, CosetFinite (A ⊓ B) {x | x ∈ A ∧ x • w ∈ D}) :
    D ⊆ Z ∨ D ⊆ Zᶜ := by
  classical
  obtain ⟨F'⟩ := h'.frame
  have hcomm : ∀ y ∈ B, ∀ c ∈ A ⊓ B, Commute y c := fun y hy c hc => F'.commute hy hc.2
  have hZ : ∀ u u', CosetFinite A {g | ¬(g • u ∈ Z ↔ g • u' ∈ Z)} := h.isCut.2
  have hD : ∀ u u', CosetFinite B {g | ¬(g • u ∈ D ↔ g • u' ∈ D)} := h'.isCut.2
  -- the translates `g = x f` by the group of `Z` that carry a point into `D`
  have hAD : ∀ u u', CosetFinite (A ⊓ B) {g | ¬(g • u ∈ Z ↔ g • u' ∈ Z) ∧ g • u ∈ D} := by
    intro u u'
    obtain ⟨T, hT⟩ := hZ u u'
    refine (CosetFinite.biUnion T fun f _ => (havoid (f • u)).mul_right f).mono fun g hg => ?_
    obtain ⟨f, hf, hgf⟩ := hT g hg.1
    refine mem_iUnion₂.2 ⟨f, hf, hgf, ?_⟩
    rw [smul_smul, inv_mul_cancel_right]
    exact hg.2
  -- the translates by the group of `D` that separate two points by `Z`
  have hBZ : ∀ u u', CosetFinite (A ⊓ B) {x | x ∈ B ∧ ¬(x • u ∈ Z ↔ x • u' ∈ Z)} :=
    fun u u' => ((hZ u u').mono fun _ hx => hx.2).inf fun _ hx => hx.1
  -- along `D` the corner is invariant
  have hcorner : ∀ y ∈ B, Z ∩ D ⊆ y • Z := by
    intro y hy
    have hcut : IsCut (A ⊓ B) ((Z ∩ D) \ y • Z) := by
      refine ⟨fun c hc w => ?_, fun w w' => ?_⟩
      · simp only [mem_sdiff, mem_inter_iff, mem_smul_set_iff_inv_smul_mem]
        rw [h.isCut.smul_mem hc.1, h'.isCut.smul_mem hc.2, smul_smul,
          ((hcomm y hy c hc).inv_left).eq, mul_smul, h.isCut.smul_mem hc.1]
      obtain ⟨T, hT⟩ := hD w w'
      have hpart : ∀ u, CosetFinite (A ⊓ B)
          (⋃ f ∈ T, {g | g * f⁻¹ ∈ {x | x ∈ B ∧
            ¬(x • f • u ∈ Z ↔ x • (y⁻¹ * f) • u ∈ Z)}}) :=
        fun u => CosetFinite.biUnion T fun f _ => (hBZ _ _).mul_right f
      refine ((hpart w).union ((hpart w').union ((hAD w w').union
        ((hAD w w').mul_left (hcomm y hy))))).mono fun g hg => ?_
      simp only [mem_sdiff, mem_inter_iff, mem_smul_set_iff_inv_smul_mem] at hg
      by_cases hsep : g • w ∈ D ↔ g • w' ∈ D
      · have hgD : g • w ∈ D := by_contra fun hn => hg (by simp [hn, ← hsep])
        by_cases hsZ : g • w ∈ Z ↔ g • w' ∈ Z
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
          · simp only [mul_smul]
            exact fun e => hg (by simp [hgD, hsep.1 hgD, hsZ, e])
          · show (y⁻¹ * g) • w ∈ D
            rw [mul_smul, h'.isCut.smul_mem (B.inv_mem hy)]
            exact hgD
        · exact Or.inr (Or.inr (Or.inl ⟨hsZ, hgD⟩))
      · obtain ⟨f, hf, hgf⟩ := hT g hsep
        have key : ∀ u, (g • u ∈ Z ∧ y⁻¹ • g • u ∉ Z) →
            g ∈ ⋃ f ∈ T, {g | g * f⁻¹ ∈ {x | x ∈ B ∧
              ¬(x • f • u ∈ Z ↔ x • (y⁻¹ * f) • u ∈ Z)}} := by
          intro u hu
          refine mem_iUnion₂.2 ⟨f, hf, hgf, fun e => hu.2 ?_⟩
          have he := e.1 (by rw [smul_smul, inv_mul_cancel_right]; exact hu.1)
          rwa [smul_smul, ← mul_assoc,
            ((F'.commute (B.inv_mem hy) hgf).symm.eq : g * f⁻¹ * y⁻¹ = y⁻¹ * (g * f⁻¹)),
            mul_assoc, inv_mul_cancel_right, mul_smul] at he
        by_cases hw : g • w ∈ Z ∧ y⁻¹ • g • w ∉ Z
        · exact Or.inl (key w hw)
        · refine Or.inr (Or.inl (key w' ?_))
          by_contra hw'
          exact hg (iff_of_false (fun e => hw ⟨e.1.1, e.2⟩) fun e => hw' ⟨e.1.1, e.2⟩)
    rcases hP.eq_empty_or_univ (A ⊓ B) _ hcut with he | he
    · exact sdiff_eq_empty.1 he
    · exact absurd (univ_subset_iff.1 fun w _ => ((he.ge (mem_univ w)).1).2) h'.ne_univ
  have hinv : ∀ y ∈ B, ∀ w, w ∈ Z ∩ D → y • w ∈ Z ∩ D := fun y hy w hw => by
    refine ⟨?_, (h'.isCut.smul_mem hy w).2 hw.2⟩
    simpa [mem_smul_set_iff_inv_smul_mem] using hcorner y⁻¹ (B.inv_mem hy) hw
  by_cases hne : (Z ∩ D).Nonempty
  · have hcutB : IsCut B (Z ∩ D) := by
      refine ⟨fun y hy w => ⟨fun hw => by simpa using hinv y⁻¹ (B.inv_mem hy) _ hw,
        hinv y hy w⟩, fun w w' => ?_⟩
      refine ((hD w w').union (((hAD w w').union (hAD w' w)).le inf_le_right)).mono fun g hg => ?_
      simp only [mem_inter_iff] at hg
      by_cases hsep : g • w ∈ D ↔ g • w' ∈ D
      · refine Or.inr ?_
        by_cases hgD : g • w ∈ D
        · exact Or.inl ⟨fun e => hg (by simp [e, hgD, hsep.1 hgD]), hgD⟩
        · exact absurd (by simp [hgD, ← hsep]) hg
      · exact Or.inl hsep
    obtain ⟨e⟩ := F'.nonempty_mulEquiv
    rcases hP.eq_or_eq_compl B e D (Z ∩ D) h'.isCut hcutB h'.nonempty h'.ne_univ hne
      (fun e => h'.ne_univ (univ_subset_iff.1 (e.ge.trans inter_subset_right))) with he | he
    · exact Or.inl fun w hw => (he.ge hw).1
    · obtain ⟨w, hw⟩ := hne
      exact absurd hw.2 (he.le hw)
  · exact Or.inr fun w hw hwZ => hne ⟨w, hwZ, hw⟩

/-- A plane that is met by another in finitely many cosets on one side does not cross it. -/
theorem not_crosses (h : IsPlane A Z) (h' : IsPlane B D) [IsCyclic ↥(A ⊓ B)]
    (havoid : ∀ w, CosetFinite (A ⊓ B) {x | x ∈ A ∧ x • w ∈ D}) : ¬ Crosses Z D := by
  intro hX
  rcases h.subset_or_subset_compl hP h' havoid with hs | hs
  · obtain ⟨w, hw⟩ := hX.2.2.1
    exact hw.2 (hs hw.1)
  · obtain ⟨w, hw⟩ := hX.1
    exact hs hw.2 hw.1

/-- The groups of crossing planes meet in a cyclic group on the first axis of a frame of each,
whose two ends lie on different sides of the other plane. -/
theorem exists_frame_of_crosses (h : IsPlane A Z) (h' : IsPlane B D) (hX : Crosses Z D) :
    ∃ (F : Frame A) (m : ℤ), m ≠ 0 ∧ F.a ^ m ∈ A ⊓ B ∧ A ⊓ B ≤ Subgroup.zpowers F.a ∧
      F.EndIn D ∧ F.flip.EndIn Dᶜ := by
  obtain ⟨F₀⟩ := h.frame
  obtain ⟨e⟩ := F₀.nonempty_mulEquiv
  rcases exists_frame_or_relIndex_ne_zero e (inf_le_left : A ⊓ B ≤ A) with ⟨F, hF⟩ | hi
  swap
  · rcases h.eq_or_eq_compl hP h' hi with e | e
    exacts [absurd e hX.ne_compl.1, absurd e hX.ne_compl.2]
  have hcyc : IsCyclic ↥(A ⊓ B) :=
    isCyclic_of_injective (Subgroup.inclusion hF) (Subgroup.inclusion_injective hF)
  have key : ∀ {D : Set W}, IsPlane B D → Crosses Z D →
      (∀ w, CosetFinite (A ⊓ B) {x | x ∈ A ∧ x • w ∈ D}) → False := fun hD' hX' hav =>
    h.not_crosses hP hD' hav hX'
  by_cases hC : A ⊓ B = ⊥
  · have hbot : ∀ F : Frame A, A ⊓ B ≤ Subgroup.zpowers F.a := fun F => hC ▸ bot_le
    have hW : Nonempty W := ⟨h.nonempty.some⟩
    have hpair : ∀ F' : Frame A, ∀ E : Set W, F'.EndIn E → IsCut B E → F'.swap.EndIn E := by
      intro F' E hE hEc
      refine (F'.swap.endIn_or_endIn_compl hEc (hbot _)).resolve_right fun hc => ?_
      obtain ⟨w⟩ := hW
      obtain ⟨N, hN⟩ := hE w
      obtain ⟨M, hM⟩ := hc w
      exact hM N M le_rfl (by rw [F'.swap_elt]; exact hN M N le_rfl)
    exfalso
    have hflip : ∀ {E : Set W}, IsCut B E → F.EndIn E → F.flip.EndIn E := by
      intro E hEc hE
      have h1 := hpair F E hE hEc
      refine (F.flip.endIn_or_endIn_compl hEc (hbot _)).resolve_right fun hc => ?_
      obtain ⟨w⟩ := hW
      obtain ⟨N, hN⟩ := h1 w
      obtain ⟨M, hM⟩ := hc w
      exact hM N M le_rfl (by simpa [Frame.flip_elt, Frame.swap_elt] using hN (-M) N le_rfl)
    have hsflip : ∀ {E : Set W}, IsCut B E → F.flip.EndIn E → F.swap.flip.EndIn E := by
      intro E hEc hE
      refine (F.swap.flip.endIn_or_endIn_compl hEc (hbot _)).resolve_right fun hc => ?_
      obtain ⟨w⟩ := hW
      obtain ⟨N, hN⟩ := hE w
      obtain ⟨M, hM⟩ := hc w
      exact hM (-N) M le_rfl (by simpa [Frame.flip_elt, Frame.swap_elt] using hN (-M) N le_rfl)
    rcases F.endIn_or_endIn_compl h'.isCut (hbot F) with hE | hE
    · have hf := hflip h'.isCut hE
      exact key h'.compl hX.compl_right fun w => hC ▸ F.cosetFinite_bot_of_endIn
        (by simpa using hE) (by simpa using hf) (by simpa using hpair F D hE h'.isCut)
        (by simpa using hsflip h'.isCut hf) w
    · have hf := hflip h'.compl.isCut hE
      exact key h' hX fun w => hC ▸ F.cosetFinite_bot_of_endIn hE hf
        (hpair F _ hE h'.compl.isCut) (hsflip h'.compl.isCut hf) w
  obtain ⟨c, hc, hc1⟩ := (Subgroup.bot_or_exists_ne_one (A ⊓ B)).resolve_left hC
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hF hc)
  have hm : m ≠ 0 := fun h0 => hc1 (by rw [h0, zpow_zero])
  have hFf : A ⊓ B ≤ Subgroup.zpowers F.flip.a := hF
  rcases F.endIn_or_endIn_compl h'.isCut hF with h1 | h1 <;>
    rcases F.flip.endIn_or_endIn_compl h'.isCut hFf with h2 | h2
  · exact (key h'.compl hX.compl_right fun w => F.cosetFinite_of_endIn hm hc (by simpa using h1)
      (by simpa using h2) w).elim
  · exact ⟨F, m, hm, hc, hF, h1, h2⟩
  · refine ⟨F.flip, m, hm, hc, hFf, h2, ?_⟩
    have : F.flip.flip.EndIn Dᶜ := fun w => (h1 w).imp fun N hN i j hj => by
      simpa [Frame.flip_elt] using hN i j hj
    exact this
  · exact (key h' hX fun w => F.cosetFinite_of_endIn hm hc h1 h2 w).elim

end IsPlane

end TorusTheorem
