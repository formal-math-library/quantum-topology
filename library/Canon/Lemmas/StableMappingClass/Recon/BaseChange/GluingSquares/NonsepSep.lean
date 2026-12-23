/-
A non-separating gluing and a separating one with one value.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Cut
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels

/-!
# The fibre product of non-separating and separating gluing

A curve with two marked points and two curves with one glue to the same curve only when the two
points lie on one side of the separating node: the curve of that side is then glued at them.

## Main results

* `StableMappingClass.Recon.IsGluingHomeomorph.exists_of_glueNonsep_eq_labelGlue`.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon.IsGluingHomeomorph

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) {g g' n g₁ n₁ g₂ n₂ : ℕ}
include he

/-- **A non-separating gluing and a separating one with one value.** -/
theorem exists_of_glueNonsep_eq_labelGlue (h : g' + 1 = g) {hg : g₁ + g₂ = g}
    {l : Fin n₁ ⊕ Fin n₂ ≃ Fin n} {x : M.space g' (n + 2)}
    {y : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hxy : M.glueNonsep (n := n) h x = labelGlue M hg l y) :
    (∃ (z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}) (hz : (z.1 : ℕ) + g₂ = g')
      (w : M.space (z.1 : ℕ) (n₁ + 2 + 1)),
        labelGlue M hz (addPairLeft l) (w, y.2) = x ∧ glueNonsepNew M (n := n₁) z.2 w = y.1) ∨
    ∃ (z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}) (hz : g₁ + (z.1 : ℕ) = g')
      (w : M.space (z.1 : ℕ) (n₂ + 2 + 1)),
        labelGlue M hz (addPairRight l) (y.1, w) = x ∧ glueNonsepNew M (n := n₂) z.2 w = y.2 := by
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨C, hx⟩ := exists_isPresentedIn (M := M) (e := e) x
  obtain ⟨a, ha⟩ : ∃ a, C.mark (Fin.last n).castSucc = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, C.mark (Fin.last (n + 1)) = b := ⟨_, rfl⟩
  let m : Fin n → C.carrier := fun j => C.mark j.castSucc.castSucc
  have hx' : IsPresentedIn M e x C.nodePairs
      (Fin.snoc (Fin.snoc m a : Fin (n + 1) → C.carrier) b) univ := hx.congr rfl (fun j => by
    induction j using Fin.lastCases with
    | last => simp [hb]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [ha]
      | cast j => simp [m]) rfl
  have hglue : IsPresentedIn M e (labelGlue M hg l (y₁, y₂)) (C.nodePairs ∪ {s(a, b)}) m univ :=
    hxy ▸ (he.presentedIn_glueNonsep hx' h).congr (by simp) (fun j => by simp) rfl
  obtain ⟨c, d, V, hs⟩ := he.exists_isSplitAt_of_labelGlue hglue
  have hab : s(a, b) ∉ C.nodePairs := fun hz => by
    simpa using hx'.mark_notMem hz (Fin.last (n + 1))
  -- the separating node is not the new pair
  have hne : s(c, d) ≠ s(a, b) := fun heq => by
    have hP : ∀ u v, s(u, v) ∈ C.nodePairs → (u ∈ V ↔ v ∈ V) := fun u v huv =>
      hs.mem_iff_mem ⟨.inl huv, fun hmem => hab (heq ▸ mem_singleton_iff.1 hmem ▸ huv)⟩
    exact hs.mem_snd.2 (hx'.mem_of_mem hs.fst.isOpen hs.snd.isOpen hP (mem_univ c) hs.mem_fst
      (mem_univ d))
  have hcd : s(c, d) ∈ C.nodePairs := hs.pair_mem.resolve_right hne
  have habV : a ∈ V ↔ b ∈ V := hs.mem_iff_mem ⟨.inr rfl, Ne.symm hne⟩
  have hP : ∀ u v, s(u, v) ∈ C.nodePairs \ {s(c, d)} → (u ∈ V ↔ v ∈ V) := fun u v huv =>
    hs.mem_iff_mem ⟨.inl huv.1, huv.2⟩
  have hP' : (C.nodePairs ∪ {s(a, b)}) \ {s(c, d)} = C.nodePairs \ {s(c, d)} ∪ {s(a, b)} := by
    rw [union_sdiff_distrib, sdiff_singleton_eq_self (s := {s(a, b)}) (by simpa using hne)]
  have hfst := hs.fst
  have hsnd := hs.snd
  rw [hP', union_inter_distrib_right] at hfst hsnd
  have hl₁ : ∀ i, m (l (Sum.inl i)) ∈ V := fun i => by
    simpa using hs.fst.mark_mem i.castSucc
  have hl₂ : ∀ i, m (l (Sum.inr i)) ∉ V := fun i hi => by
    have := hs.snd.mark_mem i.castSucc
    simp only [Fin.snoc_castSucc] at this
    exact this.2 hi
  by_cases haV : a ∈ V
  · have hbV := habV.1 haV
    obtain ⟨z, g₂', hz, w, y', hw, hwx⟩ := hx'.exists_isSplitAt he hcd (subset_univ V)
      hs.fst.isOpen hs.snd.isOpen hs.mem_fst hs.mem_snd.2 hP (addPairLeft l)
      (fun i => by
        induction i using Fin.lastCases with
        | last => simpa [addPairLeft_inl_last] using hbV
        | cast i =>
          induction i using Fin.lastCases with
          | last => simpa [addPairLeft_inl_castSucc_last] using haV
          | cast i => simpa [addPairLeft_inl_castSucc] using hl₁ i)
      (fun i => by simpa [addPairLeft_inr_apply] using hl₂ i)
    have hy₂ := hsnd.congr (P' := (C.nodePairs \ {s(c, d)}) ∩ (univ \ V).sym2) (by
      rw [singleton_inter_eq_empty.2 fun hh => hh.1.2 haV, union_empty])
      (m' := Fin.snoc (fun i => (Fin.snoc (Fin.snoc m a : Fin (n + 1) → C.carrier) b :
        Fin (n + 2) → C.carrier) (addPairLeft l (Sum.inr i))) d) (fun i => by
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp [addPairLeft_inr_apply]) rfl
    obtain rfl := hw.snd.genus_eq hy₂
    obtain rfl := hw.snd.eq hy₂
    refine .inl ⟨⟨⟨z, by omega⟩, show z + 1 = g₁ by omega⟩, hz, w, hwx, ?_⟩
    refine ((he.presentedIn_glueNonsep (he.presentedIn_relabel hw.fst
      (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))) _).congr ?_ (fun i => ?_)
      rfl).eq hfst
    · rw [inter_eq_left.2 (singleton_subset_iff.2 (mk_mem_sym2_iff.2 ⟨haV, hbV⟩))]
      simp [cycleIcc_symm_one, cycleIcc_symm_two, addPairLeft_inl_last,
        addPairLeft_inl_castSucc_last]
    · induction i using Fin.lastCases with
      | last => simp [cycleIcc_symm_zero]
      | cast i => simp [cycleIcc_symm_apply, addPairLeft_inl_castSucc]
  · have hbV : b ∉ V := fun hbV => haV (habV.2 hbV)
    obtain ⟨g₁', z, hz, y', w, hw, hwx⟩ := hx'.exists_isSplitAt he hcd (subset_univ V)
      hs.fst.isOpen hs.snd.isOpen hs.mem_fst hs.mem_snd.2 hP (addPairRight l)
      (fun i => by simpa [addPairRight_inl_apply] using hl₁ i)
      (fun i => by
        induction i using Fin.lastCases with
        | last => simpa [addPairRight_inr_last] using hbV
        | cast i =>
          induction i using Fin.lastCases with
          | last => simpa [addPairRight_inr_castSucc_last] using haV
          | cast i => simpa [addPairRight_inr_castSucc] using hl₂ i)
    have hy₁ := hfst.congr (P' := (C.nodePairs \ {s(c, d)}) ∩ V.sym2) (by
      rw [singleton_inter_eq_empty.2 fun hh => haV hh.1, union_empty])
      (m' := Fin.snoc (fun i => (Fin.snoc (Fin.snoc m a : Fin (n + 1) → C.carrier) b :
        Fin (n + 2) → C.carrier) (addPairRight l (Sum.inl i))) c) (fun i => by
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp [addPairRight_inl_apply]) rfl
    obtain rfl := hw.fst.genus_eq hy₁
    obtain rfl := hw.fst.eq hy₁
    refine .inr ⟨⟨⟨z, by omega⟩, show z + 1 = g₂ by omega⟩, hz, w, hwx, ?_⟩
    refine ((he.presentedIn_glueNonsep (he.presentedIn_relabel hw.snd
      (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))) _).congr ?_ (fun i => ?_)
      rfl).eq hsnd
    · rw [inter_eq_left.2 (show ({s(a, b)} : Set (Sym2 C.carrier)) ⊆ (univ \ V).sym2 from
        singleton_subset_iff.2 ⟨⟨mem_univ a, haV⟩, mem_univ b, hbV⟩)]
      simp [cycleIcc_symm_one, cycleIcc_symm_two, addPairRight_inr_last,
        addPairRight_inr_castSucc_last]
    · induction i using Fin.lastCases with
      | last => simp [cycleIcc_symm_zero]
      | cast i => simp [cycleIcc_symm_apply, addPairRight_inr_castSucc]

end StableMappingClass.Recon.IsGluingHomeomorph
