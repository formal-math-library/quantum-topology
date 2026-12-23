/-
Starring a face with one tetrahedron over it in a list of tetrahedra.
-/
import Canon.Lemmas.Triangulation.StellarSubdivision
import Canon.Manifold3.SphereRecognition

/-!
# Starring a lone face of a list

A lone face is three labels with one tetrahedron over them.  Starring it at a new label cuts that
tetrahedron into three; the space stays, and so do the other lone faces.

## Main definitions and results

* `LowDimensionalTopology.labelFace`, `LowDimensionalTopology.IsLoneFace`, `LowDimensionalTopology.starList`.
* `LowDimensionalTopology.exists_star`: the homeomorphism and where it carries faces.
-/

open Set Topology AbstractSimplicialComplex
open Manifold3 (tetrahedraSpace IsTetrahedronList)

noncomputable section

namespace LowDimensionalTopology

/-- The face on given labels in the coordinates of the labels `0, …, n`. -/
def labelFace (n : ℕ) (s : Finset ℕ) : Set (Fin (n + 1) → ℝ) :=
  closedFace (Finset.univ.filter fun v : Fin (n + 1) => (v : ℕ) ∈ s)

theorem mem_labelFace {n : ℕ} {s : Finset ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ labelFace n s ↔ x ∈ stdSimplex ℝ (Fin (n + 1)) ∧
      ∀ v : Fin (n + 1), (v : ℕ) ∉ s → x v = 0 := by
  simp [labelFace, closedFace]

theorem labelFace_mono {n : ℕ} {s t : Finset ℕ} (h : s ⊆ t) : labelFace n s ⊆ labelFace n t :=
  fun _ hx => mem_labelFace.2
    ⟨(mem_labelFace.1 hx).1, fun v hv => (mem_labelFace.1 hx).2 v fun hvs => hv (h hvs)⟩

/-- The space of a list is the union of the faces on its members. -/
theorem mem_tetrahedraSpace_iff_labelFace {P : ℕ × List (List ℕ)} {x : Fin (P.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace P ↔ ∃ M ∈ P.2, x ∈ labelFace P.1 M.toFinset := by
  simp [tetrahedraSpace, labelFace]

/-- Three labels with one tetrahedron over them, its fourth label given. -/
structure IsLoneFace (P : ℕ × List (List ℕ)) (f : Finset ℕ) (w : ℕ) : Prop where
  card_eq : f.card = 3
  notMem : w ∉ f
  exists_member : ∃ M ∈ P.2, M.toFinset = insert w f
  member_eq : ∀ M ∈ P.2, f ⊆ M.toFinset → M.toFinset = insert w f

variable {P : ℕ × List (List ℕ)} {f g : Finset ℕ} {w w' : ℕ}

theorem IsLoneFace.label_le (hP : IsTetrahedronList P) (hf : IsLoneFace P f w) {v : ℕ}
    (hv : v ∈ insert w f) : 1 ≤ v ∧ v ≤ P.1 := by
  obtain ⟨M, hM, he⟩ := hf.exists_member
  exact (hP M hM).2.2 v (List.mem_toFinset.1 (he ▸ hv))

theorem IsLoneFace.le_of_mem (hP : IsTetrahedronList P) (hf : IsLoneFace P f w) {v : ℕ}
    (hv : v ∈ f) : v ≤ P.1 :=
  (hf.label_le hP (Finset.mem_insert_of_mem hv)).2

/-- The list with the tetrahedron over a lone face cut at a new label in that face. -/
def starList (P : ℕ × List (List ℕ)) (f : Finset ℕ) (w : ℕ) : ℕ × List (List ℕ) :=
  (P.1 + 1, P.2.flatMap fun M => if f ⊆ M.toFinset then
    f.toList.map fun a => (P.1 + 1) :: w :: (f.erase a).toList else [M])

/-- The members of the starred list. -/
theorem mem_starList {M' : List ℕ} : M' ∈ (starList P f w).2 ↔
    (M' ∈ P.2 ∧ ¬ f ⊆ M'.toFinset) ∨ (∃ M ∈ P.2, f ⊆ M.toFinset) ∧
      ∃ a ∈ f, M' = (P.1 + 1) :: w :: (f.erase a).toList := by
  simp only [starList, List.mem_flatMap]
  constructor
  · rintro ⟨M, hM, hM'⟩
    split_ifs at hM' with h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hM'
      exact Or.inr ⟨⟨M, hM, h⟩, a, Finset.mem_toList.1 ha, rfl⟩
    · rw [List.mem_singleton.1 hM']
      exact Or.inl ⟨hM, h⟩
  · rintro (⟨hM, h⟩ | ⟨⟨M, hM, h⟩, a, ha, rfl⟩)
    · exact ⟨M', hM, by simp [h]⟩
    · refine ⟨M, hM, ?_⟩
      rw [if_pos h]
      exact List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩

theorem toFinset_starMember (a : ℕ) :
    ((P.1 + 1) :: w :: (f.erase a).toList).toFinset = insert (P.1 + 1) (insert w (f.erase a)) := by
  simp

variable (hP : IsTetrahedronList P) (hf : IsLoneFace P f w)
include hP hf

/-- The starred list is a list of tetrahedra. -/
theorem isTetrahedronList_starList : IsTetrahedronList (starList P f w) := by
  intro M' hM'
  rcases mem_starList.1 hM' with ⟨hM, -⟩ | ⟨-, a, ha, rfl⟩
  · obtain ⟨h4, hnd, hle⟩ := hP M' hM
    exact ⟨h4, hnd, fun v hv => ⟨(hle v hv).1, (hle v hv).2.trans (Nat.le_succ _)⟩⟩
  have hw := hf.label_le hP (Finset.mem_insert_self w f)
  have hle : ∀ v ∈ f.erase a, 1 ≤ v ∧ v ≤ P.1 := fun v hv =>
    hf.label_le hP (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv))
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · simp [Finset.card_erase_of_mem ha, hf.card_eq]
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, Finset.nodup_toList _⟩⟩
    · simp only [List.mem_cons, Finset.mem_toList, not_or]
      exact ⟨by omega, fun h => by have := (hle _ h).2; omega⟩
    · simp [hf.notMem]
  · simp only [List.mem_cons, Finset.mem_toList] at hv
    simp only [starList]
    rcases hv with rfl | rfl | hv
    · omega
    · omega
    · have := hle v hv
      omega

/-- The new faces are lone. -/
theorem isLoneFace_star {a : ℕ} (ha : a ∈ f) :
    IsLoneFace (starList P f w) (insert (P.1 + 1) (f.erase a)) w := by
  have hx : P.1 + 1 ∉ f := fun h => by have := hf.le_of_mem hP h; omega
  refine ⟨?_, ?_, ⟨_, mem_starList.2 (Or.inr ⟨?_, a, ha, rfl⟩), ?_⟩, fun M' hM' hsub => ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha, hf.card_eq]
  · have := (hf.label_le hP (Finset.mem_insert_self w f)).2
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨by omega, fun _ => hf.notMem⟩
  · obtain ⟨M, hM, he⟩ := hf.exists_member
    exact ⟨M, hM, he ▸ Finset.subset_insert _ _⟩
  · rw [toFinset_starMember, Finset.insert_comm]
  rcases mem_starList.1 hM' with ⟨hM, -⟩ | ⟨-, b, hb, rfl⟩
  · have := (hP M' hM).2.2 _ (List.mem_toFinset.1 (hsub (Finset.mem_insert_self _ _)))
    omega
  · rw [toFinset_starMember] at hsub ⊢
    have hab : a = b := by
      by_contra hne
      have h := hsub (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, hb⟩))
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        or_false] at h
      rcases h with h | h
      · exact hx (h ▸ hb)
      · exact hf.notMem (h ▸ hb)
    rw [hab, Finset.insert_comm]

omit hP in
/-- A member over a lone face other than the starred one and with the new label in it. -/
theorem eq_of_subset_starMember (hg : IsLoneFace P g w') (hx : P.1 + 1 ∉ g) {b : ℕ} (hb : b ∈ f)
    (hsub : g ⊆ insert (P.1 + 1) (insert w (f.erase b))) :
    g = insert w (f.erase b) ∧ insert w' g = insert w f := by
  have hsub' : g ⊆ insert w (f.erase b) := fun v hv =>
    (Finset.mem_insert.1 (hsub hv)).resolve_left fun h => hx (h ▸ hv)
  refine ⟨Finset.eq_of_subset_of_card_le hsub' ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hf.notMem (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hb, hf.card_eq, hg.card_eq]
  · obtain ⟨M, hM, he⟩ := hf.exists_member
    rw [← he, hg.member_eq M hM (he ▸ hsub'.trans
      (Finset.insert_subset_insert _ (Finset.erase_subset _ _)))]

/-- A lone face whose tetrahedron is not starred stays as it is. -/
theorem isLoneFace_star_same (hg : IsLoneFace P g w') (hfg : ¬ f ⊆ insert w' g) :
    IsLoneFace (starList P f w) g w' := by
  have hx : P.1 + 1 ∉ g := fun h => by have := hg.le_of_mem hP h; omega
  obtain ⟨M, hM, he⟩ := hg.exists_member
  refine ⟨hg.card_eq, hg.notMem, ⟨M, mem_starList.2 (Or.inl ⟨hM, he ▸ hfg⟩), he⟩,
    fun M' hM' hsub => ?_⟩
  rcases mem_starList.1 hM' with ⟨hM, -⟩ | ⟨-, b, hb, rfl⟩
  · exact hg.member_eq M' hM hsub
  · rw [toFinset_starMember] at hsub
    exact absurd ((eq_of_subset_starMember hf hg hx hb hsub).2 ▸ Finset.subset_insert _ _) hfg

/-- The other lone faces stay, with the old fourth label or the new one. -/
theorem exists_isLoneFace_star (hg : IsLoneFace P g w') (hgf : g ≠ f) :
    ∃ w'', IsLoneFace (starList P f w) g w'' ∧ (w'' = w' ∨ w'' = P.1 + 1) := by
  by_cases hfg : f ⊆ insert w' g
  swap
  · exact ⟨w', isLoneFace_star_same hP hf hg hfg, Or.inl rfl⟩
  have hx : P.1 + 1 ∉ g := fun h => by have := hg.le_of_mem hP h; omega
  obtain ⟨Mg, hMg, heg⟩ := hg.exists_member
  have he : insert w' g = insert w f := heg ▸ hf.member_eq Mg hMg (heg ▸ hfg)
  have hw'f : w' ∈ f := by
    by_contra h
    refine hgf (Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_).symm
    · exact ((Finset.mem_insert.1 (hfg hv)).resolve_left fun e => h (e ▸ hv))
    · rw [hf.card_eq, hg.card_eq]
  have hgeq : g = insert w (f.erase w') := by
    rw [← Finset.erase_insert hg.notMem, he, Finset.erase_insert_of_ne]
    rintro rfl
    exact hf.notMem hw'f
  refine ⟨P.1 + 1, ⟨hg.card_eq, hx, ⟨_, mem_starList.2
    (Or.inr ⟨⟨Mg, hMg, heg ▸ hfg⟩, w', hw'f, rfl⟩), ?_⟩, fun M' hM' hsub => ?_⟩, Or.inr rfl⟩
  · rw [toFinset_starMember, ← hgeq]
  rcases mem_starList.1 hM' with ⟨hM, hnf⟩ | ⟨-, b, hb, rfl⟩
  · exact absurd (hg.member_eq M' hM hsub ▸ hfg) hnf
  · rw [toFinset_starMember] at hsub ⊢
    rw [← (eq_of_subset_starMember hf hg hx hb hsub).1]

omit hP hf in
/-- A new member has its old labels in the starred tetrahedron. -/
theorem member_starList {M' : List ℕ} (hM' : M' ∈ (starList P f w).2) :
    M' ∈ P.2 ∨ M'.toFinset ⊆ insert (P.1 + 1) (insert w f) := by
  rcases mem_starList.1 hM' with ⟨hM, -⟩ | ⟨-, a, -, rfl⟩
  · exact Or.inl hM
  · rw [toFinset_starMember]
    exact Or.inr (Finset.insert_subset_insert _ (Finset.insert_subset_insert _
      (Finset.erase_subset _ _)))

/-- **The starred list has the same space.**  The homeomorphism keeps the faces on old labels and
carries the faces on the starred labels and the new one into the starred face. -/
theorem exists_star : ∃ h : tetrahedraSpace (starList P f w) ≃ₜ tetrahedraSpace P,
    (∀ p, ∀ s : Finset ℕ, P.1 + 1 ∉ s → p.1 ∈ labelFace (P.1 + 1) s →
      (h p).1 ∈ labelFace P.1 s) ∧
    ∀ p, ∀ s : Finset ℕ, s ⊆ insert (P.1 + 1) f → p.1 ∈ labelFace (P.1 + 1) s →
      (h p).1 ∈ labelFace P.1 f := by
  classical
  set F : Finset (Fin (P.1 + 1)) := Finset.univ.filter fun v => (v : ℕ) ∈ f with hFdef
  have hlift : ∀ a ∈ f, ∃ i ∈ F, (i : ℕ) = a := fun a ha =>
    ⟨⟨a, Nat.lt_succ_of_le (hf.le_of_mem hP ha)⟩, by simp [F, ha], rfl⟩
  have hne : F.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < f.card by rw [hf.card_eq]; omega)
    obtain ⟨i, hi, -⟩ := hlift a ha
    exact ⟨i, hi⟩
  have hcard : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne'
  -- where the map goes
  have hsimp : ∀ x : Fin (P.1 + 1 + 1) → ℝ, x ∈ stdSimplex ℝ (Fin (P.1 + 1 + 1)) →
      stellarMap F x ∈ stdSimplex ℝ (Fin (P.1 + 1)) := fun x hx => by
    refine ⟨fun i => ?_, ?_⟩
    · unfold stellarMap
      split_ifs
      · exact add_nonneg (hx.1 _) (div_nonneg (hx.1 _) (Nat.cast_nonneg _))
      · simpa using hx.1 _
    · simp only [stellarMap, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
      rw [← Fin.sum_univ_castSucc]
      exact hx.2
  have hmem : ∀ x : Fin (P.1 + 1 + 1) → ℝ, ∀ s t : Finset ℕ, x ∈ labelFace (P.1 + 1) s →
      (∀ v ∈ s, v ≠ P.1 + 1 → v ∈ t) → (P.1 + 1 ∈ s → f ⊆ t) →
        stellarMap F x ∈ labelFace P.1 t := fun x s t hx hst hft => by
    refine mem_labelFace.2 ⟨hsimp x (mem_labelFace.1 hx).1, fun v hv => ?_⟩
    have h1 : x v.castSucc = 0 := (mem_labelFace.1 hx).2 _ fun hvs =>
      hv (hst _ hvs (by omega))
    simp only [stellarMap, h1, zero_add]
    split_ifs with hvF
    · rw [(mem_labelFace.1 hx).2 (Fin.last _) fun hl => hv (hft hl (by simpa [F] using hvF)),
        zero_div]
    · rfl
  have hfwd : ∀ x ∈ tetrahedraSpace (starList P f w), stellarMap F x ∈ tetrahedraSpace P ∧
      F.inf' hne (fun i => x i.castSucc) = 0 := fun x hx => by
    obtain ⟨M', hM', hxM⟩ := mem_tetrahedraSpace_iff_labelFace.1 hx
    have hinf : ∀ a ∈ f, a ∉ M'.toFinset → F.inf' hne (fun i => x i.castSucc) = 0 :=
      fun a ha hna => by
        obtain ⟨i, hi, rfl⟩ := hlift a ha
        refine le_antisymm ((Finset.inf'_le _ hi).trans_eq ((mem_labelFace.1 hxM).2 _ ?_))
          ((Finset.le_inf'_iff hne _).2 fun j _ => (mem_labelFace.1 hxM).1.1 _)
        simpa using hna
    rcases mem_starList.1 hM' with ⟨hM, hnf⟩ | ⟨⟨M, hM, hfM⟩, a, ha, rfl⟩
    · obtain ⟨a, ha, hna⟩ := Finset.not_subset.1 hnf
      refine ⟨mem_tetrahedraSpace_iff_labelFace.2 ⟨M', hM, hmem x _ _ hxM (fun v hv _ => hv)
        fun h => ?_⟩, hinf a ha hna⟩
      have := (hP M' hM).2.2 _ (List.mem_toFinset.1 h)
      omega
    · refine ⟨mem_tetrahedraSpace_iff_labelFace.2 ⟨M, hM, ?_⟩, hinf a ha ?_⟩
      · rw [hf.member_eq M hM hfM]
        refine hmem x _ _ hxM (fun v hv hne' => ?_) fun _ => Finset.subset_insert _ _
        rw [toFinset_starMember] at hv
        exact Finset.insert_subset_insert _ (Finset.erase_subset _ _)
          ((Finset.mem_insert.1 hv).resolve_left hne')
      · rw [toFinset_starMember]
        have hax : a ≠ P.1 + 1 := fun h => by have := hf.le_of_mem hP ha; omega
        simp [hax, show a ≠ w from fun h => hf.notMem (h ▸ ha)]
  have hback : ∀ y ∈ tetrahedraSpace P,
      stellarInv F hne y ∈ tetrahedraSpace (starList P f w) := fun y hy => by
    obtain ⟨M, hM, hyM⟩ := mem_tetrahedraSpace_iff_labelFace.1 hy
    obtain ⟨⟨hy0, hy1⟩, hysupp⟩ := mem_labelFace.1 hyM
    have hm0 : 0 ≤ F.inf' hne y := (Finset.le_inf'_iff hne _).2 fun i _ => hy0 i
    obtain ⟨i₀, hi₀, him⟩ := Finset.exists_mem_eq_inf' hne y
    have hin : stellarInv F hne y ∈ stdSimplex ℝ (Fin (P.1 + 1 + 1)) := by
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [stellarInv, Fin.snoc_last]
          exact mul_nonneg (Nat.cast_nonneg _) hm0
        · simp only [stellarInv, Fin.snoc_castSucc]
          split_ifs with hi
          · exact sub_nonneg.2 (Finset.inf'_le y hi)
          · simpa using hy0 i
      · rw [Fin.sum_univ_castSucc]
        simp only [stellarInv, Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_sub_distrib,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hy1]
        ring
    refine mem_tetrahedraSpace_iff_labelFace.2 ?_
    by_cases hfM : f ⊆ M.toFinset
    · have ha : (i₀ : ℕ) ∈ f := (Finset.mem_filter.1 hi₀).2
      refine ⟨_, mem_starList.2 (Or.inr ⟨⟨M, hM, hfM⟩, i₀, ha, rfl⟩), ?_⟩
      rw [toFinset_starMember]
      show _ ∈ labelFace (P.1 + 1) _
      refine mem_labelFace.2 ⟨hin, fun j => ?_⟩
      refine Fin.lastCases (fun h => ?_) (fun i h => ?_) j
      · exact absurd (by simp) h
      · simp only [Finset.mem_insert, Finset.mem_erase, Fin.val_castSucc, not_or, not_and] at h
        simp only [stellarInv, Fin.snoc_castSucc]
        split_ifs with hi
        · have hii : i = i₀ := by
            by_contra hne'
            exact h.2.2 (fun e => hne' (Fin.ext e)) (Finset.mem_filter.1 hi).2
          rw [hii, him, sub_self]
        · rw [sub_zero]
          refine hysupp i fun hiM => ?_
          rw [hf.member_eq M hM hfM, Finset.mem_insert] at hiM
          exact hi (by simpa [F] using hiM.resolve_left h.2.1)
    · obtain ⟨a, ha, hna⟩ := Finset.not_subset.1 hfM
      obtain ⟨i, hi, rfl⟩ := hlift a ha
      have hm : F.inf' hne y = 0 :=
        le_antisymm ((Finset.inf'_le y hi).trans_eq (hysupp i hna)) hm0
      refine ⟨M, mem_starList.2 (Or.inl ⟨hM, hfM⟩), ?_⟩
      show _ ∈ labelFace (P.1 + 1) _
      refine mem_labelFace.2 ⟨hin, fun j => ?_⟩
      refine Fin.lastCases (fun _ => ?_) (fun i h => ?_) j
      · simp only [stellarInv, Fin.snoc_last, hm, mul_zero]
      · simp only [stellarInv, Fin.snoc_castSucc, hm, ite_self, sub_zero]
        exact hysupp i (by simpa using h)
  refine ⟨{ toFun := fun x => ⟨stellarMap F x.1, (hfwd x.1 x.2).1⟩
            invFun := fun y => ⟨stellarInv F hne y.1, hback y.1 y.2⟩
            left_inv := fun x => Subtype.ext (stellarInv_stellarMap F hne _ (hfwd x.1 x.2).2)
            right_inv := fun y => Subtype.ext (stellarMap_stellarInv F hne _)
            continuous_toFun := ((continuous_stellarMap F).comp
              continuous_subtype_val).subtype_mk _
            continuous_invFun := ((continuous_stellarInv F hne).comp
              continuous_subtype_val).subtype_mk _ }, ?_, ?_⟩
  · exact fun p s hs hp => hmem p.1 s s hp (fun v hv _ => hv) fun h => absurd h hs
  · exact fun p s hs hp => hmem p.1 s f hp
      (fun v hv hne' => (Finset.mem_insert.1 (hs hv)).resolve_left hne') fun _ => subset_rfl

end LowDimensionalTopology
