/-
The rows of the capping resolution: faces bijective on homology give the base group's homology.
-/
import Canon.Lemmas.StableMappingClass.Closing.Descent
import Canon.Lemmas.StableMappingClass.Closing.Excision.Trivial
import Canon.Lemmas.StableMappingClass.GroupHomology.CycleLift
import Canon.Lemmas.StableMappingClass.Stability.Step

/-!
# The rows of a capping resolution

If the faces of a capping system with excision induce one bijection on `H_q` for all `q < n` and
the two faces of the lowest level agree on `H_n`, then the projection of `G 0` to `Q` is a
bijection on `H_n` (`bijective_trivialMap_π`).  In the total complex a cycle of degree `n` is
pushed down to level zero one level at a time, as the rows are `0, bijection, 0, bijection, …`.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp CategoryTheory GroupStability

variable {G H : Type} [Group G] [Group H]

/-- The map of integral chains of one degree. -/
abbrev trivDegMap (f : G →* H) (j : ℕ) : TrivDeg G j →+ TrivDeg H j :=
  chainMapDeg f (AddMonoidHom.id ℤ) j

/-- An integral chain is a cycle. -/
abbrev IsCyc {j : ℕ} (v : TrivDeg G j) : Prop :=
  (Chains (trivCx G)).d ((chainsLadder (trivCx G)).inc j v) = 0

/-- An integral chain is a boundary. -/
abbrev IsBdry {j : ℕ} (v : TrivDeg G j) : Prop := ∃ u, bdry (trivCx G) j u = v

/-- The differential of a chain of positive degree is its boundary. -/
theorem chains_d_inc_succ (j : ℕ) (v : TrivDeg G (j + 1)) :
    (Chains (trivCx G)).d ((chainsLadder (trivCx G)).inc (j + 1) v) =
      (chainsLadder (trivCx G)).inc j (bdry (trivCx G) j v) := by
  rw [Ladder.tot_d_inc_succ, trivCx_level_d, smul_zero, map_zero, zero_add]

/-- The cycles of positive degree. -/
theorem isCyc_succ_iff {j : ℕ} (v : TrivDeg G (j + 1)) :
    IsCyc v ↔ bdry (trivCx G) j v = 0 := by
  rw [IsCyc, chains_d_inc_succ]
  exact map_eq_zero_iff _ (DirectSum.of_injective j)

/-- Chains of degree zero are cycles. -/
theorem isCyc_zero (v : TrivDeg G 0) : IsCyc v := by
  rw [IsCyc, Ladder.tot_d_inc_zero, trivCx_level_d, map_zero]

/-- A chain is a cycle of the total complex exactly when it is the inclusion of one. -/
theorem isCyc_iff_exists_iCycles {j : ℕ} (v : TrivDeg G j) :
    IsCyc v ↔ ∃ z, groupHomology.iCycles (Rep.trivial ℤ G ℤ) j z = v := by
  rcases j with _ | j
  · have h0 : (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).d 0 0 v = 0 := by
      rw [HomologicalComplex.shape _ 0 0 (by simp)]
      rfl
    exact ⟨fun _ => ⟨groupHomology.cyclesMk (A := Rep.trivial ℤ G ℤ) 0 0 (by simp) v h0,
      groupHomology.iCycles_mk (A := Rep.trivial ℤ G ℤ) (by simp) v h0⟩, fun _ => isCyc_zero v⟩
  · rw [isCyc_succ_iff]
    constructor
    · intro h
      exact exists_iCycles_eq j ((inhomogeneousChains_d_triv j v).trans h)
    · rintro ⟨z, rfl⟩
      exact (inhomogeneousChains_d_triv j _).symm.trans (d_iCycles_apply j z)

/-- A class vanishes exactly when its chain is a boundary. -/
theorem π_eq_zero_iff_isBdry {j : ℕ} (z : groupHomology.cycles (Rep.trivial ℤ G ℤ) j) :
    groupHomology.π (Rep.trivial ℤ G ℤ) j z = 0 ↔
      IsBdry (groupHomology.iCycles (Rep.trivial ℤ G ℤ) j z : TrivDeg G j) := by
  refine (homologyπ_eq_zero_iff_exists_d j z).trans (exists_congr fun u => ?_)
  exact ⟨fun h => (inhomogeneousChains_d_triv j u).symm.trans h,
    fun h => (inhomogeneousChains_d_triv j u).trans h⟩

/-- Every class has a cycle. -/
theorem π_surjective (j : ℕ) :
    Function.Surjective (groupHomology.π (Rep.trivial ℤ G ℤ) j) :=
  (ModuleCat.epi_iff_surjective
    ((groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).homologyπ j)).1 inferInstance

/-- The chain of the image of a cycle. -/
theorem iCycles_cyclesMap_trivial (f : G →* H) (j : ℕ)
    (z : groupHomology.cycles (Rep.trivial ℤ G ℤ) j) :
    groupHomology.iCycles (Rep.trivial ℤ H ℤ) j (groupHomology.cyclesMap f (trivialHom f) j z) =
      trivDegMap f j (groupHomology.iCycles (Rep.trivial ℤ G ℤ) j z) := by
  refine (iCycles_cyclesMap (groupHomology.chainsMap f (trivialHom f)) j z).trans ?_
  generalize (groupHomology.inhomogeneousChains (Rep.trivial ℤ G ℤ)).iCycles j z = v
  change TrivDeg G j at v
  induction v using Finsupp.induction_linear with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b ha hb =>
      exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
  | single g m =>
    rw [trivDegMap, chainMapDeg_single]
    exact groupHomology.chainsMap_f_single (f := f) (φ := trivialHom f) j g m

/-- The image of a class. -/
theorem trivialMap_π (f : G →* H) (j : ℕ) (z : groupHomology.cycles (Rep.trivial ℤ G ℤ) j) :
    trivialMap f j (groupHomology.π (Rep.trivial ℤ G ℤ) j z) =
      groupHomology.π (Rep.trivial ℤ H ℤ) j (groupHomology.cyclesMap f (trivialHom f) j z) :=
  ConcreteCategory.congr_hom (groupHomology.π_map f (trivialHom f) j) z

/-- A map injective on homology reflects boundaries. -/
theorem isBdry_of_injective {j : ℕ} {f : G →* H} (hf : Function.Injective (trivialMap f j))
    {v : TrivDeg G j} (hv : IsCyc v) (h : IsBdry (trivDegMap f j v)) : IsBdry v := by
  obtain ⟨z, rfl⟩ := (isCyc_iff_exists_iCycles v).1 hv
  refine (π_eq_zero_iff_isBdry z).1 (hf ?_)
  rw [map_zero, trivialMap_π, π_eq_zero_iff_isBdry, iCycles_cyclesMap_trivial]
  exact h

/-- A map surjective on homology lifts cycles up to boundaries. -/
theorem exists_isBdry_sub_of_surjective {j : ℕ} {f : G →* H}
    (hf : Function.Surjective (trivialMap f j)) {v : TrivDeg H j} (hv : IsCyc v) :
    ∃ u : TrivDeg G j, IsCyc u ∧ IsBdry (v - trivDegMap f j u) := by
  obtain ⟨z, rfl⟩ := (isCyc_iff_exists_iCycles v).1 hv
  obtain ⟨c, hc⟩ := hf (groupHomology.π (Rep.trivial ℤ H ℤ) j z)
  obtain ⟨y, rfl⟩ := π_surjective j c
  refine ⟨groupHomology.iCycles (Rep.trivial ℤ G ℤ) j y,
    (isCyc_iff_exists_iCycles _).2 ⟨y, rfl⟩, ?_⟩
  have h0 : groupHomology.π (Rep.trivial ℤ H ℤ) j
      (z - groupHomology.cyclesMap f (trivialHom f) j y) = 0 := by
    rw [map_sub, ← trivialMap_π, hc, sub_self]
  have h1 := (π_eq_zero_iff_isBdry _).1 h0
  rw [map_sub] at h1
  rw [← iCycles_cyclesMap_trivial]
  exact h1

/-- Maps equal on homology differ by boundaries on cycles. -/
theorem isBdry_sub_of_eq {j : ℕ} {f f' : G →* H} (hf : trivialMap f j = trivialMap f' j)
    {v : TrivDeg G j} (hv : IsCyc v) : IsBdry (trivDegMap f j v - trivDegMap f' j v) := by
  obtain ⟨z, rfl⟩ := (isCyc_iff_exists_iCycles v).1 hv
  have h0 : groupHomology.π (Rep.trivial ℤ H ℤ) j (groupHomology.cyclesMap f (trivialHom f) j z -
      groupHomology.cyclesMap f' (trivialHom f') j z) = 0 := by
    rw [map_sub, ← trivialMap_π, ← trivialMap_π, hf, sub_self]
  have h1 := (π_eq_zero_iff_isBdry _).1 h0
  rw [map_sub] at h1
  rw [← iCycles_cyclesMap_trivial, ← iCycles_cyclesMap_trivial]
  exact h1

/-- Bijectivity on homology from chains. -/
theorem bijective_trivialMap_of_chains (f : G →* H) (j : ℕ)
    (hinj : ∀ v : TrivDeg G j, IsCyc v → IsBdry (trivDegMap f j v) → IsBdry v)
    (hsurj : ∀ v : TrivDeg H j, IsCyc v → ∃ u, IsCyc u ∧ IsBdry (v - trivDegMap f j u)) :
    Function.Bijective (trivialMap f j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := π_surjective j c
    rw [trivialMap_π, π_eq_zero_iff_isBdry, iCycles_cyclesMap_trivial] at hc
    exact (π_eq_zero_iff_isBdry z).2 (hinj _ ((isCyc_iff_exists_iCycles _).2 ⟨z, rfl⟩) hc)
  · obtain ⟨z, rfl⟩ := π_surjective j c
    obtain ⟨u, hu, hb⟩ := hsurj _ ((isCyc_iff_exists_iCycles _).2 ⟨z, rfl⟩)
    obtain ⟨y, rfl⟩ := (isCyc_iff_exists_iCycles u).1 hu
    refine ⟨groupHomology.π (Rep.trivial ℤ G ℤ) j y, ?_⟩
    rw [trivialMap_π, eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero_iff_isBdry, map_sub,
      iCycles_cyclesMap_trivial]
    exact hb

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The integral coefficients as a system. -/
abbrev intSys : CoeffSys S.base := S.const (trivCx Q)

/-- The alternating sum of the faces on integral chains of one degree. -/
def rowMap (p j : ℕ) : TrivDeg (S.G (p + 1)) j →+ TrivDeg (S.G p) j :=
  ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • trivDegMap (S.face p i) j

/-- The component of a differential in the total chains. -/
theorem intSys_d_apply (a : S.intSys.TotChains) (p j : ℕ) :
    (S.intSys.TotChains.d a) p j =
      ((-1 : ℤ) ^ p) • bdry (trivCx (S.G p)) j (a p (j + 1)) +
        S.rowMap p j (a (p + 1) j) := by
  change S.intSys.ladder.totD a p j = _
  rw [Ladder.totD_apply, DirectSum.add_apply, DirectSum.smul_apply]
  congr 1
  · refine congrArg _ ?_
    change (chainsLadder (trivCx (S.G p))).totD (a p) j = _
    rw [Ladder.totD_apply, trivCx_level_d, smul_zero, zero_add]
  · change (S.intSys.bdryFaces p).f (a (p + 1)) j = _
    rw [CoeffSys.bdryFaces_apply, DFinsupp.finsetSum_apply, rowMap, AddMonoidHom.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DirectSum.smul_apply, chains_apply]
    rfl

/-- An element at one place of the total chains. -/
def place (p j : ℕ) : TrivDeg (S.G p) j →+ S.intSys.TotChains.carrier :=
  (S.intSys.ladder.inc p).comp ((chainsLadder (trivCx (S.G p))).inc j)

/-- An element in its place. -/
theorem place_same (p j : ℕ) (v : TrivDeg (S.G p) j) : S.place p j v p j = v := by
  change (DirectSum.of (fun q => (S.intSys.ladder.V q : Type)) p _) p j = v
  rw [DirectSum.of_eq_same]
  exact DirectSum.of_eq_same _ _

/-- An element outside its place. -/
theorem place_ne {p j p' j' : ℕ} (v : TrivDeg (S.G p) j) (h : p' ≠ p ∨ j' ≠ j) :
    S.place p j v p' j' = 0 := by
  change (DirectSum.of (fun q => (S.intSys.ladder.V q : Type)) p _) p' j' = 0
  rcases eq_or_ne p' p with rfl | hp
  · rw [DirectSum.of_eq_same]
    exact DirectSum.of_eq_of_ne _ _ _ (h.resolve_left (fun h => h rfl))
  · rw [DirectSum.of_eq_of_ne _ _ _ hp]
    rfl

/-- The sum of alternating signs. -/
theorem sum_alternating (m : ℕ) :
    (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ))) = if Even m then 0 else 1 := by
  induction m with
  | zero => simp [Fin.sum_univ_two]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases h : Even m
    · simp [h, Nat.even_add_one, Even.neg_one_pow (show Even (m + 2) from h.add even_two)]
    · simp [h, Nat.even_add_one,
        Odd.neg_one_pow (show Odd (m + 2) from (Nat.not_even_iff_odd.1 h).add_even even_two)]

/-- With equal faces the alternating sum is zero or the first face, up to boundaries. -/
theorem isBdry_rowMap_sub {p j : ℕ}
    (heq : ∀ i, trivialMap (S.face p i) j = trivialMap (S.face p 0) j) {v : TrivDeg (S.G (p + 1)) j}
    (hv : IsCyc v) :
    IsBdry (S.rowMap p j v - (if Even p then (0 : ℤ) else 1) • trivDegMap (S.face p 0) j v) := by
  have h : ∀ i, IsBdry (trivDegMap (S.face p i) j v - trivDegMap (S.face p 0) j v) := fun i =>
    isBdry_sub_of_eq (heq i) hv
  choose u hu using h
  refine ⟨∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • u i, ?_⟩
  rw [map_sum, ← sum_alternating p, Finset.sum_smul, rowMap, AddMonoidHom.coe_finsetSum,
    Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hu, smul_sub]
  rfl

/-- **A cycle above level `r` moves down.**  If the differential of `a` vanishes in total degree
`N - 1` from level `r` on and the faces are one bijection on `H_j` for `j + r < N`, then `a`
changes by a boundary to an element with no component of degree `N` above level `r`. -/
theorem exists_push_down {N r : ℕ}
    (hbij : ∀ p j, j + r < N → Function.Bijective (trivialMap (S.face p 0) j))
    (heq : ∀ p j i, j + r < N → trivialMap (S.face p i) j = trivialMap (S.face p 0) j)
    (a : S.intSys.TotChains)
    (hd : ∀ p j, p + j + 1 = N → r ≤ p → (S.intSys.TotChains.d a) p j = 0) :
    ∃ c, ∀ p j, p + j = N → r < p → (a - S.intSys.TotChains.d c) p j = 0 := by
  suffices h : ∀ k, ∀ a : S.intSys.TotChains,
      (∀ p j, p + j + 1 = N → r ≤ p → (S.intSys.TotChains.d a) p j = 0) →
      (∀ p j, p + j = N → r + k < p → a p j = 0) →
      ∃ c, ∀ p j, p + j = N → r < p → (a - S.intSys.TotChains.d c) p j = 0 from
    h N a hd fun p j hp hlt => absurd hlt (by omega)
  intro k
  induction k with
  | zero => exact fun a _ hz => ⟨0, fun p j hp hlt => by
      rw [map_zero, sub_zero]; exact hz p j hp (by omega)⟩
  | succ k ih =>
    intro a hd hz
    by_cases hk : N < r + k + 1
    · exact ih a hd fun p j hp hlt => hz p j hp (by omega)
    obtain ⟨j, hj⟩ : ∃ j, r + k + 1 + j = N := ⟨N - (r + k + 1), by omega⟩
    have hcyc : IsCyc (a (r + k + 1) j : TrivDeg (S.G (r + k + 1)) j) := by
      rcases j with _ | j
      · exact isCyc_zero _
      · have h0 := hd (r + k + 1) j (by omega) (by omega)
        rw [intSys_d_apply, hz (r + k + 1 + 1) j (by omega) (by omega), map_zero, add_zero] at h0
        rw [isCyc_succ_iff]
        rcases neg_one_pow_eq_or ℤ (r + k + 1) with hs | hs <;> rw [hs] at h0
        · rwa [one_smul] at h0
        · rwa [neg_one_zsmul, neg_eq_zero] at h0
    have hrow : IsBdry (S.rowMap (r + k) j (a (r + k + 1) j)) := by
      have h0 := hd (r + k) j (by omega) (by omega)
      rw [intSys_d_apply] at h0
      refine ⟨-(((-1 : ℤ) ^ (r + k)) • a (r + k) (j + 1)), ?_⟩
      rw [map_neg, map_zsmul]
      exact (eq_neg_of_add_eq_zero_right h0).symm
    suffices h : ∃ u' : TrivDeg (S.G (r + k + 2)) j, IsCyc u' ∧
        IsBdry (a (r + k + 1) j - S.rowMap (r + k + 1) j u') by
      obtain ⟨u', hu', w, hw⟩ := h
      let c := S.place (r + k + 2) j u' +
        S.place (r + k + 1) (j + 1) (((-1 : ℤ) ^ (r + k + 1)) • w)
      have hnew : ∀ p i, p + i = N → r + k < p → (a - S.intSys.TotChains.d c) p i = 0 := by
        intro p i hp hlt
        rw [DFinsupp.sub_apply, DFinsupp.sub_apply, intSys_d_apply]
        rcases Nat.lt_or_ge (r + k + 1) p with hlt' | hle
        · rw [hz p i hp (by omega), zero_sub, neg_eq_zero]
          have h1 : bdry (trivCx (S.G p)) i (c p (i + 1)) = 0 := by
            simp only [c, DirectSum.add_apply]
            rw [S.place_ne _ (Or.inl (by omega) :
              p ≠ r + k + 1 ∨ i + 1 ≠ j + 1), add_zero]
            rcases eq_or_ne p (r + k + 2) with rfl | hne
            · obtain rfl : j = i + 1 := by omega
              rw [S.place_same]
              exact (isCyc_succ_iff _).1 hu'
            · rw [S.place_ne _ (Or.inl hne), map_zero]
          have h2 : (c (p + 1) i : TrivDeg (S.G (p + 1)) i) = 0 := by
            simp only [c, DirectSum.add_apply]
            rw [S.place_ne _ (Or.inl (by omega)), S.place_ne _ (Or.inl (by omega)), add_zero]
          rw [h1, h2, smul_zero, map_zero, add_zero]
        · obtain rfl : p = r + k + 1 := by omega
          obtain rfl : i = j := by omega
          have h1 : (c (r + k + 1) (i + 1) : TrivDeg (S.G (r + k + 1)) (i + 1)) =
              ((-1 : ℤ) ^ (r + k + 1)) • w := by
            simp only [c, DirectSum.add_apply]
            rw [S.place_ne _ (Or.inl (by omega)), S.place_same, zero_add]
          have h2 : (c (r + k + 1 + 1) i : TrivDeg (S.G (r + k + 2)) i) = u' := by
            simp only [c, DirectSum.add_apply]
            rw [S.place_same, S.place_ne _ (Or.inl (by omega)), add_zero]
          rw [h1, h2, map_zsmul, smul_smul, ← mul_pow, hw]
          simp
      have hdd : S.intSys.TotChains.d (a - S.intSys.TotChains.d c) = S.intSys.TotChains.d a := by
        rw [map_sub, Cx.d_d, sub_zero]
      obtain ⟨c', hz'⟩ := ih (a - S.intSys.TotChains.d c) (by rwa [hdd]) hnew
      exact ⟨c + c', fun p i hp hlt => by rw [map_add, ← sub_sub]; exact hz' p i hp hlt⟩
    by_cases heven : Even (r + k)
    · have hodd : ¬ Even (r + k + 1) := by simp [Nat.even_add_one, heven]
      obtain ⟨u', hu', w, hw⟩ :=
        exists_isBdry_sub_of_surjective (hbij (r + k + 1) j (by omega)).2 hcyc
      obtain ⟨w', hw'⟩ := S.isBdry_rowMap_sub (fun i => heq (r + k + 1) j i (by omega)) hu'
      refine ⟨u', hu', w - w', ?_⟩
      rw [map_sub, hw, hw', if_neg hodd, one_smul]
      abel
    · refine ⟨0, by simp [IsCyc], ?_⟩
      rw [map_zero, sub_zero]
      refine isBdry_of_injective (hbij (r + k) j (by omega)).1 hcyc ?_
      obtain ⟨w, hw⟩ := hrow
      obtain ⟨w', hw'⟩ := S.isBdry_rowMap_sub (fun i => heq (r + k) j i (by omega)) hcyc
      refine ⟨w - w', ?_⟩
      rw [map_sub, hw, hw', if_neg heven, one_smul, sub_sub_cancel]

/-- The augmentation of an element of level zero. -/
theorem augment_apply (a : S.intSys.TotChains) (j : ℕ) :
    ((S.augment (trivCx Q)).f a) j = trivDegMap (S.π 0) j (a 0 j) := by
  rw [augment, Ladder.aug_apply, chains_apply]
  rfl

/-- **The projection of `G 0` to the base is a bijection on `H_n`** if excision holds, the faces
are one bijection on `H_q` for `q < n` and the two lowest faces agree on `H_n`. -/
theorem bijective_trivialMap_π (hS : S.Excision) (n : ℕ)
    (hbij : ∀ p q, q < n → Function.Bijective (trivialMap (S.face p 0) q))
    (heq : ∀ p q i, q < n → trivialMap (S.face p i) q = trivialMap (S.face p 0) q)
    (htop : trivialMap (S.face 0 1) n = trivialMap (S.face 0 0) n) :
    Function.Bijective (trivialMap (S.π 0) n) := by
  have hA := S.augment_qis hS (1 : Q →* AddMonoid.End ℤ)
  refine bijective_trivialMap_of_chains _ _ (fun v hv ⟨y, hy⟩ => ?_) fun b hb => ?_
  · have hcyc : S.intSys.TotChains.d (S.place 0 n v) = 0 := by
      change S.intSys.ladder.tot.d (S.intSys.ladder.inc 0 _) = 0
      rw [Ladder.tot_d_inc_zero]
      exact (congrArg _ hv).trans (map_zero _)
    obtain ⟨a, ha⟩ := hA.injective (S.place 0 n v) hcyc
      ((chainsLadder (trivCx Q)).inc (n + 1) y) (by
        rw [chains_d_inc_succ, hy]
        refine DFinsupp.ext fun j => ?_
        rw [augment_apply]
        rcases eq_or_ne j n with rfl | hne
        · rw [S.place_same]
          exact DirectSum.of_eq_same _ _
        · rw [S.place_ne _ (Or.inr hne), map_zero]
          exact DirectSum.of_eq_of_ne _ _ _ hne)
    obtain ⟨c, hz⟩ := S.exists_push_down (N := n + 1) (r := 1)
      (fun p q hq => hbij p q (by omega)) (fun p q i hq => heq p q i (by omega)) a
      fun p j _ hp => by
        rw [ha, S.place_ne _ (Or.inl (by omega))]
    let a' := a - S.intSys.TotChains.d c
    have ha' : S.intSys.TotChains.d a' = S.place 0 n v := by
      rw [map_sub, Cx.d_d, sub_zero, ha]
    have h0 := congrArg (fun x => x 0 n) ha'
    simp only at h0
    rw [intSys_d_apply, S.place_same, pow_zero, one_smul] at h0
    have hc : IsCyc (a' 1 n : TrivDeg (S.G 1) n) := by
      rcases n with _ | n
      · exact isCyc_zero _
      · have h1 := congrArg (fun x => x 1 n) ha'
        simp only at h1
        rw [intSys_d_apply, hz 2 n (by omega) (by omega), map_zero, add_zero,
          S.place_ne _ (Or.inl (by omega))] at h1
        rw [isCyc_succ_iff]
        simpa using h1
    obtain ⟨w, hw⟩ := S.isBdry_rowMap_sub (p := 0) (fun i => by
      rcases i.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
      · rfl
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact htop) hc
    refine ⟨a' 0 (n + 1) + w, ?_⟩
    rw [map_add, hw]
    simpa using h0
  · obtain ⟨a, ha, w, hw⟩ := hA.surjective ((chainsLadder (trivCx Q)).inc n b) hb
    obtain ⟨c, hz⟩ := S.exists_push_down (N := n) (r := 0)
      (fun p q hq => hbij p q (by omega)) (fun p q i hq => heq p q i (by omega)) a
      fun p j _ _ => by rw [ha]; rfl
    let a' := a - S.intSys.TotChains.d c
    have ha' : S.intSys.TotChains.d a' = 0 := by rw [map_sub, Cx.d_d, sub_zero, ha]
    refine ⟨a' 0 n, ?_, ?_⟩
    · rcases n with _ | n
      · exact isCyc_zero _
      · have h1 := congrArg (fun x => x 0 n) ha'
        simp only at h1
        rw [intSys_d_apply, hz 1 n (by omega) (by omega), map_zero, add_zero, pow_zero,
          one_smul] at h1
        exact (isCyc_succ_iff _).2 h1
    · have h1 : (S.augment (trivCx Q)).f a' +
          (Chains (trivCx Q)).d (w + (S.augment (trivCx Q)).f c) =
          (chainsLadder (trivCx Q)).inc n b := by
        rw [← hw, map_sub, map_add, (S.augment (trivCx Q)).comm]
        abel
      refine ⟨(w + (S.augment (trivCx Q)).f c) (n + 1), ?_⟩
      have h2 := congrArg (fun x => x n) h1
      simp only at h2
      rw [DirectSum.add_apply, augment_apply,
        show (Chains (trivCx Q)).d _ = (chainsLadder (trivCx Q)).totD _ from rfl,
        Ladder.totD_apply, trivCx_level_d, smul_zero, zero_add] at h2
      rw [show ((chainsLadder (trivCx Q)).inc n b) n = b from DirectSum.of_eq_same _ _] at h2
      rw [← h2, add_sub_cancel_left]

end CappingSystem

end StableMappingClass.Closing
