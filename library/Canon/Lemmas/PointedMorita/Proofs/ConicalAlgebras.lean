import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagSpheres
import Canon.Lemmas.PointedMorita.Proofs.ConicalNeighbourhoods
import Canon.Lemmas.PointedMorita.Proofs.StratifiedDiscs
import Canon.Lemmas.Topology.Conical.Components

/-!
# Constructible factorization algebras on the strata of a stratification

A stratification of `ℝⁿ` by hyperplanes perpendicular to the axes gives `ℝⁿ` the structure of a
stratified space: the strata are the differences of the flags of hyperplanes.  The factorization
algebras that are constructible for the stratification are the constructible factorization algebras
on this stratified space.

## Main definitions

* `FactorizationHomology.Stratification.stratum`: the strata.

## Main results

* `FactorizationHomology.Stratification.isFilteredStratification_copies`: several copies of `ℝⁿ` are
  a stratified space.
* `FactorizationHomology.Stratification.isConstructible_iff_isConstructibleFactorizationAlgebra`
-/

universe u

open TopologicalSpace HigherCat Set Topology

noncomputable section

namespace Topology

theorem le_flagDepth_iff {k n r : ℕ} {x : Fin n → ℝ} :
    r ≤ flagDepth k x ↔ r ≤ k ∧ ∀ d : Fin n, (d : ℕ) < r → x d = 0 :=
  ⟨fun h => ⟨h.trans (flagDepth_le k x), fun _ hd => apply_eq_zero_of_lt_flagDepth (hd.trans_le h)⟩,
    fun h => le_flagDepth h.1 h.2⟩

end Topology

namespace FactorizationHomology.Stratification

variable {n m : ℕ} (X : Stratification n m)

/-- The dimension `p` of the stratum of a point of `ℝⁿ`: the greatest number `j ≤ n` such that the
point lies on hyperplanes in each of the first `j` directions is `n - p`. -/
def stratum (x : ULift.{u} (Fin n → ℝ)) : ℕ :=
  n - Nat.findGreatest (fun j => ∀ d : Fin n, (d : ℕ) < j → x.down d ∈ X.marks d) n

variable {X}

theorem stratum_le_iff {x : ULift.{u} (Fin n → ℝ)} {p : ℕ} :
    X.stratum x ≤ p ↔ ∀ d : Fin n, (d : ℕ) < n - p → x.down d ∈ X.marks d := by
  let Q := fun j => ∀ d : Fin n, (d : ℕ) < j → x.down d ∈ X.marks d
  have h : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec (P := Q) (Nat.zero_le n) fun _ h =>
    absurd h (Nat.not_lt_zero _)
  exact tsub_le_iff_tsub_le.trans ⟨fun h' d hd => h d (hd.trans_le h'),
    fun h' => Nat.le_findGreatest (P := Q) (Nat.sub_le n p) h'⟩

variable {r : SegalGamma}

/-- An open subset of `ℝⁿ` in one of several copies. -/
def copyHomeomorph (i : Fin r) (D : Opens (ULift.{u} (Fin n → ℝ))) :
    (ULift.up ⁻¹' D : Set (Fin n → ℝ)) ≃ₜ copies.{u} {i} D where
  toFun v := ⟨(i, ⟨v⟩), rfl, v.2⟩
  invFun p := ⟨p.1.2.down, p.2.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A stratified disc, in one of several copies of `ℝⁿ`, is a basic neighbourhood of every point of
its smallest stratum. -/
theorem IsStratifiedDisc.isBasicNbhd {k : Fin (n + 1)} {D : Opens (ULift.{u} (Fin n → ℝ))}
    (hD : X.IsStratifiedDisc k D) {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    (hP : P (n - k) (FlagLink.{u} k) (linkStrata k)) (i : Fin r) {x : ULift.{u} (Fin n → ℝ)}
    (hx : x ∈ D) (hxk : X.stratum x ≤ n - k) :
    IsBasicNbhd P (fun p : Copies.{u} n r => X.stratum p.2) (copies {i} D) (i, x) := by
  obtain ⟨e, hDe, ht, -, -, he⟩ := hD
  let B : Opens (ULift.{u} (Fin n → ℝ)) := ⟨ULift.down ⁻¹' e.target, e.open_target.preimage
    continuous_uliftDown⟩
  have hB (y : ULift.{u} (Fin n → ℝ)) : y ∈ B ↔ ∀ d, (0 : ℝ) < y.down d ∧ y.down d < 1 := by
    show y.down ∈ e.target ↔ _
    rw [ht]
    exact mem_univ_pi
  obtain ⟨φ, hφ⟩ := exists_homeomorph_box hB (x := ⟨fun _ => 1 / 2⟩) ((hB _).2 fun d => by norm_num)
  let χ : e.target ≃ₜ B :=
    { toFun := fun v => ⟨⟨v⟩, v.2⟩
      invFun := fun y => ⟨y.1.down, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hy (y : ULift.{u} (Fin n → ℝ)) : y ∈ D ↔ y.down ∈ e.source := Set.ext_iff.1 hDe y
  let ψ : copies.{u} {i} D ≃ₜ (Fin n → ℝ) := (copyHomeomorph i D).symm.trans <|
    (Homeomorph.setCongr (Set.ext fun v => hy ⟨v⟩)).trans <|
      e.toHomeomorphSourceTarget.trans <| χ.trans φ
  have hψ (y) (d : Fin n) : ψ y d = 0 ↔ e y.1.2.down d = 1 / 2 := hφ _ d
  have he' (y : copies.{u} {i} D) {j : ℕ} (hj : j ≤ n) :
      (∀ d : Fin n, (d : ℕ) < j → y.1.2.down d ∈ X.marks d) ↔ j ≤ flagDepth k (ψ y) := by
    simp only [mem_marks, le_flagDepth_iff, hψ]
    exact he _ ((hy _).1 y.2.2) ⟨j, Nat.lt_succ_of_le hj⟩
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  refine isBasicNbhd_of_flagDepth hk hP ψ (fun y => ?_) ⟨rfl, hx⟩ fun d hd => ?_
  · exact eq_of_forall_ge_iff fun p => stratum_le_iff.trans ((he' y (Nat.sub_le n p)).trans
      tsub_le_iff_tsub_le)
  · have := (he' ⟨(i, x), rfl, hx⟩ (Nat.sub_le _ _)).1 (stratum_le_iff.1 hxk)
    rw [Nat.sub_sub_self hk] at this
    exact apply_eq_zero_of_lt_flagDepth (hd.trans_le this)

variable (X) in
/-- The union of the strata of dimension at most `p` is closed. -/
theorem isClosed_stratum_le (p : ℕ) : IsClosed {x : ULift.{u} (Fin n → ℝ) | X.stratum x ≤ p} := by
  simp only [stratum_le_iff, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun _ =>
    (X.marks d).finite_toSet.isClosed.preimage ((continuous_apply d).comp continuous_uliftDown)

variable (X) in
/-- Every point is in the smallest stratum of small stratified discs. -/
theorem exists_isStratifiedDisc {x : ULift.{u} (Fin n → ℝ)} {V : Set (ULift.{u} (Fin n → ℝ))}
    (hV : V ∈ nhds x) : ∃ (k : Fin (n + 1)) (D : Opens (ULift.{u} (Fin n → ℝ))),
      X.IsStratifiedDisc k D ∧ x ∈ D ∧ (D : Set (ULift.{u} (Fin n → ℝ))) ⊆ V ∧
        X.stratum x = n - k := by
  have hU : {y : ULift.{u} (Fin n → ℝ) | X.stratum x ≤ X.stratum y} ∈ nhds x := by
    rcases h : X.stratum x with _ | p
    · simp
    · exact Filter.mem_of_superset ((X.isClosed_stratum_le p).isOpen_compl.mem_nhds (by simp [h]))
        fun y hy => Nat.succ_le_of_lt (not_le.1 hy)
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem hV hU)
  obtain ⟨b, ⟨hb, hbW⟩, hbx⟩ := X.isBoxBasis_basicBoxes.exists_mem_inside
    (hW.preimage continuous_uliftUp) (x := x.down) hxW
  obtain ⟨k, hk⟩ := X.exists_meets_iff_le b
  have hxb : x.down ∈ b.set := hbx ▸ b.center_mem
  refine ⟨k, b.openSet, isStratifiedDisc_openSet hb hk, hxb, fun y hy => (hWV (hbW hy)).1, ?_⟩
  have h₁ : X.stratum x ≤ n - k := by
    choose! y hy hyb using (hk k).2 le_rfl
    have hz : (fun d => if d.castSucc < k then y d else b.center d) ∈ b.set :=
      RnBox.mem_set.2 fun d => by
        split_ifs with hd
        exacts [hyb d hd, RnBox.mem_set.1 b.center_mem d]
    refine (hWV (hbW hz)).2.trans (stratum_le_iff.2 fun d hd => ?_)
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 k.2)] at hd
    exact (congrArg (· ∈ X.marks d) (if_pos (c := d.castSucc < k) hd)).mpr (hy d hd)
  have h₂ : n - X.stratum x ≤ k :=
    (hk ⟨n - X.stratum x, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).1 fun d hd =>
      ⟨x.down d, stratum_le_iff.1 le_rfl d hd, RnBox.mem_set.1 hxb d⟩
  omega

variable (X r) in
/-- **Several copies of `ℝⁿ` with a stratification** are a stratified space. -/
theorem isFilteredStratification_copies :
    IsFilteredStratification (n + 1) (Copies.{u} n r) fun p => X.stratum p.2 := by
  have nb (x : Copies.{u} n r) (V : Set (Copies.{u} n r)) (hV : V ∈ nhds x) :
      ∃ U : Opens (Copies.{u} n r), (U : Set _) ⊆ V ∧
        IsBasicNbhd (fun p L _ sL => ∃ _ : p < n + 1,
          IsFilteredStratification (n + 1 - (p + 1)) L sL) (fun p => X.stratum p.2) U x := by
    obtain ⟨k, D, hD, hx, hDV, hk⟩ := X.exists_isStratifiedDisc
      ((Continuous.prodMk_right x.1).continuousAt.preimage_mem_nhds hV)
    refine ⟨copies {x.1} D, ?_, hD.isBasicNbhd ⟨by omega, ?_⟩ x.1 hx hk.le⟩
    · rintro ⟨i, y⟩ ⟨rfl, hy⟩
      exact hDV hy
    · rw [show n + 1 - (n - k + 1) = k by omega]
      exact isFilteredStratification_link k
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun x => Nat.lt_succ_iff.2 (Nat.sub_le _ _), fun p =>
    (X.isClosed_stratum_le p).preimage continuous_snd, nonempty_chartedSpace_of_isBasicNbhd
      fun x => (nb x Set.univ Filter.univ_mem).imp fun _ h => h.2, nb⟩

/-- A basic neighbourhood lies in one copy. -/
theorem exists_eq_copies {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    {s : Copies.{u} n r → ℕ} {U : Opens (Copies.{u} n r)} {x : Copies.{u} n r}
    (h : IsBasicNbhd P s U x) : ∃ D, copies {x.1} D = U := by
  obtain ⟨hx, L, _, _, -, e, -⟩ := h
  have : PreconnectedSpace U := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have h (p : U) : p.1.1 = x.1 := PreconnectedSpace.constant inferInstance
    (continuous_fst.comp continuous_subtype_val) (y := ⟨x, hx⟩)
  refine ⟨⟨Prod.mk x.1 ⁻¹' U, U.isOpen.preimage (Continuous.prodMk_right _)⟩, Opens.ext
    (Set.ext fun p => ⟨?_, fun hp => ⟨h ⟨p, hp⟩, ?_⟩⟩)⟩
  · rintro ⟨h, hp⟩
    obtain ⟨i, y⟩ := p
    obtain rfl : i = x.1 := h
    exact hp
  · show (x.1, p.2) ∈ U
    rw [← h ⟨p, hp⟩]
    exact hp

/-- The smallest stratum that a stratified disc of index `k` meets has dimension `n - k`. -/
theorem IsStratifiedDisc.exists_stratum_eq {k : Fin (n + 1)} {D : Opens (ULift.{u} (Fin n → ℝ))}
    (hD : X.IsStratifiedDisc k D) : ∃ x ∈ D, X.stratum x = n - k := by
  obtain ⟨e, hDe, ht, -, -, he⟩ := hD
  have hm : (fun _ => 1 / 2) ∈ e.target := ht ▸ fun _ _ => by constructor <;> norm_num
  have hp := e.map_target hm
  refine ⟨⟨e.symm fun _ => 1 / 2⟩, (Set.ext_iff.1 hDe _).2 hp, eq_of_forall_ge_iff fun p => ?_⟩
  have := he _ hp ⟨n - p, Nat.lt_succ_of_le (Nat.sub_le n p)⟩
  rw [e.right_inv hm] at this
  simp only [stratum_le_iff, mem_marks]
  refine this.trans ((and_iff_left fun _ _ => rfl).trans ?_)
  exact tsub_le_iff_tsub_le (α := ℕ)

/-- A basic neighbourhood of a point, in one of several copies of `ℝⁿ`, can be scaled towards every
point of the stratum of this point. -/
theorem nonempty_conicalScaling {P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop}
    {i : Fin r} {D : Opens (ULift.{u} (Fin n → ℝ))} {x : Copies.{u} n r}
    (h : IsBasicNbhd P (fun p => X.stratum p.2) (copies {i} D) x) {z : ULift.{u} (Fin n → ℝ)}
    (hz : z ∈ D) (hs : X.stratum z = X.stratum x.2) :
    Nonempty (ConicalScaling X.marks {T | IsLowerSet T} (ULift.up ⁻¹' D) z.down) := by
  obtain ⟨-, L, _, _, sL, e, -, hl, -⟩ := h
  refine ⟨.ofCone (sL := sL) ((copyHomeomorph i D).trans e) hz
    (eq_apex_of_coneLevel_eq ((hl ⟨(i, z), rfl, hz⟩).symm.trans hs)) fun a b hab T hT => ?_⟩
  obtain ⟨j, hj⟩ := exists_eq_of_isLowerSet hT
  have key (v : Fin n → ℝ) : (∀ d ∈ T, v d ∈ X.marks d) ↔ X.stratum ⟨v⟩ ≤ n - j := by
    rw [stratum_le_iff, Nat.sub_sub_self (Nat.lt_succ_iff.1 j.2)]
    exact forall_congr' fun d => imp_congr_left (hj d)
  rw [key, key]
  exact iff_of_eq (congrArg (· ≤ n - (j : ℕ)) ((hl _).trans (hab.trans (hl _).symm)))

end FactorizationHomology.Stratification

section Algebras

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X : Stratification n m} {r : SegalGamma}

/-- **Constructible factorization algebras on `ℝⁿ` as a stratified space.**  A factorization algebra
on several copies of `ℝⁿ` is constructible for the flags of hyperplanes of a stratification if and
only if it is a constructible factorization algebra on the stratified space with these strata. -/
theorem isConstructible_iff_isConstructibleFactorizationAlgebra
    {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
    {A : nerve (OpenFam (Copies.{u + 1} n r)) ⟶ C.total} :
    X.IsConstructible {T | IsLowerSet T} C A ↔ IsConstructibleFactorizationAlgebra (n + 1)
      (fun p : Copies.{u + 1} n r => X.stratum p.2) C A := by
  constructor
  · refine fun hA => ⟨isFilteredStratification_copies X r, hA.1.1, hA.1.2.1, hA.1.2.2,
      fun x y U W h hxy hU hW => ?_⟩
    obtain ⟨D, rfl⟩ := exists_eq_copies hU
    obtain ⟨D', rfl⟩ := exists_eq_copies hW
    obtain ⟨hi, hx'⟩ := h hU.1
    obtain ⟨c⟩ := nonempty_conicalScaling hU hU.1.2 rfl
    obtain ⟨c'⟩ := nonempty_conicalScaling hW hx' hxy
    obtain ⟨i, x⟩ := x
    obtain rfl : i = y.1 := hi
    exact hA.isInvertibleEdge_of_conicalScaling hC _
      (fun z hz => (h (show (y.1, z) ∈ copies {y.1} D from ⟨rfl, hz⟩)).2) c c'
  · refine fun hA => (isConstructible_iff_isStratifiedDisc hC).2
      ⟨⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, fun i k D D' h hD hD' => ?_⟩
    obtain ⟨x, hx, hxk⟩ := hD.exists_stratum_eq
    obtain ⟨y, hy, hyk⟩ := hD'.exists_stratum_eq
    have hk : IsFilteredStratification (n + 1 - (n - k + 1)) (FlagLink.{u + 1} k)
        (linkStrata k) := by
      rw [show n + 1 - (n - k + 1) = k by omega]
      exact isFilteredStratification_link k
    exact hA.2.2.2.2 (i, x) (i, y) _ _ _ (hxk.trans hyk.symm) (hD.isBasicNbhd hk i hx hxk.le)
      (hD'.isBasicNbhd hk i hy hyk.le)

end FactorizationHomology.Stratification

end Algebras
