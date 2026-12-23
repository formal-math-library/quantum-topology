/-
Classes of parallel arcs of the bigon indexed by a finite set.
-/
import Canon.Lemmas.Skein.BigonLevels
import Canon.Lemmas.Skein.BigonBasis

/-!
# Classes of parallel arcs indexed by a finite set

The class, in the stated skein algebra of the bigon, of a family of parallel arcs depends only on
the order of the levels of the arcs and on the orders of their heights on the two edges.  This
file names that class for arcs indexed by a finite subset of an arbitrary type, so that families
of arcs can be split and put together without enumerating them.

## Main definitions

* `Skein.Bigon.heightRank`: the rank of a strand among the strands of a finite set, for given
  heights.
* `Skein.Bigon.levelClass`: the class of the parallel arcs indexed by a finite set.

## Main results

* `Skein.Bigon.mk_levelTangle_eq_levelClass`: parallel arcs listed by any enumeration of the
  finite set have this class.
* `Skein.Bigon.mk_arcs_eq_levelClass`: the classes of the two kinds of diagrams of parallel arcs.
* `Skein.Bigon.levelClass_congr`: the class depends only on the orders of the levels and of the
  heights, and on the states.
* `Skein.Bigon.levelClass_empty`, `Skein.Bigon.levelClass_singleton`: no arc and one arc.
* `Skein.Bigon.levelClass_union`: a family of arcs lying above a second family on both edges has
  the product of the two classes as its class.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein

namespace Bigon

variable {ι : Type*}

/-! ### Ranks of heights -/

/-- The rank of the strand `i` among the strands of the finite set `s` for the heights `h`: the
number of strands of `s` that are lower than `i`. -/
def heightRank (s : Finset ι) (h : ι → ℝ) (i : ι) : ℝ :=
  ((s.filter fun j => h j < h i).card : ℝ)

/-- A strand of `s` that is lower than another has a rank lower by at least `1`. -/
theorem heightRank_add_one_le {s : Finset ι} {h : ι → ℝ} {i j : ι} (hi : i ∈ s)
    (hij : h i < h j) : heightRank s h i + 1 ≤ heightRank s h j := by
  have hsub : (s.filter fun k => h k < h i) ⊂ s.filter fun k => h k < h j := by
    refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2
      ⟨i, Finset.mem_filter.2 ⟨hi, hij⟩, fun hk => lt_irrefl _ (Finset.mem_filter.1 hk).2⟩
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2.trans hij⟩
  unfold heightRank
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hsub)

/-- The ranks of two different strands of `s` differ by at least `1` when the heights are
different on `s`. -/
theorem one_le_abs_heightRank_sub {s : Finset ι} {h : ι → ℝ} (hh : Set.InjOn h s) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) : 1 ≤ |heightRank s h i - heightRank s h j| := by
  rcases lt_or_gt_of_ne (hh.ne hi hj hij) with hlt | hgt
  · rw [abs_sub_comm]
    exact le_trans (by linarith [heightRank_add_one_le hi hlt]) (le_abs_self _)
  · exact le_trans (by linarith [heightRank_add_one_le hj hgt]) (le_abs_self _)

/-- The rank is increasing in the height, on `s`. -/
theorem heightRank_lt_iff {s : Finset ι} {h : ι → ℝ} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    heightRank s h i < heightRank s h j ↔ h i < h j := by
  refine ⟨fun hlt => ?_, fun hlt => by linarith [heightRank_add_one_le hi hlt]⟩
  rcases lt_trichotomy (h i) (h j) with hij | hij | hij
  · exact hij
  · rw [heightRank, heightRank, hij] at hlt
    exact absurd hlt (lt_irrefl _)
  · linarith [heightRank_add_one_le hj hij]

/-! ### Parallel arcs listed in another order -/

section Reindex

variable {n : ℕ} {L : Type*}

/-- Parallel arcs with equal levels, equal heights and equal labels are the same stated
tangle. -/
theorem levelTangle_eq_of_eq {y hl hr y' hl' hr' : Fin n → ℝ} {σ σ' : Fin n → Bool → L}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) (hy' : Function.Injective y')
    (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|) (hR' : ∀ i j, i ≠ j → 1 ≤ |hr' i - hr' j|)
    (ey : y = y') (el : hl = hl') (er : hr = hr') (eσ : σ = σ') :
    levelTangle y hl hr hy hL hR σ = levelTangle y' hl' hr' hy' hL' hR' σ' := by
  subst ey el er eσ
  rfl

/-- Listing parallel arcs in another order does not change the stated tangle. -/
theorem levelTangle_reindex {m : ℕ} (e : Fin m ≃ Fin n) {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) (σ : Fin n → Bool → L) :
    levelTangle (fun k => y (e k)) (fun k => hl (e k)) (fun k => hr (e k))
        (hy.comp e.injective) (fun _ _ hij => hL _ _ (e.injective.ne hij))
        (fun _ _ hij => hR _ _ (e.injective.ne hij)) (fun k => σ (e k)) =
      levelTangle y hl hr hy hL hR σ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · ext q
    show q ∈ bandSystemSet _ (levelBand _ _ _) ↔ q ∈ bandSystemSet _ (levelBand _ _ _)
    rw [mem_bandSystemSet_levelBand, mem_bandSystemSet_levelBand]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
  · ext q
    show q ∈ bandEnds (levelBand _ _ _) _ l ↔ q ∈ bandEnds (levelBand _ _ _) _ l
    rw [mem_bandEnds_levelBand, mem_bandEnds_levelBand]
    exact ⟨fun ⟨k, hk⟩ => ⟨e k, hk⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

/-- The parallel arcs of an empty family form the empty tangle. -/
theorem levelTangle_fin_zero {y hl hr : Fin 0 → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (σ : Fin 0 → Bool → L) :
    levelTangle y hl hr hy hL hR σ = StatedTangle.empty _ _ L := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · ext q
    show q ∈ bandSystemSet _ (levelBand _ _ _) ↔ _
    rw [mem_bandSystemSet_levelBand]
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => h.elim⟩
  · ext q
    show q ∈ bandEnds (levelBand _ _ _) _ l ↔ _
    rw [mem_bandEnds_levelBand]
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => h.elim⟩

end Reindex

/-! ### The class of the arcs of a finite set -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class, in the stated skein algebra of the bigon, of the parallel arcs indexed by the
finite set `s`: the arc `i ∈ s` runs at the level `y i`, its left end has the state `η i` and its
right end the state `μ i`, and the heights of the ends are in the order of `hl` on the left edge
and of `hr` on the right edge.  The arcs are listed by an enumeration of `s` and the heights are
replaced by their ranks.  The class is `0` unless `y`, `hl` and `hr` are injective on `s`. -/
def levelClass (s : Finset ι) (y hl hr : ι → ℝ) (η μ : ι → ℤˣ) : StatedSkein orientation R r :=
  if h : Set.InjOn y s ∧ Set.InjOn hl s ∧ Set.InjOn hr s then
    StatedSkein.mk orientation R r
      (levelTangle (fun k : Fin s.card => y (s.equivFin.symm k))
        (fun k => heightRank s hl (s.equivFin.symm k))
        (fun k => heightRank s hr (s.equivFin.symm k))
        (fun k l hkl => s.equivFin.symm.injective (Subtype.ext
          (h.1 (s.equivFin.symm k).2 (s.equivFin.symm l).2 hkl)))
        (fun k l hkl => one_le_abs_heightRank_sub h.2.1 (s.equivFin.symm k).2
          (s.equivFin.symm l).2 fun e => hkl (s.equivFin.symm.injective (Subtype.ext e)))
        (fun k l hkl => one_le_abs_heightRank_sub h.2.2 (s.equivFin.symm k).2
          (s.equivFin.symm l).2 fun e => hkl (s.equivFin.symm.injective (Subtype.ext e)))
        (endLabels (fun k => η (s.equivFin.symm k)) fun k => μ (s.equivFin.symm k)))
  else 0

/-- The class of the arcs of `s` is `0` when the levels, the left heights or the right heights
are not injective on `s`. -/
theorem levelClass_eq_zero {s : Finset ι} {y hl hr : ι → ℝ} (η μ : ι → ℤˣ)
    (h : ¬(Set.InjOn y s ∧ Set.InjOn hl s ∧ Set.InjOn hr s)) :
    levelClass R r s y hl hr η μ = 0 :=
  dif_neg h

variable {n : ℕ}

/-- Parallel arcs listed by any enumeration `g` of the finite set `s`, with any heights that are
`1`-separated, have the class `levelClass`. -/
theorem mk_levelTangle_eq_levelClass (g : Fin n → ι) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ ∃ k, g k = i) (y hl hr : ι → ℝ) (η μ : ι → ℤˣ)
    (hy : Function.Injective fun k => y (g k))
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl (g i) - hl (g j)|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr (g i) - hr (g j)|) :
    StatedSkein.mk orientation R r
        (levelTangle (fun k => y (g k)) (fun k => hl (g k)) (fun k => hr (g k)) hy hL hR
          (endLabels (fun k => η (g k)) fun k => μ (g k))) =
      levelClass R r s y hl hr η μ := by
  have hg : Function.Injective g := fun a b hab => hy (congrArg y hab)
  have hgs : ∀ k, g k ∈ s := fun k => (hs _).2 ⟨k, rfl⟩
  have hys : Set.InjOn y s := by
    intro i hi j hj hij
    obtain ⟨k, rfl⟩ := (hs i).1 hi
    obtain ⟨l, rfl⟩ := (hs j).1 hj
    rw [hy hij]
  have hsep : ∀ {h : ι → ℝ}, (∀ i j, i ≠ j → 1 ≤ |h (g i) - h (g j)|) → Set.InjOn h s := by
    intro h hh i hi j hj hij
    obtain ⟨k, rfl⟩ := (hs i).1 hi
    obtain ⟨l, rfl⟩ := (hs j).1 hj
    by_contra hne
    have h1 := hh k l fun e => hne (by rw [e])
    rw [hij, sub_self, abs_zero] at h1
    exact absurd h1 (by norm_num)
  have hls : Set.InjOn hl s := hsep hL
  have hrs : Set.InjOn hr s := hsep hR
  have hL2 : ∀ i j, i ≠ j → 1 ≤ |heightRank s hl (g i) - heightRank s hl (g j)| :=
    fun i j hij => one_le_abs_heightRank_sub hls (hgs i) (hgs j) (hg.ne hij)
  have hR2 : ∀ i j, i ≠ j → 1 ≤ |heightRank s hr (g i) - heightRank s hr (g j)| :=
    fun i j hij => one_le_abs_heightRank_sub hrs (hgs i) (hgs j) (hg.ne hij)
  -- the enumeration `g` as a bijection onto the standard enumeration of `s`
  have hbij : Function.Bijective fun k : Fin n => s.equivFin ⟨g k, hgs k⟩ := by
    refine ⟨fun a b hab => hg (congrArg Subtype.val (s.equivFin.injective hab)), fun l => ?_⟩
    obtain ⟨k, hk⟩ := (hs _).1 (s.equivFin.symm l).2
    exact ⟨k, by simp only [hk, Subtype.coe_eta, Equiv.apply_symm_apply]⟩
  set e : Fin n ≃ Fin s.card := Equiv.ofBijective _ hbij with he
  have hval : ∀ k, ((s.equivFin.symm (e k) : s) : ι) = g k := fun k => by
    simp [he]
  rw [levelClass, dif_pos ⟨hys, hls, hrs⟩]
  refine (StatedSkein.mk_eq_of_isotopic (isotopic_levelTangle hy hL hR hy hL2 hR2
    (fun _ _ => Iff.rfl) (fun i j => (heightRank_lt_iff (hgs i) (hgs j)).symm)
    (fun i j => (heightRank_lt_iff (hgs i) (hgs j)).symm) _)).trans ?_
  refine congrArg (StatedSkein.mk orientation R r) ?_
  refine Eq.trans ?_ (levelTangle_reindex e _ _ _ _)
  exact levelTangle_eq_of_eq _ _ _ _ _ _ (funext fun k => by rw [hval])
    (funext fun k => by rw [hval]) (funext fun k => by rw [hval])
    (funext fun k => funext fun b => by simp only [endLabels, hval])

/-- The class of parallel arcs over `Fin n`. -/
theorem mk_levelTangle_eq_levelClass_univ {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (η μ : Fin n → ℤˣ) :
    StatedSkein.mk orientation R r (levelTangle y hl hr hy hL hR (endLabels η μ)) =
      levelClass R r Finset.univ y hl hr η μ :=
  mk_levelTangle_eq_levelClass R r id Finset.univ (fun i => ⟨fun _ => ⟨i, rfl⟩, fun _ =>
    Finset.mem_univ i⟩) y hl hr η μ hy hL hR

/-- The classes of the two kinds of diagrams of parallel arcs of the bigon. -/
theorem mk_arcs_eq_levelClass (ε : ℤˣ) (η μ : Fin n → ℤˣ) :
    StatedSkein.mk orientation R r (arcs.tangle ε η μ) =
      levelClass R r Finset.univ (fun j : Fin n => ((j : ℕ) : ℝ))
        (fun j => ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ)) (fun j => ((j : ℕ) : ℝ)) η μ := by
  rw [← mk_levelTangle_eq_levelClass_univ R r
    (fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h))
    (fun _ _ h => one_le_abs_units_mul_sub ε h) (fun _ _ h => one_le_abs_sub h)]
  rfl

/-- The class of parallel arcs depends only on the order of the levels, of the left heights and
of the right heights of the arcs of `s`, and on their states. -/
theorem levelClass_congr {s : Finset ι} {y hl hr y' hl' hr' : ι → ℝ} {η μ η' μ' : ι → ℤˣ}
    (ey : ∀ i ∈ s, ∀ j ∈ s, (y i < y j ↔ y' i < y' j))
    (el : ∀ i ∈ s, ∀ j ∈ s, (hl i < hl j ↔ hl' i < hl' j))
    (er : ∀ i ∈ s, ∀ j ∈ s, (hr i < hr j ↔ hr' i < hr' j))
    (eη : ∀ i ∈ s, η i = η' i) (eμ : ∀ i ∈ s, μ i = μ' i) :
    levelClass R r s y hl hr η μ = levelClass R r s y' hl' hr' η' μ' := by
  -- the order type decides the injectivity
  have hinj : ∀ {h h' : ι → ℝ}, (∀ i ∈ s, ∀ j ∈ s, (h i < h j ↔ h' i < h' j)) →
      Set.InjOn h s → Set.InjOn h' s := by
    intro h h' e hh i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne (hh.ne hi hj hne) with hlt | hgt
    · exact absurd hij ((e i hi j hj).1 hlt).ne
    · exact absurd hij ((e j hj i hi).1 hgt).ne'
  have hsymm : ∀ {h h' : ι → ℝ}, (∀ i ∈ s, ∀ j ∈ s, (h i < h j ↔ h' i < h' j)) →
      ∀ i ∈ s, ∀ j ∈ s, (h' i < h' j ↔ h i < h j) := fun e i hi j hj => (e i hi j hj).symm
  by_cases h : Set.InjOn y s ∧ Set.InjOn hl s ∧ Set.InjOn hr s
  · have h' : Set.InjOn y' s ∧ Set.InjOn hl' s ∧ Set.InjOn hr' s :=
      ⟨hinj ey h.1, hinj el h.2.1, hinj er h.2.2⟩
    have hσ : (endLabels (fun k : Fin s.card => η (s.equivFin.symm k))
        fun k => μ (s.equivFin.symm k)) =
        endLabels (fun k : Fin s.card => η' (s.equivFin.symm k))
          fun k => μ' (s.equivFin.symm k) := by
      funext k b
      simp only [endLabels, eη _ (s.equivFin.symm k).2, eμ _ (s.equivFin.symm k).2]
    rw [levelClass, dif_pos h, levelClass, dif_pos h', hσ]
    exact StatedSkein.mk_eq_of_isotopic (isotopic_levelTangle _ _ _ _ _ _
      (fun k l => ey _ (s.equivFin.symm k).2 _ (s.equivFin.symm l).2)
      (fun k l => by
        rw [heightRank_lt_iff (s.equivFin.symm k).2 (s.equivFin.symm l).2,
          heightRank_lt_iff (s.equivFin.symm k).2 (s.equivFin.symm l).2]
        exact el _ (s.equivFin.symm k).2 _ (s.equivFin.symm l).2)
      (fun k l => by
        rw [heightRank_lt_iff (s.equivFin.symm k).2 (s.equivFin.symm l).2,
          heightRank_lt_iff (s.equivFin.symm k).2 (s.equivFin.symm l).2]
        exact er _ (s.equivFin.symm k).2 _ (s.equivFin.symm l).2) _)
  · have h' : ¬(Set.InjOn y' s ∧ Set.InjOn hl' s ∧ Set.InjOn hr' s) := fun h' =>
      h ⟨hinj (hsymm ey) h'.1, hinj (hsymm el) h'.2.1, hinj (hsymm er) h'.2.2⟩
    rw [levelClass_eq_zero R r η μ h, levelClass_eq_zero R r η' μ' h']

/-- The class of no arcs is the unit. -/
theorem levelClass_empty (y hl hr : ι → ℝ) (η μ : ι → ℤˣ) :
    levelClass R r ∅ y hl hr η μ = 1 := by
  have hy : Function.Injective fun k : Fin 0 => y k.elim0 := fun k => k.elim0
  have hL : ∀ i j : Fin 0, i ≠ j → 1 ≤ |hl i.elim0 - hl j.elim0| := fun k => k.elim0
  have hR : ∀ i j : Fin 0, i ≠ j → 1 ≤ |hr i.elim0 - hr j.elim0| := fun k => k.elim0
  rw [← mk_levelTangle_eq_levelClass R r (fun k : Fin 0 => k.elim0) ∅
    (fun i => ⟨fun hi => absurd hi (Finset.notMem_empty i), fun ⟨k, _⟩ => k.elim0⟩) y hl hr η μ
    hy hL hR, levelTangle_fin_zero, StatedSkein.one_def]

/-- The class of one arc. -/
theorem levelClass_singleton (i : ι) (y hl hr : ι → ℝ) (η μ : ι → ℤˣ) :
    levelClass R r {i} y hl hr η μ =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![η i] ![μ i]) := by
  have hne : ∀ a b : Fin 1, a ≠ b → ∀ x : ℝ, 1 ≤ |x - x| := fun a b hab _ =>
    absurd (Subsingleton.elim a b) hab
  have hσ : (endLabels (fun _ : Fin 1 => η i) fun _ => μ i) = endLabels ![η i] ![μ i] := by
    funext k b
    simp [endLabels, Matrix.cons_val_fin_one]
  rw [← mk_levelTangle_eq_levelClass R r (fun _ : Fin 1 => i) {i}
    (fun j => ⟨fun hj => ⟨0, (Finset.mem_singleton.1 hj).symm⟩, fun ⟨_, hk⟩ =>
      Finset.mem_singleton.2 hk.symm⟩) y hl hr η μ
    (fun a b _ => Subsingleton.elim a b) (fun a b hab => hne a b hab _)
    (fun a b hab => hne a b hab _), arcs_one_eq_levelTangle, hσ]
  exact StatedSkein.mk_eq_of_isotopic (isotopic_levelTangle _ _ _ _ _ _
    (fun a b => by rw [Subsingleton.elim a b]; simp)
    (fun a b => by rw [Subsingleton.elim a b]; simp)
    (fun a b => by rw [Subsingleton.elim a b]; simp) _)

/-- Heights that are injective on each of two finite sets, the first set lying above the second,
are injective on their union. -/
theorem injOn_union_of_lt [DecidableEq ι] {U V : Finset ι} {h : ι → ℝ} (hU : Set.InjOn h U)
    (hV : Set.InjOn h V) (hlt : ∀ i ∈ U, ∀ j ∈ V, h j < h i) : Set.InjOn h ↑(U ∪ V) := by
  intro i hi j hj hij
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with hi | hi <;>
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hj) with hj | hj
  · exact hU hi hj hij
  · exact absurd hij (hlt i hi j hj).ne'
  · exact absurd hij (hlt j hj i hi).ne
  · exact hV hi hj hij

/-- **Stacking.**  If every arc of `U` is higher than every arc of `V` on both edges, the class
of the arcs of `U` and `V` together is the product of the class of `U` and the class of `V`. -/
theorem levelClass_union [DecidableEq ι] {U V : Finset ι} {y hl hr : ι → ℝ} (η μ : ι → ℤˣ)
    (hy : Set.InjOn y ↑(U ∪ V))
    (hl' : ∀ i ∈ U, ∀ j ∈ V, hl j < hl i) (hr' : ∀ i ∈ U, ∀ j ∈ V, hr j < hr i) :
    levelClass R r (U ∪ V) y hl hr η μ =
      levelClass R r U y hl hr η μ * levelClass R r V y hl hr η μ := by
  have hUs : (U : Set ι) ⊆ ↑(U ∪ V) := Finset.coe_subset.2 Finset.subset_union_left
  have hVs : (V : Set ι) ⊆ ↑(U ∪ V) := Finset.coe_subset.2 Finset.subset_union_right
  by_cases hinj : (Set.InjOn hl U ∧ Set.InjOn hr U) ∧ Set.InjOn hl V ∧ Set.InjOn hr V
  swap
  · -- both sides vanish
    rw [levelClass_eq_zero R r η μ fun h =>
      hinj ⟨⟨h.2.1.mono hUs, h.2.2.mono hUs⟩, h.2.1.mono hVs, h.2.2.mono hVs⟩]
    by_cases hU : Set.InjOn hl U ∧ Set.InjOn hr U
    · rw [levelClass_eq_zero R r η μ (s := V) fun h => hinj ⟨hU, h.2⟩, mul_zero]
    · rw [levelClass_eq_zero R r η μ (s := U) fun h => hU h.2, zero_mul]
  obtain ⟨⟨hlU, hrU⟩, hlV, hrV⟩ := hinj
  have hlUV : Set.InjOn hl ↑(U ∪ V) := injOn_union_of_lt hlU hlV hl'
  have hrUV : Set.InjOn hr ↑(U ∪ V) := injOn_union_of_lt hrU hrV hr'
  -- the heights are replaced by their ranks in the union
  have hrank : ∀ {s : Finset ι}, s ⊆ U ∪ V → levelClass R r s y hl hr η μ =
      levelClass R r s y (heightRank (U ∪ V) hl) (heightRank (U ∪ V) hr) η μ := fun hs =>
    levelClass_congr R r (fun _ _ _ _ => Iff.rfl)
      (fun i hi j hj => (heightRank_lt_iff (hs hi) (hs hj)).symm)
      (fun i hi j hj => (heightRank_lt_iff (hs hi) (hs hj)).symm) (fun _ _ => rfl) fun _ _ => rfl
  rw [hrank subset_rfl, hrank Finset.subset_union_left, hrank Finset.subset_union_right]
  -- enumerations of the two sets
  set gU : Fin U.card → ι := fun k => (U.equivFin.symm k : U) with hgU
  set gV : Fin V.card → ι := fun k => (V.equivFin.symm k : V) with hgV
  have hgUm : ∀ k, gU k ∈ U := fun k => (U.equivFin.symm k).2
  have hgVm : ∀ k, gV k ∈ V := fun k => (V.equivFin.symm k).2
  have hgUi : Function.Injective gU := fun a b hab =>
    U.equivFin.symm.injective (Subtype.ext hab)
  have hgVi : Function.Injective gV := fun a b hab =>
    V.equivFin.symm.injective (Subtype.ext hab)
  have hsU : ∀ i, i ∈ U ↔ ∃ k, gU k = i := fun i =>
    ⟨fun hi => ⟨U.equivFin ⟨i, hi⟩, by simp [hgU]⟩, fun ⟨k, hk⟩ => hk ▸ hgUm k⟩
  have hsV : ∀ i, i ∈ V ↔ ∃ k, gV k = i := fun i =>
    ⟨fun hi => ⟨V.equivFin ⟨i, hi⟩, by simp [hgV]⟩, fun ⟨k, hk⟩ => hk ▸ hgVm k⟩
  have hdisj : ∀ a b, gU a ≠ gV b := fun a b hab =>
    lt_irrefl _ (hab ▸ hl' _ (hgUm a) _ (hgVm b))
  -- the hypotheses of the three families of arcs
  have hyU : Function.Injective fun k => y (gU k) := fun a b hab =>
    hgUi (hy (hUs (hgUm a)) (hUs (hgUm b)) hab)
  have hyV : Function.Injective fun k => y (gV k) := fun a b hab =>
    hgVi (hy (hVs (hgVm a)) (hVs (hgVm b)) hab)
  have hLU : ∀ a b, a ≠ b →
      1 ≤ |heightRank (U ∪ V) hl (gU a) - heightRank (U ∪ V) hl (gU b)| := fun a b hab =>
    one_le_abs_heightRank_sub hlUV (hUs (hgUm a)) (hUs (hgUm b)) (hgUi.ne hab)
  have hRU : ∀ a b, a ≠ b →
      1 ≤ |heightRank (U ∪ V) hr (gU a) - heightRank (U ∪ V) hr (gU b)| := fun a b hab =>
    one_le_abs_heightRank_sub hrUV (hUs (hgUm a)) (hUs (hgUm b)) (hgUi.ne hab)
  have hLV : ∀ a b, a ≠ b →
      1 ≤ |heightRank (U ∪ V) hl (gV a) - heightRank (U ∪ V) hl (gV b)| := fun a b hab =>
    one_le_abs_heightRank_sub hlUV (hVs (hgVm a)) (hVs (hgVm b)) (hgVi.ne hab)
  have hRV : ∀ a b, a ≠ b →
      1 ≤ |heightRank (U ∪ V) hr (gV a) - heightRank (U ∪ V) hr (gV b)| := fun a b hab =>
    one_le_abs_heightRank_sub hrUV (hVs (hgVm a)) (hVs (hgVm b)) (hgVi.ne hab)
  have hlt : ∀ a b, heightRank (U ∪ V) hl (gV b) + 1 ≤ heightRank (U ∪ V) hl (gU a) :=
    fun a b => heightRank_add_one_le (hVs (hgVm b)) (hl' _ (hgUm a) _ (hgVm b))
  have hrt : ∀ a b, heightRank (U ∪ V) hr (gV b) + 1 ≤ heightRank (U ∪ V) hr (gU a) :=
    fun a b => heightRank_add_one_le (hVs (hgVm b)) (hr' _ (hgUm a) _ (hgVm b))
  -- the enumeration of the union
  have happ : ∀ {α : Type} (f : ι → α), (fun k => f (Fin.append gU gV k)) =
      Fin.append (fun k => f (gU k)) fun k => f (gV k) := fun f => by
    funext k
    induction k using Fin.addCases with
    | left a => simp only [Fin.append_left]
    | right b => simp only [Fin.append_right]
  have hsUV : ∀ i, i ∈ U ∪ V ↔ ∃ k, Fin.append gU gV k = i := by
    intro i
    constructor
    · intro hi
      rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨k, hk⟩ := (hsU i).1 hi
        exact ⟨Fin.castAdd _ k, by rw [Fin.append_left, hk]⟩
      · obtain ⟨k, hk⟩ := (hsV i).1 hi
        exact ⟨Fin.natAdd _ k, by rw [Fin.append_right, hk]⟩
    · rintro ⟨k, rfl⟩
      induction k using Fin.addCases with
      | left a => rw [Fin.append_left]; exact Finset.mem_union_left _ (hgUm a)
      | right b => rw [Fin.append_right]; exact Finset.mem_union_right _ (hgVm b)
  have hyUV : Function.Injective fun k => y (Fin.append gU gV k) := by
    intro a b hab
    have hmem : ∀ k, Fin.append gU gV k ∈ (↑(U ∪ V) : Set ι) := fun k =>
      Finset.mem_coe.2 ((hsUV _).2 ⟨k, rfl⟩)
    have h1 := hy (hmem a) (hmem b) hab
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        rw [Fin.append_left, Fin.append_left] at h1
        rw [hgUi h1]
      | right b =>
        rw [Fin.append_left, Fin.append_right] at h1
        exact absurd h1 (hdisj a b)
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        rw [Fin.append_left, Fin.append_right] at h1
        exact absurd h1.symm (hdisj b a)
      | right b =>
        rw [Fin.append_right, Fin.append_right] at h1
        rw [hgVi h1]
  have hLUV : ∀ a b, a ≠ b → 1 ≤ |heightRank (U ∪ V) hl (Fin.append gU gV a) -
      heightRank (U ∪ V) hl (Fin.append gU gV b)| := fun a b hab =>
    one_le_abs_heightRank_sub hlUV ((hsUV _).2 ⟨a, rfl⟩) ((hsUV _).2 ⟨b, rfl⟩)
      fun e => hab (hyUV (congrArg y e))
  have hRUV : ∀ a b, a ≠ b → 1 ≤ |heightRank (U ∪ V) hr (Fin.append gU gV a) -
      heightRank (U ∪ V) hr (Fin.append gU gV b)| := fun a b hab =>
    one_le_abs_heightRank_sub hrUV ((hsUV _).2 ⟨a, rfl⟩) ((hsUV _).2 ⟨b, rfl⟩)
      fun e => hab (hyUV (congrArg y e))
  rw [← mk_levelTangle_eq_levelClass R r gU U hsU y _ _ η μ hyU hLU hRU,
    ← mk_levelTangle_eq_levelClass R r gV V hsV y _ _ η μ hyV hLV hRV,
    ← mk_levelTangle_eq_levelClass R r (Fin.append gU gV) (U ∪ V) hsUV y _ _ η μ hyUV hLUV hRUV,
    StatedSkein.mk_mul_mk]
  refine Eq.trans (congrArg (StatedSkein.mk orientation R r) ?_)
    (congrArg (fun x => Submodule.Quotient.mk (Finsupp.single x (1 : R)))
      (isotopic_stack_levelTangle hyU hLU hRU hyV hLV hRV (by rw [← happ]; exact hyUV)
        (by rw [← happ]; exact hLUV) (by rw [← happ]; exact hRUV) hlt hrt _ _)).symm
  refine levelTangle_eq_of_eq _ _ _ _ _ _ (happ _) (happ _) (happ _) ?_
  funext k b
  induction k using Fin.addCases with
  | left a => simp only [endLabels, Fin.append_left]
  | right a => simp only [endLabels, Fin.append_right]

end Bigon

end Skein
