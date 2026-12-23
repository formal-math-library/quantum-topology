import Canon.Lemmas.PointedMorita.Covers
import Canon.Lemmas.PointedMorita.Stratification
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The collapse maps of disjoint covers

For finitely many disjoint intervals there is a monotone surjection of the extended line that
collapses every gap between two of them to a point, and the outer parts to the ends.  Its points
over the gaps are the hyperplanes of a stratification of `ℝⁿ`, and a map of covers gives a collapse
map of these stratifications.

## Main definitions

* `PointedMorita.collapse`: the monotone surjection for a system of disjoint intervals.
* `PointedMorita.Cover.toStratification`: the stratification of a cover, as a functor.
-/

open CategoryTheory HigherCat Opposite Set FactorizationHomology

noncomputable section

namespace PointedMorita

/-- There is a monotone surjection of the extended line to itself that is constant exactly on the
intervals that meet none of finitely many given ones. -/
theorem exists_collapse {k : ℕ} (S : Fin (k + 1) → ERealᵒᵈ × EReal)
    (hS : ∀ j, (S j).1.ofDual < (S j).2) :
    ∃ ρ : EReal →o EReal, Function.Surjective ρ ∧ ∀ x x', x ≤ x' →
      (ρ x = ρ x' ↔ ∀ j, min x' (S j).2 ≤ max x (S j).1.ofDual) := by
  let e : EReal ≃o Icc (0 : ℝ) 1 :=
    ENNReal.logOrderIso.symm.trans ENNReal.orderIsoUnitIntervalBirational
  let u : EReal → ℝ := fun x => e x
  have hu : StrictMono u := e.strictMono
  have hc : Continuous u := continuous_subtype_val.comp e.continuous
  -- the length of the part of the intervals to the left of a point, up to a constant
  let G : EReal → ℝ := fun x => ∑ j, max (min (u x) (u (S j).2)) (u (S j).1.ofDual)
  have hG : Monotone G := fun x x' h => Finset.sum_le_sum fun j _ =>
    max_le_max_right _ (min_le_min_right _ (hu.monotone h))
  have hGc : Continuous G := continuous_finsetSum _ fun j _ =>
    (hc.min continuous_const).max continuous_const
  have hlt : G ⊥ < G ⊤ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
    (max_lt ((min_le_left _ _).trans_lt ((hu.monotone bot_le).trans_lt (hu (hS j))))
      (hu (hS j))).trans_le (le_max_of_le_left (le_min (hu.monotone le_top) le_rfl))
  have hpos : 0 < G ⊤ - G ⊥ := sub_pos.2 hlt
  let r : EReal → Icc (0 : ℝ) 1 := fun x => ⟨(G x - G ⊥) / (G ⊤ - G ⊥),
    div_nonneg (sub_nonneg.2 (hG bot_le)) hpos.le,
    (div_le_one hpos).2 (sub_le_sub_right (hG le_top) _)⟩
  have hr : Monotone r := fun x x' h =>
    Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (sub_le_sub_right (hG h) _) hpos.le)
  refine ⟨⟨fun x => e.symm (r x), e.symm.monotone.comp hr⟩, fun y => ?_, fun x x' h => ?_⟩
  · obtain ⟨x, hx⟩ := intermediate_value_univ ⊥ ⊤
      ((hGc.sub continuous_const).div_const (G ⊤ - G ⊥))
      (show (e y : ℝ) ∈ Icc ((G ⊥ - G ⊥) / (G ⊤ - G ⊥)) ((G ⊤ - G ⊥) / (G ⊤ - G ⊥)) by
        rw [sub_self, zero_div, div_self hpos.ne']
        exact (e y).2)
    exact ⟨x, (e.symm_apply_eq).2 (Subtype.ext hx)⟩
  · have hxx : ∀ j, max (min (u x) (u (S j).2)) (u (S j).1.ofDual) ≤
        max (min (u x') (u (S j).2)) (u (S j).1.ofDual) := fun j =>
      max_le_max_right _ (min_le_min_right _ (hu.monotone h))
    have key : r x = r x' ↔ G x = G x' :=
      Subtype.ext_iff.trans ((div_left_inj' hpos.ne').trans sub_left_inj)
    refine e.symm.injective.eq_iff.trans (key.trans
      ((Finset.sum_eq_sum_iff_of_le fun j _ => hxx j).trans ?_))
    simp only [Finset.mem_univ, true_imp_iff]
    refine forall_congr' fun j => ?_
    rw [← hu.le_iff_le, hu.monotone.map_min, hu.monotone.map_max]
    refine ⟨fun h => (le_max_left _ _).trans (h.ge.trans (max_le_max_right _ (min_le_left _ _))),
      fun h => (hxx j).antisymm (max_le ?_ (le_max_right _ _))⟩
    rw [max_min_distrib_right]
    exact le_min h ((min_le_right _ _).trans (le_max_left _ _))

section Collapse

variable {k : ℕ} {S : Fin (k + 1) → ERealᵒᵈ × EReal} (hS : IsDisjointSystem S)

/-- A monotone surjection of the extended line to itself that collapses the gaps between the
intervals of a disjoint system, and the parts outside them. -/
def collapse : EReal →o EReal :=
  (exists_collapse S hS.1).choose

theorem surjective_collapse : Function.Surjective (collapse hS) :=
  (exists_collapse S hS.1).choose_spec.1

theorem collapse_eq_iff {x x' : EReal} (h : x ≤ x') :
    collapse hS x = collapse hS x' ↔ ∀ j, min x' (S j).2 ≤ max x (S j).1.ofDual :=
  (exists_collapse S hS.1).choose_spec.2 x x' h

/-- Different points in the closure of one of the intervals stay different. -/
theorem collapse_lt {x x' : EReal} (h : x < x') {j : Fin (k + 1)} (h₁ : (S j).1.ofDual ≤ x)
    (h₂ : x' ≤ (S j).2) : collapse hS x < collapse hS x' := by
  refine ((collapse hS).monotone h.le).lt_of_ne fun e => ?_
  have := (collapse_eq_iff hS h.le).1 e j
  rw [min_eq_left h₂, max_eq_left h₁] at this
  exact this.not_gt h

theorem collapse_castSucc (i : Fin k) :
    collapse hS (S i.castSucc).2 = collapse hS (S i.succ).1.ofDual := by
  refine (collapse_eq_iff hS (hS.2 _ _ Fin.castSucc_lt_succ)).2 fun j => ?_
  rcases le_or_gt j i.castSucc with h | h
  · exact (min_le_right _ _).trans ((hS.monotone_right h).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans
      ((hS.monotone_left (Fin.castSucc_lt_iff_succ_le.1 h)).trans (le_max_right _ _))

theorem collapse_first : collapse hS (S 0).1.ofDual = ⊥ := by
  rw [← Stratification.map_bot (surjective_collapse hS), eq_comm, collapse_eq_iff hS bot_le]
  exact fun j => (min_le_left _ _).trans
    ((hS.monotone_left (Fin.zero_le j)).trans (le_max_right _ _))

theorem collapse_last : collapse hS (S (Fin.last k)).2 = ⊤ := by
  rw [← Stratification.map_top (surjective_collapse hS), collapse_eq_iff hS le_top]
  exact fun j => (min_le_right _ _).trans
    ((hS.monotone_right (Fin.le_last j)).trans (le_max_left _ _))

/-- The points to which the gaps between the intervals are collapsed. -/
def cut (i : Fin k) : ℝ :=
  (collapse hS (S i.castSucc).2).toReal

theorem coe_cut (i : Fin k) : (cut hS i : EReal) = collapse hS (S i.castSucc).2 :=
  EReal.coe_toReal
    ((collapse_castSucc hS i).trans_lt ((collapse_lt hS (hS.1 _) le_rfl le_rfl).trans_le le_top)).ne
    (bot_le.trans_lt (collapse_lt hS (hS.1 _) le_rfl le_rfl)).ne'

theorem strictMono_cut : StrictMono (cut hS) := fun i j h => by
  rw [← EReal.coe_lt_coe_iff, coe_cut, coe_cut]
  exact ((collapse hS).monotone (hS.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 h))).trans_lt
    (collapse_lt hS (hS.1 _) le_rfl le_rfl)

/-- The intervals are the preimages of the intervals between the cuts. -/
theorem mem_Ioo_iff_cut {x : EReal} {y : ℝ} (h : collapse hS x = y) (j : Fin (k + 1)) :
    x ∈ Ioo (S j).1.ofDual (S j).2 ↔
      ∀ i : Fin k, (i.castSucc < j → cut hS i < y) ∧ (j ≤ i.castSucc → y < cut hS i) := by
  simp only [← EReal.coe_lt_coe_iff, coe_cut, ← h]
  refine ⟨fun hx i => ⟨fun hi => ?_, fun hi => ?_⟩, fun hy => ⟨?_, ?_⟩⟩
  · exact ((collapse hS).monotone (hS.2 _ _ hi)).trans_lt (collapse_lt hS hx.1 le_rfl hx.2.le)
  · exact (collapse_lt hS hx.2 hx.1.le le_rfl).trans_le
      ((collapse hS).monotone (hS.monotone_right hi))
  · by_contra hx
    have hx := (collapse hS).monotone (not_lt.1 hx)
    induction j using Fin.cases with
    | zero =>
      exact EReal.coe_ne_bot y (h.symm.trans (le_bot_iff.1 (hx.trans (collapse_first hS).le)))
    | succ i =>
      exact (((hy i).1 Fin.castSucc_lt_succ).trans_le (hx.trans (collapse_castSucc hS i).ge)).false
  · by_contra hx
    have hx := (collapse hS).monotone (not_lt.1 hx)
    induction j using Fin.lastCases with
    | last =>
      exact EReal.coe_ne_top y (h.symm.trans (top_le_iff.1 ((collapse_last hS).ge.trans hx)))
    | cast i => exact (((hy i).2 le_rfl).trans_le hx).false

end Collapse

/-- A monotone map that is constant where a monotone surjection is factors through it. -/
theorem exists_comp_eq {A B C : Type*} [LinearOrder A] [PartialOrder B] [PartialOrder C]
    {ρ : A →o B} (hρ : Function.Surjective ρ) {ρ' : A →o C}
    (h : ∀ x x', x ≤ x' → ρ x = ρ x' → ρ' x = ρ' x') : ∃ σ : B →o C, σ.comp ρ = ρ' := by
  have e (b : B) : ρ (Function.surjInv hρ b) = b := Function.surjInv_eq hρ b
  refine ⟨⟨fun b => ρ' (Function.surjInv hρ b), fun b b' hb => ?_⟩,
    OrderHom.ext _ _ (funext fun x => ?_)⟩
  · rcases le_total (Function.surjInv hρ b) (Function.surjInv hρ b') with hx | hx
    · exact ρ'.monotone hx
    · exact (h _ _ hx ((ρ.monotone hx).antisymm ((e b).trans_le (hb.trans_eq (e b').symm)))).ge
  · rcases le_total (Function.surjInv hρ (ρ x)) x with hx | hx
    · exact h _ _ hx (e _)
    · exact (h _ _ hx (e _).symm).symm

namespace Cover

variable {n m : ℕ}

/-- A map of covers gives a monotone map of the extended line between the collapsed lines. -/
theorem exists_comp_collapse {R R' : Cover n m} (f : R ⟶ R') (d : Fin n) :
    ∃ σ : EReal →o EReal, σ.comp (collapse (R.isDisjointSystem d)) =
      collapse (R'.isDisjointSystem d) :=
  exists_comp_eq (surjective_collapse _) fun _ _ hx h =>
    (collapse_eq_iff _ hx).2 fun j => (min_le_min_left _ (f.2 d j).2).trans
      (((collapse_eq_iff _ hx).1 h _).trans (max_le_max_left _ (f.2 d j).1))

/-- The collapse map of a map of covers in the direction `d`. -/
def collapseMap {R R' : Cover n m} (f : R ⟶ R') (d : Fin n) : EReal →o EReal :=
  (exists_comp_collapse f d).choose

theorem collapseMap_collapse {R R' : Cover n m} (f : R ⟶ R') (d : Fin n) (x : EReal) :
    collapseMap f d (collapse (R.isDisjointSystem d) x) = collapse (R'.isDisjointSystem d) x :=
  congrArg (fun ρ : EReal →o EReal => ρ x) (exists_comp_collapse f d).choose_spec

/-- The maps of stratifications are determined by their maps of multi-indices and their monotone
surjections. -/
theorem stratification_hom_ext {X Y : Stratification n m} {f g : X ⟶ Y} (h₁ : f.index = g.index)
    (h₂ : f.collapse = g.collapse) : f = g := by
  obtain ⟨_, _, _, _⟩ := f
  obtain ⟨_, _, _, _⟩ := g
  obtain rfl := h₁
  obtain rfl := h₂
  rfl

/-- The stratification of a cover: the hyperplanes are the points to which the gaps between the
intervals are collapsed. -/
def toStratification : Cover n m ⥤ Stratification n m where
  obj R := ⟨R.index, fun d => cut (R.isDisjointSystem d), fun d => strictMono_cut _⟩
  map {R R'} f :=
    { index := f.1
      collapse := collapseMap f
      surjective := fun d y => by
        obtain ⟨x, rfl⟩ := surjective_collapse (R'.isDisjointSystem d) y
        exact ⟨_, collapseMap_collapse f d x⟩
      mem_region := fun d x y j h hy => by
        obtain ⟨z, hz⟩ := surjective_collapse (R.isDisjointSystem d) x
        have hz' : collapse (R'.isDisjointSystem d) z = y := by
          rw [← collapseMap_collapse f, hz, h]
        have := (mem_Ioo_iff_cut _ hz' j).2 hy
        exact (mem_Ioo_iff_cut _ hz _).1
          ⟨lt_of_le_of_lt (f.2 d j).1 this.1, this.2.trans_le (f.2 d j).2⟩ }
  map_id R := by
    refine stratification_hom_ext rfl (funext fun d => OrderHom.ext _ _ (funext fun x => ?_))
    obtain ⟨z, rfl⟩ := surjective_collapse (R.isDisjointSystem d) x
    exact collapseMap_collapse (𝟙 R) d z
  map_comp {R R' R''} f g := by
    refine stratification_hom_ext rfl (funext fun d => OrderHom.ext _ _ (funext fun x => ?_))
    obtain ⟨z, rfl⟩ := surjective_collapse (R.isDisjointSystem d) x
    exact (collapseMap_collapse (f ≫ g) d z).trans ((collapseMap_collapse g d z).symm.trans
      (congrArg (collapseMap g d) (collapseMap_collapse f d z).symm))

end Cover

end PointedMorita
