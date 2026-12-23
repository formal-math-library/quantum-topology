import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.Supplements.CobordismAction.FlatIntervals
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Flat bordisms cut by parallel planes

Planes orthogonal to the second axis of `ℝ³` cut a flat bordism into parts when they have no points
with times in the box.  For the labels of these parts the maps of Segal's category that come from
monotone maps select planes.

## Main definitions

* `Supplements.slabTuple`: the parts between the planes.

## Main results

* `Supplements.framed_slabTuple_reindex`, `Supplements.framed_slabTuple_gamma`: the structure
  maps.
* `Supplements.FlatTuple.framed_congr`: framed bordisms with the same points and times.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m m' r : ℕ} {k k' : Fin 3 → ℕ}

namespace FlatTuple

variable {J J' : Cell}

/-- The framed bordisms depend only on the points over the box, and on the times and the places near
them. -/
theorem framed_congr {X : FlatTuple J m k l r} {Y : FlatTuple J' m k l r} (hI : X.I = Y.I)
    (hpart : ∀ β, timeDomain X.I X.time (X.part β) = timeDomain Y.I Y.time (Y.part β))
    (hnear : ∀ q ∈ timeDomain X.I X.time (⋃ β, X.part β), ∀ᶠ u in 𝓝 q.1,
      X.time (u, q.2.1) = Y.time (u, q.2.1) ∧ X.place (u, q.2.1) = Y.place (u, q.2.1)) :
    X.framed = Y.framed := by
  have key : ∀ β, ∀ q ∈ timeDomain X.I X.time (X.part β), ∀ v,
      flatPoint X.time X.place q v = flatPoint Y.time Y.place q v := fun β q hq v => by
    have h := hnear q (timeDomain_mono (Set.subset_iUnion _ β) hq)
    have hd : ∀ {a : ℕ} {f f' : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin a → ℝ}, ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ f' → (∀ᶠ u in 𝓝 q.1, f (u, q.2.1) = f' (u, q.2.1)) →
        fderiv ℝ f (q.1, q.2.1) (v, 0) = fderiv ℝ f' (q.1, q.2.1) (v, 0) := fun hf hf' h =>
      DFunLike.congr_fun ((IsPositionMap.hasFDerivAt_inl hf q.1 q.2.1).unique
        ((IsPositionMap.hasFDerivAt_inl hf' q.1 q.2.1).congr_of_eventuallyEq h)) v
    have h₁ := h.self_of_nhds
    rw [flatPoint, flatPoint, flatTime, flatTime, h₁.1, h₁.2,
      hd X.isTimeMap.smooth Y.isTimeMap.smooth (h.mono fun _ h => h.1),
      hd X.isPositionMap.smooth Y.isPositionMap.smooth (h.mono fun _ h => h.2)]
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  refine (StrSimplex.graphInf_flat (X.isTimeMap_part β) (X.isPositionMap_part β)).trans
    (Eq.trans ?_ (StrSimplex.graphInf_flat (Y.isTimeMap_part β) (Y.isPositionMap_part β)).symm)
  ext z
  constructor
  · rintro ⟨q, hq, v, rfl⟩
    exact ⟨q, hpart β ▸ hq, v, key β q hq v⟩
  · rintro ⟨q, hq, v, rfl⟩
    rw [← hpart β] at hq
    exact ⟨q, hq, v, (key β q hq v).symm⟩

end FlatTuple

/-- A number between two members of a monotone family that is none of them lies between two
neighbours. -/
theorem exists_mem_Ioo_succ {b : Fin (m + 1) → EReal} (hb : Monotone b) {t : EReal}
    (ht : ∀ j, t ≠ b j) {i j : Fin (m + 1)} (hi : b i < t) (hj : t < b j) :
    ∃ β : Fin m, i ≤ β.castSucc ∧ β.succ ≤ j ∧ t ∈ Set.Ioo (b β.castSucc) (b β.succ) := by
  obtain ⟨x, hx, hmax⟩ : ∃ x, b x < t ∧ ∀ y, b y < t → y ≤ x := by
    have hS : (Finset.univ.filter fun x => b x < t).Nonempty := ⟨i, by simpa using hi⟩
    exact ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2, fun y hy =>
      Finset.le_max' _ y (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)⟩
  have hxj : x < j := lt_of_not_ge fun h => (hj.trans_le (hb h)).not_gt hx
  obtain ⟨β, rfl⟩ := Fin.exists_castSucc_eq.2 (hxj.trans_le (Fin.le_last j)).ne
  refine ⟨β, hmax i hi, Fin.castSucc_lt_iff_succ_le.1 hxj, hx, lt_of_le_of_ne ?_ (ht _)⟩
  exact not_lt.1 fun h => (hmax _ h).not_gt β.castSucc_lt_succ

/-- The points of `ℝ³` between two planes: the second coordinate, with the other sign, lies between
two numbers. -/
def slab (b : Fin (m + 1) → EReal) (β : Fin m) : Set (SpacePoint l) :=
  {q | ((-q.1 1 : ℝ) : EReal) ∈ Set.Ioo (b β.castSucc) (b β.succ)}

/-- The parts between the planes are open. -/
theorem isOpen_slab (b : Fin (m + 1) → EReal) (β : Fin m) : IsOpen (slab (l := l) b β) :=
  isOpen_Ioo.preimage (continuous_coe_real_ereal.comp
    ((continuous_apply 1).comp continuous_fst).neg)

/-- The parts between the planes are disjoint. -/
theorem disjoint_slab {b : Fin (m + 1) → EReal} (hb : Monotone b) :
    Pairwise (Function.onFun Disjoint (slab (l := l) b)) := by
  have h : ∀ β γ : Fin m, β < γ → Disjoint (slab (l := l) b β) (slab b γ) := fun β γ h =>
    Set.disjoint_left.2 fun q hq hq' =>
      (hq.2.trans_le (hb (Fin.castSucc_lt_iff_succ_le.1 (Fin.castSucc_lt_castSucc_iff.2 h)))).not_gt
        hq'.1
  intro β γ hβγ
  exact hβγ.lt_or_gt.elim (h β γ) fun hγβ => (h γ β hγβ).symm

variable {I : ∀ i : Fin 3, IntSimplex (k i) l} {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ}

/-- The planes have no points with times in the box. -/
def MissesPlanes (I : ∀ i : Fin 3, IntSimplex (k i) l)
    (τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ) (b : Fin (m + 1) → EReal) : Prop :=
  ∀ q : SpacePoint l, flatTime τ q ∈ boxFamily I → ∀ j, ((-q.1 1 : ℝ) : EReal) ≠ b j

/-- Without planes there is one part. -/
theorem monotone_bot_top : Monotone (![⊥, ⊤] : Fin 2 → EReal) :=
  Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exact bot_le

/-- Without planes no plane has points. -/
theorem missesPlanes_bot_top {I : ∀ i : Fin 3, IntSimplex (k i) l}
    {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ} : MissesPlanes I τ ![⊥, ⊤] := fun _ _ j => by
  fin_cases j
  exacts [EReal.coe_ne_bot _, EReal.coe_ne_top _]

/-- The parts of `ℝ³` between planes without points over the box. -/
def slabTuple (h : IsTimeMap I τ Set.univ) {b : Fin (m + 1) → EReal} (hb : Monotone b)
    (hmiss : MissesPlanes I τ b) : FlatTuple (Cell.standard fun _ => 0) m k l 3 :=
  have h' : IsTimeMap I τ (⋃ β, slab b β) :=
    ⟨h.smooth, isOpen_iUnion (isOpen_slab b), fun q hq hbox => by
      have hsub : ⋃ β, slab b β ⊆
          {q : SpacePoint l | ((-q.1 1 : ℝ) : EReal) ∈ Set.Icc (b 0) (b (Fin.last m))} :=
        Set.iUnion_subset fun β q hq =>
          ⟨(hb (Fin.zero_le _)).trans hq.1.le, hq.2.le.trans (hb (Fin.le_last _))⟩
      have hcl := closure_minimal hsub (isClosed_Icc.preimage (continuous_coe_real_ereal.comp
        ((continuous_apply 1).comp continuous_fst).neg)) hq
      obtain ⟨β, -, -, hβ⟩ := exists_mem_Ioo_succ hb (hmiss q hbox)
        (lt_of_le_of_ne hcl.1 (hmiss q hbox 0).symm) (lt_of_le_of_ne hcl.2 (hmiss q hbox _))
      exact Set.mem_iUnion_of_mem β hβ,
    h.bounded.subset (Set.image_mono (timeDomain_mono (Set.subset_univ _))),
    fun i j q hq => h.cut i j q ⟨trivial, hq.2⟩⟩
  { op := ⟨fun _ => 0, monotone_const⟩
    I := I
    time := τ
    place := Prod.fst
    read := Prod.fst
    coord := fun _ _ => 0
    tube := ∅
    part := slab b
    isOpen_part := isOpen_slab b
    disjoint := disjoint_slab hb
    isTimeMap := h'
    isPositionMap := h'.isPositionMap
    isStraightPicture := isStraightPicture_empty _ _ _ _ }

variable {b : Fin (m + 1) → EReal}

/-- Planes without points over a box have none over a smaller one. -/
theorem MissesPlanes.reindex (hmiss : MissesPlanes I τ b)
    (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    MissesPlanes (fun i => (I i).reindex (e i)) τ b :=
  fun q hq => hmiss q (boxFamily_reindex_subset I e hq)

/-- Some of the planes have no points. -/
theorem MissesPlanes.comp (hmiss : MissesPlanes I τ b) (f : Fin (m' + 1) → Fin (m + 1)) :
    MissesPlanes I τ (b ∘ f) :=
  fun q hq j => hmiss q hq (f j)

/-- Times over a smaller box. -/
theorem IsTimeMap.reindex {D : Set (SpacePoint l)} (h : IsTimeMap I τ D)
    (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsTimeMap (fun i => (I i).reindex (e i)) τ D :=
  have hsub : timeDomain (fun i => (I i).reindex (e i)) τ D ⊆ timeDomain I τ D := fun _ hq =>
    ⟨hq.1, boxFamily_reindex_subset I e hq.2⟩
  ⟨h.smooth, h.isOpen, fun q hq hbox => h.isClosed q hq (boxFamily_reindex_subset I e hbox),
    h.bounded.subset (Set.image_mono hsub), fun i j q hq => h.cut i (e i j) q (hsub hq)⟩

/-- The parts over equal boxes. -/
theorem framed_slabTuple_congr {I' : ∀ i : Fin 3, IntSimplex (k i) l} (hI : I = I')
    (h : IsTimeMap I τ Set.univ) (h' : IsTimeMap I' τ Set.univ) (hb : Monotone b)
    (hmiss : MissesPlanes I τ b) (hmiss' : MissesPlanes I' τ b) :
    (slabTuple h hb hmiss).framed = (slabTuple h' hb hmiss').framed := by
  subst hI
  rfl

/-- The parts over a smaller box. -/
theorem framed_slabTuple_reindex (h : IsTimeMap I τ Set.univ) (hb : Monotone b)
    (hmiss : MissesPlanes I τ b) (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (slabTuple h hb hmiss).framed.reindex e =
      (slabTuple (IsTimeMap.reindex h e) hb (hmiss.reindex e)).framed :=
  (congrArg (fun p : PictureTuple _ m k' l => p.1.2.1)
    (FlatTuple.toTuple_reindex (slabTuple h hb hmiss) e)).symm

/-- The parts between some of the planes. -/
theorem framed_slabTuple_gamma (h : IsTimeMap I τ Set.univ) (hb : Monotone b)
    (hmiss : MissesPlanes I τ b) (f : Fin (m' + 1) →o Fin (m + 1)) :
    (slabTuple h hb hmiss).framed.gamma (HigherCat.cutIndex f) =
      (slabTuple h (hb.comp f.monotone) (hmiss.comp f)).framed := by
  refine (congrArg (fun p : PictureTuple _ m' k l => p.1.2.1)
    (FlatTuple.toTuple_gamma (slabTuple h hb hmiss) (HigherCat.cutIndex f))).symm.trans
      (FlatTuple.framed_congr rfl (fun j => Set.ext fun q => and_congr_left fun hq => ?_)
        fun q _ => .of_forall fun _ => ⟨rfl, rfl⟩)
  refine Set.mem_iUnion₂.trans ?_
  simp only [HigherCat.cutIndex_eq_succ_iff]
  constructor
  · rintro ⟨β, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨(hb (Fin.le_castSucc_iff.2 h₁)).trans_lt h₃, h₄.trans_le (hb h₂)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨β, h₃, h₄, h₅⟩ := exists_mem_Ioo_succ hb (hmiss q hq) h₁ h₂
    exact ⟨β, ⟨Fin.le_castSucc_iff.1 h₃, h₄⟩, h₅⟩

end Supplements
