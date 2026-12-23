import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSector
import Canon.Other.Proofs.Lemmas.Topology.GaugeSlab
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# A Scharlemann cycle gives torsion

Let a simply connected wall `Y` with product neighbourhood lie in a space, let a handle run from
the positive side of the wall back to it, and let a face be attached whose boundary runs `p`
times along the handle in one direction, along the rays of the `p`-th roots of unity, and returns
along the wall from each ray to another one. This is the regular neighbourhood of a Scharlemann
cycle in the surgered manifold. The space then has a nontrivial element of finite order in its
abelianised fundamental group.

The element is the loop that runs along the handle and back along the wall. Following the face
shows that a multiple of it dies, and the covering with group `ℤ / p` glued from the sectors about
the rays, the two sides of the face and the two sides of the wall does not split over it.

## Main results

* `Canon.ScharlemannFace.exists_isOfFinOrder_ne_one`
-/

noncomputable section

open Topology Filter Set
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → pmk

namespace Canon

/-- The data of a Scharlemann cycle: a wall, a handle on its positive side and a face whose
boundary runs along the handle on `p` rays and along the wall between them. The interior of the
face may cross the wall. -/
structure ScharlemannFace (p : ℕ) (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] where
  /-- The product neighbourhood of the wall, which is its level zero. -/
  wall : Y × ℝ → X
  /-- The handle, whose ends lie in the positive side of the wall. -/
  handle : ℝ × ℂ → X
  /-- The product neighbourhood of the face, which is its level zero. -/
  face : ℂ × ℝ → X
  isOpenEmbedding_wall : IsOpenEmbedding wall
  isOpenEmbedding_handle : IsOpenEmbedding handle
  isOpenEmbedding_face : IsOpenEmbedding face
  isClosed_wall : IsClosed (wall '' (univ ×ˢ {0}))
  disjoint_handle : Disjoint (range handle) (wall '' (univ ×ˢ {0}))
  handle_end : ∀ t w, t < 0 ∨ 1 < t → handle (t, w) ∈ wall '' (univ ×ˢ Ioi 0)
  face_iff : ∀ q v, face q = handle v →
    v.2 ≠ 0 ∧ (q.2 = 0 ↔ (v.2 ^ p).im = 0 ∧ 0 < (v.2 ^ p).re)
  face_side : ∀ q v, face q = handle v → q.2 = 0 →
    ∀ᶠ v' in 𝓝 v, ∀ q', face q' = handle v' → (0 ≤ q'.2 ↔ 0 ≤ (v'.2 ^ p).im)
  closure_cut : closure (face '' (univ ×ˢ {0}) ∪
      handle '' (univ ×ˢ {w | (w ^ p).im = 0 ∧ 0 ≤ (w ^ p).re})) ⊆
    range face ∪ range handle ∪ wall '' (univ ×ˢ {0})
  arc_mem : ∀ (j : ZMod p), ∀ t ∈ Icc (-1 : ℝ) 2, handle (t, rayRoot p j) ∈ range face
  /-- The ray on which the boundary of the face goes on after crossing the wall. -/
  next : ZMod p → ZMod p
  next_ne : ∀ j, next j ≠ j
  edge : ∀ j, JoinedIn (range face ∩ wall '' (univ ×ˢ Ioi 0)) (handle (2, rayRoot p j))
    (handle (-1, rayRoot p (next j)))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two paths with the same ends in a simply connected set are homotopic. -/
private lemma mk_eq_of_subset {W : Set X} (hW : IsSimplyConnected W) {a b : X} {γ δ : Path a b}
    (hγ : range γ ⊆ W) (hδ : range δ ⊆ W) : pmk γ = pmk δ := by
  have := hW.simplyConnectedSpace
  let a' : W := ⟨a, hγ ⟨0, γ.source⟩⟩
  let b' : W := ⟨b, hγ ⟨1, γ.target⟩⟩
  let γ' : Path a' b' := ⟨⟨fun t => ⟨γ t, hγ (mem_range_self t)⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩
  let δ' : Path a' b' := ⟨⟨fun t => ⟨δ t, hδ (mem_range_self t)⟩, δ.continuous.subtype_mk _⟩,
    Subtype.ext δ.source, Subtype.ext δ.target⟩
  exact Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic γ' δ').map ⟨Subtype.val, continuous_subtype_val⟩)

/-- An embedded simply connected space is a simply connected set. -/
private lemma isSimplyConnected_range {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    {f : Z → X} (hf : IsEmbedding f) : IsSimplyConnected (range f) :=
  hf.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The holonomy of a path in one member of the cover is the quotient of its gauge at the ends. -/
private lemma holonomy_of_subset {G ι : Type*} [CommGroup G] (L : LocalGauges X G ι) (i : ι)
    {a b : X} (γ : Path a b) (h : range γ ⊆ L.baseSet i) :
    L.holonomy (pmk γ) = (L.gauge i a)⁻¹ * L.gauge i b := by
  have := L.eq_mul_holonomy (γ := γ) (φ := fun t => L.gauge i (γ t)) fun s =>
    ⟨i, h (mem_range_self s), Eventually.of_forall fun t => by simp⟩
  simp only [Path.source, Path.target] at this
  rw [this, inv_mul_cancel_left]

namespace ScharlemannFace

variable {p : ℕ} (F : ScharlemannFace p Y X)

/-- The arc of the handle along a ray. -/
private def arc (j : ZMod p) : Path (F.handle (-1, rayRoot p j)) (F.handle (2, rayRoot p j)) where
  toFun u := F.handle (-1 + 3 * (u : ℝ), rayRoot p j)
  continuous_toFun := F.isOpenEmbedding_handle.continuous.comp (by fun_prop)
  source' := by simp
  target' := by norm_num

/-- The path at one level of the handle from the ray zero to a ray. -/
private def across (t : ℝ) (j : ZMod p) :
    Path (F.handle (t, rayRoot p 0)) (F.handle (t, rayRoot p j)) where
  toFun u := F.handle (t, (1 - (u : ℝ)) • rayRoot p 0 + (u : ℝ) • rayRoot p j)
  continuous_toFun := F.isOpenEmbedding_handle.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The positive side of the wall is simply connected. -/
private lemma isSimplyConnected_side [SimplyConnectedSpace Y] :
    IsSimplyConnected (F.wall '' (univ ×ˢ Ioi 0)) := by
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi 0).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have := simplyConnectedSpace_prod (Y := Y) (Z := Ioi (0 : ℝ))
  have h : F.wall '' (univ ×ˢ Ioi 0) =
      range (F.wall ∘ Prod.map id (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
    rw [range_comp, range_prodMap, range_id, Subtype.range_coe]
  exact h ▸ isSimplyConnected_range
    (F.isOpenEmbedding_wall.isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal))

/-- A level near an end of the handle lies in the positive side of the wall. -/
private lemma range_across_subset {t : ℝ} (ht : t < 0 ∨ 1 < t) (j : ZMod p) :
    range (F.across t j) ⊆ F.wall '' (univ ×ˢ Ioi 0) :=
  range_subset_iff.2 fun _ => F.handle_end _ _ ht

/-- For a multiplicative value of paths, an arc followed by an edge of the face is the loop along
the handle and the wall, moved to its rays. -/
private lemma value_step [SimplyConnectedSpace Y] {A : Type*} [CommGroup A]
    (V : ∀ {a b : X}, Path.Homotopic.Quotient a b → A)
    (hV : ∀ {a b c : X} (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c),
      V (q.trans r) = V q * V r)
    {γ : Path (F.handle (2, rayRoot p 0)) (F.handle (-1, rayRoot p 0))}
    (hγ : range γ ⊆ F.wall '' (univ ×ˢ Ioi 0)) (j : ZMod p) :
    V (pmk ((F.arc j).trans (F.edge j).somePath)) =
      (V (pmk (F.across (-1) j)))⁻¹ * V (pmk ((F.arc 0).trans γ)) *
        V (pmk (F.across (-1) (F.next j))) := by
  have hside := F.isSimplyConnected_side
  have h1 : ∀ j, range (F.arc j) ⊆ range F.handle := fun j =>
    range_subset_iff.2 fun _ => mem_range_self _
  have h2 : ∀ t j, range (F.across t j) ⊆ range F.handle := fun t j =>
    range_subset_iff.2 fun _ => mem_range_self _
  have e1 : pmk ((F.across (-1) j).trans (F.arc j)) = pmk ((F.arc 0).trans (F.across 2 j)) :=
    mk_eq_of_subset (isSimplyConnected_range F.isOpenEmbedding_handle.isEmbedding)
      (by rw [Path.trans_range]; exact union_subset (h2 _ _) (h1 _))
      (by rw [Path.trans_range]; exact union_subset (h1 _) (h2 _ _))
  have e2 : pmk ((F.across 2 j).trans (F.edge j).somePath) =
      pmk (γ.trans (F.across (-1) (F.next j))) :=
    mk_eq_of_subset hside
      (by rw [Path.trans_range]
          exact union_subset (F.range_across_subset (Or.inr (by norm_num)) j)
            (range_subset_iff.2 fun t => ((F.edge j).somePath_mem t).2))
      (by rw [Path.trans_range]
          exact union_subset hγ (F.range_across_subset (Or.inl (by norm_num)) _))
  have f1 := congrArg V e1
  have f2 := congrArg V e2
  simp only [Path.Homotopic.Quotient.mk_trans, hV] at f1 f2 ⊢
  rw [eq_inv_mul_of_mul_eq f1, mul_assoc, mul_assoc, f2]
  simp only [mul_assoc]

/-- The number of the chart: outside the cut, the handle and the face. -/
private def member : Fin 3 → Set X
  | 0 => (F.wall '' (univ ×ˢ {0}) ∪ closure (F.face '' (univ ×ˢ {0}) ∪
      F.handle '' (univ ×ˢ {w | (w ^ p).im = 0 ∧ 0 ≤ (w ^ p).re})))ᶜ
  | 1 => range F.handle
  | 2 => range F.face \ F.wall '' (univ ×ˢ {0})

/-- The gauges: trivial outside the cut, the sector on the handle and the side on the face. -/
private def label : Fin 3 → X → Multiplicative (ZMod p)
  | 0 => fun _ => 1
  | 1 => fun x => Multiplicative.ofAdd (raySector p (Function.invFun F.handle x).2)
  | 2 => fun x => Multiplicative.ofAdd (if 0 ≤ (Function.invFun F.face x).2 then 1 else 0)

/-- The sector on the handle. -/
private lemma label_handle (v : ℝ × ℂ) :
    F.label 1 (F.handle v) = Multiplicative.ofAdd (raySector p v.2) := by
  simp only [label, Function.leftInverse_invFun F.isOpenEmbedding_handle.injective v]

/-- The side on the face. -/
private lemma label_face (q : ℂ × ℝ) :
    F.label 2 (F.face q) = Multiplicative.ofAdd (if 0 ≤ q.2 then 1 else 0) := by
  simp only [label, Function.leftInverse_invFun F.isOpenEmbedding_face.injective q]

/-- Off the zero level the side of the face is locally constant. -/
private lemma eventually_label_face {q : ℂ × ℝ} (hq : q.2 ≠ 0) :
    ∀ᶠ y in 𝓝 (F.face q), F.label 2 y = F.label 2 (F.face q) := by
  rw [← F.isOpenEmbedding_face.map_nhds_eq, eventually_map]
  rcases hq.lt_or_gt with h | h
  · filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h] with r (hr : r.2 < 0)
    rw [F.label_face, F.label_face, if_neg (not_le.2 hr), if_neg (not_le.2 h)]
  · filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds h] with r (hr : 0 < r.2)
    rw [F.label_face, F.label_face, if_pos hr.le, if_pos h.le]

/-- Off the closed rays the sector is locally constant. -/
private lemma eventually_label_handle [NeZero p] {v : ℝ × ℂ}
    (hv : ¬ ((v.2 ^ p).im = 0 ∧ 0 ≤ (v.2 ^ p).re)) :
    ∀ᶠ y in 𝓝 (F.handle v), F.label 1 y = F.label 1 (F.handle v) := by
  rw [← F.isOpenEmbedding_handle.map_nhds_eq, eventually_map]
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_raySector_eq hv)] with r hr
  rw [F.label_handle, F.label_handle, hr]

/-- Two of the gauges differ by a locally constant factor. -/
private lemma eventually_label [NeZero p] (i j : Fin 3) {x : X}
    (hx : x ∈ F.member i ∩ F.member j) :
    ∀ᶠ y in 𝓝 x, F.label i y * (F.label j y)⁻¹ = F.label i x * (F.label j x)⁻¹ := by
  have hsymm : ∀ {a b : Fin 3}, (∀ᶠ y in 𝓝 x,
      F.label a y * (F.label b y)⁻¹ = F.label a x * (F.label b x)⁻¹) →
      ∀ᶠ y in 𝓝 x, F.label b y * (F.label a y)⁻¹ = F.label b x * (F.label a x)⁻¹ :=
    fun h => h.mono fun y hy => by simpa [mul_comm] using congrArg (·⁻¹) hy
  have h01 : x ∈ F.member 0 → x ∈ F.member 1 → ∀ᶠ y in 𝓝 x,
      F.label 0 y * (F.label 1 y)⁻¹ = F.label 0 x * (F.label 1 x)⁻¹ := by
    rintro h0 ⟨v, rfl⟩
    filter_upwards [F.eventually_label_handle fun hv => h0 (Or.inr (subset_closure
      (Or.inr ⟨v, ⟨mem_univ _, hv⟩, rfl⟩)))] with y hy
    simp [label] at hy ⊢
    exact hy
  have h02 : x ∈ F.member 0 → x ∈ F.member 2 → ∀ᶠ y in 𝓝 x,
      F.label 0 y * (F.label 2 y)⁻¹ = F.label 0 x * (F.label 2 x)⁻¹ := by
    rintro h0 ⟨⟨q, rfl⟩, -⟩
    filter_upwards [F.eventually_label_face fun hq => h0 (Or.inr (subset_closure
      (Or.inl ⟨q, ⟨mem_univ _, hq⟩, rfl⟩)))] with y hy
    simp [label] at hy ⊢
    exact hy
  have h12 : x ∈ F.member 1 → x ∈ F.member 2 → ∀ᶠ y in 𝓝 x,
      F.label 1 y * (F.label 2 y)⁻¹ = F.label 1 x * (F.label 2 x)⁻¹ := by
    rintro ⟨v, rfl⟩ ⟨⟨q, hq⟩, -⟩
    obtain ⟨hv0, hiff⟩ := F.face_iff q v hq
    by_cases hq0 : q.2 = 0
    · obtain ⟨him, hre⟩ := hiff.1 hq0
      have hr : ∀ᶠ y in 𝓝 (F.handle v), y ∈ range F.face :=
        F.isOpenEmbedding_face.isOpen_range.mem_nhds ⟨q, hq⟩
      rw [← F.isOpenEmbedding_handle.map_nhds_eq, eventually_map] at hr ⊢
      filter_upwards [hr, F.face_side q v hq hq0,
        continuous_snd.continuousAt.eventually (exists_eventually_raySector_eq_ite him hre)]
        with v' ⟨q', hq'⟩ hside hsec
      rw [F.label_handle v', F.label_handle v, ← hq', F.label_face q', ← hq, F.label_face q,
        if_pos hq0.ge, hsec]
      by_cases h : 0 ≤ q'.2
      · rw [if_pos h, if_pos ((hside q' hq').1 h)]
      · rw [if_neg h, if_neg (mt (hside q' hq').2 h)]
        refine Multiplicative.toAdd.injective ?_
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
        abel
    · have hv : ¬ ((v.2 ^ p).im = 0 ∧ 0 ≤ (v.2 ^ p).re) := fun hv => by
        refine hq0 (hiff.2 ⟨hv.1, hv.2.lt_of_ne fun h => hv0 ?_⟩)
        exact pow_eq_zero_iff (NeZero.ne p) |>.1 (Complex.ext h.symm hv.1)
      filter_upwards [F.eventually_label_handle hv, hq ▸ F.eventually_label_face hq0] with y h₁ h₂
      rw [h₁, h₂]
  obtain ⟨hi, hj⟩ := hx
  fin_cases i <;> fin_cases j
  · exact Eventually.of_forall fun y => by simp
  · exact h01 hi hj
  · exact h02 hi hj
  · exact hsymm (h01 hj hi)
  · exact Eventually.of_forall fun y => by simp
  · exact h12 hi hj
  · exact hsymm (h02 hj hi)
  · exact hsymm (h12 hj hi)
  · exact Eventually.of_forall fun y => by simp

/-- **A Scharlemann cycle gives torsion**: the abelianised fundamental group has a nontrivial
element of finite order. -/
theorem exists_isOfFinOrder_ne_one [NeZero p] [PathConnectedSpace X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (F : ScharlemannFace p Y X) :
    ∃ (x₀ : X) (a : Abelianization (FundamentalGroup X x₀)), a ≠ 1 ∧ IsOfFinOrder a := by
  -- the gauges on the whole space
  obtain ⟨L, hLb, hLg⟩ := LocalGauges.exists_extension_wall F.isOpenEmbedding_wall F.member
    (fun i => by
      fin_cases i
      exacts [(F.isClosed_wall.union isClosed_closure).isOpen_compl,
        F.isOpenEmbedding_handle.isOpen_range,
        F.isOpenEmbedding_face.isOpen_range.sdiff F.isClosed_wall])
    (fun i => by
      fin_cases i
      exacts [disjoint_compl_left.mono_right subset_union_left, F.disjoint_handle,
        disjoint_sdiff_left])
    (fun x hx => by
      by_cases h : x ∈ closure (F.face '' (univ ×ˢ {0}) ∪
          F.handle '' (univ ×ˢ {w | (w ^ p).im = 0 ∧ 0 ≤ (w ^ p).re}))
      · rcases F.closure_cut h with (h | h) | h
        exacts [⟨2, h, hx⟩, ⟨1, h⟩, absurd h hx]
      · exact ⟨0, fun h' => h'.elim hx h⟩)
    F.label fun i j x hx => F.eventually_label i j hx
  -- the loop along the handle and the wall
  obtain ⟨γ, hγ⟩ : ∃ γ : Path (F.handle (2, rayRoot p 0)) (F.handle (-1, rayRoot p 0)),
      range γ ⊆ F.wall '' (univ ×ˢ Ioi 0) := by
    have h := F.isSimplyConnected_side.isPathConnected.joinedIn _
      (F.handle_end 2 (rayRoot p 0) (Or.inr (by norm_num))) _
      (F.handle_end (-1) (rayRoot p 0) (Or.inl (by norm_num)))
    exact ⟨h.somePath, range_subset_iff.2 h.somePath_mem⟩
  let x₀ := F.handle (-1, rayRoot p 0)
  let ℓ : Path x₀ x₀ := (F.arc 0).trans γ
  -- its holonomy is not trivial
  have hface : ∀ j, range ((F.arc j).trans (F.edge j).somePath) ⊆ range F.face := fun j => by
    rw [Path.trans_range]
    refine union_subset (range_subset_iff.2 fun u => F.arc_mem j _ ⟨?_, ?_⟩)
      (range_subset_iff.2 fun t => ((F.edge j).somePath_mem t).1) <;>
      linarith [u.2.1, u.2.2]
  have hoff : ∀ j, Disjoint (range ((F.arc j).trans (F.edge j).somePath))
      (F.wall '' (univ ×ˢ {0})) := fun j => by
    have hside : Disjoint (F.wall '' (univ ×ˢ Ioi 0)) (F.wall '' (univ ×ˢ {0})) :=
      (disjoint_image_iff F.isOpenEmbedding_wall.injective).2
        (disjoint_prod.2 (Or.inr (disjoint_singleton_right.2 self_notMem_Ioi)))
    rw [Path.trans_range]
    have harc : range (F.arc j) ⊆ range F.handle := range_subset_iff.2 fun _ => mem_range_self _
    exact disjoint_union_left.2 ⟨F.disjoint_handle.mono_left harc,
      hside.mono_left (range_subset_iff.2 fun t =>
        ((F.edge j).somePath_mem t).2)⟩
  have hzero : ∀ j, F.label 2 (F.handle (-1, rayRoot p j)) = Multiplicative.ofAdd 1 := fun j => by
    obtain ⟨q, hq⟩ := F.arc_mem j (-1) ⟨le_rfl, by norm_num⟩
    have h0 : q.2 = 0 := (F.face_iff q _ hq).2.2 (by simp [rayRoot_pow_eq_one])
    rw [← hq, F.label_face, if_pos h0.ge]
  have hedge : L.holonomy (pmk ((F.arc 0).trans (F.edge 0).somePath)) = 1 := by
    rw [holonomy_of_subset L (some 2) _ ((hLb 2).symm ▸ subset_sdiff.2 ⟨hface 0, hoff 0⟩), hLg,
      hzero, hzero, inv_mul_cancel]
  have hacross : ∀ j, L.holonomy (pmk (F.across (-1) j)) = Multiplicative.ofAdd j := fun j => by
    rw [holonomy_of_subset L (some 1) _ ((hLb 1).symm ▸
      range_subset_iff.2 fun u => mem_range_self _), hLg, F.label_handle, F.label_handle,
      raySector_rayRoot, raySector_rayRoot, ofAdd_zero, inv_one, one_mul]
  have hℓ : L.holonomy (pmk ℓ) ≠ 1 := fun h => by
    have h1 := F.value_step (fun q => L.holonomy q) (fun q r => L.holonomy_trans q r) hγ 0
    rw [hedge, hacross, hacross, h, ofAdd_zero, inv_one, one_mul, one_mul] at h1
    exact F.next_ne 0 (ofAdd_eq_one.1 h1.symm)
  -- so it is not a product of commutators
  let χ : FundamentalGroup X x₀ →* Multiplicative (ZMod p) :=
    { toFun := fun g => L.holonomy g.toPath
      map_one' := L.holonomy_refl
      map_mul' := fun g g' => (L.holonomy_trans g'.toPath g.toPath).trans (mul_comm _ _) }
  refine ⟨x₀, Abelianization.of (FundamentalGroup.fromPath (pmk ℓ)), fun h => hℓ ?_, ?_⟩
  · exact (Abelianization.lift_apply_of χ _).symm.trans
      ((congrArg (Abelianization.lift χ) h).trans (map_one _))
  -- paths valued in the abelianisation
  let c : ∀ a : X, Path x₀ a := fun a => PathConnectedSpace.somePath x₀ a
  let V : ∀ {a b : X}, Path.Homotopic.Quotient a b →
      Abelianization (FundamentalGroup X x₀) := fun {a b} q =>
    Abelianization.of (FundamentalGroup.fromPath (((pmk (c a)).trans q).trans (pmk (c b)).symm))
  have hV : ∀ {a b d : X} (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b d),
      V (q.trans r) = V q * V r := fun {a b d} q r => by
    have key : ((pmk (c a)).trans (q.trans r)).trans (pmk (c d)).symm =
        (((pmk (c a)).trans q).trans (pmk (c b)).symm).trans
          (((pmk (c b)).trans r).trans (pmk (c d)).symm) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (pmk (c b)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    show Abelianization.of (FundamentalGroup.fromPath _) = _
    rw [key, mul_comm, ← map_mul]
    rfl
  have hVrefl : ∀ a : X, V (Path.Homotopic.Quotient.refl a) = 1 := fun a =>
    mul_eq_left.1 (show V (Path.Homotopic.Quotient.refl a) * V _ = _ by
      rw [← hV, Path.Homotopic.Quotient.trans_refl])
  have hVℓ : V (pmk ℓ) = Abelianization.of (FundamentalGroup.fromPath (pmk ℓ)) := by
    show Abelianization.of _ = _
    rw [show FundamentalGroup.fromPath (((pmk (c x₀)).trans (pmk ℓ)).trans (pmk (c x₀)).symm) =
      (FundamentalGroup.fromPath (pmk (c x₀)))⁻¹ *
        (FundamentalGroup.fromPath (pmk ℓ) * FundamentalGroup.fromPath (pmk (c x₀))) from rfl,
      map_mul, map_mul, map_inv, ← mul_assoc, mul_right_comm, inv_mul_cancel, one_mul]
  rw [← hVℓ, isOfFinOrder_iff_pow_eq_one]
  -- follow the face
  set u : ZMod p → Abelianization (FundamentalGroup X x₀) :=
    fun j => V (pmk (F.across (-1) j))
  obtain ⟨i, k, hik, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => F.next^[n] 0
  wlog hlt : i < k generalizing i k
  · exact this k i hik.symm heq.symm (by omega)
  set j₀ := F.next^[i] 0
  have follow : ∀ n, ∀ j, F.next^[n] j₀ = j →
      ∃ δ : Path (F.handle (-1, rayRoot p j₀)) (F.handle (-1, rayRoot p j)),
        range δ ⊆ range F.face ∧ V (pmk δ) = (u j₀)⁻¹ * V (pmk ℓ) ^ n * u j := by
    intro n
    induction n with
    | zero =>
      rintro j (rfl : j₀ = j)
      refine ⟨Path.refl _, range_subset_iff.2 fun _ => F.arc_mem j₀ (-1) ⟨le_rfl, by norm_num⟩,
        ?_⟩
      rw [Path.Homotopic.Quotient.mk_refl, hVrefl, pow_zero, mul_one, inv_mul_cancel]
    | succ n ih =>
      intro j hj
      rw [Function.iterate_succ_apply'] at hj
      subst hj
      obtain ⟨δ, hδ, hδV⟩ := ih _ rfl
      refine ⟨δ.trans ((F.arc _).trans (F.edge _).somePath),
        by rw [Path.trans_range]; exact union_subset hδ (hface _), ?_⟩
      have hstep := F.value_step (fun q => V q) (fun q r => hV q r) hγ (F.next^[n] j₀)
      rw [Path.Homotopic.Quotient.mk_trans, hV, hδV, hstep, pow_succ]
      simp only [u, ℓ, mul_assoc, mul_inv_cancel_left]
  have hper : F.next^[k - i] j₀ = j₀ := by
    show F.next^[k - i] (F.next^[i] 0) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  obtain ⟨δ, hδ, hδV⟩ := follow _ _ hper
  refine ⟨k - i, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [mk_eq_of_subset (isSimplyConnected_range F.isOpenEmbedding_face.isEmbedding) hδ
    (δ := Path.refl _) (range_subset_iff.2 fun _ => F.arc_mem j₀ (-1) ⟨le_rfl, by norm_num⟩),
    Path.Homotopic.Quotient.mk_refl, hVrefl, mul_comm _ (V (pmk ℓ) ^ (k - i)), mul_assoc,
    inv_mul_cancel, mul_one] at hδV
  exact hδV.symm

end ScharlemannFace

end Canon
