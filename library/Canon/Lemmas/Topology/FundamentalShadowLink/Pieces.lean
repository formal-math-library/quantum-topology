/-
The pieces of the complement of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The pieces of the link complement

The truncated tetrahedron without its edges is convex.  Its copies, two for each vertex, cover the
complement of the link, and a set of the complement is open when its trace on every copy is.

## Main definitions

* `FundamentalShadowLink.OpenPiece`, with its `hexagon`s, `triangle`s and their centres.
* `FundamentalShadowLink.Complement`, `FundamentalShadowLink.pieceMap`.

## Main results

* `FundamentalShadowLink.pieceMap_eq_iff`: the points that two pieces share.
* `FundamentalShadowLink.isOpen_iff_pieceMap`: the pieces give the topology.
* The complement is path connected and locally path connected, the piece is contractible.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

/-- The truncated tetrahedron without its edges. -/
def openPiece : Set (Fin 4 → ℝ) :=
  {p | ((∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1) ∧ ∀ i j, p i = 0 → p j = 0 → i = j}

/-- The truncated tetrahedron without its edges, as a space. -/
abbrev OpenPiece : Type := ↥openPiece

/-- The piece is convex. -/
theorem convex_openPiece : Convex ℝ openPiece := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simpa [show b = 1 by linarith] using hy
  refine ⟨⟨fun i => ⟨?_, ?_⟩, ?_⟩, fun i j hi hj => hx.2 i j ?_ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1.1 i).1) (mul_nonneg hb (hy.1.1 i).1)
  · calc a * x i + b * y i ≤ a * (2 / 3) + b * (2 / 3) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1.1 i).2 hb)
      _ = 2 / 3 := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.1.2, hy.1.2, mul_one, hab]
  all_goals
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj
  · nlinarith [mul_nonneg hb (hy.1.1 i).1, (hx.1.1 i).1]
  · nlinarith [mul_nonneg hb (hy.1.1 j).1, (hx.1.1 j).1]

/-- The centre of the hexagon opposite to the corner `j`. -/
def hexCentre (j : Fin 4) : OpenPiece :=
  ⟨fun k => if k = j then 0 else 1 / 3, ⟨fun k => by dsimp only; split_ifs <;> norm_num, by
    fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num⟩, fun k l hk hl => by
    simp only [ite_eq_left_iff, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, imp_false,
      not_not] at hk hl
    rw [hk, hl]⟩

/-- The centre of the triangle at the corner `i`. -/
def triCentre (i : Fin 4) : OpenPiece :=
  ⟨fun k => if k = i then 2 / 3 else 1 / 9, ⟨fun k => by dsimp only; split_ifs <;> norm_num, by
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num⟩, fun k l hk hl => by
    dsimp only at hk
    split_ifs at hk <;> norm_num at hk⟩

/-- A point of the triangle at `i` on the hexagon opposite to `j`. -/
def sideCentre (i j : Fin 4) (h : i ≠ j) : OpenPiece :=
  ⟨fun k => if k = i then 2 / 3 else if k = j then 0 else 1 / 6,
    ⟨fun k => by dsimp only; split_ifs <;> norm_num, by
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl h
          | (simp [Fin.sum_univ_four]; norm_num)⟩, fun k l hk hl => by
    have key : ∀ m, (if m = i then (2 : ℝ) / 3 else if m = j then 0 else 1 / 6) = 0 → m = j :=
      fun m hm => by split_ifs at hm with h1 h2 <;> first | exact h2 | norm_num at hm
    exact (key k hk).trans (key l hl).symm⟩

@[simp] theorem hexCentre_apply (j k : Fin 4) :
    (hexCentre j).1 k = if k = j then 0 else 1 / 3 := rfl

@[simp] theorem triCentre_apply (i k : Fin 4) :
    (triCentre i).1 k = if k = i then 2 / 3 else 1 / 9 := rfl

@[simp] theorem sideCentre_apply {i j : Fin 4} (h : i ≠ j) (k : Fin 4) :
    (sideCentre i j h).1 k = if k = i then 2 / 3 else if k = j then 0 else 1 / 6 := rfl

/-- The piece is nonempty. -/
instance : Nonempty OpenPiece := ⟨hexCentre 0⟩

/-- The piece is contractible. -/
instance : ContractibleSpace OpenPiece :=
  convex_openPiece.contractibleSpace ⟨_, (hexCentre 0).2⟩

/-- The piece is locally path connected. -/
instance : LocallyPathConnectedSpace OpenPiece := convex_openPiece.locallyPathConnectedSpace

/-- A convex condition cuts a preconnected set from the piece. -/
theorem isPreconnected_setOf_convex {s : Set (Fin 4 → ℝ)} (hs : Convex ℝ s) :
    IsPreconnected {q : OpenPiece | q.1 ∈ s} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have : Subtype.val '' {q : OpenPiece | q.1 ∈ s} = openPiece ∩ s := by
    ext p
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨q.2, hq⟩, fun ⟨hp, hp'⟩ => ⟨⟨p, hp⟩, hp', rfl⟩⟩
  rw [this]
  exact (convex_openPiece.inter hs).isPreconnected

/-- The points with a given value of one coordinate are preconnected. -/
theorem isPreconnected_setOf_apply_eq (k : Fin 4) (c : ℝ) :
    IsPreconnected {q : OpenPiece | q.1 k = c} :=
  isPreconnected_setOf_convex (s := {p | p k = c})
    (show Convex ℝ ((LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' {c}) from
      (convex_singleton c).linear_preimage _)

/-- The hexagon opposite to the corner `j`. -/
def hexagon (j : Fin 4) : Set OpenPiece := {q | q.1 j = 0}

/-- The triangle at the corner `i`. -/
def triangle (i : Fin 4) : Set OpenPiece := {q | q.1 i = 2 / 3}

/-- A hexagon is preconnected. -/
theorem isPreconnected_hexagon (j : Fin 4) : IsPreconnected (hexagon j) :=
  isPreconnected_setOf_apply_eq j 0

/-- A triangle is preconnected. -/
theorem isPreconnected_triangle (i : Fin 4) : IsPreconnected (triangle i) :=
  isPreconnected_setOf_apply_eq i (2 / 3)

theorem hexCentre_mem (j : Fin 4) : hexCentre j ∈ hexagon j := by simp [hexagon]

theorem triCentre_mem (i : Fin 4) : triCentre i ∈ triangle i := by simp [triangle]

theorem sideCentre_mem_triangle {i j : Fin 4} (h : i ≠ j) : sideCentre i j h ∈ triangle i := by
  simp [triangle]

theorem sideCentre_mem_hexagon {i j : Fin 4} (h : i ≠ j) : sideCentre i j h ∈ hexagon j := by
  simp [hexagon, h.symm]

/-- The piece with its coordinates permuted. -/
def permPiece (σ : Equiv.Perm (Fin 4)) : C(OpenPiece, OpenPiece) where
  toFun q := ⟨fun k => q.1 (σ.symm k),
    ⟨fun _ => q.2.1.1 _, (Equiv.sum_comp σ.symm q.1).trans q.2.1.2⟩,
    fun _ _ hk hl => σ.symm.injective (q.2.2 _ _ hk hl)⟩
  continuous_toFun := Continuous.subtype_mk (f := fun q : OpenPiece => fun k => q.1 (σ.symm k))
    (continuous_pi fun k => Continuous.comp (g := fun p : Fin 4 → ℝ => p (σ.symm k))
      (continuous_apply _) continuous_subtype_val) _

@[simp] theorem permPiece_apply (σ : Equiv.Perm (Fin 4)) (q : OpenPiece) (k : Fin 4) :
    (permPiece σ q).1 k = q.1 (σ.symm k) := rfl

/-- The point of the block of a point of the piece. -/
def OpenPiece.block (q : OpenPiece) : Block := ⟨q.1, q.2.1⟩

theorem OpenPiece.block_injective : Function.Injective OpenPiece.block :=
  fun _ _ h => Subtype.ext (congrArg (fun r : Block => r.1) h)

theorem OpenPiece.continuous_block : Continuous OpenPiece.block :=
  continuous_subtype_val.subtype_mk _

/-- The block is locally path connected. -/
instance : LocallyPathConnectedSpace Block :=
  show LocallyPathConnectedSpace
      ↥{p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} from
  Convex.locallyPathConnectedSpace _ (by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ⟨add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1), ?_⟩, ?_⟩
    · calc a * x i + b * y i ≤ a * (2 / 3) + b * (2 / 3) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
        _ = 2 / 3 := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one, hab])

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The points with two vanishing coordinates are closed. -/
theorem isClosed_setOf_two_zero :
    IsClosed {x : Fin g × Block × Bool | ∃ i j, i ≠ j ∧ x.2.1.1 i = 0 ∧ x.2.1.1 j = 0} := by
  have hc : ∀ i : Fin 4, Continuous fun x : Fin g × Block × Bool => x.2.1.1 i := fun i =>
    (continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have : {x : Fin g × Block × Bool | ∃ i j, i ≠ j ∧ x.2.1.1 i = 0 ∧ x.2.1.1 j = 0} =
      ⋃ i, ⋃ j, ⋃ _ : i ≠ j, {x | x.2.1.1 i = 0} ∩ {x | x.2.1.1 j = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ =>
      (isClosed_eq (hc i) continuous_const).inter (isClosed_eq (hc j) continuous_const)

/-- The link is closed. -/
theorem isClosed_link : IsClosed D.link := by
  refine (isQuotientMap_quot_mk (r := D.Glued)).isClosed_preimage.1 ?_
  convert isClosed_setOf_two_zero (g := g) using 1
  ext x
  exact D.mk_mem_link_iff x

/-- The complement of the link. -/
abbrev Complement : Type := ↥(D.linkᶜ)

/-- A point of the piece is off the link. -/
theorem mk_block_notMem_link (v : Fin g) (b : Bool) (q : OpenPiece) :
    Quot.mk D.Glued (v, q.block, b) ∉ D.link := fun h => by
  obtain ⟨i, j, hij, hi, hj⟩ := (D.mk_mem_link_iff _).1 h
  exact hij (q.2.2 i j hi hj)

/-- The piece of a vertex in a layer. -/
def pieceMap (v : Fin g) (b : Bool) : C(OpenPiece, D.Complement) :=
  ⟨fun q => ⟨Quot.mk D.Glued (v, q.block, b), D.mk_block_notMem_link v b q⟩,
    ((isQuotientMap_quot_mk (r := D.Glued)).continuous.comp (continuous_const.prodMk
      (OpenPiece.continuous_block.prodMk continuous_const))).subtype_mk _⟩

/-- The pieces cover the complement. -/
theorem exists_pieceMap_eq (x : D.Complement) : ∃ v b q, D.pieceMap v b q = x := by
  obtain ⟨⟨v, q, b⟩, hq⟩ := Quot.exists_rep (r := D.Glued) x.1
  refine ⟨v, b, ⟨q.1, q.2, fun i j hi hj => by_contra fun hij => x.2 ?_⟩, Subtype.ext hq⟩
  rw [← hq]
  exact (D.mk_mem_link_iff _).2 ⟨i, j, hij, hi, hj⟩

/-- The points that two pieces share. -/
theorem pieceMap_eq_iff {v w : Fin g} {b c : Bool} {q r : OpenPiece} :
    D.pieceMap v b q = D.pieceMap w c r ↔
      (v = w ∧ q = r ∧ (b = c ∨ ∃ j, q ∈ hexagon j)) ∨
        ∃ i, q ∈ triangle i ∧ (D.partner (v, i)).1 = w ∧ permPiece (D.gluing (v, i)) q = r ∧
          (D.flipLayer (v, i) b = c ∨ ∃ j, q ∈ hexagon j) := by
  refine Iff.trans Subtype.ext_iff (Iff.trans D.mk_eq_mk_iff ?_)
  refine or_congr ?_ (exists_congr fun i => and_congr_right fun hi => ?_)
  · refine and_congr_right fun _ => and_congr OpenPiece.block_injective.eq_iff Iff.rfl
  · refine and_congr_right fun _ => and_congr ?_ (or_congr Iff.rfl ?_)
    · exact (Equiv.refl _).injective.eq_iff.symm.trans
        ⟨fun h => OpenPiece.block_injective h, fun h => congrArg OpenPiece.block h⟩
    · constructor
      · rintro ⟨j, hj⟩
        exact ⟨(D.gluing (v, i)).symm j, hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨D.gluing (v, i) j, by simpa [acrossTriangle, permBlock, hexagon, OpenPiece.block] using hj⟩

/-- The two layers agree on a hexagon. -/
theorem pieceMap_not_eq {v : Fin g} {b : Bool} {q : OpenPiece} {j : Fin 4} (hq : q ∈ hexagon j) :
    D.pieceMap v (!b) q = D.pieceMap v b q :=
  D.pieceMap_eq_iff.2 (Or.inl ⟨rfl, rfl, Or.inr ⟨j, hq⟩⟩)

/-- A triangle is glued to one at the other end of the edge of the graph. -/
theorem pieceMap_flipLayer_permPiece {v : Fin g} {b : Bool} {q : OpenPiece} {i : Fin 4}
    (hq : q ∈ triangle i) :
    D.pieceMap (D.partner (v, i)).1 (D.flipLayer (v, i) b) (permPiece (D.gluing (v, i)) q) =
      D.pieceMap v b q :=
  (D.pieceMap_eq_iff.2 (Or.inr ⟨i, hq, rfl, rfl, Or.inl rfl⟩)).symm

/-- The pieces give the topology of the complement. -/
theorem isOpen_iff_pieceMap {U : Set D.Complement} :
    IsOpen U ↔ ∀ v b, IsOpen (D.pieceMap v b ⁻¹' U) := by
  refine ⟨fun h v b => h.preimage (D.pieceMap v b).continuous, fun h => ?_⟩
  have hO : IsOpen (Subtype.val '' U) := by
    refine (isQuotientMap_quot_mk (r := D.Glued)).isOpen_preimage.1 ?_
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨v, q, b⟩ := x
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (h v b)
    have hq : ∀ i j, q.1 i = 0 → q.1 j = 0 → i = j := fun i j hi hj => by_contra fun hij =>
      y.2 (hyx ▸ (D.mk_mem_link_iff _).2 ⟨i, j, hij, hi, hj⟩)
    have hqW : q.1 ∈ W := by
      have : (⟨q.1, q.2, hq⟩ : OpenPiece) ∈ Subtype.val ⁻¹' W := by
        rw [hWU, mem_preimage]
        exact (Subtype.ext hyx : y = D.pieceMap v b ⟨q.1, q.2, hq⟩) ▸ hy
      exact this
    have hN : ∀ᶠ z : Fin g × Block × Bool in 𝓝 (v, q, b), z.1 = v ∧ z.2.2 = b ∧ z.2.1.1 ∈ W ∧
        ¬∃ i j, i ≠ j ∧ z.2.1.1 i = 0 ∧ z.2.1.1 j = 0 := by
      have h1 : IsOpen {z : Fin g × Block × Bool | z.1 = v} :=
        (isOpen_discrete {v}).preimage continuous_fst
      have h2 : IsOpen {z : Fin g × Block × Bool | z.2.2 = b} :=
        (isOpen_discrete {b}).preimage (continuous_snd.comp continuous_snd)
      have h3 : IsOpen {z : Fin g × Block × Bool | z.2.1.1 ∈ W} :=
        hW.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      filter_upwards [h1.mem_nhds rfl, h2.mem_nhds rfl, h3.mem_nhds hqW,
        (isClosed_setOf_two_zero (g := g)).isOpen_compl.mem_nhds
          (fun ⟨i, j, hij, hi, hj⟩ => hij (hq i j hi hj))] with z z1 z2 z3 z4
      exact ⟨z1, z2, z3, z4⟩
    filter_upwards [hN] with z hz
    obtain ⟨w, r, c⟩ := z
    obtain ⟨rfl, rfl, hrW, hr⟩ := hz
    push Not at hr
    have hr' : ∀ i j, r.1 i = 0 → r.1 j = 0 → i = j :=
      fun i j hi hj => by_contra fun hij => hr i j hij hi hj
    refine ⟨D.pieceMap w c ⟨r.1, r.2, hr'⟩, ?_, rfl⟩
    have : (⟨r.1, r.2, hr'⟩ : OpenPiece) ∈ Subtype.val ⁻¹' W := hrW
    rw [hWU] at this
    exact this
  convert hO.preimage continuous_subtype_val
  exact (Subtype.val_injective.preimage_image U).symm

/-- The complement is locally path connected. -/
instance : LocallyPathConnectedSpace D.Complement :=
  have : LocallyPathConnectedSpace D.Space :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot D.Glued))
  D.isClosed_link.isOpen_compl.locallyPathConnectedSpace

/-- The complement is path connected. -/
instance : PathConnectedSpace D.Complement := by
  let v₀ : Fin g := ⟨0, D.pos⟩
  suffices h : ∀ x, Joined (D.pieceMap v₀ false (hexCentre 0)) x from
    ⟨⟨D.pieceMap v₀ false (hexCentre 0)⟩, fun x y => (h x).symm.trans (h y)⟩
  have hpiece : ∀ v b q r, Joined (D.pieceMap v b q) (D.pieceMap v b r) := fun v b q r =>
    ((PathConnectedSpace.joined q r).map (D.pieceMap v b).continuous)
  have hvert : ∀ v b, Joined (D.pieceMap v₀ false (hexCentre 0)) (D.pieceMap v b (hexCentre 0)) := by
    intro v b
    have hlayer : ∀ b c, Joined (D.pieceMap v b (hexCentre 0)) (D.pieceMap v c (hexCentre 0)) := by
      intro b c
      rcases Bool.eq_or_eq_not b c with rfl | rfl
      · exact Joined.refl _
      · rw [D.pieceMap_not_eq (hexCentre_mem 0)]
    refine Joined.trans ?_ (hlayer false b)
    induction D.connected v₀ v with
    | refl => exact Joined.refl _
    | @tail u w _ hstep ih =>
      obtain ⟨i, rfl⟩ := hstep
      refine ((ih fun b c => ?_).trans (hpiece u false _ (triCentre i))).trans ?_
      · rcases Bool.eq_or_eq_not b c with rfl | rfl
        · exact Joined.refl _
        · rw [D.pieceMap_not_eq (hexCentre_mem 0)]
      rw [← D.pieceMap_flipLayer_permPiece (triCentre_mem i)]
      exact (hpiece _ _ _ _).trans (hlayer _ false)
  intro x
  obtain ⟨v, b, q, rfl⟩ := D.exists_pieceMap_eq x
  exact (hvert v b).trans (hpiece v b _ q)

end FundamentalShadowLink
