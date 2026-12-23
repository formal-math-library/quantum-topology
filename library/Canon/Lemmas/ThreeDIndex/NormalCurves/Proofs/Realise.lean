/-
Every oriented normal multicurve is drawn by disjoint oriented simple closed curves.
-/
import Canon.Lemmas.NormalSurface.Skeleton.TargetLayout
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Induced
import Canon.Lemmas.ThreeDIndex.NormalCurves.Chains
import Canon.Lemmas.ThreeDIndex.NormalCurves.Proofs.Isotopic

/-!
# Drawing normal multicurves

The arcs of an oriented normal multicurve can be drawn in the truncation triangles so that they meet
on glued sides, head to tail.  They then form disjoint oriented simple closed curves.

## Main results

* `TuraevViro.GluedTetrahedra.NormalMulticurve.exists_hasArcs`: every multicurve is drawn by curves.
* `TuraevViro.GluedTetrahedra.NormalMulticurve.exists_equiv_quot`: the multicurves are the classes
  of oriented normal curves up to normal isotopy.
-/

noncomputable section

open Set Equiv NormalSurface

namespace NormalSurface

/-- **Layouts with standard ends.**  Any numbers of arcs at the corners of a face can be laid out
with equally spaced ends on the sides. -/
theorem exists_isArcLayout_spaced {a : Fin 4} {n : Fin 4 → ℕ} (ha : n a = 0) :
    ∃ L, IsArcLayout a n L ∧ ∀ b c, b ≠ a → c ≠ a → c ≠ b →
      layoutUnion n L ∩ edgeOf b c = spacedPoints (fun b c => n b + n c) ∩ edgeOf b c := by
  classical
  obtain ⟨E, hE⟩ := Published3.exists_isArcLayout a n
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, IsArcLayout a n L := by
    refine ⟨fun b i => if h : i < n b then E b ⟨i, h⟩ else ∅,
      Published3.Links.StraightArcs.isArcLayout_iff.2 ⟨ha, ?_⟩⟩
    convert hE using 3 with b i
    exact dif_pos i.2
  set Z := layoutUnion n L with hZ
  set W := spacedPoints (fun b c => n b + n c)
  have hez : ∀ y ∈ faceBoundary a, ∀ i,
      (skeletonMap Z W 1 y : Fin 4 → ℝ) i = 0 ↔ (y : Fin 4 → ℝ) i = 0 := fun y hy i => by
    obtain ⟨b, c, -, -, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
    exact skeletonMap_eq_zero_iff _ _ hbc hone hye i
  have h0 : IsArcLayout a (fun _ => 0) (fun _ _ => ∅) :=
    ⟨fun b i hi => absurd hi (Nat.not_lt_zero i), fun b i hi => absurd hi (Nat.not_lt_zero i),
      fun b c _ _ i j _ hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨ψ, hψ, hψe, -⟩ := h0.exists_isFaceMap h0 ((continuousOn_skeletonMap Z W a).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hone, hy⟩)
    (bijOn_skeletonMap_faceBoundary _ _ hone a) hez fun b i hi => absurd hi (Nat.not_lt_zero i)
  obtain ⟨h1, h2⟩ := hL.image_relabel hψ (fun b c hba hca hcb y hy z hz hlt => by
    rw [hψe (edgeOf_subset_faceBoundary hba hca hy), hψe (edgeOf_subset_faceBoundary hba hca hz)]
    exact skeletonMap_lt _ _ hcb.symm hone hy hz hlt) 1
  refine ⟨_, h1, fun b c hba hca hcb => ?_⟩
  have hcard := hL.encard_inter_edgeOf hba hca hcb
  refine (congrArg (· ∩ edgeOf b c) h2).trans (Eq.trans ?_ (image_skeletonMap_one Z W hcb.symm
    hL.cornerPoint_notMem cornerPoint_notMem_spacedPoints (finite_of_encard_eq_coe hcard)
      (hcard.trans (encard_spacedPoints_inter_edgeOf (fun b c _ => add_comm (n b) (n c))
        hcb.symm).symm)))
  ext y
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hy⟩
    obtain ⟨d, i, hi, hzd⟩ := mem_layoutUnion.1 hz
    have hze : z ∈ edgeOf b c :=
      (hψ.mem_edgeOf_iff ((hL.isCornerArc d i hi).subset_faceSet hzd) b c).1 hy
    exact ⟨z, ⟨hz, hze⟩, (hψe (edgeOf_subset_faceBoundary hba hca hze)).symm⟩
  · rintro ⟨z, ⟨hz, hze⟩, rfl⟩
    rw [← show ψ z = skeletonMap Z W 1 z from hψe (edgeOf_subset_faceBoundary hba hca hze)]
    exact ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩,
      (hψ.mem_edgeOf_iff (edgeOf_subset_faceSet hba hca hze) b c).2 hze⟩

/-- **Directed arcs.**  A corner arc is run through by a path in either direction. -/
theorem IsCornerArc.exists_directed {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}
    (hA : IsCornerArc a b A) {π : Perm (Fin 4)} (h0 : π 0 = a) (h2 : π 2 = b) :
    ∃ p : C(unitInterval, stdSimplex ℝ (Fin 4)), Function.Injective p ∧ range p = A ∧
      (∀ i, (p 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = π 3) ∧
      (∀ i, (p 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = π 1) ∧
      ∀ u ∈ Ioo 0 1, ∀ i, (p u : Fin 4 → ℝ) i = 0 ↔ i = a := by
  obtain ⟨k, l, h, p, hp, rfl, hl, hk, hi⟩ := Published3.isCornerArc_iff_exists_path.1
    (Published3.Links.StraightArcs.isCornerArc_iff.1 hA)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (k = π 1 ∧ l = π 3) ∨ (k = π 3 ∧ l = π 1) := by
    have hn : [π 0, π 2, π 1, π 3].Nodup :=
      (by decide : [(0 : Fin 4), 2, 1, 3].Nodup).map π.injective
    rw [h0, h2] at hn
    generalize π 1 = d at hn ⊢
    generalize π 3 = e at hn ⊢
    clear * - h hn
    revert a b d e k l
    decide
  · exact ⟨p, hp, rfl, hl, hk, hi⟩
  · let σ : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    refine ⟨p.comp σ, hp.comp unitInterval.symm_bijective.injective,
      unitInterval.symm_bijective.surjective.range_comp p, ?_, ?_, fun u hu => hi _ ?_⟩
    · rwa [show p.comp σ 0 = p 1 from congrArg p unitInterval.symm_zero]
    · rwa [show p.comp σ 1 = p 0 from congrArg p unitInterval.symm_one]
    · exact ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm hu.2,
        unitInterval.symm_zero ▸ unitInterval.strictAnti_symm hu.1⟩

end NormalSurface

namespace TuraevViro.GluedTetrahedra.NormalMulticurve

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (γ : T.NormalMulticurve)

/-- **Directed layouts match at glued sides.**  If the arcs of a multicurve are laid out with
standard ends, then an arc ends in a side exactly when another one begins on the glued side. -/
theorem out_across_iff (hT : T.IsOrientedIdeal)
    {L : T.Tet → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
    (hL : ∀ t a, IsArcLayout a (fun b => (γ.arcs t a b).length) (L t a))
    (hs : ∀ t a b c, b ≠ a → c ≠ a → c ≠ b →
      layoutUnion (fun b => (γ.arcs t a b).length) (L t a) ∩ edgeOf b c =
        spacedPoints (fun b c => (γ.arcs t a b).length + (γ.arcs t a c).length) ∩ edgeOf b c)
    {out : T.Tet → Fin 4 → stdSimplex ℝ (Fin 4) → Prop}
    (hout : ∀ t, ∀ σ : Perm (Fin 4), Perm.sign σ = 1 →
      ∀ k (hk : k < (γ.arcs t (σ 0) (σ 2)).length), ∀ x ∈ L t (σ 0) (σ 2) k,
        ((x : Fin 4 → ℝ) (σ 1) = 0 → (out t (σ 0) x ↔ (γ.arcs t (σ 0) (σ 2))[k] = true)) ∧
          ((x : Fin 4 → ℝ) (σ 3) = 0 → (out t (σ 0) x ↔ (γ.arcs t (σ 0) (σ 2))[k] = false)))
    {t : T.Tet} {a b : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ layoutUnion (fun b => (γ.arcs t a b).length) (L t a)) (hab : a ≠ b)
    (hb : (x : Fin 4 → ℝ) b = 0) :
    permPoint (T.gluingPerm t b) x ∈ layoutUnion
        (fun d => (γ.arcs (T.neighbourSide t b).1 (T.gluingPerm t b a) d).length)
        (L (T.neighbourSide t b).1 (T.gluingPerm t b a)) ∧
      (out (T.neighbourSide t b).1 (T.gluingPerm t b a) (permPoint (T.gluingPerm t b) x) ↔
        ¬ out t a x) := by
  classical
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  set g := T.gluingPerm t (π 1) with hg
  set t' := (T.neighbourSide t (π 1)).1
  set π' : Perm (Fin 4) := g * π * swap 2 3 with hπ'
  have h0 : π' 0 = g (π 0) := congrArg (fun x => g (π x)) (by decide)
  have h2 : π' 2 = g (π 3) := congrArg (fun x => g (π x)) (by decide)
  have h3 : π' 3 = g (π 2) := congrArg (fun x => g (π x)) (by decide)
  have hσ : Perm.sign π' = 1 := by
    rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, hg, hT.sign_gluingPerm, Perm.sign_swap (by decide)]
    rfl
  have hlist : sideCrossings γ.arcs t' π' = (sideCrossings γ.arcs t π).reverse.map not :=
    γ.sideCrossings_neighbourSide t π hπ
  have hne {i j : Fin 4} (h : i ≠ j) (σ : Perm (Fin 4)) : σ i ≠ σ j := σ.injective.ne h
  have hN : (γ.arcs t' (π' 0) (g (π 2))).length + (γ.arcs t' (π' 0) (g (π 3))).length =
      (γ.arcs t (π 0) (π 2)).length + (γ.arcs t (π 0) (π 3)).length := by
    have := congrArg List.length hlist
    simp only [sideCrossings, List.length_append, List.length_map, List.length_reverse, h2, h3]
      at this
    omega
  obtain ⟨hfin, hn, hx1⟩ := getElem?_sideCrossings (out := out t (π 0)) t hπ (hL t (π 0)) rfl
    fun σ hσ h0 k hk x hx => by
      simp only [← h0] at hk hx ⊢
      exact hout t σ hσ k hk x hx
  obtain ⟨-, hn', hx2⟩ := getElem?_sideCrossings (out := out t' (π' 0)) t' hσ (hL t' (π' 0)) rfl
    fun σ hσ h0 k hk x hx => by
      simp only [← h0] at hk hx ⊢
      exact hout t' σ hσ k hk x hx
  have hxe : x ∈ edgeOf (π 2) (π 3) := fun i hi2 hi3 => by
    obtain ⟨d, k, hk, hxd⟩ := mem_layoutUnion.1 hx
    obtain ⟨j, rfl⟩ := π.surjective i
    fin_cases j
    exacts [((hL t (π 0)).isCornerArc d k hk).subset_faceSet hxd, hb, (hi2 rfl).elim,
      (hi3 rfl).elim]
  have himg : layoutUnion (fun b => (γ.arcs t' (π' 0) b).length) (L t' (π' 0)) ∩
      edgeOf (π' 2) (π' 3) = permPoint g ''
        (layoutUnion (fun b => (γ.arcs t (π 0) b).length) (L t (π 0)) ∩ edgeOf (π 2) (π 3)) := by
    rw [hs t' _ _ _ (hne (by decide) π') (hne (by decide) π') (hne (by decide) π'),
      hs t _ _ _ (hne (by decide) π) (hne (by decide) π) (hne (by decide) π), h2, h3, edgeOf_comm]
    ext y
    obtain ⟨y, rfl⟩ := (permPoint g).surjective y
    rw [(permPoint g).injective.mem_set_image, mem_inter_iff, mem_inter_iff,
      permPoint_mem_edgeOf_iff]
    exact and_congr_left fun hy => permPoint_mem_spacedPoints_iff g hN
      (fun _ _ _ => add_comm _ _) (fun _ _ _ => add_comm _ _) hy
  have hgx := himg.superset ⟨x, ⟨hx, hxe⟩, rfl⟩
  have e1 := hx1 x ⟨hx, hxe⟩
  have e2 := hx2 _ hgx
  have hpos := ncard_lt_permPoint g (hne (by decide) π) hfin inter_subset_right ⟨hx, hxe⟩
  rw [← himg, ← h3, hn] at hpos
  rw [hlist, getElem?_reverse_map_not hpos, e1, Option.map_some, Option.some.injEq, ← decide_not,
    decide_eq_decide] at e2
  rw [h0] at hgx e2
  exact ⟨hgx.1, e2.symm⟩

/-- The arcs of a multicurve, numbered at every corner. -/
abbrev Arc : Type _ :=
  Σ z : T.Tet × Fin 4 × Fin 4, Fin (γ.arcs z.1 z.2.1 z.2.2).length

/-- The arcs of a multicurve drawn in the triangles with standard ends, with paths along them in
their directions. -/
structure Drawing where
  /-- The arcs. -/
  layout : T.Tet → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))
  /-- They are normal arcs. -/
  isArcLayout : ∀ t a, IsArcLayout a (fun b => (γ.arcs t a b).length) (layout t a)
  /-- They have standard ends. -/
  inter_edgeOf : ∀ t a b c, b ≠ a → c ≠ a → c ≠ b →
    layoutUnion (fun b => (γ.arcs t a b).length) (layout t a) ∩ edgeOf b c =
      spacedPoints (fun b c => (γ.arcs t a b).length + (γ.arcs t a c).length) ∩ edgeOf b c
  /-- The side where an arc begins is the last one in an ordering, the one where it ends is the
  second. -/
  ordering : γ.Arc → Perm (Fin 4)
  /-- They begin with the vertex of the triangle. -/
  ordering_zero : ∀ x, ordering x 0 = x.1.2.1
  /-- These orderings are even at the anticlockwise arcs. -/
  ordering_eq : ∀ (x : γ.Arc) (σ : Perm (Fin 4)), Perm.sign σ = 1 → σ 0 = x.1.2.1 →
    σ 2 = x.1.2.2 → ordering x = bif (γ.arcs x.1.1 x.1.2.1 x.1.2.2)[x.2] then σ else σ * swap 1 3
  /-- The paths. -/
  path : γ.Arc → C(unitInterval, stdSimplex ℝ (Fin 4))
  /-- They are injective. -/
  injective : ∀ x, Function.Injective (path x)
  /-- They run through the arcs. -/
  range_path : ∀ x, range (path x) = layout x.1.1 x.1.2.1 x.1.2.2 x.2
  /-- They begin in one side. -/
  path_zero : ∀ x i, (path x 0 : Fin 4 → ℝ) i = 0 ↔ i = x.1.2.1 ∨ i = ordering x 3
  /-- They end in another side. -/
  path_one : ∀ x i, (path x 1 : Fin 4 → ℝ) i = 0 ↔ i = x.1.2.1 ∨ i = ordering x 1
  /-- Between their ends they are inside the triangle. -/
  path_inner : ∀ x, ∀ u ∈ Ioo 0 1, ∀ i, (path x u : Fin 4 → ℝ) i = 0 ↔ i = x.1.2.1

/-- Every multicurve can be drawn. -/
theorem nonempty_drawing : Nonempty γ.Drawing := by
  choose L hL hs using fun t a => exists_isArcLayout_spaced (a := a)
    (n := fun b => (γ.arcs t a b).length) (by rw [γ.arcs_self]; rfl)
  have hA (x : γ.Arc) := (hL x.1.1 x.1.2.1).isCornerArc x.1.2.2 x.2 x.2.2
  choose π h0 h2 hπ using fun x : γ.Arc => (by decide +kernel : ∀ a b : Fin 4, b ≠ a → ∀ v : Bool,
    ∃ π : Perm (Fin 4), π 0 = a ∧ π 2 = b ∧ ∀ σ : Perm (Fin 4), Perm.sign σ = 1 → σ 0 = a →
      σ 2 = b → π = bif v then σ else σ * swap 1 3) _ _ (hA x).1
        (γ.arcs x.1.1 x.1.2.1 x.1.2.2)[x.2]
  choose p hp hr hp0 hp1 hi using fun x => (hA x).exists_directed (h0 x) (h2 x)
  exact ⟨⟨L, hL, hs, π, h0, hπ, p, hp, hr, hp0, hp1, hi⟩⟩

namespace Drawing

variable {γ} (D : γ.Drawing)

/-- A point lies on one arc only. -/
theorem eq_of_path_eq {x y : γ.Arc} (ht : x.1.1 = y.1.1) (ha : x.1.2.1 = y.1.2.1)
    {s u : unitInterval} (h : D.path x s = D.path y u) : x = y ∧ s = u := by
  obtain ⟨⟨t, a, b⟩, k⟩ := x
  obtain ⟨⟨t', a', b'⟩, k'⟩ := y
  obtain rfl : t = t' := ht
  obtain rfl : a = a' := ha
  by_cases hb : (b, (k : ℕ)) = (b', (k' : ℕ))
  · obtain ⟨rfl, hk⟩ := Prod.mk.inj hb
    obtain rfl := Fin.ext hk
    exact ⟨rfl, D.injective _ h⟩
  · refine (disjoint_left.1 ((D.isArcLayout t a).disjoint b k k.2 b' k' k'.2 hb)
      ((D.range_path ⟨(t, a, b), k⟩).subset ⟨s, rfl⟩) ?_).elim
    exact h ▸ (D.range_path ⟨(t, a, b'), k'⟩).subset ⟨u, rfl⟩

/-- Where a path meets a side, it begins or ends. -/
theorem side_cases {x : γ.Arc} {s : unitInterval} {i : Fin 4} (hi : i ≠ x.1.2.1)
    (h : (D.path x s : Fin 4 → ℝ) i = 0) :
    s = 0 ∧ i = D.ordering x 3 ∨ s = 1 ∧ i = D.ordering x 1 := by
  rcases Published3.eq_zero_or_eq_one_or_mem_Ioo s with rfl | rfl | hs
  · exact Or.inl ⟨rfl, ((D.path_zero x i).1 h).resolve_left hi⟩
  · exact Or.inr ⟨rfl, ((D.path_one x i).1 h).resolve_left hi⟩
  · exact (hi ((D.path_inner x s hs i).1 h)).elim

/-- The points of the arcs. -/
theorem mem_layoutUnion_iff {t : T.Tet} {a : Fin 4} {q : stdSimplex ℝ (Fin 4)} :
    q ∈ layoutUnion (fun b => (γ.arcs t a b).length) (D.layout t a) ↔
      ∃ x : γ.Arc, x.1.1 = t ∧ x.1.2.1 = a ∧ ∃ s, D.path x s = q := by
  rw [mem_layoutUnion]
  constructor
  · rintro ⟨b, k, hk, hq⟩
    exact ⟨⟨(t, a, b), k, hk⟩, rfl, rfl, (D.range_path ⟨(t, a, b), k, hk⟩).superset hq⟩
  · rintro ⟨x, rfl, rfl, s, rfl⟩
    exact ⟨x.1.2.2, x.2, x.2.2, (D.range_path x).subset ⟨s, rfl⟩⟩

/-- **Arcs meet head to tail.**  Where an arc ends in a side, another one begins on the glued side,
and conversely. -/
theorem exists_across (hT : T.IsOrientedIdeal) {x : γ.Arc} {s : unitInterval} {b : Fin 4}
    (hb : b ≠ x.1.2.1) (h : (D.path x s : Fin 4 → ℝ) b = 0) :
    ∃ y : γ.Arc, y.1.1 = (T.neighbourSide x.1.1 b).1 ∧ y.1.2.1 = T.gluingPerm x.1.1 b x.1.2.1 ∧
      ∃ u, (s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0) ∧
        D.path y u = permPoint (T.gluingPerm x.1.1 b) (D.path x s) := by
  let out (t : T.Tet) (a : Fin 4) (q : stdSimplex ℝ (Fin 4)) : Prop :=
    ∃ x : γ.Arc, x.1.1 = t ∧ x.1.2.1 = a ∧ D.path x 1 = q
  have hout (x : γ.Arc) (s : unitInterval) : out x.1.1 x.1.2.1 (D.path x s) ↔ s = 1 :=
    ⟨fun ⟨y, h1, h2, h⟩ => (D.eq_of_path_eq h1 h2 h).2.symm, fun h => ⟨x, rfl, rfl, h ▸ rfl⟩⟩
  obtain ⟨h1, h2⟩ := γ.out_across_iff hT D.isArcLayout D.inter_edgeOf (out := out)
    (fun t σ hσ k hk q hq => by
      obtain ⟨s, rfl⟩ := (D.range_path ⟨(t, σ 0, σ 2), k, hk⟩).superset hq
      have hx := D.ordering_eq ⟨(t, σ 0, σ 2), k, hk⟩ σ hσ rfl rfl
      have hne {i j : Fin 4} (h : i ≠ j) := σ.injective.ne h
      have h13 := hne (show (1 : Fin 4) ≠ 3 by decide)
      rw [hout ⟨(t, σ 0, σ 2), k, hk⟩ s]
      have h1 := fun h => D.side_cases (x := ⟨(t, σ 0, σ 2), k, hk⟩) (s := s) (i := σ 1)
        (hne (by decide)) h
      have h3 := fun h => D.side_cases (x := ⟨(t, σ 0, σ 2), k, hk⟩) (s := s) (i := σ 3)
        (hne (by decide)) h
      rw [hx] at h1 h3
      simp only [Fin.getElem_fin] at h1 h3
      cases hv : (γ.arcs t (σ 0) (σ 2))[k]
      · rw [hv] at h1 h3
        exact ⟨fun h => by simp [((h1 h).resolve_right fun e => h13 e.2).1],
          fun h => by simp [((h3 h).resolve_left fun e => h13 e.2.symm).1]⟩
      · rw [hv] at h1 h3
        exact ⟨fun h => by simp [((h1 h).resolve_left fun e => h13 e.2).1],
          fun h => by simp [((h3 h).resolve_right fun e => h13 e.2.symm).1]⟩)
    (D.mem_layoutUnion_iff.2 ⟨x, rfl, rfl, s, rfl⟩) hb.symm h
  obtain ⟨y, hy1, hy2, u, hu⟩ := D.mem_layoutUnion_iff.1 h1
  rw [← hu, ← hy1, ← hy2, hout, hout] at h2
  refine ⟨y, hy1, hy2, u, ?_, hu⟩
  have hx := D.side_cases hb h
  have hy := D.side_cases (x := y) (s := u) (i := T.gluingPerm x.1.1 b b)
    (hy2 ▸ (T.gluingPerm x.1.1 b).injective.ne hb) (by rw [hu, permPoint_apply, h])
  tauto

/-- The arcs lie in their triangles. -/
theorem path_mem_faceSet (x : γ.Arc) (s : unitInterval) : D.path x s ∈ faceSet x.1.2.1 :=
  ((D.isArcLayout _ _).isCornerArc _ x.2 x.2.2).subset_faceSet ((D.range_path x).subset ⟨s, rfl⟩)

/-- A point of the boundary on an arc lies in all its triangles on arcs. -/
theorem exists_path_eq (hT : T.IsOrientedIdeal) {x : γ.Arc} {s : unitInterval} {t : T.Tet}
    {a : Fin 4} {q : stdSimplex ℝ (Fin 4)} (hq : q ∈ faceSet a)
    (h : T.triangleChart x.1.1 x.1.2.1 (D.path x s) = T.triangleChart t a q) :
    ∃ y : γ.Arc, y.1.1 = t ∧ y.1.2.1 = a ∧ ∃ u,
      (x = y ∧ s = u ∨ s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0) ∧ D.path y u = q := by
  have hx := D.path_mem_faceSet x s
  by_cases hb : ∃ b, b ≠ x.1.2.1 ∧ (D.path x s : Fin 4 → ℝ) b = 0
  · obtain ⟨b, hb, h0⟩ := hb
    have hi : ∀ i, i ≠ x.1.2.1 → i ≠ b → (D.path x s : Fin 4 → ℝ) i ≠ 0 := fun i hia hib hi => by
      have h1 := D.side_cases hia hi
      have h2 := D.side_cases hb h0
      have := zero_ne_one (α := unitInterval)
      grind
    rcases triangleChart_eq_of_side hx hq hb h0 hi h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨x, rfl, rfl, s, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨y, hy1, hy2, u, hu, he⟩ := D.exists_across hT hb h0
      exact ⟨y, hy1, hy2, u, Or.inr hu, he⟩
  · push Not at hb
    obtain ⟨rfl, rfl, rfl⟩ := triangleChart_eq_of_interior hx hq hb h
    exact ⟨x, rfl, rfl, s, Or.inl ⟨rfl, rfl⟩, rfl⟩

/-- The arcs meet in their ends only. -/
theorem cases_of_chart_eq (hT : T.IsOrientedIdeal) {x y : γ.Arc} {s u : unitInterval}
    (h : T.triangleChart x.1.1 x.1.2.1 (D.path x s) =
      T.triangleChart y.1.1 y.1.2.1 (D.path y u)) :
    x = y ∧ s = u ∨ s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0 := by
  obtain ⟨z, h1, h2, v, hv, hz⟩ := D.exists_path_eq hT (D.path_mem_faceSet y u) h
  obtain ⟨rfl, rfl⟩ := D.eq_of_path_eq h1 h2 hz
  exact hv

/-- Where an arc ends another one begins. -/
theorem exists_next (hT : T.IsOrientedIdeal) (x : γ.Arc) : ∃ y : γ.Arc,
    T.triangleChart x.1.1 x.1.2.1 (D.path x 1) = T.triangleChart y.1.1 y.1.2.1 (D.path y 0) := by
  have hne : D.ordering x 1 ≠ x.1.2.1 := D.ordering_zero x ▸ (D.ordering x).injective.ne (by decide)
  have h0 := (D.path_one x (D.ordering x 1)).2 (Or.inr rfl)
  obtain ⟨y, h1, h2, u, hu, hy⟩ := D.exists_across hT hne h0
  obtain rfl := (hu.resolve_left fun h => one_ne_zero h.1).2
  refine ⟨y, ?_⟩
  rw [hy, h1, h2]
  exact (triangleChart_glue hne.symm (D.path_mem_faceSet x 1) h0).symm

end Drawing

/-- **Every oriented normal multicurve is drawn by normal curves.** -/
theorem exists_hasArcs (hT : T.IsOrientedIdeal) (γ : T.NormalMulticurve) :
    ∃ c : T.NormalCurves, c.HasArcs γ.arcs := by
  obtain ⟨D⟩ := γ.nonempty_drawing
  choose next hnext using D.exists_next hT
  have hinj : Function.Injective next := fun x y h => by
    have := D.cases_of_chart_eq hT ((hnext x).trans (h ▸ (hnext y).symm))
    simpa using this
  let σ : Perm γ.Arc := Equiv.ofBijective next (Finite.injective_iff_bijective.1 hinj)
  let P (x : γ.Arc) (s : ℝ) : M :=
    T.triangleChart x.1.1 x.1.2.1 (D.path x (projIcc 0 1 zero_le_one s))
  have hP (x : γ.Arc) (s : unitInterval) :
      P x s = T.triangleChart x.1.1 x.1.2.1 (D.path x s) := by
    simp only [P, projIcc_val]
  obtain ⟨n, curve, hcurve, hcP, hPc⟩ := ThreeDIndex.exists_circles_of_perm (σ := σ) (P := P)
    (fun x => by fun_prop) (fun x => (hP x 1).trans ((hnext x).trans (hP _ 0).symm))
    (fun x y s hs u hu h => by
      rcases D.cases_of_chart_eq hT ((hP x ⟨s, hs.1, hs.2.le⟩).symm.trans
        (h.trans (hP y ⟨u, hu.1, hu.2.le⟩))) with ⟨rfl, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
      exacts [⟨rfl, congrArg Subtype.val e⟩, (hu.2.ne (congrArg Subtype.val e)).elim,
        (hs.2.ne (congrArg Subtype.val e)).elim])
  have hpart (t : T.Tet) (a : Fin 4) :
      layoutUnion (fun b => (γ.arcs t a b).length) (D.layout t a) =
        {q ∈ faceSet a | ∃ i z, T.triangleChart t a q = curve i z} := by
    ext q
    rw [D.mem_layoutUnion_iff]
    constructor
    · rintro ⟨x, rfl, rfl, s, rfl⟩
      obtain ⟨i, r, m, -, h⟩ := hPc x
      exact ⟨D.path_mem_faceSet x s, i, _, (hP x s).symm.trans (h s s.2)⟩
    · rintro ⟨hq, i, z, h⟩
      obtain ⟨x, s, hs, hz⟩ := hcP i z
      obtain ⟨y, h1, h2, u, -, hy⟩ := D.exists_path_eq hT (x := x) (s := ⟨s, hs⟩) hq
        ((hP x ⟨s, hs⟩).symm.trans (hz.symm.trans h.symm))
      exact ⟨y, h1, h2, u, hy⟩
  let c : T.NormalCurves := ⟨n, curve, hcurve, fun i z => by
    obtain ⟨x, s, hs, hz⟩ := hcP i z
    exact hz ▸ SpineCalculus.surfaceMap_mem _ (hT.1 _ _), fun t a =>
      ⟨_, _, D.isArcLayout t a, hpart t a⟩⟩
  have hr (x : γ.Arc) : c.RunsAlong x.1.1 x.1.2.1 (D.layout x.1.1 x.1.2.1 x.1.2.2 x.2)
      (D.ordering x 3) (D.ordering x 1) := by
    obtain ⟨i, r, m, hm, h⟩ := hPc x
    exact ⟨i, D.path x, ⟨fun u => r + m * u, by fun_prop⟩, D.injective x, D.range_path x,
      (D.path_zero x _).2 (Or.inr rfl), (D.path_one x _).2 (Or.inr rfl),
      fun u v huv => (add_lt_add_iff_left r).2 (mul_lt_mul_of_pos_left huv hm),
      fun u => (hP x u).symm.trans (h u u.2)⟩
  refine ⟨c, fun t a => ⟨_, D.isArcLayout t a, hpart t a, ?_⟩⟩
  rintro π hπ rfl k hk
  have h := hr ⟨(t, π 0, π 2), k, hk⟩
  rw [D.ordering_eq ⟨(t, π 0, π 2), k, hk⟩ π hπ rfl rfl, Fin.getElem_fin] at h
  cases hv : (γ.arcs t (π 0) (π 2))[k] <;> rw [hv] at h <;> exact h

/-- **Oriented normal multicurves are the classes of oriented normal curves up to normal
isotopy.** -/
theorem exists_equiv_quot (hT : T.IsOrientedIdeal) :
    ∃ e : Quot (fun c c' : T.NormalCurves => c.IsNormallyIsotopic c') ≃ T.NormalMulticurve,
      ∀ c : T.NormalCurves, c.HasArcs (e (Quot.mk _ c)).arcs := by
  choose δ hδ using fun c : T.NormalCurves => (NormalCurves.existsUnique_hasArcs hT c).exists
  refine ⟨Equiv.ofBijective (Quot.lift δ fun c c' h => NormalMulticurve.ext
    ((NormalCurves.isNormallyIsotopic_iff hT.1 (hδ c) (hδ c')).1 h)) ⟨?_, fun γ => ?_⟩, hδ⟩
  · rintro ⟨c⟩ ⟨c'⟩ h
    exact Quot.sound ((NormalCurves.isNormallyIsotopic_iff hT.1 (hδ c) (hδ c')).2
      (congrArg arcs h))
  · obtain ⟨c, hc⟩ := γ.exists_hasArcs hT
    exact ⟨Quot.mk _ c, NormalMulticurve.ext ((hδ c).unique hc)⟩

end TuraevViro.GluedTetrahedra.NormalMulticurve

end
