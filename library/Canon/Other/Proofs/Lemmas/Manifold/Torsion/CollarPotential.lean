import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonRealisation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonWalk
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightEdges

/-!
# Homomorphisms on the one-chains of a collar

The collar of a core in a subdivision along flags is covered by the stars of its middle vertices,
each contracting in two straight stages to a point. So a homomorphism that vanishes on boundaries
is on each star a difference of values along these stages, these differ between two stars by a
constant weight of the pair, and it vanishes on cycles once this weight has a potential. On the
loop of a closed chain of corners its value is the sum of the weight along the steps.

## Main definitions

* `Canon.SmoothTriangulation.collarCoords`, `Canon.SmoothTriangulation.starValue`,
  `Canon.SmoothTriangulation.starWeight`.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.starWeight_add`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.hom_eq_zero_of_starWeight`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.hom_cornerLoop`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

open Classical in
/-- The coordinates of the points whose weight off the core is between `a` and `b`. -/
def collarCoords (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) (a b : ℝ) : Set (Fin T'.numVertices → ℝ) :=
  {y ∈ geometricRealization T'.complex |
    ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b}

open Classical in
/-- The weights with those off the core moved to one vertex. -/
def starPush (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) (v : Fin T'.numVertices) (y : Fin T'.numVertices → ℝ) :
    Fin T'.numVertices → ℝ :=
  (fun u => if F u ⊆ C then y u else 0) +
    (∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u) • Pi.single v 1

/-- The centre of the star of a middle vertex at the distance `lam`. -/
def starCentre (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices))
    (vtx : Finset (Fin T.numVertices) → Fin T'.numVertices) (lam : ℝ) (v : Fin T'.numVertices) :
    Fin T'.numVertices → ℝ :=
  (1 - lam) • Pi.single (vtx (F v ∩ C)) 1 + lam • Pi.single v 1

variable {A : Type} [AddCommGroup A]

/-- The value of a homomorphism on the two stages from the centre of a star. -/
def starValue (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices))
    (vtx : Finset (Fin T.numVertices) → Fin T'.numVertices) (lam : ℝ)
    (Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ A) (v : Fin T'.numVertices)
    (y : Fin T'.numVertices → ℝ) : A :=
  Φ (straightEdgeChain (starCentre F C vtx lam v) (starPush F C v y)) +
    Φ (straightEdgeChain (starPush F C v y) y)

/-- The difference of the values of two stars. -/
def starWeight (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices))
    (vtx : Finset (Fin T.numVertices) → Fin T'.numVertices) (lam : ℝ)
    (Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ A) (v w : Fin T'.numVertices) : A :=
  Φ (straightEdgeChain (starCentre F C vtx lam v)
      ((1 - lam) • Pi.single (vtx (F v ∩ C)) 1 + lam • Pi.single w 1)) -
    Φ (straightEdgeChain (starCentre F C vtx lam w)
      ((1 - lam) • Pi.single (vtx (F v ∩ C)) 1 + lam • Pi.single w 1))

theorem continuous_starPush (v : Fin T'.numVertices) : Continuous (starPush F C v) := by
  refine Continuous.add (continuous_pi fun u => ?_)
    ((continuous_finsetSum _ fun u _ => continuous_apply u).smul continuous_const)
  split_ifs <;> fun_prop

/-- The part of a collar on one simplex is convex. -/
theorem convex_collarPiece (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (C : Finset (Fin T.numVertices)) (a b : ℝ) (t : Finset (Fin T'.numVertices)) :
    Convex ℝ {y ∈ closedSimplex t |
      ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b} := by
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ p q hp hq hpq
  refine ⟨⟨convex_stdSimplex ℝ _ hy.1 hz.1 hp hq hpq,
    fun u hu => by simp [hy.2 u hu, hz.2 u hu]⟩, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (convex_Ioo a b) hy' hz' hp hq hpq

variable {a b lam : ℝ} {vtx : Finset (Fin T.numVertices) → Fin T'.numVertices}
  {Φ : singularChains (Fin T'.numVertices → ℝ) 1 →+ A}

/-- The part of a collar on a face lies in it. -/
theorem collarPiece_subset {t : Finset (Fin T'.numVertices)} (ht : t ∈ T'.complex.faces) :
    {y ∈ closedSimplex t |
      ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b} ⊆ collarCoords F C a b :=
  fun _ hy => ⟨mem_iUnion₂.2 ⟨t, ht, hy.1⟩, hy.2⟩

variable (h : T.IsFlagSubdivision T' F) (hvtx : ∀ s ∈ T.complex.faces, F (vtx s) = s)
  (hb : b ≤ 1) (hlam : lam ∈ Ioo a b) (ha : 0 ≤ a)
include h hvtx hb hlam ha

omit hlam ha in
/-- A point of the collar with weight at a vertex off the core has a vertex of the core below
it. -/
theorem IsFlagSubdivision.exists_below {y : Fin T'.numVertices → ℝ} (hy : y ∈ collarCoords F C a b)
    {v : Fin T'.numVertices} (hv : ¬F v ⊆ C) (hyv : y v ≠ 0) :
    ∃ t ∈ T'.complex.faces, y ∈ closedSimplex t ∧ v ∈ t ∧ (∀ u ∈ t, y u ≠ 0) ∧
      (F v ∩ C).Nonempty ∧ F (vtx (F v ∩ C)) = F v ∩ C ∧
        ∀ u ∈ t, F u ⊆ C → F u ⊆ F v ∩ C := by
  classical
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy.1
  set t := s.filter fun u => y u ≠ 0
  have hvt : v ∈ t := Finset.mem_filter.2 ⟨by_contra fun hvs => hyv (hys.2 v hvs), hyv⟩
  have ht : t ∈ T'.complex.faces :=
    (T'.complex.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ⟨v, hvt⟩
  have hyt : y ∈ closedSimplex t := ⟨hys.1, fun u hu => by
    by_contra hne
    exact hu (Finset.mem_filter.2 ⟨by_contra fun hus => hne (hys.2 u hus), hne⟩)⟩
  have hle : ∀ u ∈ t, F u ⊆ C → F u ⊆ F v ∩ C := fun u hu huC =>
    (h.chain t ht u hu v hvt).elim (fun hsub => Finset.subset_inter hsub huC)
      fun hsub => absurd (hsub.trans huC) hv
  obtain ⟨u, hu, huC⟩ : ∃ u ∈ t, F u ⊆ C := by
    by_contra hno
    push Not at hno
    have : ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u = 1 := by
      rw [← hys.1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
        by_contra hne
        exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ u,
          hno u (Finset.mem_filter.2 ⟨by_contra fun hus => hne (hys.2 u hus), hne⟩)⟩)
    exact (hy.2.2.trans_le hb).ne this
  have hne : (F v ∩ C).Nonempty := (h.nonempty u).mono (hle u hu huC)
  exact ⟨t, ht, hyt, hvt, fun u hu => (Finset.mem_filter.1 hu).2, hne,
    hvtx _ ((T.complex.isRelLowerSet_faces (h.face_mem v)).2 Finset.inter_subset_left hne), hle⟩

omit hvtx hb hlam ha in
/-- Vertices on a chain of faces span a face. -/
theorem IsFlagSubdivision.face_of_chain {s : Finset (Fin T'.numVertices)} (hs : s.Nonempty)
    (hc : ∀ u ∈ s, ∀ w ∈ s, F u ⊆ F w ∨ F w ⊆ F u) : s ∈ T'.complex.faces :=
  h.mem_faces_iff.2 ⟨hs, hc⟩

omit h hvtx hb ha in
/-- A mixture of a core vertex and a vertex off the core is in the collar. -/
theorem mixture_mem_piece {t : Finset (Fin T'.numVertices)} {c v : Fin T'.numVertices}
    (hc : c ∈ t) (hv : v ∈ t) (hcC : F c ⊆ C) (hvC : ¬F v ⊆ C) (h01 : lam ∈ Icc (0 : ℝ) 1) :
    (1 - lam) • Pi.single c 1 + lam • Pi.single v 1 ∈ {y ∈ closedSimplex t |
      ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b} := by
  classical
  refine ⟨⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ c) (single_mem_stdSimplex ℝ v)
    (sub_nonneg.2 h01.2) h01.1 (sub_add_cancel 1 lam), fun u hu => ?_⟩, ?_⟩
  · have h₁ : u ≠ c := fun e => hu (e ▸ hc)
    have h₂ : u ≠ v := fun e => hu (e ▸ hv)
    simp [h₁, h₂]
  · simpa [Finset.sum_add_distrib, Pi.single_apply, hcC, hvC] using hlam

omit h hvtx hb hlam ha in
/-- The push of a point to a star is in the simplices on its core vertices and that vertex. -/
theorem starPush_mem {y : Fin T'.numVertices → ℝ}
    (hy : y ∈ collarCoords F C a b) {v : Fin T'.numVertices} (hv : ¬F v ⊆ C)
    {t : Finset (Fin T'.numVertices)} (hvt : v ∈ t)
    (hcore : ∀ u, F u ⊆ C → y u ≠ 0 → u ∈ t) :
    starPush F C v y ∈ {y ∈ closedSimplex t |
      ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b} := by
  classical
  obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 hy.1
  set S := ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u
  have hS : ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), starPush F C v y u = S := by
    simp only [starPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, hv, not_false_eq_true, if_true, S]
    rw [Finset.sum_eq_zero fun u hu => if_neg (Finset.mem_filter.1 hu).2, zero_add]
  refine ⟨⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩, hS.symm ▸ hy.2⟩
  · have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => hys.1.1 u
    simp only [starPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    refine add_nonneg ?_ (mul_nonneg hS0 ?_) <;> split_ifs <;> first | exact hys.1.1 u | norm_num
  · simp only [starPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, Finset.sum_pi_single',
      Finset.mem_univ, if_true, mul_one]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hys.1.2
  · have huv : u ≠ v := fun e => hu (e ▸ hvt)
    simp only [starPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne huv,
      mul_zero, add_zero, ite_eq_right_iff]
    exact fun huC => by_contra fun hne => hu (hcore u huC hne)

variable (hΦ : ∀ d ∈ chainsWithin (collarCoords F C a b) 2, Φ (singularBoundary _ 1 d) = 0)
include hΦ

/-- The values of two stars differ by their weight. -/
theorem IsFlagSubdivision.starValue_sub {y : Fin T'.numVertices → ℝ}
    (hy : y ∈ collarCoords F C a b) {v w : Fin T'.numVertices} (hv : ¬F v ⊆ C) (hyv : y v ≠ 0)
    (hyw : y w ≠ 0) (hvw : F v ⊆ F w) :
    starValue F C vtx lam Φ v y - starValue F C vtx lam Φ w y =
      starWeight F C vtx lam Φ v w := by
  classical
  have hw : ¬F w ⊆ C := fun hwC => hv (hvw.trans hwC)
  obtain ⟨t, ht, hyt, hvt, -, hne, hcv, hle⟩ := h.exists_below hvtx hb hy hv hyv
  obtain ⟨-, -, -, -, -, hne', hcw, -⟩ := h.exists_below hvtx hb hy hw hyw
  have hwt : w ∈ t := by_contra fun hwt => hyw (hyt.2 w hwt)
  have h01 : lam ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hlam.1.le, hlam.2.le.trans hb⟩
  set cv := vtx (F v ∩ C)
  set cw := vtx (F w ∩ C)
  set core := t.filter fun u => F u ⊆ C
  have hmem : ∀ {u}, u ∈ core → u ∈ t ∧ F u ⊆ C := fun hu => Finset.mem_filter.1 hu
  have hcore : ∀ u, F u ⊆ C → y u ≠ 0 → u ∈ core := fun u huC hne =>
    Finset.mem_filter.2 ⟨by_contra fun hut => hne (hyt.2 u hut), huC⟩
  have hcvw : F cv ⊆ F cw := by rw [hcv, hcw]; exact Finset.inter_subset_inter_right hvw
  have hA : core ∪ {cv, v, w} ∈ T'.complex.faces := by
    refine h.face_of_chain ⟨v, by simp⟩ fun x hx z hz => ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hz
    have hc : ∀ u ∈ core, F u ⊆ F cv ∧ F u ⊆ F v ∧ F u ⊆ F w := fun u hu => by
      have := hle u (hmem hu).1 (hmem hu).2
      exact ⟨hcv ▸ this, this.trans Finset.inter_subset_left,
        this.trans (Finset.inter_subset_left.trans hvw)⟩
    have h₁ : F cv ⊆ F v := hcv ▸ Finset.inter_subset_left
    have h₂ : F cv ⊆ F w := h₁.trans hvw
    rcases hx with hx | rfl | rfl | rfl <;> rcases hz with hz | rfl | rfl | rfl
    exacts [h.chain t ht x (hmem hx).1 z (hmem hz).1, .inl (hc x hx).1, .inl (hc x hx).2.1,
      .inl (hc x hx).2.2, .inr (hc z hz).1, .inl subset_rfl, .inl h₁, .inl h₂,
      .inr (hc z hz).2.1, .inr h₁, .inl subset_rfl, .inl hvw,
      .inr (hc z hz).2.2, .inr h₂, .inr hvw, .inl subset_rfl]
  have hB : core ∪ {cv, cw, w} ∈ T'.complex.faces := by
    refine h.face_of_chain ⟨w, by simp⟩ fun x hx z hz => ?_
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hz
    have hc : ∀ u ∈ core, F u ⊆ F cv ∧ F u ⊆ F cw ∧ F u ⊆ F w := fun u hu => by
      have := hle u (hmem hu).1 (hmem hu).2
      exact ⟨hcv ▸ this, (hcv ▸ this : F u ⊆ F cv).trans hcvw,
        this.trans (Finset.inter_subset_left.trans hvw)⟩
    have h₁ : F cw ⊆ F w := hcw ▸ Finset.inter_subset_left
    have h₂ : F cv ⊆ F w := hcvw.trans h₁
    rcases hx with hx | rfl | rfl | rfl <;> rcases hz with hz | rfl | rfl | rfl
    exacts [h.chain t ht x (hmem hx).1 z (hmem hz).1, .inl (hc x hx).1, .inl (hc x hx).2.1,
      .inl (hc x hx).2.2, .inr (hc z hz).1, .inl subset_rfl, .inl hcvw, .inl h₂,
      .inr (hc z hz).2.1, .inr hcvw, .inl subset_rfl, .inl h₁,
      .inr (hc z hz).2.2, .inr h₂, .inr h₁, .inl subset_rfl]
  have hcvC : F cv ⊆ C := hcv ▸ Finset.inter_subset_right
  have hcwC : F cw ⊆ C := hcw ▸ Finset.inter_subset_right
  have hsv : ∀ u, F u ⊆ C → y u ≠ 0 → u ∈ t := fun u _ hne =>
    by_contra fun hut => hne (hyt.2 u hut)
  have tri := fun {s : Finset (Fin T'.numVertices)} (hs : s ∈ T'.complex.faces) =>
    @hom_straight_triangle _ _ _ _ _ _ Φ hΦ _ (convex_collarPiece F C a b s) (collarPiece_subset hs)
  -- the triangle at the point
  have t1 := tri ht (starPush_mem hy hv hvt hsv)
    (starPush_mem hy hw hwt hsv) (⟨hyt, hy.2⟩ : y ∈ {z ∈ closedSimplex t |
      ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), z u ∈ Ioo a b})
  have inA : ∀ u ∈ [cv, v, w], u ∈ core ∪ ({cv, v, w} : Finset _) := by simp
  have inB : ∀ u ∈ [cv, cw, w], u ∈ core ∪ ({cv, cw, w} : Finset _) := by simp
  have hcA : ∀ u, F u ⊆ C → y u ≠ 0 → u ∈ core ∪ ({cv, v, w} : Finset _) := fun u huC hne =>
    Finset.mem_union_left _ (hcore u huC hne)
  have hcB : ∀ u, F u ⊆ C → y u ≠ 0 → u ∈ core ∪ ({cv, cw, w} : Finset _) := fun u huC hne =>
    Finset.mem_union_left _ (hcore u huC hne)
  have pvA := mixture_mem_piece (a := a) (b := b) hlam (inA cv (by simp)) (inA v (by simp))
    hcvC hv h01
  have mA := mixture_mem_piece (a := a) (b := b) hlam (inA cv (by simp)) (inA w (by simp))
    hcvC hw h01
  have mB := mixture_mem_piece (a := a) (b := b) hlam (inB cv (by simp)) (inB w (by simp))
    hcvC hw h01
  have pwB := mixture_mem_piece (a := a) (b := b) hlam (inB cw (by simp)) (inB w (by simp))
    hcwC hw h01
  have svA := starPush_mem hy hv (inA v (by simp)) hcA
  have swA := starPush_mem hy hw (inA w (by simp)) hcA
  have swB := starPush_mem hy hw (inB w (by simp)) hcB
  have t2 := tri hA pvA svA swA
  have t3 := tri hA pvA mA swA
  have t4 := tri hB pwB mB swB
  simp only [starValue, starWeight, starCentre]
  linear_combination (norm := abel) t1 - t2 + t3 - t4

/-- The weights of stars add. -/
theorem IsFlagSubdivision.starWeight_add {u v w : Fin T'.numVertices} (hu : ¬F u ⊆ C)
    (hne : (F u ∩ C).Nonempty) (huv : F u ⊆ F v) (hvw : F v ⊆ F w) :
    starWeight F C vtx lam Φ u w =
      starWeight F C vtx lam Φ u v + starWeight F C vtx lam Φ v w := by
  classical
  have hlam0 : 0 < lam := ha.trans_lt hlam.1
  have hlam1 : lam ≤ 1 := hlam.2.le.trans hb
  set c := vtx (F u ∩ C)
  have hc : F c = F u ∩ C :=
    hvtx _ ((T.complex.isRelLowerSet_faces (h.face_mem u)).2 Finset.inter_subset_left hne)
  have hcC : F c ⊆ C := hc ▸ Finset.inter_subset_right
  have hv : ¬F v ⊆ C := fun e => hu (huv.trans e)
  have hw : ¬F w ⊆ C := fun e => hv (hvw.trans e)
  set y : Fin T'.numVertices → ℝ := (1 - lam) • Pi.single c 1 +
    (lam / 3) • (Pi.single u 1 + Pi.single v 1 + Pi.single w 1)
  have hpos : ∀ x, (x = u ∨ x = v ∨ x = w) → y x ≠ 0 := fun x hx => by
    have hxC : ¬F x ⊆ C := by rcases hx with rfl | rfl | rfl <;> assumption
    have hxc : x ≠ c := fun e => hxC (e ▸ hcC)
    have h0 : ∀ z : Fin T'.numVertices, (0 : ℝ) ≤ (Pi.single z 1 : Fin T'.numVertices → ℝ) x :=
      fun z => by rw [Pi.single_apply]; split_ifs <;> norm_num
    have : (1 : ℝ) ≤ (Pi.single u 1 : Fin T'.numVertices → ℝ) x +
        (Pi.single v 1 : Fin T'.numVertices → ℝ) x +
        (Pi.single w 1 : Fin T'.numVertices → ℝ) x := by
      have := h0 u; have := h0 v; have := h0 w
      rcases hx with rfl | rfl | rfl <;> simp only [Pi.single_eq_same] at * <;> linarith
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hxc, mul_zero,
      zero_add]
    exact mul_ne_zero (by positivity) (by linarith)
  have hface : ({c, u, v, w} : Finset _) ∈ T'.complex.faces := by
    refine h.face_of_chain (Finset.insert_nonempty _ _) fun x hx z hz => ?_
    have hcu : F c ⊆ F u := hc ▸ Finset.inter_subset_left
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
    exacts [.inl subset_rfl, .inl hcu, .inl (hcu.trans huv), .inl (hcu.trans (huv.trans hvw)),
      .inr hcu, .inl subset_rfl, .inl huv, .inl (huv.trans hvw),
      .inr (hcu.trans huv), .inr huv, .inl subset_rfl, .inl hvw,
      .inr (hcu.trans (huv.trans hvw)), .inr (huv.trans hvw), .inr hvw, .inl subset_rfl]
  have hy : y ∈ collarCoords F C a b := by
    refine collarPiece_subset hface ⟨⟨⟨fun x => ?_, ?_⟩, fun x hx => ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ 1 - lam := by linarith
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> positivity
    · simp [y, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [y, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · have e : ∑ x ∈ Finset.univ.filter (fun x => ¬F x ⊆ C), y x = lam := by
        simp [y, Finset.sum_add_distrib, Pi.single_apply, hcC, hu, hv, hw]
        ring
      rw [e]; exact hlam
  rw [← h.starValue_sub hvtx hb hlam ha hΦ hy hu (hpos u (.inl rfl)) (hpos v (.inr (.inl rfl))) huv,
    ← h.starValue_sub hvtx hb hlam ha hΦ hy hv (hpos v (.inr (.inl rfl)))
      (hpos w (.inr (.inr rfl))) hvw,
    ← h.starValue_sub hvtx hb hlam ha hΦ hy hu (hpos u (.inl rfl)) (hpos w (.inr (.inr rfl)))
      (huv.trans hvw)]
  abel

/-- In a star the homomorphism is the change of the value of the star. -/
theorem IsFlagSubdivision.hom_edge_of_star {σ : SingularSimplex (Fin T'.numVertices → ℝ) 1}
    (hσ : range σ ⊆ collarCoords F C a b) {v : Fin T'.numVertices} (hv : ¬F v ⊆ C)
    (hσv : ∀ t, σ t v ≠ 0) :
    Φ σ.toChain = starValue F C vtx lam Φ v (σ (stdSimplex.vertex 1)) -
      starValue F C vtx lam Φ v (σ (stdSimplex.vertex 0)) := by
  classical
  have h01 : lam ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hlam.1.le, hlam.2.le.trans hb⟩
  let τ : SingularSimplex (Fin T'.numVertices → ℝ) 1 :=
    ⟨fun t => starPush F C v (σ t), (continuous_starPush v).comp σ.continuous⟩
  have key : ∀ t, ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • τ t + r • σ t ∈ collarCoords F C a b ∧
      (1 - r) • starCentre F C vtx lam v + r • τ t ∈ collarCoords F C a b := fun t r hr => by
    have hy := hσ ⟨t, rfl⟩
    obtain ⟨s, hs, hys, hvs, -, hne, hc, hle⟩ := h.exists_below hvtx hb hy hv (hσv t)
    have hcore : ∀ u, F u ⊆ C → σ t u ≠ 0 → u ∈ s := fun u _ hne =>
      by_contra fun hu => hne (hys.2 u hu)
    refine ⟨collarPiece_subset hs (convex_collarPiece F C a b s
      (starPush_mem hy hv hvs hcore) ⟨hys, hy.2⟩ (sub_nonneg.2 hr.2) hr.1
      (sub_add_cancel 1 r)), ?_⟩
    set s' := s.filter (fun u => F u ⊆ C) ∪ {vtx (F v ∩ C), v}
    have hs' : s' ∈ T'.complex.faces := by
      refine h.face_of_chain ⟨v, by simp [s']⟩ fun x hx z hz => ?_
      simp only [s', Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hx hz
      have hcv : F (vtx (F v ∩ C)) ⊆ F v := hc.le.trans Finset.inter_subset_left
      rcases hx with ⟨hx, hxC⟩ | rfl | rfl <;> rcases hz with ⟨hz, hzC⟩ | rfl | rfl
      exacts [h.chain s hs x hx z hz, .inl ((hle x hx hxC).trans hc.ge),
        .inl ((hle x hx hxC).trans Finset.inter_subset_left), .inr ((hle z hz hzC).trans hc.ge),
        .inl subset_rfl, .inl hcv, .inr ((hle z hz hzC).trans Finset.inter_subset_left),
        .inr hcv, .inl subset_rfl]
    exact collarPiece_subset hs' (convex_collarPiece F C a b s'
      (mixture_mem_piece (a := a) (b := b) hlam (by simp [s']) (by simp [s'])
        (hc.le.trans Finset.inter_subset_right) hv h01)
      (starPush_mem hy hv (by simp [s']) fun u huC hne => by
        simp [s', huC, hcore u huC hne])
      (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r))
  have e₁ := hom_edge_deformed hΦ (σ := σ) (τ := τ) fun t r hr => (key t r hr).1
  have e₂ := hom_edge_deformed hΦ (σ := τ)
    (τ := ContinuousMap.const _ (starCentre F C vtx lam v)) fun t r hr => (key t r hr).2
  have hconst : Φ (SingularSimplex.toChain (ContinuousMap.const _ (starCentre F C vtx lam v) :
      SingularSimplex (Fin T'.numVertices → ℝ) 1)) = 0 := by
    rw [← hom_straight_self hΦ (p := starCentre F C vtx lam v) (by
      have := (key (stdSimplex.vertex 0) 0 ⟨le_rfl, zero_le_one⟩).2
      simpa using this)]
    refine congrArg Φ (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
    have := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at this
    rw [straightSimplex_apply, Fin.sum_univ_two]
    simp [← add_smul, this]
  simp only [starValue]
  simp only [τ, ContinuousMap.coe_mk, ContinuousMap.const_apply] at e₁ e₂
  linear_combination (norm := abel) e₁ + e₂ + hconst

/-- The homomorphism vanishes on cycles once the weights of stars have a potential. -/
theorem IsFlagSubdivision.hom_eq_zero_of_starWeight (φ : Fin T'.numVertices → A)
    (hφ : ∀ v w, ¬F v ⊆ C → (F v ∩ C).Nonempty → F v ⊆ F w →
      starWeight F C vtx lam Φ v w = φ v - φ w)
    {c : singularChains (Fin T'.numVertices → ℝ) 1} (hc : c ∈ chainsWithin (collarCoords F C a b) 1)
    (hc0 : singularBoundary _ 0 c = 0) : Φ c = 0 := by
  classical
  have hex : ∀ y ∈ collarCoords F C a b, ∃ v, ¬F v ⊆ C ∧ y v ≠ 0 := fun y hy => by
    obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha.trans_lt hy.2.1).ne'
    exact ⟨v, (Finset.mem_filter.1 hv).2, hne⟩
  have hindep : ∀ y ∈ collarCoords F C a b, ∀ v w, ¬F v ⊆ C → ¬F w ⊆ C → y v ≠ 0 → y w ≠ 0 →
      starValue F C vtx lam Φ v y - φ v = starValue F C vtx lam Φ w y - φ w := by
    intro y hy v w hv hw hyv hyw
    have main : ∀ v w, ¬F v ⊆ C → y v ≠ 0 → y w ≠ 0 → F v ⊆ F w →
        starValue F C vtx lam Φ v y - φ v = starValue F C vtx lam Φ w y - φ w := by
      intro v w hv hyv hyw hvw
      obtain ⟨-, -, -, -, -, hne, -, -⟩ := h.exists_below hvtx hb hy hv hyv
      have e := (h.starValue_sub hvtx hb hlam ha hΦ hy hv hyv hyw hvw).trans (hφ v w hv hne hvw)
      linear_combination (norm := abel) e
    obtain ⟨t, ht, hyt, hvt, -, -, -, -⟩ := h.exists_below hvtx hb hy hv hyv
    rcases h.chain t ht v hvt w (by_contra fun hwt => hyw (hyt.2 w hwt)) with e | e
    exacts [main v w hv hyv hyw e, (main w v hw hyw hyv e).symm]
  let p : (Fin T'.numVertices → ℝ) → A := fun y =>
    if hy : ∃ v, ¬F v ⊆ C ∧ y v ≠ 0 then starValue F C vtx lam Φ hy.choose y - φ hy.choose else 0
  have hp : ∀ y ∈ collarCoords F C a b, ∀ v, ¬F v ⊆ C → y v ≠ 0 →
      p y = starValue F C vtx lam Φ v y - φ v := fun y hy v hv hyv => by
    have hy' : ∃ v, ¬F v ⊆ C ∧ y v ≠ 0 := ⟨v, hv, hyv⟩
    simp only [p, dif_pos hy']
    exact hindep y hy _ v hy'.choose_spec.1 hv hy'.choose_spec.2 hyv
  refine hom_eq_zero_of_potential hΦ
    (U := fun v : {v // ¬F v ⊆ C} => {y : Fin T'.numVertices → ℝ | y v.1 ≠ 0})
    (fun v => isOpen_ne_fun (continuous_apply _) continuous_const)
    (fun y hy => by obtain ⟨v, hv, hne⟩ := hex y hy; exact mem_iUnion.2 ⟨⟨v, hv⟩, hne⟩) p
    (fun σ hσ ⟨v, hσv⟩ => ?_) hc hc0
  rw [h.hom_edge_of_star hvtx hb hlam ha hΦ hσ v.2 fun t => hσv ⟨t, rfl⟩,
    hp _ (hσ ⟨_, rfl⟩) v.1 v.2 (hσv ⟨_, rfl⟩), hp _ (hσ ⟨_, rfl⟩) v.1 v.2 (hσv ⟨_, rfl⟩)]
  abel

/-- On the loop through the weights of a closed chain of corners the homomorphism is minus the sum
of the weight along the steps. -/
theorem IsFlagSubdivision.hom_cornerLoop {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    {G : Finset (Finset (Fin T.numVertices))} (hG : ∀ g ∈ G, IsMiddleFace T.complex.faces C g)
    {P : ℕ → RibbonCorner (Fin T.numVertices)} {m : ℕ} (hper : P m = P 0)
    (hP : ∀ i, IsRibbonCorner T.complex.faces C G (P i))
    (hstep : ∀ i < m, IsRibbonStep (P i) (P (i + 1))) :
    ∑ i ∈ Finset.range m, Φ (straightEdgeChain
        ((1 - lam) • (cornerWeights vtx δ (P i)).1 + lam • (cornerWeights vtx δ (P i)).2)
        ((1 - lam) • (cornerWeights vtx δ (P (i + 1))).1 +
          lam • (cornerWeights vtx δ (P (i + 1))).2)) =
      -∑ i ∈ Finset.range m,
        stepWeight (fun x g => starWeight F C vtx lam Φ (vtx x) (vtx g)) (P i) (P (i + 1)) := by
  classical
  set Q : ℕ → Fin T'.numVertices → ℝ := fun i =>
    (1 - lam) • (cornerWeights vtx δ (P i)).1 + lam • (cornerWeights vtx δ (P i)).2
  have hlam0 : 0 < lam := ha.trans_lt hlam.1
  have hlam1 : lam ≤ 1 := hlam.2.le.trans hb
  set π : ℕ → A := fun i => starValue F C vtx lam Φ (vtx (P i).2.2) (Q i)
  -- both middle vertices of a corner have weight
  have hQ : ∀ i, Q i (vtx (P i).2.1) ≠ 0 ∧ Q i (vtx (P i).2.2) ≠ 0 ∧
      ¬F (vtx (P i).2.1) ⊆ C ∧ ¬F (vtx (P i).2.2) ⊆ C ∧
        F (vtx (P i).2.1) ⊆ F (vtx (P i).2.2) := fun i => by
    obtain ⟨k₁, k₂, k₃⟩ := mem_faces_of_isRibbonCorner hG (hP i)
    have hxg : vtx (P i).2.1 ≠ vtx (P i).2.2 := fun e => (hP i).middle_notMem (by
      rw [← hvtx _ k₂, e, hvtx _ k₃]; exact (hP i).side_mem)
    have n₂ : ¬F (vtx (P i).2.1) ⊆ C := by rw [hvtx _ k₂]; exact (hP i).middle.not_subset
    have n₃ : ¬F (vtx (P i).2.2) ⊆ C := by rw [hvtx _ k₃]; exact (hG _ (hP i).side_mem).not_subset
    have c₂ := (cornerWeights_split (δ := δ) hvtx hG (hP i)).1 _ n₂
    have c₃ := (cornerWeights_split (δ := δ) hvtx hG (hP i)).1 _ n₃
    refine ⟨?_, ?_, n₂, n₃, by rw [hvtx _ k₂, hvtx _ k₃]; exact (hP i).le_side⟩
    · simp only [Q, Pi.add_apply, Pi.smul_apply, c₂]
      simp [cornerWeights, Pi.single_eq_of_ne hxg, hlam0.ne', hδ.1.ne']
    · simp only [Q, Pi.add_apply, Pi.smul_apply, c₃]
      simp [cornerWeights, Pi.single_eq_of_ne hxg.symm, hlam0.ne', (sub_pos.2 hδ.2).ne']
  have hstepval : ∀ i < m, Φ (straightEdgeChain (Q i) (Q (i + 1))) = π (i + 1) - π i -
      stepWeight (fun x g => starWeight F C vtx lam Φ (vtx x) (vtx g)) (P i) (P (i + 1)) := by
    intro i hi
    have hflag : ∀ j, (j = i ∨ j = i + 1) → ∀ u, (F u = (P j).1 ∨ F u = (P j).2.1 ∨
        F u = (P j).2.2) → u ∈ Finset.univ.filter fun u => F u ∈ cornerFlag (P i) (P (i + 1)) :=
      fun j hj u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, by
        rcases hj with rfl | rfl <;> rcases hu with e | e | e <;> simp [cornerFlag, e]⟩
    have ht : (Finset.univ.filter fun u => F u ∈ cornerFlag (P i) (P (i + 1))) ∈
        T'.complex.faces := by
      refine h.face_of_chain ⟨_, hflag i (.inl rfl) (vtx (P i).2.1)
        (.inr (.inl (hvtx _ (mem_faces_of_isRibbonCorner hG (hP i)).2.1)))⟩ fun x hx z hz => ?_
      exact (hstep i hi).chain _ (Finset.mem_filter.1 hx).2 _ (Finset.mem_filter.1 hz).2
    have hin : ∀ j, (j = i ∨ j = i + 1) → Q j ∈ {y ∈ closedSimplex
        (Finset.univ.filter fun u => F u ∈ cornerFlag (P i) (P (i + 1))) |
        ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), y u ∈ Ioo a b} := fun j hj => by
      obtain ⟨⟨s₁, z₁⟩, s₂, z₂⟩ :=
        cornerWeights_mem_closedSimplex h hδ hvtx hG (hP j) (hflag j hj)
      refine ⟨⟨convex_stdSimplex ℝ _ s₁ s₂ (sub_nonneg.2 hlam1) hlam0.le (sub_add_cancel 1 lam),
        fun u hu => by simp [Q, z₁ u hu, z₂ u hu]⟩, ?_⟩
      obtain ⟨o₁, o₂, -⟩ := cornerWeights_split (δ := δ) hvtx hG (hP j)
      have e₁ : ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C), (cornerWeights vtx δ (P j)).1 u = 0 :=
        Finset.sum_eq_zero fun u hu => o₁ u (Finset.mem_filter.1 hu).2
      have e₂ : ∑ u ∈ Finset.univ.filter (fun u => ¬F u ⊆ C),
          (cornerWeights vtx δ (P j)).2 u = 1 := by
        rw [← s₂.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu => o₂ u (by_contra fun e =>
          hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, e⟩))
      simp [Q, Finset.sum_add_distrib, ← Finset.mul_sum, e₁, e₂, hlam]
    have hedge : ∀ v, ¬F v ⊆ C → Q i v ≠ 0 → Q (i + 1) v ≠ 0 →
        Φ (straightEdgeChain (Q i) (Q (i + 1))) =
          starValue F C vtx lam Φ v (Q (i + 1)) - starValue F C vtx lam Φ v (Q i) := by
      intro v hv h₀ h₁
      have := h.hom_edge_of_star hvtx hb hlam ha hΦ
        (σ := straightSimplex ![Q i, Q (i + 1)]) (range_subset_iff.2 fun t =>
          collarPiece_subset ht (straightSimplex_mem (convex_collarPiece F C a b _)
            (fun k => by fin_cases k <;> [exact hin i (.inl rfl); exact hin _ (.inr rfl)]) t)) hv
        fun t => by
          have hn : ∀ j, (j = i ∨ j = i + 1) → 0 < Q j v := fun j hj =>
            ((hin j hj).1.1.1 v).lt_of_ne
              (by rcases hj with rfl | rfl <;> [exact h₀.symm; exact h₁.symm])
          rw [straightSimplex_apply, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hs := stdSimplex.sum_eq_one t
          rw [Fin.sum_univ_two] at hs
          refine ne_of_gt ?_
          rcases (stdSimplex.zero_le t 0).eq_or_lt with e | e
          · rw [← e, zero_mul, zero_add, show t 1 = 1 by linarith, one_mul]
            exact hn (i + 1) (.inr rfl)
          · exact add_pos_of_pos_of_nonneg (mul_pos e (hn i (.inl rfl)))
              (mul_nonneg (stdSimplex.zero_le t 1) (hn (i + 1) (.inr rfl)).le)
      rw [straightSimplex_apply, straightSimplex_apply] at this
      simpa [straightEdgeChain, Fin.sum_univ_two] using this
    obtain ⟨x₀, g₀, n₂, n₃, le₀⟩ := hQ i
    obtain ⟨x₁, g₁, m₂, m₃, le₁⟩ := hQ (i + 1)
    have hne : ∀ j, (F (vtx (P j).2.1) ∩ C).Nonempty := fun j => by
      rw [hvtx _ (hP j).middle.mem]; exact (hP j).middle.inter_nonempty
    simp only [π, stepWeight]
    rcases (hstep i hi).eq_or_eq with e | e
    · rw [hedge _ n₂ x₀ (e ▸ x₁),
        ← h.starValue_sub hvtx hb hlam ha hΦ
          (collarPiece_subset ht (hin i (.inl rfl))) n₂ x₀ g₀ le₀]
      rw [e] at le₀ ⊢
      rw [← h.starValue_sub hvtx hb hlam ha hΦ (collarPiece_subset ht (hin _ (.inr rfl))) m₂ x₁ g₁
        le₁]
      abel
    · rw [hedge _ n₃ g₀ (e ▸ g₁), e, sub_self, sub_zero]
  rw [Finset.sum_congr rfl fun i hi => hstepval i (Finset.mem_range.1 hi), Finset.sum_sub_distrib,
    Finset.sum_range_sub, show π m = π 0 by simp [π, Q, hper], sub_self, zero_sub]

end Canon.SmoothTriangulation

end
