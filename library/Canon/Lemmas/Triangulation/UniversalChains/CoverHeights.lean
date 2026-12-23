/-
Equivariant heights on a simply connected covering of a triangulated space.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Triangulation.UniversalChains.Lifts
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Order.Compact

/-!
# Heights and labels

A height on a simply connected covering of a compact triangulated space is a real function that
each loop class in a subgroup of finite index moves by a number.  Between a point and the lift of a
vertex at which its coordinate is not small the height differs by a bounded amount, since this
difference is continuous and depends only on the point below and one of finitely many cosets.  Hence the height of a point differs by a bounded amount from the number
of the loop class of its label.

* `TriangulationB.exists_abs_sub_le_of_monodromy`: the change along the segments to the vertices.
* `TriangulationB.exists_abs_sub_le_label`: heights and labels.
* `TriangulationB.exists_coverLabel_lift_eq`: the labels along a lifted simplex.
-/

open Set SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {E : Type*} [TopologicalSpace E]
  [SimplyConnectedSpace E] {p : C(E, X)} {e₀ : E} {x₀ : X} (hf : p e₀ = x₀)
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

variable (hp : IsCoveringMap p) (N : Subgroup (FundamentalGroup X x₀))
  (c φ : FundamentalGroup X x₀ → ℝ) (h : C(E, ℝ))
  (hequiv : ∀ g ∈ N, ∀ (x : X) (q : Path.Homotopic.Quotient x₀ x),
    h (hp.monodromy ((FundamentalGroup.toPath g).trans q) ⟨e₀, hf⟩).1 =
      c g + h (hp.monodromy q ⟨e₀, hf⟩).1)

omit [SimplyConnectedSpace E] in
include hequiv in
/-- The change of the height along the lift of a path is the same after a loop in the subgroup. -/
theorem height_change_eq {g : FundamentalGroup X x₀} (hg : g ∈ N) {x y : X}
    (q : Path.Homotopic.Quotient x₀ x) (r : Path.Homotopic.Quotient x y) :
    h (hp.monodromy (((FundamentalGroup.toPath g).trans q).trans r) ⟨e₀, hf⟩).1 -
        h (hp.monodromy ((FundamentalGroup.toPath g).trans q) ⟨e₀, hf⟩).1 =
      h (hp.monodromy (q.trans r) ⟨e₀, hf⟩).1 - h (hp.monodromy q ⟨e₀, hf⟩).1 := by
  rw [Path.Homotopic.Quotient.trans_assoc, hequiv g hg, hequiv g hg]
  ring

include hequiv γ in
/-- The height changes by a bounded amount along the lifts of the segments to the vertices at
which the coordinate is not small. -/
theorem exists_abs_sub_le_of_monodromy [LocallyPathConnectedSpace E] [CompactSpace X]
    [N.FiniteIndex] :
    ∃ B, ∀ (e : E) (v : Fin T.numVertices), (T.numVertices : ℝ)⁻¹ ≤ T.coords (p e) v →
      ∀ hv : 0 < T.coords (p e) v,
        |h (hp.monodromy (Path.Homotopic.Quotient.mk (T.toVertex (p e) v hv)) ⟨e, rfl⟩).1 - h e| ≤
          B := by
  let K : Set (X × Fin T.numVertices) := {q | (T.numVertices : ℝ)⁻¹ ≤ T.coords q.1 q.2}
  have hcoord : Continuous fun q : X × Fin T.numVertices => T.coords q.1 q.2 :=
    continuous_prod_of_discrete_right.2 fun v => (continuous_apply v).comp T.continuous_coords
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hcoord).isCompact
  have hpos : ∀ q : K, 0 < T.coords q.1.1 q.1.2 := fun q =>
    lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast Fin.pos q.1.2)) q.2
  have hS : Continuous fun q : unitInterval × K => T.toVertex q.2.1.1 q.2.1.2 (hpos q.2) q.1 := by
    refine T.toHomeomorph.symm.comp_continuous_iff.1 (continuous_induced_rng.2 ?_)
    change Continuous fun q : unitInterval × K =>
      T.coords (T.toVertex q.2.1.1 q.2.1.2 (hpos q.2) q.1)
    simp only [coords_toVertex]
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (T.continuous_coords.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
      ((continuous_subtype_val.comp continuous_fst).smul ?_)
    exact (continuous_of_discreteTopology (f := fun v : Fin T.numVertices =>
      (Pi.single v (1 : ℝ) : Fin T.numVertices → ℝ))).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  -- the change as a function of a point of the covering and a vertex
  let P : E × Fin T.numVertices → X × Fin T.numVertices := Prod.map p id
  have hopen : IsOpenMap (K.restrictPreimage P) :=
    (hp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).restrictPreimage K
  have hR : Continuous (K.restrictPreimage P) :=
    (p.continuous.prodMap continuous_id).restrictPreimage
  let H : C(unitInterval × ↥(P ⁻¹' K), X) :=
    ⟨_, hS.comp (continuous_fst.prodMk (hR.comp continuous_snd))⟩
  let s : C(↥(P ⁻¹' K), E) := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩
  have H0 : ∀ q, H (0, q) = p (s q) := fun q => Path.source (T.toVertex (K.restrictPreimage P q).1.1
    (K.restrictPreimage P q).1.2 (hpos _))
  let L := hp.liftHomotopy H s H0
  let d : ↥(P ⁻¹' K) → ℝ := fun q => |h (L (1, q)) - h (s q)|
  -- translations by representatives of the left cosets
  have hτ : ∀ u : FundamentalGroup X x₀ ⧸ N, ∃ τ : E ≃ₜ E, (∀ a, p (τ a) = p a) ∧
      τ e₀ = (hp.monodromy (FundamentalGroup.toPath u.out) ⟨e₀, hf⟩).1 := fun u => by
    obtain ⟨τ, hτp, hτ0⟩ := hp.exists_homeomorph_of_simplyConnected hp e₀
      (hp.monodromy (FundamentalGroup.toPath u.out) ⟨e₀, hf⟩).1
      (hf.trans (hp.monodromy (FundamentalGroup.toPath u.out) ⟨e₀, hf⟩).2.symm)
    exact ⟨τ, congr_fun hτp, hτ0⟩
  choose τ hτp hτ0 using hτ
  let Tr : FundamentalGroup X x₀ ⧸ N → ↥(P ⁻¹' K) → ↥(P ⁻¹' K) := fun u q =>
    ⟨(τ u q.1.1, q.1.2), by
      show (p (τ u q.1.1), q.1.2) ∈ K
      rw [hτp]
      exact q.2⟩
  have : Fintype (FundamentalGroup X x₀ ⧸ N) := Fintype.ofFinite _
  let d' : ↥(P ⁻¹' K) → ℝ := fun q => ∑ u, d (Tr u q)
  have hd : ∀ q, d q = |h (hp.monodromy (Path.Homotopic.Quotient.mk
      (T.toVertex (p q.1.1) q.1.2 (hpos (K.restrictPreimage P q)))) ⟨q.1.1, rfl⟩).1 - h q.1.1| :=
    fun q => rfl
  have hdc : Continuous d := ((h.continuous.comp (L.continuous.comp
    (continuous_const.prodMk continuous_id))).sub (h.continuous.comp s.continuous)).abs
  obtain ⟨B, hB⟩ := (isCompact_univ (X := K)).elim_directed_cover
    (fun n : ℕ => K.restrictPreimage P '' {q | d' q < n})
    (fun n => hopen _ (isOpen_lt (continuous_finsetSum _ fun u _ => hdc.comp
      ((((τ u).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)) continuous_const)) (fun q _ => by
      obtain ⟨⟨x, v⟩, hq⟩ := q
      let e : E := (hp.monodromy (γ x) ⟨e₀, hf⟩).1
      have he : p e = x := (hp.monodromy (γ x) ⟨e₀, hf⟩).2
      let q' : ↥(P ⁻¹' K) := ⟨(e, v), by simpa [P, K, he] using hq⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (d' q')
      exact mem_iUnion.2 ⟨n, q', hn, Subtype.ext (Prod.ext he rfl)⟩)
    (Monotone.directed_le fun a b hab => image_mono fun q (hq : d' q < a) =>
      hq.trans_le (Nat.cast_le.2 hab))
  refine ⟨B, fun e v hev hv => ?_⟩
  obtain ⟨q', hq', hqe⟩ := hB (mem_univ (⟨(p e, v), hev⟩ : K))
  have hq'1 : p q'.1.1 = p e := congrArg (fun q : K => q.1.1) hqe
  have hq'2 : q'.1.2 = v := congrArg (fun q : K => q.1.2) hqe
  -- classes of the two points
  have hclass : ∀ a : E, ∃ r : Path.Homotopic.Quotient x₀ (p a),
      (hp.monodromy r ⟨e₀, hf⟩).1 = a := fun a =>
    ⟨(Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath e₀ a).map p.continuous)).cast
      hf.symm rfl, congrArg Subtype.val <| hp.monodromy_eq_of_map_eq (ey := ⟨a, rfl⟩)
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ a)) (by
          subst hf
          simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
          exact (Path.Homotopic.Quotient.mk_map _ _).symm)⟩
  obtain ⟨b, hb⟩ := hclass e
  obtain ⟨a', ha'⟩ := hclass q'.1.1
  let a : Path.Homotopic.Quotient x₀ (p e) := a'.cast rfl hq'1.symm
  have ha : (hp.monodromy a ⟨e₀, hf⟩).1 = q'.1.1 := by rw [hp.monodromy_cast]; exact ha'
  set g := FundamentalGroup.fromPath (b.trans a.symm) with hg
  set u : FundamentalGroup X x₀ ⧸ N := QuotientGroup.mk g
  set n := u.out⁻¹ * g with hn
  have hnN : n ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' u)
  have hb' : b = (FundamentalGroup.toPath n).trans
      ((FundamentalGroup.toPath u.out).trans a) := by
    rw [← Path.Homotopic.Quotient.trans_assoc, show (FundamentalGroup.toPath n).trans
        (FundamentalGroup.toPath u.out) = FundamentalGroup.toPath (u.out * n) from rfl,
      hn, mul_inv_cancel_left, hg]
    simp [FundamentalGroup.toPath, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
  have hτa : (hp.monodromy ((FundamentalGroup.toPath u.out).trans a) ⟨e₀, hf⟩).1 =
      τ u q'.1.1 := by
    rw [hp.monodromy_trans_apply, ← ha, IsCoveringMap.map_monodromy hp hp (τ u).continuous (hτp u)]
    simp only [hτ0]
  have hle : d (Tr u q') ≤ d' q' :=
    Finset.single_le_sum (f := fun u => d (Tr u q')) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ u)
  subst hq'2
  refine le_of_eq_of_le ?_ (hle.trans hq'.le)
  rw [hd]
  refine congrArg abs ?_
  -- both changes in terms of classes
  have hstep : ∀ (e₁ : E) (z : X) (hz : p e₁ = z) (r : Path.Homotopic.Quotient x₀ z)
      (hr : (hp.monodromy r ⟨e₀, hf⟩).1 = e₁) (hv₁ : 0 < T.coords (p e₁) q'.1.2)
      (hv₂ : 0 < T.coords z q'.1.2),
      h (hp.monodromy (Path.Homotopic.Quotient.mk (T.toVertex (p e₁) q'.1.2 hv₁)) ⟨e₁, rfl⟩).1 -
          h e₁ =
        h (hp.monodromy (r.trans (Path.Homotopic.Quotient.mk (T.toVertex z q'.1.2 hv₂)))
          ⟨e₀, hf⟩).1 - h (hp.monodromy r ⟨e₀, hf⟩).1 := by
    rintro e₁ _ rfl r hr hv₁ hv₂
    rw [hp.monodromy_trans_apply, show hp.monodromy r ⟨e₀, hf⟩ = ⟨e₁, rfl⟩ from Subtype.ext hr]
  refine (hstep e _ rfl b hb hv hv).trans
    (Eq.trans ?_ (hstep _ (p e) ((hτp u _).trans hq'1) _ hτa _ hv).symm)
  rw [hb']
  exact height_change_eq hf hp N c h hequiv hnN _ _

include hequiv in
/-- **The height of a point and the number of its label differ by a bounded amount.** -/
theorem exists_abs_sub_le_label [LocallyPathConnectedSpace E] [CompactSpace X] [N.FiniteIndex]
    (hφ : ∀ g, ∀ n ∈ N, φ (g * n) = φ g + c n) :
    ∃ B, ∀ e, |h e - φ (T.coverLabel p e₀ hf γ e).2| ≤ B := by
  obtain ⟨B, hB⟩ := T.exists_abs_sub_le_of_monodromy hf γ hp N c h hequiv
  obtain ⟨B', hB'⟩ := (finite_range fun q : Fin T.numVertices × (FundamentalGroup X x₀ ⧸ N) =>
    |h (hp.monodromy ((FundamentalGroup.toPath q.2.out).trans (γ (T.vertex q.1))) ⟨e₀, hf⟩).1 -
      φ q.2.out|).bddAbove
  refine ⟨B + B', fun e => ?_⟩
  have h1 := hB e _ (T.inv_numVertices_le_coords_nearVertex (p e))
    (T.coords_nearVertex_pos (p e))
  set g := (T.coverLabel p e₀ hf γ e).2 with hgdef
  set u : FundamentalGroup X x₀ ⧸ N := QuotientGroup.mk g
  have hnN : u.out⁻¹ * g ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' u)
  have h2 : |h (hp.monodromy ((FundamentalGroup.toPath u.out).trans
      (γ (T.vertex (T.nearVertex (p e))))) ⟨e₀, hf⟩).1 - φ u.out| ≤ B' :=
    hB' ⟨(T.nearVertex (p e), u), rfl⟩
  have hg : h (hp.monodromy ((FundamentalGroup.toPath g).trans
      (γ (T.vertex (T.nearVertex (p e))))) ⟨e₀, hf⟩).1 - φ g =
      h (hp.monodromy ((FundamentalGroup.toPath u.out).trans
        (γ (T.vertex (T.nearVertex (p e))))) ⟨e₀, hf⟩).1 - φ u.out := by
    conv_lhs => rw [show g = u.out * (u.out⁻¹ * g) from (mul_inv_cancel_left _ _).symm]
    rw [hφ _ _ hnN, show FundamentalGroup.toPath (u.out * (u.out⁻¹ * g)) =
      (FundamentalGroup.toPath (u.out⁻¹ * g)).trans (FundamentalGroup.toPath u.out) from rfl,
      Path.Homotopic.Quotient.trans_assoc, hequiv _ hnN]
    ring
  rw [← hg] at h2
  have hend : h (hp.monodromy (Path.Homotopic.Quotient.mk
      (T.toVertex (p e) _ (T.coords_nearVertex_pos (p e)))) ⟨e, rfl⟩).1 =
      h (hp.monodromy ((FundamentalGroup.toPath g).trans
        (γ (T.vertex (T.nearVertex (p e))))) ⟨e₀, hf⟩).1 := by
    have hcls : (FundamentalGroup.toPath (T.coverLabel p e₀ hf γ e).2).trans
        (γ (T.vertex (T.nearVertex (p e)))) =
          ((Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath e₀ e).map
            p.continuous)).cast hf.symm rfl).trans (Path.Homotopic.Quotient.mk
              (T.toVertex (p e) _ (T.coords_nearVertex_pos (p e)))) := by
      simp [coverLabel, pathLabel, FundamentalGroup.toPath, FundamentalGroup.fromPath,
        Path.Homotopic.Quotient.trans_assoc]
    rw [hgdef, hcls, hp.monodromy_trans_apply]
    refine congrArg (fun a => h (hp.monodromy _ a).1) (Eq.symm ?_)
    refine hp.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e)) ?_
    subst hf
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact (Path.Homotopic.Quotient.mk_map _ _).symm
  rw [hend] at h1
  rw [abs_le] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

variable {L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, E)}
  (hrange : ∀ n s g t, p (L n s g t) = Simplex.toSingular s t)
  (hface : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
  (hzero : ∀ (s : T.Simplex 0) g,
    T.coverLabel p e₀ hf γ (L 0 s g (stdSimplex.vertex 0)) = (s.vertex 0, g))

include hface hzero in
/-- The labels of the vertices of a lifted simplex. -/
theorem coverLabel_lift_vertex : ∀ (n : ℕ) (s : T.Simplex n) (g : FundamentalGroup X x₀)
    (k : Fin (n + 1)), T.coverLabel p e₀ hf γ (L n s g (stdSimplex.vertex k)) = T.liftTuple γ s g k
  | 0, s, g, k => by
      rw [show k = 0 from Fin.fin_one_eq_zero k, hzero]
      simp [liftTuple, T.edgeLoop_self γ]
  | n + 1, s, g, k => by
      obtain ⟨i, hi⟩ := exists_ne k
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi.symm
      rw [← Function.comp_apply (f := T.liftTuple γ s g), T.liftTuple_comp_succAbove,
        ← coverLabel_lift_vertex n, ← hface]
      exact congrArg (fun a => T.coverLabel p e₀ hf γ (L (n + 1) s g a))
        (stdSimplex.map_vertex _ _).symm

include hrange hface hzero in
/-- The label of a point of a lifted simplex is that of one of its vertices. -/
theorem exists_coverLabel_lift_eq (n : ℕ) (s : T.Simplex n) (g : FundamentalGroup X x₀)
    (t : Splx n) : ∃ k, T.coverLabel p e₀ hf γ (L n s g t) = T.liftTuple γ s g k := by
  classical
  obtain ⟨k, hk⟩ : T.nearVertex (p (L n s g t)) ∈ Set.range s.vertex := by
    rw [show Set.range s.vertex = (s.1 : Set _) from Finset.range_orderEmbOfFin _ _]
    exact T.nearVertex_lift_mem p hrange s g t
  refine ⟨k, Prod.ext hk.symm ?_⟩
  rw [← T.coverLabel_lift_vertex hf γ hface hzero n s g k]
  set seg := segmentPath (convex_stdSimplex ℝ (Fin (n + 1))) (stdSimplex.vertex k : Splx n) t
  have hvert : T.nearVertex (p (L n s g (stdSimplex.vertex k))) = s.vertex k := by
    rw [hrange, s.toSingular_apply_vertex, T.nearVertex_vertex]
  rw [T.coverLabel_eq p e₀ hf γ
    ((PathConnectedSpace.somePath e₀ (L n s g (stdSimplex.vertex k))).trans
      (seg.map (L n s g).continuous))]
  have htrans : (Path.Homotopic.Quotient.mk (((PathConnectedSpace.somePath e₀
      (L n s g (stdSimplex.vertex k))).trans (seg.map (L n s g).continuous)).map
        p.continuous)).cast hf.symm rfl =
      ((Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath e₀
        (L n s g (stdSimplex.vertex k))).map p.continuous)).cast hf.symm rfl).trans
          (Path.Homotopic.Quotient.mk ((seg.map (L n s g).continuous).map p.continuous)) := by
    subst hf
    simp [Path.map_trans]
  rw [htrans, T.pathLabel_trans γ _ _ fun τ => ?_]
  · rw [hvert, ← hk, T.edgeLoop_self γ, one_mul]
    rfl
  · -- the coordinate at the vertex is positive along the segment
    rw [hvert, Path.map_coe, Function.comp_apply, Path.map_coe, Function.comp_apply, hrange]
    have hlast : 0 < T.coords (s.toSingular t) (s.vertex k) := by
      rw [← hrange n s g t, hk]
      exact T.coords_nearVertex_pos _
    have hcoe : ∀ u : Splx n, T.coords (s.toSingular u) (s.vertex k) = u k := fun u => by
      have hu : T.coords (s.toSingular u) = (stdSimplex.map s.vertex u : Fin T.numVertices → ℝ) :=
        congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
      rw [hu, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_single k (fun j hj hjk => absurd (s.vertex.injective
          (Finset.mem_filter.1 hj).2) hjk) (fun h => absurd (by simp) h)]
    rw [hcoe] at hlast ⊢
    change 0 < (AffineMap.lineMap ((stdSimplex.vertex k : Splx n) : Fin (n + 1) → ℝ)
      (t : Fin (n + 1) → ℝ) (τ : ℝ)) k
    rw [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      stdSimplex.vertex_coe, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
    have := τ.2.2
    rcases τ.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
    · nlinarith [mul_pos h0 hlast]

end TriangulationB
