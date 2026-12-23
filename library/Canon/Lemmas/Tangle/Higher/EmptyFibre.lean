import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.Outside

/-!
# Families of bordisms of dimension zero with an empty fibre

The parameters over which a family of embedded bordisms is not empty form an open subset of the
extended simplex, since the family is submersive over the simplex.  For bordisms of dimension
zero the points of the family stay between the first and the last interval in every box
direction, so the family is compact over each compact set of parameters and this subset is also
closed.  The extended simplex being connected, a family of bordisms of dimension zero with one
empty fibre is empty.

## Main results

* `HigherBord.PBordSimplex.isOpen_setOf_exists_mem`: the parameters with a non-empty fibre form
  an open set.
* `HigherBord.PBordSimplex.isClosed_setOf_exists_mem`: in dimension zero they form a closed set,
  and so they do whenever the family stays between its outer intervals
  (`HigherBord.PBordSimplex.isClosed_setOf_exists_mem_of_between`).
* `HigherBord.PBordSimplex.M_eq_empty_of_forall_ne_of_between`: such a family with one empty
  fibre is empty.
* `HigherBord.PBordSimplex.M_eq_empty_of_forall_ne`,
  `HigherTangle.TangSimplex.M_eq_empty_of_fibre_eq_empty`: a family of bordisms, or of framed
  tangles, of dimension zero with one empty fibre is empty.
* `HigherTangle.TangSimplex.M_eq_empty_of_spatial_M_eq_empty`: so is a simplex of framed tangles
  of dimension zero with an empty pullback along a map of vertex sets, a vertex or a face say.
-/

open Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- A local equation of a family that is submersive over the simplex, taken together with the
first `l` simplex coordinates, has a surjective derivative. -/
theorem range_prod_simplexChart {c : ℕ} {F : Ambient r d l → Fin c → ℝ} {x : Ambient r d l}
    (hsurj : Function.Surjective (fderiv ℝ F x))
    (hT : ∀ w ∈ simplexDirection l, ∃ e : Ambient r d l, fderiv ℝ F x e = 0 ∧
      simplexProj r d l e = w) :
    ((fderiv ℝ F x).prod (Ambient.simplexChart r d l)).range = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, w⟩ -
  obtain ⟨e₁, he₁⟩ := hsurj u
  let h : Fin (l + 1) → ℝ := Fin.lastCases (-∑ i, (w i - Ambient.simplexChart r d l e₁ i))
    (fun i => w i - Ambient.simplexChart r d l e₁ i)
  have hh : h ∈ simplexDirection l := by
    rw [mem_simplexDirection, Fin.sum_univ_castSucc]
    simp [h]
  obtain ⟨e₂, he₂, hpe₂⟩ := hT h hh
  refine ⟨e₁ + e₂, Prod.ext ?_ ?_⟩
  · change fderiv ℝ F x (e₁ + e₂) = u
    rw [map_add, he₁, he₂, add_zero]
  · change Ambient.simplexChart r d l (e₁ + e₂) = w
    have hp : Ambient.simplexChart r d l e₂ =
        fun i => w i - Ambient.simplexChart r d l e₁ i := by
      funext i
      change (simplexProj r d l e₂) (Fin.castSucc i) = _
      rw [hpe₂]
      simp [h]
    rw [map_add, hp]
    funext i
    simp

/-- The parameters over which a family of embedded bordisms is not empty form an open subset of
the extended simplex: the family is submersive over the simplex. -/
theorem PBordSimplex.isOpen_setOf_exists_mem (σ : PBordSimplex r n d k l) :
    IsOpen {s : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨-, c, F, -, ⟨hFs, hsurj, U, hU, hxU, hMU⟩, -, hT⟩ := σ.submersion x hx
  have hΦ : HasStrictFDerivAt (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e))
      ((fderiv ℝ F x.toAmbient).prod (Ambient.simplexChart r d l)) x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk
      (Ambient.simplexChart r d l).hasStrictFDerivAt
  have hFx : F x.toAmbient = 0 :=
    ((Set.ext_iff.1 hMU x.toAmbient).1 ⟨⟨x, hx, rfl⟩, hxU⟩).1
  have hU' : (fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) '' U ∈
      𝓝 ((fun e : Ambient r d l => (F e, Ambient.simplexChart r d l e)) x.toAmbient) := by
    rw [← hΦ.map_nhds_eq_of_surj (range_prod_simplexChart hsurj hT)]
    exact Filter.image_mem_map (hU.mem_nhds hxU)
  have hg : Continuous fun s : ExtSimplex l =>
      ((0 : Fin c → ℝ), fun i : Fin l => s.1 (Fin.castSucc i)) :=
    continuous_const.prodMk (continuous_pi fun i =>
      (continuous_apply _).comp continuous_subtype_val)
  have hgx : ((0 : Fin c → ℝ), fun i : Fin l => x.2.2.1 (Fin.castSucc i)) =
      (F x.toAmbient, Ambient.simplexChart r d l x.toAmbient) :=
    Prod.ext hFx.symm rfl
  filter_upwards [hg.continuousAt.preimage_mem_nhds (x := x.2.2) (by rw [hgx]; exact hU')]
    with s hs
  obtain ⟨e, heU, hes⟩ := hs
  obtain ⟨y, hy, rfl⟩ : e ∈ Total.toAmbient '' σ.M :=
    ((Set.ext_iff.1 hMU e).2 ⟨congrArg Prod.fst hes, heU⟩).1
  exact ⟨y, hy, ExtSimplex.ext_castSucc fun i => congrFun (congrArg Prod.snd hes) i⟩

/-- A family of embedded bordisms whose points lie between the first and the last interval in
every box direction is compact over each compact set of parameters. -/
theorem PBordSimplex.isCompact_inter_preimage_simplex_of_between (σ : PBordSimplex r n d k l)
    (hout : ∀ x ∈ σ.M, ∀ i,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2)
    {N : Set (ExtSimplex l)} (hN : IsCompact N) :
    IsCompact (σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' N) := by
  let K : Set ((Fin d → ℝ) × ExtSimplex l) :=
    {q | q.2 ∈ N ∧ ∀ i, (σ.I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (σ.I i).a (Fin.last (k i)) q.2}
  have hKbox : K ⊆ boxFamily σ.I := fun q hq i =>
    ⟨lt_of_lt_of_le ((σ.I i).lt 0 q.2) (hq.2 i).1,
      lt_of_le_of_lt (hq.2 i).2 ((σ.I i).lt _ q.2)⟩
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {q : (Fin d → ℝ) × ExtSimplex l | q.2 ∈ N} :=
      hN.isClosed.preimage continuous_snd
    have h2 : ∀ i, IsClosed {q : (Fin d → ℝ) × ExtSimplex l |
        (σ.I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (σ.I i).a (Fin.last (k i)) q.2} := fun i =>
      (isClosed_le (((σ.I i).continuous_b 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        (((σ.I i).continuous_a _).comp continuous_snd))
    have hK' : K = {q : (Fin d → ℝ) × ExtSimplex l | q.2 ∈ N} ∩ ⋂ i, {q |
        (σ.I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (σ.I i).a (Fin.last (k i)) q.2} := by
      ext q
      simp [K]
    rw [hK']
    exact h1.inter (isClosed_iInter h2)
  have hf : Continuous fun s : ExtSimplex l =>
      ∑ i, (|(σ.I i).b 0 s| + |(σ.I i).a (Fin.last (k i)) s|) :=
    continuous_finsetSum _ fun i _ =>
      ((σ.I i).continuous_b 0).abs.add ((σ.I i).continuous_a _).abs
  obtain ⟨C, hC⟩ := hN.bddAbove_image hf.continuousOn
  have hKsub : K ⊆ Metric.closedBall 0 C ×ˢ N := by
    rintro q ⟨hqN, hq⟩
    have hCq := hC ⟨q.2, hqN, rfl⟩
    have hterm : ∀ i, |q.1 i| ≤
        ∑ i, (|(σ.I i).b 0 q.2| + |(σ.I i).a (Fin.last (k i)) q.2|) := fun i => by
      have h3 : |q.1 i| ≤ |(σ.I i).b 0 q.2| + |(σ.I i).a (Fin.last (k i)) q.2| := by
        rw [abs_le]
        constructor
        · have h4 := neg_abs_le ((σ.I i).b 0 q.2)
          have h5 := abs_nonneg ((σ.I i).a (Fin.last (k i)) q.2)
          linarith [(hq i).1]
        · have h4 := le_abs_self ((σ.I i).a (Fin.last (k i)) q.2)
          have h5 := abs_nonneg ((σ.I i).b 0 q.2)
          linarith [(hq i).2]
      exact h3.trans (Finset.single_le_sum
        (f := fun i => |(σ.I i).b 0 q.2| + |(σ.I i).a (Fin.last (k i)) q.2|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
    have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun j _ =>
      add_nonneg (abs_nonneg _) (abs_nonneg _)) hCq
    refine ⟨?_, hqN⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hC0]
    exact fun i => (hterm i).trans hCq
  have hK : IsCompact K :=
    ((isCompact_closedBall 0 C).prod hN).of_isClosed_subset hKclosed hKsub
  have heq : σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' N = σ.M ∩ Prod.snd ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨hx, hxN⟩
      exact ⟨hx, hxN, hout x hx⟩
    · rintro ⟨hx, hxK⟩
      exact ⟨hx, hxK.1⟩
  rw [heq]
  exact σ.proper K hKbox hK

/-- In dimension zero the points of a family of embedded bordisms lie between the first and the
last interval in every box direction. -/
theorem PBordSimplex.between_of_dim_zero (σ : PBordSimplex r 0 d k l) {x : Total r d l}
    (hx : x ∈ σ.M) (i : Fin d) :
    (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2 := by
  have hbox := σ.subset_box x hx i
  have h0 := σ.not_mem_interval i (by have := i.2; omega) 0 hx
  have h1 := σ.not_mem_interval i (by have := i.2; omega) (Fin.last (k i)) hx
  constructor
  · by_contra hlt
    exact h0 ⟨hbox.1.le, (not_le.1 hlt).le⟩
  · by_contra hlt
    exact h1 ⟨(not_le.1 hlt).le, hbox.2.le⟩

/-- A family of embedded bordisms of dimension zero is compact over each compact set of
parameters: its points lie between the first and the last interval in every box direction. -/
theorem PBordSimplex.isCompact_inter_preimage_simplex (σ : PBordSimplex r 0 d k l)
    {N : Set (ExtSimplex l)} (hN : IsCompact N) :
    IsCompact (σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' N) :=
  σ.isCompact_inter_preimage_simplex_of_between (fun _ hx => σ.between_of_dim_zero hx) hN

/-- The parameters over which a family of embedded bordisms whose points lie between the first
and the last interval in every box direction is not empty form a closed subset of the extended
simplex. -/
theorem PBordSimplex.isClosed_setOf_exists_mem_of_between (σ : PBordSimplex r n d k l)
    (hout : ∀ x ∈ σ.M, ∀ i,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2) :
    IsClosed {s : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s} := by
  refine isClosed_of_closure_subset fun s hs => ?_
  obtain ⟨u, hu, hus⟩ := mem_closure_iff_seq_limit.1 hs
  have hcl : IsClosed ((fun x : Total r d l => x.2.2) ''
      (σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' insert s (Set.range u))) :=
    ((σ.isCompact_inter_preimage_simplex_of_between hout hus.isCompact_insert_range).image
      (continuous_snd.comp continuous_snd)).isClosed
  have hmem : ∀ j, u j ∈ (fun x : Total r d l => x.2.2) ''
      (σ.M ∩ (fun x : Total r d l => x.2.2) ⁻¹' insert s (Set.range u)) := fun j => by
    obtain ⟨x, hx, hxu⟩ := hu j
    exact ⟨x, ⟨hx, Or.inr ⟨j, hxu.symm⟩⟩, hxu⟩
  obtain ⟨x, ⟨hx, -⟩, hxs⟩ := hcl.mem_of_tendsto hus (Filter.Eventually.of_forall hmem)
  exact ⟨x, hx, hxs⟩

/-- The parameters over which a family of embedded bordisms of dimension zero is not empty form
a closed subset of the extended simplex. -/
theorem PBordSimplex.isClosed_setOf_exists_mem (σ : PBordSimplex r 0 d k l) :
    IsClosed {s : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s} :=
  σ.isClosed_setOf_exists_mem_of_between fun _ hx => σ.between_of_dim_zero hx

/-- A family of embedded bordisms whose points lie between the first and the last interval in
every box direction is empty if it has one empty fibre: the parameters with a non-empty fibre
form an open and closed subset of the extended simplex, which is connected. -/
theorem PBordSimplex.M_eq_empty_of_forall_ne_of_between (σ : PBordSimplex r n d k l)
    (hout : ∀ x ∈ σ.M, ∀ i,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last (k i)) x.2.2)
    (s : ExtSimplex l) (hs : ∀ x ∈ σ.M, x.2.2 ≠ s) : σ.M = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hclopen : IsClopen (ExtSimplex.lineTo s x.2.2 ⁻¹' {s' | ∃ y ∈ σ.M, y.2.2 = s'}) :=
    ⟨(σ.isClosed_setOf_exists_mem_of_between hout).preimage (ExtSimplex.continuous_lineTo _ _),
      σ.isOpen_setOf_exists_mem.preimage (ExtSimplex.continuous_lineTo _ _)⟩
  rcases isClopen_iff.1 hclopen with h | h
  · have h1 : (1 : ℝ) ∈ ExtSimplex.lineTo s x.2.2 ⁻¹' {s' | ∃ y ∈ σ.M, y.2.2 = s'} :=
      ⟨x, hx, (ExtSimplex.lineTo_one _ _).symm⟩
    rw [h] at h1
    exact h1
  · have h0 : (0 : ℝ) ∈ ExtSimplex.lineTo s x.2.2 ⁻¹' {s' | ∃ y ∈ σ.M, y.2.2 = s'} := by
      rw [h]
      exact Set.mem_univ _
    obtain ⟨y, hy, hys⟩ := h0
    exact hs y hy (hys.trans (ExtSimplex.lineTo_zero _ _))

/-- A family of embedded bordisms of dimension zero with one empty fibre is empty. -/
theorem PBordSimplex.M_eq_empty_of_forall_ne (σ : PBordSimplex r 0 d k l) (s : ExtSimplex l)
    (hs : ∀ x ∈ σ.M, x.2.2 ≠ s) : σ.M = ∅ :=
  σ.M_eq_empty_of_forall_ne_of_between (fun _ hx => σ.between_of_dim_zero hx) s hs

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e l : ℕ} {k : Fin (e + 0) → ℕ}

/-- A simplex of framed tangles of dimension zero with one empty fibre has the empty manifold:
points do not appear or disappear along a family of configurations. -/
theorem TangSimplex.M_eq_empty_of_fibre_eq_empty (σ : TangSimplex r e 0 k l) (s : ExtSimplex l)
    (hs : fibre σ.M s = ∅) : σ.M = ∅ := by
  refine σ.toPBordSimplex.M_eq_empty_of_forall_ne s fun x hx hxs => ?_
  have hmem : (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + 0))) ∈
      fibre σ.M s := by
    subst hxs
    exact hx
  rw [hs] at hmem
  exact hmem

/-- A simplex of framed tangles of dimension zero whose pullback along a map of vertex sets has
the empty manifold has the empty manifold itself: its fibre over a point in the image of the
induced map of extended simplices is empty. -/
theorem TangSimplex.M_eq_empty_of_spatial_M_eq_empty {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (σ : TangSimplex r e 0 k l) (h : (σ.spatial f).M = ∅) : σ.M = ∅ := by
  refine σ.M_eq_empty_of_fibre_eq_empty (ExtSimplex.map f (ExtSimplex.vertex 0))
    (Set.eq_empty_of_forall_notMem fun v hv => ?_)
  have hmem : ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), ExtSimplex.vertex 0) :
      Total r (e + 0) m) ∈ (σ.spatial f).M := hv
  rw [h] at hmem
  exact hmem

end HigherTangle
