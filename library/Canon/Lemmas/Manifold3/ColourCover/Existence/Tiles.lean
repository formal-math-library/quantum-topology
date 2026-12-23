/-
Triangles, caps and squares on a triangulated closed surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.UnitInterval

/-!
# Tiles of a triangulated closed surface

In barycentric coordinates a point of a triangulated closed surface is in the tile of a triangle
when its coordinates there are between `1/10` and `7/10`, and in the cap of a vertex when that
coordinate is at least `7/10`.  Tiles and caps meet in segments, near each point the surface is a
plane with the tiles and the caps as a quadrant and a half-plane, and what they leave is covered
by one square for each edge.

## Main definitions

* `Manifold3.SurfaceTiles.tile`, `Manifold3.SurfaceTiles.cap`.

## Main results

* `Manifold3.SurfaceTiles.exists_planarMap`: the local picture.
* `Manifold3.SurfaceTiles.exists_square`: the squares.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)
open scoped unitInterval

namespace Manifold3.SurfaceTiles

variable {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)

/-- The tile in a triangle. -/
def tile (t : Finset ι) : Set K.stdRealization :=
  {y | ∀ i ∈ t, (y : ι → ℝ) i ∈ Icc (1 / 10 : ℝ) (7 / 10)}

/-- The cap at a vertex. -/
def cap (v : ι) : Set K.stdRealization := {y | 7 / 10 ≤ (y : ι → ℝ) v}

/-- A point is in some tile. -/
def IsTiled (y : K.stdRealization) : Prop := ∃ t ∈ K.faces, t.card = 3 ∧ y ∈ tile K t

/-- A point is in some cap. -/
def IsCapped (y : K.stdRealization) : Prop := ∃ v, y ∈ cap K v

variable {K}

/-- Barycentric coordinates are not negative. -/
theorem nonneg (y : K.stdRealization) (i : ι) : 0 ≤ (y : ι → ℝ) i :=
  (K.realization_subset_stdSimplex y.2).1 i

/-- Barycentric coordinates add up to one. -/
theorem sum_eq_one (y : K.stdRealization) : ∑ i, (y : ι → ℝ) i = 1 :=
  (K.realization_subset_stdSimplex y.2).2

/-- Two coordinates add up to at most one. -/
theorem add_le_one (y : K.stdRealization) {i j : ι} (h : i ≠ j) :
    (y : ι → ℝ) i + (y : ι → ℝ) j ≤ 1 := by
  classical
  rw [← sum_eq_one y, ← Finset.sum_pair h (f := (y : ι → ℝ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => nonneg y k

/-- A coordinate is continuous. -/
theorem continuous_coord (i : ι) : Continuous fun y : K.stdRealization => (y : ι → ℝ) i :=
  (continuous_apply i).comp continuous_subtype_val

/-- A tile is closed. -/
theorem isClosed_tile (t : Finset ι) : IsClosed (tile K t) := by
  simp only [tile, ofPred_forall]
  exact isClosed_biInter fun i _ => isClosed_Icc.preimage (continuous_coord i)

/-- A cap is closed. -/
theorem isClosed_cap (v : ι) : IsClosed (cap K v) :=
  isClosed_le continuous_const (continuous_coord v)

/-- Caps of different vertices are disjoint. -/
theorem disjoint_cap {v w : ι} (h : v ≠ w) : Disjoint (cap K v) (cap K w) :=
  disjoint_left.2 fun y (hv : (7 : ℝ) / 10 ≤ (y : ι → ℝ) v)
    (hw : (7 : ℝ) / 10 ≤ (y : ι → ℝ) w) => by linarith [add_le_one y h]

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The members of a triple. -/
theorem mem_triple {a b c i : ι} : i ∈ ({a, b, c} : Finset ι) ↔ i = a ∨ i = b ∨ i = c := by
  simp

/-- The coordinates on a simplex of three vertices add up to one. -/
theorem add_add_eq_one (y : K.stdRealization) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ i, i ∉ ({a, b, c} : Finset ι) → (y : ι → ℝ) i = 0) :
    (y : ι → ℝ) a + (y : ι → ℝ) b + (y : ι → ℝ) c = 1 := by
  rw [← sum_eq_one y, ← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun i _ => h i,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

variable (hK : IsTopologicalManifold 2 K.stdRealization)
include hK

/-- A point lies in a triangle on all vertices where it is positive. -/
theorem exists_triangle (y : K.stdRealization) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a, b, c} : Finset ι) ∈ K.faces ∧
      ∀ i, i ∉ ({a, b, c} : Finset ι) → (y : ι → ℝ) i = 0 := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  obtain ⟨t, ht, hst, h3⟩ := FinePattern.exists_triangle_superset K hK hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨a, b, c, hab, hac, hbc, ht, fun i hi => hys.2 i fun h => hi (hst h)⟩

/-- A point positive on the three vertices of a triangle vanishes elsewhere. -/
theorem eq_zero_of_pos {t : Finset ι} (h3 : t.card = 3) {y : K.stdRealization}
    (hy : ∀ i ∈ t, 0 < (y : ι → ℝ) i) {i : ι} (hi : i ∉ t) : (y : ι → ℝ) i = 0 := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  have hts : t ⊆ s := fun j hj =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (hy j hj).ne'
  have hst : s = t := (Finset.eq_of_subset_of_card_le hts
    (h3 ▸ FinePattern.card_le_three_of_surface K hK hs)).symm
  exact hys.2 i (hst ▸ hi)

/-- A point positive on the three vertices of a triple shows that it is a triangle. -/
theorem mem_faces_of_pos {t : Finset ι} (h3 : t.card = 3) {y : K.stdRealization}
    (hy : ∀ i ∈ t, 0 < (y : ι → ℝ) i) : t ∈ K.faces := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  have hts : t ⊆ s := fun j hj =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys (hy j hj).ne'
  rwa [Finset.eq_of_subset_of_card_le hts (h3 ▸ FinePattern.card_le_three_of_surface K hK hs)]

/-- Tiles of different triangles are disjoint. -/
theorem disjoint_tile {t u : Finset ι} (ht : t.card = 3) (hu : u.card = 3) (h : t ≠ u) :
    Disjoint (tile K t) (tile K u) := by
  refine disjoint_left.2 fun y hyt hyu => h (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
    (hu.trans ht.symm).le)
  by_contra hiu
  have h0 := eq_zero_of_pos hK hu (fun j hj => lt_of_lt_of_le (by norm_num) (hyu j hj).1) hiu
  have := (hyt i hi).1
  linarith

/-- A tile and a cap meet only when the vertex is on the triangle, and then where the coordinate
is `7/10`. -/
theorem mem_tile_inter_cap {t : Finset ι} (ht : t.card = 3) {v : ι} {y : K.stdRealization}
    (hyt : y ∈ tile K t) (hyv : y ∈ cap K v) : v ∈ t ∧ (y : ι → ℝ) v = 7 / 10 := by
  have hv : v ∈ t := by
    by_contra hv
    have h0 := eq_zero_of_pos hK ht (fun j hj => lt_of_lt_of_le (by norm_num) (hyt j hj).1) hv
    have : (7 : ℝ) / 10 ≤ (y : ι → ℝ) v := hyv
    linarith
  exact ⟨hv, le_antisymm (hyt v hv).2 hyv⟩

/-- **A tile and the cap of one of its vertices have a segment in common.** -/
theorem exists_arc {t : Finset ι} (ht : t ∈ K.faces) (h3 : t.card = 3) {v : ι} (hv : v ∈ t) :
    ∃ α : I → K.stdRealization, IsEmbedding α ∧ range α = tile K t ∩ cap K v := by
  obtain ⟨i, j, hij, hij'⟩ := Finset.card_eq_two.1
    (show (t.erase v).card = 2 by rw [Finset.card_erase_of_mem hv, h3])
  have hvi : v ≠ i := fun h => by
    have : i ∈ t.erase v := hij' ▸ Finset.mem_insert_self i _
    exact (Finset.mem_erase.1 this).1 h.symm
  have hvj : v ≠ j := fun h => by
    have : j ∈ t.erase v := hij' ▸ by simp
    exact (Finset.mem_erase.1 this).1 h.symm
  have htvij : t = {v, i, j} := by rw [← Finset.insert_erase hv, hij']
  subst htvij
  let A : I → ι → ℝ := fun s k => if k = v then 7 / 10 else
    if k = i then 1 / 10 + (s : ℝ) / 10 else if k = j then 2 / 10 - (s : ℝ) / 10 else 0
  have hAv : ∀ s, A s v = 7 / 10 := fun s => if_pos rfl
  have hAi : ∀ s, A s i = 1 / 10 + (s : ℝ) / 10 := fun s => by simp [A, hvi.symm]
  have hAj : ∀ s, A s j = 2 / 10 - (s : ℝ) / 10 := fun s => by simp [A, hvj.symm, hij.symm]
  have hA0 : ∀ s k, k ∉ ({v, i, j} : Finset ι) → A s k = 0 := fun s k hk => by
    simp only [mem_triple, not_or] at hk
    simp [A, hk.1, hk.2.1, hk.2.2]
  have hmem : ∀ s, A s ∈ closedFace ({v, i, j} : Finset ι) := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    refine ⟨⟨fun k => ?_, ?_⟩, hA0 s⟩
    · simp only [A]
      split_ifs <;> linarith
    · rw [← Finset.sum_subset (Finset.subset_univ {v, i, j}) fun k _ => hA0 s k,
        Finset.sum_insert (by simp [hvi, hvj]), Finset.sum_pair hij, hAv, hAi, hAj]
      ring
  let α : I → K.stdRealization := fun s =>
    ⟨A s, AbstractSimplicialComplex.closedFace_subset_realization K ht (hmem s)⟩
  have hαc : Continuous α := by
    refine (continuous_pi fun k => ?_).subtype_mk _
    simp only [A]
    split_ifs <;> fun_prop
  have hαi : Function.Injective α := fun s s' e => Subtype.ext (by
    have e' := congrFun (congrArg Subtype.val e) i
    simp only [α, hAi] at e'
    linarith)
  refine ⟨α, (hαc.isClosedEmbedding hαi).isEmbedding, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨s, rfl⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · have h0 := s.2.1
      have h1 := s.2.2
      rcases mem_triple.1 hk with rfl | rfl | rfl
      · simp only [α, hAv, mem_Icc]; norm_num
      · simp only [α, hAi, mem_Icc]; constructor <;> linarith
      · simp only [α, hAj, mem_Icc]; constructor <;> linarith
    · show (7 : ℝ) / 10 ≤ A s v
      rw [hAv]
  · rintro y ⟨hyt, hyv⟩
    have hy7 := (mem_tile_inter_cap hK h3 hyt hyv).2
    have hsum := add_add_eq_one y hvi hvj hij fun k hk =>
      eq_zero_of_pos hK h3 (fun l hl => lt_of_lt_of_le (by norm_num) (hyt l hl).1) hk
    have hyi := (hyt i (by simp)).1
    have hyj := (hyt j (by simp)).1
    refine ⟨⟨10 * (y : ι → ℝ) i - 1, by linarith, by linarith⟩, Subtype.ext (funext fun k => ?_)⟩
    show A _ k = (y : ι → ℝ) k
    by_cases hk : k ∈ ({v, i, j} : Finset ι)
    · rcases mem_triple.1 hk with rfl | rfl | rfl
      · rw [hAv, hy7]
      · rw [hAi]; ring
      · rw [hAj]; linarith
    · rw [hA0 _ _ hk,
        eq_zero_of_pos hK h3 (fun l hl => lt_of_lt_of_le (by norm_num) (hyt l hl).1) hk]

omit hK in
/-- The hexagon is a disc. -/
theorem exists_disc_hexagon : ∃ e : Metric.closedBall (0 : ℂ) 1 → ℂ, IsEmbedding e ∧
    range e = {p : ℂ | p.re ∈ Icc (1 / 10 : ℝ) (7 / 10) ∧ p.im ∈ Icc (1 / 10 : ℝ) (7 / 10) ∧
      1 - p.re - p.im ∈ Icc (1 / 10 : ℝ) (7 / 10)} := by
  set H := {p : ℂ | p.re ∈ Icc (1 / 10 : ℝ) (7 / 10) ∧ p.im ∈ Icc (1 / 10 : ℝ) (7 / 10) ∧
      1 - p.re - p.im ∈ Icc (1 / 10 : ℝ) (7 / 10)} with hH
  have hcl : IsClosed H :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      ((isClosed_Icc.preimage Complex.continuous_im).inter (isClosed_Icc.preimage (by fun_prop)))
  have hcv : Convex ℝ H := fun p hp q hq a b ha hb hab => by
    simp only [hH, mem_ofPred_eq, mem_Icc, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hp hq ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hne : (interior H).Nonempty := by
    let U : Set ℂ := Complex.re ⁻¹' Ioo (1 / 5 : ℝ) (2 / 5) ∩ Complex.im ⁻¹' Ioo (1 / 5 : ℝ) (2 / 5)
    refine ⟨⟨3 / 10, 3 / 10⟩, mem_interior.2 ⟨U, fun p ⟨hr, hi⟩ => ?_,
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im),
      by norm_num [U]⟩⟩
    simp only [mem_preimage, mem_Ioo] at hr hi
    simp only [hH, mem_ofPred_eq, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hb : Bornology.IsBounded H := Metric.isBounded_closedBall.subset
    fun p (hp : p ∈ H) => show p ∈ Metric.closedBall (0 : ℂ) 2 by
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im p).trans ?_
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, -⟩ := hp
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hne hb
  rw [hcl.closure_eq] at h2
  refine ⟨fun z => h.symm z, h.symm.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  show range (⇑h.symm ∘ Subtype.val) = H
  rw [range_comp, Subtype.range_coe, ← h2, ← image_comp, h.symm_comp_self, image_id]

/-- **A tile is a disc.** -/
theorem exists_disc_tile {t : Finset ι} (ht : t ∈ K.faces) (h3 : t.card = 3) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → K.stdRealization, IsEmbedding e ∧ range e = tile K t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  obtain ⟨e, he, her⟩ := exists_disc_hexagon
  have hin : ∀ z, e z ∈ range e := fun z => mem_range_self z
  rw [her] at hin
  let P : ℂ → ι → ℝ := fun p k =>
    if k = a then p.re else if k = b then p.im else if k = c then 1 - p.re - p.im else 0
  have hPa : ∀ p, P p a = p.re := fun p => if_pos rfl
  have hPb : ∀ p, P p b = p.im := fun p => by simp [P, hab.symm]
  have hPc : ∀ p, P p c = 1 - p.re - p.im := fun p => by simp [P, hac.symm, hbc.symm]
  have hP0 : ∀ p k, k ∉ ({a, b, c} : Finset ι) → P p k = 0 := fun p k hk => by
    simp only [mem_triple, not_or] at hk
    simp [P, hk.1, hk.2.1, hk.2.2]
  have hmem : ∀ z, P (e z) ∈ closedFace ({a, b, c} : Finset ι) := fun z => by
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hin z
    refine ⟨⟨fun k => ?_, ?_⟩, hP0 _⟩
    · simp only [P]
      split_ifs <;> linarith
    · rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun k _ => hP0 _ k,
        Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, hPa, hPb, hPc]
      ring
  let E : Metric.closedBall (0 : ℂ) 1 → K.stdRealization := fun z =>
    ⟨P (e z), AbstractSimplicialComplex.closedFace_subset_realization K ht (hmem z)⟩
  have hEc : Continuous E := by
    refine (continuous_pi fun k => ?_).subtype_mk _
    have := he.continuous
    simp only [P]
    split_ifs <;> fun_prop
  have hEi : Function.Injective E := fun z z' eq => he.injective (Complex.ext
    (by simpa [E, hPa] using congrFun (congrArg Subtype.val eq) a)
    (by simpa [E, hPb] using congrFun (congrArg Subtype.val eq) b))
  refine ⟨E, (hEc.isClosedEmbedding hEi).isEmbedding, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩ k hk
    obtain ⟨ha', hb', hc'⟩ := hin z
    rcases mem_triple.1 hk with rfl | rfl | rfl
    · show P (e z) k ∈ _
      rw [hPa]; exact ha'
    · show P (e z) k ∈ _
      rw [hPb]; exact hb'
    · show P (e z) k ∈ _
      rw [hPc]; exact hc'
  · intro y hy
    have hz : ∀ k, k ∉ ({a, b, c} : Finset ι) → (y : ι → ℝ) k = 0 := fun k hk =>
      eq_zero_of_pos hK h3 (fun l hl => lt_of_lt_of_le (by norm_num) (hy l hl).1) hk
    have hsum := add_add_eq_one y hab hac hbc hz
    obtain ⟨z, hzy⟩ : (⟨(y : ι → ℝ) a, (y : ι → ℝ) b⟩ : ℂ) ∈ range e := by
      rw [her]
      refine ⟨hy a (by simp), hy b (by simp), ?_⟩
      rw [show (1 : ℝ) - (y : ι → ℝ) a - (y : ι → ℝ) b = (y : ι → ℝ) c by linarith]
      exact hy c (by simp)
    refine ⟨z, Subtype.ext (funext fun k => ?_)⟩
    show P (e z) k = (y : ι → ℝ) k
    rw [hzy]
    by_cases hk : k ∈ ({a, b, c} : Finset ι)
    · rcases mem_triple.1 hk with rfl | rfl | rfl
      · rw [hPa]
      · rw [hPb]
      · rw [hPc]; linarith
    · rw [hP0 _ _ hk, hz k hk]

variable (hb : boundary 2 K.stdRealization = ∅)
include hb

/-- **An edge is on two triangles.** -/
theorem exists_two_triangles {a c : ι} (hne : a ≠ c) (he : ({a, c} : Finset ι) ∈ K.faces) :
    ∃ d e, d ≠ e ∧ (d ≠ a ∧ d ≠ c ∧ ({a, c, d} : Finset ι) ∈ K.faces) ∧
      (e ≠ a ∧ e ≠ c ∧ ({a, c, e} : Finset ι) ∈ K.faces) ∧
      ∀ f, f ≠ a → f ≠ c → ({a, c, f} : Finset ι) ∈ K.faces → f = d ∨ f = e := by
  have he' : ({a, c} : Finset ι) ∈ FinePattern.smallFaces K := ⟨he, .inl (Finset.card_pair hne)⟩
  have h := FinePattern.ncard_trianglesAt_of_surface K hK hne he'
  have h1 : ¬ (FinePattern.trianglesAt (FinePattern.smallFaces K) a c).ncard = 1 := fun e => by
    have := (FinePattern.ncard_trianglesAt_eq_one_iff K hK hne he').1 e
    simp [hb] at this
  obtain ⟨d, e, hde, heq⟩ := Set.ncard_eq_two.1
    (show (FinePattern.trianglesAt (FinePattern.smallFaces K) a c).ncard = 2 by omega)
  have hd : d ∈ FinePattern.trianglesAt (FinePattern.smallFaces K) a c := by simp [heq]
  have he2 : e ∈ FinePattern.trianglesAt (FinePattern.smallFaces K) a c := by simp [heq]
  refine ⟨d, e, hde, ⟨hd.1, hd.2.1, hd.2.2.1⟩, ⟨he2.1, he2.2.1, he2.2.2.1⟩, fun f hfa hfc hf => ?_⟩
  have : f ∈ FinePattern.trianglesAt (FinePattern.smallFaces K) a c := ⟨hfa, hfc, hf,
    .inr (Finset.card_eq_three.2 ⟨a, c, f, hne, hfa.symm, hfc.symm, rfl⟩)⟩
  simpa [heq] using this

/-- Two vertices are on at most two triangles in common. -/
theorem ncard_common_le {v w : ι} (h : v ≠ w) :
    {t : Finset ι | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard ≤ 2 := by
  by_cases he : ({v, w} : Finset ι) ∈ K.faces
  · obtain ⟨d, e, -, -, -, hall⟩ := exists_two_triangles hK hb h he
    refine le_trans (Set.ncard_le_ncard (t := {{v, w, d}, {v, w, e}}) ?_)
      ((Set.ncard_insert_le _ _).trans (by simp))
    rintro t ⟨ht, h3, hv, hw⟩
    obtain ⟨f, hf⟩ := Finset.card_eq_one.1
      (show (t \ {v, w}).card = 1 by
        rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hv, hw]), h3,
          Finset.card_pair h])
    have hf' : f ∈ t \ {v, w} := hf ▸ Finset.mem_singleton_self f
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf'
    have hteq : t = {v, w, f} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hv, hw, hf'.1]
      · rw [h3, Finset.card_eq_three.2 ⟨v, w, f, h, Ne.symm hf'.2.1, Ne.symm hf'.2.2, rfl⟩]
    rcases hall f hf'.2.1 hf'.2.2 (hteq ▸ ht) with rfl | rfl
    · exact .inl hteq
    · exact .inr hteq
  · rw [show {t : Finset ι | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t} = ∅ from
      eq_empty_of_forall_notMem fun t ⟨ht, _, hv, hw⟩ => he ((K.isRelLowerSet_faces ht).2
        (by simp [Finset.insert_subset_iff, hv, hw]) (Finset.insert_nonempty _ _))]
    simp

omit hb in
/-- The planar map inside a triangle. -/
theorem exists_planarMap_triangle {v j k : ι} (hvj : v ≠ j) (hvk : v ≠ k) (hjk : j ≠ k)
    {y : K.stdRealization} (hv : 1 / 10 < (y : ι → ℝ) v)
    (hj : (y : ι → ℝ) j ∈ Ioo (1 / 10 : ℝ) (7 / 10))
    (hk : (y : ι → ℝ) k ∈ Ioo (0 : ℝ) (7 / 10)) :
    ∃ (O : Set K.stdRealization) (f : K.stdRealization → ℝ × ℝ), IsOpen O ∧ y ∈ O ∧
      ContinuousOn f O ∧ InjOn f O ∧ ∀ z ∈ O, (IsTiled K z ↔ 0 ≤ (f z).1 ∧ (f z).2 ≤ 0) ∧
        (IsCapped K z ↔ 0 ≤ (f z).2) ∧ (f z).2 = (z : ι → ℝ) v - 7 / 10 := by
  refine ⟨{z | 1 / 10 < (z : ι → ℝ) v ∧ (z : ι → ℝ) j ∈ Ioo (1 / 10 : ℝ) (7 / 10) ∧
      (z : ι → ℝ) k ∈ Ioo (0 : ℝ) (7 / 10)},
    fun z => ((z : ι → ℝ) k - 1 / 10, (z : ι → ℝ) v - 7 / 10), ?_, ⟨hv, hj, hk⟩,
    (((continuous_coord k).sub continuous_const).prodMk
      ((continuous_coord v).sub continuous_const)).continuousOn, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (continuous_coord v)).inter
      ((isOpen_Ioo.preimage (continuous_coord j)).inter (isOpen_Ioo.preimage (continuous_coord k)))
  all_goals
    have h3 : ({v, j, k} : Finset ι).card = 3 :=
      Finset.card_eq_three.2 ⟨v, j, k, hvj, hvk, hjk, rfl⟩
    have hpos : ∀ z : K.stdRealization, 1 / 10 < (z : ι → ℝ) v →
        (z : ι → ℝ) j ∈ Ioo (1 / 10 : ℝ) (7 / 10) → (z : ι → ℝ) k ∈ Ioo (0 : ℝ) (7 / 10) →
        ∀ i ∈ ({v, j, k} : Finset ι), 0 < (z : ι → ℝ) i := fun z zv zj zk i hi => by
      rcases mem_triple.1 hi with rfl | rfl | rfl
      · linarith
      · linarith [zj.1]
      · exact zk.1
  · rintro z ⟨zv, zj, zk⟩ w ⟨wv, wj, wk⟩ e
    simp only [Prod.mk.injEq] at e
    refine Subtype.ext (funext fun i => ?_)
    have hz := fun i => eq_zero_of_pos hK h3 (hpos z zv zj zk) (i := i)
    have hw := fun i => eq_zero_of_pos hK h3 (hpos w wv wj wk) (i := i)
    by_cases hi : i ∈ ({v, j, k} : Finset ι)
    · have h1 := add_add_eq_one z hvj hvk hjk hz
      have h2 := add_add_eq_one w hvj hvk hjk hw
      rcases mem_triple.1 hi with rfl | rfl | rfl <;> linarith [e.1, e.2]
    · rw [hz i hi, hw i hi]
  · rintro z ⟨zv, zj, zk⟩
    have hz := fun i => eq_zero_of_pos hK h3 (hpos z zv zj zk) (i := i)
    refine ⟨⟨fun ⟨t, _, ht3, hzt⟩ => ?_, fun ⟨ha, hb'⟩ => ?_⟩,
      ⟨fun ⟨w, (hw : (7 : ℝ) / 10 ≤ (z : ι → ℝ) w)⟩ => ?_, fun hb' => ⟨v, ?_⟩⟩, rfl⟩
    · have htt : t = {v, j, k} := Finset.eq_of_subset_of_card_le (fun i hi => by
        by_contra hni
        have := (hzt i hi).1
        rw [hz i hni] at this
        norm_num at this) (h3.trans ht3.symm).le
      subst htt
      exact ⟨by linarith [(hzt k (by simp)).1], by linarith [(hzt v (by simp)).2]⟩
    · refine ⟨_, mem_faces_of_pos hK h3 (hpos z zv zj zk), h3, fun i hi => ?_⟩
      simp only at ha hb'
      rcases mem_triple.1 hi with rfl | rfl | rfl
      · exact ⟨zv.le, by linarith⟩
      · exact Ioo_subset_Icc_self zj
      · exact ⟨by linarith, zk.2.le⟩
    · by_cases hi : w ∈ ({v, j, k} : Finset ι)
      · rcases mem_triple.1 hi with rfl | rfl | rfl
        · simp only; linarith
        · linarith [zj.2]
        · linarith [zk.2]
      · rw [hz w hi] at hw
        norm_num at hw
    · show (7 : ℝ) / 10 ≤ _
      simp only at hb'
      linarith

/-- The planar map across an edge. -/
theorem exists_planarMap_edge {v w : ι} (hvw : v ≠ w) {y : K.stdRealization}
    (hv : 0 < (y : ι → ℝ) v) (hw : (y : ι → ℝ) w ∈ Ioo (0 : ℝ) (7 / 10))
    (h0 : ∀ i, i ≠ v → i ≠ w → (y : ι → ℝ) i = 0) :
    ∃ (O : Set K.stdRealization) (f : K.stdRealization → ℝ × ℝ), IsOpen O ∧ y ∈ O ∧
      ContinuousOn f O ∧ InjOn f O ∧ ∀ z ∈ O, (IsTiled K z ↔ 0 ≤ (f z).1 ∧ (f z).2 ≤ 0) ∧
        (IsCapped K z ↔ 0 ≤ (f z).2) ∧ (f z).2 = (z : ι → ℝ) v - 7 / 10 := by
  have he : ({v, w} : Finset ι) ∈ K.faces := by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    exact (K.isRelLowerSet_faces hs).2 (Finset.insert_subset
      (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hv.ne')
      (Finset.singleton_subset_iff.2
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hys hw.1.ne')))
      (Finset.insert_nonempty _ _)
  obtain ⟨d, e, hde, ⟨hdv, hdw, hd⟩, ⟨hev, hew, he'⟩, hall⟩ :=
    exists_two_triangles hK hb hvw he
  refine ⟨{z | 0 < (z : ι → ℝ) v ∧ (z : ι → ℝ) w ∈ Ioo (0 : ℝ) (7 / 10) ∧
      (z : ι → ℝ) d < 1 / 10 ∧ (z : ι → ℝ) e < 1 / 10},
    fun z => ((z : ι → ℝ) d - (z : ι → ℝ) e - 10, (z : ι → ℝ) v - 7 / 10), ?_,
    ⟨hv, hw, by rw [h0 d hdv hdw]; norm_num, by rw [h0 e hev hew]; norm_num⟩,
    ((((continuous_coord d).sub (continuous_coord e)).sub continuous_const).prodMk
      ((continuous_coord v).sub continuous_const)).continuousOn, ?_, ?_⟩
  · exact (isOpen_lt continuous_const (continuous_coord v)).inter
      ((isOpen_Ioo.preimage (continuous_coord w)).inter
        ((isOpen_lt (continuous_coord d) continuous_const).inter
          (isOpen_lt (continuous_coord e) continuous_const)))
  all_goals
    -- near the edge a point lives on one of its two triangles
    have hsupp : ∀ z : K.stdRealization, 0 < (z : ι → ℝ) v → 0 < (z : ι → ℝ) w →
        ∃ g, (g = d ∨ g = e) ∧ ∀ i, i ∉ ({v, w, g} : Finset ι) → (z : ι → ℝ) i = 0 :=
      fun z zv zw => by
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
      obtain ⟨t, ht, hst, h3⟩ := FinePattern.exists_triangle_superset K hK hs
      have hv' := hst (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hzs zv.ne')
      have hw' := hst (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hzs zw.ne')
      obtain ⟨g, hg, hg'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({v, w} : Finset ι).card < t.card by rw [Finset.card_pair hvw, h3]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg'
      have htt : ({v, w, g} : Finset ι) = t := Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hv', hw', hg])
        (by rw [h3, Finset.card_eq_three.2 ⟨v, w, g, hvw, Ne.symm hg'.1, Ne.symm hg'.2, rfl⟩])
      exact ⟨g, hall g hg'.1 hg'.2 (htt ▸ ht), fun i hi => hzs.2 i fun h => hi (htt ▸ hst h)⟩
  · rintro z ⟨zv, zw, -, -⟩ x ⟨xv, xw, -, -⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨g, hg, hz⟩ := hsupp z zv zw.1
    obtain ⟨g', hg', hx⟩ := hsupp x xv xw.1
    have hone : ∀ (u : K.stdRealization) f, (f = d ∨ f = e) →
        (∀ i, i ∉ ({v, w, f} : Finset ι) → (u : ι → ℝ) i = 0) →
        ((u : ι → ℝ) d = 0 ∨ (u : ι → ℝ) e = 0) ∧
          ∀ i, i ≠ v → i ≠ w → i ≠ d → i ≠ e → (u : ι → ℝ) i = 0 := by
      rintro u f (rfl | rfl) hu
      · exact ⟨.inr (hu e (by simp [hev, hew, hde.symm])),
          fun i h1 h2 h3 _ => hu i (by simp [h1, h2, h3])⟩
      · exact ⟨.inl (hu d (by simp [hdv, hdw, hde])),
          fun i h1 h2 _ h4 => hu i (by simp [h1, h2, h4])⟩
    obtain ⟨hz1, hz2⟩ := hone z g hg hz
    obtain ⟨hx1, hx2⟩ := hone x g' hg' hx
    have hde' : (z : ι → ℝ) d = (x : ι → ℝ) d ∧ (z : ι → ℝ) e = (x : ι → ℝ) e := by
      rcases hz1 with h | h <;> rcases hx1 with h' | h' <;> constructor <;>
        linarith [eq.1, nonneg z d, nonneg z e, nonneg x d, nonneg x e]
    have hrest : ∀ i, i ≠ v → i ≠ w → (z : ι → ℝ) i = (x : ι → ℝ) i := fun i hiv hiw => by
      rcases eq_or_ne i d with rfl | hid
      · exact hde'.1
      rcases eq_or_ne i e with rfl | hie
      · exact hde'.2
      rw [hz2 i hiv hiw hid hie, hx2 i hiv hiw hid hie]
    refine Subtype.ext (funext fun i => ?_)
    rcases eq_or_ne i v with rfl | hiv
    · linarith [eq.2]
    rcases eq_or_ne i w with rfl | hiw
    · have h1 := sum_eq_one z
      have h2 := sum_eq_one x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
      have : ∑ k ∈ Finset.univ.erase i, (z : ι → ℝ) k = ∑ k ∈ Finset.univ.erase i, (x : ι → ℝ) k :=
        Finset.sum_congr rfl fun k hk => by
          rcases eq_or_ne k v with rfl | hkv
          · linarith [eq.2]
          · exact hrest k hkv (Finset.ne_of_mem_erase hk)
      linarith
    · exact hrest i hiv hiw
  · rintro z ⟨zv, zw, zd, ze⟩
    obtain ⟨g, hg, hz⟩ := hsupp z zv zw.1
    have zg : (z : ι → ℝ) g < 1 / 10 := by rcases hg with rfl | rfl <;> assumption
    refine ⟨⟨fun ⟨t, _, ht3, hzt⟩ => ?_, fun ⟨ha, _⟩ => ?_⟩,
      ⟨fun ⟨x, (hx : (7 : ℝ) / 10 ≤ (z : ι → ℝ) x)⟩ => ?_, fun hb' => ⟨v, ?_⟩⟩, rfl⟩
    · exfalso
      have hsub : t ⊆ ({v, w} : Finset ι) := fun i hi => by
        by_contra hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have hge := (hzt i hi).1
        rcases eq_or_ne i g with rfl | hig
        · linarith
        · rw [hz i (by simp [hni.1, hni.2, hig])] at hge
          norm_num at hge
      have := Finset.card_le_card hsub
      rw [ht3, Finset.card_pair hvw] at this
      omega
    · simp only at ha
      linarith [nonneg z e]
    · by_cases hi : x ∈ ({v, w, g} : Finset ι)
      · rcases mem_triple.1 hi with rfl | rfl | rfl
        · simp only; linarith
        · linarith [zw.2]
        · linarith
      · rw [hz x hi] at hx
        norm_num at hx
    · show (7 : ℝ) / 10 ≤ _
      simp only at hb'
      linarith

/-- **The local picture** at a point with no coordinate above `7/10`: a quadrant and a
half-plane, and the height of the latter is that of the largest coordinate. -/
theorem exists_planarMap {y : K.stdRealization} {v : ι}
    (hmax : ∀ i, (y : ι → ℝ) i ≤ (y : ι → ℝ) v) (h7 : (y : ι → ℝ) v ≤ 7 / 10) :
    ∃ (O : Set K.stdRealization) (f : K.stdRealization → ℝ × ℝ), IsOpen O ∧ y ∈ O ∧
      ContinuousOn f O ∧ InjOn f O ∧ ∀ z ∈ O, (IsTiled K z ↔ 0 ≤ (f z).1 ∧ (f z).2 ≤ 0) ∧
        (IsCapped K z ↔ 0 ≤ (f z).2) ∧ (f z).2 = (z : ι → ℝ) v - 7 / 10 := by
  obtain ⟨a, b, c, hab, hac, hbc, -, hout⟩ := exists_triangle hK y
  have hsum := add_add_eq_one y hab hac hbc hout
  have hva : v ∈ ({a, b, c} : Finset ι) := by
    by_contra hv
    have := hout v hv
    linarith [hmax a, hmax b, hmax c]
  obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.1
    (show (({a, b, c} : Finset ι).erase v).card = 2 by
      rw [Finset.card_erase_of_mem hva, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩])
  have hins := Finset.insert_erase hva
  rw [hpq'] at hins
  wlog hle : (y : ι → ℝ) q ≤ (y : ι → ℝ) p generalizing p q
  · exact this q p hpq.symm (hpq'.trans (Finset.pair_comm p q))
      (by rw [Finset.pair_comm q p]; exact hins) (le_of_not_ge hle)
  have hvp : v ≠ p := fun h =>
    (Finset.mem_erase.1 (hpq'.symm ▸ Finset.mem_insert_self p _ : p ∈ _)).1 h.symm
  have hvq : v ≠ q := fun h =>
    (Finset.mem_erase.1 (hpq'.symm ▸ by simp : q ∈ ({a, b, c} : Finset ι).erase v)).1 h.symm
  rw [← hins] at hout
  have hs := add_add_eq_one y hvp hvq hpq hout
  have hq0 := nonneg y q
  rcases hq0.lt_or_eq with hq | hq
  · exact exists_planarMap_triangle hK hvp hvq hpq (by linarith [hmax p, hmax q])
      ⟨by linarith, by linarith [hmax p]⟩ ⟨hq, by linarith [hmax p]⟩
  · refine exists_planarMap_edge hK hb hvp (by linarith [hmax p])
      ⟨by linarith, by linarith [hmax p]⟩ fun i hiv hip => ?_
    rcases eq_or_ne i q with rfl | hiq
    · exact hq.symm
    · exact hout i (by simp [hiv, hip, hiq])

omit hK hb in
/-- **The square along an edge**, with the tiles of its two triangles at the ends and the caps of
its two vertices on the long sides; it contains the points by the edge outside these. -/
theorem exists_edgeSquare {a c d e : ι} (hne : a ≠ c) (hde : d ≠ e)
    (hd' : d ≠ a ∧ d ≠ c ∧ ({a, c, d} : Finset ι) ∈ K.faces)
    (he'' : e ≠ a ∧ e ≠ c ∧ ({a, c, e} : Finset ι) ∈ K.faces) :
    ∃ q : I × I → K.stdRealization, IsEmbedding q ∧
      (∀ s, (IsTiled K (q s) ↔ s.1 = 0 ∨ s.1 = 1) ∧ (IsCapped K (q s) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      ((∀ t, q (0, t) ∈ tile K {a, c, e}) ∧ (∀ t, q (1, t) ∈ tile K {a, c, d}) ∧
        (∀ t, q (t, 0) ∈ cap K c) ∧ ∀ t, q (t, 1) ∈ cap K a) ∧
      ∀ (y : K.stdRealization) (g : ι), g = d ∨ g = e → (y : ι → ℝ) g ≤ 1 / 10 →
        (∀ i, i ∉ ({g, a, c} : Finset ι) → (y : ι → ℝ) i = 0) → (y : ι → ℝ) a ≤ 7 / 10 →
        (y : ι → ℝ) c ≤ 7 / 10 → y ∈ range q := by
  obtain ⟨hda, hdc, hd⟩ := hd'
  obtain ⟨hea, hec, he'⟩ := he''
  -- the parametrisation
  let sg : I × I → ℝ := fun s => 2 * (s.1 : ℝ) - 1
  let μ : I × I → ℝ := fun s => |sg s| / 10
  let A : I × I → ι → ℝ := fun s k =>
    if k = d then max (sg s) 0 / 10 else if k = e then max (-sg s) 0 / 10
    else if k = a then 3 / 10 - μ s + (s.2 : ℝ) * (4 / 10 + μ s)
    else if k = c then 7 / 10 - (s.2 : ℝ) * (4 / 10 + μ s) else 0
  have hAd : ∀ s, A s d = max (sg s) 0 / 10 := fun s => if_pos rfl
  have hAe : ∀ s, A s e = max (-sg s) 0 / 10 := fun s => by simp [A, hde.symm]
  have hAa : ∀ s, A s a = 3 / 10 - μ s + (s.2 : ℝ) * (4 / 10 + μ s) :=
    fun s => by simp [A, hda.symm, hea.symm]
  have hAc : ∀ s, A s c = 7 / 10 - (s.2 : ℝ) * (4 / 10 + μ s) :=
    fun s => by simp [A, hdc.symm, hec.symm, hne.symm]
  have hA0 : ∀ s k, k ≠ d → k ≠ e → k ≠ a → k ≠ c → A s k = 0 :=
    fun s k h1 h2 h3 h4 => by simp [A, h1, h2, h3, h4]
  have hμ : ∀ s, 0 ≤ μ s ∧ μ s ≤ 1 / 10 := fun s => by
    have := s.1.2.1
    have := s.1.2.2
    have h : |sg s| ≤ 1 := abs_le.2 ⟨by simp only [sg]; linarith, by simp only [sg]; linarith⟩
    exact ⟨by positivity, by simp only [μ]; linarith⟩
  have hμde : ∀ s, max (sg s) 0 / 10 + max (-sg s) 0 / 10 = μ s := fun s => by
    rcases le_total 0 (sg s) with h | h
    · simp only [μ, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    · simp only [μ, abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  have hbd : ∀ s, (0 ≤ A s a ∧ A s a ≤ 7 / 10) ∧ 0 ≤ A s c ∧ A s c ≤ 7 / 10 := fun s => by
    have := hμ s
    have h0 := s.2.2.1
    have h1 := s.2.2.2
    rw [hAa, hAc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hnn : ∀ s k, 0 ≤ A s k := fun s k => by
    rcases eq_or_ne k d with rfl | h1
    · rw [hAd]; positivity
    rcases eq_or_ne k e with rfl | h2
    · rw [hAe]; positivity
    rcases eq_or_ne k a with rfl | h3
    · exact (hbd s).1.1
    rcases eq_or_ne k c with rfl | h4
    · exact (hbd s).2.1
    · rw [hA0 s k h1 h2 h3 h4]
  have hmem : ∀ s, ∃ t ∈ K.faces, A s ∈ closedFace t := fun s => by
    obtain ⟨f, hf, hfv⟩ : ∃ f, (({a, c, f} : Finset ι) ∈ K.faces ∧ f ≠ a ∧ f ≠ c) ∧
        A s f = μ s ∧ ∀ k, k ∉ ({a, c, f} : Finset ι) → A s k = 0 := by
      rcases le_total 0 (sg s) with h | h
      · refine ⟨d, ⟨hd, hda, hdc⟩, by rw [hAd, ← hμde s, max_eq_right (neg_nonpos.2 h)]; simp,
          fun k hk => ?_⟩
        simp only [mem_triple, not_or] at hk
        rcases eq_or_ne k e with rfl | hke
        · rw [hAe, max_eq_right (neg_nonpos.2 h), zero_div]
        · exact hA0 s k hk.2.2 hke hk.1 hk.2.1
      · refine ⟨e, ⟨he', hea, hec⟩, by rw [hAe, ← hμde s, max_eq_right h]; simp, fun k hk => ?_⟩
        simp only [mem_triple, not_or] at hk
        rcases eq_or_ne k d with rfl | hkd
        · rw [hAd, max_eq_right h, zero_div]
        · exact hA0 s k hkd hk.2.2 hk.1 hk.2.1
    refine ⟨_, hf.1, ⟨hnn s, ?_⟩, hfv.2⟩
    rw [← Finset.sum_subset (Finset.subset_univ {a, c, f}) fun k _ => hfv.2 k,
      Finset.sum_insert (by simp [hne, hf.2.1.symm]), Finset.sum_pair hf.2.2.symm, hAa, hAc, hfv.1]
    ring
  let q : I × I → K.stdRealization := fun s => ⟨A s, by
    obtain ⟨t, ht, hst⟩ := hmem s
    exact AbstractSimplicialComplex.closedFace_subset_realization K ht hst⟩
  have hqc : Continuous q := by
    refine (continuous_pi fun k => ?_).subtype_mk _
    simp only [A, μ, sg]
    split_ifs <;> fun_prop
  have hqi : Function.Injective q := fun s s' eq => by
    have eq' := fun k => congrFun (congrArg Subtype.val eq) k
    have e1 := eq' d
    have e2 := eq' e
    have e3 := eq' a
    simp only [q, hAd, hAe, hAa] at e1 e2 e3
    have hsg : sg s = sg s' := by
      have := max_zero_sub_max_neg_zero_eq_self (sg s)
      have := max_zero_sub_max_neg_zero_eq_self (sg s')
      linarith
    have hμ' : μ s = μ s' := by simp only [μ, hsg]
    rw [hμ'] at e3
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [sg] at hsg
      linarith
    · exact mul_right_cancel₀ (by linarith [(hμ s').1] : (4 : ℝ) / 10 + μ s' ≠ 0) (by linarith)
  refine ⟨q, (hqc.isClosedEmbedding hqi).isEmbedding, fun s => ⟨?_, ?_⟩, ⟨fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩, fun y g hgde hg1 hout h7a h7c => ?_⟩
  · constructor
    · rintro ⟨t, -, ht3, hst⟩
      obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({a, c} : Finset ι).card < t.card by rw [Finset.card_pair hne, ht3]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi'
      have h1 : (1 : ℝ) / 10 ≤ A s i := (hst i hi).1
      by_contra hno
      rw [not_or] at hno
      have h0 : (0 : ℝ) < s.1 := lt_of_le_of_ne s.1.2.1 fun h => hno.1 (Subtype.ext h.symm)
      have h0' : (s.1 : ℝ) < 1 := lt_of_le_of_ne s.1.2.2 fun h => hno.2 (Subtype.ext h)
      rcases eq_or_ne i d with rfl | hid
      · rw [hAd] at h1
        rcases max_choice (sg s) 0 with h | h <;> rw [h] at h1 <;> simp only [sg] at * <;> linarith
      rcases eq_or_ne i e with rfl | hie
      · rw [hAe] at h1
        rcases max_choice (-sg s) 0 with h | h <;> rw [h] at h1 <;> simp only [sg] at * <;> linarith
      rw [hA0 s i hid hie hi'.1 hi'.2] at h1
      norm_num at h1
    · intro hs
      have hμ1 : μ s = 1 / 10 := by rcases hs with h | h <;> norm_num [μ, sg, h]
      have := s.2.2.1
      have := s.2.2.2
      obtain ⟨f, hf, hfa, hfc, hfv⟩ : ∃ f, ({a, c, f} : Finset ι) ∈ K.faces ∧ f ≠ a ∧ f ≠ c ∧
          A s f = 1 / 10 := by
        rcases hs with h | h
        · exact ⟨e, he', hea, hec, by rw [hAe]; norm_num [sg, h]⟩
        · exact ⟨d, hd, hda, hdc, by rw [hAd]; norm_num [sg, h]⟩
      refine ⟨_, hf, Finset.card_eq_three.2 ⟨a, c, f, hne, hfa.symm, hfc.symm, rfl⟩, fun i hi => ?_⟩
      show A s i ∈ _
      rcases mem_triple.1 hi with rfl | rfl | rfl
      · exact ⟨by rw [hAa, hμ1]; nlinarith, (hbd s).1.2⟩
      · exact ⟨by rw [hAc, hμ1]; nlinarith, (hbd s).2.2⟩
      · exact ⟨hfv.ge, by rw [hfv]; norm_num⟩
  · have := hμ s
    constructor
    · rintro ⟨v, (hv : (7 : ℝ) / 10 ≤ A s v)⟩
      rcases eq_or_ne v a with rfl | hva
      · right
        rw [hAa] at hv
        exact Subtype.ext (le_antisymm s.2.2.2 (le_of_mul_le_mul_right
          (show (1 : ℝ) * (4 / 10 + μ s) ≤ (s.2 : ℝ) * (4 / 10 + μ s) by linarith) (by linarith)))
      rcases eq_or_ne v c with rfl | hvc
      · left
        rw [hAc] at hv
        refine Subtype.ext (le_antisymm ?_ s.2.2.1)
        exact le_of_mul_le_mul_right
          (show (s.2 : ℝ) * (4 / 10 + μ s) ≤ (0 : ℝ) * (4 / 10 + μ s) by linarith) (by linarith)
      exfalso
      have hde1 := hμde s
      have hd0 : 0 ≤ max (sg s) 0 / 10 := by positivity
      have he0 : 0 ≤ max (-sg s) 0 / 10 := by positivity
      rcases eq_or_ne v d with rfl | hvd
      · rw [hAd] at hv; linarith
      rcases eq_or_ne v e with rfl | hve
      · rw [hAe] at hv; linarith
      rw [hA0 s v hvd hve hva hvc] at hv
      norm_num at hv
    · rintro (h | h)
      · exact ⟨c, show (7 : ℝ) / 10 ≤ A s c by rw [hAc, h]; simp⟩
      · exact ⟨a, show (7 : ℝ) / 10 ≤ A s a by rw [hAa, h]; simp; linarith⟩
  · intro i hi
    have hμ1 : μ (0, t) = 1 / 10 := by norm_num [μ, sg]
    show A (0, t) i ∈ _
    rcases mem_triple.1 hi with rfl | rfl | rfl
    · exact ⟨by rw [hAa, hμ1]; nlinarith [t.2.1, t.2.2], (hbd _).1.2⟩
    · exact ⟨by rw [hAc, hμ1]; nlinarith [t.2.1, t.2.2], (hbd _).2.2⟩
    · rw [hAe]; norm_num [sg]
  · intro i hi
    have hμ1 : μ (1, t) = 1 / 10 := by norm_num [μ, sg]
    show A (1, t) i ∈ _
    rcases mem_triple.1 hi with rfl | rfl | rfl
    · exact ⟨by rw [hAa, hμ1]; nlinarith [t.2.1, t.2.2], (hbd _).1.2⟩
    · exact ⟨by rw [hAc, hμ1]; nlinarith [t.2.1, t.2.2], (hbd _).2.2⟩
    · rw [hAd]; norm_num [sg]
  · show (7 : ℝ) / 10 ≤ A (t, 0) c
    rw [hAc]
    simp
  · show (7 : ℝ) / 10 ≤ A (t, 1) a
    rw [hAa]
    simp
    linarith
  · -- a point by the edge
    have hy0 := nonneg y g
    have hga : g ≠ a := by rcases hgde with rfl | rfl <;> assumption
    have hgc : g ≠ c := by rcases hgde with rfl | rfl <;> assumption
    have hysum := add_add_eq_one y hga hgc hne hout
    set τ : ℝ := if g = d then (1 + 10 * (y : ι → ℝ) g) / 2 else (1 - 10 * (y : ι → ℝ) g) / 2
    have hτ : τ ∈ I := by
      simp only [τ]
      split_ifs <;> constructor <;> linarith
    have hden : 0 < 4 / 10 + (y : ι → ℝ) g := by linarith
    have hν : ((y : ι → ℝ) a - 3 / 10 + (y : ι → ℝ) g) / (4 / 10 + (y : ι → ℝ) g) ∈ I :=
      ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
    set s₀ : I × I := (⟨τ, hτ⟩, ⟨_, hν⟩)
    have hμ₀ : μ s₀ = (y : ι → ℝ) g := by
      simp only [μ, sg, s₀, τ]
      split_ifs
      · rw [show 2 * ((1 + 10 * (y : ι → ℝ) g) / 2) - 1 = 10 * (y : ι → ℝ) g by ring,
          abs_of_nonneg (by linarith)]
        ring
      · rw [show 2 * ((1 - 10 * (y : ι → ℝ) g) / 2) - 1 = -(10 * (y : ι → ℝ) g) by ring,
          abs_neg, abs_of_nonneg (by linarith)]
        ring
    refine ⟨s₀, Subtype.ext (funext fun k => ?_)⟩
    show A s₀ k = (y : ι → ℝ) k
    rcases eq_or_ne k a with rfl | hka
    · rw [hAa, hμ₀]
      simp only [s₀]
      field_simp
      ring
    rcases eq_or_ne k c with rfl | hkc
    · rw [hAc, hμ₀]
      simp only [s₀]
      field_simp
      linarith
    rcases eq_or_ne k g with rfl | hkg
    · rcases hgde with rfl | rfl
      · rw [hAd]
        simp only [sg, s₀, τ, if_pos rfl]
        rw [max_eq_left (by linarith)]
        ring
      · rw [hAe]
        simp only [sg, s₀, τ, if_neg hde.symm]
        rw [max_eq_left (by linarith)]
        ring
    · have hk0 : (y : ι → ℝ) k = 0 := hout k (by simp [hkg, hka, hkc])
      rw [hk0]
      rcases eq_or_ne k d with rfl | hkd
      · rw [hAd]
        simp only [sg, s₀, τ, if_neg hkg.symm]
        rw [max_eq_right (by linarith), zero_div]
      rcases eq_or_ne k e with rfl | hke
      · obtain rfl : g = d := hgde.resolve_right hkg.symm
        rw [hAe]
        simp only [sg, s₀, τ, if_pos rfl]
        rw [max_eq_right (by linarith), zero_div]
      exact hA0 s₀ k hkd hke hka hkc

/-- **The squares**: a point outside tiles and caps is in a square with tiles on two opposite
sides and caps on the other two. -/
theorem exists_square {y : K.stdRealization} (hyt : ¬ IsTiled K y) (hyc : ¬ IsCapped K y) :
    ∃ q : I × I → K.stdRealization, IsEmbedding q ∧ y ∈ range q ∧
      ∀ s, (IsTiled K (q s) ↔ s.1 = 0 ∨ s.1 = 1) ∧ (IsCapped K (q s) ↔ s.2 = 0 ∨ s.2 = 1) := by
  obtain ⟨a₀, b₀, c₀, hab, hac, hbc, habc, hout⟩ := exists_triangle hK y
  have h7 : ∀ i, (y : ι → ℝ) i < 7 / 10 := fun i => not_le.1 fun h => hyc ⟨i, h⟩
  have h3 : ({a₀, b₀, c₀} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨a₀, b₀, c₀, hab, hac, hbc, rfl⟩
  obtain ⟨g, hg, hg1⟩ : ∃ g ∈ ({a₀, b₀, c₀} : Finset ι), (y : ι → ℝ) g < 1 / 10 := by
    by_contra! h
    exact hyt ⟨_, habc, h3, fun i hi => ⟨h i hi, (h7 i).le⟩⟩
  obtain ⟨a, c, hne, hac'⟩ := Finset.card_eq_two.1
    (show (({a₀, b₀, c₀} : Finset ι).erase g).card = 2 by rw [Finset.card_erase_of_mem hg, h3])
  have hins := Finset.insert_erase hg
  rw [hac'] at hins
  have he : ({a, c} : Finset ι) ∈ K.faces := (K.isRelLowerSet_faces habc).2
    (hac' ▸ Finset.erase_subset _ _) (Finset.insert_nonempty _ _)
  obtain ⟨d, e, hde, ⟨hda, hdc, hd⟩, ⟨hea, hec, he'⟩, hall⟩ := exists_two_triangles hK hb hne he
  have hga : g ≠ a := fun h =>
    (Finset.mem_erase.1 (hac'.symm ▸ Finset.mem_insert_self a _ : a ∈ _)).1 h.symm
  have hgc : g ≠ c := fun h =>
    (Finset.mem_erase.1 (hac'.symm ▸ by simp : c ∈ ({a₀, b₀, c₀} : Finset ι).erase g)).1 h.symm
  have hgde : g = d ∨ g = e := hall g hga hgc (by
    rw [show ({a, c, g} : Finset ι) = {a₀, b₀, c₀} from hins ▸ by ext i; simp; tauto]
    exact habc)
  rw [← hins] at hout
  obtain ⟨q, hq, hspec, -, hpt⟩ :=
    exists_edgeSquare hne hde ⟨hda, hdc, hd⟩ ⟨hea, hec, he'⟩
  exact ⟨q, hq, hpt y g hgde hg1.le hout (h7 a).le (h7 c).le, hspec⟩

end Manifold3.SurfaceTiles
