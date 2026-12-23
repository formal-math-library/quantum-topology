import Canon.Other.Proofs.Lemmas.Combinatorics.BandedList
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim
import Canon.Other.Proofs.Lemmas.Knot.Polygon.BlockMoves
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Shelling
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Arms
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cones

/-!
# A disc crossing each meridian once makes a lattice polygon unknotted

An embedded disc whose rim runs on the outside of the tube round a lattice polygon, through each
meridian section once and there from one corner of the tube to the next, has its rim isotopic to
the polygon, by triangle moves across the cones from the lattice points. So the polygon is
unknotted.

## Main results

* `Canon.GridExterior.RimOnTube`: how the rim lies on the tube.
* `Canon.GridExterior.IsTubeData.isUnknot`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {x : α → E}

/-- Knots of the type of the rim of an embedded disc are unknots. -/
theorem IsEmbedded.isUnknot_of_isRim (hx : IsEmbedded T x)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hc : IsConnected T) (ha : IsAcyclic T) {l : List α}
    (hl : IsRim T l) {κ : KnotType} (hκ : IsLoopOfType (l.map x) κ) {K : Knot}
    (hK : K.type = κ) : K.1.IsUnknot := by
  obtain ⟨he, rfl⟩ := hκ
  refine IsSpanningDisc.isUnknot ⟨hx, hd, hc, ha, ?_⟩ he hK
  have h3 := hl.three_le
  have hloop : ∀ i, loop (l.map x) i = x (l[i % l.length]'(Nat.mod_lt _ (by omega))) := fun i => by
    rw [← loop_map x l (Nat.mod_lt i (by omega))]
    simp [loop]
  have hlen : (cyclicPairs l).length = l.length := by simp [cyclicPairs]
  have hget : ∀ i (hi : i < l.length),
      (cyclicPairs l)[i]'(hlen ▸ hi) = (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) :=
    fun i hi => by simp [cyclicPairs, List.getElem_rotate]
  ext s
  simp only [Set.mem_image, Set.mem_Iio, List.length_map, mem_coe,
    ← hl.toFinset_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [hlen] at hi
    refine ⟨i, hi, ?_⟩
    rw [hget i hi, hloop, hloop, coe_pair, Set.image_pair]
    simp only [Nat.mod_eq_of_lt hi]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨_, ⟨_, List.getElem_mem (hlen.symm ▸ hi), rfl⟩, ?_⟩
    rw [hget i hi, hloop, hloop, coe_pair, Set.image_pair]
    simp only [Nat.mod_eq_of_lt hi]

end Canon.PLDisc

namespace Canon.GridExterior

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Two consecutive entries of a list are an edge of its path. -/
private theorem mem_pathEdges_of_isInfix {α : Type*} [DecidableEq α] {a b : α} {L : List α}
    (h : [a, b] <:+: L) : ({a, b} : Finset α) ∈ pathEdges L := by
  obtain ⟨p, s, rfl⟩ := h
  rw [show p ++ [a, b] ++ s = p ++ a :: (b :: s) by simp, pathEdges_append]
  simp [pathEdges]

/-- A list with the same closed path, up to rotation, is a rim. -/
private theorem isRim_of_isRotated {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {a : α}
    {t R : List α} (hte : (pathEdges (a :: t ++ [a])).toFinset = boundary T) (hR : R.Nodup)
    (hrot : R ~r a :: t) (h2 : 2 ≤ t.length) : IsRim T R := by
  refine ⟨hR, by rw [hrot.perm.length_eq]; simp; omega, ?_⟩
  rw [← hte, ← cyclicPairs_cons]
  obtain ⟨k, hk⟩ := hrot
  rw [← hk, cyclicPairs, cyclicPairs, List.rotate_rotate, List.zip_eq_zipWith, List.zip_eq_zipWith,
    show R.rotate (k + 1) = (R.rotate 1).rotate k by rw [List.rotate_rotate, Nat.add_comm],
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.map_rotate]
  exact (List.toFinset_eq_of_perm _ _ (List.rotate_perm _ _)).symm

/-- The lattice polygon with a cut put inside each step has the type of the polygon. -/
private theorem isLoopOfType_cuts {n : ℕ} (hn : 2 ≤ n) {p : ℕ → E} (cut : ℕ → ℝ)
    (hcut : ∀ k, cut k ∈ Set.Ioo (0 : ℝ) 1) (hp : Polygon.IsEmbedded n p) :
    Polygon.IsLoopOfType
      ((List.range n).flatMap fun k => [p k, p k + cut k • (p (k + 1) - p k)])
      (Polygon.type p hp) := by
  let S : ℕ → List E := fun k =>
    (List.range k).flatMap (fun k => [p k, p k + cut k • (p (k + 1) - p k)]) ++
      (List.range' k (n - k)).map p
  suffices key : ∀ k ≤ n, Polygon.IsLoopOfType (S k) (Polygon.type p hp) by
    simpa [S] using key n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    have e : ∀ i ≤ n, Polygon.loop ((List.range n).map p) i = p i := fun i hi => by
      rcases hi.lt_or_eq with hi | rfl
      · rw [Polygon.loop_map p _ (by simpa using hi)]; simp
      · rw [hp.closed, Polygon.loop, List.length_map, List.length_range, Nat.mod_self,
          List.getD_eq_getElem _ _ (by simpa using hp.pos)]
        simp
    simp only [S, List.range_zero, List.flatMap_nil, List.nil_append, Nat.sub_zero,
      ← List.range_eq_range', Polygon.IsLoopOfType, List.length_map, List.length_range]
    exact ⟨hp.congr fun i hi => (e i hi).symm, Polygon.type_congr _ _ e⟩
  | succ k ih =>
    intro hk
    have h₀ := ih (by omega)
    set P := (List.range k).flatMap fun k => [p k, p k + cut k • (p (k + 1) - p k)]
    set R := (List.range' (k + 1) (n - (k + 1))).map p
    obtain ⟨l, hl⟩ : ∃ l, R ++ P = p (k + 1) :: l := by
      rcases (show k + 1 < n ∨ k + 1 = n by omega) with h' | h'
      · exact ⟨_, by simp only [R, show n - (k + 1) = n - (k + 2) + 1 by omega, List.range'_succ,
          List.map_cons, List.cons_append]; rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        refine ⟨_, by
          simp only [R, P, h', Nat.sub_self, List.range'_zero, List.map_nil, List.nil_append,
            List.range_succ_eq_map, List.flatMap_cons, List.cons_append]
          rw [← hp.closed, ← h']⟩
    have e₁ : S k ~r p (k + 1) :: l ++ [p k] := by
      have : S k = P ++ [p k] ++ R := by
        simp only [S, P, R, show n - k = n - (k + 1) + 1 by omega, List.range'_succ]
        simp
      rw [this, ← hl, List.append_assoc R]
      exact List.isRotated_append
    have e₂ : S (k + 1) ~r p (k + 1) :: l ++ [p k, p k + cut k • (p (k + 1) - p k)] := by
      simp only [S, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [← hl, List.append_assoc R]
      exact List.isRotated_append
    exact ((h₀.rotate e₁).insert_inEdge (hcut k)).rotate e₂.symm

/-- The centre of the section at a cut lies on the step. -/
private theorem stepPoint_eq (τ : ℝ) (p q : Fin 3 → ℤ) :
    stepPoint τ p (q - p) = latticePoint p + τ • (latticePoint q - latticePoint p) := by
  ext i
  simp [stepPoint, latticePoint]

namespace IsTubeData

variable {n : ℕ} {v : ℕ → Fin 3 → ℤ} {ε : ℝ} {cut : ℕ → ℝ}

/-- The number before `k` round the period. -/
private theorem prev_succ {k : ℕ} (hk : k < n) : ((k + n - 1) % n + 1) % n = k := by
  rw [Nat.mod_add_mod, show k + n - 1 + 1 = k + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hk]

/-- A point on the outsides of two corners is in a section. -/
private theorem exists_section (h : IsTubeData n v ε cut) {j k : ℕ} (hjk : j % n ≠ k % n) {y : E}
    (hj : y ∈ corner v ε cut j) (hk : y ∈ corner v ε cut k) :
    ∃ l < n, (l = j % n ∨ l = (j + 1) % n) ∧ (l = k % n ∨ l = (k + 1) % n) ∧
      y ∈ meridianSection v ε cut l := by
  obtain ⟨-, -, l, h₁, h₂, hy⟩ := h.eq_one_of_corners hjk hj hk (s := 1) (t := 1) (by simp)
    (by simp) (by simp)
  exact ⟨l % n, Nat.mod_lt _ (by have := h.three_le; omega), h₁, h₂,
    (h.meridianSection_mod l).symm ▸ hy⟩

/-- A lattice point of the polygon is on no corner's outside. -/
private theorem latticePoint_notMem (h : IsTubeData n v ε cut) (j k : ℕ) :
    latticePoint (v (k + 1)) ∉ corner v ε cut j := fun hy => by
  have hε := h.eps_pos
  by_cases hjk : j % n = k % n
  · rw [← h.corner_mod, hjk, h.corner_mod] at hy
    exact zero_ne_one (eq_one_of_ray hε (by linarith [(h.cut_mem (k + 1)).1])
      (by linarith [(h.cut_mem k).2]) hy hy le_rfl (by simp))
  · exact zero_ne_one (h.eq_one_of_corners hjk hy ((h.meridianSection_subset k).2
      (stepPoint_mem hε.le)) (s := 1) (t := 0) (by simp) (by simp) (by simp)).2.1

end IsTubeData

variable {n : ℕ} {v : ℕ → Fin 3 → ℤ} {ε : ℝ} {cut : ℕ → ℝ}
variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {x : α → E}

/-- Where the rim of an embedded set of triangles runs: each of its edges on the outside of a
corner of the tube, meeting meridian sections only at its ends; on each section one vertex, off the
centre, and there the two edges lie in different corners. -/
structure RimOnTube (n : ℕ) (v : ℕ → Fin 3 → ℤ) (ε : ℝ) (cut : ℕ → ℝ) (T : Finset (Finset α))
    (x : α → E) : Prop where
  exists_corner : ∀ e ∈ boundary T,
    ∃ k < n, convexHull ℝ (x '' (e : Set α)) ⊆ corner v ε cut k
  inter_section : ∀ e ∈ boundary T, ∀ k < n,
    convexHull ℝ (x '' (e : Set α)) ∩ meridianSection v ε cut k ⊆ x '' (e : Set α)
  existsUnique_mem : ∀ k < n,
    ∃! a, a ∈ vertices (boundary T) ∧ x a ∈ meridianSection v ε cut k
  ne_centre : ∀ a ∈ vertices (boundary T), ∀ k < n,
    x a ≠ stepPoint (cut k) (v k) (v (k + 1) - v k)
  change_corner : ∀ e ∈ boundary T, ∀ f ∈ boundary T, e ≠ f → ∀ a ∈ e, a ∈ f →
    ∀ k < n, x a ∈ meridianSection v ε cut k → ∀ j < n,
      convexHull ℝ (x '' (e : Set α)) ⊆ corner v ε cut j →
        ¬ convexHull ℝ (x '' (f : Set α)) ⊆ corner v ε cut j

/-- Chosen points on the sections and the pieces of the rim between them. -/
private structure RimPieces (n : ℕ) (v : ℕ → Fin 3 → ℤ) (ε : ℝ) (cut : ℕ → ℝ)
    (T : Finset (Finset α)) (x : α → E) where
  M : ℕ → α
  Q : ℕ → List α
  vertex_mem : ∀ k, M k ∈ vertices (boundary T)
  mem_section : ∀ k, x (M k) ∈ meridianSection v ε cut k
  eq_of_mem : ∀ a ∈ vertices (boundary T), ∀ k, x a ∈ meridianSection v ε cut k → a = M k
  isRim : IsRim T ((List.range n).flatMap fun k => Q k ++ [M k])
  rim_mem : ∀ a ∈ (List.range n).flatMap fun k => Q k ++ [M k],
    a ∈ vertices (boundary T)
  chain : ∀ k < n, List.IsChain
    (fun a b => ({a, b} : Finset α) ∈ boundary T ∧
      convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) ⊆ corner v ε cut ((k + n - 1) % n))
    (M ((k + n - 1) % n) :: Q k ++ [M k])

/-- An edge of the rim is in one corner. -/
theorem IsTubeData.corner_unique (h : IsTubeData n v ε cut) (hx : PLDisc.IsEmbedded T x)
    {e : Finset α} (he : e ∈ boundary T) (hmeet : ∀ l < n,
      convexHull ℝ (x '' (e : Set α)) ∩ meridianSection v ε cut l ⊆ x '' (e : Set α))
    {j k : ℕ} (hj : j < n) (hk : k < n)
    (h₁ : convexHull ℝ (x '' (e : Set α)) ⊆ corner v ε cut j)
    (h₂ : convexHull ℝ (x '' (e : Set α)) ⊆ corner v ε cut k) : j = k := by
  have hbd2 : ∀ e ∈ boundary T, e.card = 2 := fun e he =>
    (mem_edges.1 (boundary_subset_edges he)).1
  have hbdv : ∀ {e}, e ∈ boundary T → ∀ {a}, a ∈ e → a ∈ vertices T := fun he a ha =>
    vertices_edges_subset (mem_vertices.2 ⟨_, boundary_subset_edges he, ha⟩)
  by_contra hne
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hbd2 e he)
  have hy : (1 / 2 : ℝ) • x a + (1 / 2 : ℝ) • x b ∈
      convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) :=
    convex_convexHull ℝ _
      (subset_convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) ⟨a, by simp, rfl⟩)
      (subset_convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) ⟨b, by simp, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨l, hl, -, -, hyl⟩ := h.exists_section
    (by rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]) (h₁ hy) (h₂ hy)
  obtain ⟨z, hz, e'⟩ := hmeet l hl ⟨hy, hyl⟩
  refine hab (hx.injOn (hbdv he (by simp)) (hbdv he (by simp)) ?_)
  simp only [coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · linear_combination (norm := module) (2 : ℝ) • e'
  · linear_combination (norm := module) (-2 : ℝ) • e'

/-- The rim meets the sections in their order, so that it is cut into pieces, one in each
corner. -/
private theorem RimOnTube.exists_pieces (h : IsTubeData n v ε cut) (hx : PLDisc.IsEmbedded T x)
    (hr : RimOnTube n v ε cut T x) (hdisc : IsDisc T) :
    Nonempty (RimPieces n v ε cut T x) := by
  classical
  have hn := h.three_le
  have hn0 : 0 < n := by omega
  choose m hm hmu using hr.existsUnique_mem
  let M : ℕ → α := fun k => m (k % n) (Nat.mod_lt k hn0)
  have hMv : ∀ k, M k ∈ vertices (boundary T) := fun k => (hm _ _).1
  have hMs : ∀ k, x (M k) ∈ meridianSection v ε cut k := fun k =>
    h.meridianSection_mod k ▸ (hm _ _).2
  have hMu : ∀ a ∈ vertices (boundary T), ∀ k, x a ∈ meridianSection v ε cut k → a = M k :=
    fun a ha k hk => hmu _ _ a ⟨ha, (h.meridianSection_mod k).symm ▸ hk⟩
  have hMinj : ∀ i < n, ∀ j < n, M i = M j → i = j := fun i hi j hj e => by
    have := h.section_disjoint (hMs i) (e.symm ▸ hMs j)
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  -- the number of the vertex of the corner of a boundary edge
  let band : α → α → ℕ := fun a b =>
    if hab : ({a, b} : Finset α) ∈ boundary T then ((hr.exists_corner _ hab).choose + 1) % n else n
  have band_spec : ∀ {a b}, ({a, b} : Finset α) ∈ boundary T → band a b < n ∧
      convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) ⊆
        corner v ε cut ((band a b + n - 1) % n) ∧
      ∀ j < n, convexHull ℝ (x '' (({a, b} : Finset α) : Set α)) ⊆ corner v ε cut j →
        band a b = (j + 1) % n := by
    intro a b hab
    obtain ⟨hj, hsub⟩ := (hr.exists_corner _ hab).choose_spec
    simp only [band, dif_pos hab]
    refine ⟨Nat.mod_lt _ hn0, ?_, fun j hj' hsub' => by
      rw [h.corner_unique hx hab (hr.inter_section _ hab) hj hj' hsub hsub']⟩
    convert hsub using 2
    generalize (hr.exists_corner _ hab).choose = c at hj ⊢
    rcases (show c + 1 < n ∨ c + 1 = n by omega) with h' | h'
    · rw [Nat.mod_eq_of_lt h', show c + 1 + n - 1 = c + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · rw [h', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have band_symm : ∀ a b, band a b = band b a := fun a b => by
    simp only [band, pair_comm a b]
  have hmark : ∀ {a b}, ({a, b} : Finset α) ∈ boundary T → ∀ i < n, (a = M i ∨ b = M i) →
      band a b = i ∨ band a b = (i + 1) % n := by
    intro a b hab i hi hor
    obtain ⟨j, hj, hsub⟩ := hr.exists_corner _ hab
    rw [(band_spec hab).2.2 j hj hsub]
    have hmj : x (M i) ∈ corner v ε cut j := hsub (subset_convexHull ℝ _
      (show x (M i) ∈ x '' (({a, b} : Finset α) : Set α) from
        ⟨M i, by rcases hor with rfl | rfl <;> simp, rfl⟩))
    by_cases hji : j = i
    · exact .inr (hji ▸ rfl)
    obtain ⟨l, hl, hlj, -, hyl⟩ := h.exists_section
      (by rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi]) hmj
      ((h.meridianSection_subset i).2 (hMs i))
    have hli := h.section_disjoint hyl (hMs i)
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi] at hli
    rw [Nat.mod_eq_of_lt hj, hli] at hlj
    exact .inl (hlj.resolve_left (Ne.symm hji)).symm
  have hswitch : ∀ {a b c}, ({a, b} : Finset α) ∈ boundary T →
      ({b, c} : Finset α) ∈ boundary T → ({a, b} : Finset α) ≠ {b, c} →
      (band b c = band a b ↔ ∀ i < n, b ≠ M i) := by
    intro a b c hab hbc hne
    refine ⟨fun e i hi hb => ?_, fun hb => ?_⟩
    · have h₁ := (band_spec hab).2.1
      have h₂ := (band_spec hbc).2.1
      rw [e] at h₂
      exact hr.change_corner _ hab _ hbc hne b (by simp) (by simp) i hi (hb ▸ hMs i) _
        (Nat.mod_lt _ hn0) h₁ h₂
    · obtain ⟨j, hj, hsub⟩ := hr.exists_corner _ hab
      obtain ⟨k, hk, hsub'⟩ := hr.exists_corner _ hbc
      rw [(band_spec hab).2.2 j hj hsub, (band_spec hbc).2.2 k hk hsub']
      by_contra hjk
      obtain ⟨l, hl, -, -, hyl⟩ := h.exists_section (j := j) (k := k) (by
          rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]; rintro rfl; exact hjk rfl)
        (hsub (subset_convexHull ℝ _ ⟨b, by simp, rfl⟩))
        (hsub' (subset_convexHull ℝ _ ⟨b, by simp, rfl⟩))
      exact hb l hl (hMu b (mem_vertices.2 ⟨_, hab, by simp⟩) l hyl)
  -- the rim, from `M 0` towards `M 1`
  obtain ⟨t, ht, hte, hfirst⟩ : ∃ t, IsRim T (M 0 :: t) ∧
      (pathEdges (M 0 :: t ++ [M 0])).toFinset = boundary T ∧
      ∀ b, [M 0, b] <+: M 0 :: t ++ [M 0] → band (M 0) b = 1 := by
    obtain ⟨l, hl⟩ := hdisc.exists_rim
    obtain ⟨t, ht, hte, -⟩ := hl.exists_start (hMv 0)
    have h3 : 2 ≤ t.length := by simpa using ht.three_le
    obtain ⟨b₁, u, rfl⟩ : ∃ b₁ u, t = b₁ :: u := by
      cases t with
      | nil => simp at h3
      | cons b u => exact ⟨b, u, rfl⟩
    obtain ⟨u, b₂, rfl⟩ : ∃ u' b₂, u = u' ++ [b₂] := by
      rcases List.eq_nil_or_concat u with rfl | ⟨u', b₂, rfl⟩
      · simp at h3
      · exact ⟨u', b₂, by simp⟩
    have he₁ : ({M 0, b₁} : Finset α) ∈ boundary T := hte ▸ List.mem_toFinset.2
      (mem_pathEdges_of_isInfix ⟨[], u ++ [b₂] ++ [M 0], by simp⟩)
    have he₂ : ({b₂, M 0} : Finset α) ∈ boundary T := hte ▸ List.mem_toFinset.2
      (mem_pathEdges_of_isInfix ⟨M 0 :: b₁ :: u, [], by simp⟩)
    have hne : ({b₁, M 0} : Finset α) ≠ {M 0, b₂} := fun e => by
      have hn := ht.nodup
      have hb : b₁ ∈ ({M 0, b₂} : Finset α) := e ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp at hn
    have hne' : band (M 0) b₂ ≠ band b₁ (M 0) := fun e =>
      ((hswitch (a := b₁) (b := M 0) (c := b₂) (pair_comm (M 0) b₁ ▸ he₁) (pair_comm b₂ (M 0) ▸ he₂)
        hne).1 e) 0 hn0 rfl
    rcases hmark he₁ 0 hn0 (.inl rfl) with h₀ | h₁
    · refine ⟨(b₁ :: (u ++ [b₂])).reverse, ?_, ?_, fun b hb => ?_⟩
      · refine isRim_cons ?_ (by simp) ?_
        · exact (List.Perm.cons _ (List.reverse_perm _)).nodup_iff.2 ht.nodup
        · rw [← hte, show M 0 :: (b₁ :: (u ++ [b₂])).reverse ++ [M 0] =
            (M 0 :: b₁ :: (u ++ [b₂]) ++ [M 0]).reverse by simp, pathEdges_reverse,
            List.toFinset_reverse]
      · rw [← hte, show M 0 :: (b₁ :: (u ++ [b₂])).reverse ++ [M 0] =
          (M 0 :: b₁ :: (u ++ [b₂]) ++ [M 0]).reverse by simp, pathEdges_reverse,
          List.toFinset_reverse]
      · obtain rfl : b = b₂ := by
          obtain ⟨s, hs⟩ := hb
          simp at hs
          exact hs.1
        rcases hmark (pair_comm b (M 0) ▸ he₂) 0 hn0 (.inl rfl) with h' | h'
        · exact absurd (h'.trans (h₀.symm.trans (band_symm _ _))) hne'
        · rw [h', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨_, ht, hte, fun b hb => ?_⟩
      obtain rfl : b = b₁ := by
        obtain ⟨s, hs⟩ := hb
        simp at hs
        exact hs.1
      rw [h₁, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have hLbd : ∀ {a b}, [a, b] <:+: M 0 :: t ++ [M 0] → ({a, b} : Finset α) ∈ boundary T :=
    fun hi => hte ▸ List.mem_toFinset.2 (mem_pathEdges_of_isInfix hi)
  have hndL : (t ++ [M 0]).Nodup :=
    (List.perm_append_singleton (M 0) t).nodup_iff.2 ht.nodup
  have h3t : 2 ≤ t.length := by simpa using ht.three_le
  have htriple : ∀ {a b c}, [a, b, c] <:+: M 0 :: t ++ [M 0] →
      ({a, b} : Finset α) ≠ {b, c} := by
    intro a b c hi e
    have hnd : [a, b, c].Nodup := by
      obtain ⟨p, s, hps⟩ := hi
      cases p with
      | nil =>
        cases t with
        | nil => simp at h3t
        | cons b' t =>
          cases t with
          | nil => simp at h3t
          | cons c' t =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hps
            obtain ⟨rfl, rfl, rfl, -⟩ := hps
            exact ht.nodup.sublist (by simp)
      | cons z p =>
        simp only [List.cons_append, List.cons.injEq] at hps
        exact hndL.sublist (List.IsInfix.sublist ⟨p, s, hps.2⟩)
    have hA : a ∈ ({b, c} : Finset α) := e ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hA
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    tauto
  obtain ⟨q, hq, hqk⟩ := List.exists_bands (band := band) (m := M) (n := n) (by omega) ht.nodup
    (fun i h0 hi => by
      have hv := hMv i
      obtain ⟨e, he, hie⟩ := mem_vertices.1 hv
      rw [← hte, List.mem_toFinset] at he
      rcases List.mem_append.1 (mem_of_mem_pathEdges he hie) with h' | h'
      · refine (List.mem_cons.1 h').resolve_left fun e => ?_
        have := hMinj i hi 0 hn0 e
        omega
      · have := hMinj i hi 0 hn0 (List.mem_singleton.1 h')
        omega)
    hMinj (fun a b hi i hin => hmark (hLbd hi) i hin)
    (fun a b c hi => hswitch (hLbd (List.IsInfix.trans (l₂ := [a, b, c]) ⟨[], [c], rfl⟩ hi))
      (hLbd (List.IsInfix.trans (l₂ := [a, b, c]) ⟨[a], [], rfl⟩ hi)) (htriple hi))
    hfirst
    (fun a hi => by
      rcases hmark (hLbd hi.isInfix) 0 hn0 (.inr rfl) with h' | h'
      · exact h'
      exfalso
      obtain ⟨b₁, u, rfl⟩ : ∃ b₁ u, t = b₁ :: u := by
        cases t with
        | nil => simp at h3t
        | cons b u => exact ⟨b, u, rfl⟩
      have hb := hfirst b₁ ⟨u ++ [M 0], rfl⟩
      have hau : a ∈ u := by
        rcases List.eq_nil_or_concat u with rfl | ⟨u', z, rfl⟩
        · simp at h3t
        obtain ⟨p, hp'⟩ := hi
        have hp'' : (p ++ [a]) ++ [M 0] = (M 0 :: b₁ :: u' ++ [z]) ++ [M 0] := by
          rw [List.append_assoc]; simpa using hp'
        have := (List.append_inj' (List.append_inj' hp'' rfl).1 rfl).2
        rw [List.singleton_inj.1 this]
        simp
      have hne : ({b₁, M 0} : Finset α) ≠ {M 0, a} := fun e => by
        have hn := ht.nodup
        have : b₁ ∈ ({M 0, a} : Finset α) := e ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp [hau] at hn
      refine ((hswitch (a := b₁) (b := M 0) (c := a) ?_ ?_ hne).1 ?_) 0 hn0 rfl
      · rw [pair_comm]; exact hLbd ⟨[], u ++ [M 0], rfl⟩
      · rw [pair_comm]; exact hLbd hi.isInfix
      · rw [band_symm, h', band_symm b₁, hb, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
  -- rewritten with the band of `v k` ending in `M k`
  let Q : ℕ → List α := fun k => q (if k = 0 then n else k)
  let R := (List.range n).flatMap fun k => Q k ++ [M k]
  have hRrot : R ~r M 0 :: t := by
    refine (List.IsRotated.trans ?_ (List.isRotated_append (l := [M 0]) (l' := t)).symm)
    rw [hq, show List.range' 1 n = List.range' 1 (n - 1) ++ [n] by
      conv_lhs => rw [show n = n - 1 + 1 by omega, List.range'_concat]
      rw [show 1 + 1 * (n - 1) = n by omega], List.flatMap_append, List.flatMap_singleton,
      Nat.mod_self]
    simp only [R, List.range_eq_range']
    rw [show List.range' 0 n = 0 :: List.range' 1 (n - 1) by
      conv_lhs => rw [show n = n - 1 + 1 by omega, List.range'_succ],
      List.flatMap_cons]
    refine List.IsRotated.trans List.isRotated_append ?_
    refine Eq.subst (motive := fun l => l ~r _) ?_ (List.IsRotated.refl _)
    congr 1
    refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range'_1] at hk
    simp only [Q, if_neg (show k ≠ 0 by omega), Nat.mod_eq_of_lt (show k < n by omega)]
  have hRnd : R.Nodup := hRrot.nodup_iff.2 ht.nodup
  have hQchain : ∀ k < n, List.IsChain (fun a b => band a b = k)
      (M ((k + n - 1) % n) :: Q k ++ [M k]) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · have := (hqk n (by omega) le_rfl).2
      simp only [Q, if_pos, Nat.mod_self, Nat.zero_add] at this ⊢
      exact this
    · have := (hqk k (by omega) hk.le).2
      rw [Nat.mod_eq_of_lt hk] at this
      simp only [Q, if_neg h0.ne', show k + n - 1 = k - 1 + n by omega, Nat.add_mod_right]
      exact this
  refine ⟨⟨M, Q, hMv, hMs, hMu, ?_, fun a ha => ?_,
    fun k hk => (hQchain k hk).imp fun a b hab => ?_⟩⟩
  · exact isRim_of_isRotated hte hRnd hRrot h3t
  · rcases List.mem_cons.1 (hRrot.mem_iff.1 ha) with rfl | hat'
    · exact hMv 0
    obtain ⟨p, r, rfl⟩ := List.mem_iff_append.1 hat'
    obtain ⟨b, r', hr'⟩ : ∃ b r', r ++ [M 0] = b :: r' :=
      List.exists_cons_of_ne_nil (by simp)
    refine mem_vertices.2 ⟨{a, b}, hLbd ⟨M 0 :: p, r', ?_⟩, mem_insert_self _ _⟩
    simp [hr']
  · have hmem : ({a, b} : Finset α) ∈ boundary T := by
      by_contra hnot
      simp only [band, dif_neg hnot] at hab
      omega
    exact ⟨hmem, hab ▸ (band_spec hmem).2.1⟩

open Classical in
/-- The segments of each corner: the piece of the rim there and the spokes to the cuts beside. -/
private def RimPieces.segments (P : RimPieces n v ε cut T x) (k : ℕ) :
    Finset (Finset E) :=
  ((boundary T).filter fun e : Finset α => convexHull ℝ (x '' (e : Set α)) ⊆
      corner v ε cut ((k + n - 1) % n)).image (fun e => e.image x) ∪
    {{stepPoint (cut k) (v k) (v (k + 1) - v k), x (P.M k)},
      {stepPoint (cut ((k + n - 1) % n)) (v ((k + n - 1) % n))
        (v ((k + n - 1) % n + 1) - v ((k + n - 1) % n)), x (P.M ((k + n - 1) % n))}}

/-- The cones from the lattice points on the pieces and the spokes to the cuts are embedded. -/
private theorem RimPieces.isEmbedded_cones (P : RimPieces n v ε cut T x) (h : IsTubeData n v ε cut)
    (hx : PLDisc.IsEmbedded T x) (hr : RimOnTube n v ε cut T x) :
    PLDisc.IsEmbedded (PLDisc.cones (Finset.range n) (fun k => latticePoint (v k)) P.segments)
      id := by
  classical
  have hn := h.three_le
  have hn0 : 0 < n := by omega
  have hper : Function.Periodic v n := h.periodic
  have hbd2 : ∀ e ∈ boundary T, e.card = 2 := fun e he =>
    (mem_edges.1 (boundary_subset_edges he)).1
  have hbdv : ∀ {e}, e ∈ boundary T → ∀ {a}, a ∈ e → a ∈ vertices T := fun he a ha =>
    vertices_edges_subset (mem_vertices.2 ⟨_, boundary_subset_edges he, ha⟩)
  let V : ℕ → E := fun k => latticePoint (v k)
  let c : ℕ → E := fun k => stepPoint (cut k) (v k) (v (k + 1) - v k)
  let prev : ℕ → ℕ := fun k => (k + n - 1) % n
  let M := P.M
  let G := P.segments
  have hprev : ∀ k < n, prev k < n ∧ (prev k + 1) % n = k := fun k hk =>
    ⟨Nat.mod_lt _ hn0, IsTubeData.prev_succ hk⟩
  have hVprev : ∀ k < n, V k = latticePoint (v (prev k + 1)) := fun k hk => by
    simp only [V]
    rw [← hper.map_mod_nat (prev k + 1), (hprev k hk).2]
  have hcorner : ∀ k < n, meridianSection v ε cut k ⊆ corner v ε cut (prev k) ∧
      meridianSection v ε cut (prev k) ⊆ corner v ε cut (prev k) := fun k hk => by
    refine ⟨?_, (h.meridianSection_subset (prev k)).2⟩
    have := (h.meridianSection_subset (prev k)).1
    rwa [← h.meridianSection_mod, (hprev k hk).2] at this
  have hcs : ∀ k, c k ∈ meridianSection v ε cut k := fun k => stepPoint_mem h.eps_pos.le
  have hspoke : ∀ k, convexHull ℝ (({c k, x (M k)} : Finset E) : Set E) ⊆
      meridianSection v ε cut k := fun k => convexHull_min (by
    simp only [coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hcs k, P.mem_section k⟩) convex_stepSection
  have hcM : ∀ i < n, ∀ k < n, x (M i) ≠ c k := fun i _ k hk => hr.ne_centre _ (P.vertex_mem i) k hk
  have memG : ∀ k < n, ∀ e ∈ G k,
      (∃ e₀ ∈ boundary T, convexHull ℝ (x '' (e₀ : Set α)) ⊆ corner v ε cut (prev k) ∧
        e = e₀.image x) ∨ ∃ i < n, meridianSection v ε cut i ⊆ corner v ε cut (prev k) ∧
        e = {c i, x (M i)} := by
    intro k hk e he
    simp only [G, RimPieces.segments, mem_union, mem_image, mem_filter, mem_insert,
      mem_singleton] at he
    rcases he with ⟨e₀, ⟨he₀, hs⟩, rfl⟩ | rfl | rfl
    exacts [.inl ⟨e₀, he₀, hs, rfl⟩, .inr ⟨k, hk, (hcorner k hk).1, rfl⟩,
      .inr ⟨prev k, (hprev k hk).1, (hcorner k hk).2, rfl⟩]
  have hsub : ∀ k < n, ∀ e ∈ G k, convexHull ℝ (e : Set E) ⊆ corner v ε cut (prev k) := by
    intro k hk e he
    rcases memG k hk e he with ⟨e₀, -, hs, rfl⟩ | ⟨i, -, hs, rfl⟩
    · rwa [coe_image]
    · exact (hspoke i).trans hs
  have hmixed : ∀ e₀ ∈ boundary T, ∀ i < n, ∀ y ∈ convexHull ℝ (x '' (e₀ : Set α)),
      y ∈ convexHull ℝ (({c i, x (M i)} : Finset E) : Set E) →
      y = x (M i) ∧ y ∈ e₀.image x := by
    intro e₀ he₀ i hi y hy hy'
    obtain ⟨a, ha, rfl⟩ := hr.inter_section e₀ he₀ i hi ⟨hy, hspoke i hy'⟩
    exact ⟨congrArg x (P.eq_of_mem a (mem_vertices.2 ⟨_, he₀, ha⟩) i (hspoke i hy')),
      mem_image_of_mem x ha⟩
  refine PLDisc.isEmbedded_cones ?_ ?_ ?_ ?_
  · intro k hk e he
    rcases memG k (mem_range.1 hk) e he with ⟨e₀, he₀, -, rfl⟩ | ⟨i, hi, -, rfl⟩
    · rw [card_image_of_injOn (hx.injOn.mono fun a ha => hbdv he₀ ha), hbd2 e₀ he₀]
    · exact card_pair (hcM i hi i hi).symm
  · intro k hk e he f hf y hy y' hy' s hs he'
    rw [mem_range] at hk
    rw [show latticePoint (v k) = _ from hVprev k hk] at he'
    exact eq_one_of_ray h.eps_pos
      (by linarith [(h.cut_mem (prev k + 1)).1, h.eps_pos])
      (by linarith [(h.cut_mem (prev k)).2, h.eps_pos])
      (hsub k hk e he hy) (hsub k hk f hf hy') hs he'
  · rintro j hj k hk e he f hf y ⟨hye, hyf⟩
    rw [mem_range] at hj hk
    rcases memG j hj e he with ⟨e₀, he₀, -, rfl⟩ | ⟨i, hi, -, rfl⟩ <;>
      rcases memG k hk f hf with ⟨f₀, hf₀, -, rfl⟩ | ⟨l, hl, -, rfl⟩
    · rw [coe_image] at hye hyf
      obtain ⟨-, s₀, hs, hes⟩ := mem_edges.1 (boundary_subset_edges he₀)
      obtain ⟨-, s₁, hs', hfs⟩ := mem_edges.1 (boundary_subset_edges hf₀)
      refine convexHull_mono ?_ (hx.convexHull_inter_subset hs hs' hes hfs ⟨hye, hyf⟩)
      rintro _ ⟨a, ha, rfl⟩
      simp only [coe_inter, Set.mem_inter_iff, mem_coe] at ha ⊢
      exact ⟨mem_image_of_mem x ha.1, mem_image_of_mem x ha.2⟩
    · rw [coe_image] at hye
      obtain ⟨rfl, he'⟩ := hmixed e₀ he₀ l hl y hye hyf
      exact subset_convexHull ℝ _ (mem_coe.2 (mem_inter.2 ⟨he', by simp⟩))
    · rw [coe_image] at hyf
      obtain ⟨rfl, hf'⟩ := hmixed f₀ hf₀ i hi y hyf hye
      exact subset_convexHull ℝ _ (mem_coe.2 (mem_inter.2 ⟨by simp, hf'⟩))
    · have := h.section_disjoint (hspoke i hye) (hspoke l hyf)
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hl] at this
      subst this
      rwa [inter_self]
  · intro i hi j hj hij e he f hf y hy y' hy' s hs t ht he'
    rw [mem_range] at hi hj
    rw [show latticePoint (v i) = _ from hVprev i hi,
      show latticePoint (v j) = _ from hVprev j hj] at he'
    obtain ⟨hs1, ht1, -⟩ := h.eq_one_of_corners (fun e' => hij (by
      rw [← (hprev i hi).2, ← (hprev j hj).2, Nat.add_mod, e', ← Nat.add_mod]))
      (hsub i hi e he hy) (hsub j hj f hf hy') hs ht he'
    exact ⟨hs1, ht1⟩

/-- The lattice points, the cuts and the points of the rim are distinct. -/
private theorem RimPieces.distinct (P : RimPieces n v ε cut T x) (h : IsTubeData n v ε cut)
    (hx : PLDisc.IsEmbedded T x) (hr : RimOnTube n v ε cut T x) :
    (∀ k < n, (latticePoint (v k) :: stepPoint (cut k) (v k) (v (k + 1) - v k) :: x (P.M k) ::
      (P.Q k).map x).Nodup) ∧
    (∀ i < n, ∀ j < n, i ≠ j →
      ∀ z ∈ latticePoint (v i) :: stepPoint (cut i) (v i) (v (i + 1) - v i) :: x (P.M i) ::
          (P.Q i).map x,
        z ∉ latticePoint (v j) :: stepPoint (cut j) (v j) (v (j + 1) - v j) :: x (P.M j) ::
          (P.Q j).map x) ∧
    ∀ i, ∀ j < n, latticePoint (v i) ≠ stepPoint (cut j) (v j) (v (j + 1) - v j) := by
  classical
  have hn := h.three_le
  have hn0 : 0 < n := by omega
  have hper : Function.Periodic v n := h.periodic
  let V : ℕ → E := fun k => latticePoint (v k)
  let c : ℕ → E := fun k => stepPoint (cut k) (v k) (v (k + 1) - v k)
  let M := P.M
  let Q := P.Q
  let R := (List.range n).flatMap fun k => Q k ++ [M k]
  have hRnd : R.Nodup := P.isRim.nodup
  have hcs : ∀ k, c k ∈ meridianSection v ε cut k := fun k => stepPoint_mem h.eps_pos.le
  -- the points are distinct
  have hVc : ∀ i k, latticePoint (v i) ∉ corner v ε cut k := fun i k => by
    rw [← hper i, show i + n = i + n - 1 + 1 by omega]
    exact h.latticePoint_notMem _ _
  have hVinj : ∀ i < n, ∀ j < n, V i = V j → i = j := fun i hi j hj e =>
    h.injOn hi hj (funext fun l => by
      simpa [V, latticePoint] using congrArg (fun w : E => w l) e)
  have hVcs : ∀ i, ∀ j < n, V i ≠ c j := fun i j _ e =>
    hVc i j (((show latticePoint (v i) = c j from e)) ▸
      ((h.meridianSection_subset j).2 (hcs j)))
  have hRv : ∀ a ∈ R, a ∈ vertices (boundary T) := P.rim_mem
  have hRx : ∀ a ∈ R, ∀ b ∈ R, x a = x b → a = b := fun a ha b hb e =>
    hx.injOn (vertices_boundary_subset (hRv a ha)) (vertices_boundary_subset (hRv b hb)) e
  have hblock : ∀ k < n, ∀ a ∈ Q k ++ [M k], a ∈ R := fun k hk a ha =>
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, ha⟩
  have hVR : ∀ i, ∀ a ∈ R, V i ≠ x a := fun i a ha e => by
    obtain ⟨d, hd', hda⟩ := mem_vertices.1 (hRv a ha)
    obtain ⟨j, -, hs⟩ := hr.exists_corner d hd'
    exact hVc i j ((show latticePoint (v i) = x a from e) ▸
      hs (subset_convexHull ℝ _ ⟨a, hda, rfl⟩))
  have hcR : ∀ j < n, ∀ a ∈ R, c j ≠ x a := fun j hj a ha e => hr.ne_centre a (hRv a ha) j hj e.symm
  have hcinj : ∀ i < n, ∀ j < n, c i = c j → i = j := fun i hi j hj e => by
    have := h.section_disjoint (hcs i) (e.symm ▸ hcs j)
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  obtain ⟨hblocks, hpair⟩ := List.nodup_flatMap.1 hRnd
  have hU : ∀ k < n, ∀ z ∈ V k :: c k :: x (M k) :: (Q k).map x,
      z = V k ∨ z = c k ∨ ∃ a ∈ Q k ++ [M k], x a = z := by
    intro k _ z hz
    simp only [List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | rfl | rfl | ⟨a, ha, rfl⟩
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, by simp, rfl⟩),
      .inr (.inr ⟨a, by simp [ha], rfl⟩)]
  have hnodup : ∀ k < n, (V k :: c k :: x (M k) :: (Q k).map x).Nodup := by
    intro k hk
    have hk' := hblocks k (List.mem_range.2 hk)
    have hperm : (M k :: Q k).Nodup :=
      (List.perm_append_singleton (M k) (Q k)).nodup_iff.1 hk'
    have hmem : ∀ a ∈ M k :: Q k, a ∈ R := fun a ha =>
      hblock k hk a ((List.perm_append_singleton (M k) (Q k)).mem_iff.2 ha)
    refine List.nodup_cons.2 ⟨fun hz => ?_, List.nodup_cons.2 ⟨fun hz => ?_,
      show ((M k :: Q k).map x).Nodup from hperm.map_on fun a ha b hb =>
        hRx a (hmem a ha) b (hmem b hb)⟩⟩
    · rcases List.mem_cons.1 hz with hz | hz
      · exact hVcs k k hk hz
      · obtain ⟨a, ha, e⟩ := List.mem_map.1 (show V k ∈ (M k :: Q k).map x from hz)
        exact hVR k a (hmem a ha) e.symm
    · obtain ⟨a, ha, e⟩ := List.mem_map.1 (show c k ∈ (M k :: Q k).map x from hz)
      exact hcR k hk a (hmem a ha) e.symm
  have hdisj : ∀ i < n, ∀ j < n, i ≠ j → ∀ a ∈ Q i ++ [M i], a ∉ Q j ++ [M j] := by
    intro i hi j hj hij a ha hb
    rw [List.pairwise_iff_getElem] at hpair
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hpair i j (by simpa using hi) (by simpa using hj) h'
        (by simpa using ha) (by simpa using hb)
    · exact hpair j i (by simpa using hj) (by simpa using hi) h'
        (by simpa using hb) (by simpa using ha)
  have hsep : ∀ i < n, ∀ j < n, i ≠ j → ∀ z ∈ V i :: c i :: x (M i) :: (Q i).map x,
      z ∉ V j :: c j :: x (M j) :: (Q j).map x := by
    intro i hi j hj hij z hz hz'
    rcases hU i hi z hz with rfl | rfl | ⟨a, ha, rfl⟩ <;>
      rcases hU j hj _ hz' with e | e | ⟨b, hb, e⟩
    · exact hij (hVinj i hi j hj e)
    · exact hVcs i j hj e
    · exact hVR i b (hblock j hj b hb) e.symm
    · exact hVcs j i hi e.symm
    · exact hij (hcinj i hi j hj e)
    · exact hcR i hi b (hblock j hj b hb) e.symm
    · exact hVR j a (hblock i hi a ha) e.symm
    · exact hcR j hj a (hblock i hi a ha) e.symm
    · exact hdisj i hi j hj hij a ha
        (hRx a (hblock i hi a ha) b (hblock j hj b hb) e.symm ▸ hb)
  exact ⟨hnodup, hsep, hVcs⟩

namespace IsTubeData

/-- A disc whose rim runs on the tube, crossing each meridian section once, makes the polygon
unknotted. -/
theorem isUnknot (h : IsTubeData n v ε cut) (hx : PLDisc.IsEmbedded T x)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hc : IsConnected T) (ha : TriangleSurface.IsAcyclic T)
    (hr : RimOnTube n v ε cut T x)
    (hp : Polygon.IsEmbedded n fun k => latticePoint (v k)) {K : Knot}
    (hK : K.type = Polygon.type _ hp) : K.1.IsUnknot := by
  classical
  have hn := h.three_le
  have hn0 : 0 < n := by omega
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := hr.existsUnique_mem 0 hn0
  have hne : (boundary T).Nonempty := by
    obtain ⟨e, he, -⟩ := mem_vertices.1 ha₀
    exact ⟨e, he⟩
  obtain ⟨P⟩ := hr.exists_pieces h hx (isDisc_of_eulerChar_eq_one hx.card_eq hd hc hne
    ((isAcyclic_iff_eulerChar_eq_one hx.card_eq hd hc hne).1 ha))
  obtain ⟨hnodup, hsep, hVcs⟩ := P.distinct h hx hr
  let V : ℕ → E := fun k => latticePoint (v k)
  let c : ℕ → E := fun k => stepPoint (cut k) (v k) (v (k + 1) - v k)
  let prev : ℕ → ℕ := fun k => (k + n - 1) % n
  let M := P.M
  let Q := P.Q
  let G := P.segments
  let R := (List.range n).flatMap fun k => Q k ++ [M k]
  have cone : ∀ k < n, ∀ e ∈ G k, insert (V k) e ∈ PLDisc.cones (Finset.range n) V G :=
    fun k hk e he => mem_biUnion.2 ⟨k, mem_range.2 hk, mem_image_of_mem _ he⟩
  have hleft : ∀ k < n, ({V k, c k, x (M k)} : Finset E) ∈ PLDisc.cones (Finset.range n) V G :=
    fun k hk => cone k hk _ (by simp [G, RimPieces.segments, c, M])
  have hright : ∀ k < n, ({c k, x (M k), V ((k + 1) % n)} : Finset E) ∈
      PLDisc.cones (Finset.range n) V G := fun k hk => by
    have hp' : prev ((k + 1) % n) = k := by
      simp only [prev]
      rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod, show k + 1 + (n - 1) = k + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    convert cone ((k + 1) % n) (Nat.mod_lt _ hn0) {c k, x (M k)} (by
      simp [G, RimPieces.segments, c, M, prev] at hp' ⊢
      simp [hp']) using 1
    ext; simp only [mem_insert, mem_singleton]; tauto
  have hfan : ∀ k < n, List.IsChain
      (fun a b => ({V k, a, b} : Finset E) ∈ PLDisc.cones (Finset.range n) V G)
      (x (M ((k + n - 1) % n)) :: (Q k).map x ++ [x (M k)]) := by
    intro k hk
    rw [show x (M ((k + n - 1) % n)) :: (Q k).map x ++ [x (M k)] =
      (M ((k + n - 1) % n) :: Q k ++ [M k]).map x by simp]
    refine List.isChain_map_of_isChain x (fun a b hab => ?_) (P.chain k hk)
    exact cone k hk {x a, x b} (mem_union_left _ (mem_image.2
      ⟨{a, b}, mem_filter.2 hab, by simp⟩))
  -- the polygon through the cuts
  have hA : PLDisc.IsEdgeList (PLDisc.cones (Finset.range n) V G)
      ((List.range n).flatMap fun k => [V k, c k]) := by
    have hedge : ∀ {t : Finset E}, t ∈ PLDisc.cones (Finset.range n) V G → ∀ a ∈ t, ∀ b ∈ t,
        a ≠ b → ({a, b} : Finset E) ∈ edges (PLDisc.cones (Finset.range n) V G) :=
      fun ht a ha b hb hab => mem_edges.2 ⟨card_pair hab, _, ht,
        Finset.insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hb⟩⟩
    have hchain : ∀ d s, s + d = n → List.IsChain
        (fun a b => ({a, b} : Finset E) ∈ edges (PLDisc.cones (Finset.range n) V G))
        ((List.range' s d).flatMap (fun k => [V k, c k]) ++ [V 0]) := by
      intro d
      induction d with
      | zero => intro s _; simp
      | succ d ih =>
        intro s hs
        have hs' : s < n := by omega
        have h₁ := hedge (hleft s hs') (V s) (by simp) (c s) (by simp) (hVcs s s hs')
        have h₂ := hedge (hright s hs') (c s) (by simp) (V ((s + 1) % n)) (by simp)
          (hVcs _ s hs').symm
        have hd' := ih (s + 1) (by omega)
        simp only [List.range'_succ, List.flatMap_cons, List.cons_append, List.nil_append]
        refine hd'.cons (fun z hz => ?_) |>.cons_cons h₁
        cases d with
        | zero =>
          rw [show s + 1 = n by omega, Nat.mod_self] at h₂
          simp at hz
          exact hz ▸ h₂
        | succ d =>
          rw [Nat.mod_eq_of_lt (by omega)] at h₂
          simp [List.range'_succ] at hz
          exact hz ▸ h₂
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hnd : ((List.range (j + 1)).flatMap fun k => [V k, c k]).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun k hk => ?_, ?_⟩
      · simpa using hVcs k k (List.mem_range.1 hk)
      · refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab z hz hz' => ?_
        rw [List.mem_range] at ha hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
        exact hsep a ha b hb hab.ne z
          (by rcases hz with rfl | rfl <;> simp [V, c])
          (by rcases hz' with e | e <;> simp [e, V, c])
    have := hchain (j + 1) 0 (by omega)
    rw [← List.range_eq_range'] at this
    rw [List.range_succ_eq_map, List.flatMap_cons] at hnd this ⊢
    refine .of_chain ?_ hnd this
    have hlen : ∀ I : List ℕ, (I.flatMap fun k => [V k, c k]).length = 2 * I.length := fun I => by
      induction I with
      | nil => rfl
      | cons i I ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
          List.length_nil]; omega
    simp [hlen]
    omega
  have hcuts := isLoopOfType_cuts (n := n) (by omega) cut (fun k =>
    ⟨by linarith [(h.cut_mem k).1, h.eps_pos], by linarith [(h.cut_mem k).2, h.eps_pos]⟩) hp
  simp only [← stepPoint_eq] at hcuts
  obtain ⟨-, hiff⟩ := PLDisc.isLoopOfType_bands (κ := Polygon.type _ hp)
    (P.isEmbedded_cones h hx hr) hn V c
    (fun k => x (M k)) (fun k => (Q k).map x) hnodup hsep hleft hright hfan hA
  simp only [List.map_id] at hiff
  have hR : Polygon.IsLoopOfType (R.map x) (Polygon.type _ hp) := by
    have := hiff.2 hcuts
    rwa [show R.map x = (List.range n).flatMap fun k => (Q k).map x ++ [x (M k)] by
      simp [R, List.map_flatMap]]
  exact hx.isUnknot_of_isRim hd hc ha P.isRim hR hK

end IsTubeData

end Canon.GridExterior
