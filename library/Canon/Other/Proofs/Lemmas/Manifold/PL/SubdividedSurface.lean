import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedCircuit
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedTriangle
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Basic
import Mathlib.Data.Finset.Sort

/-!
# Triangles and chains of edges in a subdivision

The triangles of a subdivision that lie in given triangles of the complex: an edge lies in as many
of them as there are given triangles around it, or in two when it is inside one of them, and they
make a disc when the given triangles do. A chain of edges is cut into a chain of edges.

## Main definitions

* `Canon.refinedTriangles`: the triangles of a subdivision inside given ones.

## Main results

* `Canon.IsSubdivision.card_refinedTriangles_filter`
* `Canon.IsSubdivision.isDisc_refinedTriangles`
* `Canon.IsSubdivision.exists_chain`
-/

noncomputable section

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K K' : Geometry.SimplicialComplex ℝ E} {A : Finset (Finset E)} {a ρ τ t σ : Finset E}

open scoped Classical in
/-- The triangles of `K'` whose open triangle lies in that of one of `A`. -/
def refinedTriangles (hK' : K'.faces.Finite) (A : Finset (Finset E)) : Finset (Finset E) :=
  (topFaces hK' 2).filter fun τ => ∃ t ∈ A, openFace τ ⊆ openFace t

omit [DecidableEq E] in
/-- Membership among the refined triangles. -/
theorem mem_refinedTriangles {hK' : K'.faces.Finite} :
    τ ∈ refinedTriangles hK' A ↔
      (τ ∈ K'.faces ∧ τ.card = 3) ∧ ∃ t ∈ A, openFace τ ⊆ openFace t := by
  classical
  simp [refinedTriangles, mem_topFaces]

namespace IsSubdivision

omit [DecidableEq E] in
/-- The face that carries a face lies in each face of the complex which carries a larger one. -/
theorem carrier_subset (ha : a ∈ K'.faces) (hρ : ρ ∈ K.faces) (hat : openFace a ⊆ openFace ρ)
    (hσ : σ ∈ K.faces) (hsub : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (σ : Set E)) : ρ ⊆ σ := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces ha)
  exact face_subset_of_mem hρ hσ (hat hx) (hsub (openFace_subset_convexHull a hx))

omit [DecidableEq E] in
/-- A triangle inside a triangle contains no faces carried off it. -/
theorem carrier_subset_of_subset (ha : a ∈ K'.faces) (hρ : ρ ∈ K.faces)
    (hat : openFace a ⊆ openFace ρ) (ht : t ∈ K.faces) (haτ : a ⊆ τ)
    (hτt : openFace τ ⊆ openFace t) : ρ ⊆ t :=
  carrier_subset ha hρ hat ht ((convexHull_mono (Finset.coe_subset.2 haτ)).trans
    (convexHull_subset_of_openFace_subset hτt))

omit [DecidableEq E] in
/-- The part in given faces of the space of the complex is a union of cells of the subdivision. -/
theorem isCellUnion_biUnion (hsub : IsSubdivision K' K) (hA : ∀ t ∈ A, t ∈ K.faces) :
    IsCellUnion K' (⋃ t ∈ A, convexHull ℝ (t : Set E)) := by
  refine ⟨iUnion₂_subset fun t ht => hsub.space_eq ▸ K.convexHull_subset_space (hA t ht), ?_⟩
  rintro s hs ⟨y, hys, hy⟩
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  obtain ⟨ρ, hρ, hsρ⟩ := hsub.exists_openFace_subset hs
  exact (convexHull_subset_of_openFace_subset hsρ).trans ((convexHull_mono (Finset.coe_subset.2
    (face_subset_of_mem hρ (hA t ht) (hsρ hys) hyt))).trans
      (subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E)) ht))

variable [FiniteDimensional ℝ E]

/-- An edge of a subdivision lies in two refined triangles when it is inside one of the given
ones, and otherwise in as many as there are given triangles around the edge that carries it. -/
theorem card_refinedTriangles_filter (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    (hA : ∀ t ∈ A, t ∈ K.faces) (hA₃ : ∀ t ∈ A, t.card = 3) (ha : a ∈ K'.faces)
    (ha₂ : a.card = 2) (hρ : ρ ∈ K.faces) (hat : openFace a ⊆ openFace ρ) :
    ((refinedTriangles hK' A).filter (a ⊆ ·)).card =
      if ρ.card = 3 then (if ρ ∈ A then 2 else 0) else (A.filter (ρ ⊆ ·)).card := by
  classical
  have h : (refinedTriangles hK' A).filter (a ⊆ ·) = (A.filter (ρ ⊆ ·)).biUnion fun t =>
      hK'.toFinset.filter fun τ : Finset E ↦ τ.card = 3 ∧ a ⊆ τ ∧ openFace τ ⊆ openFace t := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_refinedTriangles, Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨⟨hτ, h3⟩, t, ht, hτt⟩, haτ⟩
      exact ⟨t, ⟨ht, carrier_subset_of_subset ha hρ hat (hA t ht) haτ hτt⟩, hτ, h3, haτ, hτt⟩
    · rintro ⟨t, ⟨ht, -⟩, hτ, h3, haτ, hτt⟩
      exact ⟨⟨⟨hτ, h3⟩, t, ht, hτt⟩, haτ⟩
  rw [h, Finset.card_biUnion]
  · refine (Finset.sum_congr rfl fun t ht => ?_).trans (?_ :
      ∑ t ∈ A.filter (ρ ⊆ ·), (if ρ = t then 2 else 1) = _)
    · convert hsub.card_trianglesIn hK' (hA t (Finset.mem_filter.1 ht).1)
        (hA₃ t (Finset.mem_filter.1 ht).1) ha ha₂ hρ (Finset.mem_filter.1 ht).2 hat
    split_ifs with h3 hm
    · have : A.filter (ρ ⊆ ·) = {ρ} := Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨hm, subset_rfl⟩, fun t ht => (Finset.eq_of_subset_of_card_le
          (Finset.mem_filter.1 ht).2 (by rw [h3, hA₃ t (Finset.mem_filter.1 ht).1])).symm⟩
      simp [this]
    · refine (Finset.sum_eq_zero fun t ht => absurd ?_ hm)
      obtain ⟨ht, hρt⟩ := Finset.mem_filter.1 ht
      exact Finset.eq_of_subset_of_card_le hρt (by rw [h3, hA₃ t ht]) ▸ ht
    · rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun t ht => if_neg fun h : ρ = t => h3
        (h ▸ hA₃ t (Finset.mem_filter.1 ht).1)
  · intro s hs t ht hne
    refine Finset.disjoint_left.2 fun τ hτs hτt => hne ?_
    obtain ⟨hτ, -, -, hs'⟩ := Finset.mem_filter.1 hτs
    obtain ⟨-, -, -, ht'⟩ := Finset.mem_filter.1 hτt
    obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces (hK'.mem_toFinset.1 hτ))
    exact face_eq_of_mem_openFace (hA s (Finset.mem_filter.1 hs).1)
      (hA t (Finset.mem_filter.1 ht).1) (hs' hx) (ht' hx)

/-- The refined triangles of a disc form a disc on the same set. -/
theorem isDisc_refinedTriangles (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite)
    (hA : ∀ t ∈ A, t ∈ K.faces) (hAd : IsDisc A) :
    IsDisc (refinedTriangles hK' A) ∧
      ⋃ τ ∈ refinedTriangles hK' A, convexHull ℝ (τ : Set E) =
        ⋃ t ∈ A, convexHull ℝ (t : Set E) := by
  obtain ⟨j, hj, -⟩ := hAd.exists_bijOn_plBall (g := id) (fun t ht => K.indep (hA t ht))
    fun s hs t ht => by
      simpa using K.inter_subset_convexHull (hA s hs) (hA t ht)
  simp only [image_id] at hj
  have hU := hsub.isCellUnion_biUnion hA
  obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space hK' hU.subset hU.convexHull_subset
  have htop : topFaces hL 2 = refinedTriangles hK' A := by
    ext τ
    rw [mem_topFaces, hLf, mem_refinedTriangles]
    constructor
    · rintro ⟨⟨hτ, hτU⟩, h3⟩
      obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hτ)
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hτU (openFace_subset_convexHull τ hx))
      obtain ⟨ρ, hρ, hτρ⟩ := hsub.exists_openFace_subset hτ
      have hρt := face_subset_of_mem hρ (hA t ht) (hτρ hx) hxt
      have : ρ = t := Finset.eq_of_subset_of_card_le hρt (by
        have := card_le_of_openFace_subset (K'.indep hτ) hτρ
        rw [hAd.card_eq t ht]
        omega)
      exact ⟨⟨hτ, h3⟩, t, ht, this ▸ hτρ⟩
    · rintro ⟨⟨hτ, h3⟩, t, ht, hτt⟩
      exact ⟨⟨hτ, (convexHull_subset_of_openFace_subset hτt).trans
        (subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E)) ht)⟩, h3⟩
  obtain ⟨hd, -, hsimp⟩ := isDisc_topFaces_of_image_eq hL hj.isPiecewiseAffineOn hj.bijOn.injOn
    (hj.bijOn.image_eq.trans hLs.symm)
  rw [htop] at hd hsimp
  refine ⟨hd, (iUnion₂_subset fun τ hτ => ?_).antisymm ?_⟩
  · obtain ⟨-, t, ht, hτt⟩ := mem_refinedTriangles.1 hτ
    exact (convexHull_subset_of_openFace_subset hτt).trans
      (subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E)) ht)
  · rw [← hLs]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨-, τ, hτ, hsτ⟩ := mem_simplices.1 (hsimp.symm.subset (hL.mem_toFinset.2 hs))
    exact mem_iUnion₂.2 ⟨τ, hτ, convexHull_mono (Finset.coe_subset.2 hsτ) hxs⟩

section Chain

variable {p : ℕ → E} {n : ℕ}

/-- The points of a chain, the vertex `p i` at the time `i`. -/
private def chainPoint (p : ℕ → E) (n : ℕ) (θ : ℝ) : E :=
  AffineMap.lineMap (p (min ⌊θ⌋₊ (n - 1))) (p (min ⌊θ⌋₊ (n - 1) + 1))
    (θ - (min ⌊θ⌋₊ (n - 1) : ℕ))

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem chainPoint_eq {i : ℕ} (hi : i < n) {θ : ℝ}
    (hθ : θ ∈ Icc (i : ℝ) (i + 1)) :
    chainPoint p n θ = AffineMap.lineMap (p i) (p (i + 1)) (θ - i) := by
  rcases hθ.2.eq_or_lt with h | h
  · subst h
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
    · rw [chainPoint, show min ⌊(i : ℝ) + 1⌋₊ (n - 1) = i by
        rw [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by simp, Nat.floor_natCast]; omega]
    · rw [chainPoint, show min ⌊(i : ℝ) + 1⌋₊ (n - 1) = i + 1 by
        rw [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by simp, Nat.floor_natCast]; omega]
      simp
  · have hf : ⌊θ⌋₊ = i := Nat.floor_eq_iff (by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) i]) |>.2
      ⟨hθ.1, h⟩
    rw [chainPoint, hf, show min i (n - 1) = i by omega]

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem chainPoint_natCast (hn : 0 < n) {a : ℕ} (ha : a ≤ n) :
    chainPoint p n a = p a := by
  rcases ha.eq_or_lt with rfl | h
  · rw [chainPoint_eq (i := a - 1) (by omega) ⟨by simp, by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]⟩, Nat.cast_sub hn]
    simp [show a - 1 + 1 = a by omega]
  · rw [chainPoint_eq h ⟨le_rfl, by linarith⟩]
    simp

omit [FiniteDimensional ℝ E] in
private theorem chainPoint_mem_openFace (hinj : InjOn p (Iic n)) {i : ℕ} (hi : i < n) {θ : ℝ}
    (hθ : θ ∈ Ioo (i : ℝ) (i + 1)) :
    chainPoint p n θ ∈ openFace ({p i, p (i + 1)} : Finset E) := by
  have hne : p i ≠ p (i + 1) := fun h => by
    have := hinj (mem_Iic.2 hi.le) (mem_Iic.2 (Nat.succ_le_of_lt hi)) h
    omega
  rw [chainPoint_eq hi ⟨hθ.1.le, hθ.2.le⟩, AffineMap.lineMap_apply_module]
  refine ⟨fun v => if v = p i then 1 - (θ - i) else θ - i, ?_, ?_, ?_⟩
  · intro v _
    dsimp only
    split_ifs <;> linarith [hθ.1, hθ.2]
  · simp [Finset.sum_pair hne, hne.symm]
  · simp [Finset.sum_pair hne, hne.symm]

omit [DecidableEq E] in
private theorem exists_Ioo_or_natCast {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) n) :
    (∃ a ≤ n, θ = (a : ℕ)) ∨ ∃ i < n, θ ∈ Ioo (i : ℝ) (i + 1) := by
  rcases (Nat.floor_le hθ.1).eq_or_lt with h | h
  · exact .inl ⟨⌊θ⌋₊, by exact_mod_cast h ▸ hθ.2, h.symm⟩
  · refine .inr ⟨⌊θ⌋₊, ?_, h, Nat.lt_floor_add_one θ⟩
    exact_mod_cast h.trans_le hθ.2

variable (hn : 0 < n) (hinj : InjOn p (Iic n))
  (hp : ∀ i < n, ({p i, p (i + 1)} : Finset E) ∈ K.faces)

omit [FiniteDimensional ℝ E] in
include hn hinj hp in
private theorem injOn_chainPoint : InjOn (chainPoint p n) (Icc (0 : ℝ) n) := by
  have hpair : ∀ i < n, ({p i, p (i + 1)} : Finset E).card = 2 := fun i hi =>
    Finset.card_pair fun h => by
      have := hinj (mem_Iic.2 hi.le) (mem_Iic.2 (Nat.succ_le_of_lt hi)) h
      omega
  have hvert : ∀ a ≤ n, ({p a} : Finset E) ∈ K.faces := fun a ha => by
    rcases ha.eq_or_lt with rfl | h
    · exact K.down_closed (hp (a - 1) (by omega)) (by simp [show a - 1 + 1 = a by omega]) (by simp)
    · exact K.down_closed (hp a h) (by simp) (by simp)
  have hno : ∀ a ≤ n, ∀ i < n, p a ∉ openFace ({p i, p (i + 1)} : Finset E) := fun a ha i hi h => by
    have := congrArg Finset.card
      (face_eq_of_mem_openFace (hvert a ha) (hp i hi) (by rw [openFace_singleton]; rfl) h)
    rw [Finset.card_singleton, hpair i hi] at this
    omega
  intro θ hθ θ' hθ' h
  rcases exists_Ioo_or_natCast hθ with ⟨a, ha, rfl⟩ | ⟨i, hi, hθi⟩ <;>
    rcases exists_Ioo_or_natCast hθ' with ⟨a', ha', rfl⟩ | ⟨i', hi', hθi'⟩
  · rw [chainPoint_natCast hn ha, chainPoint_natCast hn ha'] at h
    rw [hinj (mem_Iic.2 ha) (mem_Iic.2 ha') h]
  · rw [chainPoint_natCast hn ha] at h
    exact absurd (h ▸ chainPoint_mem_openFace hinj hi' hθi') (hno a ha i' hi')
  · rw [chainPoint_natCast hn ha'] at h
    exact absurd (h ▸ chainPoint_mem_openFace hinj hi hθi) (hno a' ha' i hi)
  · have he := face_eq_of_mem_openFace (hp i hi) (hp i' hi') (chainPoint_mem_openFace hinj hi hθi)
      (h ▸ chainPoint_mem_openFace hinj hi' hθi')
    obtain rfl : i = i' := by
      have h1 : p i ∈ ({p i', p (i' + 1)} : Finset E) := he ▸ by simp
      have h2 : p (i + 1) ∈ ({p i', p (i' + 1)} : Finset E) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have m : ∀ {a b}, a ≤ n → b ≤ n → p a = p b → a = b := fun ha hb h =>
        hinj (mem_Iic.2 ha) (mem_Iic.2 hb) h
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        have := m (by omega) (by omega) h1 <;> have := m (by omega) (by omega) h2 <;> omega
    rw [chainPoint_eq hi ⟨hθi.1.le, hθi.2.le⟩, chainPoint_eq hi ⟨hθi'.1.le, hθi'.2.le⟩] at h
    have hne : p i ≠ p (i + 1) := fun e => by
      have := hinj (mem_Iic.2 hi.le) (mem_Iic.2 (Nat.succ_le_of_lt hi)) e
      omega
    linarith [AffineMap.lineMap_injective ℝ hne h]

omit [FiniteDimensional ℝ E] in
include hn hinj hp in
/-- A chain of edges of the complex is cut by a subdivision into a chain of its edges from the
same first point to the same last, whose edges and points are all those of the subdivision in
the chain. -/
theorem exists_chain (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite) :
    ∃ (q : ℕ → E) (m : ℕ), 0 < m ∧ q 0 = p 0 ∧ q m = p n ∧ InjOn q (Iic m) ∧
      (∀ e, (∃ j < m, e = {q j, q (j + 1)}) ↔
        e ∈ K'.faces ∧ e.card = 2 ∧ ∃ i < n, openFace e ⊆ openFace {p i, p (i + 1)}) ∧
      ∀ v, {v} ∈ K'.faces → (∃ i < n, v ∈ segment ℝ (p i) (p (i + 1))) → ∃ j ≤ m, q j = v := by
  classical
  have hP := injOn_chainPoint hn hinj hp
  set P := chainPoint p n with hPdef
  have hseg : ∀ {i}, i < n → ∀ {v}, v ∈ segment ℝ (p i) (p (i + 1)) →
      ∃ θ ∈ Icc (i : ℝ) (i + 1), P θ = v := by
    intro i hi v hv
    rw [segment_eq_image_lineMap] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    refine ⟨i + c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    rw [hPdef, chainPoint_eq hi ⟨by linarith [hc.1], by linarith [hc.2]⟩, add_sub_cancel_left]
  have hIcc : ∀ {i}, i < n → Icc (i : ℝ) (i + 1) ⊆ Icc (0 : ℝ) n := fun {i} hi θ h =>
    ⟨le_trans (Nat.cast_nonneg i) h.1, h.2.trans (by exact_mod_cast Nat.succ_le_of_lt hi)⟩
  have hfin : {θ ∈ Icc (0 : ℝ) n | ({P θ} : Finset E) ∈ K'.faces}.Finite :=
    Finite.of_finite_image ((hK'.toFinset.biUnion id).finite_toSet.subset
      (image_subset_iff.2 fun θ h => Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨_, hK'.mem_toFinset.2 h.2, Finset.mem_singleton_self _⟩))) (hP.mono fun θ h => h.1)
  set Θ := hfin.toFinset with hΘdef
  have hΘ : ∀ {θ}, θ ∈ Θ ↔ θ ∈ Icc (0 : ℝ) n ∧ ({P θ} : Finset E) ∈ K'.faces := by simp [Θ]
  -- the vertices of the chain are points of the subdivision
  have hcast : ∀ a ≤ n, (a : ℝ) ∈ Θ := by
    intro a ha
    refine hΘ.2 ⟨⟨Nat.cast_nonneg a, by exact_mod_cast ha⟩, ?_⟩
    rw [hPdef, chainPoint_natCast hn ha]
    have hv : ({p a} : Finset E) ∈ K.faces := by
      rcases ha.eq_or_lt with rfl | h
      · exact K.down_closed (hp (a - 1) (by omega)) (by simp [show a - 1 + 1 = a by omega])
          (by simp)
      · exact K.down_closed (hp a h) (by simp) (by simp)
    have hmem : p a ∈ openFace ({p a} : Finset E) := by rw [openFace_singleton]; rfl
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace (K := K') (x := p a)
      (hsub.space_eq ▸ openFace_subset_space hv hmem)
    obtain ⟨ρ, hρ, hsρ⟩ := hsub.exists_openFace_subset hs
    obtain rfl := face_eq_of_mem_openFace hρ hv (hsρ hxs) hmem
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm
      ((card_le_of_openFace_subset (K'.indep hs) hsρ).trans_eq (Finset.card_singleton _))
      (K'.nonempty_of_mem_faces hs).card_pos)
    rw [openFace_singleton, mem_singleton_iff] at hxs
    exact hxs ▸ hs
  -- between two times in an interval lie the open edges on their points
  have hbetween : ∀ {i}, i < n → ∀ {u w μ : ℝ}, u ∈ Icc (i : ℝ) (i + 1) → w ∈ Icc (i : ℝ) (i + 1) →
      u < μ → μ < w → P μ ∈ openFace ({P u, P w} : Finset E) := by
    intro i hi u w μ hu hw hum hmw
    have hne : P u ≠ P w := fun h => (hum.trans hmw).ne (hP (hIcc hi hu) (hIcc hi hw) h)
    have hd : 0 < w - u := by linarith
    refine ⟨fun v => if v = P u then (w - μ) / (w - u) else (μ - u) / (w - u), fun v _ => ?_, ?_,
      ?_⟩
    · dsimp only
      split_ifs <;> apply div_pos <;> linarith
    · simp only [Finset.sum_pair hne, if_true, if_neg hne.symm]
      field_simp
      ring
    · simp only [Finset.sum_pair hne, if_true, if_neg hne.symm]
      rw [hPdef, chainPoint_eq hi hu, chainPoint_eq hi hw,
        chainPoint_eq hi ⟨hu.1.trans hum.le, hmw.le.trans hw.2⟩]
      simp only [AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp <;> ring
  -- an edge of the subdivision inside an edge of the chain joins two times with none between
  have hedge : ∀ {e : Finset E} {i}, e ∈ K'.faces → e.card = 2 → i < n →
      openFace e ⊆ openFace ({p i, p (i + 1)} : Finset E) → ∃ u ∈ Θ, ∃ w ∈ Θ,
        u ∈ Icc (i : ℝ) (i + 1) ∧ w ∈ Icc (i : ℝ) (i + 1) ∧ u < w ∧ e = {P u, P w} ∧
          ∀ θ ∈ Θ, θ ≤ u ∨ w ≤ θ := by
    intro e i he he2 hi hsub'
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he2
    have hend : ∀ z ∈ ({x, y} : Finset E), ∃ θ ∈ Θ, θ ∈ Icc (i : ℝ) (i + 1) ∧ P θ = z := by
      intro z hz
      obtain ⟨θ, hθ, rfl⟩ := hseg hi (by
        rw [← convexHull_pair, ← Finset.coe_pair]
        exact convexHull_subset_of_openFace_subset hsub' (subset_convexHull ℝ _ hz))
      exact ⟨θ, hΘ.2 ⟨hIcc hi hθ, K'.down_closed he (Finset.singleton_subset_iff.2 hz) (by simp)⟩,
        hθ, rfl⟩
    obtain ⟨u, hu, hui, rfl⟩ := hend x (by simp)
    obtain ⟨w, hw, hwi, rfl⟩ := hend y (by simp)
    have key : ∀ {a b : ℝ}, a ∈ Icc (i : ℝ) (i + 1) → b ∈ Icc (i : ℝ) (i + 1) →
        ({P a, P b} : Finset E) ∈ K'.faces → ({P a, P b} : Finset E).card = 2 →
          ∀ θ ∈ Θ, θ ≤ a ∨ b ≤ θ := by
      intro a b ha hb hf hf2 θ hθ
      by_contra h
      push Not at h
      have := congrArg Finset.card (face_eq_of_mem_openFace (hΘ.1 hθ).2 hf
        (by rw [openFace_singleton]; rfl) (hbetween hi ha hb h.1 h.2))
      rw [Finset.card_singleton, hf2] at this
      omega
    rcases lt_or_gt_of_ne (fun h : u = w => hxy (h ▸ rfl)) with h | h
    · exact ⟨u, hu, w, hw, hui, hwi, h, rfl, key hui hwi he he2⟩
    · exact ⟨w, hw, u, hu, hwi, hui, h, Finset.pair_comm _ _,
        key hwi hui (Finset.pair_comm (P u) (P w) ▸ he) (Finset.pair_comm (P u) (P w) ▸ he2)⟩
  -- number the times in increasing order
  obtain ⟨m, hm⟩ : ∃ m, Θ.card = m + 1 :=
    ⟨Θ.card - 1, by have := Finset.card_pos.2 ⟨_, hcast 0 (Nat.zero_le n)⟩; omega⟩
  set f := Θ.orderEmbOfFin hm with hfdef
  let g : ℕ → ℝ := fun j => f ⟨min j m, by omega⟩
  have hg : ∀ j, g j ∈ Θ := fun j => Θ.orderEmbOfFin_mem hm _
  have hgi : ∀ {a b}, a ≤ m → b ≤ m → (g a < g b ↔ a < b) := fun {a b} ha hb => by
    simp only [g, OrderEmbedding.lt_iff_lt, Fin.mk_lt_mk]
    omega
  have hsurj : ∀ θ ∈ Θ, ∃ j ≤ m, g j = θ := fun θ hθ => by
    rw [← Finset.mem_coe, ← Θ.range_orderEmbOfFin hm] at hθ
    obtain ⟨j, rfl⟩ := hθ
    exact ⟨j, Nat.lt_succ_iff.1 j.2, by simp [g, f, Nat.min_eq_left (Nat.lt_succ_iff.1 j.2)]⟩
  have hg0 : g 0 = ((0 : ℕ) : ℝ) := by
    obtain ⟨j, hj, hj0⟩ := hsurj _ (hcast 0 (Nat.zero_le n))
    refine le_antisymm (not_lt.1 fun h => ?_) (by simpa using (hΘ.1 (hg 0)).1.1)
    rw [← hj0, hgi hj (Nat.zero_le m)] at h
    omega
  have hgm : g m = (n : ℝ) := by
    obtain ⟨j, hj, hjn⟩ := hsurj _ (hcast n le_rfl)
    refine le_antisymm (hΘ.1 (hg m)).1.2 (not_lt.1 fun h => ?_)
    rw [← hjn, hgi le_rfl hj] at h
    omega
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [hg0] at hgm; exact_mod_cast absurd hgm (by exact_mod_cast hn.ne)
    · exact h
  refine ⟨fun j => P (g j), m, hm0, ?_, ?_, ?_, fun e => ⟨?_, ?_⟩, fun v hv ⟨i, hi, hvi⟩ => ?_⟩
  · simp only [hg0, hPdef]; exact chainPoint_natCast hn (Nat.zero_le n)
  · simp only [hgm, hPdef]; exact chainPoint_natCast hn le_rfl
  · intro a ha b hb h
    have := hP (hΘ.1 (hg a)).1 (hΘ.1 (hg b)).1 h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd this ((hgi ha hb).2 h').ne
    · exact h'
    · exact absurd this ((hgi hb ha).2 h').ne'
  · rintro ⟨j, hj, rfl⟩
    have hlt : g j < g (j + 1) := (hgi hj.le hj).2 j.lt_succ_self
    have hnone : ∀ θ ∈ Θ, θ ≤ g j ∨ g (j + 1) ≤ θ := fun θ hθ => by
      obtain ⟨a, ha, rfl⟩ := hsurj θ hθ
      rcases Nat.lt_or_ge j a with h | h
      · exact .inr (not_lt.1 fun h' => by rw [hgi ha hj] at h'; omega)
      · exact .inl (not_lt.1 fun h' => by rw [hgi hj.le ha] at h'; omega)
    set μ := (g j + g (j + 1)) / 2 with hμ
    have hμI : μ ∈ Icc (0 : ℝ) n :=
      ⟨by linarith [(hΘ.1 (hg j)).1.1], by linarith [(hΘ.1 (hg (j + 1))).1.2]⟩
    have hμΘ : μ ∉ Θ := fun h => by rcases hnone μ h with h | h <;> linarith
    obtain ⟨a, ha, ha'⟩ | ⟨i, hi, hμi⟩ := exists_Ioo_or_natCast hμI
    · exact absurd (ha' ▸ hcast a ha) hμΘ
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace (K := K') (x := P μ)
      (hsub.space_eq ▸ openFace_subset_space (hp i hi) (chainPoint_mem_openFace hinj hi hμi))
    obtain ⟨ρ, hρ, hsρ⟩ := hsub.exists_openFace_subset hs
    obtain rfl := face_eq_of_mem_openFace hρ (hp i hi) (hsρ hxs)
      (chainPoint_mem_openFace hinj hi hμi)
    have hs2 : s.card = 2 := by
      have h1 := (card_le_of_openFace_subset (K'.indep hs) hsρ).trans Finset.card_le_two
      have h2 := (K'.nonempty_of_mem_faces hs).card_pos
      by_contra h
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
      rw [openFace_singleton, mem_singleton_iff] at hxs
      exact hμΘ (hΘ.2 ⟨hμI, hxs ▸ hs⟩)
    obtain ⟨u, hu, w, hw, hui, hwi, huw, rfl, hno⟩ := hedge hs hs2 hi hsρ
    have hμuw : u < μ ∧ μ < w := by
      obtain ⟨ω, hω, hω1, hωx⟩ := hxs
      have hne : P u ≠ P w := fun h => huw.ne (hP (hIcc hi hui) (hIcc hi hwi) h)
      rw [Finset.sum_pair hne] at hω1 hωx
      have hu' := hω (P u) (by simp)
      have hw' := hω (P w) (by simp)
      generalize ω (P u) = α, ω (P w) = β at hu' hw' hω1 hωx
      obtain rfl : β = 1 - α := by linarith
      have hmid : u < α * u + (1 - α) * w ∧ α * u + (1 - α) * w < w := by
        constructor <;> nlinarith [mul_pos hu' (sub_pos.2 huw), mul_pos hw' (sub_pos.2 huw)]
      have hP' : P (α * u + (1 - α) * w) = P μ := by
        rw [← hωx, hPdef, chainPoint_eq hi ⟨hui.1.trans hmid.1.le, hmid.2.le.trans hwi.2⟩,
          chainPoint_eq hi hui, chainPoint_eq hi hwi]
        simp only [AffineMap.lineMap_apply_module]
        module
      exact hP (hIcc hi ⟨hui.1.trans hmid.1.le, hmid.2.le.trans hwi.2⟩) hμI hP' ▸ hmid
    obtain rfl : u = g j := le_antisymm ((hnone u hu).resolve_right fun h => by linarith)
      ((hno _ (hg j)).resolve_right fun h => by linarith)
    obtain rfl : w = g (j + 1) :=
      le_antisymm ((hno _ (hg (j + 1))).resolve_left fun h => by linarith)
      ((hnone w hw).resolve_left fun h => by linarith)
    exact ⟨hs, hs2, i, hi, hsρ⟩
  · rintro ⟨he, he2, i, hi, hsub'⟩
    obtain ⟨u, hu, w, hw, -, -, huw, rfl, hno⟩ := hedge he he2 hi hsub'
    obtain ⟨a, ha, rfl⟩ := hsurj u hu
    obtain ⟨b, hb, rfl⟩ := hsurj w hw
    have hab := (hgi ha hb).1 huw
    refine ⟨a, by omega, ?_⟩
    obtain rfl : b = a + 1 := by
      by_contra h
      rcases hno _ (hg (a + 1)) with h' | h'
      · exact absurd h' (not_le.2 ((hgi ha (by omega)).2 a.lt_succ_self))
      · exact absurd h' (not_le.2 ((hgi (by omega) hb).2 (by omega)))
    rfl
  · obtain ⟨θ, hθ, rfl⟩ := hseg hi hvi
    obtain ⟨j, hj, rfl⟩ := hsurj θ (hΘ.2 ⟨hIcc hi hθ, hv⟩)
    exact ⟨j, hj, rfl⟩

end Chain

end IsSubdivision

end Canon
