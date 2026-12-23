import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Subcomplex
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLManifold.Descent
import Canon.Lemmas.StatementNotions.PLTopology.Affine

/-!
# Alexander's trick for the dual cells of a triangulation

The barycentric coordinates of a triangulation cut a compact manifold into dual cells: the sets on
which given coordinates are the largest ones.  A homeomorphism that fixes the boundary and maps
every dual cell to itself is isotopic to the identity.

A point `x` of the manifold is the sum of a part of mass `1 - t` and one of mass `t`.  The first is
the excess of the coordinates of `x` over a level.  So it lies at the vertices at which the
coordinates are largest, and the second part, scaled to mass one, is a point in the dual cell of
these vertices.  At the time `t` the isotopy applies the homeomorphism to the second part alone.
This remains true if the coordinates are shifted a little before they are compared.

## Main definitions

* `PLTopology.leaders h θ p`: the indices at which the functions `h i + θ i` are largest at `p`.

## Main results

* `PLTopology.exists_coordinates`: barycentric coordinates of a compact polyhedron.
* `PLTopology.exists_forall_isIsotopicToId`: the isotopy.
-/

open Set Filter Topology PLBlob PiecewiseLinear AbstractSimplicialComplex
open Geometry.SimplicialComplex
open scoped Manifold

noncomputable section

namespace PLTopology

section Fill

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem nonempty_filter_nonempty : (Finset.univ.filter (Finset.Nonempty (α := ι))).Nonempty :=
  ⟨Finset.univ, by simp⟩

/-- The number that has to be added to the numbers `a i` so that their positive parts have the sum
`c`. -/
def fill (a : ι → ℝ) (c : ℝ) : ℝ :=
  (Finset.univ.filter Finset.Nonempty).inf' nonempty_filter_nonempty fun σ : Finset ι =>
    (c - ∑ i ∈ σ, a i) / σ.card

theorem sum_max_fill (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : ∑ i, max (a i + fill a c) 0 = c := by
  classical
  refine le_antisymm ?_ ?_
  · have h1 : ∑ i, max (a i + fill a c) 0 =
        ∑ i ∈ Finset.univ.filter (fun i => 0 < a i + fill a c), (a i + fill a c) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        split_ifs with h
        exacts [max_eq_left h.le, max_eq_right (not_lt.1 h)]
    rw [h1]
    rcases (Finset.univ.filter (fun i => 0 < a i + fill a c)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact hc
    · have h2 : fill a c ≤ _ := Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [le_div_iff₀ (Nat.cast_pos.2 h.card_pos)] at h2
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  · obtain ⟨σ, hσ, h⟩ := Finset.exists_mem_eq_inf' (nonempty_filter_nonempty (ι := ι))
      fun σ : Finset ι => (c - ∑ i ∈ σ, a i) / σ.card
    have hpos : (0 : ℝ) < σ.card := Nat.cast_pos.2 (Finset.mem_filter.1 hσ).2.card_pos
    have h2 : fill a c * σ.card = c - ∑ i ∈ σ, a i := by
      rw [fill, h, div_mul_cancel₀ _ hpos.ne']
    calc c = ∑ i ∈ σ, (a i + fill a c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            linarith
      _ ≤ ∑ i ∈ σ, max (a i + fill a c) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
      _ ≤ ∑ i, max (a i + fill a c) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ σ) fun i _ _ =>
              le_max_right _ _

omit [Nonempty ι] in
theorem max_eq_of_sum_eq {a : ι → ℝ} {d d' : ℝ}
    (h : ∑ i, max (a i + d) 0 = ∑ i, max (a i + d') 0) (i : ι) :
    max (a i + d) 0 = max (a i + d') 0 := by
  wlog hd : d ≤ d' generalizing d d'
  · exact (this h.symm (le_of_not_ge hd)).symm
  exact (Finset.sum_eq_sum_iff_of_le fun i _ =>
    max_le_max_right 0 (by gcongr)).1 h i (Finset.mem_univ i)

theorem isPLOn_fill (s : Set ((ι → ℝ) × ℝ)) : IsPLOn (fun q => fill q.1 q.2) s := by
  refine isPLOn_inf' nonempty_filter_nonempty fun σ _ => isPLOn_of_isLinearMap ⟨?_, ?_⟩ s
  · intro x y
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · intro c x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

end Fill

section Head

variable {ι : Type*} [Fintype ι] [Nonempty ι] {θ y : ι → ℝ} {t : ℝ}

/-- The part of mass `1 - t` of the point `y` of a simplex that lies at the vertices where
`y + t • θ` is large. -/
def head (θ y : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  max (y i + t * θ i + fill (fun j => y j + t * θ j) (1 - t)) 0

theorem head_nonneg (i : ι) : 0 ≤ head θ y t i := le_max_right _ _

theorem sum_head (ht : t ≤ 1) : ∑ i, head θ y t i = 1 - t :=
  sum_max_fill (fun j => y j + t * θ j) (sub_nonneg.2 ht)

theorem head_eq {u : ι → ℝ} (ht : t ≤ 1) {d : ℝ} (hu : ∀ i, u i = max (y i + t * θ i + d) 0)
    (h : ∑ i, u i = 1 - t) : head θ y t = u := by
  funext i
  refine (max_eq_of_sum_eq (a := fun j => y j + t * θ j) ?_ i).trans (hu i).symm
  rw [← Finset.sum_congr rfl fun i _ => hu i, h]
  exact sum_head ht

/-- The rest is largest, for the shifts `t • θ`, where the head is not zero. -/
theorem add_le_of_head_pos {i : ι} (hi : 0 < head θ y t i) (j : ι) :
    y j - head θ y t j + t * θ j ≤ y i - head θ y t i + t * θ i := by
  have h1 : head θ y t i = _ := max_eq_left (lt_max_iff.1 hi |>.resolve_right (lt_irrefl 0)).le
  have h2 : _ ≤ head θ y t j := le_max_left _ _
  rw [h1]
  linarith

theorem head_le (hy : y ∈ stdSimplex ℝ ι) (ht : t ∈ Icc (0 : ℝ) 1) (hθ : ∀ i, ∑ j, (θ i - θ j) < 1)
    (i : ι) : head θ y t i ≤ y i := by
  refine max_le ?_ (hy.1 i)
  by_contra! h
  have h1 : ∑ j, (y j + t * (θ j - θ i)) < ∑ j, head θ y t j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [sum_head ht.2, Finset.sum_add_distrib, hy.2, ← Finset.mul_sum] at h1
  have h2 : ∑ j, (θ j - θ i) = -∑ j, (θ i - θ j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  nlinarith [hθ i, ht.1]

theorem isPLOn_head (θ : ι → ℝ) (s : Set ((ι → ℝ) × ℝ)) :
    IsPLOn (fun q : (ι → ℝ) × ℝ => head θ q.1 q.2) s := by
  have h1 (j : ι) : IsPLOn (fun q : (ι → ℝ) × ℝ => q.1 j + q.2 * θ j) s :=
    isPLOn_of_isLinearMap ⟨fun x y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring, fun c x => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring⟩ s
  have h2 : IsPLOn (fun q : (ι → ℝ) × ℝ => 1 - q.2) s := (isPLOn_const 1 s).sub
    (isPLOn_of_isLinearMap (f := Prod.snd) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ s)
  have h3 : IsPLOn (fun (q : (ι → ℝ) × ℝ) j => q.1 j + q.2 * θ j) s := isPLOn_pi h1
  have h4 := (isPLOn_fill univ).comp (h3.prodMk h2) (mapsTo_univ _ _)
  exact isPLOn_pi fun i => ((h1 i).add h4).max (isPLOn_const 0 s)

end Head

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The cone of a piecewise-linear map: on the height `t` it is the map shrunk by the factor `t`. -/
theorem IsPLOn.cone {f : E → F} {s : Set E} (hf : IsPLOn f s)
    (hs : IsCompact s) :
    IsPLOn (fun q : E × ℝ => q.2 • f (q.2⁻¹ • q.1)) {q | 0 ≤ q.2 ∧ ∃ z ∈ s, q.1 = q.2 • z} := by
  classical
  obtain ⟨A, hA⟩ := hf.2
  refine ⟨?_, A.image fun a => a.linear.toAffineMap.comp AffineMap.fst +
    ((LinearMap.toSpanSingleton ℝ F (a 0)) ∘ₗ LinearMap.snd ℝ E ℝ).toAffineMap, ?_⟩
  · rintro ⟨x, t⟩ ⟨ht, z, hz, hx⟩
    obtain rfl | ht := (show 0 ≤ t from ht).eq_or_lt
    · obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hf.1).isBounded.exists_norm_le
      obtain rfl : x = 0 := by simpa using hx
      have h0 : ((0 : ℝ) • f ((0 : ℝ)⁻¹ • (0 : E))) = 0 := zero_smul ℝ _
      rw [ContinuousWithinAt, h0]
      refine squeeze_zero_norm' (a := fun q : E × ℝ => |q.2| * C) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨hq0, w, hw, hqw⟩ := hq
        rw [norm_smul, Real.norm_eq_abs]
        obtain h | h := hq0.eq_or_lt
        · simp [← h]
        · rw [hqw, inv_smul_smul₀ h.ne']
          exact mul_le_mul_of_nonneg_left (hC _ (mem_image_of_mem f hw)) (abs_nonneg _)
      · have : Continuous fun q : E × ℝ => |q.2| * C := by fun_prop
        simpa using (this.tendsto ((0 : E), (0 : ℝ))).mono_left nhdsWithin_le_nhds
    · have hmem : {q : E × ℝ | 0 < q.2} ∈ 𝓝 (x, t) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds ht
      have hc : ContinuousWithinAt (fun q : E × ℝ => q.2⁻¹ • q.1)
          ({q | 0 ≤ q.2 ∧ ∃ z ∈ s, q.1 = q.2 • z} ∩ {q | 0 < q.2}) (x, t) :=
        ((continuousAt_snd.inv₀ ht.ne').smul continuousAt_fst).continuousWithinAt
      have hx' : (t⁻¹ • x : E) ∈ s := by
        rw [show x = t • z from hx, inv_smul_smul₀ ht.ne']
        exact hz
      have h1 := ContinuousWithinAt.comp (f := fun q : E × ℝ => q.2⁻¹ • q.1) (g := f) (x := (x, t))
        (hf.1 _ hx') hc fun q hq => by
          obtain ⟨⟨-, w, hw, hqw⟩, h⟩ := hq
          change q.2⁻¹ • q.1 ∈ s
          rw [hqw, inv_smul_smul₀ (show 0 < q.2 from h).ne']
          exact hw
      exact (continuousWithinAt_inter hmem).1 (continuousAt_snd.continuousWithinAt.smul h1)
  · rintro ⟨x, t⟩ ⟨ht, z, hz, hx⟩
    obtain ⟨a, ha, h⟩ := hA z hz
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    obtain rfl : x = t • z := hx
    have h3 := congrFun a.decomp z
    rw [Pi.add_apply] at h3
    obtain rfl | ht := (show 0 ≤ t from ht).eq_or_lt
    · simp
    · simp only [inv_smul_smul₀ ht.ne', h, h3]
      simp [smul_add]

/-- The coordinates of the points of a simplex are affine functions. -/
theorem exists_affineMap_closedFace {n : ℕ} {L : (Fin n → ℝ) →ₗ[ℝ] E} {s : Finset (Fin n)}
    (hs : s.Nonempty) (hL : InjOn L (closedFace s)) :
    ∃ a : E →ᵃ[ℝ] (Fin n → ℝ), ∀ y ∈ closedFace s, a (L y) = y := by
  classical
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {y | ∀ i ∉ s, y i = 0}
      add_mem' := fun hx hy i hi => by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c x hx i hi => by rw [Pi.smul_apply, hx i hi, smul_zero] }
  let φ : W →ₗ[ℝ] E × ℝ := (L.prod (∑ i, LinearMap.proj i)) ∘ₗ W.subtype
  have hφ : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    have h1 : L y.1 = 0 := h1
    have h2 : ∑ i, y.1 i = 0 := by simpa [φ] using h2
    have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
    set δ : ℝ := (s.card * (1 + ‖y.1‖))⁻¹ with hδ
    have hδ0 : 0 < δ := by positivity
    have hb : ∀ i, |δ * y.1 i| ≤ (s.card : ℝ)⁻¹ := fun i => by
      rw [abs_mul, abs_of_pos hδ0, hδ, mul_inv, mul_assoc]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact (norm_le_pi_norm y.1 i).trans (by linarith)
    set β : Fin n → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0 with hβ
    have hsum : ∑ i, β i = 1 := by
      rw [hβ, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hc.ne']
    have hβs : β ∈ closedFace s := ⟨⟨fun i => by
      by_cases h : i ∈ s
      · simp [hβ, h]
      · simp [hβ, h], hsum⟩, fun i hi => if_neg hi⟩
    have hys : β + δ • y.1 ∈ closedFace s := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · by_cases h : i ∈ s
        · have := (abs_le.1 (hb i)).1
          simp only [hβ, Pi.add_apply, h, if_true, Pi.smul_apply, smul_eq_mul]
          linarith
        · simp [hβ, h, y.2 i h]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hsum,
          ← Finset.mul_sum, h2, mul_zero, add_zero]
      · simp [hβ, hi, y.2 i hi]
    have h3 := hL hys hβs (by rw [map_add, map_smul, h1, smul_zero, add_zero])
    exact Subtype.ext ((smul_eq_zero.1 (add_eq_left.1 h3)).resolve_left hδ0.ne')
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective φ hφ
  refine ⟨(W.subtype ∘ₗ g).toAffineMap.comp ((AffineMap.id ℝ E).prod (AffineMap.const ℝ E 1)),
    fun y hy => ?_⟩
  have h1 : φ ⟨y, hy.2⟩ = (L y, 1) := Prod.ext rfl (by simpa [φ] using hy.1.2)
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy.2⟩)
  rw [LinearMap.comp_apply, h1] at h2
  exact h2

/-- **Barycentric coordinates** of a compact polyhedron, for a triangulation in which a given
polyhedron is a subcomplex. -/
theorem exists_coordinates [FiniteDimensional ℝ E] {P B : Set E} (hP : IsCompactPolyhedron P)
    (hB : IsCompactPolyhedron B) (hBP : B ⊆ P) :
    ∃ (n : ℕ) (g : E → Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] E), IsPLOn g P ∧
      (∀ x ∈ P, g x ∈ stdSimplex ℝ (Fin n) ∧ L (g x) = x) ∧
        ∀ x ∈ P, ∀ y ∈ stdSimplex ℝ (Fin n), (∀ i, g x i = 0 → y i = 0) →
          L y ∈ P ∧ g (L y) = y ∧ (x ∈ B → L y ∈ B) := by
  classical
  obtain ⟨T, p, hT, hTB⟩ := Canon.exists_triangulation_of_polyhedra hP (ι := Unit)
    (B := fun _ => B) (fun _ => hB) (fun _ => hBP) (Homeomorph.refl P)
  set L := Fintype.linearCombination ℝ p
  let Γ (x : P) : Fin T.numVertices → ℝ := (T.toHomeomorph.symm x).1
  have hΓL (x : P) : L (Γ x) = x := by
    have := hT (T.toHomeomorph.symm x)
    rw [T.toHomeomorph.apply_symm_apply] at this
    exact this.symm
  have hLΓ (y : T.complex.stdRealization) : ∃ h : L y.1 ∈ P, Γ ⟨L y.1, h⟩ = y.1 := by
    have h : ((T.toHomeomorph y : P) : E) = L y.1 := hT y
    refine ⟨h ▸ (T.toHomeomorph y).2, ?_⟩
    have : (⟨L y.1, h ▸ (T.toHomeomorph y).2⟩ : P) = T.toHomeomorph y := Subtype.ext h.symm
    change (T.toHomeomorph.symm _).1 = _
    rw [this, T.toHomeomorph.symm_apply_apply]
  have hinj : InjOn L T.complex.stdRealization := fun y hy y' hy' h => by
    obtain ⟨h1, h2⟩ := hLΓ ⟨y, hy⟩
    obtain ⟨h3, h4⟩ := hLΓ ⟨y', hy'⟩
    exact h2.symm.trans ((congrArg Γ (Subtype.ext h)).trans h4)
  have hface (s) (hs : s ∈ T.faces) : closedFace s ⊆ T.complex.stdRealization := fun y hy =>
    mem_iUnion₂.2 ⟨s, hs, hy⟩
  obtain ⟨g, hg⟩ := exists_extension (W := Fin T.numVertices → ℝ)
    (fun x : P => (⟨Γ x, trivial⟩ : (univ : Set (Fin T.numVertices → ℝ))))
  have hg (x : P) : g x = Γ x := hg x
  have hstd (x : P) : Γ x ∈ T.complex.stdRealization := (T.toHomeomorph.symm x).2
  choose! a ha using fun s (hs : s ∈ T.faces) =>
    exists_affineMap_closedFace (T.nonempty_of_mem s hs) (hinj.mono (hface s hs))
  refine ⟨T.numVertices, g, L, ⟨continuousOn_iff_continuous_domRestrict.2 ?_,
    (Finset.univ : Finset (Finset (Fin T.numVertices))).image a, fun x hx => ?_⟩, fun x hx => ?_,
    fun x hx y hy hxy => ?_⟩
  · exact (continuous_subtype_val.comp T.toHomeomorph.symm.continuous).congr fun x => (hg x).symm
  · obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (hstd ⟨x, hx⟩)
    refine ⟨a s, Finset.mem_image_of_mem a (Finset.mem_univ s), ?_⟩
    have := ha s hs _ h
    rw [hΓL] at this
    exact (hg ⟨x, hx⟩).trans this.symm
  · rw [hg ⟨x, hx⟩]
    obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (hstd ⟨x, hx⟩)
    exact ⟨h.1, hΓL ⟨x, hx⟩⟩
  · rw [hg ⟨x, hx⟩] at hxy
    obtain ⟨s, hs, h⟩ := Canon.exists_mem_openSimplex (hstd ⟨x, hx⟩)
    have hys : y ∈ closedFace s := ⟨hy, fun i hi => hxy i (h.1 i hi)⟩
    obtain ⟨h1, h2⟩ := hLΓ ⟨y, hface s hs hys⟩
    refine ⟨h1, (hg ⟨_, h1⟩).trans h2, fun hxB => hTB () s hs _ h ?_ y hys⟩
    exact (hΓL ⟨x, hx⟩).symm ▸ hxB

section Push

variable {n : ℕ} [NeZero n] {P B : Set E} {g : E → Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E}
  {θ : Fin n → ℝ} {F G : E → E}

/-- The indices at which the functions `h i + θ i` are largest. -/
def leaders {ι T : Type*} (h : ι → T → ℝ) (θ : ι → ℝ) (p : T) : Set ι :=
  {i | ∀ j, h j p + θ j ≤ h i p + θ i}

/-- The map that acts by `F` on the part of mass `t` and does not move the rest. -/
def push (g : E → Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] E) (θ : Fin n → ℝ) (F : E → E) (q : E × ℝ) :
    E :=
  L (head θ (g q.1) q.2) + q.2 • F (q.2⁻¹ • (q.1 - L (head θ (g q.1) q.2)))

variable (hgL : ∀ x ∈ P, g x ∈ stdSimplex ℝ (Fin n) ∧ L (g x) = x)
  (hface : ∀ x ∈ P, ∀ y ∈ stdSimplex ℝ (Fin n), (∀ i, g x i = 0 → y i = 0) →
    L y ∈ P ∧ g (L y) = y ∧ (x ∈ B → L y ∈ B))
  (hθ : ∀ i, ∑ j, (θ i - θ j) < 1)
include hgL hface hθ

/-- The part of mass `t` of a point of the polyhedron. -/
theorem exists_rest {x : E} (hx : x ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ P, (x ∈ B → z ∈ B) ∧ g x = head θ (g x) t + t • g z ∧
      (∀ F, push g L θ F (x, t) = L (head θ (g x) t) + t • F z) ∧
      (t ≠ 0 → ∀ i, 0 < head θ (g x) t i → i ∈ leaders (fun i z => g z i) θ z) := by
  have hs := (hgL x hx).1
  have hle := head_le hs ht hθ
  obtain rfl | ht0 := ht.1.eq_or_lt
  · have h : head θ (g x) 0 = g x := funext fun i =>
      (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1
        (by rw [sum_head zero_le_one, hs.2, sub_zero]) i (Finset.mem_univ i)
    exact ⟨x, hx, id, by simp [h], fun F => by simp [push], fun h => (h rfl).elim⟩
  set y : Fin n → ℝ := t⁻¹ • (g x - head θ (g x) t) with hy
  have hty : t • y = g x - head θ (g x) t := smul_inv_smul₀ ht0.ne' _
  obtain ⟨h1, h2, h3⟩ := hface x hx y ⟨fun i => mul_nonneg (inv_nonneg.2 ht0.le)
    (sub_nonneg.2 (hle i)), by
      simp only [hy, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hs.2, sum_head ht.2]
      rw [sub_sub_cancel, inv_mul_cancel₀ ht0.ne']⟩ fun i hi => by
        have h := le_antisymm (hi ▸ hle i) (head_nonneg i)
        simp [hy, hi, h]
  refine ⟨L y, h1, h3, by rw [h2, hty, add_sub_cancel], fun F => ?_, fun _ i hi j => ?_⟩
  · have h4 : t⁻¹ • (x - L (head θ (g x) t)) = L y := by
      rw [hy, map_smul, map_sub, (hgL x hx).2]
    rw [push, h4]
  · have h4 := add_le_of_head_pos hi j
    have h5 (i) : t * y i = g x i - head θ (g x) t i := congrFun hty i
    rw [← h5, ← h5, ← mul_add, ← mul_add] at h4
    change g (L y) j + θ j ≤ g (L y) i + θ i
    rw [h2]
    exact le_of_mul_le_mul_left h4 ht0

theorem push_zero (F : E → E) {x : E} (hx : x ∈ P) : push g L θ F (x, 0) = x := by
  obtain ⟨z, hz, -, hxz, hpush, -⟩ := exists_rest hgL hface hθ hx (left_mem_Icc.2 zero_le_one)
  rw [zero_smul, add_zero] at hxz
  rw [hpush, zero_smul, add_zero, ← hxz, (hgL x hx).2]

theorem push_one (F : E → E) {x : E} (hx : x ∈ P) : push g L θ F (x, 1) = F x := by
  obtain ⟨z, hz, -, hxz, hpush, -⟩ := exists_rest hgL hface hθ hx (right_mem_Icc.2 zero_le_one)
  have h : head θ (g x) 1 = 0 := funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => head_nonneg i).1
      (by rw [sum_head le_rfl, sub_self]) i (Finset.mem_univ i)
  rw [h, one_smul, zero_add] at hxz
  rw [hpush, h, map_zero, zero_add, one_smul, ← (hgL z hz).2, ← hxz, (hgL x hx).2]

theorem push_of_mem (hF : ∀ z ∈ P, z ∈ B → F z = z) {x : E} (hx : x ∈ P) (hxB : x ∈ B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : push g L θ F (x, t) = x := by
  obtain ⟨z, hz, hzB, hxz, hpush, -⟩ := exists_rest hgL hface hθ hx ht
  have h := congrArg L hxz
  rw [map_add, map_smul, (hgL z hz).2, (hgL x hx).2] at h
  rw [hpush, hF z hz (hzB hxB)]
  exact h.symm

/-- The map `F` acts on the part of mass `t`. -/
theorem push_spec (hF : MapsTo F P P)
    (hFl : ∀ x ∈ P, leaders (fun i z => g z i) θ (F x) = leaders (fun i z => g z i) θ x) {x : E}
    (hx : x ∈ P) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    push g L θ F (x, t) ∈ P ∧ (∀ G, (∀ z ∈ P, G (F z) = z) →
      push g L θ G (push g L θ F (x, t), t) = x) := by
  obtain rfl | ht0 := eq_or_ne t 0
  · rw [push_zero hgL hface hθ F hx]
    exact ⟨hx, fun G _ => push_zero hgL hface hθ G hx⟩
  obtain ⟨z, hz, -, hxz, hpush, hlead⟩ := exists_rest hgL hface hθ hx ht
  have hw := (hgL _ (hF hz)).1
  set u := head θ (g x) t
  have hpos : 0 < t := ht.1.lt_of_ne' ht0
  -- the head lies over the vertices of the simplex of `F z`
  have hsupp (i) (hi : g (F z) i = 0) : u i = 0 := by
    refine ((head_nonneg i).eq_or_lt.resolve_right fun h => ?_).symm
    have h1 : i ∈ leaders (fun i z => g z i) θ (F z) := hFl z hz ▸ hlead ht0 i h
    have h2 : ∑ j, (g (F z) j) ≤ ∑ j, (θ i - θ j) := Finset.sum_le_sum fun j _ => by
      have := h1 j
      simp only [hi] at this
      linarith
    rw [hw.2] at h2
    exact (h2.trans_lt (hθ i)).false
  have hy : u + t • g (F z) ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => add_nonneg (head_nonneg i) (mul_nonneg ht.1 (hw.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw.2, u, sum_head ht.2, mul_one, sub_add_cancel]
  obtain ⟨h1, h2, -⟩ := hface _ (hF hz) _ hy fun i hi => by simp [hsupp i hi, hi]
  have h3 : push g L θ F (x, t) = L (u + t • g (F z)) := by
    rw [hpush, map_add, map_smul, (hgL _ (hF hz)).2]
  refine ⟨h3 ▸ h1, fun G hG => ?_⟩
  -- the head of the new point is the same
  have h4 : head θ (g (push g L θ F (x, t))) t = u := by
    obtain ⟨i, hi⟩ : ∃ i, i ∈ leaders (fun i z => g z i) θ (F z) :=
      Finite.exists_max fun i => g (F z) i + θ i
    refine head_eq ht.2 (d := -(t * (g (F z) i + θ i))) (fun j => ?_) (sum_head ht.2)
    rw [h3, h2]
    by_cases hj : 0 < u j
    · have hj' : j ∈ leaders (fun i z => g z i) θ (F z) := hFl z hz ▸ hlead ht0 j hj
      have h5 : g (F z) j + θ j = g (F z) i + θ i := (hi j).antisymm (hj' i)
      rw [← h5, max_eq_left] <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · ring
      · linarith
    · have hj0 : u j = 0 := le_antisymm (not_lt.1 hj) (head_nonneg j)
      rw [hj0, max_eq_right]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj0]
      nlinarith [hi j]
  have h5 : t⁻¹ • (push g L θ F (x, t) - L u) = F z := by
    rw [hpush, add_sub_cancel_left, inv_smul_smul₀ ht0]
  rw [push]
  simp only
  rw [h4, h5, hG z hz, ← (hgL x hx).2, hxz, map_add, map_smul, (hgL z hz).2]

omit hθ in
theorem isPLOn_push (hg : IsPLOn g P) (hP : IsCompact P) (hF : IsPLOn F P)
    (hθ : ∀ i, ∑ j, (θ i - θ j) < 1) :
    IsPLOn (push g L θ F) (P ×ˢ Icc 0 1) := by
  have h1 : IsPLOn (Prod.fst : E × ℝ → E) (P ×ˢ Icc 0 1) :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _
  have h2 : IsPLOn (Prod.snd : E × ℝ → ℝ) (P ×ˢ Icc 0 1) :=
    isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _
  have h3 : IsPLOn (fun q : E × ℝ => L (head θ (g q.1) q.2)) (P ×ˢ Icc 0 1) :=
    (isPLOn_affine L.toAffineMap univ).comp ((isPLOn_head θ univ).comp
      ((hg.comp h1 fun q hq => hq.1).prodMk h2) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  refine h3.add ((hF.cone hP).comp ((h1.sub h3).prodMk h2) fun q hq => ⟨hq.2.1, ?_⟩)
  obtain ⟨z, hz, -, hxz, -⟩ := exists_rest hgL hface hθ hq.1 hq.2
  refine ⟨z, hz, ?_⟩
  have := congrArg L hxz
  rw [map_add, map_smul, (hgL z hz).2, (hgL _ hq.1).2] at this
  exact sub_eq_iff_eq_add'.2 this

end Push

/-- A piecewise-linear map on a compact set is a selection among finitely many affine maps. -/
theorem isPLOn_of_isPL {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Set V} {Q : Set W} {f : P → Q} (hf : IsPL f)
    (hP : IsCompact P) {f' : V → W} (h : ∀ x : P, f' x = f x) : IsPLOn f' P := by
  obtain ⟨A, hA⟩ := hf.exists_finset hP
  exact ⟨continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hf.continuous).congr fun x => (h x).symm), A, fun x hx =>
      (hA ⟨x, hx⟩).imp fun a ha => ⟨ha.1, (h ⟨x, hx⟩).trans ha.2⟩⟩

/-- **Alexander's trick for dual cells.**  A compact manifold has finitely many piecewise-linear
functions, the barycentric coordinates of a triangulation, with the following property.  A
homeomorphism that fixes the boundary, and that does not change at any point which of the functions
are largest after a small shift, is isotopic to the identity. -/
theorem exists_forall_isIsotopicToId {k : ℕ} (X : Manifold (k + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (g : ι → X → ℝ), (∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (g i)) ∧ ∃ ε > 0, ∀ θ : ι → ℝ, ‖θ‖ < ε →
      ∀ e : X.Homeo X, (∀ b, e (X.incl b) = X.incl b) →
        (∀ p, leaders g θ (e p) = leaders g θ p) → IsIsotopicToId e := by
  obtain ⟨n, g, L, hg, hgL, hface⟩ := exists_coordinates
    (isCompactPolyhedron_of_isLocallyCube X.isCompact X.isLocallyCube)
    (isCompactPolyhedron_of_isLocallyCube X.boundary.isCompact X.boundary.isLocallyCube)
    X.boundary_subset
  refine ⟨Fin n, inferInstance, fun i x => g x i, fun i => ?_, (2 * n + 2 : ℝ)⁻¹, by positivity,
    fun θ hθ e heb hel => ?_⟩
  · exact (isPL_iff_isPLOn (Q := univ) (f := fun x : X => ⟨g x i, trivial⟩)
      (f' := fun x => g x i) fun _ => rfl).2 fun x hx =>
        ⟨_, self_mem_nhdsWithin, (isPLOn_apply i univ).comp hg (mapsTo_univ _ _)⟩
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · obtain rfl : e = .refl _ := PLHomeo.ext fun x => (h.false x).elim
    exact isIsotopicToId_refl X
  have hn : NeZero n := ⟨fun h => by
    subst h
    simpa using (hgL x₀ x₀.2).1.2⟩
  have hθ' (i : Fin n) : ∑ j, (θ i - θ j) < 1 := by
    have h1 : ∑ j, (θ i - θ j) ≤ ∑ _j : Fin n, 2 * ‖θ‖ := Finset.sum_le_sum fun j _ => by
      have h1 := (abs_le.1 (norm_le_pi_norm θ i)).2
      have h2 := (abs_le.1 (norm_le_pi_norm θ j)).1
      linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [← one_div, lt_div_iff₀ (by positivity)] at hθ
    nlinarith [norm_nonneg θ]
  obtain ⟨F, hF⟩ := exists_extension e
  obtain ⟨G, hG⟩ := exists_extension e.symm
  have hFP : MapsTo F X.carrier X.carrier := fun x hx => hF ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2
  have hGP : MapsTo G X.carrier X.carrier := fun x hx => hG ⟨x, hx⟩ ▸ (e.symm ⟨x, hx⟩).2
  have hGF : ∀ z ∈ X.carrier, G (F z) = z := fun z hz => by
    rw [hF ⟨z, hz⟩, hG, e.symm_apply_apply]
  have hFG : ∀ z ∈ X.carrier, F (G z) = z := fun z hz => by
    rw [hG ⟨z, hz⟩, hF, e.apply_symm_apply]
  have hFl : ∀ x ∈ X.carrier,
      leaders (fun i z => g z i) θ (F x) = leaders (fun i z => g z i) θ x := fun x hx => by
    rw [hF ⟨x, hx⟩]
    exact hel ⟨x, hx⟩
  have hGl : ∀ x ∈ X.carrier,
      leaders (fun i z => g z i) θ (G x) = leaders (fun i z => g z i) θ x := fun x hx => by
    rw [← hFl _ (hGP hx), hFG x hx]
  have hFs := fun (x : X) (t : Icc (0 : ℝ) 1) => push_spec hgL hface hθ' hFP hFl x.2 t.2
  have hGs := fun (x : X) (t : Icc (0 : ℝ) 1) => push_spec hgL hface hθ' hGP hGl x.2 t.2
  have hFpl := isPLOn_push hgL hface hg X.isCompact (isPLOn_of_isPL e.isPL X.isCompact hF) hθ'
  have hGpl := isPLOn_push hgL hface hg X.isCompact (isPLOn_of_isPL e.symm.isPL X.isCompact hG) hθ'
  have hFm : IsPL fun p : (X.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (⟨_, (hFs ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).1⟩ : X.carrier) :=
    (isPL_iff_isPLOn (f' := push g L θ F) fun _ => rfl).2 fun _ _ =>
      ⟨_, self_mem_nhdsWithin, hFpl⟩
  have hGm : IsPL fun p : (X.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      (⟨_, (hGs ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩).1⟩ : X.carrier) :=
    (isPL_iff_isPLOn (f' := push g L θ G) fun _ => rfl).2 fun _ _ =>
      ⟨_, self_mem_nhdsWithin, hGpl⟩
  have hs (t : Icc (0 : ℝ) 1) : IsPL fun x : X =>
      (⟨(x.1, t.1), x.2, t.2⟩ : (X.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)) :=
    isPL_of_affine (by fun_prop) ((AffineMap.id ℝ _).prod (AffineMap.const ℝ _ t.1)) fun _ => rfl
  refine ⟨fun t => ⟨⟨⟨fun x => ⟨_, (hFs x t).1⟩, fun x => ⟨_, (hGs x t).1⟩,
    fun x => Subtype.ext ((hFs x t).2 G hGF), fun x => Subtype.ext ((hGs x t).2 F hFG)⟩,
    (hFm.comp (hs t)).continuous, (hGm.comp (hs t)).continuous⟩, hFm.comp (hs t),
    hGm.comp (hs t)⟩, hFm, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · exact Subtype.ext (push_zero hgL hface hθ' F x.2)
  · exact Subtype.ext ((push_one hgL hface hθ' F x.2).trans (hF x))
  · obtain ⟨b, rfl⟩ := hx
    refine Subtype.ext (push_of_mem hgL hface hθ' (fun z hz hzB => ?_) (X.incl b).2 b.2 t.2)
    exact (hF ⟨z, hz⟩).trans (congrArg Subtype.val (heb ⟨z, hzB⟩))

end PLTopology
