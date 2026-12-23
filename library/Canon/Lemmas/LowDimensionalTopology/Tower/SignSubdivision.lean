/-
The triangulation by signs of a listed space as a list of tetrahedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelList

/-!
# Subdivisions by the signs of affine functions

Let affine functions on the weights of a list of tetrahedra contain the weights and their sum.  A
point in each of their cells in the space spans with the others a subdivision of it into listed
tetrahedra, as every tetrahedron is the closure of its interior: the labels are those of the cells,
the labels of pairwise comparable cells share a member, those of a member come from such cells,
and the cells of the labels that weight a point are faces of the cell of its image.

## Main definitions

* `LowDimensionalTopology.Tower.weightForms`: the weights and their sum less one.

## Main results

* `LowDimensionalTopology.Tower.isSignClosed_closedFace`: the faces are closed unions of cells.
* `LowDimensionalTopology.Tower.exists_signSubdivision`: the list.
-/

open Set Function AbstractSimplicialComplex NormalSurfaces NormalSurfaces.Conjugacy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The weights, and their sum less one. -/
def weightForms (n : ℕ) : Option (Fin n) → (Fin n → ℝ) →ᵃ[ℝ] ℝ
  | none => (∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).toAffineMap -
      AffineMap.const ℝ (Fin n → ℝ) 1
  | some i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap

variable {d : ℕ × List (List ℕ)} {ι : Type*} {φ : ι → (Fin (d.1 + 1) → ℝ) →ᵃ[ℝ] ℝ}
  {k : Option (Fin (d.1 + 1)) → ι}

section Forms

variable (hk : ∀ i, φ (k i) = weightForms _ i)
include hk

/-- A weight of a face is one of the point. -/
theorem apply_ne_zero_of_isSignFace {u v : Fin (d.1 + 1) → ℝ}
    (h : IsSignFace (signsAt φ u) (signsAt φ v)) {i : Fin (d.1 + 1)} (hi : v i ≠ 0) : u i ≠ 0 := by
  intro hu
  have := h (k (some i))
  simp [signsAt, hk, weightForms, hu, hi] at this

/-- **The faces are closed unions of cells.** -/
theorem isSignClosed_closedFace (S : Finset (Fin (d.1 + 1))) :
    IsSignClosed φ (closedFace S) := by
  intro u hu v hv
  simp only [closedFace, mem_ofPred_eq] at hu ⊢
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by_contra fun h =>
    apply_ne_zero_of_isSignFace hk hv h (hu.2 i hi)⟩
  · have := hv (k (some i))
    simp only [signsAt, hk, weightForms, LinearMap.coe_toAffineMap, LinearMap.proj_apply] at this
    rcases this with e | e
    · rcases (hu.1.1 i).lt_or_eq with l | l
      · rw [sign_pos l] at e
        exact (sign_eq_one_iff.1 e).le
      · rw [← l, sign_zero] at e
        exact (sign_eq_zero_iff.1 e).ge
    · exact (sign_eq_zero_iff.1 e).ge
  · have := hv (k none)
    simpa [signsAt, hk, weightForms, hu.1.2, sub_eq_zero] using this

/-- The space is a closed union of cells. -/
theorem isSignClosed_tetrahedraSpace : IsSignClosed φ (tetrahedraSpace d) := by
  intro u hu v hv
  simp only [tetrahedraSpace, mem_iUnion] at hu ⊢
  obtain ⟨l, hl, hu⟩ := hu
  exact ⟨l, hl, isSignClosed_closedFace hk _ u hu v hv⟩

end Forms

/-- A combination of points of pairwise comparable cells has each of their cells as a face. -/
theorem isSignFace_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*} {φ : ι → E →ᵃ[ℝ] ℝ}
    {J : Finset κ} {w : κ → ℝ} {x : κ → E} (h1 : ∑ j ∈ J, w j = 1) (h0 : ∀ j ∈ J, 0 ≤ w j)
    (hcomp : ∀ j ∈ J, ∀ j' ∈ J, IsSignFace (signsAt φ (x j)) (signsAt φ (x j')) ∨
      IsSignFace (signsAt φ (x j')) (signsAt φ (x j)))
    {j₀ : κ} (hj₀ : j₀ ∈ J) (hw : w j₀ ≠ 0) :
    IsSignFace (signsAt φ (∑ j ∈ J, w j • x j)) (signsAt φ (x j₀)) := by
  intro i
  have hval : φ i (∑ j ∈ J, w j • x j) = ∑ j ∈ J, w j * φ i (x j) := by
    have h := fun y : E => congrFun (φ i).decomp y
    simp only [Pi.add_apply] at h
    have e : ∀ j, w j * φ i (x j) = (φ i).linear (w j • x j) + w j * φ i 0 := fun j => by
      rw [h (x j), map_smul, smul_eq_mul, mul_add]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
    rw [h, map_sum]
  have hpos : 0 < w j₀ := (h0 _ hj₀).lt_of_ne' hw
  have key : ∀ j ∈ J, 0 ≤ φ i (x j₀) * φ i (x j) := by
    intro j hj
    by_contra hlt
    rw [not_le, mul_neg_iff] at hlt
    rcases hlt with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hcomp j₀ hj₀ j hj with h | h <;>
      rcases h i with e | e <;>
        simp [signsAt, sign_pos, sign_neg, a, b] at e
  simp only [signsAt, hval]
  rcases lt_trichotomy (φ i (x j₀)) 0 with h | h | h
  · left
    rw [sign_neg h, sign_neg]
    refine Finset.sum_neg' (fun j hj => mul_nonpos_of_nonneg_of_nonpos (h0 j hj) ?_)
      ⟨j₀, hj₀, mul_neg_of_pos_of_neg hpos h⟩
    exact le_of_not_gt fun hp => (mul_neg_of_neg_of_pos h hp).not_ge (key j hj)
  · exact .inr (by rw [h, sign_zero])
  · left
    rw [sign_pos h, sign_pos]
    refine Finset.sum_pos' (fun j hj => mul_nonneg (h0 j hj) ?_) ⟨j₀, hj₀, mul_pos hpos h⟩
    exact le_of_not_gt fun hn => (mul_neg_of_pos_of_neg h hn).not_ge (key j hj)

/-- A tetrahedron of weights is an affine copy of a simplex of space. -/
theorem exists_tetrahedronChart {N : ℕ} (b : Fin 4 → Fin N) (hb : Injective b) :
    ∃ (M : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] Fin N → ℝ) (c : (Fin N → ℝ) → EuclideanSpace ℝ (Fin 3)),
      (∀ x, c (M x) = x) ∧ (∀ x (j : Fin 3), M x (b j.succ) = x j) ∧
      (∀ v : Fin N → ℝ, ∑ i, v i = 1 → (∀ i, i ∉ range b → v i = 0) → M (c v) = v) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), (∀ j, 0 < x j) → ∑ j, x j < 1 →
        M x ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, i ∉ range b → M x i = 0 := by
  classical
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin N → ℝ :=
    ∑ j : Fin 3, ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).smulRight
        (Pi.single (b j.succ) (1 : ℝ) - Pi.single (b 0) 1)
  set M : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] Fin N → ℝ :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (Pi.single (b 0) (1 : ℝ) : Fin N → ℝ) +
      L.toAffineMap with hM
  have hval : ∀ x i, M x i = (Pi.single (b 0) (1 : ℝ) : Fin N → ℝ) i +
      ∑ j : Fin 3, x j * ((Pi.single (b j.succ) (1 : ℝ) : Fin N → ℝ) i -
        (Pi.single (b 0) (1 : ℝ) : Fin N → ℝ) i) := fun x i => by
    simp [hM, L, Finset.sum_apply]
  have hsucc : ∀ x (j : Fin 3), M x (b j.succ) = x j := fun x j => by
    rw [hval, Finset.sum_eq_single j]
    · simp [hb.eq_iff, Fin.succ_ne_zero]
    · intro j' _ hj'
      simp [hb.eq_iff, Fin.succ_ne_zero, Ne.symm hj']
    · simp
  have hzero : ∀ x, M x (b 0) = 1 - ∑ j, x j := fun x => by
    simp [hval, hb.eq_iff, (Fin.succ_ne_zero _).symm, sub_eq_add_neg]
  have hout : ∀ x i, i ∉ range b → M x i = 0 := fun x i hi => by
    have : ∀ j, i ≠ b j := fun j e => hi ⟨j, e.symm⟩
    simp [hval, this]
  have hsum : ∀ v : Fin N → ℝ, (∀ i, i ∉ range b → v i = 0) →
      ∑ i, v i = v (b 0) + ∑ j : Fin 3, v (b j.succ) := fun v h => by
    rw [← Fin.sum_univ_succ (f := fun a => v (b a)),
      ← Finset.sum_image (f := v) fun a _ a' _ h => hb h]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      h i fun ⟨a, e⟩ => hi (e ▸ Finset.mem_image_of_mem b (Finset.mem_univ a))).symm
  refine ⟨M, fun v => WithLp.toLp 2 fun j => v (b j.succ), fun x => ?_, hsucc, fun v hv1 hv0 => ?_,
    fun x hx hx1 => ⟨⟨fun i => ?_, ?_⟩, hout x⟩⟩
  · ext j
    exact hsucc x j
  · funext i
    by_cases hi : i ∈ range b
    · obtain ⟨a, rfl⟩ := hi
      induction a using Fin.cases with
      | zero =>
        rw [hzero]
        have := hsum v hv0
        linarith
      | succ j => rw [hsucc]
    · rw [hout _ i hi, hv0 i hi]
  · by_cases hi : i ∈ range b
    · obtain ⟨a, rfl⟩ := hi
      induction a using Fin.cases with
      | zero => rw [hzero]; linarith
      | succ j => rw [hsucc]; exact (hx j).le
    · exact (hout x i hi).ge
  · rw [hsum _ (hout x), hzero]
    simp only [hsucc]
    ring

variable [Fintype ι]

open scoped Classical in
/-- **The subdivision.**  The chosen points of the cells of a listed space are the vertices of a
list of tetrahedra whose space goes linearly and one to one onto it. -/
theorem exists_signSubdivision (hd : IsTetrahedronList d) (hk : ∀ i, φ (k i) = weightForms _ i)
    {p : (ι → SignType) → Fin (d.1 + 1) → ℝ}
    (hp : ∀ σ, IsCellOf φ (tetrahedraSpace d) σ →
      p σ ∈ tetrahedraSpace d ∧ signsAt φ (p σ) = σ) :
    ∃ (e : ℕ × List (List ℕ)) (R : (Fin (e.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ)
      (lab : (ι → SignType) → Fin (e.1 + 1)),
      IsTetrahedronList e ∧
      e.1 ≤ 4 * ((2 * Fintype.card ι + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ∧
      e.2.length ≤ ((2 * Fintype.card ι + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2) ∧
      InjOn R (tetrahedraSpace e) ∧ R '' tetrahedraSpace e = tetrahedraSpace d ∧
      (∀ σ, IsCellOf φ (tetrahedraSpace d) σ → R (Pi.single (lab σ) 1) = p σ) ∧
      (∀ c : Finset (ι → SignType), c.Nonempty → (∀ σ ∈ c, IsCellOf φ (tetrahedraSpace d) σ) →
        (∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) →
        ∃ m ∈ e.2, ∀ σ ∈ c, (lab σ : ℕ) ∈ m) ∧
      (∀ m ∈ e.2, ∃ c : Finset (ι → SignType), (∀ σ ∈ c, IsCellOf φ (tetrahedraSpace d) σ) ∧
        (∀ σ ∈ c, ∀ τ ∈ c, IsSignFace σ τ ∨ IsSignFace τ σ) ∧
        ∀ i : Fin (e.1 + 1), (i : ℕ) ∈ m → ∃ σ ∈ c, lab σ = i) ∧
      ∀ u ∈ tetrahedraSpace e, ∀ i, u i ≠ 0 → ∃ σ, IsCellOf φ (tetrahedraSpace d) σ ∧ lab σ = i ∧
        IsSignFace (signsAt φ (R u)) σ := by
  set X := tetrahedraSpace d with hX
  have hXs : IsSignClosed φ X := isSignClosed_tetrahedraSpace hk
  have hb : Bornology.IsBounded X := (isCompact_stdSimplex ℝ _).isBounded.subset fun u hu => by
    obtain ⟨-, -, h, -⟩ := mem_tetrahedraSpace.1 hu
    exact h
  obtain ⟨hcard, hT, hglue, hsub⟩ := sign_triangulation_chainSimplices hXs hb hp
  set T := chainSimplices φ X p
  set B := ((2 * Fintype.card ι + 1) ^ (d.1 + 1) + 1) ^ (d.1 + 2)
  rw [Module.finrank_fin_fun] at hcard
  let H : Finset (Fin (d.1 + 1) → ℝ) → Set (Fin (d.1 + 1) → ℝ) := fun s =>
    convexHull ℝ (s : Set _)
  have hHX : ∀ s ∈ T, H s ⊆ X := fun s hs => (hsub X subset_rfl hXs).1 s hs (hT s hs).2.2.2.1
  -- a chart of each tetrahedron
  have hchart : ∀ l ∈ d.2, ∃ b : Fin 4 → Fin (d.1 + 1), Injective b ∧
      ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ l ↔ i ∈ range b := by
    intro l hl
    obtain ⟨hlen, hnd, hbd⟩ := hd l hl
    refine ⟨fun a => ⟨l[(a : ℕ)]'(by omega), Nat.lt_succ_of_le (hbd _ (List.getElem_mem _)).2⟩,
      fun a a' h => ?_, fun i => ?_⟩
    · exact Fin.ext (hnd.getElem_inj_iff.1 (congrArg Fin.val h))
    · refine ⟨fun hi => ?_, ?_⟩
      · obtain ⟨a, ha, he⟩ := List.getElem_of_mem hi
        exact ⟨⟨a, by omega⟩, Fin.ext he⟩
      · rintro ⟨a, rfl⟩
        exact List.getElem_mem _
  have hc4 : ∀ s ∈ T, s.card ≤ 4 := by
    intro s hs
    obtain ⟨-, hind, -, hsX, a, ha, hsign⟩ := hT s hs
    obtain ⟨l, hl, -, hal⟩ := mem_tetrahedraSpace.1 (hsX ha)
    obtain ⟨b, hbinj, hbl⟩ := hchart l hl
    obtain ⟨M, c, -, -, hMc, -⟩ := exists_tetrahedronChart b hbinj
    have hMs : ∀ v ∈ s, M (c v) = v := fun v hv => by
      obtain ⟨-, -, hv1, -⟩ := mem_tetrahedraSpace.1 (hsX hv)
      refine hMc v hv1.2 fun i hi => by_contra fun hne => ?_
      exact apply_ne_zero_of_isSignFace hk (hsign v (subset_convexHull ℝ _ hv)) hne
        (hal i fun h => hi ((hbl i).1 h))
    have hind' : AffineIndependent ℝ fun v : s => c v := AffineIndependent.of_comp M <| by
      rw [show (M ∘ fun v : s => c v) = Subtype.val from funext fun v => hMs v v.2]
      exact hind
    have := hind'.card_le_finrank_succ
    rw [Fintype.card_coe] at this
    exact this.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq
      finrank_euclideanSpace_fin) 1)
  -- the triangles add nothing
  set G := T.filter fun s => s.card = 4
  have hGcl : IsClosed (⋃ s ∈ G, H s) :=
    G.finite_toSet.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcov : X = ⋃ s ∈ G, H s := by
    refine subset_antisymm (fun y hy => by_contra fun hyG => ?_)
      (iUnion₂_subset fun s hs => hHX s (Finset.mem_filter.1 hs).1)
    obtain ⟨l, hl, hy1, hy0⟩ := mem_tetrahedraSpace.1 hy
    obtain ⟨b, hbinj, hbl⟩ := hchart l hl
    obtain ⟨M, c, hcM, hMj, hMc, hMmem⟩ := exists_tetrahedronChart b hbinj
    have hMy : M (c y) = y := hMc y hy1.2 fun i hi => hy0 i fun h => hi ((hbl i).1 h)
    have hMc' : Continuous M := M.continuous_of_finiteDimensional
    have hyK : ∀ j, 0 ≤ c y j ∧ ∑ j, c y j ≤ 1 := fun j => by
      have h : ∀ a, 0 ≤ M (c y) (b a) := fun a => by rw [hMy]; exact hy1.1 _
      have hj := hMj (c y) j
      exact ⟨hj ▸ h _, by
        by_contra hlt
        rw [not_le] at hlt
        have hs : ∑ i, M (c y) i = 1 := by rw [hMy]; exact hy1.2
        have hle : ∑ j : Fin 3, M (c y) (b j.succ) ≤ ∑ i, M (c y) i := by
          rw [← Finset.sum_image (f := M (c y)) fun a _ a' _ h =>
            Fin.succ_injective _ (hbinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
            rw [hMy]; exact hy1.1 i
        simp only [hMj] at hle
        linarith⟩
    let O : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} ∩ M ⁻¹' (⋃ s ∈ G, H s)ᶜ
    have hO : IsOpen O := by
      refine IsOpen.inter ?_ (hGcl.isOpen_compl.preimage hMc')
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by fun_prop) continuous_const)
    have hne : O.Nonempty := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
        AffineMap.lineMap (c y) (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)) t
      have hγ : Continuous γ := AffineMap.lineMap_continuous
      have h0 : M (γ 0) ∉ ⋃ s ∈ G, H s := by
        simpa [γ, hMy] using hyG
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
        ((hGcl.isOpen_compl.preimage (hMc'.comp hγ))) 0 h0
      set t := min (ε / 2) (1 / 2)
      have ht : 0 < t ∧ t ≤ 1 / 2 := ⟨by positivity, min_le_right _ _⟩
      refine ⟨γ t, ⟨fun j => ?_, ?_⟩, hball ?_⟩
      · simp only [γ, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [(hyK j).1]
      · simp only [γ, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have := (hyK 0).2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact (min_le_left _ _).trans_lt (by linarith)
    refine not_mapsTo_low_simplices hO hne hMc'.continuousOn (fun x _ x' _ e => ?_)
      (T.filter fun s => s.card ≤ 3) (fun s hs => (Finset.mem_filter.1 hs).2) fun x hx => ?_
    · rw [← hcM x, e, hcM x']
    · obtain ⟨h1, h0⟩ := hMmem x hx.1.1 hx.1.2
      obtain ⟨s, hs, -, hxs⟩ := (hsub X subset_rfl hXs).2 (M x) (mem_tetrahedraSpace.2
        ⟨l, hl, h1, fun i hi => h0 i fun h => hi ((hbl i).2 h)⟩)
      refine mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩, hxs⟩
      have h4 : s.card ≠ 4 := fun h => hx.2 (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, h⟩, hxs⟩)
      have := hc4 s hs
      omega
  have hTG : ∀ s ∈ T, ∃ u ∈ G, s ⊆ u := by
    intro s hs
    obtain ⟨hne, hind, -, -, -⟩ := hT s hs
    set g := ∑ v ∈ s, (1 / (s.card : ℝ)) • v
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hsum : ∑ _v ∈ s, (1 / (s.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hc.ne']
    have hg : g ∈ H s := Finset.mem_convexHull'.2
      ⟨fun _ => 1 / (s.card : ℝ), fun _ _ => one_div_nonneg.2 hc.le, hsum, rfl⟩
    obtain ⟨u, hu, hgu⟩ := mem_iUnion₂.1 (hcov.subset (hHX s hs hg))
    refine ⟨u, hu, fun v hv => by_contra fun hvu => ?_⟩
    have hmeet := hglue s hs u (Finset.mem_filter.1 hu).1 ⟨hg, hgu⟩
    rw [← Finset.coe_inter] at hmeet
    obtain ⟨w, -, hw1, hw2⟩ := Finset.mem_convexHull'.1 hmeet
    have h := weights_eq hind (w := fun _ => 1 / (s.card : ℝ))
      (w' := fun a => if a ∈ s ∩ u then w a else 0)
      (hsum.trans (by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left,
        hw1]))
      (by
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hw2]) v hv
    rw [if_neg fun h' => hvu (Finset.inter_subset_right h')] at h
    exact (one_div_pos.2 hc).ne' h
  obtain ⟨e, R, at', hem, hme, hvert, hlist, he1, he2, hinj, himg, -, -⟩ :=
    exists_tetrahedronList_numbered G (fun s hs => (Finset.mem_filter.1 hs).2)
      (fun s hs => (hT s (Finset.mem_filter.1 hs).1).2.1)
      fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1
  have hG : G.card ≤ B := (Finset.card_filter_le _ _).trans hcard
  refine ⟨e, R, fun σ => at' (p σ), hlist, he1.trans (Nat.mul_le_mul_left 4 hG), he2.le.trans hG,
    hinj, himg.trans hcov.symm, fun σ hσ => ?_, fun c hne hc hch => ?_, fun m hm => ?_,
    fun u hu i hi => ?_⟩
  · have hs : ({p σ} : Finset _) ∈ T := mem_chainSimplices.2 ⟨{σ}, by simpa using hσ,
      Finset.singleton_nonempty σ, by simp [IsSignFace.refl], by simp⟩
    obtain ⟨u, hu, hsu⟩ := hTG _ hs
    exact hvert u hu _ (hsu (Finset.mem_singleton_self _))
  · obtain ⟨u, hu, hsu⟩ := hTG (c.image p) (mem_chainSimplices.2 ⟨c, hc, hne, hch, by convert rfl⟩)
    obtain ⟨m, hm, hmi⟩ := hme u hu
    exact ⟨m, hm, fun σ hσ => (hmi _).2
      (Finset.mem_image_of_mem at' (hsu (Finset.mem_image_of_mem p hσ)))⟩
  · obtain ⟨s, hs, hmi⟩ := hem m hm
    obtain ⟨c, hc, -, hch, hcs⟩ := mem_chainSimplices.1 (Finset.mem_filter.1 hs).1
    refine ⟨c, hc, hch, fun i hi => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ((hmi i).1 hi)
    rw [← hcs] at hv
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ c, p σ = v := by simpa using hv
    exact ⟨σ, hσ, rfl⟩
  · obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 hu
    obtain ⟨s, hs, hmi⟩ := hem m hm
    obtain ⟨c, hc, -, hch, hcs⟩ := mem_chainSimplices.1 (Finset.mem_filter.1 hs).1
    set J := s.image at'
    have hJ : ∀ a ∈ J, ∃ σ ∈ c, at' (p σ) = a ∧ R (Pi.single a 1) = p σ := fun a ha => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      rw [← hcs] at hv
      obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ c, p σ = v := by simpa using hv
      exact ⟨σ, hσ, rfl, hvert s hs _ (by rw [← hcs]; exact hv)⟩
    have hz : ∀ a, a ∉ J → u a = 0 := fun a ha => hu0 a fun h => ha ((hmi a).1 h)
    have hiJ : i ∈ J := by_contra fun h => hi (hz i h)
    obtain ⟨σ, hσ, hlab, hR'⟩ := hJ i hiJ
    refine ⟨σ, hc σ hσ, hlab, ?_⟩
    have hRu : R u = ∑ a ∈ J, u a • R (Pi.single a 1) := by
      conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
      simp only [map_smul]
      exact (Finset.sum_subset (Finset.subset_univ J) fun a _ ha => by
        rw [hz a ha, zero_smul]).symm
    have hsum : ∑ a ∈ J, u a = 1 :=
      (Finset.sum_subset (Finset.subset_univ J) fun a _ ha => hz a ha).trans hu1.2
    have hcomp : ∀ a ∈ J, ∀ a' ∈ J,
        IsSignFace (signsAt φ (R (Pi.single a 1))) (signsAt φ (R (Pi.single a' 1))) ∨
          IsSignFace (signsAt φ (R (Pi.single a' 1))) (signsAt φ (R (Pi.single a 1))) := by
      intro a ha a' ha'
      obtain ⟨τ, hτ, -, hRa⟩ := hJ a ha
      obtain ⟨τ', hτ', -, hRa'⟩ := hJ a' ha'
      rw [hRa, hRa', (hp τ (hc τ hτ)).2, (hp τ' (hc τ' hτ')).2]
      exact hch τ hτ τ' hτ'
    have hface := isSignFace_sum (x := fun a => R (Pi.single a 1)) hsum (fun a _ => hu1.1 a) hcomp
      hiJ hi
    rw [← hRu, hR', (hp σ (hc σ hσ)).2] at hface
    exact hface

end LowDimensionalTopology.Tower
