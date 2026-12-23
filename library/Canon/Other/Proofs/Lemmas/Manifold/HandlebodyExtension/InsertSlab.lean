import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.SphereBand
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement

/-!
# Inserting a slab

An embedded band of the surface which misses the rims of slabs cutting a body into balls lies in
the sphere of one of the balls. Straightened there to a band about the equator, it spans one more
slab, whose two sides are caps of the ball, so that all components are balls again.

## Main results

* `SlabsInBody.cons`: one more slab;
* `SlabsInBody.exists_insert`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

open DiscInBall

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → Slab → X}
  {U F : Set X} {s : Slab → X}

omit [TopologicalSpace X] [T2Space X] in
/-- The complement of one slab more. -/
theorem slabComplement_cons :
    slabComplement (Fin.cons s e) U = slabComplement e U \ (s '' {w | |(w.2 : ℝ)| < 1}) := by
  have : ⋃ i, slabInterior (Fin.cons s e : Fin (m + 1) → Slab → X) i =
      s '' {w | |(w.2 : ℝ)| < 1} ∪ ⋃ i, slabInterior e i := by
    ext x
    simp [slabInterior, Fin.exists_fin_succ]
  simp only [slabComplement, this, union_comm (s '' _), sdiff_sdiff]

omit [TopologicalSpace X] [T2Space X] in
/-- The complement depends on the set of slabs alone. -/
theorem slabComplement_comp_eq {g g' : ℕ} {σ : Fin g → Fin m} {τ : Fin g' → Fin m}
    (h : range σ = range τ) : slabComplement (e ∘ σ) U = slabComplement (e ∘ τ) U := by
  have hr : ∀ {k : ℕ} (ρ : Fin k → Fin m),
      ⋃ i, slabInterior (e ∘ ρ) i = ⋃ j ∈ range ρ, slabInterior e j := fun ρ =>
    (biUnion_range (f := ρ) (g := slabInterior e)).symm
  rw [slabComplement, slabComplement, hr, hr, h]

/-- The caps beyond a band about the equator of a ball among the components of `C` are ball
components of what is left of `C` without the band, and the other components stay. -/
theorem nonempty_homeomorph_sdiff_equator {C : Set X} {y₀ : X} {Φ : E3 → X}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (closedBall 0 1))
    (hΦB : Φ '' closedBall 0 1 = connectedComponentIn C y₀)
    (hball : ∀ z ∈ C, Nonempty (connectedComponentIn C z ≃ₜ closedBall (0 : E3) 1)) :
    ∀ z ∈ C \ Φ '' (closedBall 0 1 ∩ {x | |height x| < 1 / 2}),
      Nonempty (connectedComponentIn (C \ Φ '' (closedBall 0 1 ∩ {x | |height x| < 1 / 2})) z ≃ₜ
        closedBall (0 : E3) 1) := by
  set T := Φ '' (closedBall 0 1 ∩ {x | |height x| < 1 / 2})
  intro z hz
  by_cases hzB : z ∈ connectedComponentIn C y₀
  · -- one of the caps
    set Z : Bool → Set E3 := fun b => closedBall 0 1 ∩ {x | 1 / 2 ≤ (faceLevel b : ℝ) * height x}
    have hlin : ∀ b, Convex ℝ (Z b) := fun b => by
      refine (convex_closedBall 0 1).inter ((convex_Ici (1 / 2 : ℝ)).is_linear_preimage
        (f := fun x => (faceLevel b : ℝ) * height x) ⟨fun x y => ?_, fun c x => ?_⟩)
      · rw [← mul_add]
        congr 1
      · rw [smul_eq_mul]
        conv_lhs => rw [← pt_flat_height x, smul_pt, height_pt]
        ring
    have hZc : ∀ b, IsCompact (Z b) := fun b =>
      (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const (by fun_prop))
    have hZsub : ∀ b, Φ '' Z b ⊆ C \ T := fun b => by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨connectedComponentIn_subset _ _ (hΦB ▸ mem_image_of_mem Φ hx.1), ?_⟩
      rintro ⟨x', hx', hxx⟩
      obtain rfl := hΦi hx'.1 hx.1 hxx
      have h1 : |height x'| < 1 / 2 := hx'.2
      have h2 := hx.2
      rw [mem_ofPred_eq] at h2
      have h3 := le_abs_self ((faceLevel b : ℝ) * height x')
      rw [abs_mul, abs_faceLevel, one_mul] at h3
      linarith
    have hcover : connectedComponentIn C y₀ ∩ (C \ T) ⊆ Φ '' Z true ∪ Φ '' Z false := by
      rintro y ⟨hyB, -, hyT⟩
      obtain ⟨x, hx, rfl⟩ := hΦB.symm ▸ hyB
      rcases le_abs.1 (not_lt.1 fun hh : |height x| < 1 / 2 => hyT ⟨x, ⟨hx, hh⟩, rfl⟩) with hh | hh
      · exact Or.inl ⟨x, ⟨hx, by simpa [faceLevel] using hh⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, by simpa [faceLevel] using hh⟩, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, z ∈ Φ '' Z b := by
      rcases hcover ⟨hzB, hz⟩ with hh | hh <;> exact ⟨_, hh⟩
    have hne : Disjoint (Φ '' Z b) (Φ '' Z (!b)) := disjoint_left.2 <| by
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
      obtain rfl := hΦi hx'.1 hx.1 hxx
      have h1 := hx.2
      have h2 := hx'.2
      cases b <;> simp [faceLevel] at h1 h2 <;> linarith
    have hcl : ∀ b, IsClosed (Φ '' Z b) := fun b =>
      ((hZc b).image_of_continuousOn (hΦc.mono inter_subset_left)).isClosed
    have hK : connectedComponentIn (C \ T) z = Φ '' Z b := by
      refine Subset.antisymm ?_ (((hlin b).isPreconnected.image Φ
        (hΦc.mono inter_subset_left)).subset_connectedComponentIn hb (hZsub b))
      have hsub : connectedComponentIn (C \ T) z ⊆ Φ '' Z b ∪ Φ '' Z (!b) := fun y hy => by
        have hyB : y ∈ connectedComponentIn C y₀ :=
          (connectedComponentIn_eq hzB).symm ▸ connectedComponentIn_mono z sdiff_subset hy
        rcases hcover ⟨hyB, connectedComponentIn_subset _ _ hy⟩ with hh | hh <;>
          cases b <;> first | exact Or.inl hh | exact Or.inr hh
      have hsplit := isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (x := z) (F := C \ T)) _ _ (hcl b) (hcl (!b)) hsub
        (by rw [hne.inter_eq, inter_empty])
      exact hsplit.resolve_right fun hh =>
        disjoint_left.1 hne hb (hh (mem_connectedComponentIn hz))
    rw [hK]
    have hint : (interior (Z b)).Nonempty := ⟨pt 0 ((3 / 4) * faceLevel b), interior_maximal (s := Z b)
        (t := ball 0 1 ∩ {x | 1 / 2 < (faceLevel b : ℝ) * height x})
        (fun x hx => ⟨ball_subset_closedBall hx.1,
          (le_of_lt hx.2 : 1 / 2 ≤ (faceLevel b : ℝ) * height x)⟩)
        (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))) ⟨by
          rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_pt_sq]
          simp only [norm_zero, mul_pow, pow_two (faceLevel b : ℝ), faceLevel_mul_self]
          norm_num, by
          simp only [mem_ofPred_eq, height_pt]
          rw [mul_left_comm, faceLevel_mul_self]
          norm_num⟩⟩
    obtain ⟨φ, -⟩ := exists_homeomorph_closedBall_of_convex (hlin b) (hZc b).isClosed hint
      (hZc b).isBounded
    have : CompactSpace (Z b) := isCompact_iff_compactSpace.1 (hZc b)
    set g : Z b → (Φ '' Z b : Set X) := fun x => ⟨Φ x, mem_image_of_mem Φ x.2⟩
    have hg : Bijective g := ⟨fun x y hxy => Subtype.ext
      (hΦi x.2.1 y.2.1 (congrArg Subtype.val hxy)), fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    exact ⟨(((hΦc.mono inter_subset_left).domRestrict).subtype_mk _ : Continuous g)
      |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) |>.symm.trans φ⟩
  · -- the other balls do not change
    have hK : connectedComponentIn (C \ T) z = connectedComponentIn C z := by
      refine Subset.antisymm (connectedComponentIn_mono z sdiff_subset) ?_
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩
      rintro ⟨x, hx, rfl⟩
      refine hzB ((connectedComponentIn_eq (hΦB ▸ mem_image_of_mem Φ hx.1 :
        Φ x ∈ connectedComponentIn C y₀)).trans
        (connectedComponentIn_eq hy).symm ▸ mem_connectedComponentIn hz.1)
    rw [hK]
    exact hball z hz.1

/-- The place in the ball of a point of a slab about the equator. -/
def equatorSlab (w : Slab) : E3 :=
  pt (√(1 - ((w.2 : ℝ) / 2) ^ 2) • (w.1 : E2)) ((w.2 : ℝ) / 2)

@[fun_prop]
theorem continuous_equatorSlab : Continuous equatorSlab := by
  unfold equatorSlab
  fun_prop

/-- The slab about the equator is in the ball. -/
theorem equatorSlab_mem_closedBall (w : Slab) : equatorSlab w ∈ closedBall (0 : E3) 1 := by
  have hp : 0 < 1 - ((w.2 : ℝ) / 2) ^ 2 := by nlinarith [w.2.2.1, w.2.2.2]
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), equatorSlab, norm_pt_sq,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hp.le]
  have hz : ‖(w.1 : E2)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 w.1.2)
  nlinarith [mul_le_mul_of_nonneg_left hz hp.le]

/-- The rim of the slab about the equator is its part in the sphere. -/
theorem norm_equatorSlab_eq_one_iff (w : Slab) : ‖equatorSlab w‖ = 1 ↔ ‖(w.1 : E2)‖ = 1 := by
  have hp : 0 < 1 - ((w.2 : ℝ) / 2) ^ 2 := by nlinarith [w.2.2.1, w.2.2.2]
  rw [equatorSlab, norm_pt_eq_one_iff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hp.le]
  refine ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have : (1 - ((w.2 : ℝ) / 2) ^ 2) * (‖(w.1 : E2)‖ ^ 2 - 1) = 0 := by linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hp.ne'))

/-- The rim of the slab about the equator is in the band. -/
theorem equatorSlab_eq_band {w : Slab} (hw : ‖(w.1 : E2)‖ = 1) :
    equatorSlab w = band w.1 ((w.2 : ℝ) / 2) := by rw [equatorSlab, band, hw, mul_one]

/-- The slab about the equator is embedded. -/
theorem injective_equatorSlab : Injective equatorSlab := fun w w' hww => by
  obtain ⟨h1, h2⟩ := pt_inj.1 hww
  have ht : (w.2 : ℝ) = w'.2 := by linarith
  have hp : 0 < 1 - ((w.2 : ℝ) / 2) ^ 2 := by nlinarith [w.2.2.1, w.2.2.2]
  rw [← ht] at h1
  exact Prod.ext (Subtype.ext (smul_right_injective E2 (Real.sqrt_pos.2 hp).ne' h1))
    (Subtype.ext ht)

/-- The open slab about the equator is the part of the ball of height less than one half. -/
theorem image_equatorSlab_interior :
    equatorSlab '' {w | |(w.2 : ℝ)| < 1} = closedBall 0 1 ∩ {x | |height x| < 1 / 2} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨equatorSlab_mem_closedBall w, ?_⟩
    simp only [mem_ofPred_eq, equatorSlab, height_pt, abs_div, abs_two] at hw ⊢
    linarith
  · rintro ⟨hx, hh : |height x| < 1 / 2⟩
    have hp : 0 < 1 - height x ^ 2 := by nlinarith [abs_lt.1 hh]
    have hz : (√(1 - height x ^ 2))⁻¹ • flat x ∈ closedBall (0 : E2) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.2 hp), inv_mul_le_iff₀ (Real.sqrt_pos.2 hp), mul_one]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [norm_sq_eq x, mem_closedBall_zero_iff.1 hx, norm_nonneg x]
    refine ⟨(⟨_, hz⟩, ⟨2 * height x, ?_, ?_⟩), ?_, ?_⟩
    · linarith [(abs_lt.1 hh).1]
    · linarith [(abs_lt.1 hh).2]
    · simp only [mem_ofPred_eq, abs_mul, abs_two]
      linarith
    · simp only [equatorSlab, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul, pt_flat_height]

omit [TopologicalSpace X] [T2Space X] in
/-- The middle rim of a slab along half a band is the middle circle of the band. -/
theorem image_middleRim_eq {f : Slab → X} {a : E2 × ℝ → X}
    (hf : ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → f w = a ((w.1 : E2), (w.2 : ℝ) / 2)) :
    f '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = (fun u => a (u, 0)) '' sphere (0 : E2) 1 := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    exact ⟨w.1, mem_sphere_zero_iff_norm.2 hw, by rw [hf w hw, hw0, zero_div]⟩
  · rintro ⟨u, hu, rfl⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨(⟨u, sphere_subset_closedBall hu⟩, ⟨0, h0⟩),
      ⟨mem_sphere_zero_iff_norm.1 hu, rfl⟩, ?_⟩
    rw [hf (⟨u, sphere_subset_closedBall hu⟩, ⟨0, h0⟩) (mem_sphere_zero_iff_norm.1 hu)]
    simp only [zero_div]

namespace SlabsInBody

variable (h : SlabsInBody e U F)
include h

omit [T2Space X] in
/-- One more slab. -/
theorem cons (hs : Topology.IsEmbedding s) (hsub : range s ⊆ U)
    (hmem : ∀ w, s w ∈ F ↔ ‖(w.1 : E2)‖ = 1) (hd : ∀ l, Disjoint (range s) (range (e l))) :
    SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F where
  isManifold := h.isManifold
  isCompact := h.isCompact
  boundary_eq := h.boundary_eq
  isEmbedding := Fin.cases (by simpa using hs) fun i => by simpa using h.isEmbedding i
  range_subset := Fin.cases (by simpa using hsub) fun i => by simpa using h.range_subset i
  mem_iff := Fin.cases (by simpa using hmem) fun i => by simpa using h.mem_iff i
  disjoint := fun i j hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa [onFun] using hd j
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [onFun] using (hd i).symm
      | succ j =>
        simpa [onFun] using h.disjoint fun h' => hij (congrArg Fin.succ h')

/-- The ball of the complement which has an embedded band of the surface in its sphere, with the
band about its equator. -/
theorem exists_straightened_ball {y₀ : X}
    (ψ : connectedComponentIn (slabComplement e U) y₀ ≃ₜ closedBall (0 : E3) 1)
    {a : E2 × ℝ → X} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) F)
    (haB : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1)
      (connectedComponentIn (slabComplement e U) y₀)) :
    ∃ Φ : E3 → X, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' closedBall 0 1 = connectedComponentIn (slabComplement e U) y₀ ∧
      (∀ x ∈ closedBall (0 : E3) 1,
        ‖x‖ = 1 ↔ Φ x ∈ F ∨ ∃ p, Φ x ∈ range (slabFace e p)) ∧
      ∀ u : E2, ‖u‖ = 1 → ∀ τ : ℝ, |τ| ≤ 1 / 2 → Φ (band u τ) = a (u, τ) := by
  classical
  set dom := sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1
  set B := connectedComponentIn (slabComplement e U) y₀
  have hn := h.norm_apply_eq_one_iff ψ
  set aS : E2 × ℝ → E3 := fun q => if hq : a q ∈ B then ψ ⟨a q, hq⟩ else 0
  have haS : ∀ q (hq : q ∈ dom), aS q = ψ ⟨a q, haB hq⟩ := fun q hq => dif_pos (haB hq)
  obtain ⟨eh, hen, heb⟩ := exists_band_straightening (a := aS) (by
      rw [continuousOn_iff_continuous_domRestrict,
        show dom.domRestrict aS = fun q : dom => (ψ ⟨a q, haB q.2⟩ : E3) from
          funext fun q => haS q q.2]
      exact continuous_subtype_val.comp (ψ.continuous.comp (ha.domRestrict.subtype_mk _)))
    (fun q hq q' hq' hqq => by
      rw [haS q hq, haS q' hq'] at hqq
      exact hai hq hq' (congrArg Subtype.val (ψ.injective (Subtype.ext hqq))))
    fun q hq => by
      rw [haS q hq]
      exact (hn ⟨a q, haB hq⟩).2 (Or.inl (haF hq))
  set Φ : E3 → X := fun x =>
    if hx : eh x ∈ closedBall (0 : E3) 1 then ψ.symm ⟨eh x, hx⟩ else y₀
  have hmem : ∀ x ∈ closedBall (0 : E3) 1, eh x ∈ closedBall (0 : E3) 1 := fun x hx => by
    rwa [mem_closedBall_zero_iff, hen, ← mem_closedBall_zero_iff]
  have hΦ : ∀ x (hx : x ∈ closedBall (0 : E3) 1), Φ x = ψ.symm ⟨eh x, hmem x hx⟩ := fun x hx =>
    dif_pos (hmem x hx)
  refine ⟨Φ, ?_, fun x hx x' hx' hxx => ?_, ?_, fun x hx => ?_, fun u hu τ hτ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, show (closedBall (0 : E3) 1).domRestrict Φ =
      fun x : closedBall (0 : E3) 1 => (ψ.symm ⟨eh x, hmem x x.2⟩ : X) from funext fun x => hΦ x x.2]
    exact continuous_subtype_val.comp
      (ψ.symm.continuous.comp ((eh.continuous.comp continuous_subtype_val).subtype_mk _))
  · rw [hΦ x hx, hΦ x' hx'] at hxx
    exact eh.injective (congrArg Subtype.val (ψ.symm.injective (Subtype.ext hxx)))
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hΦ x hx]
      exact (ψ.symm _).2
    · have hm : eh.symm (ψ ⟨y, hy⟩) ∈ closedBall (0 : E3) 1 := by
        rw [mem_closedBall_zero_iff, ← hen, eh.apply_symm_apply, ← mem_closedBall_zero_iff]
        exact (ψ _).2
      refine ⟨_, hm, ?_⟩
      rw [hΦ _ hm]
      simp only [eh.apply_symm_apply, Subtype.coe_eta, ψ.symm_apply_apply]
  · have h' := hn (ψ.symm ⟨eh x, hmem x hx⟩)
    rw [ψ.apply_symm_apply, hen, ← hΦ x hx] at h'
    exact h'
  · have hd : (u, τ) ∈ dom := ⟨mem_sphere_zero_iff_norm.2 hu,
      abs_le.1 (hτ.trans (by norm_num))⟩
    have hb : band u τ ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_band (hτ.trans (by norm_num)), hu]
    simp only [hΦ _ hb, heb u hu τ hτ, haS _ hd, Subtype.coe_eta, ψ.symm_apply_apply]

/-- An embedded band of the surface off the rims of slabs which cut the body into balls spans a
slab which can be added to them. -/
theorem exists_insert
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    {a : E2 × ℝ → X} (ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : InjOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1))
    (haF : MapsTo a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) F)
    (hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ l (w : Slab), ‖(w.1 : E2)‖ = 1 →
      a q ≠ e l w) :
    ∃ s : Slab → X, SlabsInBody (Fin.cons s e : Fin (m + 1) → Slab → X) U F ∧
      (∀ w : Slab, ‖(w.1 : E2)‖ = 1 → s w = a ((w.1 : E2), (w.2 : ℝ) / 2)) ∧
      ∀ z ∈ slabComplement (Fin.cons s e : Fin (m + 1) → Slab → X) U,
        Nonempty (connectedComponentIn (slabComplement (Fin.cons s e) U) z ≃ₜ
          closedBall (0 : E3) 1) := by
  set dom := sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1
  obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have haC : MapsTo a dom (slabComplement e U) := fun q hq => ⟨h.subset (haF hq), fun hm => by
    obtain ⟨l, w, -, hw⟩ := mem_iUnion.1 hm
    exact hoff q hq l w ((h.mem_iff l w).1 (hw ▸ haF hq)) hw.symm⟩
  have hd₀ : (u₀, (0 : ℝ)) ∈ dom := ⟨hu₀, by norm_num⟩
  obtain ⟨ψ⟩ := hball _ (haC hd₀)
  have haB : MapsTo a dom (connectedComponentIn (slabComplement e U) (a (u₀, 0))) := fun q hq =>
    ((((isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).prod
      isPreconnected_Icc).image a ha).subset_connectedComponentIn
      ⟨(u₀, 0), hd₀, rfl⟩ haC.image_subset) (mem_image_of_mem a hq)
  obtain ⟨Φ, hΦc, hΦi, hΦB, hΦn, hΦa⟩ := h.exists_straightened_ball ψ ha hai haF haB
  set s : Slab → X := fun w => Φ (equatorSlab w)
  have hb : ∀ w, equatorSlab w ∈ closedBall (0 : E3) 1 := equatorSlab_mem_closedBall
  have hsB : ∀ w, s w ∈ connectedComponentIn (slabComplement e U) (a (u₀, 0)) := fun w =>
    hΦB ▸ mem_image_of_mem Φ (hb w)
  have hsa : ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → s w = a ((w.1 : E2), (w.2 : ℝ) / 2) := fun w hw => by
    simp only [s, equatorSlab_eq_band hw]
    refine hΦa _ hw _ ?_
    rw [abs_div, abs_two]
    linarith [abs_le.2 w.2.2]
  have hdom : ∀ w : Slab, ‖(w.1 : E2)‖ = 1 → ((w.1 : E2), (w.2 : ℝ) / 2) ∈ dom := fun w hw =>
    ⟨mem_sphere_zero_iff_norm.2 hw, by constructor <;> linarith [w.2.2.1, w.2.2.2]⟩
  have hsmem : ∀ w, s w ∈ F ↔ ‖(w.1 : E2)‖ = 1 := fun w =>
    ⟨fun hF => (norm_equatorSlab_eq_one_iff w).1 ((hΦn _ (hb w)).2 (Or.inl hF)),
      fun hw => hsa w hw ▸ haF (hdom w hw)⟩
  have hse : Topology.IsEmbedding s :=
    ((hΦc.comp_continuous continuous_equatorSlab hb).isClosedEmbedding
      fun w w' hw => injective_equatorSlab (hΦi (hb w) (hb w') hw)).isEmbedding
  have hdisj : ∀ l, Disjoint (range s) (range (e l)) := fun l => disjoint_left.2 <| by
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    obtain ⟨b, hb'⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1
      (show e l w' ∈ slabComplement e U from hw' ▸ connectedComponentIn_subset _ _ (hsB w))
    have hface : slabFace e (l, b) w'.1 = s w :=
      (congrArg (e l) (Prod.ext rfl hb'.symm : (w'.1, faceLevel b) = w')).trans hw'
    have hmem' : Φ (equatorSlab w) ∈ range (slabFace e (l, b)) := ⟨w'.1, hface⟩
    have hw : ‖(w.1 : E2)‖ = 1 :=
      (norm_equatorSlab_eq_one_iff w).1 ((hΦn _ (hb w)).2 (Or.inr ⟨(l, b), hmem'⟩))
    have hF : e l w' ∈ F := by
      rw [hw']
      exact (hsmem w).2 hw
    exact hoff _ (hdom w hw) l w' ((h.mem_iff l w').1 hF) ((hsa w hw).symm.trans hw'.symm)
  refine ⟨s, h.cons hse ?_ hsmem hdisj, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact (connectedComponentIn_subset _ _ (hsB w)).1
  · exact hsa
  · rw [slabComplement_cons, show s '' {w | |(w.2 : ℝ)| < 1} =
      Φ '' (closedBall 0 1 ∩ {x | |height x| < 1 / 2}) by
        rw [← image_equatorSlab_interior, image_image]]
    exact nonempty_homeomorph_sdiff_equator hΦc hΦi hΦB hball

end SlabsInBody

end Canon
