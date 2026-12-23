/-
Embeddings of half-open cylinders on spheres have products above them.
-/
import Canon.Lemmas.Topology.EndProduct.Boundary
import Canon.Lemmas.Topology.EndProduct.Proofs.Disc

/-!
# Products above embeddings of half-open cylinders on spheres

The half-open cylinder on a sphere is the closed ball without its centre.  So an embedding of such
cylinders is an embedding of balls, which is round up to a homeomorphism, and between concentric
balls there is a product.

## Main result

* `EndProduct.exists_isProductAbove_of_sphere`: the product.
-/

open Set Function Topology Metric TopManifold
open scoped unitInterval

noncomputable section

namespace EndProduct

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The half-line is the open interval of length two, the number one being kept. -/
theorem exists_homeomorph_Ioi : ∃ ρ : Ioi (0 : ℝ) ≃ₜ Ioo (0 : ℝ) 2,
    ∀ r, ((ρ r : ℝ) < 1 ↔ (r : ℝ) < 1) ∧ ((ρ r : ℝ) ≤ 1 ↔ (r : ℝ) ≤ 1) ∧ (ρ r : ℝ) ≤ 2 * r := by
  have h1 : ∀ r : Ioi (0 : ℝ), 0 < 1 + (r : ℝ) := fun r => by linarith [r.2.out]
  have h2 : ∀ t : Ioo (0 : ℝ) 2, 0 < 2 - (t : ℝ) := fun t => sub_pos.2 t.2.2
  refine ⟨⟨⟨fun r => ⟨2 * r / (1 + r), div_pos (mul_pos two_pos r.2) (h1 r),
      (div_lt_iff₀ (h1 r)).2 (by linarith)⟩, fun t => ⟨t / (2 - t), div_pos t.2.1 (h2 t)⟩,
    fun r => Subtype.ext ?_, fun t => Subtype.ext ?_⟩, ?_, ?_⟩, fun r => ⟨?_, ?_, ?_⟩⟩
  · have := h1 r
    show 2 * (r : ℝ) / (1 + r) / (2 - 2 * r / (1 + r)) = r
    field_simp
    ring
  · have := h2 t
    show 2 * ((t : ℝ) / (2 - t)) / (1 + t / (2 - t)) = t
    field_simp
    ring
  · exact (Continuous.div (by fun_prop) (by fun_prop) fun r => (h1 r).ne').subtype_mk _
  · exact (Continuous.div (by fun_prop) (by fun_prop) fun t => (h2 t).ne').subtype_mk _
  · show 2 * (r : ℝ) / (1 + r) < 1 ↔ (r : ℝ) < 1
    rw [div_lt_one (h1 r)]
    constructor <;> intro h <;> linarith
  · show 2 * (r : ℝ) / (1 + r) ≤ 1 ↔ (r : ℝ) ≤ 1
    rw [div_le_one (h1 r)]
    constructor <;> intro h <;> linarith
  · show 2 * (r : ℝ) / (1 + r) ≤ 2 * r
    exact div_le_self (by linarith [r.2.out]) (by linarith [r.2.out])

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  {k : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1}

/-- **Above a half-open cylinder on a sphere there is a product.** -/
theorem exists_isProductAbove_of_sphere (hP : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hQ : Q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hk : IsOpenEmbedding k)
    (hj : IsEndEmbedding (k ∘ inclusion)) : ∃ Φ, IsProductAbove (k ∘ inclusion) univ Φ := by
  have : CompactSpace P := hP.symm.compactSpace
  have : T2Space P := hP.symm.t2Space
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : IsTopologicalManifold 2 (sphere (0 : E3) 1) := .of_chartedSpace_euclideanSpace
  have hk1 : ∀ q, ((k q).2 : ℝ) < 1 := fun q => (k q).2.2.2.lt_of_ne fun h => by
    have h' := (fst_mem_boundary_or_iff (hS.of_homeomorph hP.symm) (hS.of_homeomorph hQ.symm) hk
      q).1 (.inr h)
    rw [← preimage_boundary hQ, boundary_eq_empty_of_chartedSpace] at h'
    exact h'
  obtain ⟨ρ, hρ⟩ := exists_homeomorph_Ioi
  let c := homeomorphUnitSphereProd E3
  have hc : ∀ x, ((c x).2 : ℝ) = ‖(x : E3)‖ := homeomorphUnitSphereProd_apply_snd_coe E3
  -- the embedding in polar coordinates, extended over the origin
  let b : ({0}ᶜ : Set E3) → Q × Ioo (0 : ℝ) 2 := fun x => (hQ.symm (c x).1, ρ (c x).2)
  let a : P × Ioc (0 : ℝ) 1 → E3 := fun p => (p.2 : ℝ) • (hP p.1 : E3)
  have hbi : Injective b := fun x y e => by
    have h := Prod.ext_iff.1 e
    exact c.injective (Prod.ext (hQ.symm.injective h.1) (ρ.injective h.2))
  have ha : ∀ p, ‖a p‖ = p.2 := fun p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (hP p.1).2, mul_one, Real.norm_of_nonneg p.2.2.1.le]
  have ha0 : ∀ p, a p ≠ 0 := fun p => norm_ne_zero_iff.1 (by rw [ha]; exact p.2.2.1.ne')
  have hai : Injective a := fun p q e => by
    have h : (p.2 : ℝ) = q.2 := by rw [← ha, ← ha, e]
    have h' : (p.2 : ℝ) • (hP p.1 : E3) = (p.2 : ℝ) • (hP q.1 : E3) :=
      e.trans (congrArg (fun r : ℝ => r • (hP q.1 : E3)) h.symm)
    exact Prod.ext (hP.injective (Subtype.ext (smul_right_injective _ p.2.2.1.ne' h')))
      (Subtype.ext h)
  classical
  let f : E3 → E3 := fun x => if h : x = 0 then 0 else a (k (b ⟨x, h⟩))
  have hf0 : f 0 = 0 := dif_pos rfl
  have hfx : ∀ x : ({0}ᶜ : Set E3), f x = a (k (b x)) := fun x => dif_neg x.2
  have hfi : Injective f := fun x y e => by
    rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
    · rfl
    · exact absurd (e.symm.trans hf0) (by rw [hfx ⟨y, hy⟩]; exact ha0 _)
    · exact absurd (e.trans hf0) (by rw [hfx ⟨x, hx⟩]; exact ha0 _)
    · rw [hfx ⟨x, hx⟩, hfx ⟨y, hy⟩] at e
      exact congrArg Subtype.val (hbi (hk.injective (hai e)))
  have hkc := hk.continuous
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨d, hd⟩ := hj.exists_forall_apply_lt hε
      refine ⟨d / 2, half_pos d.2.1, fun {x} hx => ?_⟩
      rw [dist_zero_right] at hx
      rw [hf0, dist_zero_right]
      rcases eq_or_ne x 0 with rfl | hx0
      · rwa [hf0, norm_zero]
      · have h : (b ⟨x, hx0⟩).2 ≤ (d : ℝ) := by
          have h1 := (hρ (c ⟨x, hx0⟩).2).2.2
          rw [hc] at h1
          exact h1.trans (by linarith)
        rw [hfx ⟨x, hx0⟩, ha]
        exact hd ((b ⟨x, hx0⟩).1, ⟨(b ⟨x, hx0⟩).2, (b ⟨x, hx0⟩).2.2.1, h.trans d.2.2⟩) h
    · refine (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.continuousAt_iff
        (x := (⟨x, hx⟩ : ({0}ᶜ : Set E3)))).1 (Continuous.continuousAt ?_)
      rw [show f ∘ Subtype.val = a ∘ k ∘ b from funext hfx]
      fun_prop
  have hf : IsOpenEmbedding f := .of_continuous_injective_isOpenMap hfc hfi
    fun U hU => Brouwer.isOpen_image_of_injOn hU hfc.continuousOn hfi.injOn
  have hf1 : ∀ x, ‖f x‖ < 1 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hf0, norm_zero]
      exact one_pos
    · rw [hfx ⟨x, hx⟩, ha]
      exact hk1 _
  obtain ⟨g, δ, hδ, hδ1, hg, hgc, hgb⟩ := exists_homeomorph_image_ball_of_norm_lt hf hf1
  -- the balls about the origin are the images of the smaller cylinder
  have hfk : ∀ x (S : Set E3), a x ∈ f '' S ↔ ∃ y : ({0}ᶜ : Set E3), (y : E3) ∈ S ∧ k (b y) = x :=
    fun x S => by
      refine ⟨?_, fun ⟨y, hy, e⟩ => ⟨y, hy, (hfx y).trans (congrArg a e)⟩⟩
      rintro ⟨y, hy, e⟩
      have h : y ≠ 0 := fun h => ha0 x (by rw [← e, h, hf0])
      exact ⟨⟨y, h⟩, hy, hai ((hfx ⟨y, h⟩).symm.trans e)⟩
  have hbs : ∀ q, ∃ y, b y = q := fun q => ⟨c.symm (hQ q.1, ρ.symm q.2), by simp [b]⟩
  have hlt : ∀ x, a x ∈ g '' ball 0 δ ↔ x ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) < 1} := fun x => by
    rw [hgb, hfk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : ((b y).2 : ℝ) < 1 := ((hρ _).1).2 (by rw [hc]; exact mem_ball_zero_iff.1 hy)
      exact ⟨((b y).1, ⟨(b y).2, (b y).2.2.1, h.le⟩), h, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨y, hy⟩ := hbs (inclusion q)
      refine ⟨y, mem_ball_zero_iff.2 ?_, congrArg k hy⟩
      rw [← hc, ← (hρ _).1]
      exact (congrArg (fun q => (q.2 : ℝ)) hy).trans_lt hq
  have hle : ∀ x, a x ∈ g '' closedBall 0 δ ↔ x ∈ range (k ∘ inclusion) := fun x => by
    rw [hgc, hfk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : ((b y).2 : ℝ) ≤ 1 := ((hρ _).2.1).2 (by rw [hc]; exact mem_closedBall_zero_iff.1 hy)
      exact ⟨((b y).1, ⟨(b y).2, (b y).2.2.1, h⟩), rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨y, hy⟩ := hbs (inclusion q)
      refine ⟨y, mem_closedBall_zero_iff.2 ?_, congrArg k hy⟩
      rw [← hc, ← (hρ _).2.1]
      exact (congrArg (fun q => (q.2 : ℝ)) hy).trans_le q.2.2.2
  -- the product of the shell
  let z : P × I → E3 := fun p => (δ + (1 - δ) * p.2 : ℝ) • (hP p.1 : E3)
  have hδ0 : 0 < 1 - δ := sub_pos.2 hδ1
  have hz : ∀ p, ‖z p‖ = δ + (1 - δ) * p.2 := fun p => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (hP p.1).2, mul_one, Real.norm_of_nonneg]
    have := mul_nonneg hδ0.le p.2.2.1
    linarith
  have hzδ : ∀ p, g (z p) ∉ g '' ball 0 δ := fun p h => by
    have h' := mem_ball_zero_iff.1 ((g.injective.mem_set_image).1 h)
    rw [hz] at h'
    linarith [mul_nonneg hδ0.le p.2.2.1]
  have hg1 : ∀ y, 1 ≤ ‖g y‖ → g y = y := fun y hy => g.injective (hg _ hy)
  have hgz : ∀ p, 0 < ‖g (z p)‖ ∧ ‖g (z p)‖ ≤ 1 := fun p => by
    refine ⟨norm_pos_iff.2 fun h => hzδ p ?_, not_lt.1 fun h => ?_⟩
    · rw [h, hgb]
      exact ⟨0, mem_ball_self one_pos, hf0⟩
    · rw [hg1 _ h.le, hz] at h
      linarith [mul_le_of_le_one_right hδ0.le p.2.2.2]
  have hcy : ∀ y : ({0}ᶜ : Set E3), ‖(y : E3)‖ • ((c y).1 : E3) = y := fun y => by
    have h := congrArg Subtype.val (c.symm_apply_apply y)
    rwa [homeomorphUnitSphereProd_symm_apply_coe, hc] at h
  let G : P × I → P × Ioc (0 : ℝ) 1 := fun p =>
    (hP.symm (c ⟨g (z p), norm_pos_iff.1 (hgz p).1⟩).1, ⟨_, hgz p⟩)
  have haG : ∀ p, a (G p) = g (z p) := fun p => by
    have h := hcy ⟨g (z p), norm_pos_iff.1 (hgz p).1⟩
    simpa [a, G] using h
  refine hj.exists_isProductAbove (G := G) (by fun_prop) (fun p q e => ?_) ?_ (fun p => ?_)
    fun p => ?_
  · have h1 : z p = z q := g.injective (by rw [← haG, ← haG, e])
    have h2 : δ + (1 - δ) * (p.2 : ℝ) = δ + (1 - δ) * q.2 := by rw [← hz, ← hz, h1]
    have h3 : p.2 = q.2 := Subtype.ext (mul_left_cancel₀ hδ0.ne' (add_left_cancel h2))
    have h4 : (δ + (1 - δ) * p.2 : ℝ) • (hP p.1 : E3) = (δ + (1 - δ) * p.2 : ℝ) • (hP q.1 : E3) :=
      h1.trans (by rw [h2])
    have h5 : (δ + (1 - δ) * p.2 : ℝ) ≠ 0 := by
      have := mul_nonneg hδ0.le p.2.2.1
      positivity
    exact Prod.ext (hP.injective (Subtype.ext (smul_right_injective _ h5 h4))) h3
  · ext x
    rw [mem_compl_iff, ← hlt]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, rfl⟩
      rw [haG]
      exact hzδ p
    · obtain ⟨y, hy⟩ := g.surjective (a x)
      have hy1 : ‖y‖ ≤ 1 := not_lt.1 fun h => by
        have h' := hg _ h.le
        rw [← h', hy, ha] at h
        exact h.not_ge x.2.2.2
      have hyδ : δ ≤ ‖y‖ := not_lt.1 fun h => hx ⟨y, mem_ball_zero_iff.2 h, hy⟩
      have hy0 : y ≠ 0 := norm_pos_iff.1 (hδ.trans_le hyδ)
      refine ⟨(hP.symm (c ⟨y, hy0⟩).1, ⟨(‖y‖ - δ) / (1 - δ), div_nonneg (sub_nonneg.2 hyδ) hδ0.le,
        (div_le_one hδ0).2 (by linarith)⟩), hai ?_⟩
      rw [haG, ← hy]
      refine congrArg g (Eq.trans ?_ (hcy ⟨y, hy0⟩))
      simp only [z, Homeomorph.apply_symm_apply, mul_div_cancel₀ _ hδ0.ne', add_sub_cancel]
  · show ‖g (z p)‖ = 1 ↔ p.2 = 1
    constructor
    · intro h
      rw [hg1 _ h.ge, hz] at h
      exact Subtype.ext (mul_left_cancel₀ hδ0.ne' (by simp; linarith))
    · intro h
      have h1 : ‖z p‖ = 1 := by rw [hz, h]; simp
      rw [hg _ h1.ge, h1]
  · have hr : G p ∈ rest (k ∘ inclusion) := fun h => hzδ p (haG p ▸ (hlt _).2 h)
    have h : G p ∈ (k ∘ inclusion) '' {q | (q.2 : ℝ) = 1} ↔ G p ∈ range (k ∘ inclusion) := by
      refine ⟨fun h => image_subset_range _ _ h, fun h => ?_⟩
      obtain ⟨y, hy⟩ := exists_apply_one_eq hr h
      exact ⟨_, rfl, hy⟩
    rw [h, ← hle, haG, g.injective.mem_set_image, mem_closedBall_zero_iff, hz,
      add_le_iff_nonpos_right]
    refine ⟨fun h => Subtype.ext (p.2.2.1.antisymm' (not_lt.1 fun h' => ?_)), fun h => by simp [h]⟩
    exact (mul_pos hδ0 h').not_ge h

end EndProduct

end
