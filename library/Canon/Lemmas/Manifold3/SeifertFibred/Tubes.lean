import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Lemmas.TopManifold.Boundary

/-!
# Open fibred solid tori in a Seifert fibred space without boundary

An open tube of type `(p, q)` is an open embedding of `ℂ × S¹` onto a union of fibres that carries
the orbits of the model action to the fibres. In a Seifert fibred space without boundary every
fibre is the core of such a tube inside any given neighbourhood of it, and a tube with `q = 1` can
be straightened to one of type `(0, 1)`.

* `Manifold3.SeifertFibration.IsTube`: open tubes.
* `Manifold3.SeifertFibration.exists_isTube`: their existence.
-/

open Set Topology Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- An open fibred solid torus of type `(p, q)`: an open embedding of `ℂ × S¹` under which the
fibre through the image of a point is the image of the orbit of the point. -/
structure SeifertFibration.IsTube (S : SeifertFibration M) (p : ℤ) (q : ℕ)
    (φ : ℂ × Circle → M) : Prop where
  /-- The tube is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding φ
  /-- The two invariants are coprime. -/
  isCoprime : IsCoprime p q
  /-- The winding number of the fibres along the core is not zero. -/
  ne_zero : q ≠ 0
  /-- The fibres are the images of the orbits. -/
  rel_iff : ∀ a x, S.fibres.r (φ a) x ↔ ∃ θ, x = φ (tubeAct p q θ a)

/-- The local model of a fibration, with the second invariant a natural number. -/
theorem SeifertFibration.exists_nhds_nat (S : SeifertFibration M) (x : M) :
    ∃ (N : Set M) (p : ℤ) (q : ℕ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | S.fibres.r y x} ∧ (∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N) ∧
        IsCoprime p q ∧ q ≠ 0 ∧
        ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a) := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds x
  rcases le_or_gt 0 q with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact ⟨N, p, n, e, hN, hsat, hpq, by exact_mod_cast hq,
      fun a b => (he a b).trans fibredSolidTorus_rel_iff⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h.le)
    have hq' : q = -(n : ℤ) := by omega
    subst hq'
    refine ⟨N, -p, n, e, hN, hsat, IsCoprime.neg_left (IsCoprime.neg_right_iff _ _ |>.mp hpq),
      fun h0 => hq (by simp [h0]), fun a b => (he a b).trans ?_⟩
    have key : ∀ θ, solidTorusAct p (-(n : ℤ)) θ (e a) = solidTorusAct (-p) n θ⁻¹ (e a) := by
      intro θ
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [solidTorusAct]
    rw [fibredSolidTorus_rel_iff]
    exact ⟨fun ⟨θ, hθ⟩ => ⟨θ⁻¹, hθ.trans (key θ)⟩,
      fun ⟨θ, hθ⟩ => ⟨θ⁻¹, by rw [key, inv_inv, hθ]⟩⟩

/-- An open embedding into a closed disc with values in the open disc. -/
theorem isOpenEmbedding_closedBall_of_lt {h : ℂ → closedBall (0 : ℂ) 1}
    (hh : IsOpenEmbedding fun z => (h z : ℂ)) : IsOpenEmbedding h := by
  refine .of_continuous_injective_isOpenMap (hh.continuous.subtype_mk fun z => (h z).2)
    (fun a b hab => hh.injective (congrArg Subtype.val hab)) fun V hV => ?_
  have hi : h '' V = Subtype.val ⁻¹' ((fun z => (h z : ℂ)) '' V) := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => ⟨z, hz, congrArg Subtype.val hy⟩,
      fun ⟨z, hz, hy⟩ => ⟨z, hz, Subtype.ext hy⟩⟩
  rw [hi]
  exact (hh.isOpenMap V hV).preimage continuous_subtype_val

/-- A tube of the local model gives a tube of the fibration. -/
theorem SeifertFibration.isTube_of_model (S : SeifertFibration M) {N U : Set M} {p : ℤ} {q : ℕ}
    {e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle} (hsat : ∀ a ∈ N, ∀ b, S.fibres.r a b → b ∈ N)
    (he : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct p q θ (e a))
    (hU : IsOpen U) (hUN : U ⊆ N) {p' : ℤ} {q' : ℕ} (hpq : IsCoprime p' q') (hq : q' ≠ 0)
    {ψ : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle} (hψ : IsOpenEmbedding ψ)
    (hψU : ∀ a, (e.symm (ψ a) : M) ∈ U)
    (hψrel : ∀ a b, (∃ θ, b = solidTorusAct p q θ (ψ a)) ↔ ∃ θ, b = ψ (tubeAct p' q' θ a)) :
    S.IsTube p' q' fun a => (e.symm (ψ a) : M) := by
  refine ⟨.of_continuous_injective_isOpenMap
    (continuous_subtype_val.comp (e.symm.continuous.comp hψ.continuous))
    (fun a b h => hψ.injective (e.symm.injective (Subtype.ext h))) fun V hV => ?_, hpq, hq,
    fun a x => ?_⟩
  · obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp ((hψ.isOpenMap V hV).preimage e.continuous)
    have hi : (fun a => (e.symm (ψ a) : M)) '' V = U ∩ O := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨hψU a, ?_⟩
        change e.symm (ψ a) ∈ Subtype.val ⁻¹' O
        rw [hOV]
        exact ⟨a, ha, (e.apply_symm_apply _).symm⟩
      · rintro ⟨hyU, hyO⟩
        have h : (⟨y, hUN hyU⟩ : N) ∈ e ⁻¹' (ψ '' V) := hOV ▸ hyO
        obtain ⟨a, ha, hay⟩ := h
        exact ⟨a, ha, by simp [hay]⟩
    rw [hi]
    exact hU.inter hO
  · constructor
    · intro hx
      have hxN : x ∈ N := hsat _ (e.symm (ψ a)).2 x hx
      obtain ⟨θ, hθ⟩ := (hψrel a (e ⟨x, hxN⟩)).mp (by simpa using (he _ ⟨x, hxN⟩).mp hx)
      exact ⟨θ, by simp [← hθ]⟩
    · rintro ⟨θ, rfl⟩
      refine (he _ (e.symm (ψ (tubeAct p' q' θ a)))).mpr ?_
      simpa using (hψrel a (ψ (tubeAct p' q' θ a))).mpr ⟨θ, rfl⟩

/-- In a space without boundary a neighbourhood of a fibre in a local model sends it into the
open solid torus. -/
theorem norm_fst_lt_one_of_boundary_eq_empty (hM : TopManifold.boundary 3 M = ∅) {N U : Set M}
    (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle) (hU : IsOpen U) (hUN : U ⊆ N) {x : M} (hx : x ∈ U) :
    ‖((e ⟨x, hUN hx⟩).1 : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e ⟨x, hUN hx⟩).1.2) fun h => ?_
  have hι : IsOpenEmbedding (Set.inclusion hUN) := by
    refine ⟨IsEmbedding.inclusion hUN, ?_⟩
    rw [Set.range_inclusion]
    exact hU.preimage continuous_subtype_val
  have h0 : e (inclusion hUN ⟨x, hx⟩) ∈
      TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
    rw [TopManifold.boundary_solidTorus]
    exact h
  rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hι,
    ← TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hU.isOpenEmbedding_subtypeVal,
    hM] at h0
  exact h0

/-- In a Seifert fibred space without boundary every fibre is the core of an open tube inside
any given neighbourhood of it. -/
theorem SeifertFibration.exists_isTube (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) (x : M) {W : Set M} (hW : W ∈ 𝓝ˢ {y | S.fibres.r y x}) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M), S.IsTube p q φ ∧ range φ ⊆ W ∧ φ (0, 1) = x := by
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.mp (Filter.inter_mem hN hW)
  have hUN' : U ⊆ N := hUN.trans inter_subset_left
  have hxU : x ∈ U := hcU (S.fibres.refl x)
  set a₀ := e ⟨x, hUN' hxU⟩ with ha₀
  have hlt : ‖(a₀.1 : ℂ)‖ < 1 := norm_fst_lt_one_of_boundary_eq_empty hM e hU hUN' hxU
  set G : Set (closedBall (0 : ℂ) 1 × Circle) := {b | (e.symm b : M) ∈ U}
  have hG : IsOpen G := hU.preimage (continuous_subtype_val.comp e.symm.continuous)
  have horb : ∀ η, solidTorusAct p q η a₀ ∈ G := by
    intro η
    refine hcU (S.fibres.symm ((he ⟨x, hUN' hxU⟩ (e.symm _)).mpr ⟨η, ?_⟩))
    rw [e.apply_symm_apply]
  -- a disc around the point of the fibre, all of whose orbits stay near the fibre
  obtain ⟨V, V', hV, -, hzV, huniv, hVG⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a₀.1)) (isCompact_univ (X := Circle))
    (n := (fun b : closedBall (0 : ℂ) 1 × Circle => solidTorusAct p q b.2 (b.1, a₀.2)) ⁻¹' G)
    (hG.preimage ((continuous_solidTorusAct p q).comp
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))))
    (by rintro ⟨z, η⟩ ⟨hz, -⟩; obtain rfl : z = a₀.1 := hz; exact horb η)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hV _ (hzV rfl)
  have hslice : ∀ (z : closedBall (0 : ℂ) 1) η, dist (z : ℂ) (a₀.1 : ℂ) < r₀ →
      solidTorusAct p q η (z, a₀.2) ∈ G := by
    intro z η hz
    have hz' : z ∈ V := hball (by rwa [mem_ball, Subtype.dist_eq])
    exact hVG (⟨hz', huniv (mem_univ η)⟩ : (z, η) ∈ V ×ˢ V')
  have hmem : ∀ {r : ℝ}, 0 < r → r ≤ 1 - ‖(a₀.1 : ℂ)‖ → ∀ z,
      discMap (a₀.1 : ℂ) r z ∈ closedBall (0 : ℂ) 1 := by
    intro r hr hr1 z
    have hd := discMap_mem_ball (a₀.1 : ℂ) hr z
    rw [mem_ball, dist_eq_norm] at hd
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_add_norm_sub' (discMap (a₀.1 : ℂ) r z) (a₀.1 : ℂ)]
  by_cases h0 : (a₀.1 : ℂ) = 0
  · -- the fibre is the core of the model
    obtain ⟨r, hr, hr1, hrr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 - ‖(a₀.1 : ℂ)‖ ∧ r ≤ r₀ :=
      ⟨min (1 - ‖(a₀.1 : ℂ)‖) r₀, lt_min (by linarith) hr₀, min_le_left _ _, min_le_right _ _⟩
    let h : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨_, hmem hr hr1 z⟩
    let ψ : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle := fun a => (h a.1, a.2 * a₀.2)
    have hψ : IsOpenEmbedding ψ := (isOpenEmbedding_closedBall_of_lt (h := h)
      (isOpenEmbedding_discMap _ hr)).prodMap (Homeomorph.mulRight a₀.2).isOpenEmbedding
    have hψU : ∀ a, (e.symm (ψ a) : M) ∈ U := by
      intro a
      obtain ⟨η, hη⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr hq) a.2
      let z : closedBall (0 : ℂ) 1 := ⟨((η ^ p : Circle) : ℂ)⁻¹ * (h a.1 : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
        exact mem_closedBall_zero_iff.mp (h a.1).2⟩
      have hz : dist (z : ℂ) (a₀.1 : ℂ) < r₀ := by
        have h1 : dist (h a.1 : ℂ) (a₀.1 : ℂ) < r := mem_ball.mp (discMap_mem_ball _ hr _)
        rw [h0, dist_zero_right] at h1
        rw [h0, dist_zero_right, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
        linarith
      have heq : ψ a = solidTorusAct p q η (z, a₀.2) := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact (mul_inv_cancel_left₀ (Circle.coe_ne_zero _) _).symm
        · simp [ψ, solidTorusAct_snd, hη]
      rw [heq]
      exact hslice z η hz
    have hcomm : ∀ θ a, solidTorusAct p q θ (ψ a) = ψ (tubeAct p q θ a) := by
      intro θ a
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact (discMap_mul (by rw [h0, mul_zero]) a.1).symm
      · simp [ψ, solidTorusAct_snd, tubeAct, mul_assoc]
    refine ⟨p, q, _, S.isTube_of_model hsat he hU hUN' hpq hq hψ hψU
      (fun a b => by simp only [hcomm]), ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (hUN (hψU a)).2
    · have h1 : ψ (0, 1) = a₀ := Prod.ext (Subtype.ext (discMap_zero _ _)) (one_mul _)
      simp only [h1, ha₀, Homeomorph.symm_apply_apply]
  · -- the fibre is off the core, hence regular
    obtain ⟨δ, hδ, hδinj⟩ := exists_dist_lt_zpow_eq_one (Int.natCast_ne_zero.mpr hq)
    have hn : 0 < ‖(a₀.1 : ℂ)‖ := norm_pos_iff.mpr h0
    obtain ⟨r, hr, hr1, hrr, hr2, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 - ‖(a₀.1 : ℂ)‖ ∧ r ≤ r₀ ∧
        r ≤ ‖(a₀.1 : ℂ)‖ / 2 ∧ r ≤ δ * ‖(a₀.1 : ℂ)‖ / 8 := by
      refine ⟨min (min (1 - ‖(a₀.1 : ℂ)‖) r₀) (min (‖(a₀.1 : ℂ)‖ / 2) (δ * ‖(a₀.1 : ℂ)‖ / 8)),
        lt_min (lt_min (by linarith) hr₀) (lt_min (by positivity) (by positivity)), ?_, ?_, ?_, ?_⟩
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    let h : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨_, hmem hr hr1 z⟩
    have hh : IsOpenEmbedding h :=
      isOpenEmbedding_closedBall_of_lt (isOpenEmbedding_discMap _ hr)
    have hd : ∀ z, ‖(h z : ℂ) - a₀.1‖ < r := fun z => by
      rw [← dist_eq_norm]
      exact mem_ball.mp (discMap_mem_ball _ hr _)
    let ψ : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle :=
      fun a => solidTorusAct p q a.2 (h a.1, a₀.2)
    have hinj : Function.Injective ψ := by
      rintro ⟨z, η⟩ ⟨z', η'⟩ heq
      have h₁ : ((η ^ p : Circle) : ℂ) * (h z : ℂ) = ((η' ^ p : Circle) : ℂ) * (h z' : ℂ) :=
        congrArg (fun y : closedBall (0 : ℂ) 1 × Circle => (y.1 : ℂ)) heq
      have h₂ : η ^ (q : ℤ) = η' ^ (q : ℤ) :=
        mul_right_cancel (congrArg Prod.snd heq : η ^ (q : ℤ) * a₀.2 = η' ^ (q : ℤ) * a₀.2)
      set ξ : Circle := (η' / η) ^ p with hξdef
      have h₄ : (η' / η) ^ (q : ℤ) = 1 := by rw [div_zpow, h₂, div_self']
      have h₅ : (h z : ℂ) = (ξ : ℂ) * (h z' : ℂ) := by
        rw [hξdef, div_zpow, Circle.coe_div, div_mul_eq_mul_div, ← h₁,
          mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
      have h₆ : ξ ^ (q : ℤ) = 1 := by rw [hξdef, ← zpow_mul, mul_comm, zpow_mul, h₄, one_zpow]
      have h₇ : ξ = 1 := by
        by_contra hne
        have hdist : δ ≤ ‖(ξ : ℂ) - 1‖ := by
          by_contra hlt
          refine hne (hδinj ξ ?_ h₆)
          rw [show dist ξ 1 = dist (ξ : ℂ) ((1 : Circle) : ℂ) from rfl, dist_eq_norm,
            Circle.coe_one]
          exact not_le.mp hlt
        have hz' : ‖(a₀.1 : ℂ)‖ / 2 ≤ ‖(h z' : ℂ)‖ := by
          have := norm_le_norm_add_norm_sub' (a₀.1 : ℂ) (h z' : ℂ)
          rw [norm_sub_rev] at this
          linarith [hd z']
        have hge : δ * (‖(a₀.1 : ℂ)‖ / 2) ≤ ‖(h z : ℂ) - h z'‖ := by
          rw [h₅, ← sub_one_mul, norm_mul]
          exact mul_le_mul hdist hz' (by positivity) (norm_nonneg _)
        have hle : ‖(h z : ℂ) - h z'‖ ≤ ‖(h z : ℂ) - a₀.1‖ + ‖(h z' : ℂ) - a₀.1‖ := by
          rw [norm_sub_rev (h z' : ℂ)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        linarith [hd z, hd z', mul_pos hδ hn]
      have hη : η = η' := (div_eq_one.mp (eq_one_of_zpow_eq_one hpq h₇ h₄)).symm
      rw [h₇, Circle.coe_one, one_mul] at h₅
      exact Prod.ext (hh.injective (Subtype.ext h₅)) hη
    have hψ : IsOpenEmbedding ψ := .of_continuous_injective_isOpenMap
      ((continuous_solidTorusAct p q).comp
        (continuous_snd.prodMk ((hh.continuous.comp continuous_fst).prodMk continuous_const)))
      hinj ((isOpenMap_solidTorusAct_slice p (Int.natCast_ne_zero.mpr hq) a₀.2).comp
        (hh.isOpenMap.prodMap IsOpenMap.id))
    have hψU : ∀ a, (e.symm (ψ a) : M) ∈ U := fun a =>
      hslice _ _ (lt_of_lt_of_le (by rw [dist_eq_norm]; exact hd a.1) hrr)
    have hcomm : ∀ θ a, solidTorusAct p q θ (ψ a) = ψ (tubeAct 0 1 θ a) := by
      intro θ a
      change solidTorusAct p q θ (solidTorusAct p q a.2 (h a.1, a₀.2)) = _
      rw [← solidTorusAct_mul]
      simp [ψ, tubeAct]
    refine ⟨0, 1, _, S.isTube_of_model hsat he hU hUN'
      (isCoprime_zero_left.mpr (by simp)) one_ne_zero hψ hψU
      (fun a b => by simp only [hcomm]), ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact (hUN (hψU a)).2
    · have h1 : ψ (0, 1) = a₀ := by
        have : h 0 = a₀.1 := Subtype.ext (discMap_zero _ _)
        simp [ψ, this, solidTorusAct_one]
      simp only [h1, ha₀, Homeomorph.symm_apply_apply]

/-- A tube of type `(p, 1)` untwisted to one of type `(0, 1)` with the same image. -/
theorem SeifertFibration.IsTube.exists_untwist {S : SeifertFibration M} {p : ℤ}
    {φ : ℂ × Circle → M} (h : S.IsTube p 1 φ) :
    ∃ φ' : ℂ × Circle → M, S.IsTube 0 1 φ' ∧ range φ' = range φ ∧ φ' (0, 1) = φ (0, 1) := by
  let T : ℂ × Circle ≃ₜ ℂ × Circle :=
    { toFun := fun a => (((a.2 ^ p : Circle) : ℂ) * a.1, a.2)
      invFun := fun a => (((a.2 ^ (-p) : Circle) : ℂ) * a.1, a.2)
      left_inv := fun a => Prod.ext (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Circle.coe_one, one_mul]) rfl
      right_inv := fun a => Prod.ext (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Circle.coe_one, one_mul]) rfl
      continuous_toFun := ((continuous_circleCoe.comp
        ((continuous_zpow p).comp continuous_snd)).mul continuous_fst).prodMk continuous_snd
      continuous_invFun := ((continuous_circleCoe.comp
        ((continuous_zpow (-p)).comp continuous_snd)).mul continuous_fst).prodMk continuous_snd }
  have hT : ∀ θ a, tubeAct p 1 θ (T a) = T (tubeAct 0 1 θ a) := by
    intro θ a
    refine Prod.ext ?_ rfl
    simp [T, tubeAct, mul_zpow, mul_assoc]
  refine ⟨φ ∘ T, ⟨h.isOpenEmbedding.comp T.isOpenEmbedding, isCoprime_zero_left.mpr (by simp),
    one_ne_zero, fun a x => ?_⟩,
    T.surjective.range_comp φ, by simp [T]⟩
  simp only [Function.comp_apply, h.rel_iff, hT]

end Manifold3
