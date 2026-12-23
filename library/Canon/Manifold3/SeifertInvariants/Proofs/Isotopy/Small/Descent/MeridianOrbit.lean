/-
The loop of a disc that crosses a dividing disc twice, in the group of a side.
-/
import Canon.Bridge.Proofs.Surface.CrossedCurve
import Canon.Bridge.Proofs.Surface.SeparatingHandles
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Steps
import Mathlib.Topology.Subpath

/-!
# A meridian in the orbit

Let the group of a level of genus two map onto a free group of rank two, killing the circle of an
essential disc that separates the level.  The two handles then have cyclic images, so they give a
basis, and a circle of the level that meets the disc twice goes to a conjugate of a product of a
power of each basis element. If the disc does not separate the level and the circle does, it
goes to a conjugate of the commutator of a power of one basis element and the other.

## Main results

* `Manifold3.SeifertIsotopy.exists_orbit_word`
* `Manifold3.SeifertIsotopy.exists_commutator_word`
-/

open Set Function Topology FundamentalGroup
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Two sets that generate a free group of rank two, the members of each commuting, lie in the
powers of the two members of a basis. -/
theorem exists_basis_of_commuting {G : Type*} [Group G] (ψ : G ≃* FreeGroup (Fin 2)) {P Q : Set G}
    (hP : ∀ a ∈ P, ∀ b ∈ P, Commute a b) (hQ : ∀ a ∈ Q, ∀ b ∈ Q, Commute a b)
    (hgen : Subgroup.closure (P ∪ Q) = ⊤) :
    ∃ e : FreeGroup (Fin 2) ≃* G, P ⊆ (Subgroup.zpowers (e (.of 0)) : Set G) ∧
      Q ⊆ (Subgroup.zpowers (e (.of 1)) : Set G) := by
  have : IsFreeGroup G := IsFreeGroup.ofMulEquiv ψ.symm
  have hcyc : ∀ R : Set G, (∀ a ∈ R, ∀ b ∈ R, Commute a b) →
      ∃ z : G, R ⊆ (Subgroup.zpowers z : Set G) := by
    intro R hR
    obtain ⟨z, -, hz⟩ := IsFreeGroup.exists_le_zpowers_of_isMulCommutative (Subgroup.closure R)
      fun a ha b hb => by
        have : IsMulCommutative (Subgroup.closure R) :=
          Subgroup.isMulCommutative_closure fun a ha b hb => hR a ha b hb
        exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : Subgroup.closure R) ⟨b, hb⟩)
    exact ⟨z, Subgroup.subset_closure.trans hz⟩
  obtain ⟨x, hx⟩ := hcyc P hP
  obtain ⟨y, hy⟩ := hcyc Q hQ
  let f : FreeGroup (Fin 2) →* G := FreeGroup.lift ![x, y]
  have hf : Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro g (hg | hg)
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hx hg)
      exact ⟨.of 0 ^ k, by simp [f]⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hy hg)
      exact ⟨.of 1 ^ k, by simp [f]⟩
  have hinj : Injective f := Injective.of_comp (f := ψ)
    (FreeGroup.injective_of_surjective_endomorphism (f := ψ.toMonoidHom.comp f)
      (ψ.surjective.comp hf))
  have h0 : f (.of 0) = x := by simp [f]
  have h1 : f (.of 1) = y := by simp [f]
  refine ⟨MulEquiv.ofBijective f ⟨hinj, hf⟩, ?_, ?_⟩
  · show P ⊆ (Subgroup.zpowers (f (.of 0)) : Set G)
    rwa [h0]
  · show Q ⊆ (Subgroup.zpowers (f (.of 1)) : Set G)
    rwa [h1]

/-- A path in a surface that meets a curve only at its ends lies in one of the two sides. -/
theorem forall_mem_or_of_meets_ends {S : Type*} [TopologicalSpace S] {A B C : Set S}
    (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = univ) (hAB : A ∩ B = C) {x y : S}
    (hx : x ∈ C) (hy : y ∈ C) (p : Path x y) (hp : ∀ t ∈ Ioo (0 : I) 1, p t ∉ C) :
    (∀ t, p t ∈ A) ∨ ∀ t, p t ∈ B := by
  have hconn : IsPreconnected (p '' Ioo (0 : I) 1) :=
    isPreconnected_Ioo.image p p.continuous.continuousOn
  have hend : ∀ t : I, t ∈ Ioo (0 : I) 1 ∨ p t ∈ A ∩ B := fun t => by
    rcases (show (0 : I) ≤ t from t.2.1).eq_or_lt with h | h
    · exact Or.inr (by rw [← h, p.source, hAB]; exact hx)
    rcases (show t ≤ (1 : I) from t.2.2).eq_or_lt with h' | h'
    · exact Or.inr (by rw [h', p.target, hAB]; exact hy)
    exact Or.inl ⟨h, h'⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn A B hA hB (hcov ▸ subset_univ _)
    ?_).imp (fun h t => ?_) fun h t => ?_
  · rw [hAB, Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, ht, rfl⟩, hC⟩
    exact hp t ht hC
  · exact (hend t).elim (fun ht => h (mem_image_of_mem p ht)) (·.1)
  · exact (hend t).elim (fun ht => h (mem_image_of_mem p ht)) (·.2)

variable {M : Type} [TopologicalSpace M]

/-- The word of a circle of the level that crosses the circle of the disc twice. -/
theorem exists_orbit_word_circle {L A' E' : Set M} (hL : Surface.IsOfType L 2 0 0)
    (hE' : IsSideDisc L A' E') (hsep : ¬ IsPreconnected (L \ E')) (g : C(Circle, L))
    (hg : Injective g) (h2 : (range (Subtype.val ∘ g) ∩ E').ncard = 2)
    (ρ : FundamentalGroup L (g 1) →* FreeGroup (Fin 2)) (hρ : Surjective ρ)
    (hkill : KillsCurve ρ (E' ∩ L)) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (m n : ℤ),
      IsConj (ρ (circleClass g)) (φ (.of 0 ^ m * .of 1 ^ n)) := by
  set C : Set L := Subtype.val ⁻¹' E'
  have hC : Surface.IsSimpleClosedCurve C := hE'.1.1.isSimpleClosedCurve_preimage
  have hCsep : ¬ IsPreconnected Cᶜ := fun h => hsep (by
    have := h.image _ continuous_subtype_val.continuousOn
    rwa [← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm,
      ← sdiff_eq] at this)
  obtain ⟨A, B, hA, hB, hcov, hAB, -, -, hsides⟩ := hL.exists_handles hC hCsep hE'.1.2
  -- the two crossings, the first at `1`
  obtain ⟨u, v, huv, hpair⟩ := Set.ncard_eq_two.1 h2
  have hu : u ∈ range (Subtype.val ∘ g) ∩ E' := hpair ▸ mem_insert u _
  have hv : v ∈ range (Subtype.val ∘ g) ∩ E' := hpair ▸ mem_insert_of_mem u rfl
  obtain ⟨z₀, hz₀⟩ := hu.1
  obtain ⟨z₁, hz₁⟩ := hv.1
  let g' : C(Circle, L) := g.comp ⟨fun z => z₀ * z, by fun_prop⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z₀
  have hhom : g'.Homotopic g :=
    ⟨⟨⟨fun p => g (Circle.exp ((1 - (p.1 : ℝ)) * θ) * p.2), by fun_prop⟩,
      fun z => by simp [g', hθ], fun z => by simp⟩⟩
  obtain ⟨q, hq⟩ := (representsLoop_circleClass g').of_homotopic hhom
  let Q := fundamentalGroupMulEquivOfPath q
  set ρ' : FundamentalGroup L (g' 1) →* FreeGroup (Fin 2) := ρ.comp Q.toMonoidHom
  suffices h : ∃ (φ : MulAut (FreeGroup (Fin 2))) (m n : ℤ),
      IsConj (ρ' (circleClass g')) (φ (.of 0 ^ m * .of 1 ^ n)) by
    obtain ⟨φ, m, n, hmn⟩ := h
    refine ⟨φ, m, n, ?_⟩
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, show Q (circleClass g') = circleClass g
      from hq] at hmn
  have hkill' : ∀ w ∈ Surface.loopClasses C (g' 1), ρ' w = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hkill _ q.symm r fun t => ⟨hr t, (r t).2⟩]
    refine congrArg ρ ?_
    simp [Q, fundamentalGroupMulEquivOfPath_apply, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨τ, hτ⟩ := exists_unitInterval_exp_eq (z₀⁻¹ * z₁)
  set P : Path (g' 1) (g' 1) := circleLoop g'
  have hPC : ∀ t : I, P t ∈ C ↔
      Circle.exp (2 * π * t) = 1 ∨ Circle.exp (2 * π * t) = z₀⁻¹ * z₁ := by
    intro t
    show (g (z₀ * _) : M) ∈ E' ↔ _
    constructor
    · intro h
      have := hpair.subset ⟨mem_range_self (f := Subtype.val ∘ g) _, h⟩
      rcases this with h' | h' <;> [left; right]
      · exact mul_left_cancel (a := z₀)
          ((hg (Subtype.ext (h'.trans hz₀.symm))).trans (mul_one _).symm)
      · exact eq_inv_mul_of_mul_eq (hg (Subtype.ext ((show _ = v from h').trans hz₁.symm)))
    · rintro (h | h) <;> rw [h]
      · simpa using (hz₀ ▸ hu.2 : ((Subtype.val ∘ g) z₀) ∈ E')
      · simpa using (hz₁ ▸ hv.2 : ((Subtype.val ∘ g) z₁) ∈ E')
  have hτ0 : (τ : ℝ) ≠ 0 ∧ (τ : ℝ) ≠ 1 := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · apply huv
      rw [← hz₀, ← hz₁]
      rw [h] at hτ
      simp only [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi] at hτ
      rw [eq_comm, inv_mul_eq_one] at hτ
      rw [hτ]
  have hexp : ∀ s t : I, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) →
      s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := fun s t h => by
    rcases eq_or_of_exp_eq h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [*]
  have hoff : ∀ t : I, (t : ℝ) ≠ 0 → (t : ℝ) ≠ 1 → t ≠ τ → P t ∉ C := by
    intro t h0 h1 hne hmem
    rcases (hPC t).1 hmem with h | h
    · rcases hexp t 0 (by simpa using h) with h' | ⟨h' | h', -⟩ <;> simp [h'] at h0 h1
    · rcases hexp t τ (h.trans hτ.symm) with h' | ⟨h' | h', -⟩
      · exact hne h'
      all_goals simp [h'] at h0 h1
  have hC0 : P 0 ∈ C := (hPC 0).2 (Or.inl (by simp))
  have hC1 : P 1 ∈ C := (hPC 1).2 (Or.inl (by simp))
  have hCτ : P τ ∈ C := (hPC τ).2 (Or.inr hτ)
  let α : Path (g' 1) (P τ) := (P.subpath 0 τ).cast P.source.symm rfl
  let β : Path (P τ) (g' 1) := (P.subpath τ 1).cast rfl P.target.symm
  have hside : ∀ {x y : L} (p : Path x y) (a b : I), x ∈ C → y ∈ C → (∀ t, ∃ s : I, p t = P s ∧
      ((s : ℝ) = (1 - t) * a + t * b)) → (∀ t ∈ Ioo (0 : I) 1,
        (1 - (t : ℝ)) * a + t * b ≠ 0 ∧ (1 - (t : ℝ)) * a + t * b ≠ 1 ∧
          (1 - (t : ℝ)) * a + t * b ≠ τ) → (∀ t, p t ∈ A) ∨ ∀ t, p t ∈ B := by
    intro x y p a b hx hy hp hne
    refine forall_mem_or_of_meets_ends hA hB hcov hAB hx hy p fun t ht => ?_
    obtain ⟨s, hs, hs'⟩ := hp t
    obtain ⟨h0, h1, h2⟩ := hne t ht
    rw [hs]
    exact hoff s (hs' ▸ h0) (hs' ▸ h1) fun h => h2 (by rw [← hs', h])
  have hτI : 0 < (τ : ℝ) ∧ (τ : ℝ) < 1 :=
    ⟨τ.2.1.lt_of_ne hτ0.1.symm, τ.2.2.lt_of_ne hτ0.2⟩
  have hα := hside α 0 τ (P.source ▸ hC0) hCτ (fun t => ⟨_, rfl, by simp⟩) fun t ht => by
    have h0 : (0 : ℝ) < t := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    simp only [Icc.coe_zero, mul_zero, zero_add]
    exact ⟨(mul_pos h0 hτI.1).ne', ne_of_lt (by nlinarith), ne_of_lt (by nlinarith)⟩
  have hβ := hside β τ 1 hCτ (P.target ▸ hC1) (fun t => ⟨_, rfl, by simp⟩) fun t ht => by
    have h0 : (0 : ℝ) < t := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    simp only [Icc.coe_one, mul_one]
    exact ⟨ne_of_gt (by nlinarith), ne_of_lt (by nlinarith), ne_of_gt (by nlinarith)⟩
  -- back along the curve
  have hCpc : IsPathConnected C := by
    obtain ⟨η, hη, hηC⟩ := hC
    exact hηC ▸ isPathConnected_range hη.continuous
  have hJ := hCpc.joinedIn _ hCτ _ (P.source ▸ hC0 : g' 1 ∈ C)
  let δ := hJ.somePath
  have hδ : ∀ t, δ t ∈ C := hJ.somePath_mem
  have hCA : C ⊆ A := hAB ▸ inter_subset_left
  have hCB : C ⊆ B := hAB ▸ inter_subset_right
  -- the handles in the free group
  obtain ⟨hgen, hcomm⟩ := hsides (g' 1) (P.source ▸ hC0)
  obtain ⟨hcA, hcB⟩ := hcomm _ ρ' hkill'
  have hρ' : Surjective ρ' := hρ.comp Q.surjective
  obtain ⟨e, heA, heB⟩ := exists_basis_of_commuting (MulEquiv.refl (FreeGroup (Fin 2)))
    (P := ρ' '' Surface.loopClasses A (g' 1)) (Q := ρ' '' Surface.loopClasses B (g' 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hcA a ha b hb)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hcB a ha b hb)
    (by rw [← image_union, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective _ hρ'])
  -- the loop is the product of the two closed arcs
  set a₁ : FundamentalGroup L (g' 1) := fromPath (Path.Homotopic.Quotient.mk (α.trans δ))
  set a₂ : FundamentalGroup L (g' 1) := fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans β))
  have hprod : circleClass g' = a₂ * a₁ := by
    have h : (α.trans β).Homotopic P := by
      have : ((P.subpath 0 τ).trans (P.subpath τ 1)).Homotopic (P.subpath 0 1) :=
        ⟨Path.Homotopy.subpathTransSubpath P 0 τ 1⟩
      rw [Path.subpath_zero_one] at this
      exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) this
    show Path.Homotopic.Quotient.mk P = _
    rw [← Path.Homotopic.Quotient.eq.2 h]
    show _ = ((Path.Homotopic.Quotient.mk (α.trans δ)).trans
      (Path.Homotopic.Quotient.mk (δ.symm.trans β)))
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk δ),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hmem : ∀ {x y : L} (p : Path x y) (q : Path y x) (X : Set L), (∀ t, p t ∈ X) →
      (∀ t, q t ∈ X) → ∀ t, (p.trans q) t ∈ X := fun p q X hp hq t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]
  have hpow : ∀ w : FundamentalGroup L (g' 1),
      w ∈ Surface.loopClasses A (g' 1) ∨ w ∈ Surface.loopClasses B (g' 1) →
      (∃ k : ℤ, ρ' w = e (.of 0) ^ k) ∨ ∃ k : ℤ, ρ' w = e (.of 1) ^ k := by
    intro w hw
    refine hw.imp (fun h => ?_) fun h => ?_
    · exact (Subgroup.mem_zpowers_iff.1 (heA (mem_image_of_mem ρ' h))).imp fun _ => Eq.symm
    · exact (Subgroup.mem_zpowers_iff.1 (heB (mem_image_of_mem ρ' h))).imp fun _ => Eq.symm
  have h₁ := hpow a₁ (hα.imp (fun h => ⟨_, hmem α δ A h fun t => hCA (hδ t), rfl⟩)
    fun h => ⟨_, hmem α δ B h fun t => hCB (hδ t), rfl⟩)
  have h₂ := hpow a₂ (hβ.imp
    (fun h => ⟨_, hmem δ.symm β A (fun t => hCA (hδ _)) h, rfl⟩)
    fun h => ⟨_, hmem δ.symm β B (fun t => hCB (hδ _)) h, rfl⟩)
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, IsConj (ρ' (circleClass g')) (e (.of 0 ^ m * .of 1 ^ n)) := by
    simp only [hprod, map_mul, map_zpow]
    rcases h₂ with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases h₁ with ⟨l, hl⟩ | ⟨l, hl⟩ <;> rw [hk, hl]
    · refine ⟨k + l, 0, ?_⟩
      rw [zpow_zero, mul_one, zpow_add]
    · exact ⟨k, l, IsConj.refl _⟩
    · exact ⟨l, k, isConj_iff.2 ⟨e (.of 0) ^ l, by simp [mul_assoc]⟩⟩
    · refine ⟨0, k + l, ?_⟩
      rw [zpow_zero, one_mul, zpow_add]
  exact ⟨e, m, n, hmn⟩

/-- A periodic curve, injective on a period, is an injective map of the circle. -/
theorem exists_circle_of_periodic {X : Type*} [TopologicalSpace X] {g : ℝ → X}
    (hgc : Continuous g) (hgp : Periodic g 1) (hgi : InjOn g (Ico 0 1)) :
    ∃ G : C(Circle, X), (∀ t : ℝ, G (Circle.exp (2 * π * t)) = g t) ∧ Injective G ∧
      range G = range g := by
  have hquot : IsQuotientMap fun t : ℝ => Circle.exp (2 * π * t) :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap).isQuotientMap (by fun_prop)
      (Circle.exp_surjective.comp (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').surjective)
  let f : Circle → X := fun z => g (Complex.arg (z : ℂ) / (2 * π))
  have hf : ∀ t : ℝ, f (Circle.exp (2 * π * t)) = g t := fun t => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * t)))
    show g _ = g t
    rw [hk, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    simpa using hgp.int_mul k t
  let G : C(Circle, X) := ⟨f, hquot.continuous_iff.2 (hgc.congr fun t => (hf t).symm)⟩
  have hlift : ∀ z : Circle, ∃ t ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * t) = z := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine ⟨Int.fract (a / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      Circle.exp_eq_exp.2 ⟨-⌊a / (2 * π)⌋, ?_⟩⟩
    rw [← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have hG : Injective G := fun z z' h => by
    obtain ⟨s, hs, rfl⟩ := hlift z
    obtain ⟨t, ht, rfl⟩ := hlift z'
    rw [hgi hs ht (by rw [← hf s, ← hf t]; exact h)]
  have hrange : range G = range g := by
    refine (range_comp_subset_range (fun z : Circle => Complex.arg (z : ℂ) / (2 * π)) g).antisymm ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨_, hf t⟩
  exact ⟨G, hf, hG, hrange⟩

/-- **A circle that crosses a dividing disc twice is in the orbit of a product of two powers.**
Let the group of a level `L` of genus two map onto a free group of rank two, killing the circle
of a disc `E'` that parts the level.  A circle of the level that meets `E'` in two points goes,
up to an automorphism, to a conjugate of a product of powers of the two letters. -/
theorem exists_orbit_word {L A' E E' : Set M} (hL : Surface.IsOfType L 2 0 0)
    (hE' : IsSideDisc L A' E') (hsep : ¬ IsPreconnected (L \ E'))
    (hEE : (E ∩ E' ∩ L).ncard = 2) {g : ℝ → L} (hgc : Continuous g) (hgp : Periodic g 1)
    (hgi : InjOn g (Ico 0 1)) (hgr : Subtype.val '' range g = E ∩ L) {x : L} (hx : g 0 = x)
    (ρ : FundamentalGroup L x →* FreeGroup (Fin 2)) (hρ : Surjective ρ)
    (hkill : KillsCurve ρ (E' ∩ L)) (q : Path x x) (hq : ∀ t : I, q t = g t) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (m n : ℤ),
      IsConj (ρ (fromPath (Path.Homotopic.Quotient.mk q))) (φ (.of 0 ^ m * .of 1 ^ n)) := by
  obtain ⟨G, hf, hG, hrange⟩ := exists_circle_of_periodic hgc hgp hgi
  obtain rfl : G 1 = x := by simpa [← hx] using hf 0
  have h2 : (range (Subtype.val ∘ G) ∩ E').ncard = 2 := by
    rw [range_comp, hrange, hgr, show E ∩ L ∩ E' = E ∩ E' ∩ L from inter_right_comm E L E', hEE]
  obtain ⟨φ, m, n, h⟩ := exists_orbit_word_circle hL hE' hsep G hG h2 ρ hρ hkill
  refine ⟨φ, m, n, ?_⟩
  rwa [show q = circleLoop G from Path.ext (funext fun t => (hq t).trans (hf t).symm)]

/-- **A dividing circle that crosses a disc twice is in the orbit of a commutator.**
Let the group of a level `L` of genus two map onto a free group of rank two, killing the circle
of a disc `E'` that does not part the level.  A circle of the level that parts it and meets `E'`
in two points goes, up to an automorphism, to a conjugate of the commutator of a power of one
letter and the other. -/
theorem exists_commutator_word {L A' E E' : Set M} (hL : Surface.IsOfType L 2 0 0)
    (hE' : IsSideDisc L A' E') (hcon : IsPreconnected (L \ E'))
    (hsep : ¬ IsPreconnected (L \ E)) (hEE : (E ∩ E' ∩ L).ncard = 2) {g : ℝ → L}
    (hgc : Continuous g) (hgp : Periodic g 1) (hgi : InjOn g (Ico 0 1))
    (hgr : Subtype.val '' range g = E ∩ L) {x : L}
    (ρ : FundamentalGroup L x →* FreeGroup (Fin 2)) (hρ : Surjective ρ)
    (hkill : KillsCurve ρ (E' ∩ L)) (q : Path x x) (hq : ∀ t : I, q t = g t) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ),
      IsConj (ρ (fromPath (Path.Homotopic.Quotient.mk q)))
        (φ (.of 0 ^ n * .of 1 * (.of 0 ^ n)⁻¹ * (.of 1)⁻¹)) := by
  obtain ⟨G, hf, hG, hrange⟩ := exists_circle_of_periodic hgc hgp hgi
  set C : Set L := Subtype.val ⁻¹' E'
  have himage : ∀ S : Set M, IsPreconnected ((Subtype.val ⁻¹' S : Set L)ᶜ) ↔
      IsPreconnected (L \ S) := fun S => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, ← preimage_compl,
      image_preimage_eq_inter_range, Subtype.range_coe, inter_comm, ← sdiff_eq]
  have hGr : range G = Subtype.val ⁻¹' E := by
    rw [hrange, ← Subtype.val_injective.preimage_image (range g), hgr, preimage_inter,
      Subtype.coe_preimage_self, inter_univ]
  have h2 : (range G ∩ C).ncard = 2 := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, hGr, ← preimage_inter,
      image_preimage_eq_inter_range, Subtype.range_coe, hEE]
  have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk q)) G :=
    representsLoop_fromPath q G fun t => (hf t).trans (hq t).symm
  exact hL.exists_commutator_word hE'.1.1.isSimpleClosedCurve_preimage ((himage E').2 hcon) G hG
    (by rwa [hGr, himage]) h2 ρ hρ (fun y v r hr => hkill y v r fun t => ⟨hr t, (r t).2⟩) hrep

end Manifold3.SeifertIsotopy

end
