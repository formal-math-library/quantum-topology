import Canon.Subfactor.GroupSubgroup
import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# Fixed points of outer actions determine the subgroup

Pairwise non-intertwined automorphisms of a simple ring are linearly independent over the ring.
For an outer action of a group on a factor of type II₁ an element of the factor that intertwines
the automorphisms of two different elements is zero, so the algebra of the points fixed by a
finite subgroup determines the subgroup. In particular a group–subgroup subfactor that is not
proper has index one.

## Main results

* `Subfactor.eq_zero_of_forall_sum_mul_eq_zero`
* `Subfactor.IsOuterAction.eq_zero_of_intertwines`
* `Subfactor.IsFixedPointAlgebra.subgroup_le`
* `Subfactor.IsGroupSubgroupSubfactor.eq_one_of_self`
-/

universe u v

namespace Subfactor

/-- Automorphisms of a simple ring between any two of which no nonzero element intertwines are
linearly independent over the ring. -/
theorem eq_zero_of_forall_sum_mul_eq_zero {A : Type u} [Ring A] [IsSimpleRing A] {ι : Type v}
    [DecidableEq ι] (σ : ι → A ≃+* A) (T : Finset ι)
    (hσ : ∀ h ∈ T, ∀ k ∈ T, h ≠ k → ∀ a : A, (∀ y, a * σ h y = σ k y * a) → a = 0)
    (c : ι → A) (hc : ∀ x, ∑ h ∈ T, c h * σ h x = 0) : ∀ h ∈ T, c h = 0 := by
  induction T using Finset.strongInduction generalizing c with
  | _ T ih =>
    intro h₀ h₀T
    by_contra hne
    -- the coefficients at `h₀` of the relations form a two-sided ideal
    let I : TwoSidedIdeal A := TwoSidedIdeal.mk'
      {a | ∃ d : ι → A, d h₀ = a ∧ ∀ x, ∑ h ∈ T, d h * σ h x = 0}
      ⟨0, rfl, fun x => by simp⟩
      (fun {a b} ⟨d, hd, hd'⟩ ⟨e, he, he'⟩ => ⟨d + e, by simp [hd, he], fun x => by
        simp [add_mul, Finset.sum_add_distrib, hd' x, he' x]⟩)
      (fun {a} ⟨d, hd, hd'⟩ => ⟨-d, by simp [hd], fun x => by simp [hd' x]⟩)
      (fun {r a} ⟨d, hd, hd'⟩ => ⟨fun h => r * d h, by simp [hd], fun x => by
        simp [mul_assoc, ← Finset.mul_sum, hd' x]⟩)
      (fun {a r} ⟨d, hd, hd'⟩ => by
        obtain ⟨y, rfl⟩ := (σ h₀).surjective r
        refine ⟨fun h => d h * σ h y, by simp [hd], fun x => ?_⟩
        simpa [map_mul, mul_assoc] using hd' (y * x))
    obtain ⟨d, hd₀, hd⟩ := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (show (1 : A) ∈ I by
      refine ((IsSimpleRing.simple (R := A)).eq_bot_or_eq_top I).elim (fun hI => ?_) fun hI => ?_
      · refine absurd ?_ hne
        have : c h₀ ∈ I := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨c, rfl, hc⟩
        rwa [hI, TwoSidedIdeal.mem_bot] at this
      · rw [hI]; trivial)
    -- a relation with coefficient one at `h₀` has no other coefficient
    have hrest : ∀ h ∈ T, h ≠ h₀ → d h = 0 := by
      intro h hT hh
      refine hσ h hT h₀ h₀T hh _ fun y => sub_eq_zero.1 ?_
      refine ih (T.erase h₀) (Finset.erase_ssubset h₀T)
        (fun a ha b hb => hσ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
        (fun k => d k * σ k y - σ h₀ y * d k) (fun x => ?_) h (Finset.mem_erase.2 ⟨hh, hT⟩)
      rw [Finset.sum_erase _ (by simp [hd₀])]
      simp [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hd x]
      simpa [map_mul, mul_assoc] using hd (y * x)
    have h1 := hd 1
    rw [Finset.sum_eq_single_of_mem h₀ h₀T fun h hT hh => by rw [hrest h hT hh, zero_mul], hd₀,
      map_one, one_mul] at h1
    exact hne (by rw [← mul_one (c h₀), h1, mul_zero])

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- For an outer action on a factor, only zero intertwines the automorphisms of two different
elements. -/
theorem IsOuterAction.eq_zero_of_intertwines (hα : IsOuterAction R α) (hR : R.IsFactorB)
    {h k : G} (hhk : h ≠ k) (a : R.toStarSubalgebra) (ha : ∀ y, a * α h y = α k y * a) :
    a = 0 := by
  by_contra hne
  let g := h * k⁻¹
  have hg : g ≠ 1 := fun e => hhk (mul_inv_eq_one.1 e)
  have h1 : ∀ z, a * α g z = z * a := fun z => by
    have e := ha (α k⁻¹ z)
    have e₁ : α h (α k⁻¹ z) = α g z := by rw [show g = h * k⁻¹ from rfl, map_mul]; rfl
    have e₂ : α k (α k⁻¹ z) = z := by
      rw [← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rwa [e₁, e₂] at e
  have h2 : ∀ z, star a * z = α g z * star a := fun z => by
    simpa [map_star] using (congrArg star (h1 (star z))).symm
  have hz : ∀ z, a * star a * z = z * (a * star a) := fun z => by
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hz' : ∀ z, star a * a * z = z * (star a * a) := fun z => by
    have e := h1 (α g⁻¹ z)
    have e' : α g (α g⁻¹ z) = z := by
      rw [← StarAlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [e'] at e
    rw [mul_assoc, e, ← mul_assoc, h2, e', mul_assoc]
  have central : ∀ b : R.toStarSubalgebra, (∀ z, b * z = z * b) →
      ∃ c : ℂ, b = c • (1 : R.toStarSubalgebra) := fun b hb => by
    obtain ⟨c, hc⟩ := hR b.1 b.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun z hz =>
      (congrArg Subtype.val (hb ⟨z, hz⟩)).symm)
    exact ⟨c, Subtype.ext hc⟩
  obtain ⟨c, hc⟩ := central _ hz
  obtain ⟨c', hc'⟩ := central _ hz'
  have hcc : c' = c := by
    have e : a * star a * a = a * (star a * a) := mul_assoc _ _ _
    rw [hc, hc', smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at e
    exact (smul_left_injective ℂ hne e).symm
  subst hcc
  obtain ⟨v, hv⟩ : ∃ v : H, (star a : R.toStarSubalgebra).1 v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (star_eq_zero.1 (Subtype.ext (ContinuousLinearMap.ext hall)))
  have hv0 : v ≠ 0 := fun e => hv (by simp [e])
  have hval : (a.1 * star a.1 : H →L[ℂ] H) = c' • 1 := congrArg Subtype.val hc
  have hsq : c' = ((‖star a.1 v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    have e : inner ℂ v ((a.1 * star a.1) v) = ((‖star a.1 v‖ : ℂ)) ^ 2 := by
      rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left]
      exact inner_self_eq_norm_sq_to_K _
    rw [hval] at e
    rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K] at e
    have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    push_cast
    field_simp
    linear_combination e
  let r : ℝ := ‖star a.1 v‖ ^ 2 / ‖v‖ ^ 2
  have hr : 0 < r := div_pos (pow_pos (norm_pos_iff.2 hv) 2) (pow_pos (norm_pos_iff.2 hv0) 2)
  let s : ℝ := (Real.sqrt r)⁻¹
  have hs : ((s : ℂ) * s) * c' = 1 := by
    rw [hsq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr.le,
      inv_mul_cancel₀ hr.ne']
    simp
  have hstar : star ((s : ℂ) • star a) = (s : ℂ) • a := by
    rw [star_smul, star_star, Complex.star_def, Complex.conj_ofReal]
  refine hα g hg ⟨(s : ℂ) • star a, ?_, ?_, fun x => ?_⟩
  · rw [hstar, smul_mul_smul_comm, hc, smul_smul, hs, one_smul]
  · rw [hstar, smul_mul_smul_comm, hc', smul_smul, hs, one_smul]
  · rw [hstar, smul_mul_assoc, smul_mul_smul_comm, h2, mul_assoc, hc', mul_smul_comm, mul_one,
      smul_smul, hs, one_smul]

/-- **The fixed points determine the subgroup.** For an outer action on a factor of type II₁, a
subgroup whose fixed points are fixed by a finite subgroup `S` is contained in `S`. -/
theorem IsFixedPointAlgebra.subgroup_le (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    {S T : Subgroup G} [Finite S] {P Q : VonNeumannAlgebra H}
    (hP : IsFixedPointAlgebra R α (T : Set G) P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (hQP : Q ≤ P) : T ≤ S := by
  classical
  intro g hgT
  by_contra hgS
  have : IsSimpleRing R.toStarSubalgebra := hR.isSimpleRing
  have : Fintype S := Fintype.ofFinite _
  let F : Finset G := (Finset.univ : Finset S).map (Function.Embedding.subtype _)
  let F' : Finset G := F.map (mulLeftEmbedding g)
  have hmem : ∀ h, h ∈ F ↔ h ∈ S := fun h => by simp [F]
  have hdisj : Disjoint F F' := Finset.disjoint_left.2 fun h hF hF' => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hF'
    exact hgS (by simpa using S.mul_mem ((hmem _).1 hF) (S.inv_mem ((hmem _).1 hs)))
  let c : G → R.toStarSubalgebra := fun h => if h ∈ F then 1 else -1
  have key := eq_zero_of_forall_sum_mul_eq_zero (fun h => (α h : R.toStarSubalgebra ≃+* _))
    (F ∪ F') (fun h _ k _ hhk a ha => hα.eq_zero_of_intertwines hR.1 hhk a ha) c (fun x => ?_) 1
    (Finset.mem_union_left _ ((hmem 1).2 S.one_mem))
  · simp [c, (hmem 1).2 S.one_mem] at key
  · have hfix : ∀ s ∈ (S : Set G), α s (∑ h ∈ F, α h x) = ∑ h ∈ F, α h x := fun s hs => by
      rw [map_sum]
      refine Finset.sum_bij (fun h _ => s * h)
        (fun h hh => (hmem _).2 (S.mul_mem hs ((hmem h).1 hh)))
        (fun _ _ _ _ e => mul_left_cancel e)
        (fun h hh => ⟨s⁻¹ * h, (hmem _).2 (S.mul_mem (S.inv_mem hs) ((hmem h).1 hh)),
          mul_inv_cancel_left _ _⟩)
        fun h _ => by rw [map_mul]; rfl
    have hg := (hP.2 _).1 (hQP ((hQ.2 _).2 hfix)) g hgT
    have hF' : ∑ h ∈ F', α h x = α g (∑ h ∈ F, α h x) := by
      rw [map_sum]
      exact (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun h _ => by
        rw [mulLeftEmbedding_apply, map_mul]; rfl)
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl (g := fun h => α h x) fun h hh => by
        simp [c, hh]; rfl,
      Finset.sum_congr (s₁ := F') rfl (g := fun h => -α h x) fun h hh => by
        simp [c, Finset.disjoint_right.1 hdisj hh]; rfl,
      Finset.sum_neg_distrib, add_neg_eq_zero, hF', hg]

/-- An inclusion of an algebra in itself is a group–subgroup subfactor only of index one. -/
theorem IsGroupSubgroupSubfactor.eq_one_of_self {N : VonNeumannAlgebra H} {n : ℕ}
    (h : IsGroupSubgroupSubfactor N N n) : n = 1 := by
  obtain ⟨-, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, rfl, hR, -, hα, hP, hQ, θ, hθ⟩ := h
  have hQP : Q ≤ P := fun x hx => by
    obtain ⟨y, hy⟩ := θ.surjective ⟨x, hx⟩
    have h' := (hθ y).2 y.2
    have e : ((θ y : Q.toStarSubalgebra) : K →L[ℂ] K) = x := congrArg Subtype.val hy
    rwa [e] at h'
  refine Subgroup.index_eq_one.2 (top_le_iff.1 ?_)
  exact IsFixedPointAlgebra.subgroup_le hα hR (T := (⊤ : Subgroup G))
    (by rwa [Subgroup.coe_top]) hQ hQP

end Subfactor
