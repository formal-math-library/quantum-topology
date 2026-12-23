/-
Symmetric centres from a duality.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Corner

/-!
# Centres under a duality

An anti-involution that keeps the degrees turns a centred family into one with opposite centres.
If each member is paired with its image in the degree of twice its centre, the members of centre
`s` beneath an idempotent fixed by the anti-involution are as many as those of centre `-s`.

## Main results

* `QuantumGroup.PositivityRoute.IsCentredFamily.dual`
* `QuantumGroup.PositivityRoute.IsCentredFamily.exists_dual_copy`
* `QuantumGroup.PositivityRoute.IsCentredFamily.hasSymmetricCentres_of_dual`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {K R ι : Type*} [Field K] [Ring R] [Algebra K R] {𝒜 : ℤ → Submodule K R} {e : ι → R}
  {z : ι → ℤ} {θ : R →ₗ[K] R}

/-- The images of a centred family under an anti-involution that keeps the degrees are centred
at the opposite centres. -/
theorem IsCentredFamily.dual (h : IsCentredFamily 𝒜 e z) (hmul : ∀ x y, θ (x * y) = θ y * θ x)
    (hinv : ∀ x, θ (θ x) = x) (hmem : ∀ δ, ∀ x ∈ 𝒜 δ, θ x ∈ 𝒜 δ) :
    IsCentredFamily 𝒜 (fun a => θ (e a)) (-z) where
  mem_zero a := hmem 0 _ (h.mem_zero a)
  idem a := by rw [IsIdempotentElem, ← hmul, (h.idem a).eq]
  eq_zero a b δ hδ x hx := by
    simp only [Pi.neg_apply] at hδ
    have hswap : θ (e a) * x * θ (e b) = θ (e b * θ x * e a) := by
      rw [hmul, hmul, hinv, mul_assoc]
    rw [hswap, h.eq_zero b a δ (by omega) _ (hmem δ x hx), map_zero]
  exists_inverse a b x hx hfix hx0 := by
    have hdeg : (-z) a - (-z) b = z b - z a := by simp only [Pi.neg_apply]; ring
    have hdeg' : (-z) b - (-z) a = z a - z b := by simp only [Pi.neg_apply]; ring
    rw [hdeg] at hx
    have hfix' : e b * θ x * e a = θ x := by
      conv_rhs => rw [← hfix, hmul, hmul, hinv, hinv, ← mul_assoc]
    obtain ⟨y, hy, hayb, hxy, hyx⟩ := h.exists_inverse b a (θ x) (hmem _ x hx) hfix'
      fun h0 => hx0 (by rw [← hinv x, h0, map_zero])
    refine ⟨θ y, hdeg' ▸ hmem _ y hy, ?_, ?_, ?_⟩
    · rw [← hmul, ← hmul, ← mul_assoc, hayb]
    · calc x * θ y = θ (θ x) * θ y := by rw [hinv]
        _ = θ (e a) := by rw [← hmul, hyx]
    · calc θ y * x = θ y * θ (θ x) := by rw [hinv]
        _ = θ (e b) := by rw [← hmul, hxy]

variable [SetLike.GradedMonoid 𝒜] [Fintype ι]

/-- If every member is paired non-trivially with its own image, and invertibly with the images of
the members of the same centre, it is a copy of its image with opposite centre. -/
theorem IsCentredFamily.exists_dual_copy (h : IsCentredFamily 𝒜 e z) (hne : ∀ a, e a ≠ 0)
    (hmul : ∀ x y, θ (x * y) = θ y * θ x) (hinv : ∀ x, θ (θ x) = x)
    (hmem : ∀ δ, ∀ x ∈ 𝒜 δ, θ x ∈ 𝒜 δ)
    (hpair : ∀ a, ∃ u ∈ 𝒜 (-z a - z a), ∃ v ∈ 𝒜 (z a + z a), θ (e a) * u * e a ≠ 0 ∧
      (∑ b with z b = z a, θ (e b)) * u = u ∧ v * u * e a = e a) (a : ι) :
    ∃ x ∈ 𝒜 (-z a - z a), ∃ y ∈ 𝒜 (z a - -z a),
      x * e a = x ∧ e a * y = y ∧ x * y = θ (e a) ∧ y * x = e a := by
  classical
  choose u hu v hv hne' hsum hvu using hpair
  have hd := h.dual hmul hinv hmem
  have hb : ∀ a, ∃ b, z b = z a ∧ e a * v a * θ (e b) * u a * e a ≠ 0 := fun a => by
    by_contra hno
    push Not at hno
    refine hne a ?_
    calc e a = e a * (v a * u a * e a) := by rw [hvu, (h.idem a).eq]
      _ = e a * v a * ((∑ b with z b = z a, θ (e b)) * u a) * e a := by
          simp only [hsum, mul_assoc]
      _ = 0 := by
          rw [← mul_assoc, mul_sum, sum_mul, sum_mul]
          exact sum_eq_zero fun b hb => hno b (by simpa using hb)
  choose β hβ hβne using hb
  let f : ι ⊕ ι → R := Sum.elim e fun a => θ (e a)
  let y₂ : ι ⊕ ι → ℤ := Sum.elim z (-z)
  have h₂ : IsCentredFamily 𝒜 f y₂ := by
    refine hd.of_iso (Sum.elim β id) ?_
    rintro (a | a)
    · set r := e a * v a * θ (e (β a)) * u a * e a with hr
      have hrm : r ∈ 𝒜 0 := by
        have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (h.mem_zero a) (hv a)) (hd.mem_zero (β a))) (hu a)) (h.mem_zero a)
        convert this using 2
        ring
      have hre : e a * r * e a = r := by
        simp only [hr, ← mul_assoc, (h.idem a).eq]
        rw [mul_assoc _ (e a) (e a), (h.idem a).eq]
      obtain ⟨r', hr', hrfix, -, hr'r⟩ :=
        h.exists_inverse a a r (by simpa using hrm) hre (hβne a)
      set U := r' * (e a * v a * θ (e (β a))) with hU
      set V := θ (e (β a)) * u a * e a with hV
      have hUm : U ∈ 𝒜 (z a - (-z) (β a)) := by
        have := SetLike.mul_mem_graded hr'
          (SetLike.mul_mem_graded (SetLike.mul_mem_graded (h.mem_zero a) (hv a))
            (hd.mem_zero (β a)))
        convert this using 2
        simp only [Pi.neg_apply, hβ]
        ring
      have hVm : V ∈ 𝒜 ((-z) (β a) - z a) := by
        have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hd.mem_zero (β a)) (hu a))
          (h.mem_zero a)
        convert this using 2
        simp only [Pi.neg_apply, hβ]
        ring
      have hUb : U * θ (e (β a)) = U := by rw [hU, mul_assoc, mul_assoc, (hd.idem _).eq]
      have hbV : θ (e (β a)) * V = V := by rw [hV, ← mul_assoc, ← mul_assoc, (hd.idem _).eq]
      have hUV : U * V = e a := by
        refine Eq.trans ?_ hr'r
        rw [hU, hV, hr]
        simp only [← mul_assoc]
        rw [mul_assoc _ (θ (e (β a))) (θ (e (β a))), (hd.idem _).eq]
      have heU : e a * U = U := by
        rw [hU, ← mul_assoc, (corner_mul (h.idem a) hrfix).1]
      refine ⟨U, hUm, V, hVm, hUb, hbV, hUV, ?_⟩
      refine hd.eq_of_isIdempotentElem ?_ ?_ ?_ ?_
      · convert SetLike.mul_mem_graded hVm hUm using 2
        ring
      · change θ (e (β a)) * (V * U) * θ (e (β a)) = V * U
        rw [← mul_assoc, hbV, mul_assoc V U, hUb]
      · rw [IsIdempotentElem, mul_assoc, ← mul_assoc U, hUV, heU]
      · intro h0
        refine hne a ?_
        rw [← (h.idem a).eq, ← hUV, mul_assoc, ← mul_assoc V, h0, zero_mul, mul_zero]
    · exact ⟨θ (e a), by simpa [y₂] using hd.mem_zero a, θ (e a),
        by simpa [y₂] using hd.mem_zero a, (hd.idem a).eq, (hd.idem a).eq, (hd.idem a).eq,
        (hd.idem a).eq⟩
  set x := θ (e a) * u a * e a with hx
  have hxm : x ∈ 𝒜 (-z a - z a) := by
    simpa using mem_sandwich (hd.mem_zero a) (h.mem_zero a) (hu a)
  obtain ⟨y, hy, hyfix, hxy, hyx⟩ := h₂.exists_inverse (Sum.inr a) (Sum.inl a) x hxm (by
    change θ (e a) * x * e a = x
    simp only [hx, ← mul_assoc, (hd.idem a).eq]
    rw [mul_assoc _ (e a) (e a), (h.idem a).eq]) (hne' a)
  refine ⟨x, hxm, y, hy, by rw [hx, mul_assoc, (h.idem a).eq], ?_, hxy, hyx⟩
  rw [← hyfix]
  change e a * (e a * y * θ (e a)) = e a * y * θ (e a)
  rw [← mul_assoc, ← mul_assoc, (h.idem a).eq]

/-- Beneath an idempotent fixed by the anti-involution there are as many copies of members of
centre `s` as of centre `-s`. -/
theorem IsCentredFamily.hasSymmetricCentres_of_dual [FiniteDimensional K (𝒜 0)]
    (h : IsCentredFamily 𝒜 e z) (hne : ∀ a, e a ≠ 0)
    (hmul : ∀ x y, θ (x * y) = θ y * θ x) (hinv : ∀ x, θ (θ x) = x)
    (hmem : ∀ δ, ∀ x ∈ 𝒜 δ, θ x ∈ 𝒜 δ)
    (hpair : ∀ a, ∃ u ∈ 𝒜 (-z a - z a), ∃ v ∈ 𝒜 (z a + z a), θ (e a) * u * e a ≠ 0 ∧
      (∑ b with z b = z a, θ (e b)) * u = u ∧ v * u * e a = e a)
    {κ W : Type*} [Fintype κ] [DecidableEq W] (p : κ → W) (q : κ → ι) (g : κ → R) (ω : W → R)
    (hg : IsCentredFamily 𝒜 g (z ∘ q)) (horth : Pairwise fun a b => g a * g b = 0)
    (hsum : ∀ w, ∑ k with p k = w, g k = ω w) (hω : ∀ w, θ (ω w) = ω w) (hne_g : ∀ k, g k ≠ 0)
    (hcopy : ∀ k, ∃ u ∈ 𝒜 0, ∃ v ∈ 𝒜 0,
      u * e (q k) = u ∧ e (q k) * v = v ∧ u * v = g k ∧ v * u = e (q k)) :
    HasSymmetricCentres 𝒜 g (z ∘ q) p := by
  refine hg.hasSymmetricCentres p (fun w => univ.filter fun k => p k = w) (fun w k => by simp)
    horth (fun k => θ (g k)) (fun k => ?_) hne_g (fun w => by rw [← map_sum, hsum, hω])
  obtain ⟨u₁, hu₁, v₁, hv₁, hue, hev, huv, hvu⟩ := hcopy k
  obtain ⟨x, hx, y, hy, hxe, hey, hxy, hyx⟩ := h.exists_dual_copy hne hmul hinv hmem hpair (q k)
  have hθue : θ (e (q k)) * θ u₁ = θ u₁ := by rw [← hmul, hue]
  have hfx : θ (e (q k)) * x = x := by rw [← hxy, mul_assoc, hyx, hxe]
  refine ⟨θ v₁ * x * v₁, ?_, u₁ * y * θ u₁, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_sandwich (hmem 0 _ hv₁) hv₁ hx
  · exact mem_sandwich hu₁ (hmem 0 _ hu₁) hy
  · rw [mul_assoc _ v₁, ← huv, ← mul_assoc v₁, hvu, hev]
  · rw [← huv, ← mul_assoc, ← mul_assoc, mul_assoc u₁ v₁, hvu, hue]
  · calc θ v₁ * x * v₁ * (u₁ * y * θ u₁) = θ v₁ * (x * (v₁ * u₁)) * y * θ u₁ := by
          simp only [mul_assoc]
      _ = θ v₁ * (θ (e (q k)) * θ u₁) := by rw [hvu, hxe, mul_assoc (θ v₁), hxy, mul_assoc]
      _ = θ (g k) := by rw [hθue, ← hmul, huv]
  · calc u₁ * y * θ u₁ * (θ v₁ * x * v₁) = u₁ * y * ((θ u₁ * θ v₁) * x) * v₁ := by
          simp only [mul_assoc]
      _ = g k := by rw [← hmul, hvu, hfx, mul_assoc u₁ y, hyx, hue, huv]

end QuantumGroup.PositivityRoute
