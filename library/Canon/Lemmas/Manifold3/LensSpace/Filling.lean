import Canon.Lemmas.Manifold3.LensSpace.SolidTorus

/-!
# Cyclic quotients of the sphere of `ℂ²` as fillings of the solid torus

Let `f` be a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity and `m` coprime to `n`; its
target `X` is the lens space `L(n, m)`. The two solid tori of `X` are the images of two closed
embeddings `j`, `g` of the solid torus `closedBall (0 : ℂ) 1 × Circle`; they cover `X` and meet
exactly in their boundary tori; and the meridian `u ↦ (u, 1)` of the second is, on the boundary
torus of the first, the curve `u ↦ (u ^ (-m), u ^ n)`, which runs `n` times along the circle
factor and `-m` times around the disc factor.

So `X` is the solid torus filled along the curve `u ↦ (u ^ (-m), u ^ n)` of its boundary torus.

## Main statement

* `Manifold3.ComplexSphere.exists_filling_of_cyclic`: the two embeddings and their gluing pattern.
-/

open Metric Topology Set

namespace Manifold3.ComplexSphere

/-- The point `(a, b) / √2` of the torus `‖z‖ = ‖w‖` in the unit sphere of `ℂ²`, for `a` and `b`
on the unit circle. -/
noncomputable def torusPoint (a b : Circle) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  mk ((a : ℂ) / ((√2 : ℝ) : ℂ)) ((b : ℂ) / ((√2 : ℝ) : ℂ)) (by
    rw [norm_div, norm_div, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num)

/-- The first coordinate of the point `(a, b) / √2`. -/
theorem torusPoint_zero (a b : Circle) :
    (torusPoint a b : EuclideanSpace ℂ (Fin 2)) 0 = (a : ℂ) / ((√2 : ℝ) : ℂ) :=
  rfl

/-- The second coordinate of the point `(a, b) / √2`. -/
theorem torusPoint_one (a b : Circle) :
    (torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1 = (b : ℂ) / ((√2 : ℝ) : ℂ) :=
  rfl

/-- The two coordinates of the point `(a, b) / √2` have the same norm. -/
theorem norm_torusPoint_zero (a b : Circle) :
    ‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 0‖ =
      ‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1‖ := by
  rw [torusPoint_zero, torusPoint_one, norm_div, norm_div, Circle.norm_coe, Circle.norm_coe]

/-- Exchanging the coordinates of the point `(a, b) / √2` gives `(b, a) / √2`. -/
theorem swap_torusPoint (a b : Circle) : swap (torusPoint a b) = torusPoint b a := by
  apply ext
  · rw [swap_zero, torusPoint_one, torusPoint_zero]
  · rw [swap_one, torusPoint_zero, torusPoint_one]

/-- The image of the point `(a, b) / √2` in the solid torus is `(a b ^ (-r), b ^ n)`. -/
theorem toSolidTorus_torusPoint (n : ℕ) (r : ℤ) (a b : Circle)
    (h : ‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1‖) :
    toSolidTorus n r ⟨torusPoint a b, h⟩ =
      (⟨((a * b ^ (-r) : Circle) : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩,
        b ^ n) := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hdir : direction ⟨torusPoint a b, h⟩ = b := by
    apply Circle.ext
    have hn : ‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 / √2 := by
      rw [torusPoint_one, norm_div, Circle.norm_coe, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    change (torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1 /
      ((‖(torusPoint a b : EuclideanSpace ℂ (Fin 2)) 1‖ : ℝ) : ℂ) = b
    rw [hn, torusPoint_one]
    push_cast
    field_simp
  apply Prod.ext
  · apply Subtype.ext
    rw [coe_toSolidTorus_fst, hdir, torusPoint_zero, Circle.coe_mul]
    field_simp
  · rw [toSolidTorus_snd, hdir]

/-- A cyclic quotient of the unit sphere of `ℂ²` is the solid torus filled along the curve
`u ↦ (u ^ (-m), u ^ n)` of its boundary torus. Here `f` is a quotient map whose fibres are the
orbits of `(z, w) ↦ (ζ z, ζ ^ m w)`, with `ζ` a primitive `n`-th root of unity, `n ≥ 1`, and `m`
coprime to `n`. There are closed embeddings `j` and `g` of the solid torus
`closedBall (0 : ℂ) 1 × Circle` into the quotient whose images cover it and meet exactly in the
image under `j` of the boundary torus, which is also the image under `g` of the boundary torus,
and the meridian `u ↦ (u, 1)` of `g` is the curve `u ↦ (u ^ (-m), u ^ n)` on the boundary torus
of `j`. The images of `j` and `g` are the images under `f` of the pieces `‖w‖ ≤ ‖z‖` and
`‖z‖ ≤ ‖w‖` of the sphere. -/
theorem exists_filling_of_cyclic {X : Type*} [TopologicalSpace X]
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X} {ζ : Circle} {n : ℕ} {m : ℤ}
    (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ j g : closedBall (0 : ℂ) 1 × Circle → X,
      IsClosedEmbedding j ∧ IsClosedEmbedding g ∧ range j ∪ range g = univ ∧
      range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1} ∧
      g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1} ∧
      (∀ u : Circle,
        g (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, 1) =
          j (⟨((u ^ (-m) : Circle) : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩,
            u ^ n)) ∧
      range j = f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ∧
      range g = f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
  obtain ⟨a, r, har⟩ := id hm
  have hr : m * r ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a, by linarith⟩
  have hT2 : T2Space X :=
    t2Space_of_cyclic hf hζ.pow_eq_one (Nat.pos_of_ne_zero hn) hfib
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_solidTorus_apply hf hζ hn hr hfib
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_solidTorus_swap_apply hf hζ hn hr hfib
  have hV₁ : IsClosed (f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) :=
    (isClosed_setOf_norm_le.isCompact.image hf.continuous).isClosed
  have hV₂ : IsClosed (f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) :=
    ((isClosed_le (continuous_coord 1).norm (continuous_coord 0).norm).isCompact.image
      hf.continuous).isClosed
  have hrj : range (Subtype.val ∘ e₂.symm) = f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} := by
    rw [range_comp, e₂.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hrg : range (Subtype.val ∘ e₁.symm) = f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
    rw [range_comp, e₁.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hfr₁ : ∀ P : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖},
      (P : X) ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ↔ ‖((e₁ P).1 : ℂ)‖ = 1 := by
    rintro ⟨_, x, hx, rfl⟩
    rw [he₁ x hx, norm_toSolidTorus_fst, sqrt_two_mul_norm_eq_one_iff,
      mem_image_setOf_norm_le_iff hfib]
    exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩
  have hfr₂ : ∀ P : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖},
      (P : X) ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ↔ ‖((e₂ P).1 : ℂ)‖ = 1 := by
    rintro ⟨_, x, hx, rfl⟩
    have h1 : √2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = 1 ↔
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ := by
      have h := sqrt_two_mul_norm_eq_one_iff (swap x)
      rwa [swap_zero, swap_one] at h
    have h2 : f x ∈ f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} ↔
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨h0, h1⟩ := norm_eq_of_cyclic hfib hyx
        rw [h0, h1]
        exact hy
      · exact fun h => ⟨x, h, rfl⟩
    rw [he₂ x hx, norm_toSolidTorus_fst, swap_zero, h1, h2]
    exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩
  have himg₂ : (Subtype.val ∘ e₂.symm) '' {x | ‖(x.1 : ℂ)‖ = 1} =
      f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ∩
        f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(e₂.symm x).2, (hfr₂ _).mpr (by rw [e₂.apply_symm_apply]; exact hx)⟩
    · rintro ⟨h2, h1⟩
      exact ⟨e₂ ⟨P, h2⟩, (hfr₂ ⟨P, h2⟩).mp h1, by rw [Function.comp_apply, e₂.symm_apply_apply]⟩
  have himg₁ : (Subtype.val ∘ e₁.symm) '' {x | ‖(x.1 : ℂ)‖ = 1} =
      f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} ∩
        f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := by
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hfr₁ _).mpr (by rw [e₁.apply_symm_apply]; exact hx), (e₁.symm x).2⟩
    · rintro ⟨h2, h1⟩
      exact ⟨e₁ ⟨P, h1⟩, (hfr₁ ⟨P, h1⟩).mp h2, by rw [Function.comp_apply, e₁.symm_apply_apply]⟩
  refine ⟨Subtype.val ∘ e₂.symm, Subtype.val ∘ e₁.symm,
    hV₂.isClosedEmbedding_subtypeVal.comp e₂.symm.isClosedEmbedding,
    hV₁.isClosedEmbedding_subtypeVal.comp e₁.symm.isClosedEmbedding, ?_, ?_, ?_, ?_, hrj, hrg⟩
  · rw [hrj, hrg, union_comm]
    exact image_union_image_eq_univ hf.surjective
  · rw [hrj, hrg, himg₂]
  · rw [himg₁, himg₂]
  · intro u
    have h1 : ‖(torusPoint u 1 : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(torusPoint u 1 : EuclideanSpace ℂ (Fin 2)) 1‖ := (norm_torusPoint_zero u 1).le
    have h2 : ‖(torusPoint u 1 : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        ‖(torusPoint u 1 : EuclideanSpace ℂ (Fin 2)) 0‖ := (norm_torusPoint_zero u 1).ge
    have h3 : ‖(torusPoint 1 u : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        ‖(torusPoint 1 u : EuclideanSpace ℂ (Fin 2)) 1‖ := (norm_torusPoint_zero 1 u).le
    have hg : e₁ ⟨f (torusPoint u 1), mem_image_of_mem f h1⟩ =
        (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩, 1) := by
      rw [he₁ _ h1, toSolidTorus_torusPoint]
      apply Prod.ext
      · apply Subtype.ext
        simp
      · simp
    have hj : e₂ ⟨f (torusPoint u 1), mem_image_of_mem f h2⟩ =
        (⟨((u ^ (-m) : Circle) : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩,
          u ^ n) := by
      have hsw : (⟨swap (torusPoint u 1), h2⟩ : {x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 //
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) =
          ⟨torusPoint 1 u, h3⟩ := Subtype.ext (swap_torusPoint u 1)
      rw [he₂ _ h2, hsw, toSolidTorus_torusPoint]
      apply Prod.ext
      · apply Subtype.ext
        simp
      · rfl
    change ((e₁.symm _ : f '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖}) : X) = ((e₂.symm _ : f '' {x |
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) : X)
    rw [← hg, ← hj, e₁.symm_apply_apply, e₂.symm_apply_apply]

end Manifold3.ComplexSphere
