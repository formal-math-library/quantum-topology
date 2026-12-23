/-
Bicollared spheres in the standard handlebodies bound balls.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Schoenflies.Bounded

/-!
# Spheres in handlebodies

The complement of the interior of the standard handlebody `Manifold3.handlebody g ⊆ ℂ × ℝ` is
connected and unbounded: it is the union of the two closed half-spaces below and above the
handlebody, the outer region and the `g` solid cylinders through the holes, all connected and
chained together.  So a ball of `ℂ × ℝ` whose boundary sphere lies in the handlebody lies in the
handlebody.  By the generalized Schoenflies theorem every bicollared sphere of three-space bounds
a ball, and by invariance of domain the bicollar of a sphere of the handlebody lies in its
interior; hence every bicollared sphere of a standard handlebody bounds a ball in the handlebody.
In genus zero and one this gives the closed three-ball and the solid torus.

The statements are written out for the unit sphere and the closed unit ball of an arbitrary real
normed space `E` of dimension three, without reference to a definition of irreducibility.

## Main results

* `Manifold3.isPreconnected_compl_interior_handlebody`,
  `Manifold3.not_isCompact_compl_interior_handlebody`: the complement of the interior.
* `Manifold3.exists_ball_of_bicollar_handlebody`: bicollared spheres of the standard handlebody
  of genus `g` bound balls in it.
* `Manifold3.exists_ball_of_bicollar_solidTorus`, `Manifold3.exists_ball_of_bicollar_closedBall`:
  the same for the solid torus `closedBall 0 1 × Circle` and for the closed unit ball.
-/

open Set Metric Topology

namespace Manifold3

/-- In a real normed space of dimension at least two, the complement of an open ball about the
origin is preconnected. -/
theorem isPreconnected_setOf_le_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : 1 < Module.rank ℝ F) (r : ℝ) : IsPreconnected {x : F | r ≤ ‖x‖} := by
  rcases le_or_gt r 0 with hr | hr
  · have : {x : F | r ≤ ‖x‖} = univ := eq_univ_of_forall fun x => hr.trans (norm_nonneg x)
    rw [this]
    exact isPreconnected_univ
  · have hp : IsPreconnected (sphere (0 : F) 1 ×ˢ Ici r) :=
      (isPreconnected_sphere h 0 1).prod isPreconnected_Ici
    have him : {x : F | r ≤ ‖x‖} = (fun p : F × ℝ => p.2 • p.1) '' (sphere (0 : F) 1 ×ˢ Ici r) := by
      ext x
      constructor
      · intro hx
        have hx0 : 0 < ‖x‖ := hr.trans_le hx
        refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
        · simp [norm_smul, hx0.ne']
        · simp [smul_smul, hx0.ne']
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
        have hs' : ‖s‖ = 1 := by simpa using hs
        have ht' : r ≤ t := ht
        change r ≤ ‖t • s‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le ht'), hs', mul_one]
        exact ht'
    rw [him]
    exact hp.image _ (by fun_prop)

/-- A point of `ℂ × ℝ` lies outside the interior of the standard handlebody exactly when it is
not above the open interval or its first coordinate is far from the origin or close to the
centre of a hole. -/
theorem mem_compl_interior_handlebody_iff (g : ℕ) (p : ℂ × ℝ) :
    p ∈ (interior (handlebody g))ᶜ ↔
      p.2 ≤ 0 ∨ 1 ≤ p.2 ∨ (g : ℝ) + 1 ≤ ‖p.1‖ ∨ ∃ k : ℕ, k < g ∧ ‖p.1 - k‖ ≤ 1 / 4 := by
  rw [interior_handlebody, interior_discWithHoles]
  simp only [mem_compl_iff, mem_prod, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt, not_forall]
  constructor
  · rintro ((h | ⟨k, hk, hk'⟩) | h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, hk'⟩))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h | ⟨k, hk, hk'⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, hk, hk'⟩)

/-- The complement of the interior of the standard handlebody is preconnected. -/
theorem isPreconnected_compl_interior_handlebody (g : ℕ) :
    IsPreconnected (interior (handlebody g))ᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hb : ‖(((g : ℝ) + 1 : ℝ) : ℂ)‖ = (g : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlow : IsPreconnected ((univ : Set ℂ) ×ˢ Iic (0 : ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Iic
  have hhigh : IsPreconnected ((univ : Set ℂ) ×ˢ Ici (1 : ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ici
  have hout : IsPreconnected ({z : ℂ | (g : ℝ) + 1 ≤ ‖z‖} ×ˢ (univ : Set ℝ)) :=
    (isPreconnected_setOf_le_norm hrank _).prod isPreconnected_univ
  have hcyl : ∀ k : ℕ, IsPreconnected (closedBall (k : ℂ) (1 / 4) ×ˢ (univ : Set ℝ)) := fun k =>
    ((convex_closedBall (k : ℂ) (1 / 4)).isPreconnected).prod isPreconnected_univ
  refine isPreconnected_of_forall ((((g : ℝ) + 1 : ℝ) : ℂ), (0 : ℝ)) fun y hy => ?_
  rw [mem_compl_interior_handlebody_iff] at hy
  rcases hy with h | h | h | ⟨k, hk, hk'⟩
  · refine ⟨_, fun p hp => ?_, ?_, ?_, hlow⟩
    · rw [mem_compl_interior_handlebody_iff]
      exact Or.inl hp.2
    · exact ⟨mem_univ _, le_refl (0 : ℝ)⟩
    · exact ⟨mem_univ _, h⟩
  · have hu := hhigh.union ((((g : ℝ) + 1 : ℝ) : ℂ), (1 : ℝ))
      (mk_mem_prod (mem_univ _) (show (1 : ℝ) ∈ Ici (1 : ℝ) from self_mem_Ici))
      (mk_mem_prod (show (((g : ℝ) + 1 : ℝ) : ℂ) ∈ {z : ℂ | (g : ℝ) + 1 ≤ ‖z‖} from hb.ge)
        (mem_univ _)) hout
    refine ⟨_, fun p hp => ?_, ?_, ?_, hu⟩
    · rw [mem_compl_interior_handlebody_iff]
      rcases hp with hp | hp
      · exact Or.inr (Or.inl hp.2)
      · exact Or.inr (Or.inr (Or.inl hp.1))
    · exact Or.inr ⟨hb.ge, mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, h⟩
  · refine ⟨_, fun p hp => ?_, ?_, ?_, hout⟩
    · rw [mem_compl_interior_handlebody_iff]
      exact Or.inr (Or.inr (Or.inl hp.1))
    · exact ⟨hb.ge, mem_univ _⟩
    · exact ⟨h, mem_univ _⟩
  · have hu := (hcyl k).union ((k : ℂ), (0 : ℝ))
      (mk_mem_prod (mem_closedBall_self (by norm_num)) (mem_univ _))
      (mk_mem_prod (mem_univ _) (show (0 : ℝ) ∈ Iic (0 : ℝ) from self_mem_Iic)) hlow
    refine ⟨_, fun p hp => ?_, ?_, ?_, hu⟩
    · rw [mem_compl_interior_handlebody_iff]
      rcases hp with hp | hp
      · refine Or.inr (Or.inr (Or.inr ⟨k, hk, ?_⟩))
        have := hp.1
        rwa [mem_closedBall, dist_eq_norm] at this
      · exact Or.inl hp.2
    · exact Or.inr ⟨mem_univ _, le_refl (0 : ℝ)⟩
    · refine Or.inl ⟨?_, mem_univ _⟩
      rw [mem_closedBall, dist_eq_norm]
      exact hk'

/-- The complement of the interior of the standard handlebody is not compact: it contains the
whole half-space below the handlebody. -/
theorem not_isCompact_compl_interior_handlebody (g : ℕ) :
    ¬ IsCompact (interior (handlebody g))ᶜ := by
  intro hc
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hmem : ((0 : ℂ), -(|R| + 1)) ∈ (interior (handlebody g))ᶜ := by
    rw [mem_compl_interior_handlebody_iff]
    left
    change -(|R| + 1) ≤ 0
    linarith [abs_nonneg R]
  have h1 := hR _ hmem
  have h2 : |R| + 1 ≤ ‖((0 : ℂ), -(|R| + 1))‖ := by
    rw [Prod.norm_def]
    refine le_max_of_le_right ?_
    change |R| + 1 ≤ ‖-(|R| + 1)‖
    rw [norm_neg, Real.norm_of_nonneg (by linarith [abs_nonneg R])]
  linarith [le_abs_self R]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A real normed space of dimension three is homeomorphic to `ℂ × ℝ`. -/
theorem nonempty_homeomorph_complex_prod_real (hE : Module.finrank ℝ E = 3) :
    Nonempty (E ≃ₜ ℂ × ℝ) :=
  ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (hE.trans finrank_complex_prod_real.symm)).toHomeomorph⟩

/-- Every bicollared sphere of the standard handlebody of genus `g` bounds a ball in the
handlebody. -/
theorem exists_ball_of_bicollar_handlebody (hE : Module.finrank ℝ E = 3) (g : ℕ)
    {c : sphere (0 : E) 1 × ℝ → handlebody g} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → handlebody g, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧ f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨e⟩ := nonempty_homeomorph_complex_prod_real hE
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]
    norm_num
  exact forall_bicollar_exists_ball_subset (hE.trans finrank_complex_prod_real.symm)
    (fun _ => ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩)
    (isPreconnected_compl_interior_handlebody g) (not_isCompact_compl_interior_handlebody g)
    (forall_bicollar_exists_ball_of_homeomorph e
      fun _ hc' => Schoenflies.exists_ball_of_bicollar hrank hc') c hc

/-- Every bicollared sphere of the solid torus `closedBall 0 1 × Circle` bounds a ball in the
solid torus. -/
theorem exists_ball_of_bicollar_solidTorus (hE : Module.finrank ℝ E = 3)
    {c : sphere (0 : E) 1 × ℝ → closedBall (0 : ℂ) 1 × Circle} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → closedBall (0 : ℂ) 1 × Circle, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧ f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨e, -⟩ := exists_homeomorph_handlebody_one
  exact forall_bicollar_exists_ball_of_homeomorph e
    (fun _ hc' => exists_ball_of_bicollar_handlebody hE 1 hc') c hc

/-- Every bicollared sphere of the closed unit ball of Euclidean three-space bounds a ball in
it. -/
theorem exists_ball_of_bicollar_closedBall (hE : Module.finrank ℝ E = 3)
    {c : sphere (0 : E) 1 × ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : E) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧ f '' {x | ‖(x : E)‖ = 1} = range fun s => c (s, 0) := by
  obtain ⟨e, -⟩ := exists_homeomorph_handlebody_zero
  exact forall_bicollar_exists_ball_of_homeomorph e
    (fun _ hc' => exists_ball_of_bicollar_handlebody hE 0 hc') c hc

end Manifold3
