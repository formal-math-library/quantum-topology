import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Linearisation

/-!
# Deforming framed embeddings of discs into discs to rectilinear ones

In three steps, with a time which may depend on the parameter, a family of framed embeddings of
discs into discs is deformed to a rectilinear one with the same centres: the discs are scaled to
small radii, linearised at their centres, and the linear maps are pulled back along the homotopies
of framings to multiples of the identity.

## Main definitions

* `Canon.BallDiscs.scaled`, `Canon.BallDiscs.linearised`, `Canon.BallDiscs.straightened`
* `Canon.BallDiscs.radiiMoved`, the deformation of a rectilinear family to its small radii
-/

open CategoryTheory Set Metric
open scoped unitInterval

namespace Canon.BallDiscs

variable {n l l' : ℕ} {X Y : SegalGamma}

/-- The matrix of a linear map of Euclidean space applied to a basis vector gives its column. -/
theorem toEuclideanCLM_single (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A (EuclideanSpace.single a 1) =
      ∑ b, A b a • EuclideanSpace.single b 1 := by
  refine PiLp.ext fun k ↦ ?_
  simp [Matrix.ofLp_toEuclideanCLM, Pi.single_apply]

theorem injective_toEuclideanCLM {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) := by
  refine Function.LeftInverse.injective
    (g := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A⁻¹) fun x ↦ ?_
  rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul A (Ne.isUnit hA), map_one,
    one_apply_eq_self]

/-- The derivative of a framed embedding into the disc is given by its matrix at time `1`. -/
theorem fibreDeriv_eq_toEuclideanCLM (j : FramedEmbeddingFamily (unitBallManifold n) 1 l)
    (x : Disc n)
    (s : TopologicalSimplex l) :
    Bordism.fibreDeriv (discExtend fun x s ↦ (j.toFun (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)))
      (x.1, s) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        (j.homotopy ((((0 : Fin 1), x), s), 1)) := by
  refine ContinuousLinearMap.coe_inj.1
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun a ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact (j.homotopy_one (0 : Fin 1) x s a).trans (toEuclideanCLM_single _ a).symm

section Near

variable (d : Family n X Y l)
  (L : ∀ i, d.map.toFun i ≠ none → EuclideanSpace ℝ (Fin n) × TopologicalSimplex l →
    EuclideanSpace ℝ (Fin n))
  (Γ : ∀ i, d.map.toFun i ≠ none →
    C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ))
  (hL : ∀ i h, Bordism.IsSmoothAlongFibres (L i h) (ball 0 1 ×ˢ univ))
  (hroom : ∀ i h (x : Disc n) s, ‖L i h (x.1, s)‖ < room d.map (fun j ↦ centre d j s) i)
  (hinj : ∀ i h s, InjOn (fun e ↦ L i h (e, s)) (ball 0 1))
  (hdet : ∀ i h q, (Γ i h q).det ≠ 0) (h0 : ∀ i h p, Γ i h (p, 0) = 1)
  (h1 : ∀ i h (x : Disc n) s, HasFDerivAt (fun e ↦ L i h (e, s))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Γ i h ((((0 : Fin 1), x), s), 1))) x.1)

include hroom in
theorem mem_ball_centre_add (i : Fin X.card) (h : d.map.toFun i ≠ none) (x : Disc n)
    (s : TopologicalSimplex l) : centre d i s + L i h (x.1, s) ∈ (unitBallManifold n).carrier := by
  refine mem_ball_zero_iff.2 ?_
  have h₁ := norm_add_le (centre d i s) (L i h (x.1, s))
  have h₂ := room_le_one_sub_norm d.map (fun j ↦ centre d j s) i
  linarith [hroom i h x s]

/-- The family with the centres of `d` and given small embeddings round them. -/
noncomputable def near : Family n X Y l where
  map := d.map
  disc i h :=
    { toFun := fun _ x s ↦ ⟨centre d i s + L i h (x.1, s), mem_ball_centre_add d L hroom i h x s⟩
      homotopy := Γ i h
      smooth := fun _ ↦ by
        have hadd : Bordism.IsSmoothAlongFibres
            (fun q : EuclideanSpace ℝ (Fin n) × TopologicalSimplex l ↦ centre d i q.2 + q.1) univ :=
          Bordism.IsSmoothAlongFibres.of_contDiff_param
            (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 + p.1)
            (by fun_prop) (centre d i).continuous _
        refine (hadd.comp (hL i h) (isOpen_ball.prod isOpen_univ) isOpen_univ
          fun _ _ ↦ mem_univ _).congr (isOpen_ball.prod isOpen_univ) fun q hq ↦ ?_
        exact dif_pos hq.1
      injective := fun s a b he ↦ by
        obtain ⟨_, x⟩ := a
        obtain ⟨_, y⟩ := b
        exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext (hinj i h s x.2 y.2
          (add_left_cancel (congrArg Subtype.val he))))
      det_ne_zero := hdet i h
      homotopy_zero := h0 i h
      homotopy_one := fun k x s a ↦ by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        have hev : (fun e ↦ discExtend (fun (x : Disc n) (s : TopologicalSimplex l) ↦
            centre d i s + L i h (x.1, s)) (e, s)) =ᶠ[nhds x.1]
              fun e ↦ centre d i s + L i h (e, s) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ dif_pos he
        refine Eq.trans ?_ (toEuclideanCLM_single (Γ i h ((((0 : Fin 1), x), s), 1)) a)
        rw [Bordism.fibreDeriv, (((h1 i h x s).const_add _).congr_of_eventuallyEq hev).fderiv] }
  inside _ _ _ _ _ _ := trivial
  disjoint i i' h h' hne he x y s heq := by
    have heq' : centre d i s + L i h (x.1, s) = centre d i' s + L i' h' (y.1, s) :=
      congrArg Subtype.val heq
    have h₁ : dist (centre d i s) (centre d i' s) ≤ ‖L i h (x.1, s)‖ + ‖L i' h' (y.1, s)‖ :=
      calc dist (centre d i s) (centre d i' s)
          ≤ dist (centre d i s) (centre d i s + L i h (x.1, s)) +
            dist (centre d i s + L i h (x.1, s)) (centre d i' s) := dist_triangle _ _ _
        _ = _ := by rw [dist_self_add_right, heq', dist_self_add_left]
    linarith [hroom i h x s, hroom i' h' y s,
      room_add_room_le d.map (fun j ↦ centre d j s) hne he]

end Near

/-- The scaling of each disc about its centre by a positive function at most `1`. -/
noncomputable def scaling (n : ℕ) (X : SegalGamma) (ρ : Fin X.card → C(TopologicalSimplex l, ℝ))
    (h₀ : ∀ i s, 0 < ρ i s) (h₁ : ∀ i s, ρ i s ≤ 1) (hn : n = 0 → ∀ i, ρ i =
        ContinuousMap.const _ 1) :
    RectilinearFamily n X X l where
  map := 𝟙 X
  centre _ := ContinuousMap.const _ 0
  radius := ρ
  radius_pos := h₀
  inside i s _ := by simpa using h₁ i s
  separated i j _ hij _ h := absurd (Option.some_injective _ h) hij
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero := hn

/-- The small radius is at most `1`. -/
theorem smallRadius_le_one (d : Family n X Y l) (i : Fin X.card) (s : TopologicalSimplex l) :
    smallRadius d i s ≤ 1 := by
  by_cases h : d.map.toFun i = none
  · simp [smallRadius, h]
  · exact (smallRadius_le_room d i h s).trans ((room_le_one_sub_norm _ _ i).trans
      (sub_le_self _ (norm_nonneg _)))

/-- The radius after scaling for the time `τ` towards the small one. -/
noncomputable def scaleRadius (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ 1 - (τ s : ℝ) * (1 - smallRadius d i s), by fun_prop⟩

/-- The scaling for the time `τ` towards the small radii. -/
noncomputable def scalingTo (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    RectilinearFamily n X X l :=
  scaling n X (scaleRadius d τ)
    (fun i s ↦ show 0 < 1 - (τ s : ℝ) * (1 - smallRadius d i s) by
      nlinarith [smallRadius_pos d i s, smallRadius_le_one d i s, (τ s).2.1, (τ s).2.2])
    (fun i s ↦ show 1 - (τ s : ℝ) * (1 - smallRadius d i s) ≤ 1 by
      nlinarith [smallRadius_le_one d i s, (τ s).2.1])
    fun hn i ↦ ContinuousMap.ext fun s ↦ by
      show 1 - (τ s : ℝ) * (1 - smallRadius d i s) = 1
      rw [show smallRadius d i s = 1 from
        congrArg (fun g : C(_, ℝ) ↦ g s) ((toRectilinear d).radius_of_dim_zero hn i)]
      ring

/-- The discs scaled about their centres for the time `τ` towards the small radii. -/
noncomputable def scaled (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) : Family n X Y l :=
  d.precomp (scalingTo d τ)

theorem map_scaled (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    (scaled d τ).map = d.map :=
  Category.id_comp _

theorem scaled_zero (d : Family n X Y l) : scaled d (ContinuousMap.const _ 0) = d := by
  refine (congrArg d.precomp ?_).trans d.precomp_id
  refine RectilinearFamily.ext rfl rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  simp [scalingTo, scaling, scaleRadius, RectilinearFamily.id]

/-- A point of the disc scaled by the small radius. -/
noncomputable def smallPoint (d : Family n X Y l) (i : Fin X.card) (x : Disc n)
    (s : TopologicalSimplex l) : Disc n :=
  ⟨smallRadius d i s • x.1, Bordism.smul_mem_unitBall x.2
    ⟨smallRadius d i s, (smallRadius_pos d i s).le, smallRadius_le_one d i s⟩⟩

/-- The matrices of the homotopy of framings of a disc with small radius. -/
noncomputable def smallHomotopy (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) :
    C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun q ↦ smallRadius d i q.1.2 ^ (q.2 : ℝ) •
      (d.disc i h).homotopy ((((0 : Fin 1), smallPoint d i q.1.1.2 q.1.2), q.1.2), q.2), by
    refine (((smallRadius d i).continuous.comp (by fun_prop)).rpow (by fun_prop)
      fun q ↦ Or.inl (smallRadius_pos d i _).ne').smul ((d.disc i h).homotopy.continuous.comp ?_)
    unfold smallPoint
    fun_prop⟩

theorem det_smallHomotopy_ne_zero (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (q : ((Fin 1 × Disc n) × TopologicalSimplex l) × I) : (smallHomotopy d i h q).det ≠ 0 := by
  simp only [smallHomotopy, ContinuousMap.coe_mk, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (smallRadius_pos d i _) _).ne')
    ((d.disc i h).det_ne_zero _)

/-- The disc `i` with small radius, extended by zero. -/
noncomputable def smallMap (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none) :
    EuclideanSpace ℝ (Fin n) × TopologicalSimplex l → EuclideanSpace ℝ (Fin n) :=
  discExtend fun x s ↦
    ((d.disc i h).toFun (0 : Fin 1) (smallPoint d i x s) s : EuclideanSpace ℝ (Fin n))

theorem embed_scaling (ρ : Fin X.card → C(TopologicalSimplex l, ℝ)) (h₀ h₁ hn)
    (i : Fin X.card) (x : Disc n) (s : TopologicalSimplex l) (hf) :
    (((scaling n X ρ h₀ h₁ hn).single i).embed hf (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)) =
      ρ i s • x.1 :=
  zero_add _

/-- The scaled disc at time `1` is the one with small radius. -/
theorem scaled_one_disc (d : Family n X Y l) (i : Fin X.card)
    (h : (scaled d (ContinuousMap.const _ 1)).map.toFun i ≠ none) (h' : d.map.toFun i ≠ none)
    (x : Disc n) (s : TopologicalSimplex l) :
    (((scaled d (ContinuousMap.const _ 1)).disc i h).toFun (0 : Fin 1) x s
        : EuclideanSpace ℝ (Fin n)) =
        ((d.disc i h').toFun (0 : Fin 1) (smallPoint d i x s) s : EuclideanSpace ℝ (Fin n)) ∧
      ∀ t : I, ((scaled d (ContinuousMap.const _ 1)).disc i h).homotopy
        ((((0 : Fin 1), x), s), t) = smallHomotopy d i h' ((((0 : Fin 1), x), s), t) := by
  have hρ : scaleRadius d (ContinuousMap.const _ 1) i = smallRadius d i := by
    ext s; simp [scaleRadius]
  have hp : ∀ {ρ : Fin X.card → C(TopologicalSimplex l, ℝ)} {h₀ h₁ hn}, ρ i = smallRadius d i →
      ∀ hf, ((scaling n X ρ h₀ h₁ hn).single i).embed hf (0 : Fin 1) x s = smallPoint d i x s :=
    fun {ρ h₀ h₁ hn} he hf ↦ Subtype.ext ((embed_scaling ρ h₀ h₁ hn i x s hf).trans (by
      rw [he]; rfl))
  refine ⟨congrArg (fun p ↦ ((d.disc i h').toFun (0 : Fin 1) p s : EuclideanSpace ℝ (Fin n)))
    (hp hρ _), fun t ↦ ?_⟩
  show scaleRadius d (ContinuousMap.const _ 1) i s ^ (t : ℝ) • (d.disc i h').homotopy _ = _
  rw [hρ]
  exact congrArg (fun p ↦ smallRadius d i s ^ (t : ℝ) •
    (d.disc i h').homotopy ((((0 : Fin 1), p), s), t)) (hp hρ _)

theorem isSmoothAlongFibres_smallMap (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) :
    Bordism.IsSmoothAlongFibres (smallMap d i h) (ball 0 1 ×ˢ univ) := by
  have h' : (scaled d (ContinuousMap.const _ 1)).map.toFun i ≠ none := by rwa [map_scaled]
  exact (((scaled d (ContinuousMap.const _ 1)).disc i h').smooth (0 : Fin 1)).congr
    (isOpen_ball.prod isOpen_univ) fun q hq ↦ ((discExtend_coe _ ⟨q.1, hq.1⟩ q.2).trans
      ((scaled_one_disc d i h' h ⟨q.1, hq.1⟩ q.2).1.symm.trans
        (discExtend_coe (fun x s ↦ (((scaled d (ContinuousMap.const _ 1)).disc i h').toFun
          (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n))) ⟨q.1, hq.1⟩ q.2).symm))

theorem injOn_smallMap (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) : InjOn (fun e ↦ smallMap d i h (e, s)) (ball 0 1) := by
  intro x hx y hy he
  simp only [smallMap, discExtend, dif_pos hx, dif_pos hy] at he
  have h₁ := congrArg Prod.snd ((d.disc i h).injective s
    (a₁ := ((0 : Fin 1), smallPoint d i ⟨x, hx⟩ s)) (a₂ := ((0 : Fin 1), smallPoint d i ⟨y, hy⟩ s))
    (Subtype.ext he))
  exact smul_right_injective _ (smallRadius_pos d i s).ne' (congrArg Subtype.val h₁)

theorem fibreDeriv_smallMap (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (x : Disc n) (s : TopologicalSimplex l) :
    Bordism.fibreDeriv (smallMap d i h) (x.1, s) = Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      (smallHomotopy d i h ((((0 : Fin 1), x), s), 1)) := by
  have h' : (scaled d (ContinuousMap.const _ 1)).map.toFun i ≠ none := by rwa [map_scaled]
  rw [← (scaled_one_disc d i h' h x s).2 1, ← fibreDeriv_eq_toEuclideanCLM, Bordism.fibreDeriv,
    Bordism.fibreDeriv]
  refine Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds x.2) fun e he ↦ ?_)
  exact (discExtend_coe _ ⟨e, he⟩ s).trans ((scaled_one_disc d i h' h ⟨e, he⟩ s).1.symm.trans
    (discExtend_coe (fun x s ↦ (((scaled d (ContinuousMap.const _ 1)).disc i h').toFun
      (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n))) ⟨e, he⟩ s).symm)

theorem norm_toEuclideanCLM_smallRadius_smul_lt (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) (y : Disc n) (hy : ‖y.1‖ ≤ 1 / 2)
    (t : I) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        (smallRadius d i s • (d.disc i h).homotopy ((((0 : Fin 1), y), s), t))‖ <
      room d.map (fun j ↦ centre d j s) i := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (smallRadius_pos d i s)]
  exact (mul_le_mul_of_nonneg_left (le_frameBound d i h s y hy t)
    (smallRadius_pos d i s).le).trans_lt (smallRadius_mul_frameBound_lt d i h s)

theorem norm_fibreDeriv_smallMap_lt (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    ‖Bordism.fibreDeriv (smallMap d i h) (x.1, s)‖ < room d.map (fun j ↦ centre d j s) i := by
  rw [fibreDeriv_smallMap]
  have hy : ‖(smallPoint d i x s).1‖ ≤ 1 / 2 :=
    norm_smallRadius_smul_le d i h s x (smallRadius_pos d i s).le le_rfl
  have he : smallHomotopy d i h ((((0 : Fin 1), x), s), 1) =
      smallRadius d i s • (d.disc i h).homotopy ((((0 : Fin 1), smallPoint d i x s), s), 1) := by
    show smallRadius d i s ^ (1 : ℝ) •
      (d.disc i h).homotopy ((((0 : Fin 1), smallPoint d i x s), s), 1) = _
    rw [Real.rpow_one]
  rw [he]
  exact norm_toEuclideanCLM_smallRadius_smul_lt d i h s (smallPoint d i x s) hy 1

/-- The step of linearisation at time `τ`. -/
noncomputable def linearStep (τ : C(TopologicalSimplex l, I)) :
    C(TopologicalSimplex l, I × TopologicalSimplex l) :=
  ⟨fun s ↦ (σ (τ s), s), by fun_prop⟩

/-- The homotopy of framings of the linearisation at time `τ`. -/
noncomputable def linearHomotopy (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) :
    C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) :=
  (smallHomotopy d i h).comp ⟨fun q ↦ (((q.1.1.1, ⟨(σ (τ q.1.2) : ℝ) • q.1.1.2.1,
    Bordism.smul_mem_unitBall q.1.1.2.2 _⟩), q.1.2), q.2), by fun_prop⟩

theorem hasFDerivAt_linear (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    HasFDerivAt (fun e ↦ Bordism.linearisation (smallMap d i h) (e, linearStep τ s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
        (linearHomotopy d τ i h ((((0 : Fin 1), x), s), 1))) x.1 := by
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      (linearHomotopy d τ i h ((((0 : Fin 1), x), s), 1)) =
    Bordism.fibreDeriv (smallMap d i h) ((σ (τ s) : ℝ) • x.1, s) from
      (fibreDeriv_smallMap d i h ⟨_, Bordism.smul_mem_unitBall x.2 (σ (τ s))⟩ s).symm]
  exact (isSmoothAlongFibres_smallMap d i h).hasFDerivAt_linearisation x.2 (σ (τ s)) s

theorem norm_linear_lt (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    ‖Bordism.linearisation (smallMap d i h) (x.1, linearStep τ s)‖ <
      room d.map (fun j ↦ centre d j s) i := by
  have hd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, HasFDerivWithinAt
      (fun e ↦ Bordism.linearisation (smallMap d i h) (e, linearStep τ s))
      (Bordism.fibreDeriv (smallMap d i h) ((σ (τ s) : ℝ) • y, s)) (ball 0 1) y := fun y hy ↦
    ((isSmoothAlongFibres_smallMap d i h).hasFDerivAt_linearisation hy _ s).hasFDerivWithinAt
  have hb := (convex_ball (0 : EuclideanSpace ℝ (Fin n))
      1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd (fun y hy ↦ (norm_fibreDeriv_smallMap_lt d i h
      ⟨_, Bordism.smul_mem_unitBall hy (σ (τ s))⟩ s).le) (mem_ball_self one_pos) x.2
  have h0 : Bordism.linearisation (smallMap d i h) ((0 : EuclideanSpace ℝ (Fin n)),
      linearStep τ s) = 0 := by
    by_cases hσ : ((linearStep τ s).1 : ℝ) = 0
    · simp [Bordism.linearisation, hσ]
    · simp [Bordism.linearisation, hσ, smul_zero]
  rw [h0, sub_zero, sub_zero] at hb
  have := room_centre_pos d i h s
  nlinarith [mem_ball_zero_iff.1 x.2, norm_nonneg x.1]

/-- The discs with small radii linearised at their centres for the time `τ`. -/
noncomputable def linearised (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    Family n X Y l :=
  near d (fun i h q ↦ Bordism.linearisation (smallMap d i h) (q.1, linearStep τ q.2))
    (fun i h ↦ linearHomotopy d τ i h)
    (fun i h ↦ ((isSmoothAlongFibres_smallMap d i h).linearisation.pullback
      (linearStep τ).continuous).mono fun _ hq ↦ ⟨hq.1, mem_univ _⟩)
    (fun i h x s ↦ norm_linear_lt d τ i h x s)
    (fun i h s ↦ Bordism.injOn_linearisation (injOn_smallMap d i h s)
      (by
        rw [show ((0 : EuclideanSpace ℝ (Fin n)), s) =
          ((⟨0, mem_ball_self one_pos⟩ : Disc n).1, s) from rfl, fibreDeriv_smallMap]
        exact injective_toEuclideanCLM (det_smallHomotopy_ne_zero d i h _)) (σ (τ s)))
    (fun i h q ↦ det_smallHomotopy_ne_zero d i h _)
    (fun i h p ↦ by
      simp [linearHomotopy, smallHomotopy, FramedEmbeddingFamily.homotopy_zero])
    fun i h x s ↦ hasFDerivAt_linear d τ i h x s

/-- The matrices of a disc with small radius at its centre, with times shortened at time `τ`. -/
noncomputable def straightHomotopy (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) :
    C(((Fin 1 × Disc n) × TopologicalSimplex l) × I, Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun q ↦ smallRadius d i q.1.2 ^ (q.2 : ℝ) • (d.disc i h).homotopy
      ((((0 : Fin 1), ⟨0, mem_ball_self one_pos⟩), q.1.2), σ (τ q.1.2) * q.2), by
    refine (((smallRadius d i).continuous.comp (by fun_prop)).rpow (by fun_prop)
      fun q ↦ Or.inl (smallRadius_pos d i _).ne').smul ((d.disc i h).homotopy.continuous.comp ?_)
    fun_prop⟩

/-- The linear map round the centre `i` at time `τ` of the straightening. -/
noncomputable def straightMap (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) (s : TopologicalSimplex l) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (smallRadius d i s • (d.disc i h).homotopy
    ((((0 : Fin 1), ⟨0, mem_ball_self one_pos⟩), s), σ (τ s)))

theorem straightHomotopy_one (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      (straightHomotopy d τ i h ((((0 : Fin 1), x), s), 1)) = straightMap d τ i h s := by
  simp [straightHomotopy, straightMap]

theorem continuous_straightMap (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) : Continuous (straightMap d τ i h) :=
  (LinearMap.continuous_of_finiteDimensional
    { toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A
      map_add' := map_add _
      map_smul' := fun r A ↦ map_smul _ r A }).comp
    ((smallRadius d i).continuous.smul ((d.disc i h).homotopy.continuous.comp (by fun_prop)))

theorem det_straightHomotopy_ne_zero (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (q : ((Fin 1 × Disc n) × TopologicalSimplex l) × I) :
    (straightHomotopy d τ i h q).det ≠ 0 := by
  simp only [straightHomotopy, ContinuousMap.coe_mk, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (smallRadius_pos d i _) _).ne')
    ((d.disc i h).det_ne_zero _)

theorem norm_straightMap_apply_lt (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    ‖straightMap d τ i h s x.1‖ < room d.map (fun j ↦ centre d j s) i := by
  refine ((straightMap d τ i h s).le_opNorm x.1).trans_lt (lt_of_le_of_lt
    (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 x.2).le) ?_)
  exact norm_toEuclideanCLM_smallRadius_smul_lt d i h s ⟨0, mem_ball_self one_pos⟩ (by simp) _

/-- The linearised discs straightened along the homotopies of framings for the time `τ`. -/
noncomputable def straightened (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    Family n X Y l :=
  near d (fun i h q ↦ straightMap d τ i h q.2 q.1) (fun i h ↦ straightHomotopy d τ i h)
    (fun i h ↦ Bordism.IsSmoothAlongFibres.of_contDiff_param
      (g := fun p : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ p.2 p.1) (by fun_prop)
      (continuous_straightMap d τ i h) _)
    (fun i h x s ↦ norm_straightMap_apply_lt d τ i h x s)
    (fun i h s ↦ (by
      rw [← straightHomotopy_one d τ i h ⟨0, mem_ball_self one_pos⟩ s]
      exact injective_toEuclideanCLM (det_straightHomotopy_ne_zero d τ i h _) :
        Function.Injective (straightMap d τ i h s)).injOn)
    (fun i h q ↦ det_straightHomotopy_ne_zero d τ i h q)
    (fun i h p ↦ by simp [straightHomotopy, FramedEmbeddingFamily.homotopy_zero])
    fun i h x s ↦ by
      rw [straightHomotopy_one]
      exact (straightMap d τ i h s).hasFDerivAt

/-- A rectilinear family with its radii moved linearly towards given ones. -/
noncomputable def radiiMoved (f g : RectilinearFamily n X Y l) (hm : g.map = f.map)
    (hc : g.centre = f.centre) (τ : C(TopologicalSimplex l, I)) : RectilinearFamily n X Y l where
  map := f.map
  centre := f.centre
  radius i := ⟨fun s ↦ (1 - (τ s : ℝ)) * f.radius i s + (τ s : ℝ) * g.radius i s, by fun_prop⟩
  radius_pos i s := by
    have h₁ := f.radius_pos i s
    have h₂ := g.radius_pos i s
    rcases (τ s).2.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (τ s).2.2) h₁.le) (mul_pos h h₂)
    · simpa [← h] using h₁
  inside i s h := by
    have h₁ := f.inside i s h
    have h₂ := g.inside i s (by rwa [hm])
    rw [hc] at h₂
    simp only [ContinuousMap.coe_mk]
    nlinarith [(τ s).2.1, (τ s).2.2]
  separated i j s hne h he := by
    have h₁ := f.separated i j s hne h he
    have h₂ := g.separated i j s hne (by rwa [hm]) (by rwa [hm])
    rw [hc] at h₂
    simp only [ContinuousMap.coe_mk]
    nlinarith [(τ s).2.1, (τ s).2.2]
  centre_of_none := f.centre_of_none
  radius_of_none i h := ContinuousMap.ext fun s ↦ by
    simp [f.radius_of_none i h, g.radius_of_none i (by rwa [hm])]
  radius_of_dim_zero hn i := ContinuousMap.ext fun s ↦ by
    simp [f.radius_of_dim_zero hn i, g.radius_of_dim_zero hn i]

end Canon.BallDiscs
