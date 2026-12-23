import Canon.AlgebraicTopology.Spectrum.LEC
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace CoordinateFree.RotationModel

section Continuity

/-- Continuity on `X × Y`, `X` locally compact, `Y` with the colimit topology of maps
`fᵢ : Yᵢ → Y` covering `Y`, is checked on each `X × Yᵢ`. -/
theorem continuous_prod_iSup {ι : Type*} {Y₀ : ι → Type*} [T : ∀ i, TopologicalSpace (Y₀ i)]
    {Y X Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (tZ : TopologicalSpace Z)
    (f : ∀ i, Y₀ i → Y) (hf : ∀ y, ∃ i p, f i p = y) (g : X → Y → Z)
    (hg : ∀ i, Continuous fun q : X × Y₀ i => g q.1 (f i q.2)) :
    @Continuous (X × Y) Z
      (@instTopologicalSpaceProd X Y _ (⨆ i, TopologicalSpace.coinduced (f i) (T i))) tZ
      fun q => g q.1 q.2 := by
  let tY : TopologicalSpace Y := ⨆ i, TopologicalSpace.coinduced (f i) (T i)
  have hs : ∀ y, Continuous fun x => g x y := fun y => by
    obtain ⟨i, p, rfl⟩ := hf y
    exact (hg i).comp (Continuous.prodMk continuous_id continuous_const)
  let G : Y → C(X, Z) := fun y => ⟨fun x => g x y, hs y⟩
  have hG : Continuous G := continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ((hg i).comp continuous_swap))
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

/-- A linear map out of a finite-dimensional space is continuous into the colimit topology: it
factors through its finite-dimensional range. -/
theorem continuous_colim_of_linear {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Ψ : E →ₗ[ℝ] F) {G : X → E} (hG : Continuous G) :
    @Continuous X F _ (colimitTopology F) fun q => Ψ (G q) := by
  let W := LinearMap.range Ψ
  have hW : @Continuous W F _ (colimitTopology F) (↑) :=
    continuous_iSup_rng (i := ⟨W, inferInstance⟩) continuous_coinduced_rng
  exact @Continuous.comp X W F _ _ (colimitTopology F) _ _ hW
    (Ψ.rangeRestrict.continuous_of_finiteDimensional.comp hG)

/-- A family of linear isometries is continuous into `J(E, F)` when it is jointly continuous for
the colimit topologies. -/
theorem continuous_linearIsometrySpace {E F X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace X]
    (G : X → LinearIsometrySpace E F)
    (h : @Continuous (X × E) F (@instTopologicalSpaceProd X E _ (colimitTopology E))
      (colimitTopology F) fun q => G q.1 q.2) : Continuous G :=
  continuous_induced_rng.2 (@ContinuousMap.continuous_of_continuous_uncurry _ _ _ _
    (colimitTopology _) (colimitTopology _) _ h)

end Continuity

section Rotation

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Points of `P ⊕ P` agree when their coordinates do. -/
theorem pair_ext {P : Type*} {x y : WithLp 2 (P × P)} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h₁ h₂)

/-- The quarter turn `(a, b) ↦ (-b, a)` of `Q ⊕ Q`. -/
def quarterTurn : WithLp 2 (Q × Q) →ₗ[ℝ] WithLp 2 (Q × Q) where
  toFun y := WithLp.toLp 2 (-y.snd, y.fst)
  map_add' _ _ := pair_ext (neg_add _ _) rfl
  map_smul' c _ := pair_ext (smul_neg c _).symm rfl

/-- The quarter turn moves every vector to an orthogonal one. -/
theorem inner_quarterTurn (y : WithLp 2 (Q × Q)) : inner ℝ y (quarterTurn y) = 0 := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ y.fst (-y.snd) + inner ℝ y.snd y.fst = 0
  rw [inner_neg_right, real_inner_comm]
  ring

/-- The quarter turn preserves norms. -/
theorem norm_quarterTurn (y : WithLp 2 (Q × Q)) : ‖quarterTurn y‖ = ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  change √(‖-y.snd‖ ^ 2 + ‖y.fst‖ ^ 2) = _
  rw [norm_neg, add_comm]

/-- `(x, y) ↦ (x, 0)` on `P ⊕ P`, `P = Q ⊕ Q`. -/
def fstPart : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ]
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun u := WithLp.toLp 2 (u.fst, 0)
  map_add' _ _ := pair_ext rfl (add_zero 0).symm
  map_smul' c _ := pair_ext rfl (smul_zero c).symm

/-- `(x, y) ↦ (0, y)` on `P ⊕ P`. -/
def sndPart : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ]
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun u := WithLp.toLp 2 (0, u.snd)
  map_add' _ _ := pair_ext (add_zero 0).symm rfl
  map_smul' c _ := pair_ext (smul_zero c).symm rfl

/-- `(x, y) ↦ (0, Jy)` on `P ⊕ P`, `J` the quarter turn of `P`. -/
def turnPart : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ]
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) where
  toFun u := WithLp.toLp 2 (0, quarterTurn u.snd)
  map_add' x y := pair_ext (add_zero 0).symm (map_add quarterTurn x.snd y.snd)
  map_smul' c x := pair_ext (smul_zero c).symm (map_smul quarterTurn c x.snd)

/-- `1 ⊕ R_θ` on `P ⊕ P`, `R_θ = cos θ + sin θ J` the rotation of `P = Q ⊕ Q` by `θ`. -/
def rotLin (θ : ℝ) : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) →ₗ[ℝ]
    WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) :=
  fstPart + Real.cos θ • sndPart + Real.sin θ • turnPart

/-- `1 ⊕ R_θ` is the identity on the first summand. -/
theorem rotLin_fst (θ : ℝ) (u : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    (rotLin θ u).fst = u.fst := by
  change u.fst + Real.cos θ • (0 : WithLp 2 (Q × Q)) + Real.sin θ • 0 = u.fst
  simp

/-- `1 ⊕ R_θ` is `R_θ = cos θ + sin θ J` on the second summand. -/
theorem rotLin_snd (θ : ℝ) (u : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    (rotLin θ u).snd = Real.cos θ • u.snd + Real.sin θ • quarterTurn u.snd := by
  change 0 + Real.cos θ • u.snd + Real.sin θ • quarterTurn u.snd = _
  rw [zero_add]

/-- `1 ⊕ R_θ` preserves norms. -/
theorem norm_rotLin (θ : ℝ) (u : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :
    ‖rotLin θ u‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2 (rotLin θ u), WithLp.prod_norm_eq_of_L2 u, rotLin_fst, rotLin_snd,
    norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    inner_quarterTurn, norm_quarterTurn, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs]
  congr 1
  linear_combination (‖u.snd‖ ^ 2) * Real.cos_sq_add_sin_sq θ

/-- `1 ⊕ R_θ` as a point of `J(P ⊕ P, P ⊕ P)`. -/
def rotIso (θ : ℝ) : LinearIsometrySpace (WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)))
    (WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) :=
  ⟨⟨rotLin θ, norm_rotLin θ⟩⟩

/-- `1 ⊕ R_0` is the identity. -/
theorem rotLin_zero (u : WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) : rotLin 0 u = u :=
  pair_ext (rotLin_fst 0 u) (by rw [rotLin_snd]; simp)

/-- `x ↦ 1 ⊕ R_{φ(x)}` is continuous into `J(P ⊕ P, P ⊕ P)` for `φ` continuous, `X` locally
compact. -/
theorem continuous_rotIso {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) : Continuous fun x => rotIso (Q := Q) (φ x) := by
  refine continuous_linearIsometrySpace _ ?_
  refine continuous_prod_iSup (colimitTopology _)
    (fun V : {V : Submodule ℝ (WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))) //
      FiniteDimensional ℝ V} => ((↑) : V.1 → WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q))))
    (fun x => ⟨⟨ℝ ∙ x, inferInstance⟩, ⟨x, Submodule.mem_span_singleton_self x⟩, rfl⟩)
    (fun q x => rotIso (φ q) x) fun V => ?_
  have := V.2
  let Ψ : V.1 × V.1 × V.1 →ₗ[ℝ] WithLp 2 (WithLp 2 (Q × Q) × WithLp 2 (Q × Q)) :=
    fstPart ∘ₗ V.1.subtype ∘ₗ LinearMap.fst ℝ _ _ +
      sndPart ∘ₗ V.1.subtype ∘ₗ (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _) +
      turnPart ∘ₗ V.1.subtype ∘ₗ (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)
  have e : (fun q : X × V.1 => rotIso (Q := Q) (φ q.1) (q.2 : _)) =
      fun q => Ψ (q.2, Real.cos (φ q.1) • q.2, Real.sin (φ q.1) • q.2) :=
    funext fun q => by simp [Ψ, rotIso, rotLin]
  rw [e]
  have hφ' : Continuous fun q : X × V.1 => φ q.1 := hφ.comp continuous_fst
  exact continuous_colim_of_linear Ψ (continuous_snd.prodMk
    (((Real.continuous_cos.comp hφ').smul continuous_snd).prodMk
      ((Real.continuous_sin.comp hφ').smul continuous_snd)))

end Rotation

end CoordinateFree.RotationModel
