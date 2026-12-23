import Canon.Lemmas.Soergel.Singular.Hochschild.BiAction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Hochschild homology over `R^P` and over `R`

Base change of the homotopy equivalence of the two resolutions of `R` over `R ⊗ k[u]` compares,
naturally in a complex `M` of bimodules over `R`, the Koszul complex of `M ⊗ R ⊗_{R^P} R` over
`R` with that of `M` over the generators of `R^P`. So the triply graded homology of the former
is the termwise homology of `M` restricted to `R^P`, the total degree being the polynomial
degree plus twice the Hochschild degree.

## Main results

* `Soergel.nonempty_termwiseHomology_equiv_tripleHomology`.
-/

open TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex Singular

variable {k : Type} [CommRing k] {N n : ℕ} (M : BimoduleComplex k N) (c : Fin N → Fin n)
  {μ : Fin n → ℕ}

section Lift

variable {Q : Type} [AddCommGroup Q] [Module (MixedRing k N μ) Q]
  {X Y Z : KoszulModel (mixedPiece k N μ) Q}

variable (X) in
/-- The chains of a model with coefficients in a complex. -/
abbrev LiftedChains : Type :=
  Finset (Fin X.n) → MixedModule M c μ ⊗[MixedRing k N μ] X.V

/-- The base change of a map of chains. -/
def liftMap (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains) :
    LiftedChains M c X →ₗ[MixedRing k N μ] LiftedChains M c Y :=
  (TensorProduct.piRight (MixedRing k N μ) (MixedRing k N μ) (MixedModule M c μ)
      fun _ : Finset (Fin Y.n) => Y.V).toLinearMap ∘ₗ F.lTensor (MixedModule M c μ) ∘ₗ
    (TensorProduct.piRight (MixedRing k N μ) (MixedRing k N μ) (MixedModule M c μ)
      fun _ : Finset (Fin X.n) => X.V).symm.toLinearMap

theorem liftMap_id : liftMap M c (LinearMap.id : X.Chains →ₗ[_] X.Chains) = LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  simp [liftMap]

theorem liftMap_comp (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains)
    (F' : Y.Chains →ₗ[MixedRing k N μ] Z.Chains) :
    liftMap M c (F' ∘ₗ F) = liftMap M c F' ∘ₗ liftMap M c F := by
  refine LinearMap.ext fun f => ?_
  simp only [liftMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.lTensor_comp_apply]

theorem liftMap_add (F F' : X.Chains →ₗ[MixedRing k N μ] Y.Chains) :
    liftMap M c (F + F') = liftMap M c F + liftMap M c F' := by
  refine LinearMap.ext fun f => ?_
  simp [liftMap, LinearMap.lTensor_add]

theorem liftMap_sub (F F' : X.Chains →ₗ[MixedRing k N μ] Y.Chains) :
    liftMap M c (F - F') = liftMap M c F - liftMap M c F' :=
  eq_sub_of_add_eq (by rw [← liftMap_add, sub_add_cancel])

variable (X) in
/-- The Koszul differential of the chains with coefficients. -/
def liftedDiff : LiftedChains M c X →ₗ[MixedRing k N μ] LiftedChains M c X :=
  koszulDiff fun t => (X.θ t).lTensor (MixedModule M c μ)

theorem liftMap_d : liftMap M c X.d = liftedDiff M c X := by
  let e := TensorProduct.piRight (MixedRing k N μ) (MixedRing k N μ) (MixedModule M c μ)
    fun _ : Finset (Fin X.n) => X.V
  refine LinearMap.ext fun f => ?_
  obtain ⟨t, rfl⟩ := e.surjective f
  show e (X.d.lTensor (MixedModule M c μ) (e.symm (e t))) = liftedDiff M c X (e t)
  rw [LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    funext I
    exact (BimoduleComplex.koszulDiff_comp X.θ (fun t => (X.θ t).lTensor (MixedModule M c μ))
      (TensorProduct.mk (MixedRing k N μ) (MixedModule M c μ) X.V m) (fun _ _ => rfl) g I).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The span of the pure tensors of bidegree `(a, b)`. -/
def tensorSpan {V : Type} [AddCommGroup V] [Module (MixedRing k N μ) V] [Module k V]
    [IsScalarTower k (MixedRing k N μ) V] (P : ℤ → Submodule k V) (a b : ℤ) :
    Submodule k (MixedModule M c μ ⊗[MixedRing k N μ] V) :=
  Submodule.span k {t | ∃ (p : ℤ) (m : M.carrier) (v : V),
    m ∈ M.piece p b ∧ v ∈ P (a - p) ∧ toMixed M c μ m ⊗ₜ[MixedRing k N μ] v = t}

variable (X) in
/-- The chains with coefficients of one degree. -/
def liftedPiece (l j b : ℤ) : Submodule k (LiftedChains M c X) :=
  Submodule.pi Set.univ fun I : Finset (Fin X.n) =>
    if (I.card : ℤ) = l then tensorSpan M c X.P (j - ∑ t ∈ I, X.w t) b else ⊥

theorem mem_liftedPiece {l j b : ℤ} {f : LiftedChains M c X} :
    f ∈ liftedPiece M c X l j b ↔ ∀ I : Finset (Fin X.n),
      ((I.card : ℤ) = l → f I ∈ tensorSpan M c X.P (j - ∑ t ∈ I, X.w t) b) ∧
        ((I.card : ℤ) ≠ l → f I = 0) := by
  simp only [liftedPiece, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun I => ?_
  by_cases h : (I.card : ℤ) = l <;> simp [h]

/-- A homogeneous map of chains stays homogeneous with coefficients. -/
theorem liftMap_mem_liftedPiece (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains) {l l' j b : ℤ}
    (hF : ∀ j f, f ∈ X.piece l j → F f ∈ Y.piece l' j) {f : LiftedChains M c X}
    (hf : f ∈ liftedPiece M c X l j b) : liftMap M c F f ∈ liftedPiece M c Y l' j b := by
  classical
  rw [show f = ∑ I, Pi.single I (f I) from (Finset.univ_sum_single f).symm, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases hI : (I.card : ℤ) = l
  · have h := ((mem_liftedPiece M c).mp hf I).1 hI
    generalize f I = v at h ⊢
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, m, v, hm, hv, rfl⟩ := hv
      have hs : (Pi.single I v : X.Chains) ∈ X.piece l (j - p) := by
        rw [KoszulModel.mem_piece]
        intro J
        by_cases hJ : J = I
        · subst hJ
          simpa [hI, show j - p - ∑ t ∈ J, X.w t = j - ∑ t ∈ J, X.w t - p by ring] using hv
        · simp [Pi.single_eq_of_ne hJ]
      have hval : liftMap M c F (Pi.single I (toMixed M c μ m ⊗ₜ[MixedRing k N μ] v)) =
          fun J => toMixed M c μ m ⊗ₜ[MixedRing k N μ] F (Pi.single I v) J := by
        show TensorProduct.piRight _ _ _ _ (F.lTensor _ ((TensorProduct.piRight _ _ _ _).symm _)) = _
        rw [TensorProduct.piRight_symm_single, LinearMap.lTensor_tmul, TensorProduct.piRight_apply,
          TensorProduct.piRightHom_tmul]
      rw [hval, mem_liftedPiece]
      intro J
      have hJ := (KoszulModel.mem_piece.mp (hF _ _ hs)) J
      refine ⟨fun hc => Submodule.subset_span ⟨p, m, _, hm, ?_, rfl⟩, fun hc => ?_⟩
      · rw [show j - ∑ t ∈ J, Y.w t - p = j - p - ∑ t ∈ J, Y.w t by ring]
        exact hJ.1 hc
      · simp [hJ.2 hc]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Pi.single_add, map_add]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [Pi.single_smul, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r hx
  · rw [((mem_liftedPiece M c).mp hf I).2 hI, Pi.single_zero, map_zero]
    exact zero_mem _

/-- The differential of the complex as an endomorphism over `R ⊗ k[u]`. -/
def mixedDiff : MixedModule M c μ →ₗ[MixedRing k N μ] MixedModule M c μ where
  toFun m := toMixed M c μ (M.d ((toMixed M c μ).symm m))
  map_add' m m' := by simp
  map_smul' a m := by
    obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
    rw [smul_toMixed, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      RingHom.id_apply, smul_toMixed,
      biAct_comm M.d (fun i x => M.d_xl_apply i x) (fun i x => M.d_xr_apply i x)]

theorem liftMap_mixedDiff (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains) (f : LiftedChains M c X) :
    liftMap M c F (fun I => (mixedDiff M c).rTensor X.V (f I)) =
      fun J => (mixedDiff M c).rTensor Y.V (liftMap M c F f J) := by
  let e := TensorProduct.piRight (MixedRing k N μ) (MixedRing k N μ) (MixedModule M c μ)
    fun _ : Finset (Fin X.n) => X.V
  obtain ⟨t, rfl⟩ := e.surjective f
  have hd : ∀ t, (fun I => (mixedDiff M c).rTensor X.V (e t I)) =
      e ((mixedDiff M c).rTensor X.Chains t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => funext I; simp
    | tmul m g => funext I; simp [e]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, ← hx, ← hy]
      rfl
  rw [hd]
  show TensorProduct.piRight _ _ _ _ (F.lTensor _ (e.symm (e _))) =
    fun J => (mixedDiff M c).rTensor Y.V (TensorProduct.piRight _ _ _ _ (F.lTensor _ (e.symm (e t))) J)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.induction_on with
  | zero => funext J; simp
  | tmul m g => funext J; simp
  | add x y hx hy =>
    funext J
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) (congrFun hx J) (congrFun hy J)

end Lift

section Homology

variable {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ} {N' : ℕ}
  (G : GradedBimoduleComplex k wl wr) (el : Fin N' → ι) (er : Fin N' → κ)
  (P : BimoduleComplex k N)

/-- Homogeneous maps of Koszul chains, commuting with both differentials and mutually inverse up
to homogeneous homotopies, identify termwise homology with triply graded homology. -/
theorem nonempty_termwise_equiv_triple
    (Φ : (Finset (Fin N') → G.carrier) →ₗ[k] (Finset (Fin N) → P.carrier))
    (Ψ : (Finset (Fin N) → P.carrier) →ₗ[k] (Finset (Fin N') → G.carrier))
    (H : (Finset (Fin N') → G.carrier) →ₗ[k] (Finset (Fin N') → G.carrier))
    (H' : (Finset (Fin N) → P.carrier) →ₗ[k] (Finset (Fin N) → P.carrier))
    (hΦ : ∀ l j b f, f ∈ G.hochschildChains el l j b → Φ f ∈ P.koszulChains l (j - 2 * l) b)
    (hΨ : ∀ l j b f, f ∈ P.koszulChains l (j - 2 * l) b → Ψ f ∈ G.hochschildChains el l j b)
    (hH : ∀ l j b f, f ∈ G.hochschildChains el l j b → H f ∈ G.hochschildChains el (l + 1) j b)
    (hH' : ∀ l j b f, f ∈ P.koszulChains l (j - 2 * l) b →
      H' f ∈ P.koszulChains (l + 1) (j - 2 * (l + 1)) b)
    (hΦd : ∀ f, Φ (G.hochschildDiff el er f) = P.hochschildDiff (Φ f))
    (hΨd : ∀ f, Ψ (P.hochschildDiff f) = G.hochschildDiff el er (Ψ f))
    (hΦv : ∀ f, Φ (G.d.compLeft _ f) = P.d.compLeft _ (Φ f))
    (hΨv : ∀ f, Ψ (P.d.compLeft _ f) = G.d.compLeft _ (Ψ f))
    (h : ∀ f, Ψ (Φ f) - f = G.hochschildDiff el er (H f) + H (G.hochschildDiff el er f))
    (h' : ∀ f, Φ (Ψ f) - f = P.hochschildDiff (H' f) + H' (P.hochschildDiff f))
    (l j b : ℤ) :
    Nonempty (G.termwiseHomology el er l j b ≃ₗ[k] tripleHomology P l (j - 2 * l) b) := by
  have hΦc : ∀ b f, f ∈ G.hochschildCycles el er l j b → Φ f ∈ P.hochschildCycles l (j - 2 * l) b :=
    fun b f hf => ⟨hΦ l j b f hf.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hΦd, LinearMap.mem_ker.mp hf.2, map_zero]⟩
  have hΨc : ∀ b f, f ∈ P.hochschildCycles l (j - 2 * l) b → Ψ f ∈ G.hochschildCycles el er l j b :=
    fun b f hf => ⟨hΨ l j b f hf.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hΨd, LinearMap.mem_ker.mp hf.2, map_zero]⟩
  let φ : ∀ b, G.termHomology el er l j b →ₗ[k] hochschildHomology P l (j - 2 * l) b := fun b =>
    Submodule.mapQ ((G.hochschildBoundaries el er l j b).submoduleOf
      (G.hochschildCycles el er l j b)) ((P.hochschildBoundaries l (j - 2 * l) b).submoduleOf
      (P.hochschildCycles l (j - 2 * l) b)) (Φ.restrict (hΦc b)) (by
      rintro ⟨_, _⟩ ⟨g, hg, rfl⟩
      exact ⟨Φ g, by simpa [mul_add, sub_sub] using hΦ (l + 1) j b g hg, (hΦd g).symm⟩)
  let ψ : ∀ b, hochschildHomology P l (j - 2 * l) b →ₗ[k] G.termHomology el er l j b := fun b =>
    Submodule.mapQ ((P.hochschildBoundaries l (j - 2 * l) b).submoduleOf
      (P.hochschildCycles l (j - 2 * l) b)) ((G.hochschildBoundaries el er l j b).submoduleOf
      (G.hochschildCycles el er l j b)) (Ψ.restrict (hΨc b)) (by
      rintro ⟨_, _⟩ ⟨g, hg, rfl⟩
      exact ⟨Ψ g, hΨ (l + 1) j b g (by simpa [mul_add, sub_sub] using hg), (hΨd g).symm⟩)
  have hφψ : ∀ b z, φ b (ψ b z) = z := by
    intro b z
    obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective P l (j - 2 * l) b z
    show hochschildHomology.mk P l (j - 2 * l) b ⟨Φ (Ψ x), hΦc b _ (hΨc b _ x.2)⟩ = _
    rw [← sub_eq_zero, ← map_sub, hochschildHomology.mk_eq_zero_iff]
    show Φ (Ψ x) - x ∈ P.hochschildBoundaries l (j - 2 * l) b
    rw [h', LinearMap.mem_ker.mp x.2.2, map_zero, add_zero]
    exact ⟨H' x, by simpa [mul_add, sub_sub] using hH' l j b x x.2.1, rfl⟩
  have hψφ : ∀ b z, ψ b (φ b z) = z := by
    intro b z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    show Submodule.Quotient.mk (⟨Ψ (Φ x), hΨc b _ (hΦc b _ x.2)⟩ :
      ↥(G.hochschildCycles el er l j b)) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    show Ψ (Φ x) - x ∈ G.hochschildBoundaries el er l j b
    rw [h, LinearMap.mem_ker.mp x.2.2, map_zero, add_zero]
    exact ⟨H x, hH l j b x x.2.1, rfl⟩
  have hφm : ∀ b b' (hb : b + 1 = b') z, φ b' (G.termHomologyMap el er l j b b' hb z) =
      hochschildHomologyMap P l (j - 2 * l) b b' hb (φ b z) := by
    intro b b' hb z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    exact congrArg (hochschildHomology.mk P l (j - 2 * l) b') (Subtype.ext (hΦv x.1))
  have hψm : ∀ b b' (hb : b + 1 = b') z,
      ψ b' (hochschildHomologyMap P l (j - 2 * l) b b' hb z) =
        G.termHomologyMap el er l j b b' hb (ψ b z) := by
    intro b b' hb z
    obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective P l (j - 2 * l) b z
    exact congrArg ((G.hochschildBoundaries el er l j b').submoduleOf
      (G.hochschildCycles el er l j b')).mkQ
      (Subtype.ext (hΨv x.1))
  exact kerRange_equiv_of_homotopy _ _ _ _ (φ (b - 1)) (φ b) (φ (b + 1)) (ψ (b - 1)) (ψ b)
    (ψ (b + 1)) (hφm _ _ _) (hφm _ _ _) (hψm _ _ _) (hψm _ _ _) 0 0 0 0
    (fun z => by simp [hψφ]) (fun z => by simp [hφψ])

end Homology

section Models

variable {Q : Type} [AddCommGroup Q] [Module (MixedRing k N μ) Q]
  {X Y : KoszulModel (mixedPiece k N μ) Q}

/-- A homotopy identity of chains stays true with coefficients. -/
theorem liftMap_homotopy (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains)
    (F' : Y.Chains →ₗ[MixedRing k N μ] X.Chains) (H : X.Chains →ₗ[MixedRing k N μ] X.Chains)
    (h : F' ∘ₗ F - LinearMap.id = X.d ∘ₗ H + H ∘ₗ X.d) (f : LiftedChains M c X) :
    liftMap M c F' (liftMap M c F f) - f =
      liftedDiff M c X (liftMap M c H f) + liftMap M c H (liftedDiff M c X f) := by
  have := LinearMap.congr_fun (congrArg (liftMap M c) h) f
  simpa [liftMap_sub, liftMap_add, liftMap_comp, liftMap_id, liftMap_d] using this

/-- Models that are homotopy equivalent by maps of degree zero give the same homology with
coefficients, when their base changes are identified with two complexes. -/
theorem nonempty_equiv_of_models
    (F : X.Chains →ₗ[MixedRing k N μ] Y.Chains) (F' : Y.Chains →ₗ[MixedRing k N μ] X.Chains)
    (H : X.Chains →ₗ[MixedRing k N μ] X.Chains) (H' : Y.Chains →ₗ[MixedRing k N μ] Y.Chains)
    (hF : ∀ f, F (X.d f) = Y.d (F f)) (hF' : ∀ f, F' (Y.d f) = X.d (F' f))
    (hFm : ∀ l j f, f ∈ X.piece l j → F f ∈ Y.piece l j)
    (hF'm : ∀ l j f, f ∈ Y.piece l j → F' f ∈ X.piece l j)
    (hHm : ∀ l j f, f ∈ X.piece l j → H f ∈ X.piece (l + 1) j)
    (hH'm : ∀ l j f, f ∈ Y.piece l j → H' f ∈ Y.piece (l + 1) j)
    (hH : F' ∘ₗ F - LinearMap.id = X.d ∘ₗ H + H ∘ₗ X.d)
    (hH' : F ∘ₗ F' - LinearMap.id = Y.d ∘ₗ H' + H' ∘ₗ Y.d)
    {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ} (G : GradedBimoduleComplex k wl wr)
    (el : Fin X.n → ι) (er : Fin X.n → κ) (P : BimoduleComplex k Y.n)
    (eG : MixedModule M c μ ⊗[MixedRing k N μ] X.V ≃ₗ[k] G.carrier)
    (eP : MixedModule M c μ ⊗[MixedRing k N μ] Y.V ≃ₗ[k] P.carrier)
    (hGθ : ∀ t x, eG ((X.θ t).lTensor (MixedModule M c μ) x) =
      (G.xl (el t) - G.xr (er t)) (eG x))
    (hGd : ∀ x, eG ((mixedDiff M c).rTensor X.V x) = G.d (eG x))
    (hGp : ∀ a b, (tensorSpan M c X.P a b).map eG.toLinearMap = G.piece a b)
    (hwX : ∀ t, wl (el t) = X.w t) (hwY : ∀ t, Y.w t = 2)
    (hPθ : ∀ t x, eP ((Y.θ t).lTensor (MixedModule M c μ) x) = P.theta t (eP x))
    (hPd : ∀ x, eP ((mixedDiff M c).rTensor Y.V x) = P.d (eP x))
    (hPp : ∀ a b, (tensorSpan M c Y.P a b).map eP.toLinearMap = P.piece a b) (l j b : ℤ) :
    Nonempty (G.termwiseHomology el er l j b ≃ₗ[k] tripleHomology P l (j - 2 * l) b) := by
  let eX : LiftedChains M c X ≃ₗ[k] (Finset (Fin X.n) → G.carrier) :=
    LinearEquiv.piCongrRight fun _ => eG
  let eY : LiftedChains M c Y ≃ₗ[k] (Finset (Fin Y.n) → P.carrier) :=
    LinearEquiv.piCongrRight fun _ => eP
  -- the differentials
  have hdX : ∀ f, eX (liftedDiff M c X f) = G.hochschildDiff el er (eX f) := fun f => funext fun J =>
    (BimoduleComplex.koszulDiff_comp (fun t => ((X.θ t).lTensor
      (MixedModule M c μ)).restrictScalars k) (fun t => G.xl (el t) - G.xr (er t))
      eG.toLinearMap hGθ f J).symm
  have hdY : ∀ f, eY (liftedDiff M c Y f) = P.hochschildDiff (eY f) := fun f => funext fun J =>
    (BimoduleComplex.koszulDiff_comp (fun t => ((Y.θ t).lTensor
      (MixedModule M c μ)).restrictScalars k) P.theta eP.toLinearMap hPθ f J).symm
  have hvX : ∀ f, eX (fun I => (mixedDiff M c).rTensor X.V (f I)) = G.d.compLeft _ (eX f) :=
    fun f => funext fun J => hGd _
  have hvY : ∀ f, eY (fun I => (mixedDiff M c).rTensor Y.V (f I)) = P.d.compLeft _ (eY f) :=
    fun f => funext fun J => hPd _
  -- the pieces
  have hpX : ∀ l j b f, f ∈ liftedPiece M c X l j b ↔ eX f ∈ G.hochschildChains el l j b := by
    intro l j b f
    rw [mem_liftedPiece, GradedBimoduleComplex.mem_hochschildChains]
    refine forall_congr' fun I => ?_
    rw [Finset.sum_congr rfl fun t _ => hwX t, ← hGp, Submodule.mem_map_equiv,
      show eX f I = eG (f I) from rfl, LinearEquiv.symm_apply_apply, LinearEquiv.map_eq_zero_iff]
  have hpY : ∀ l j b f, f ∈ liftedPiece M c Y l j b ↔
      eY f ∈ P.koszulChains l (j - 2 * l) b := by
    intro l j b f
    rw [mem_liftedPiece, BimoduleComplex.mem_koszulChains]
    refine forall_congr' fun I => ?_
    rw [show eY f I = eP (f I) from rfl, LinearEquiv.map_eq_zero_iff, ← hPp,
      Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
    refine and_congr_left' (forall_congr' fun hI => ?_)
    rw [Finset.sum_congr rfl fun t _ => hwY t, Finset.sum_const, nsmul_eq_mul, ← hI, mul_comm]
  refine nonempty_termwise_equiv_triple G el er P
    (eY.toLinearMap ∘ₗ (liftMap M c F).restrictScalars k ∘ₗ eX.symm.toLinearMap)
    (eX.toLinearMap ∘ₗ (liftMap M c F').restrictScalars k ∘ₗ eY.symm.toLinearMap)
    (eX.toLinearMap ∘ₗ (liftMap M c H).restrictScalars k ∘ₗ eX.symm.toLinearMap)
    (eY.toLinearMap ∘ₗ (liftMap M c H').restrictScalars k ∘ₗ eY.symm.toLinearMap)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ l j b
  · intro l j b f hf
    obtain ⟨f, rfl⟩ := eX.surjective f
    simpa [← hpY] using liftMap_mem_liftedPiece M c F (hFm l) ((hpX l j b f).2 hf)
  · intro l j b f hf
    obtain ⟨f, rfl⟩ := eY.surjective f
    simpa [← hpX] using liftMap_mem_liftedPiece M c F' (hF'm l) ((hpY l j b f).2 hf)
  · intro l j b f hf
    obtain ⟨f, rfl⟩ := eX.surjective f
    simpa [← hpX] using liftMap_mem_liftedPiece M c H (hHm l) ((hpX l j b f).2 hf)
  · intro l j b f hf
    obtain ⟨f, rfl⟩ := eY.surjective f
    simpa [← hpY] using liftMap_mem_liftedPiece M c H' (hH'm l) ((hpY l j b f).2 hf)
  · intro f
    obtain ⟨f, rfl⟩ := eX.surjective f
    have := LinearMap.congr_fun
      (congrArg (liftMap M c) (LinearMap.ext hF : F ∘ₗ X.d = Y.d ∘ₗ F)) f
    rw [liftMap_comp, liftMap_comp, liftMap_d, liftMap_d] at this
    simp only [LinearMap.comp_apply] at this
    simp [← hdX, ← hdY, this]
  · intro f
    obtain ⟨f, rfl⟩ := eY.surjective f
    have := LinearMap.congr_fun
      (congrArg (liftMap M c) (LinearMap.ext hF' : F' ∘ₗ Y.d = X.d ∘ₗ F')) f
    rw [liftMap_comp, liftMap_comp, liftMap_d, liftMap_d] at this
    simp only [LinearMap.comp_apply] at this
    simp [← hdX, ← hdY, this]
  · intro f
    obtain ⟨f, rfl⟩ := eX.surjective f
    simp [← hvX, ← hvY, liftMap_mixedDiff]
  · intro f
    obtain ⟨f, rfl⟩ := eY.surjective f
    simp [← hvX, ← hvY, liftMap_mixedDiff]
  · intro f
    obtain ⟨f, rfl⟩ := eX.surjective f
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ← hdX, ← map_sub, ← map_add,
      liftMap_homotopy M c F F' H hH f]
  · intro f
    obtain ⟨f, rfl⟩ := eY.surjective f
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ← hdY, ← map_sub, ← map_add,
      liftMap_homotopy M c F' F H' hH' f]

end Models

section Main

variable [IsDomain k] (hc : HasIntervalFibres c)
  (hμ : ∀ s, (Finset.univ.filter fun p => c p = s).card = μ s)

/-- The base change of the second resolution is `M ⊗ R ⊗_{R^P} R`. -/
def doubleTensorEquiv :
    MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ ≃ₗ[k]
      (M.tensor (blockBimodule k c)).carrier :=
  LinearEquiv.ofBijective (blockBaseChange M c μ) (blockBaseChange_bijective M c μ hμ)

/-- The base change of the first resolution is `M`. -/
def mixedTensorEquiv :
    MixedModule M c μ ⊗[MixedRing k N μ] MixedRing k N μ ≃ₗ[k] M.carrier :=
  ((TensorProduct.rid (MixedRing k N μ) (MixedModule M c μ)).restrictScalars k).trans
    (toMixed M c μ).symm

omit [IsDomain k] in
theorem mixedTensorEquiv_tmul (m : M.carrier) (a : MixedRing k N μ) :
    mixedTensorEquiv (μ := μ) M c (toMixed M c μ m ⊗ₜ[MixedRing k N μ] a) =
      biAct M (mixedToDouble k c μ a) m :=
  rfl

omit [IsDomain k] in
theorem biAct_mixedTheta (t : Fin (∑ s, μ s)) (m : M.carrier) :
    biAct M (mixedToDouble k c μ (mixedTheta k c t)) m =
      lact M (blockVar k c μ (colourVarAt μ t)) m -
        ract M (blockVar k c μ (colourVarAt μ t)) m := by
  rw [mixedTheta, map_sub, mixedToDouble_rename_inl,
    show (MvPolynomial.X (Sum.inr (colourVarAt μ t)) : MixedRing k N μ) =
      MvPolynomial.rename Sum.inr (MvPolynomial.X (colourVarAt μ t)) by simp,
    mixedToDouble_rename_inr, MvPolynomial.aeval_X, map_sub, biAct_rename_inl, biAct_rename_inr]
  rfl

omit [IsDomain k] in
theorem mixedTensorEquiv_theta (t : Fin (∑ s, μ s))
    (x : MixedModule M c μ ⊗[MixedRing k N μ] MixedRing k N μ) :
    mixedTensorEquiv (μ := μ) M c ((LinearMap.mulLeft (MixedRing k N μ) (mixedTheta k c t)).lTensor (MixedModule M c μ) x) =
      lact M (blockVar k c μ (colourVarAt μ t)) (mixedTensorEquiv (μ := μ) M c x) -
        ract M (blockVar k c μ (colourVarAt μ t)) (mixedTensorEquiv (μ := μ) M c x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mixedTensorEquiv_tmul,
      mixedTensorEquiv_tmul, map_mul, map_mul, Module.End.mul_apply, biAct_mixedTheta]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    abel

theorem doubleTensorEquiv_apply (x : MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ) :
    doubleTensorEquiv M c hμ x = blockBaseChange M c μ x :=
  rfl

theorem doubleTensorEquiv_theta (i : Fin N)
    (x : MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ) :
    doubleTensorEquiv M c hμ ((LinearMap.mulLeft (MixedRing k N μ) (doubleTheta k c μ i)).lTensor (MixedModule M c μ) x) =
      (M.tensor (blockBimodule k c)).theta i (doubleTensorEquiv M c hμ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
    obtain ⟨v, rfl⟩ := (toDouble (k := k) c μ).surjective v
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
      show doubleTheta k c μ i = toDouble c μ (MvPolynomial.X (Sum.inl i) -
        MvPolynomial.X (Sum.inr i)) from rfl, ← map_mul,
      doubleTensorEquiv_apply, doubleTensorEquiv_apply]
    rw [blockBaseChange_tmul, blockBaseChange_tmul, map_mul, Module.End.mul_apply, map_sub,
      biAct_X_inl, biAct_X_inr]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

omit [IsDomain k] in
theorem mixedTensorEquiv_mixedDiff
    (x : MixedModule M c μ ⊗[MixedRing k N μ] MixedRing k N μ) :
    mixedTensorEquiv (μ := μ) M c ((mixedDiff M c).rTensor _ x) =
      M.d (mixedTensorEquiv (μ := μ) M c x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
    exact (biAct_comm M.d (fun i x => M.d_xl_apply i x) (fun i x => M.d_xr_apply i x) _ m).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem doubleTensorEquiv_mixedDiff
    (x : MixedModule M c μ ⊗[MixedRing k N μ] DoubleRing k c μ) :
    doubleTensorEquiv M c hμ ((mixedDiff M c).rTensor _ x) =
      (M.tensor (blockBimodule k c)).d (doubleTensorEquiv M c hμ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m v =>
    obtain ⟨m, rfl⟩ := (toMixed M c μ).surjective m
    exact (d_blockBaseChange_tmul M c μ m v).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

omit [IsDomain k] in
include hμ in
theorem map_mixedTensorEquiv_tensorSpan (a b : ℤ) :
    (tensorSpan M c (mixedPiece k N μ) a b).map (mixedTensorEquiv (μ := μ) M c).toLinearMap =
      M.piece a b := by
  apply le_antisymm
  · rw [tensorSpan, Submodule.map_span_le]
    rintro _ ⟨p, m, v, hm, hv, rfl⟩
    have h := biAct_mem_piece M (mixedToDouble_mem c hμ hv) hm
    rw [add_sub_cancel] at h
    exact h
  · intro m hm
    refine ⟨toMixed M c μ m ⊗ₜ[MixedRing k N μ] (1 : MixedRing k N μ),
      Submodule.subset_span ⟨a, m, _, hm, ?_, rfl⟩, ?_⟩
    · rw [sub_self]
      exact MvPolynomial.isWeightedHomogeneous_one k _
    · exact LinearMap.congr_fun (map_one ((biAct M).comp (mixedToDouble k c μ))) m

theorem map_doubleTensorEquiv_tensorSpan (a b : ℤ) :
    (tensorSpan M c (doublePiece k c μ) a b).map (doubleTensorEquiv M c hμ).toLinearMap =
      (M.tensor (blockBimodule k c)).piece a b :=
  map_blockBaseChange_piece M c μ hμ a b

include hc hμ in
/-- **Hochschild homology of `M ⊗ R ⊗_{R^P} R` over `R` is that of `M` over `R^P`.** For a
complex `G` that is `M` with the variables `el t`, `er t` acting as the `t`-th generator of the
polynomials symmetric in blocks, on the left and on the right. -/
theorem nonempty_termwiseHomology_equiv_tripleHomology {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    (G : GradedBimoduleComplex k wl wr) (el : Fin (∑ s, μ s) → ι) (er : Fin (∑ s, μ s) → κ)
    (hwl : ∀ t, wl (el t) = colourWeight μ (colourVarAt μ t)) (e : G.carrier ≃ₗ[k] M.carrier)
    (hl : ∀ t m, e (G.xl (el t) m) = lact M (blockVar k c μ (colourVarAt μ t)) (e m))
    (hr : ∀ t m, e (G.xr (er t) m) = ract M (blockVar k c μ (colourVarAt μ t)) (e m))
    (hd : ∀ m, e (G.d m) = M.d (e m))
    (hpiece : ∀ a b, (G.piece a b).map e.toLinearMap = M.piece a b) (l j b : ℤ) :
    Nonempty (G.termwiseHomology el er l j b ≃ₗ[k]
      tripleHomology (M.tensor (blockBimodule k c)) l (j - 2 * l) b) := by
  obtain ⟨F, F', H, H', hF, hF', hFm, hF'm, hHm, hH'm, hH, hH'⟩ :=
    exists_blockKoszul_homotopyEquiv (k := k) c hc hμ
  let eG : MixedModule M c μ ⊗[MixedRing k N μ] MixedRing k N μ ≃ₗ[k] G.carrier :=
    (mixedTensorEquiv (μ := μ) M c).trans e.symm
  have hGθ : ∀ t x, eG ((LinearMap.mulLeft (MixedRing k N μ) (mixedTheta k c t)).lTensor
      (MixedModule M c μ) x) = (G.xl (el t) - G.xr (er t)) (eG x) := fun t x => by
    apply e.injective
    rw [LinearMap.sub_apply, map_sub, hl, hr]
    simp only [eG, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, mixedTensorEquiv_theta]
  have hGd : ∀ x, eG ((mixedDiff M c).rTensor (MixedRing k N μ) x) = G.d (eG x) := fun x => by
    apply e.injective
    rw [hd]
    simp only [eG, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      mixedTensorEquiv_mixedDiff]
  have hGp : ∀ a b, (tensorSpan M c (mixedPiece k N μ) a b).map eG.toLinearMap = G.piece a b := by
    intro a b
    have h : ((tensorSpan M c (mixedPiece k N μ) a b).map
        (mixedTensorEquiv (μ := μ) M c).toLinearMap).map e.symm.toLinearMap = G.piece a b := by
      rw [map_mixedTensorEquiv_tensorSpan M c hμ, ← hpiece, ← Submodule.map_comp,
        LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
        Submodule.map_id]
    rw [← Submodule.map_comp] at h
    exact h
  exact nonempty_equiv_of_models M c (X := mixedModel k c hμ) (Y := doubleModel k c hc hμ)
    F F' H H' hF hF' hFm hF'm hHm hH'm hH hH' G el er (M.tensor (blockBimodule k c))
    eG (doubleTensorEquiv M c hμ) hGθ hGd hGp hwl (fun _ => rfl)
    (doubleTensorEquiv_theta M c hμ) (doubleTensorEquiv_mixedDiff M c hμ)
    (map_doubleTensorEquiv_tensorSpan M c hμ) l j b

end Main

end Soergel
