import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.BasedLoops
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.Delooping

/-!
# Spectra whose stabilisations are bijective

If all stabilisations `π_d(Xₙ) → π_{d+1}(Xₙ₊₁)` are bijective, then the shifted loop spectrum of `X`
is an Ω-spectrum.

## Main results

* `OrthogonalSpectrum.isWeakHomotopyEquiv_adjointStructureMap`
-/

open CategoryTheory OnePoint FurtherTheory FurtherTheory.StableConjugation DeltaGeneratedQuillen
open scoped unitInterval

noncomputable section

namespace OrthogonalSpectrum

variable {X : OrthogonalSpectrum.{0}} {d n m k : ℕ}

section Swap

variable {K L V : Type} [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace V]
  [LocallyCompactSpace K] [LocallyCompactSpace L]

/-- Based maps `K → Map(L, V)` are based maps `L → Map(K, V)`. -/
def swapBased (a : K) (b : L) (v : V)
    (φ : ContinuousMap.BasedMap a (GenLoop.constBased b v)) :
    ContinuousMap.BasedMap b (GenLoop.constBased a v) :=
  have hφ : Continuous fun p : L × K => (φ.1 p.2).1 p.1 :=
    (continuous_subtype_val.comp (φ.1.continuous.comp continuous_snd)).eval continuous_fst
  ⟨⟨fun l => ⟨⟨fun k => (φ.1 k).1 l, hφ.comp (continuous_const.prodMk continuous_id)⟩,
      congrArg (fun ψ : ContinuousMap.BasedMap b v => ψ.1 l) φ.2⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ hφ).subtype_mk _⟩,
    Subtype.ext (ContinuousMap.ext fun k => (φ.1 k).2)⟩

theorem continuous_swapBased (a : K) (b : L) (v : V) : Continuous (swapBased a b v) := by
  refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _
  refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _
  have h : Continuous fun q : (ContinuousMap.BasedMap a (GenLoop.constBased b v) × L) × K =>
      q.1.1.1 q.2 :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  exact (continuous_subtype_val.comp h).eval (continuous_snd.comp continuous_fst)

/-- Based maps `K → Map(L, V)` are based maps `L → Map(K, V)`. -/
def swapHomeo (a : K) (b : L) (v : V) :
    ContinuousMap.BasedMap a (GenLoop.constBased b v) ≃ₜ
      ContinuousMap.BasedMap b (GenLoop.constBased a v) where
  toFun := swapBased a b v
  invFun := swapBased b a v
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_swapBased a b v
  continuous_invFun := continuous_swapBased b a v

end Swap

/-- The adjoint structure map `Xₙ → ΩᵐXₖ` for `k = n + m`. -/
def adjointTo (X : OrthogonalSpectrum.{0}) (h : n + m = k) :
    C(X.X n, SphereLoopSpace m (X.base k)) :=
  ⟨fun x => ⟨⟨fun v => X.σ n m k h x v, (X.continuous_σ n m k h).comp
      (continuous_const.prodMk continuous_id)⟩, X.σ_infty n m k h x⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ (X.continuous_σ n m k h)).subtype_mk _⟩

theorem adjointTo_base (X : OrthogonalSpectrum.{0}) (h : n + m = k) :
    adjointTo X h (X.base n) = GenLoop.constBased ∞ (X.base k) :=
  Subtype.ext (ContinuousMap.ext fun v => X.σ_base n m k h v)

/-- The adjoint structure map of dimension zero is a homeomorphism. -/
theorem isWeakHomotopyEquiv_adjointStructureMap_zero (X : OrthogonalSpectrum.{0}) (n : ℕ) :
    (X.adjointStructureMap n 0).IsWeakHomotopyEquiv := by
  let e : X.X n ≃ₜ SphereLoopSpace 0 (X.base (n + 0)) :=
    { toFun := X.adjointStructureMap n 0
      invFun := fun φ => φ.1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
      left_inv := fun x => X.σ_zero n x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun v => by
        induction v using OnePoint.rec with
        | infty => exact (X.σ_infty n 0 _ rfl _).trans φ.2.symm
        | coe v =>
          rw [Subsingleton.elim v 0]
          exact X.σ_zero n _)
      continuous_toFun := (X.adjointStructureMap n 0).continuous
      continuous_invFun := (continuous_subtype_val).eval continuous_const }
  exact e.isWeakHomotopyEquiv

theorem σ_cubeToSphere (x : X.X n) (t : Fin (m + 1) → I) (s : I) :
    X.σ (n + (m + 1)) 1 (n + (m + 1) + 1) rfl (X.σ n (m + 1) (n + (m + 1)) rfl x (cubeToSphere m t))
      (SymmetricSpectrum.circleCoord.1 s) =
      X.σ n (m + 1 + 1) (n + (m + 1) + 1) rfl x (cubeToSphere (m + 1) (Fin.snoc t s)) := by
  have hi (h : Fin.snoc (α := fun _ => I) t s ∈ Cube.boundary (Fin (m + 1 + 1))) :
      cubeToSphere (m + 1) (Fin.snoc t s) = ∞ := (cubeToSphere_eq_infty_iff _ _).2 h
  generalize ha : cubeToSphere m t = a
  generalize hb : SymmetricSpectrum.circleCoord.1 s = b
  induction a using OnePoint.rec with
  | infty =>
    obtain ⟨i, h⟩ := (cubeToSphere_eq_infty_iff m t).1 ha
    rw [X.σ_infty, X.σ_base, hi ⟨i.castSucc, by simpa using h⟩, X.σ_infty]
  | coe a =>
    induction b using OnePoint.rec with
    | infty =>
      have h : cubeToSphere 0 (fun _ => s) = ∞ := (cubeToSphere_zero _).trans hb
      obtain ⟨i, h⟩ := (cubeToSphere_eq_infty_iff 0 _).1 h
      rw [X.σ_infty, hi ⟨Fin.last _, by simpa using h⟩, X.σ_infty]
    | coe b =>
      rw [X.σ_assoc]
      refine congrArg (X.σ _ _ _ _ x) ((cubeToSphere_eq_coe_iff _ _ _).2 fun i => ?_).symm
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, hb]
        exact congrArg _ (funext fun j => (congrArg b (Subsingleton.elim j 0)).trans
          (Fin.append_right a b 0).symm)
      | cast i =>
        rw [Fin.snoc_castSucc, (cubeToSphere_eq_coe_iff m t a).1 ha i]
        exact congrArg _ (funext fun _ => (Fin.append_left a b i).symm)

/-- The adjoint structure map of dimension `m` is the `m`-fold stabilisation. -/
theorem evalSphere_adjointTo (x : LevelClass X d n) (m : ℕ) :
    evalSphere m (piMap (adjointTo X rfl) (adjointTo_base X rfl) d x) = stabs x (m + 1) := by
  induction x using Quotient.inductionOn with
  | h p =>
    let r (m : ℕ) : GenLoop (Fin (d + (m + 1))) (X.X (n + (m + 1))) (X.base (n + (m + 1))) :=
      GenLoop.evalAlong (sphereCube m) (loopMap (adjointTo X rfl) (adjointTo_base X rfl) d p)
    change Quotient.mk _ (r m) = _
    induction m with
    | zero =>
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_)
      change X.σ n 1 (n + 1) rfl (p _) (cubeToSphere 0 _) = _
      rw [cubeToSphere_zero]
      rfl
    | succ m ih =>
      refine Eq.trans ?_ (congrArg stabMap ih)
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_)
      refine Eq.trans ?_ (σ_cubeToSphere _ _ _).symm
      change X.σ n (m + 2) _ rfl (p _) (cubeToSphere (m + 1) _) = _
      refine congrArg (fun s => X.σ n (m + 2) _ rfl _ (cubeToSphere (m + 1) s)) (funext fun i => ?_)
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        rfl
      | cast i =>
        rw [Fin.snoc_castSucc]
        rfl

theorem bijective_stabs (hX : ∀ d n, Function.Bijective (stabMap : LevelClass X d n → _)) :
    ∀ i, Function.Bijective fun x : LevelClass X d n => stabs x i
  | 0 => Function.bijective_id
  | i + 1 => (hX (d + i) (n + i)).comp (bijective_stabs hX i)

theorem bijective_adjointTo (hX : ∀ d n, Function.Bijective (stabMap : LevelClass X d n → _))
    (h : n + (m + 1) = k) (d : ℕ) :
    Function.Bijective (piMap (adjointTo X h) (adjointTo_base X h) d) := by
  subst h
  refine ((bijective_evalSphere m).of_comp_iff' _).1 ?_
  convert bijective_stabs hX (m + 1) using 1
  exact funext fun x => evalSphere_adjointTo x m

/-- If all stabilisations of `X` are bijective, the shifted loop spectrum of `X` is an
Ω-spectrum. -/
theorem isWeakHomotopyEquiv_adjointStructureMap
    (hX : ∀ d n, Function.Bijective (stabMap : LevelClass X d n → _)) (n m : ℕ) :
    ((loopSpectrum X).adjointStructureMap n m).IsWeakHomotopyEquiv := by
  cases m with
  | zero => exact isWeakHomotopyEquiv_adjointStructureMap_zero _ n
  | succ m =>
    have h : n + 1 + (m + 1) = n + (m + 1) + 1 := by omega
    exact DeltaGeneratedQuillen.isPiBijective_comp
      (isWeakHomotopyEquiv_loopsPostcomp_of_bijective (adjointTo X h) (adjointTo_base X h)
        (bijective_adjointTo hX h))
      (swapHomeo ∞ ∞ (X.base (n + (m + 1) + 1))).isWeakHomotopyEquiv

end OrthogonalSpectrum
