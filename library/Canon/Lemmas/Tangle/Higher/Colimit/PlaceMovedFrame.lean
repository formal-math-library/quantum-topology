import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFrame
import Canon.Lemmas.Tangle.Higher.Colimit.Mix
import Canon.Bordism.Higher.Framed

/-!
# The frames of a framed bordism on its way into spare coordinates

A framed bordism embedded in `ℝ^r × ℝ^k` gives at each point a frame of its vertical plane, the
inverse of its framing.  Padded into `ℝ^M × ℝ^k` and shifted by `q`, it starts a path of frames
through the coordinates before `q` to the last coordinates.  The comparison of the planes of this
path does not depend on `M` or `r`.

## Main definitions and results

* `HigherTangle.Bridge.entryBase`: the padded inverse of the framing.
* `HigherTangle.Bridge.entryPath`: the path from its shift to the last coordinates.
* `HigherTangle.Bridge.frameTransport_entryPath_congr`: its comparison is independent of the
  representative.
-/

open Module ProjectionPath Bundle

open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

section Index

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The inclusion of Euclidean spaces along an injection of index sets. -/
noncomputable def indexIncl (e : ι ↪ ι') : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι' :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.constr ℝ
      fun a => EuclideanSpace.single (e a) (1 : ℝ)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun ι ℝ).toBasis)
    (by simp [(EuclideanSpace.basisFun ι ℝ).orthonormal])
    (by
      simp only [Function.comp_def, Module.Basis.constr_basis]
      exact EuclideanSpace.orthonormal_single.comp _ e.injective)

omit [DecidableEq ι] in
/-- The values of the inclusion. -/
theorem indexIncl_apply (e : ι ↪ ι') (v : EuclideanSpace ℝ ι) :
    indexIncl e v = ∑ a, v a • EuclideanSpace.single (e a) (1 : ℝ) := by
  change (EuclideanSpace.basisFun ι ℝ).toBasis.constr ℝ _ v = _
  simp [Module.Basis.constr_apply_fintype]

/-- The inclusion at one of its indices. -/
theorem indexIncl_apply_apply (e : ι ↪ ι') (v : EuclideanSpace ℝ ι) (a : ι) :
    indexIncl e v (e a) = v a := by
  simp [indexIncl_apply, Pi.single_apply, e.injective.eq_iff]

omit [DecidableEq ι] in
/-- The inclusion vanishes at the other indices. -/
theorem indexIncl_apply_eq_zero (e : ι ↪ ι') (v : EuclideanSpace ℝ ι) {b : ι'}
    (hb : ∀ a, b ≠ e a) : indexIncl e v b = 0 := by
  simp [indexIncl_apply, hb]

end Index

variable {M M' k l q r r' : ℕ}

/-- The indices of `ℝ^(M+k)` among those of `ℝ^(M'+k)`. -/
def padEmb (h : M ≤ M') (k : ℕ) : Fin 0 ⊕ Fin (M + k) ↪ Fin 0 ⊕ Fin (M' + k) :=
  ⟨Sum.map id (Fin.addCases (fun i => Fin.castAdd k (i.castLE h)) fun j => Fin.natAdd M' j),
    Function.Injective.sumMap Function.injective_id fun a b hab => by
      have hv := congrArg Fin.val hab
      induction a using Fin.addCases <;> induction b using Fin.addCases <;>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
          Fin.val_castLE] at hv <;>
        exact Fin.ext (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)⟩

/-- The inclusion of `ℝ^(M+k)` in `ℝ^(M'+k)` that keeps the first and the last coordinates. -/
noncomputable def padIncl (h : M ≤ M') (k : ℕ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M' + k)) :=
  indexIncl (padEmb h k)

/-- The last coordinates of an included vector. -/
theorem padIncl_natAdd (h : M ≤ M') (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) (j : Fin k) :
    padIncl h k v (Sum.inr (Fin.natAdd M' j)) = v (Sum.inr (Fin.natAdd M j)) := by
  refine Eq.trans ?_ (indexIncl_apply_apply (padEmb h k) v (Sum.inr (Fin.natAdd M j)))
  simp [padIncl, padEmb]

/-- The first coordinates of an included vector. -/
theorem padIncl_castAdd (h : M ≤ M') (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k))) (i : Fin M') :
    padIncl h k v (Sum.inr (Fin.castAdd k i)) =
      if hi : (i : ℕ) < M then v (Sum.inr (Fin.castAdd k (⟨i, hi⟩ : Fin M))) else 0 := by
  split_ifs with hi
  · refine Eq.trans ?_
      (indexIncl_apply_apply (padEmb h k) v (Sum.inr (Fin.castAdd k (⟨i, hi⟩ : Fin M))))
    simp only [padIncl, padEmb, Function.Embedding.coeFn_mk, Sum.map_inr, Fin.addCases_left]
    rfl
  · refine indexIncl_apply_eq_zero _ v fun a ha => ?_
    rcases a with a | a
    · exact a.elim0
    simp only [padEmb, Function.Embedding.coeFn_mk, Sum.map_inr, Sum.inr.injEq] at ha
    induction a using Fin.addCases with
    | left a =>
      rw [Fin.addCases_left] at ha
      exact hi (by rw [Fin.castAdd_injective _ _ ha]; exact a.2)
    | right a =>
      rw [Fin.addCases_right] at ha
      have := congrArg Fin.val ha
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega

variable (M) in
/-- A vector of `ℝ^r × ℝ^k` padded into `ℝ^(M+k)`. -/
noncomputable def padVec (r k : ℕ) :
    ((Fin r → ℝ) × (Fin k → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Sum.elim (fun a => a.elim0)
        (Fin.addCases (fun i => extendZero r u.1 i) u.2))
      map_add' := fun u v => by
        ext a
        rcases a with a | a
        · exact a.elim0
        induction a using Fin.addCases with
        | left i => by_cases hi : (i : ℕ) < r <;> simp [extendZero, hi]
        | right j => simp
      map_smul' := fun c u => by
        ext a
        rcases a with a | a
        · exact a.elim0
        induction a using Fin.addCases with
        | left i => by_cases hi : (i : ℕ) < r <;> simp [extendZero, hi]
        | right j => simp }

/-- The first coordinates of a padded vector. -/
theorem padVec_castAdd (u : (Fin r → ℝ) × (Fin k → ℝ)) (i : Fin M) :
    padVec M r k u (Sum.inr (Fin.castAdd k i)) = extendZero r u.1 i := by
  simp [padVec]

/-- The last coordinates of a padded vector. -/
theorem padVec_natAdd (u : (Fin r → ℝ) × (Fin k → ℝ)) (j : Fin k) :
    padVec M r k u (Sum.inr (Fin.natAdd M j)) = u.2 j := by
  simp [padVec]

/-- The first coordinates of a padded vector moved by the derivative of a shift. -/
theorem shiftLin_padVec_castAdd (t : ℝ) (d : ℕ → ℝ) (u : (Fin r → ℝ) × (Fin k → ℝ)) (i : Fin M) :
    shiftLin M k q t d (padVec M r k u) (Sum.inr (Fin.castAdd k i)) =
      (1 - t) * extendZero r u.1 i +
        t * (if (i : ℕ) < q then 0 else d (i - q) * extendZero r u.1 (i - q)) := by
  rw [shiftLin_castAdd, padVec_castAdd, shiftCoord]
  by_cases hi : (i : ℕ) < q
  · rw [if_neg (not_le.2 hi), if_pos hi]
  · rw [if_pos (not_lt.1 hi), if_neg hi, padVec_castAdd]

/-- The derivative of a shift is injective on padded vectors. -/
theorem shiftLin_padVec_eq_zero (hM : q + r ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {d : ℕ → ℝ}
    (hd : ∀ i, 0 < d i) (u : (Fin r → ℝ) × (Fin k → ℝ))
    (h : shiftLin M k q t d (padVec M r k u) = 0) : u = 0 := by
  have h0 := eq_zero_of_shiftLin (padVec M r k u) hd ht h fun i hi => by
    rw [padVec_castAdd, extendZero_of_le _ (by omega)]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hi : (i : ℕ) < M := by omega
    have h1 := padVec_castAdd (M := M) u ⟨i, hi⟩
    rw [h0, extendZero_val] at h1
    exact h1.symm
  · have h1 := padVec_natAdd (M := M) u j
    rw [h0] at h1
    exact h1.symm

/-- Moved padded vectors of the same sequences agree after the inclusion. -/
theorem padIncl_shiftLin_padVec (h : M ≤ M') (hM : q + r ≤ M) (t : ℝ) {d d' : ℕ → ℝ}
    (hd : d = d') {u : (Fin r → ℝ) × (Fin k → ℝ)} {u' : (Fin r' → ℝ) × (Fin k → ℝ)}
    (hu : extendZero r u.1 = extendZero r' u'.1) (hv : u.2 = u'.2) :
    padIncl h k (shiftLin M k q t d (padVec M r k u)) =
      shiftLin M' k q t d' (padVec M' r' k u') := by
  subst hd
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    rw [padIncl_castAdd, shiftLin_padVec_castAdd, ← hu]
    split_ifs with hi hiq hiq
    · exact (shiftLin_padVec_castAdd t d u _).trans (by rw [if_pos hiq])
    · exact (shiftLin_padVec_castAdd t d u _).trans (by rw [if_neg hiq])
    · omega
    · rw [extendZero_of_le u.1 (show r ≤ (i : ℕ) by omega),
        extendZero_of_le u.1 (show r ≤ (i : ℕ) - q by omega)]
      simp
  | right j =>
    rw [padIncl_natAdd, shiftLin_natAdd, shiftLin_natAdd, padVec_natAdd, padVec_natAdd, hv]

/-- The first coordinates of a vector of the detour. -/
theorem auxIncl_castAdd (hkq : k ≤ q) (hqM : q ≤ M) (w : EuclideanSpace ℝ (Fin k)) (j : Fin M) :
    auxIncl hkq hqM w (Sum.inr (Fin.castAdd k j)) =
      if hj : q - k ≤ (j : ℕ) ∧ (j : ℕ) < q then w ⟨(j : ℕ) - (q - k), by omega⟩ else 0 := by
  split_ifs with hj
  · have hb : j = ⟨q - k + ((j : ℕ) - (q - k)), by omega⟩ := Fin.ext (by simp only; omega)
    conv_lhs => rw [hb]
    exact coordIncl_apply_apply _ w ⟨(j : ℕ) - (q - k), by omega⟩
  · refine coordIncl_apply_eq_zero _ w fun b hb => hj ?_
    have := congrArg Fin.val (Sum.inr_injective hb)
    change (j : ℕ) = q - k + (b : ℕ) at this
    omega

/-- The last coordinates of a vector of the detour vanish. -/
theorem auxIncl_natAdd (hkq : k ≤ q) (hqM : q ≤ M) (w : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    auxIncl hkq hqM w (Sum.inr (Fin.natAdd M j)) = 0 := by
  refine coordIncl_apply_eq_zero _ w fun b hb => ?_
  have := congrArg Fin.val (Sum.inr_injective hb)
  change M + (j : ℕ) = q - k + (b : ℕ) at this
  omega

/-- The coordinates of the detour are included in themselves. -/
theorem padIncl_auxIncl (h : M ≤ M') (hkq : k ≤ q) (hqM : q ≤ M) :
    (padIncl h k).toContinuousLinearMap.comp (auxIncl hkq hqM) = auxIncl hkq (hqM.trans h) := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    refine (padIncl_castAdd h _ i).trans ?_
    rw [auxIncl_castAdd hkq (hqM.trans h)]
    split_ifs with hi hj hj
    · exact (auxIncl_castAdd hkq hqM w _).trans (dif_pos hj)
    · exact (auxIncl_castAdd hkq hqM w _).trans (dif_neg hj)
    · omega
    · rfl
  | right j =>
    exact (padIncl_natAdd h _ j).trans ((auxIncl_natAdd hkq hqM w j).trans
      (auxIncl_natAdd hkq (hqM.trans h) w j).symm)

/-- The first coordinates of the frame of the last coordinates vanish. -/
theorem tailIncl_castAdd (w : EuclideanSpace ℝ (Fin k)) (i : Fin M) :
    tailIncl M k w (Sum.inr (Fin.castAdd k i)) = 0 :=
  coordIncl_apply_eq_zero _ w fun a h => by
    have := congrArg Fin.val (Sum.inr_injective h)
    simp only [Function.Embedding.coeFn_mk, Fin.val_natAdd, Fin.val_castAdd] at this
    omega

/-- The last coordinates are included in themselves. -/
theorem padIncl_tailIncl (h : M ≤ M') :
    (padIncl h k).toContinuousLinearMap.comp (tailIncl M k).toContinuousLinearMap =
      (tailIncl M' k).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    refine (padIncl_castAdd h _ i).trans ?_
    refine Eq.trans ?_ (tailIncl_castAdd (M := M') w i).symm
    split_ifs
    · exact tailIncl_castAdd w _
    · rfl
  | right j =>
    refine (padIncl_natAdd h _ j).trans ?_
    exact (coordIncl_apply_apply _ w j).trans (coordIncl_apply_apply (r := 0)
      ⟨Fin.natAdd M', Fin.natAdd_injective k M'⟩ w j).symm

variable {K : Fin k → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    r k k K l)

/-- The inverse of the framing at a point, as vectors of `ℝ^r × ℝ^k`. -/
noncomputable def entryVec (x : σ.M) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin r → ℝ) × (Fin k → ℝ) :=
  (verticalSpace σ.M x.1).subtype ∘ₗ (σ.triv x).symm.toLinearMap

/-- The inverse of the framing depends continuously on the point. -/
theorem continuous_entryVec (w : EuclideanSpace ℝ (Fin k)) :
    Continuous fun x : σ.M => entryVec σ x w := by
  have hs : Continuous fun x : σ.M => (TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x w :
      TotalSpace (EuclideanSpace ℝ (Fin k))
        (Bundle.Pullback σ.base (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))))) := by
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) σ.base).continuous_iff.2 ?_
    exact continuous_id.prodMk ((continuous_const (y := (⟨PUnit.unit, w⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin k))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))))).congr fun x => rfl)
  have h := σ.isHomeomorph_triv
  have e : ∀ x : σ.M, h.homeomorph.symm (TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x w) =
      ⟨(x.1, entryVec σ x w), x.2, ((σ.triv x).symm w).2⟩ := fun x => by
    refine h.homeomorph.injective ?_
    rw [Homeomorph.apply_symm_apply]
    exact (congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x)
      ((σ.triv x).apply_symm_apply w)).symm
  refine (continuous_snd.comp (continuous_subtype_val.comp (h.homeomorph.symm.continuous.comp
    hs))).congr fun x => ?_
  simp only [Function.comp_apply, e]

/-- The padded inverse of the framing at a point. -/
noncomputable def entryBase (M : ℕ) (x : σ.M) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  (padVec M r k).comp (LinearMap.toContinuousLinearMap (entryVec σ x))

/-- The frame at time `t` of a point that moves by a shift with the function `φ`. -/
noncomputable def entryFrame (M q : ℕ) (φ : ℝ → ℝ) (t : ℝ) (x : σ.M) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  (shiftLin M k q t fun j => deriv φ (extendZero r x.1.1 j)).comp (entryBase σ M x)

/-- The moved frames are injective. -/
theorem injective_entryFrame (hM : q + r ≤ M) {φ : ℝ → ℝ} (hφ : ∀ z, 0 < deriv φ z) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : σ.M) : Function.Injective (entryFrame σ M q φ t x) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h := shiftLin_padVec_eq_zero hM ht (fun j => hφ _) (entryVec σ x w) hw
  exact (σ.triv x).symm.map_eq_zero_iff.1 (Subtype.ext h)

/-- The moved frames are continuous in the point and the time. -/
theorem continuous_entryFrame {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : σ.M → ℝ}
    (ht : Continuous t) : Continuous fun x => entryFrame σ M q φ (t x) x := by
  refine (continuous_shiftLin ht fun j => (hφ.continuous_deriv (by simp)).comp ?_).clm_comp
    (continuous_clm_apply.2 fun w => (padVec M r k).continuous.comp (continuous_entryVec σ w))
  by_cases hj : j < r
  · simpa [extendZero, hj, Function.comp_def] using! (continuous_apply (⟨j, hj⟩ : Fin r)).comp
      (continuous_fst.comp continuous_subtype_val)
  · simpa [extendZero, hj] using! continuous_const (X := σ.M) (y := (0 : ℝ))

/-- The path of frames from the shifted frame of a point through the spare coordinates to the
last coordinates. -/
noncomputable def entryPath (hkq : k ≤ q) (hqM : q ≤ M) (x : σ.M) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  detour (auxIncl hkq hqM) (entryFrame σ M q squash 1 x) (tailIncl M k).toContinuousLinearMap τ

/-- The spare coordinates are read back. -/
theorem adjoint_auxIncl_comp_auxIncl (hkq : k ≤ q) (hqM : q ≤ M) :
    (ContinuousLinearMap.adjoint (auxIncl hkq hqM)).comp (auxIncl hkq hqM) = 1 := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rw [ContinuousLinearMap.comp_apply, auxIncl, adjoint_coordIncl]
  exact coordIncl_apply_apply _ w a

/-- Vectors that vanish before `q` are orthogonal to the spare coordinates. -/
theorem adjoint_auxIncl_comp_eq_zero (hkq : k ≤ q) (hqM : q ≤ M)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
    (hA : ∀ w (i : Fin M), (i : ℕ) < q → A w (Sum.inr (Fin.castAdd k i)) = 0) :
    (ContinuousLinearMap.adjoint (auxIncl hkq hqM)).comp A = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rw [ContinuousLinearMap.comp_apply, auxIncl, adjoint_coordIncl]
  exact hA w _ (by simp only; omega)

/-- The paths of frames are injective. -/
theorem injective_entryPath (hkq : k ≤ q) (hM : q + r ≤ M) (x : σ.M) (τ : unitInterval) :
    Function.Injective (entryPath σ hkq (le_of_add_le_left hM : q ≤ M) x τ) :=
  injective_detour (adjoint_auxIncl_comp_auxIncl hkq _)
    (adjoint_auxIncl_comp_eq_zero hkq _ _ fun _ _ hi => shiftLin_one_eq_zero _ hi)
    (adjoint_auxIncl_comp_eq_zero hkq _ _ fun w i _ => tailIncl_castAdd w i)
    (injective_entryFrame σ hM deriv_squash_pos ⟨zero_le_one, le_rfl⟩ x)
    (tailIncl M k).injective τ

/-- The paths of frames are continuous. -/
theorem continuous_entryPath (hkq : k ≤ q) (hqM : q ≤ M) :
    Continuous ↿(entryPath σ (M := M) hkq hqM) :=
  continuous_detour (e := auxIncl hkq hqM) (A₀ := fun x => entryFrame σ M q squash 1 x)
    (A₁ := fun _ => (tailIncl M k).toContinuousLinearMap)
    (continuous_entryFrame σ (t := fun _ => 1) contDiff_squash continuous_const) continuous_const

variable {σ} {l' : ℕ} {K' : Fin k → ℕ}
  {σ' : StrSimplex (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k)))
    r' k k K' l'}

/-- Moved frames of points that are the same in `ℝ^∞` agree after the inclusion. -/
theorem padIncl_entryFrame (h : M ≤ M') (hM : q + r ≤ M) {x : σ.M} {x' : σ'.M}
    (hx : extendZero r x.1.1 = extendZero r' x'.1.1)
    (hu : ∀ w, extendZero r (entryVec σ x w).1 = extendZero r' (entryVec σ' x' w).1 ∧
      (entryVec σ x w).2 = (entryVec σ' x' w).2) (φ : ℝ → ℝ) (t : ℝ) :
    (padIncl h k).toContinuousLinearMap.comp (entryFrame σ M q φ t x) =
      entryFrame σ' M' q φ t x' :=
  ContinuousLinearMap.ext fun w => padIncl_shiftLin_padVec h hM t (by rw [hx]) (hu w).1 (hu w).2

/-- **The comparison along the path does not depend on the representative.** -/
theorem frameTransport_entryPath_congr (h : M ≤ M') (hkq : k ≤ q) (hM : q + r ≤ M) {x : σ.M}
    {x' : σ'.M} (hx : extendZero r x.1.1 = extendZero r' x'.1.1)
    (hu : ∀ w, extendZero r (entryVec σ x w).1 = extendZero r' (entryVec σ' x' w).1 ∧
      (entryVec σ x w).2 = (entryVec σ' x' w).2) (τ : unitInterval) :
    frameTransport (entryPath σ' hkq ((le_of_add_le_left hM : q ≤ M).trans h) x') τ =
      frameTransport (entryPath σ hkq (le_of_add_le_left hM : q ≤ M) x) τ := by
  refine Eq.trans (congrArg (frameTransport · τ) (funext fun s => ?_))
    (frameTransport_isometry (padIncl h k) (entryPath σ hkq (le_of_add_le_left hM) x) τ)
  rw [entryPath, entryPath, ← comp_detour, padIncl_auxIncl h hkq,
    padIncl_entryFrame h hM hx hu, padIncl_tailIncl h]

end HigherTangle.Bridge
