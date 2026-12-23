/-
Coordinates of the two sides of a linear seam.
-/
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.Topology.TorusHom
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Split
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.EndCoord

/-!
# Coordinates of the two sides of a seam

Coordinates of an end which carry a class of the manifold around a linear seam determine
coordinates of the end across the seam which carry the same class and which differ from
them by the flip: the monomial map of the seam, continued by the reversal of the height, turns
one into the other, and both are positive since the two pieces lie with their orientations.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.IsClassCoord.exists_seam`,
  `SeibergWitten.TorsionSide.TorusManifold.IsPeriodCoord.exists_seam`: the coordinates across.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The flip as a linear equivalence. -/
private def flipEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := seamFlip
      invFun := seamFlip
      left_inv := seamFlip_seamFlip
      right_inv := seamFlip_seamFlip
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [seamFlip] <;> ring
      map_smul' := fun c v => by
        funext i
        fin_cases i <;> simp [seamFlip] }

private theorem flipEquiv_apply (y : Fin 3 → ℝ) : flipEquiv y = seamFlip y :=
  rfl

/-- The flip changes the signs of two basis vectors. -/
private theorem flipEquiv_single (j : Fin 3) :
    flipEquiv (Pi.single j 1) = (![1, -1, -1] : Fin 3 → ℝ) j • Pi.single j 1 := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [flipEquiv_apply, seamFlip]

/-- A monomial map of the torus, continued by the reversal of the height. -/
private def seamLinear (N : Matrix (Fin 2) (Fin 2) ℤ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![N 0 0 * v 0 + N 0 1 * v 1, N 1 0 * v 0 + N 1 1 * v 1, -v 2]
  map_add' u v := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp <;> ring

private theorem seamLinear_injective {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : N.det ≠ 0) :
    Injective (seamLinear N) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : (N 0 0 : ℝ) * v 0 + N 0 1 * v 1 = 0 := congrFun hv 0
  have h1 : (N 1 0 : ℝ) * v 0 + N 1 1 * v 1 = 0 := congrFun hv 1
  have h2 : -v 2 = 0 := congrFun hv 2
  have hd : (N 0 0 : ℝ) * N 1 1 - N 0 1 * N 1 0 ≠ 0 := by
    rw [Matrix.det_fin_two] at hN
    exact_mod_cast hN
  funext i
  fin_cases i
  · exact (mul_eq_zero.1 (show ((N 0 0 : ℝ) * N 1 1 - N 0 1 * N 1 0) * v 0 = 0 by
      linear_combination (N 1 1 : ℝ) * h0 - (N 0 1 : ℝ) * h1)).resolve_left hd
  · exact (mul_eq_zero.1 (show ((N 0 0 : ℝ) * N 1 1 - N 0 1 * N 1 0) * v 1 = 0 by
      linear_combination (N 0 0 : ℝ) * h1 - (N 1 0 : ℝ) * h0)).resolve_left hd
  · exact neg_eq_zero.1 h2

private theorem torusCover_seamLinear (N : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 3 → ℝ) :
    (torusCover (seamLinear N v)).1 = Torus.monomialMap N (torusCover v).1 := by
  rw [Torus.monomialMap_apply]
  simp only [torusCover, seamLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← Circle.exp_intCast_mul, ← Circle.exp_add]
  refine Prod.ext ?_ ?_ <;> exact congrArg Circle.exp (by ring)

/-- A differential which keeps orientations carries a positive basis to a positive one. -/
private theorem exists_basis_of_preserves {M N : TorusManifold} {f : C(N.carrier, M.carrier)}
    (hf : N.orientation.Preserves M.orientation f) {e : Fin 3 → N.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = N.orientation.toFun x)
    (x : N.carrier) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) f x v) ∧
      (Basis.reindex (Basis.map (he.toBasisAt (mem_univ x)) A)
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun (f x) := by
  obtain ⟨A, hA, hAo⟩ := hf x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ x)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    B.reindex (finCongr finrank_euclideanSpace_fin.symm)
  refine ⟨A₀, hA, ?_⟩
  have key : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A₀ b.orientation) =
        ((B.map A₀).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    ext j
    simp [b]
  refine key.symm.trans (Eq.trans ?_ hAo)
  exact congrArg (fun o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin _) =>
    _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)
      (_root_.Orientation.map _ A₀ o)) (ho x)

private theorem det_collarMatrix {N : TorusManifold} {e : Fin 3 → N.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (Φ : (Fin 3 → ℝ) → N.carrier) (y : Fin 3 → ℝ) :
    (collarMatrix he Φ y).det = (he.toBasisAt (mem_univ (Φ y))).det
      fun j => mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single j 1) := by
  have h : collarMatrix he Φ y = ((he.toBasisAt (mem_univ (Φ y))).toMatrix
      fun j => mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single j 1))ᵀ := by
    ext j k
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    exact he.coeff_apply_of_mem (mem_univ (Φ y))
      (fun _ => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single j 1) : EuclideanSpace ℝ (Fin 3))) k
  rw [h, Matrix.det_transpose, Basis.det_apply]

/-- Two positively placed maps which differ by the flip have coordinate fields of one sign. -/
private theorem det_collarMatrix_pos_flip {M N N' : TorusManifold}
    {f : C(N.carrier, M.carrier)} {f' : C(N'.carrier, M.carrier)}
    (hfd : MDifferentiable (𝓡 3) (𝓡 3) f) (hfd' : MDifferentiable (𝓡 3) (𝓡 3) f')
    (hf : N.orientation.Preserves M.orientation f) (hf' : N'.orientation.Preserves M.orientation f')
    {e : Fin 3 → N.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = N.orientation.toFun x)
    {e' : Fin 3 → N'.Field} (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = N'.orientation.toFun x)
    {Φ : (Fin 3 → ℝ) → N.carrier} {Φ' : (Fin 3 → ℝ) → N'.carrier} {y : Fin 3 → ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ (seamFlip y))
    (hΦ' : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ' y)
    (h : f' ∘ Φ' = (f ∘ Φ) ∘ flipEquiv) (hpos : 0 < (collarMatrix he Φ (seamFlip y)).det) :
    0 < (collarMatrix he' Φ' y).det := by
  obtain ⟨A, hA, hAo⟩ := exists_basis_of_preserves hf he ho (Φ (seamFlip y))
  obtain ⟨A', hA', hAo'⟩ := exists_basis_of_preserves hf' he' ho' (Φ' y)
  set c := Basis.map (he.toBasisAt (mem_univ (Φ (seamFlip y)))) A with hc
  set c' := Basis.map (he'.toBasisAt (mem_univ (Φ' y))) A' with hc'
  have hone : 0 < c'.det c := by
    have e0 : f (Φ (seamFlip y)) = f' (Φ' y) := (congrFun h y).symm
    have key : ∀ z z' : M.carrier, z = z' →
        (M.orientation.toFun z :
          _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin _)) = M.orientation.toFun z' :=
      fun z z' hz => by subst hz; rfl
    have := hAo'.trans ((key _ _ e0.symm).trans hAo.symm)
    rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex] at this
    simpa [Function.comp_def] using this
  set w : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun j => mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ (seamFlip y) (Pi.single j 1)
  set w' : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun j => mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ' y (Pi.single j 1)
  have hw : ∀ j, A' (w' j) = (![1, -1, -1] : Fin 3 → ℝ) j • A (w j) := fun j => by
    have h1 := ((hfd' (Φ' y)).hasMFDerivAt.comp y hΦ'.hasMFDerivAt).mfderiv
    have h2 := (((hfd (Φ (seamFlip y))).hasMFDerivAt.comp (seamFlip y) hΦ.hasMFDerivAt).comp y
      (hasMFDerivAt_iff_hasFDerivAt.2 flipEquiv.hasFDerivAt)).mfderiv
    rw [h] at h1
    have h3 := DFunLike.congr_fun (h1.symm.trans h2) (Pi.single j 1)
    rw [hA', hA]
    refine h3.trans ?_
    show mfderiv (𝓡 3) (𝓡 3) f _ (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ (seamFlip y)
      (flipEquiv (Pi.single j 1))) = _
    rw [flipEquiv_single]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) f _) (map_smul _ _ _)).trans (map_smul _ _ _)
  have hd : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      c.det (fun j => A (v j)) = (he.toBasisAt (mem_univ (Φ (seamFlip y)))).det v := fun v => by
    refine (Basis.det_map _ A _).trans ?_
    exact congrArg _ (funext fun j => A.symm_apply_apply (v j))
  have hd' : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      c'.det (fun j => A' (v j)) = (he'.toBasisAt (mem_univ (Φ' y))).det v := fun v => by
    refine (Basis.det_map _ A' _).trans ?_
    exact congrArg _ (funext fun j => A'.symm_apply_apply (v j))
  rw [det_collarMatrix] at hpos ⊢
  rw [← hd w] at hpos
  rw [← hd' w', funext hw, AlternatingMap.map_smul_univ, (c'.det).eq_smul_basis_det c]
  simp only [AlternatingMap.smul_apply, Fin.prod_univ_three, smul_eq_mul]
  simp
  exact mul_pos hone hpos

namespace TorusManifold

variable {M P P' : TorusManifold} {ι : C(P.carrier, M.carrier)} {ι' : C(P'.carrier, M.carrier)}
  {i : Fin P.numEnds} {i' : Fin P'.numEnds}
  {σ : Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus}
  {e : Fin 3 → P.Field} {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {e' : Fin 3 → P'.Field}
  {n n' : ℕ} {b : Basis (Fin n) ℤ P.H} {b' : Basis (Fin n') ℤ P'.H}
  {x : Fin n → ℝ} {x' : Fin n' → ℝ} {C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- **Coordinates across a linear seam**: coordinates of one side which carry a class of the
manifold around it give such coordinates of the other side differing by the flip, and these keep
the field along the end if the first do. -/
theorem IsClassCoord.exists_seam (hC : P.IsClassCoord he b x i C)
    (hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (hιo : P.orientation.Preserves M.orientation ι)
    (hι' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι') (hιo' : P'.orientation.Preserves M.orientation ι')
    (hσ : ∀ a c, σ (a * c) = σ a * σ c)
    (hseam : ∀ q t, ι (P.torusEnd i (q, t)) = ι' (P'.torusEnd i' (σ q, -t)))
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun z)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ z, ((he'.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P'.orientation.toFun z)
    (Λ : M.H →+ ℝ) (hx : ∀ g, b.constr ℤ x g = Λ (mapH ι g))
    (hx' : ∀ g, b'.constr ℤ x' g = Λ (mapH ι' g)) :
    ∃ C', P'.IsClassCoord he' b' x' i' C' ∧
      (∀ y, σ (torusCover (C y)).1 = (torusCover (C' (seamFlip y))).1) ∧
      (C (Pi.single 2 1) = Pi.single 2 1 → C' (Pi.single 2 1) = Pi.single 2 1) := by
  obtain ⟨N, hN, hodd⟩ := Torus.exists_eq_monomialMap_of_map_mul
    ⟨σ, σ.continuous⟩ σ.injective hσ
  have hN' : ∀ q, σ q = Torus.monomialMap N q := DFunLike.congr_fun hN
  have hN0 : N.det ≠ 0 := fun h => by simp [h] at hodd
  set L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo (seamLinear N) (seamLinear_injective hN0)).toContinuousLinearEquiv
  have hL : ∀ v, L v = seamLinear N v := fun v => rfl
  set C' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := (flipEquiv.trans C).trans L
  have hC' : ∀ v, C' v = seamLinear N (C (seamFlip v)) := fun v => rfl
  have hsymm : ∀ v, C'.symm v = seamFlip (C.symm (L.symm v)) := fun v => rfl
  have hrel : ∀ y, σ (torusCover (C y)).1 = (torusCover (C' (seamFlip y))).1 := fun y => by
    rw [hC', seamFlip_seamFlip, torusCover_seamLinear, hN']
  have htwo : ∀ y, C' y 2 = y 2 := fun y => by
    rw [hC']
    show -C (seamFlip y) 2 = y 2
    rw [hC.apply_two]
    exact neg_neg (y 2)
  have hlin : ∀ a c : ℝ, seamLinear N ![a, c, 0] =
      ![N 0 0 * a + N 0 1 * c, N 1 0 * a + N 1 1 * c, 0] := fun a c => by
    funext l
    fin_cases l <;> simp [seamLinear]
  refine ⟨C', ⟨htwo, ?_, ?_, ?_⟩, hrel, fun h2 => ?_⟩
  · refine Dense.mono ?_ ((Homeomorph.neg ℝ).surjective.denseRange.dense_image (Homeomorph.neg ℝ).continuous
      hC.dense)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨(N 0 0 * k.1 + N 0 1 * k.2, N 1 0 * k.1 + N 1 1 * k.2), ?_⟩
    have e0 : L.symm ![((N 0 0 * k.1 + N 0 1 * k.2 : ℤ) : ℝ),
        ((N 1 0 * k.1 + N 1 1 * k.2 : ℤ) : ℝ), 0] = ![(k.1 : ℝ), k.2, 0] := by
      rw [L.symm_apply_eq, hL, hlin]
      push_cast
      rfl
    show C'.symm _ 1 = -_
    rw [hsymm, e0]
    rfl
  · intro y hy
    have hΦ : ∀ (P : TorusManifold) (i : Fin P.numEnds) (D : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) z,
        MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i D) z := fun P i D z =>
      (((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover).comp
        D.contDiff.contMDiff).mdifferentiableAt (by simp)
    refine det_collarMatrix_pos_flip (hι.mdifferentiable (by simp)) (hι'.mdifferentiable (by simp))
      hιo hιo' he ho he' ho' (hΦ P i C _) (hΦ P' i' C' _) ?_
      (hC.det_pos _ (mem_slab.2 ?_))
    · funext v
      show ι' (P'.torusEnd i' (torusCover (C' v))) =
        ι (P.torusEnd i (torusCover (C (seamFlip v))))
      rw [show torusCover (C (seamFlip v)) = ((torusCover (C (seamFlip v))).1, C (seamFlip v) 2)
        from rfl, hseam, hrel, seamFlip_seamFlip, hC.apply_two]
      refine congrArg (fun t => ι' (P'.torusEnd i' t)) (Prod.ext rfl ?_)
      show C' v 2 = -seamFlip v 2
      rw [htwo]
      exact (neg_neg _).symm
    · simpa [seamFlip, abs_neg] using mem_slab.1 hy
  · intro p q hp hq c
    set g : C(Torus, Torus) := ⟨σ, σ.continuous⟩
    set gi : C(Torus, Torus) := ⟨σ.symm, σ.symm.continuous⟩
    set c₀ := integralH1.map gi c
    have hg : g.comp gi = ContinuousMap.id Torus :=
      ContinuousMap.ext fun t => σ.apply_symm_apply t
    have hc : integralH1.map g c₀ = c := by
      rw [← integralH1.map_comp_apply, hg, integralH1.map_id]
      rfl
    have hwind : ∀ {F : Torus → ℂ} {w : integralH1 Torus →+ ℤ} {m₀ m₁ : ℤ}, IsWindingHom F w →
        (∀ t, F (σ t) = (t.1 : ℂ) ^ m₀ * (t.2 : ℂ) ^ m₁) → w c = m₀ * p c₀ + m₁ * q c₀ := by
      intro F w m₀ m₁ hw hF
      have h := hw.comp_continuousMap g
      rw [show (fun t => F (g t)) = fun t : Torus => (t.1 : ℂ) ^ m₀ * (t.2 : ℂ) ^ m₁ from
        funext hF] at h
      refine (congrArg w hc.symm).trans ?_
      exact winding_monomial_eq h hp hq c₀
    have hpc := hwind hp fun t => by
      rw [hN', Torus.monomialMap_apply, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow]
    have hqc := hwind hq fun t => by
      rw [hN', Torus.monomialMap_apply, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow]
    have e0 : L.symm ![(p c : ℝ), q c, 0] = ![(p c₀ : ℝ), q c₀, 0] := by
      rw [L.symm_apply_eq, hL, hlin, hpc, hqc]
      push_cast
      rfl
    have hloop : ι.comp ((P.torus i).comp gi) = ι'.comp (P'.torus i') :=
      ContinuousMap.ext fun t => by
        show ι (P.torusEnd i (σ.symm t, 0)) = ι' (P'.torusEnd i' (t, 0))
        rw [hseam, neg_zero, σ.apply_symm_apply]
    have e1 : mapH ι' (P'.classMap (integralH1.map (P'.torus i') c)) =
        mapH ι (P.classMap (integralH1.map (P.torus i) c₀)) := by
      rw [mapH_classMap, mapH_classMap, ← integralH1.map_comp_apply, ← hloop,
        integralH1.map_comp_apply, integralH1.map_comp_apply]
    rw [hx', e1, ← hx, hC.periods_eq p q hp hq c₀, hsymm, e0]
    rfl
  · rw [hC', ← flipEquiv_apply, flipEquiv_single, map_smul, h2]
    funext l
    fin_cases l <;> simp [seamLinear]

/-- **Adapted coordinates across a linear seam.** -/
theorem IsPeriodCoord.exists_seam (hC : P.IsPeriodCoord he b x i C)
    (hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (hιo : P.orientation.Preserves M.orientation ι)
    (hι' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι') (hιo' : P'.orientation.Preserves M.orientation ι')
    (hσ : ∀ a c, σ (a * c) = σ a * σ c)
    (hseam : ∀ q t, ι (P.torusEnd i (q, t)) = ι' (P'.torusEnd i' (σ q, -t)))
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun z)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ z, ((he'.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P'.orientation.toFun z)
    (Λ : M.H →+ ℝ) (hx : ∀ g, b.constr ℤ x g = Λ (mapH ι g))
    (hx' : ∀ g, b'.constr ℤ x' g = Λ (mapH ι' g)) :
    ∃ C', P'.IsPeriodCoord he' b' x' i' C' ∧
      ∀ y, σ (torusCover (C y)).1 = (torusCover (C' (seamFlip y))).1 :=
  let ⟨C', hC', hrel, htwo⟩ :=
    hC.toIsClassCoord.exists_seam hι hιo hι' hιo' hσ hseam ho he' ho' Λ hx hx'
  ⟨C', ⟨hC', htwo hC.single_two⟩, hrel⟩

end TorusManifold

end SeibergWitten.TorsionSide

end
