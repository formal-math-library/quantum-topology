/-
Multiplication by a central character keeps the orientations of the irreducible loci.
-/
import Canon.Lemmas.SU2Rep.LocusSign
import Canon.Lemmas.Walker.Sweep.CentralTwist
import Canon.Lemmas.Walker.Sweep.ClassDiffeomorph

/-!
# Multiplication by a central character on the irreducible loci

Multiplication by a character `ε` with values `1` and `-1` induces a diffeomorphism of the
irreducible locus of a group.  It keeps the orientation that a presentation induces and the one of
the symplectic form, as these depend on a representation only through its adjoint action.

## Main results

* `ComparisonTheorems.Walker.exists_central_diffeomorph`
* `ComparisonTheorems.Walker.preserves_central_of_isPresentationOrientation`
* `ComparisonTheorems.Walker.preserves_central_of_isSymplecticOrientation`
-/

open Matrix SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {ε : Γ →* Circle} {n : ℕ}

/-- Multiplication by a character with values `1` and `-1` is a diffeomorphism of the irreducible
locus. -/
theorem exists_central_diffeomorph [HasTraceCharts Γ n] (hΓ : HasTangentCharts Γ n)
    (hε : ε ^ 2 = 1) : ∃ T : irreducibleLocus Γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ,
      ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
        (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ) := by
  obtain ⟨ψ, -, hψ⟩ := exists_classDiffeomorph hΓ (isSmoothFamily_centralMul hε)
    (isSmoothFamily_centralMul hε) (fun _ => centralMul_conj hε)
    (fun _ _ => (isIrreducible_centralMul_iff hε).2)
    (fun _ _ => (isIrreducible_centralMul_iff hε).2) (fun _ => centralMul_centralMul hε)
    fun _ => centralMul_centralMul hε
  exact ⟨ψ 0, hψ 0⟩

/-! ### Orientations -/

/-- The values of a character with values `1` and `-1` as real numbers. -/
theorem coe_eq_one_or_of_sq (hε : ε ^ 2 = 1) (γ : Γ) : (ε γ : ℂ) = 1 ∨ (ε γ : ℂ) = -1 := by
  rw [← sq_eq_one_iff, ← Circle.coe_pow]
  exact congrArg Subtype.val (DFunLike.congr_fun hε γ)

/-- The derivatives of trace functions at a multiplied representation. -/
theorem traceTangent_centralMul (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (γ : Fin n → Γ) (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    traceTangent (centralMul hε ρ) γ f i = (ε (γ i) : ℂ).re * traceTangent ρ γ f i := by
  have h : (ε (γ i) : ℂ).im = 0 := by
    rcases coe_eq_one_or_of_sq hε (γ i) with h | h <;> simp [h]
  rw [traceTangent_apply, traceTangent_apply, coe_centralMul_apply, mul_smul_comm, trace_smul,
    smul_eq_mul, Complex.mul_re, h, zero_mul, sub_zero]

/-- The adjoint action of a multiplied representation. -/
theorem centralMul_mul_mul_inv (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (centralMul hε ρ γ).1 * X * (centralMul hε ρ γ)⁻¹.1 = (ρ γ).1 * X * (ρ γ)⁻¹.1 := by
  rw [← map_inv, ← map_inv, coe_centralMul_apply, coe_centralMul_apply, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← Circle.coe_mul, ← map_mul, mul_inv_cancel, map_one,
    Circle.coe_one, one_smul]

/-- The crossed homomorphisms of a multiplied representation. -/
theorem cocycles_centralMul (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    cocycles (centralMul hε ρ) = cocycles ρ := by
  ext f
  simp only [mem_cocycles_iff, centralMul_mul_mul_inv]

variable [HasTraceCharts Γ n]

/-- The differential of the multiplication sends the tangent vector of a crossed homomorphism to
that of the same crossed homomorphism. -/
theorem mfderiv_central (hΓ : HasTangentCharts Γ n) (hε : ε ^ 2 = 1)
    {T : irreducibleLocus Γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hT : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ))
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hρ' : RepSpace.mk (centralMul hε ρ) ∈ irreducibleLocus Γ)
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ) :
    mfderiv (𝓡 n) (𝓡 n) T ⟨RepSpace.mk ρ, hρ⟩ (tangentOfCocycle hρ f) =
      tangentOfCocycle hρ' f := by
  refine hΓ.mfderiv_eq_tangentOfCocycle (T.contMDiff.mdifferentiable (by simp) _) hρ'
    (Subtype.ext (hT ρ hρ)) _ fun γ => ?_
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (diagonal fun i => (ε (γ i) : ℂ).re)).toContinuousLinearMap
  have hD : ∀ v i, D v i = (ε (γ i) : ℂ).re * v i := fun v i => by
    simp [D, Matrix.toLpLin_apply, mulVec_diagonal]
  have hcomp : traceCoord γ ∘ T = D ∘ traceCoord γ := by
    funext ⟨_, σ, rfl, hσ⟩
    refine PiLp.ext fun i => (congrArg (RepSpace.trace (γ i)) (hT σ ⟨σ, rfl, hσ⟩)).trans ?_
    refine Eq.trans ?_ (hD _ i).symm
    change ((centralMul hε σ (γ i)).1.trace).re = _ * ((σ (γ i)).1.trace).re
    rw [coe_centralMul_apply, trace_smul, smul_eq_mul, Complex.mul_re]
    rcases coe_eq_one_or_of_sq hε (γ i) with h | h <;> simp [h]
  have h1 := (D.hasFDerivAt (x := traceCoord γ ⟨RepSpace.mk ρ, hρ⟩)).hasMFDerivAt.comp
    (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
    ((contMDiff_traceCoord_locus (n := n) γ).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hcomp, h1.mfderiv]
  refine PiLp.ext fun i => ?_
  rw [traceTangent_centralMul hε, ← hΓ.mfderiv_traceCoord hρ γ hf]
  exact hD _ i

omit [HasTraceCharts Γ n] in
/-- Some trace functions increase along an independent frame of more than one member, or of none. -/
theorem exists_traceTangentDet_pos (hn : n ≠ 1) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {γ : Fin n → Γ} {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (h : traceTangentDet ρ γ f ≠ 0) :
    ∃ γ', 0 < traceTangentDet ρ γ' f := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  swap
  · exact ⟨γ, hgt⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp [traceTangentDet] at hlt
    linarith
  have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨γ ∘ Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, by omega⟩, ?_⟩
  have h1 := det_permute (Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, by omega⟩)
    (Matrix.of fun i j => traceTangent ρ γ (f j) i)
  rw [Equiv.Perm.sign_swap hne] at h1
  refine lt_of_lt_of_eq (neg_pos.2 hlt) (Eq.trans ?_ (h1.symm.trans ?_))
  · simp [traceTangentDet]
  · exact congrArg det (Matrix.ext fun i j => by simp [traceTangent_apply])

/-- Let `P` say which frames of crossed homomorphisms are positive, and let it not change under
multiplication by `ε`.  Then multiplication by `ε` keeps the orientation that `P` describes. -/
theorem preserves_central_of_frames (hn : n ≠ 1) (hΓ : HasTangentCharts Γ n) (hε : ε ^ 2 = 1)
    {T : irreducibleLocus Γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hT : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ))
    {P : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → (Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) → Prop}
    (hP : ∀ ρ f, P ρ f → P (centralMul hε ρ) f)
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (H : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (∃ γ f, (∀ j, f j ∈ cocycles ρ) ∧ P ρ f ∧ 0 < traceTangentDet ρ γ f) ∧
      ∀ γ f, (∀ j, f j ∈ cocycles ρ) → P ρ f → 0 < traceTangentDet ρ γ f →
        o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩) :
    o.Preserves o T := by
  classical
  rintro ⟨_, ρ, rfl, hirr⟩
  have hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ := ⟨ρ, rfl, hirr⟩
  have hρ' : RepSpace.mk (centralMul hε ρ) ∈ irreducibleLocus Γ :=
    ⟨_, rfl, (isIrreducible_centralMul_iff hε).2 hirr⟩
  obtain ⟨⟨γ, f, hf, hPf, hpos⟩, hγ⟩ := H ρ hρ
  have hf' : ∀ j, f j ∈ cocycles (centralMul hε ρ) := by rwa [cocycles_centralMul]
  -- words that are positive at the multiplied representation
  obtain ⟨γ', hpos'⟩ : ∃ γ', 0 < traceTangentDet (centralMul hε ρ) γ' f := by
    refine exists_traceTangentDet_pos hn (γ := γ) ?_
    have h := det_mul_column (fun i => (ε (γ i) : ℂ).re)
      (Matrix.of fun i j => traceTangent ρ γ (f j) i)
    simp only [of_apply, ← traceTangent_centralMul hε] at h
    rw [traceTangentDet, h]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) hpos.ne'
    rcases coe_eq_one_or_of_sq hε (γ i) with h | h <;> simp [h]
  have h1 := hΓ.locusSign_eq_sign hρ (hγ γ f hf hPf hpos) hf hpos
  have h2 := hΓ.locusSign_eq_sign hρ' ((H _ hρ').2 γ' f hf' (hP ρ f hPf) hpos') hf' hpos'
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) T ⟨RepSpace.mk ρ, hρ⟩
  have hdet : traceTangentDet (centralMul hε ρ)
      (chartWords (n := n) ⟨RepSpace.mk (centralMul hε ρ), hρ'⟩) f =
        LinearMap.det L.toLinearMap *
          traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f := by
    unfold traceTangentDet
    rw [← det_of_apply_linearMap]
    exact congrArg det (Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i)
      (mfderiv_central hΓ hε hT hρ hρ' (hf j)).symm)
  refine (Manifold.carriesOrientation_iff_sign_det (modelOrientation n)
    (o.toFun ⟨RepSpace.mk ρ, hρ⟩) (o.toFun (T ⟨RepSpace.mk ρ, hρ⟩)) L).2 ?_
  change locusSign o (T ⟨RepSpace.mk ρ, hρ⟩) = locusSign o ⟨RepSpace.mk ρ, hρ⟩ * _
  rw [show T ⟨RepSpace.mk ρ, hρ⟩ = ⟨_, hρ'⟩ from Subtype.ext (hT ρ hρ), h1, h2, hdet, sign_mul,
    mul_comm]

/-- Multiplication by a character with values `1` and `-1` keeps the orientation induced by a
presentation. -/
theorem preserves_central_of_isPresentationOrientation (hn : n ≠ 1) (hΓ : HasTangentCharts Γ n)
    (hε : ε ^ 2 = 1) {T : irreducibleLocus Γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hT : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ))
    {F : Type*} [Group F] {m k : ℕ} {c : FreeGroupBasis (Fin m) F} {r : Fin k → F} {p : F →* Γ}
    {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)} (ho : IsPresentationOrientation c r p o) :
    o.Preserves o T := by
  refine preserves_central_of_frames hn hΓ hε hT (P := fun ρ f =>
    ∃ (h : 3 + (n + k * 3) = m * 3) (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i e, ν i e ∈ cocycles (ρ.comp p)) ∧
      (∀ i e i', ν i e (r i') = if i = i' then su2Basis e else 0) ∧
      0 < Matrix.det (Matrix.of fun q s : Fin (m * 3) =>
        cocycleCoord c (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s))
    (fun ρ f => ?_) fun ρ hρ => ?_
  · rintro ⟨h, ν, hν, hνr, hdet⟩
    have hε' : ε.comp p ^ 2 = 1 := MonoidHom.ext fun x => DFunLike.congr_fun hε (p x)
    have e1 : (centralMul hε ρ).comp p = centralMul hε' (ρ.comp p) := rfl
    have e2 : orbitCocycle (centralMul hε' (ρ.comp p)) = orbitCocycle (ρ.comp p) := by
      funext e x
      simp only [orbitCocycle, centralMul_mul_mul_inv]
    refine ⟨h, ν, fun i e => ?_, hνr, ?_⟩
    · rw [e1, cocycles_centralMul]
      exact hν i e
    · simpa only [e1, presentationFrame, e2] using hdet
  · obtain ⟨⟨γ, h, f, ν, hf, hν, hνr, hdet, hpos⟩, H⟩ := ho.2.2 ρ hρ
    exact ⟨⟨γ, f, hf, ⟨h, ν, hν, hνr, hdet⟩, hpos⟩, fun γ f hf ⟨h, ν, hν, hνr, hdet⟩ hpos =>
      H γ ⟨h, f, ν, hf, hν, hνr, hdet, hpos⟩⟩

/-- Multiplication by a character with values `1` and `-1` keeps the orientation of the symplectic
form. -/
theorem preserves_central_of_isSymplecticOrientation (hn : n ≠ 1) (hΓ : HasTangentCharts Γ n)
    (hε : ε ^ 2 = 1) {T : irreducibleLocus Γ ≃ₘ⟮𝓡 n, 𝓡 n⟯ irreducibleLocus Γ}
    (hT : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ))
    {g : ℕ} {a b : Fin g → Γ} {o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (ho : IsSymplecticOrientation a b o) : o.Preserves o T := by
  obtain ⟨hab, H⟩ := ho
  refine preserves_central_of_frames hn hΓ hε hT (P := fun ρ f =>
    (Matrix.of fun i j => goldmanForm a b ρ (f i) (f j)) = symplecticMatrix n)
    (fun ρ f h => ?_) fun ρ hρ => ?_
  · have e : SU2Rep.cupForm (centralMul hε ρ) = SU2Rep.cupForm ρ := by
      funext u v x y
      rw [SU2Rep.cupForm, SU2Rep.cupForm, centralMul_mul_mul_inv]
    have e' : goldmanForm a b (centralMul hε ρ) = goldmanForm a b ρ := by
      funext u v
      rw [goldmanForm, goldmanForm, e]
    rwa [e']
  · obtain ⟨⟨γ, f, hf, hpos⟩, H⟩ := H ρ hρ
    exact ⟨⟨γ, fun j => (f j).1, fun j => (f j).2, hf, hpos⟩, fun γ f hf h hpos =>
      H γ ⟨fun j => ⟨f j, hf j⟩, h, hpos⟩⟩

/-! ### Maps of irreducible classes -/

omit [HasTraceCharts Γ n] in
/-- Maps of classes are intertwined by the multiplications when the maps of representations are. -/
theorem central_comp_eq {G : Type*} [Group G] {η : G →* Circle} (hε : ε ^ 2 = 1) (hη : η ^ 2 = 1)
    {f f' : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hff' : ∀ σ, f' (centralMul hη σ) = centralMul hε (f σ))
    {r r' : irreducibleLocus G → irreducibleLocus Γ}
    (hr : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (r ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f σ))
    (hr' : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (r' ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f' σ))
    {T : irreducibleLocus Γ → irreducibleLocus Γ}
    (hT : ∀ ρ (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
      (T ⟨RepSpace.mk ρ, hρ⟩).1 = RepSpace.mk (centralMul hε ρ))
    {S : irreducibleLocus G → irreducibleLocus G}
    (hS : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (S ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (centralMul hη σ)) : T ∘ r = r' ∘ S := by
  funext ⟨x, σ, hx, hσ⟩
  subst hx
  have hσ' : RepSpace.mk σ ∈ irreducibleLocus G := ⟨σ, rfl, hσ⟩
  have hS' : RepSpace.mk (centralMul hη σ) ∈ irreducibleLocus G := hS σ hσ' ▸ (S _).2
  have hr₁ : RepSpace.mk (f σ) ∈ irreducibleLocus Γ := hr σ hσ' ▸ (r _).2
  have e1 : r ⟨RepSpace.mk σ, hσ'⟩ = ⟨_, hr₁⟩ := Subtype.ext (hr σ hσ')
  have e2 : S ⟨RepSpace.mk σ, hσ'⟩ = ⟨_, hS'⟩ := Subtype.ext (hS σ hσ')
  refine Subtype.ext ?_
  change (T (r ⟨RepSpace.mk σ, hσ'⟩)).1 = (r' (S ⟨RepSpace.mk σ, hσ'⟩)).1
  rw [e1, e2, hT, hr', hff']

end ComparisonTheorems.Walker
