/-
Representations of the group of a hyperbolic manifold and volumes of weighted tetrahedra.
-/
import Canon.Manifold3.GromovNorm.Proofs.Smearing.CutVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.RegularShape
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.SmearedCocycle

/-!
# Representation volumes and weighted tetrahedra

Finitely many tetrahedra in the universal cover of a hyperbolic manifold carry weights for which the
weighted sum of their boundaries vanishes in the manifold, up to triangles with vertices near one
cusp.  A map of the universal cover and one of the points at infinity with the same holonomy give
each tetrahedron a signed volume, with the vertices near a cusp moved to infinity.  The weighted sum
of these volumes is proportional to the volume of the holonomy.

## Main definitions

* `RefinedNotions.pointForm`: images of points, some of them moved to infinity.

## Main results

* `RefinedNotions.mul_sum_straightVolume_eq`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Matrix FiniteTypeFoundations SingularSubdivision
  CuspChains Hyperbolic.CompleteStructure.IsCuspCoordinates Manifold3.Straighten
  KashaevVolumeConjecture KashaevVolumeConjecture.VolumeRigidity Manifold3.GromovThurston
open Canon.IdealTetrahedron (idealForm)
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume congrMatrix)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups OnePoint

namespace RefinedNotions

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

open Classical in
/-- The image of a point under a map `dev` of hyperbolic space, as a Hermitian form, where the
points of a set `N` are moved to points at infinity, the point `p` to the image of `ξ p` under the
map `φ`. -/
def pointForm (N : Set Hyperbolic.UpperHalfSpace) (ξ : Hyperbolic.UpperHalfSpace → OnePoint ℂ)
    (dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace) (φ : OnePoint ℂ → OnePoint ℂ)
    (p : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ :=
  if p ∈ N then idealForm (coordVec (φ (ξ p))) else lorentzPoint (toOther (dev p))

variable {N : Set Hyperbolic.UpperHalfSpace} {ξ : Hyperbolic.UpperHalfSpace → OnePoint ℂ}
  {dev dev' : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
  {φ φ' : OnePoint ℂ → OnePoint ℂ} {T : Finset (Fin 4 → Hyperbolic.UpperHalfSpace)}
  {w : (Fin 4 → Hyperbolic.UpperHalfSpace) → ℝ}

theorem isConeForm_pointForm (p : Hyperbolic.UpperHalfSpace) :
    Canon.UpperHalfSpace3.IsConeForm (pointForm N ξ dev φ p) := by
  unfold pointForm
  split_ifs
  · exact Canon.IdealTetrahedron.isConeForm_idealForm (coordVec_ne_zero _)
  · exact (Canon.UpperHalfSpace3.lorentzPoint_mem _).1

/-- The form of the image of a point at infinity. -/
theorem exists_congrMatrix_idealForm (A : SL(2, ℂ)) (z : OnePoint ℂ) : ∃ c : ℝ, 0 < c ∧
    congrMatrix A *ᵥ idealForm (coordVec z) =
      c • idealForm (coordVec (moebiusAtInfinity A z)) := by
  obtain ⟨r, hr, h⟩ := exists_mulVec_coordVec A z
  refine ⟨Complex.normSq r, Complex.normSq_pos.2 hr, ?_⟩
  rw [Canon.IdealTetrahedron.congrMatrix_mulVec_idealForm, h,
    Canon.IdealTetrahedron.idealForm_smul]

theorem toOther_moebius (A : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    toOther (moebius A p) = A • toOther p := by
  rw [← isometryGroupEquiv_apply, isometryGroupEquiv_moebius]
  rfl

/-- **Moving all vertices to infinity** does not change the weighted sum of the volumes. -/
theorem sum_pointForm_eq (hΓ : S.IsOriented) {η : Hyperbolic.UpperHalfSpace → OnePoint ℂ}
    (hη₀ : ∀ p ∈ N, η p = ξ p) :
    letI := infinityAction hΓ
    (∀ γ : S.Γ, ∀ p, η (γ • p) = γ • η p) →
    (∀ γ : S.Γ, ∀ p ∈ N, γ • p ∈ N) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) →
    (∀ β : (Fin 3 → Hyperbolic.UpperHalfSpace) → ℝ,
      (∀ (γ : S.Γ) u, β (fun i => γ • u i) = β u) →
      (∀ u, (∀ i, u i ∈ N ∧ ξ (u i) = ξ (u 0)) → β u = 0) →
      ∑ v ∈ T, w v * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (v ∘ i.succAbove) = 0) →
    ∑ v ∈ T, w v * straightVolume (fun i => pointForm N ξ dev φ (v i)) =
      -∑ v ∈ T, w v * blochWignerHom (PreBloch.tupleSymbol (φ ∘ η ∘ v)) := by
  let _ := infinityAction hΓ
  intro hη hN hdev hT
  let F : Bool × Hyperbolic.UpperHalfSpace → Fin 4 → ℝ := fun q =>
    if q.1 then idealForm (coordVec (φ (η q.2))) else pointForm N ξ dev φ q.2
  have hF : ∀ q, Canon.UpperHalfSpace3.IsConeForm (F q) := fun q => by
    simp only [F]
    split_ifs
    · exact Canon.IdealTetrahedron.isConeForm_idealForm (coordVec_ne_zero _)
    · exact isConeForm_pointForm _
  let G : (Fin 4 → Bool × Hyperbolic.UpperHalfSpace) → ℝ := fun u =>
    straightVolume fun l => F (u l)
  have hGΓ : ∀ (γ : S.Γ) u, G (fun l => ((u l).1, γ • (u l).2)) = G u := fun γ u => by
    obtain ⟨A, hA, hA'⟩ := hdev γ
    have h : ∀ q : Bool × Hyperbolic.UpperHalfSpace, ∃ c : ℝ, 0 < c ∧
        congrMatrix A *ᵥ F q = c • F (q.1, γ • q.2) := fun q => by
      rcases q with ⟨b, p⟩
      cases b
      · by_cases hp : p ∈ N
        · obtain ⟨c, hc, e⟩ := exists_congrMatrix_idealForm A (φ (ξ p))
          refine ⟨c, hc, ?_⟩
          simp only [F, pointForm, if_pos hp, if_pos (hN γ p hp), Bool.false_eq_true, if_false]
          rw [e, ← hA', ← hη₀ p hp, ← hη, hη₀ _ (hN γ p hp)]
        · have hp' : γ • p ∉ N := fun h => hp (by simpa using hN γ⁻¹ _ h)
          refine ⟨1, one_pos, ?_⟩
          simp only [F, pointForm, if_neg hp, if_neg hp', Bool.false_eq_true, if_false, one_smul]
          rw [← Canon.UpperHalfSpace3.lorentzPoint_smul, ← toOther_moebius, ← hA]
          rfl
      · obtain ⟨c, hc, e⟩ := exists_congrMatrix_idealForm A (φ (η p))
        refine ⟨c, hc, ?_⟩
        simp only [F, if_true]
        rw [e, ← hA', ← hη]
    choose c hc e using fun l => h (u l)
    exact (Canon.UpperHalfSpace3.straightVolume_smul hc).symm.trans
      ((congrArg straightVolume (funext fun l => (e l).symm)).trans
        (Canon.UpperHalfSpace3.straightVolume_congr A _))
  have hcocycle : ∀ u : Fin 5 → Bool × Hyperbolic.UpperHalfSpace,
      ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * G (u ∘ i.succAbove) = 0 := fun u =>
    Canon.UpperHalfSpace3.sum_straightVolume_succAbove (w := fun l => F (u l)) fun l => hF _
  have key := hT (fun u => prismSum G (fun q => (true, q.2)) fun j => (false, u j))
    (fun γ u => by
      have h : ∀ u₀ u₁ u₂ u₃ : Bool × Hyperbolic.UpperHalfSpace,
          G ![(u₀.1, γ • u₀.2), (u₁.1, γ • u₁.2), (u₂.1, γ • u₂.2), (u₃.1, γ • u₃.2)] =
            G ![u₀, u₁, u₂, u₃] := fun u₀ u₁ u₂ u₃ => by
        refine Eq.trans ?_ (hGΓ γ ![u₀, u₁, u₂, u₃])
        exact congrArg G (funext fun l => by fin_cases l <;> rfl)
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (h (false, _) (true, _) (true, _) (true, _))
        (h (false, _) (false, _) (true, _) (true, _)))
          (h (false, _) (false, _) (false, _) (true, _)))
    (fun u hu => by
      have hz : ∀ v : Fin 4 → Bool × Hyperbolic.UpperHalfSpace,
          (∀ l, F (v l) = idealForm (coordVec (φ (ξ (u 0))))) → G v = 0 := fun v hv => by
        refine (congrArg straightVolume (funext hv)).trans
          ((straightVolume_coordVec fun _ => φ (ξ (u 0))).trans ?_)
        rw [PreBloch.tupleSymbol_of_not_injective fun h =>
          absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), map_zero, neg_zero]
      have hu' : ∀ (b : Bool) i, F (b, u i) = idealForm (coordVec (φ (ξ (u 0)))) := fun b i => by
        cases b
        · simp only [F, pointForm, if_pos (hu i).1, Bool.false_eq_true, if_false, (hu i).2]
        · simp only [F, if_true, hη₀ _ (hu i).1, (hu i).2]
      rw [prismSum, hz _ fun l => ?_, hz _ fun l => ?_, hz _ fun l => ?_, sub_zero, add_zero] <;>
        fin_cases l <;> exact hu' _ _)
  rw [← Finset.sum_neg_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  have e := sub_eq_sum_prismSum G hcocycle (fun q => (true, q.2)) fun l => (false, v l)
  refine Eq.trans ?_ (congrArg (w v * ·) e)
  have e' : G (fun l => (true, v l)) = -blochWignerHom (PreBloch.tupleSymbol (φ ∘ η ∘ v)) :=
    straightVolume_coordVec (φ ∘ η ∘ v)
  show _ = w v * (G (fun l => (true, v l)) - straightVolume fun i => pointForm N ξ dev φ (v i))
  rw [e']
  ring

/-- **Two values on the relative cycles are proportional.** -/
theorem mul_value_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {W : SChain X 3 →ₗ[ℤ] ℝ × ℝ} :
    letI := cuspAction hΓ
    (∀ e : SChain X 3, (∀ τ ∈ e.support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      W e = 0) → (∀ c : SChain X 4, W (sbdry X 3 c) = 0) → ∀ {z z₀ : SChain X 3},
      (∀ τ ∈ (sbdry X 2 z₀).support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (∀ τ ∈ (sbdry X 2 z).support, Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (W z₀).2 * (W z).1 = (W z₀).1 * (W z).2 := by
  let _ := cuspAction hΓ
  intro hWe hWb z z₀ hz₀ hz
  obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z₀ hz hz₀
  by_cases hn' : n' = 0
  · have h0 := key 0 1 (by simp [hn'])
    rw [zero_smul, one_smul] at h0
    simp [← h0]
  · have h1 := key n' n (mul_comm _ _)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    rw [Prod.smul_fst, Prod.smul_fst, zsmul_eq_mul, zsmul_eq_mul] at h2
    rw [Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul] at h3
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 hn' : (n' : ℝ) ≠ 0) ?_
    linear_combination (W z₀).2 * h2 - (W z₀).1 * h3

/-- **The volumes of weighted tetrahedra are proportional to those of the representations.** -/
theorem mul_sum_straightVolume_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hξ : ∀ p ∈ N, IsParabolicFixedPoint S.Γ (ξ p)) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    (∀ γ : S.Γ, ∀ p ∈ N, γ • p ∈ N ∧ ξ (γ • p) = γ • ξ p) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev' (γ.1 p) = moebius A (dev' p)) ∧
      ∀ z : OnePoint ℂ, φ' (γ • z) = moebiusAtInfinity A (φ' z)) →
    (∀ β : (Fin 3 → Hyperbolic.UpperHalfSpace) → ℝ,
      (∀ (γ : S.Γ) u, β (fun i => γ • u i) = β u) →
      (∀ u, (∀ i, u i ∈ N ∧ ξ (u i) = ξ (u 0)) → β u = 0) →
      ∑ v ∈ T, w v * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (v ∘ i.succAbove) = 0) →
    blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ' ∘ x t)) *
        ∑ v ∈ T, w v * straightVolume (fun i => pointForm N ξ dev φ (v i)) =
      blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t)) *
        ∑ v ∈ T, w v * straightVolume (fun i => pointForm N ξ dev' φ' (v i)) := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hglue hN hdev hdev' hT
  obtain ⟨θ, hθ, hθ₀⟩ := h.exists_centreMap hΓ
  -- the points near a cusp are moved into its horoball
  obtain ⟨κ, hκ, hκ₀⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (X := Hyperbolic.UpperHalfSpace) (Y := Hyperbolic.UpperHalfSpace)
    (fun p q => ∀ hp : p ∈ N, q ∈ h.above hΓ 2 ⟨ξ p, hξ p hp⟩)
    (fun γ p q hq hp => by
      have hp' : p ∈ N := by simpa using (hN γ⁻¹ _ hp).1
      have e : (⟨ξ (γ • p), hξ _ hp⟩ : S.Cusp) = γ • ⟨ξ p, hξ p hp'⟩ :=
        Subtype.ext (hN γ p hp').2
      rw [e]
      exact (h.smul_mem_above hΓ 2 γ _ q).2 (hq hp'))
    (fun p => by
      have hfix : ∀ γ : S.Γ, γ • p = p → γ = 1 := fun γ hγ => Subtype.ext (S.free γ.1 γ.2 p hγ)
      by_cases hp : p ∈ N
      · refine ⟨h.coord hΓ ⟨ξ p, hξ p hp⟩ • .mk 0 3 three_pos, fun _ => ⟨_, ?_, rfl⟩, fun γ hγ => by
          rw [hfix γ hγ, one_smul]⟩
        show (2 : ℝ) < (Hyperbolic.UpperHalfSpace.mk 0 3 three_pos).t
        rw [Hyperbolic.UpperHalfSpace.mk_t]
        norm_num
      · exact ⟨p, fun h => (hp h).elim, fun γ hγ => hγ⟩)
  have hη₀ : ∀ p ∈ N, (θ ∘ κ) p = ξ p := fun p hp => hθ₀ _ _ (hκ₀ p hp)
  have hη : ∀ γ : S.Γ, ∀ p, (θ ∘ κ) (γ • p) = γ • (θ ∘ κ) p := fun γ p => by
    rw [Function.comp_apply, hκ, hθ, Function.comp_apply]
  rw [sum_pointForm_eq hΓ hη₀ hη (fun γ p hp => (hN γ p hp).1) hdev hT,
    sum_pointForm_eq hΓ hη₀ hη (fun γ p hp => (hN γ p hp).1) hdev' hT]
  -- the two cocycles together
  let v : (OnePoint ℂ → OnePoint ℂ) → (Fin 4 → OnePoint ℂ) → ℝ := fun f x =>
    blochWignerHom (PreBloch.tupleSymbol (f ∘ x))
  have hsym : ∀ {f : OnePoint ℂ → OnePoint ℂ}
      {D : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace},
      (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, D (γ.1 p) = moebius A (D p)) ∧
        ∀ z : OnePoint ℂ, f (γ • z) = moebiusAtInfinity A (f z)) →
        ∀ (γ : S.Γ) x, v f (fun i => γ • x i) = v f x := fun {f D} hf γ x => by
    obtain ⟨A, -, hA⟩ := hf γ
    exact congrArg blochWignerHom ((congrArg PreBloch.tupleSymbol (funext fun i => hA (x i))).trans
      (PreBloch.tupleSymbol_moebius A (f ∘ x)))
  have hconst : ∀ f (x : OnePoint ℂ), v f (fun _ => x) = 0 := fun f x => by
    simp only [v]
    rw [PreBloch.tupleSymbol_of_not_injective fun h =>
      absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide), map_zero]
  have hsum : ∀ f (x : Fin 5 → OnePoint ℂ),
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • v f (x ∘ i.succAbove) = 0 := fun f x => by
    have h1 := congrArg blochWignerHom (PreBloch.sum_tupleSymbol_eq_zero (f ∘ x))
    simp only [_root_.map_sum, map_zsmul, map_zero] at h1
    exact h1
  obtain ⟨W, hWσ, hWe, hWb, hW⟩ := h.exists_tupleValue_of_centreMap hΓ (fun x => (v φ x, v φ' x))
    hθ hθ₀ (fun γ x => Prod.ext (hsym hdev γ x) (hsym hdev' γ x))
    (fun x => Prod.ext (hconst φ x) (hconst φ' x)) (fun x => Prod.ext
      (by rw [Prod.fst_sum]; exact hsum φ x) (by rw [Prod.snd_sum]; exact hsum φ' x))
  obtain ⟨z₀, hz₀, hW₀⟩ := hW ε pair hpair hsign x y hglue
  have e₁ : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t)) = (W z₀).1 := by
    rw [hW₀, Prod.fst_sum]
    simp only [_root_.map_sum, map_zsmul]
    rfl
  have e₂ : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ' ∘ x t)) = (W z₀).2 := by
    rw [hW₀, Prod.snd_sum]
    simp only [_root_.map_sum, map_zsmul]
    rfl
  let W' : SChain X 3 →ₗ[ℤ] ℝ :=
    { toFun z := (W z₀).2 * (W z).1 - (W z₀).1 * (W z).2
      map_add' z z' := by rw [map_add, Prod.fst_add, Prod.snd_add]; ring
      map_smul' n z := by
        rw [map_zsmul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        simp only [zsmul_eq_mul]
        ring }
  have hW' : ∀ z, (∀ τ ∈ (sbdry X 2 z).support,
      Set.range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) → W' z = 0 := fun z hz =>
    sub_eq_zero.2 (mul_value_eq hΓ h hWe hWb hz₀ hz)
  obtain ⟨β, hβE, hβ⟩ := exists_primitive hW'
  have key := hT (fun u => β (straightChain S (κ ∘ u)))
    (fun γ u => by
      rw [← straightChain_smul γ (κ ∘ u)]
      exact congrArg (fun v => β (straightChain S v)) (funext fun i => hκ γ (u i)))
    (fun u hu => hβE _ (h.range_straight_subset hΓ (p := ⟨ξ (u 0), hξ _ (hu 0).1⟩) fun i => by
      have := hκ₀ _ (hu i).1
      have e : (⟨ξ (u i), hξ _ (hu i).1⟩ : S.Cusp) = ⟨ξ (u 0), hξ _ (hu 0).1⟩ :=
        Subtype.ext (hu i).2
      rwa [e] at this))
  rw [e₁, e₂, mul_neg, mul_neg, neg_inj, ← sub_eq_zero, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) key
  have h1 : ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * β (straightChain S (κ ∘ u ∘ i.succAbove)) =
      W' (straightChain S (κ ∘ u)) := by
    rw [hβ, sbdry_straightChain, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  have h2 : W (straightChain S (κ ∘ u)) = (v φ (θ ∘ κ ∘ u), v φ' (θ ∘ κ ∘ u)) := by
    have e : (fun i => θ (straightSimplex (κ ∘ u) (stdSimplex.vertex i))) = θ ∘ κ ∘ u :=
      funext fun i => congrArg θ (straightPoint_vertex _ i)
    refine (hWσ _).trans ?_
    rw [e]
  refine Eq.trans ?_ (congrArg (w u * ·) h1.symm)
  show _ = w u * ((W z₀).2 * (W (straightChain S (κ ∘ u))).1 -
    (W z₀).1 * (W (straightChain S (κ ∘ u))).2)
  rw [h2]
  simp only [v, Function.comp_assoc]
  ring

end RefinedNotions
