import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MappingClassProduct
import Canon.Lemmas.Published5.SchwartzAction.FlipStep
import Canon.Lemmas.Published5.SchwartzAction.Intertwiner

/-!
# Chains of flips and Laurent polynomials

A function on the quantum moduli space of a surface is a family of Laurent polynomials, one for
every triangulation, that the changes of coordinates carry to each other.  The operators of flips
carry the actions of these Laurent polynomials to each other if the parameter is small.

## Main definitions

* `Published5.SchwartzAction.IsGlued`: the families of Laurent polynomials.

## Main results

* `Published5.SchwartzAction.IsGlued.exists_family`
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory FurtherTheory.WeylOrbit
open QuantumTeichmuller Skein Skein.QuantumTorus
open scoped BoundedContinuousFunction Real

noncomputable section

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

variable (G p cusp ι q) in
/-- The family of Laurent polynomials `A T` in the coordinates of the triangulations `T` is one
function: the changes of coordinates carry them to each other. -/
structure IsGlued (A : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.ChekhovFock R q) :
    Prop where
  /-- A flip acts by a quantum mutation. -/
  flip {T T' : NondegenerateTriangulation G p cusp ι} {k : ι} (hk : T.1.IsFlip T'.1 k) :
    ∃ μ : FractionField R q T'.1.edgeForm ≃ₐ[R] FractionField R q T.1.edgeForm,
      Cluster.IsQuantumXMutation 1 q (fun _ => 1) (Matrix.of T.1.adjacency) k q
        (fun i => toFractionField q _ (e q _ (Pi.single i 1)))
        (fun i => toFractionField q _ (e q _ (Pi.single i 1))) μ ∧
      μ (toFractionField q _ (A T')) = toFractionField q _ (A T)
  /-- Other indices of the edges give other indices of the exponents. -/
  reindex {T T' : NondegenerateTriangulation G p cusp ι} {σ : Equiv.Perm ι}
    (hσ : T'.1 = T.1.reindex σ) (m : ι → ℤ) :
    (basis q _).repr (A T') (m ∘ σ) = (basis q _).repr (A T) m

/-- The monomial part of a mutation on integer and on real vectors. -/
theorem monomialMap_intCast {ε : Matrix ι ι ℤ} {k : ι} {P : (ι → ℤ) →+ ι → ℤ}
    (hk : P (Pi.single k 1) = -Pi.single k 1)
    (hi : ∀ i ≠ k, P (Pi.single i 1) = Pi.single i 1 + max (ε i k) 0 • Pi.single k 1)
    (m : ι → ℤ) : monomialMap ε k (fun i => m i) = fun i => (P m i : ℝ) := by
  let c : (ι → ℤ) →+ ι → ℝ := AddMonoidHom.mk' (fun m i => (m i : ℝ)) fun a b => by
    ext i; simp
  suffices h : (monomialMap ε k).toAddMonoidHom.comp c = c.comp P from DFunLike.congr_fun h m
  refine AddMonoidHom.functions_ext _ _ _ fun i x => ?_
  have hc : ∀ i, c (Pi.single i 1) = Pi.single i 1 := fun i => by
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp [c]
    · simp [c, h]
  rw [show (Pi.single i x : ι → ℤ) = x • Pi.single i 1 by
    ext j; simp [Pi.single_apply], map_zsmul, map_zsmul]
  congr 1
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hc]
  rw [← xFrame.eq_def, monomialMap_xFrame]
  rcases eq_or_ne i k with rfl | h
  · rw [hk, map_neg, hc, frameMutation_self, xFrame]
  · rw [hi i h, map_add, map_zsmul, hc, hc, frameMutation_of_ne _ h, xFrame, xFrame]

variable {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}
  {A : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.ChekhovFock R q}

omit [∀ T, CompleteSpace (V T)] in
/-- The scaled group of a generator. -/
theorem unitaryGroup_smul
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (T : NondegenerateTriangulation G p cusp ι) (k : ι) (s : ℝ) :
    UnitaryGroup fun t : ℝ => W T (s • t • (Pi.single k 1 : ι → ℝ)) := by
  rw [show (fun t : ℝ => W T (s • t • (Pi.single k 1 : ι → ℝ))) =
    fun t : ℝ => W T (t • s • Pi.single k 1) from funext fun t => by rw [smul_comm]]
  exact ((hW T).weylSystem T.2).group (s • Pi.single k 1)

/-- The functional calculus of the scaled group. -/
theorem calculus_unitaryGroup_smul
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (T : NondegenerateTriangulation G p cusp ι) (k : ι) (s : ℝ) (f : ℝ →ᵇ ℂ) :
    (unitaryGroup_smul hW T k s).calculus f =
      ((hW T).unitaryGroup k).calculus (f.compContinuous ⟨fun y => s * y, by fun_prop⟩) := by
  refine Eq.trans ?_ (((hW T).weylSystem T.2).calculus_smul_vector s (Pi.single k 1) f)
  refine ContinuousLinearMap.ext fun x => ?_
  simpa using (unitaryGroup_smul hW T k s).intertwine_calculus
    (((hW T).weylSystem T.2).group (s • Pi.single k 1)) 1 (fun t y => by rw [smul_comm]; rfl) f x

/-- **A flip for a small parameter.**  The operator of a flip carries the Laurent polynomials of one
function to each other. -/
theorem IsGlued.carries_flip (hA : IsGlued G p cusp ι q A) (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {k : ι} (hk : T.1.IsFlip T'.1 k)
    {K : V T' ≃ₗᵢ[ℂ] V T} (hK : T.1.IsMonomialIntertwiner k (W T) (W T') K) :
    Carries ħ (W T) (W T') (fun s =>
      (unitaryGroup_smul hW T k s).calculus (fockGoncharovPhiLine (s ^ 2 * ħ)) ∘L
        (K.toContinuousLinearEquiv : V T' →L[ℂ] V T)) (A T) (A T') := by
  obtain ⟨μ, hμ, hμA⟩ := hA.flip hk
  obtain ⟨P, -, hPk, hPi, hPe⟩ := exists_apply_e_eq hμ
  obtain ⟨θ, hθ⟩ := (hW T).exists_character
  obtain ⟨θ', hθ'⟩ := (hW T').exists_character
  have hK' := (isMonomialIntertwiner_iff T.2 ((hW T).isCharacterSystem T.2 hθ)
    ((hW T').isCharacterSystem T'.2 hθ') hk K).1 hK
  have hσ : T.1.signedAdjacency = Matrix.of T.1.adjacency := by
    ext i j
    exact T.2.signedAdjacency_apply i j
  have h1 : toFractionField q _ (A T) = ∑ x ∈ ((basis q _).repr (A T')).support,
      (basis q _).repr (A T') x •
        ((dilogRatio (q ^ 1) (toFractionField q _ (e q _ (Pi.single k 1)))
          (T.1.edgeForm (P x) (Pi.single k 1)))⁻¹ * toFractionField q _ (e q _ (P x))) := by
    simp only [← hμA, map_toFractionField_eq_sum, hPe, pow_one]
  have h2 := carries_dilogarithm (σ := T.1.adjacency) (fun e f => by simp [adjacency])
    (fun a b => rfl) hħ (hW T).map_mul (b := Pi.single k 1) (fun i => by
      rcases eq_or_ne i k with rfl | h
      · simp
      · simp [h]) (unitaryGroup_smul hW T k) one_pos (by simp)
    (by linarith [T.1.edgeForm_antisymm (Pi.single k 1) (Pi.single k 1)])
    (w := fun m => T.1.edgeForm m (Pi.single k 1)) (fun m => by simp) h1
  simp only [Nat.cast_one, one_mul] at h2
  refine h2.comp (.of_intertwiner (Q := monomialMap T.1.signedAdjacency k) (P := P)
    (fun v x => ?_) (fun m i => ?_) (repr_sum_smul_e _ _) ħ)
  · refine (hK' _ x).trans ?_
    rw [monomialMap_monomialMap]
    rfl
  · have h := monomialMap_intCast (ε := T.1.signedAdjacency) (P := P) hPk
      (fun i hi => by rw [hσ]; exact hPi i hi) m
    exact (congrArg (fun v => monomialMap _ k v i) h.symm).trans
      (congrFun (monomialMap_monomialMap _) i)

/-- **Chains of flips.**  The operator of a chain of flips is a value of an analytic family of
operators, at `1` and at `1 / ħ`, that carry the Laurent polynomials of one function to each other
for a small parameter. -/
theorem IsGlued.exists_family (hA : IsGlued G p cusp ι q A) (hħ : 0 < ħ)
    {w : List (ι ⊕ Equiv.Perm ι)} {T T' : NondegenerateTriangulation G p cusp ι}
    {Z : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' Z) :
    ∃ Zs : ℂ → V T' →L[ℂ] V T, DifferentiableOn ℂ Zs {s | 0 < s.re} ∧ Zs 1 = Z ∧
      Zs (ħ⁻¹ : ℝ) = Z ∧ Carries ħ (W T) (W T') (fun s => Zs s) (A T) (A T') := by
  induction h with
  | refl T =>
    exact ⟨fun _ => .id ℂ _, differentiableOn_const _, rfl, rfl, fun r => ⟨r, 1, one_pos,
      fun s _ _ x F hF => ⟨F, hF, fun _ _ => rfl⟩⟩⟩
  | @flip w T T' T'' k hk K hK Z hR ih =>
    obtain ⟨Zs, hZs, hZ1, hZħ, hZ⟩ := ih
    obtain ⟨f, hf, hf'⟩ := exists_parameter_family hħ
    have hf1 : f 1 = fockGoncharovPhiLine ħ := BoundedContinuousFunction.ext fun y => by
      have := hf' 1 one_pos y
      simpa using this
    have hfħ : f (ħ⁻¹ : ℝ) = fockGoncharovPhiLine ħ := BoundedContinuousFunction.ext fun y => by
      rw [hf' _ (inv_pos.2 hħ), ← fockGoncharovPhiLine_inv hħ]
      congr 2
      field_simp
    have hfs : ∀ s : ℝ, 0 < s → ((hW T).unitaryGroup k).calculus (f s) =
        (unitaryGroup_smul hW T k s).calculus (fockGoncharovPhiLine (s ^ 2 * ħ)) := fun s hs => by
      rw [calculus_unitaryGroup_smul hW]
      congr 1
      ext y
      exact hf' s hs y
    refine ⟨fun s => calculusCLM ((hW T).unitaryGroup k) (f s) ∘L
      (K.toContinuousLinearEquiv : V T' →L[ℂ] V T) ∘L Zs s, ?_, ?_, ?_,
      ((hA.carries_flip hħ hW hk hK).comp hZ).congr fun s hs => ?_⟩
    · have h1 : DifferentiableOn ℂ (fun s => calculusCLM ((hW T).unitaryGroup k) (f s))
          {s | 0 < s.re} :=
        (calculusCLM ((hW T).unitaryGroup k)).differentiable.comp_differentiableOn hf
      exact h1.clm_comp ((differentiableOn_const _).clm_comp hZs)
    · simp only [hf1, hZ1]
      rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
      rfl
    · simp only [hfħ, hZħ]
      rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
      rfl
    · rw [← hfs s hs]
      rfl
  | @relabel w T T' T'' σ hσ J hJ Z hR ih =>
    obtain ⟨Zs, hZs, hZ1, hZħ, hZ⟩ := ih
    have hK : ∀ (v : ι → ℝ) (x : V T'), J.symm (W T' (v ∘ σ) x) = W T v (J.symm x) := fun v x => by
      rw [J.symm_apply_eq, IsHeisenbergRepresentation.transport_apply hW (Φ := 1)
        (by rw [one_smul, hσ]) hJ, J.apply_symm_apply]
    refine ⟨fun s => (J.symm.toContinuousLinearEquiv : V T' →L[ℂ] V T) ∘L Zs s,
      (differentiableOn_const _).clm_comp hZs, by simp only [hZ1]; rfl, by simp only [hZħ]; rfl,
      (Carries.of_intertwiner (Q := LinearMap.funLeft ℝ ℝ σ) (P := σ.arrowCongr (Equiv.refl ℤ))
        (K := (J.symm.toContinuousLinearEquiv : V T' →L[ℂ] V T)) hK (fun m i => by simp)
        (Finsupp.ext fun m => ?_) ħ).comp hZ⟩
    rw [Finsupp.mapDomain_equiv_apply, ← hA.reindex hσ]
    rfl

end Published5.SchwartzAction
