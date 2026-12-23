import Canon.Lemmas.FareySet.AdjacencyKernel
import Canon.Lemmas.FareySet.FlipGons
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.QuantumTeichmuller.Projective.EndCount
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The central character at every triangulation

A function of the punctures gives a linear functional on the radical of the signed adjacency
matrix of every ideal triangulation, compatible with the monomial maps of the diagonal exchanges,
with re-indexing and with the symmetries that preserve the function.  Without self-folded
triangle it takes the value of the function at the numbers of ends at a puncture.

The functionals are the transports of that of one triangulation, for the holonomy of the radicals.

## Main results

* `FareySet.IdealTriangulation.finrank_formRadical`: the dimension of a radical.
* `FareySet.IdealTriangulation.exists_centralCharacter`: the functionals.
-/

open CategoryTheory QuantumTeichmuller Cluster Module WeylSystem

noncomputable section

namespace FareySet

namespace IdealTriangulation

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u}

/-- A symmetry keeps the signed adjacency matrix. -/
theorem signedAdjacency_smul (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    (φ • T).signedAdjacency = T.signedAdjacency := by
  have he : ∀ i, (φ • T).enclosingEdge i = T.enclosingEdge i := by
    intro i
    by_cases hi : T.IsFoldedEdge i
    · obtain ⟨⟨v, x, y⟩, h⟩ := hi
      obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp h).2.2.2
      rw [T.enclosingEdge_eq h hl, (φ • T).enclosingEdge_eq
        ((smul_mem_cornerSet_smul_iff φ T).2 h) ((smul_label_mk_apply φ T x y).trans hl)]
    · rw [T.enclosingEdge_of_not_isFoldedEdge hi, (φ • T).enclosingEdge_of_not_isFoldedEdge]
      rwa [isFoldedEdge_iff, cornerCount_smul, ← isFoldedEdge_iff]
  ext i j
  simp [signedAdjacency, he, adjacency_smul]

variable [IsFareyAction G C] [Fintype ι] [DecidableEq ι]

omit [IsFareyAction G C] [Fintype ι] in
/-- The signed adjacency matrices along alternating exchanges are those of the sequence of
mutations. -/
theorem cycleMatrix_signedAdjacency {T U₁ U₂ U₃ U₄ : IdealTriangulation G p cusp ι} {a b : ι}
    (h₁ : T.IsFlip U₁ a) (h₂ : U₁.IsFlip U₂ b) (h₃ : U₂.IsFlip U₃ a) (h₄ : U₃.IsFlip U₄ b) :
    cycleMatrix T.signedAdjacency a b 1 = U₁.signedAdjacency ∧
      cycleMatrix T.signedAdjacency a b 2 = U₂.signedAdjacency ∧
      cycleMatrix T.signedAdjacency a b 3 = U₃.signedAdjacency ∧
      cycleMatrix T.signedAdjacency a b 4 = U₄.signedAdjacency := by
  rw [h₄.signedAdjacency_eq, h₃.signedAdjacency_eq, h₂.signedAdjacency_eq, h₁.signedAdjacency_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The relabelling of a radical under re-indexing. -/
def radicalReindexEquiv {T T' : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι}
    (h : T' = T.reindex α) :
    formRadical T.signedAdjacency ≃ₗ[ℝ] formRadical T'.signedAdjacency where
  toFun v := ⟨v.1 ∘ α, by
    subst h
    rw [signedAdjacency_reindex, mem_formRadical]
    intro q
    rw [← mem_formRadical.1 v.2 (α q)]
    exact Fintype.sum_equiv α _ _ fun r => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v.1 ∘ α.symm, by
    subst h
    have hv := mem_formRadical.1 v.2
    simp only [signedAdjacency_reindex] at hv
    rw [mem_formRadical]
    intro q
    rw [← hv (α.symm q)]
    exact Fintype.sum_equiv α.symm _ _ fun r => by simp⟩
  left_inv v := Subtype.ext (funext fun r => by simp)
  right_inv v := Subtype.ext (funext fun r => by simp)

/-- The isomorphism of radicals of a diagonal exchange. -/
def radicalFlipIso (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i) :
    ModuleCat.of ℝ (formRadical T.signedAdjacency) ≅
      ModuleCat.of ℝ (formRadical T'.signedAdjacency) :=
  (radicalMutationEquiv T.signedAdjacency_apply_eq_neg h.signedAdjacency_eq).symm.toModuleIso

/-- The isomorphism of radicals of a re-indexing. -/
def radicalReindexIso (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) :
    ModuleCat.of ℝ (formRadical T.signedAdjacency) ≅
      ModuleCat.of ℝ (formRadical T'.signedAdjacency) :=
  (radicalReindexEquiv h).toModuleIso

omit [IsFareyAction G C] in
/-- The isomorphisms of radicals satisfy the relations of diagonal exchanges. -/
theorem flipRelations_radical :
    FlipRelations (fun T : IdealTriangulation G p cusp ι =>
      ModuleCat.of ℝ (formRadical T.signedAdjacency)) radicalFlipIso radicalReindexIso := by
  refine flipRelations_of_gons ?_ ?_ ?_ ?_ ?_
  · intro T T' T'' α β h h' h''
    exact Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun v => rfl))
  · intro T T' i h h'
    refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_))
    change monomialMap T.signedAdjacency i (monomialMap T'.signedAdjacency i v.1) = v.1
    rw [h.signedAdjacency_eq]
    exact monomialMap_monomialMap_of_mem T.signedAdjacency_apply_eq_neg v.2
  · intro T T' U U' i α h hU hU' h'
    refine Iso.ext (ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_))
    change monomialMap U'.signedAdjacency (α.symm i) (v.1 ∘ α) =
      monomialMap T'.signedAdjacency i v.1 ∘ α
    rw [hU', signedAdjacency_reindex, monomialMap_submatrix]
  · intro T U₁ U₂ U₃ a b h₁ h₂ h₃ h₄ hab e e'
    refine Iso.ext_inv (ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_))
    obtain ⟨c₁, c₂, c₃, c₄⟩ := cycleMatrix_signedAdjacency h₁ h₂ h₃ h₄
    have H := compositeMap_eq_of_radical T.signedAdjacency_apply_eq_neg a b
      (σ := fun m => 1 * cycleSign m) (fun m => sign_mul_cycleSign (Or.inl rfl) m) 4 (v := v.1)
      (by rw [c₄]; exact v.2)
    rw [show (4 : ℕ) = gonLength 0 from rfl, compositeMap_monomialMap_gonLength
      ⟨hab, by norm_num, Or.inl rfl, by simp [e], by simp [e']⟩] at H
    simp [gonLength, compositeMap, cycleLabel, c₁, c₂, c₃, cycleMatrix.eq_1] at H
    exact H.symm.trans (funext fun l => by simp [LinearMap.funLeft_apply, gonPerm])
  · intro T U₁ U₂ U₃ U₄ U₅ a b h₁ h₂ h₃ h₄ h₅ hU hab e
    refine Iso.ext_inv (ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ?_))
    obtain ⟨c₁, c₂, c₃, c₄⟩ := cycleMatrix_signedAdjacency h₁ h₂ h₃ h₄
    have c₅ : cycleMatrix T.signedAdjacency a b 5 = U₅.signedAdjacency := by
      rw [h₅.signedAdjacency_eq, ← c₄]
      rfl
    obtain ⟨s, hs⟩ : ∃ s : ℤ, IsGonPair T.signedAdjacency a b 1 s := by
      rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨1, hab, by norm_num, Or.inl rfl, by simp [e], by simp [e']⟩
      · exact ⟨-1, hab, by norm_num, Or.inr rfl, by simp [e], by simp [e']⟩
    have H := compositeMap_eq_of_radical T.signedAdjacency_apply_eq_neg a b
      (σ := fun m => s * cycleSign m) (fun m => sign_mul_cycleSign hs.sign m) 5 (v := v.1)
      (by rw [c₅]; exact v.2)
    rw [show (5 : ℕ) = gonLength 1 from rfl, compositeMap_monomialMap_gonLength hs] at H
    simp [gonLength, compositeMap, cycleLabel, c₁, c₂, c₃, c₄, cycleMatrix.eq_1] at H
    refine H.symm.trans (funext fun l => ?_)
    change v.1 (gonPerm a b 1 l) = v.1 ((Equiv.swap a b).symm l)
    simp [gonPerm]

variable {κ : Type*} [Fintype κ] {c : κ → C}

omit [DecidableEq ι] in
/-- The radical without self-folded triangle consists of the combinations of the numbers of ends
at the punctures. -/
theorem mem_formRadical_iff_exists_cuspEndCount {T : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hin : ∀ i, T.IsInnerEdge i)
    (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) (v : ι → ℝ) :
    v ∈ formRadical T.signedAdjacency ↔
      ∃ r : κ → ℝ, ∀ i, v i = ∑ j, r j * (T.cuspEndCount (c j) i : ℝ) := by
  rw [mem_formRadical, ← sum_adjacency_mul_eq_zero_iff_exists_cuspEndCount hin hc]
  refine forall_congr' fun q => ?_
  simp only [hT.signedAdjacency_apply, adjacency]
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.congr_left (Finset.sum_congr rfl fun r _ => ?_)
  push_cast
  ring

omit [DecidableEq ι] in
/-- The vector of the numbers of ends at a puncture lies in the radical. -/
theorem cuspEndCount_mem_formRadical {T : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hin : ∀ i, T.IsInnerEdge i)
    (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) (d : C) :
    (fun e => (T.cuspEndCount d e : ℝ)) ∈ formRadical T.signedAdjacency := by
  classical
  obtain ⟨j, hj, -⟩ := hc d
  obtain ⟨g, rfl⟩ := hj
  refine (mem_formRadical_iff_exists_cuspEndCount hT hin hc _).2 ⟨Pi.single j 1, fun i => ?_⟩
  simp [T.cuspEndCount_smul, Pi.single_apply]

omit [DecidableEq ι] in
/-- Without self-folded triangle the dimension of the radical is the number of punctures. -/
theorem finrank_formRadical_of_isNondegenerate {T : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hin : ∀ i, T.IsInnerEdge i)
    (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) :
    finrank ℝ (formRadical T.signedAdjacency) = Fintype.card κ := by
  let M : Matrix ι κ ℝ := Matrix.of fun i j => (T.cuspEndCount (c j) i : ℝ)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    refine eq_zero_of_sum_cuspEndCount (T := T) hc r fun i => ?_
    have := congrFun hr i
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this
  have : formRadical T.signedAdjacency = LinearMap.range M.mulVecLin := by
    ext v
    simp only [mem_formRadical_iff_exists_cuspEndCount hT hin hc, LinearMap.mem_range, funext_iff,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine exists_congr fun r => forall_congr' fun i => ?_
    rw [eq_comm]
    simp only [mul_comm]
  rw [this, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- **The dimension of every radical** is the number of punctures. -/
theorem finrank_formRadical {T₀ : IdealTriangulation G p cusp ι} (hT₀ : T₀.IsNondegenerate)
    (hin : ∀ i, T₀.IsInnerEdge i) (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j))
    (T : IdealTriangulation G p cusp ι) :
    finrank ℝ (formRadical T.signedAdjacency) = Fintype.card κ := by
  obtain ⟨Φ, -⟩ := existsUnique_holonomy
    (flipRelations_radical (G := G) (p := p) (cusp := cusp) (ι := ι))
  rw [(Φ T T₀).toLinearEquiv.finrank_eq, finrank_formRadical_of_isNondegenerate hT₀ hin hc]

/-- **The central character**: functionals compatible with diagonal exchanges, re-indexing and the
symmetries that preserve the function of the punctures. -/
theorem exists_centralCharacter {T₀ : IdealTriangulation G p cusp ι} (hT₀ : T₀.IsNondegenerate)
    (hin : ∀ i, T₀.IsInnerEdge i) (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j))
    (lam : C → ℝ) (hlam : ∀ (a : G) (d : C), lam (a • d) = lam d) :
    ∃ θ : IdealTriangulation G p cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ,
      (∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
        θ T' r = θ T (monomialMap T.signedAdjacency i r)) ∧
      (∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
        θ (T.reindex α) (r ∘ α) = θ T r) ∧
      (∀ T, T.IsNondegenerate → ∀ d, θ T (fun e => (T.cuspEndCount d e : ℝ)) = lam d) ∧
      ∀ φ : orderNormalizer G C, (∀ d, lam ((φ : Equiv.Perm C) d) = lam d) →
        ∀ T, ∀ r ∈ formRadical T.signedAdjacency, θ (φ • T) r = θ T r := by
  obtain ⟨Φ, ⟨hΦ, hflip, hre⟩, -⟩ := existsUnique_holonomy
    (flipRelations_radical (G := G) (p := p) (cusp := cusp) (ι := ι))
  -- the functional at the first triangulation
  have hli : LinearIndependent ℝ fun j e => (T₀.cuspEndCount (c j) e : ℝ) :=
    Fintype.linearIndependent_iff.2 fun r hr j =>
      congrFun (eq_zero_of_sum_cuspEndCount (T := T₀) hc r fun i => by
        simpa [Finset.sum_apply] using congrFun hr i) j
  obtain ⟨f₀, hf₀⟩ := ((Basis.span hli).constr ℝ fun j => lam (c j)).exists_extend
  have hf₀' : ∀ d, f₀ (fun e => (T₀.cuspEndCount d e : ℝ)) = lam d := fun d => by
    obtain ⟨j, ⟨g, rfl⟩, -⟩ := hc d
    have := LinearMap.congr_fun hf₀ (Basis.span hli j)
    rw [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply, Basis.span_apply] at this
    simpa [T₀.cuspEndCount_smul, hlam] using this
  -- its transports
  have hext : ∀ T : IdealTriangulation G p cusp ι, ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ,
      ∀ r : formRadical T.signedAdjacency, f r = f₀ ((Φ T T₀).hom r).1 := fun T => by
    obtain ⟨f, hf⟩ := (f₀ ∘ₗ (formRadical T₀.signedAdjacency).subtype ∘ₗ
      (Φ T T₀).toLinearEquiv.toLinearMap).exists_extend
    exact ⟨f, fun r => LinearMap.congr_fun hf r⟩
  choose θ hθ using hext
  have comp : ∀ (T T' : IdealTriangulation G p cusp ι) (r : formRadical T.signedAdjacency),
      θ T r = θ T' ((Φ T T').hom r).1 := fun T T' r => by
    rw [hθ T, hθ T', ← hΦ T T' T₀]
    rfl
  have F : ∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
      θ T' r = θ T (monomialMap T.signedAdjacency i r) := by
    intro T T' i h r hr
    rw [comp T' T ⟨r, hr⟩, hflip T' T i h.symm]
    rfl
  have R : ∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
      θ (T.reindex α) (r ∘ α) = θ T r := by
    intro T α r hr
    rw [comp T (T.reindex α) ⟨r, hr⟩, hre T _ α rfl]
    rfl
  have h₀ : ∀ d, θ T₀ (fun e => (T₀.cuspEndCount d e : ℝ)) = lam d := fun d => by
    have e : Φ T₀ T₀ = radicalReindexIso T₀ T₀ 1 (reindex_one T₀).symm := hre _ _ _ _
    rw [hθ T₀ ⟨_, cuspEndCount_mem_formRadical hT₀ hin hc d⟩, e]
    exact hf₀' d
  have hin' : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i :=
    fun A => T₀.isInnerEdge_of_forall A hin
  have N : ∀ T, T.IsNondegenerate → ∀ d, θ T (fun e => (T.cuspEndCount d e : ℝ)) = lam d := by
    intro T hT
    obtain ⟨σ, hσ⟩ := exists_reflTransGen_isFlip_nondegenerate T₀ T hin
      (isNondegenerate_iff.1 hT₀) (isNondegenerate_iff.1 hT)
    suffices ∀ d, θ (T.reindex σ) (fun e => ((T.reindex σ).cuspEndCount d e : ℝ)) = lam d by
      intro d
      rw [← this d, ← R T σ _ (cuspEndCount_mem_formRadical hT (hin' T) hc d)]
      congr 1
      funext e
      simp [cuspEndCount_reindex]
    clear hT
    generalize T.reindex σ = U at hσ ⊢
    induction hσ with
    | refl => exact h₀
    | @tail A B _ hAB ih =>
      obtain ⟨⟨i, hi⟩, hA, hB⟩ := hAB
      intro d
      rw [F A B i hi _ (cuspEndCount_mem_formRadical (isNondegenerate_iff.2 hB) (hin' B) hc d),
        ← ih d]
      have e : A.signedAdjacency = Matrix.of A.adjacency := by
        ext p q
        exact (isNondegenerate_iff.2 hA).signedAdjacency_apply p q
      rw [e, hi.monomialMap_cuspEndCount hA hB d]
  refine ⟨θ, F, R, N, fun φ hφ T => ?_⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T₀ T
  suffices ∀ r ∈ formRadical (T.reindex α).signedAdjacency,
      θ (φ • T.reindex α) r = θ (T.reindex α) r by
    intro r hr
    have hr' : r ∘ α ∈ formRadical (T.reindex α).signedAdjacency :=
      (radicalReindexEquiv (rfl : T.reindex α = T.reindex α) ⟨r, hr⟩).2
    rw [← R (φ • T) α r (by rwa [signedAdjacency_smul]), ← R T α r hr, ← smul_reindex, this _ hr']
  generalize T.reindex α = U at hα ⊢
  induction hα with
  | refl =>
    intro r hr
    obtain ⟨r', hr'⟩ := (mem_formRadical_iff_exists_cuspEndCount hT₀ hin hc r).1 hr
    have hr'' : r = ∑ j, r' j • fun e => (T₀.cuspEndCount (c j) e : ℝ) :=
      funext fun i => by simpa [Finset.sum_apply] using hr' i
    rw [hr'', map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, N T₀ hT₀, ← hφ (c j)]
    congr 1
    have hn : (φ • T₀).IsNondegenerate := isNondegenerate_iff.2 fun i => by
      rw [cornerCount_smul]
      exact isNondegenerate_iff.1 hT₀ i
    rw [← N _ hn]
    simp [cuspEndCount_map]
  | @tail A B _ hAB ih =>
    obtain ⟨i, hi⟩ := hAB
    intro r hr
    rw [F _ _ i (hi.smul φ) r (by rwa [signedAdjacency_smul]), F A B i hi r hr,
      signedAdjacency_smul]
    exact ih _ (monomialMap_mem_formRadical A.signedAdjacency_apply_eq_neg
      (by rwa [← hi.signedAdjacency_eq]))

end IdealTriangulation

end FareySet
