import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedRootCharts

/-!
# The canonical root of an induced chain, for other bases

The bijection of the canonical root of a chain with that of the induced chain is multiplied by
determinants when the bases change, and is the same for a smaller submodule.

## Main results

* `SatakeTheory.IsBasisModulo.append`: bases of successive quotients.
* `MainEquivalence.LieSplitting.IsMatchedRoot.right_unique`: the bijection is determined.
* `MainEquivalence.LieSplitting.IsMatchedRoot.det_smul`: other bases.
* `MainEquivalence.LieSplitting.isMatchedRoot_append_iff`: smaller submodules.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {K' K E N' : Submodule R V}
  {p r : ℕ} {e : Fin r → V} {v : Fin p → V}

/-- Bases of successive quotients. -/
theorem IsBasisModulo.append (he : IsBasisModulo K' K e) (hv : IsBasisModulo K E v) :
    IsBasisModulo K' E (Fin.append e v) := by
  have hsum (a : Fin (r + p) → R) : ∑ i, a i • Fin.append e v i =
      ∑ i, a (Fin.castAdd p i) • e i + ∑ i, a (Fin.natAdd r i) • v i := by
    simp [Fin.sum_univ_add]
  refine ⟨he.le.trans hv.le, fun i => ?_, fun x hx => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hv.le (he.mem i)
    · simpa using hv.mem i
  · obtain ⟨a, ha, ha'⟩ := hv.existsUnique x hx
    obtain ⟨b, hb, hb'⟩ := he.existsUnique _ ha
    refine ⟨Fin.append b a, ?_, fun c hc => ?_⟩
    · simpa [hsum, sub_sub, add_comm] using hb
    · beta_reduce at hc
      rw [hsum, add_comm, ← sub_sub] at hc
      have h₁ := add_mem (he.le hc) (sum_mem (t := Finset.univ) fun i _ =>
        K.smul_mem (c (Fin.castAdd p i)) (he.mem i))
      rw [sub_add_cancel] at h₁
      have h₂ := ha' _ h₁
      rw [← h₂] at hb'
      have h₃ := hb' _ hc
      rw [← h₂, ← h₃]
      exact (Fin.append_castAdd_natAdd).symm

/-- The dual vectors for the first of two successive quotients. -/
theorem IsDualModulo.left {Q : QuadraticForm R V} {x : Fin (r + p) → V}
    (h : IsDualModulo Q N' K' E (Fin.append e v) x) (he : IsBasisModulo K' K e) :
    IsDualModulo Q N' K' K e (x ∘ Fin.castAdd p) where
  isBasis := he
  mem i := h.mem _
  polar_eq_zero y hy i := h.polar_eq_zero y hy _
  polar_eq i j := by
    simpa using h.polar_eq (Fin.castAdd p i) (Fin.castAdd p j)

end SatakeTheory

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))} [CharZero k] [IsAlgClosed k]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)]
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) {i j : 𝒜.Chart} [Subsingleton (Label A.operation)]
  (hA : IsSpinorChart 𝒜 F₁ A i) (hT : IsSpinorChart 𝒜 F T.chain j)
  (hT' : IsSpinorChart 𝒜 F T.chain i) {D : RootSet A.operation} {p q r : ℕ}
  {K K' : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)}
  {v v' : Fin p → OuterBundle A S.pos hA.isHecke} {u u' : Fin q → OuterBundle A S.pos hA.isHecke}
  {e : Fin r → OuterBundle A S.pos hA.isHecke} {s : (hA.toSpinorSpace hH₁).line D}

/-- Other bases. -/
theorem IsInducedRoot.det_smul {t : (hT'.toSpinorSpace hH₂).line D}
    (h : S.IsInducedRoot hH₁ hH₂ T hA hT' D K v u s t) (P : Matrix (Fin p) (Fin p) A.algebra)
    (hP : ∀ i, v' i - ∑ j, P i j • v j ∈ K) (P' : Matrix (Fin q) (Fin q) A.algebra)
    (hP' : ∀ i, u' i - ∑ j, P' i j • u j ∈ K) :
    S.IsInducedRoot hH₁ hH₂ T hA hT' D K v' u' (P.det • s) (P'.det • t) := by
  have H := S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT'
  have hs := map_smulₛₗ (fockMap (S.leviMap T hA) H.form_map
    (S.leviMap_mem_before hH₁ hH₂ T hA hT' D)) P.det s.1
  have hr {M : Submodule A.algebra (OuterBundle A S.pos hA.isHecke)} {n : ℕ}
      {x y : Fin n → OuterBundle A S.pos hA.isHecke} {N : Matrix (Fin n) (Fin n) A.algebra}
      (h : ∀ i, x i - ∑ j, N i j • y j ∈ M) (i) : (S.posMap T hA ∘ x) i -
        ∑ j, N i j • (S.posMap T hA ∘ y) j ∈ M.map (S.posMap T hA) :=
    ⟨_, h i, by simp⟩
  have h₁ := AreCreated.det_smul h (E := LinearMap.range (S.posMap T hA))
    (E' := LinearMap.range (S.posMap T hA)) H.isotropic H.isotropic LinearMap.map_le_range
    LinearMap.map_le_range (le_sup_left.trans le_sup_right) (fun i => ⟨v i, rfl⟩)
    (fun i => ⟨u i, rfl⟩) P (hr hP) P' (hr hP')
  exact h₁.congr rfl rfl hs.symm rfl

/-- Smaller submodules. -/
theorem isInducedRoot_append_iff {t : (hT'.toSpinorSpace hH₂).line D}
    (he : IsBasisModulo K' K e) (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v)
    {m : ChainNode A.operation} {a : ℕ} (hK : deepRange S.pos hA.isHecke m a ≤ K') :
    S.IsInducedRoot hH₁ hH₂ T hA hT' D K' (Fin.append e v) (Fin.append e u) s t ↔
      S.IsInducedRoot hH₁ hH₂ T hA hT' D K v u s t := by
  have H := S.isHyperbolicSum_rootForm hH₁ hH₂ T hA hT'
  have hc {n : ℕ} (y : Fin n → OuterBundle A S.pos hA.isHecke) : S.posMap T hA ∘ Fin.append e y =
      Fin.append (S.posMap T hA ∘ e) (S.posMap T hA ∘ y) :=
    funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i
  obtain ⟨x, hx⟩ := S.exists_isDualModulo hH₂ T hA hT' D.before (he.append hv) hK
  rw [hc] at hx
  unfold IsInducedRoot
  rw [hc, hc, hA.after_eq hH₁ D]
  exact H.areCreated_append_iff (hA.isLagrangian hH₁ D.after).isotropic LinearMap.map_le_range
    (hx.left ((isBasisModulo_map_iff (S.injective_nodePart T _)).2 he))

/-- An element of the root of the chain determines that of the induced chain. -/
theorem IsInducedRoot.right_unique {t t' : (hT'.toSpinorSpace hH₂).line D}
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v) {m : ChainNode A.operation}
    {a : ℕ} (hK : deepRange S.pos hA.isHecke m a ≤ K)
    (h : S.IsInducedRoot hH₁ hH₂ T hA hT' D K v u s t)
    (h' : S.IsInducedRoot hH₁ hH₂ T hA hT' D K v u s t') : t = t' := by
  obtain ⟨x, hx⟩ := S.exists_isDualModulo hH₂ T hA hT' D.before hv hK
  exact Subtype.ext (AreCreated.right_unique hx h h')

variable {t t' : (hT.toSpinorSpace hH₂).line D}

/-- **An element of the root of the chain determines that of the induced chain.** -/
theorem IsMatchedRoot.right_unique
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v) {m : ChainNode A.operation}
    {a : ℕ} (hK : deepRange S.pos hA.isHecke m a ≤ K)
    (h : S.IsMatchedRoot hH₁ hH₂ T hA hT K v u s t)
    (h' : S.IsMatchedRoot hH₁ hH₂ T hA hT K v u s t') : t = t' :=
  (hT.rootChange hH₂ (hT.of_mem hA.mem) D).injective
    (IsInducedRoot.right_unique S hH₁ hH₂ T hA _ hv hK h h')

/-- **Other bases** multiply the bijection of the roots by determinants. -/
theorem IsMatchedRoot.det_smul (h : S.IsMatchedRoot hH₁ hH₂ T hA hT K v u s t)
    (P : Matrix (Fin p) (Fin p) A.algebra) (hP : ∀ i, v' i - ∑ j, P i j • v j ∈ K)
    (P' : Matrix (Fin q) (Fin q) A.algebra) (hP' : ∀ i, u' i - ∑ j, P' i j • u j ∈ K) :
    S.IsMatchedRoot hH₁ hH₂ T hA hT K v' u' (P.det • s) (P'.det • t) :=
  (IsInducedRoot.det_smul S hH₁ hH₂ T hA _ h P hP P' hP').congr_right S hH₁ hH₂ T hA
    ((hT.rootChange hH₂ (hT.of_mem hA.mem) D).map_smul _ t).symm

/-- **Smaller submodules** give the same bijection of the roots. -/
theorem isMatchedRoot_append_iff (he : IsBasisModulo K' K e)
    (hv : IsBasisModulo K (bundleRange S.pos hA.isHecke D.before) v) {m : ChainNode A.operation}
    {a : ℕ} (hK : deepRange S.pos hA.isHecke m a ≤ K') :
    S.IsMatchedRoot hH₁ hH₂ T hA hT K' (Fin.append e v) (Fin.append e u) s t ↔
      S.IsMatchedRoot hH₁ hH₂ T hA hT K v u s t :=
  S.isInducedRoot_append_iff hH₁ hH₂ T hA _ he hv hK

end MainEquivalence.LieSplitting
