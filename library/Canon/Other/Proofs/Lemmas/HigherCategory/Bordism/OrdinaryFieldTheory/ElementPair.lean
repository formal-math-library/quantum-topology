import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.DisjointUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LabelledPair

/-!
# Pairs of disjoint thickenings and elements

Two families of embeddings of closed manifolds, or two elements over one grid, with disjoint
images form a family with two labels whose fold is the thickening, or the element, of the
disjoint union.

## Main definitions

* `Canon.Bordism.thickeningPair`, `Canon.Bordism.elementPair`.

## Main results

* `Canon.Bordism.IsEmbeddingFamily.sum`, `Canon.Bordism.IsElementData.sum`.
* `Canon.Bordism.thickeningPair_fold`, `Canon.Bordism.elementPair_fold`.
-/

open CategoryTheory Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- A map on a product with a disjoint union is smooth if it is so on both summands. -/
theorem contMDiff_prod_sum {f : Q × (X ⊕ X') → F}
    (h : ContMDiff (𝓘(ℝ, Q).prod I) 𝓘(ℝ, F) ∞ fun q : Q × X ↦ f (q.1, Sum.inl q.2))
    (h' : ContMDiff (𝓘(ℝ, Q).prod I) 𝓘(ℝ, F) ∞ fun q : Q × X' ↦ f (q.1, Sum.inr q.2)) :
    ContMDiff (𝓘(ℝ, Q).prod I) 𝓘(ℝ, F) ∞ f := by
  rintro ⟨s, x | x⟩
  · have hr : ContMDiff I I ∞ (Sum.elim id fun _ : X' ↦ x : X ⊕ X' → X) :=
      contMDiff_id.sumElim contMDiff_const
    refine ((h.comp (contMDiff_fst.prodMk (hr.comp contMDiff_snd))) _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod isOpen_range_inl).mem_nhds
      (show ((s, Sum.inl x) : Q × (X ⊕ X')) ∈ univ ×ˢ range Sum.inl from ⟨trivial, x, rfl⟩)]
    rintro ⟨t, _⟩ ⟨-, y, rfl⟩
    rfl
  · have hr : ContMDiff I I ∞ (Sum.elim (fun _ : X ↦ x) id : X ⊕ X' → X') :=
      contMDiff_const.sumElim contMDiff_id
    refine ((h'.comp (contMDiff_fst.prodMk (hr.comp contMDiff_snd))) _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod isOpen_range_inr).mem_nhds
      (show ((s, Sum.inr x) : Q × (X ⊕ X')) ∈ univ ×ˢ range Sum.inr from ⟨trivial, x, rfl⟩)]
    rintro ⟨t, _⟩ ⟨-, y, rfl⟩
    rfl

/-- The differential of a map of a disjoint union on the first summand. -/
theorem mfderiv_comp_inl {f : X ⊕ X' → F} {x : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (Sum.inl x)) :
    mfderiv I 𝓘(ℝ, F) (f ∘ Sum.inl) x = mfderiv I 𝓘(ℝ, F) f (Sum.inl x) := by
  rw [mfderiv_comp x hf (hasMFDerivAt_inl (q := x)).mdifferentiableAt,
    mfderiv_sumInl (p := Sum.inl x)]
  exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- The differential of a map of a disjoint union on the second summand. -/
theorem mfderiv_comp_inr {f : X ⊕ X' → F} {x : X'}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (Sum.inr x)) :
    mfderiv I 𝓘(ℝ, F) (f ∘ Sum.inr) x = mfderiv I 𝓘(ℝ, F) f (Sum.inr x) := by
  rw [mfderiv_comp x hf (hasMFDerivAt_inr (q' := x)).mdifferentiableAt,
    (hasMFDerivAt_inr (M := X) (I := I) (q' := x)).mfderiv]
  exact ContinuousLinearMap.ext fun _ ↦ rfl

end

variable {d : ℕ} {k : Fin 1 → ℕ}

section Closed

variable {l : ℕ} {M M' : ClosedManifold d} {e : TopologicalSimplex l → M.carrier → ℕ → ℝ}
  {e' : TopologicalSimplex l → M'.carrier → ℕ → ℝ}

/-- Two families of embeddings with disjoint images form one of the disjoint union. -/
theorem IsEmbeddingFamily.sum (he : IsEmbeddingFamily e) (he' : IsEmbeddingFamily e')
    (hd : ∀ s, Disjoint (range (e s)) (range (e' s))) :
    IsEmbeddingFamily (M := M.disjointUnion M') fun s ↦ Sum.elim (e s) (e' s) := by
  obtain ⟨q, R, G, φ, hG, hφ, hval, hemb⟩ := he
  obtain ⟨q', R', G', φ', hG', hφ', hval', hemb'⟩ := he'
  let G₀ : (Fin (q + q') → ℝ) × (M.carrier ⊕ M'.carrier) → Fin (max R R') → ℝ := fun p i ↦
    Sum.elim (fun x ↦ extendByZero (G (p.1 ∘ Fin.castAdd q', x)) i)
      (fun x ↦ extendByZero (G' (p.1 ∘ Fin.natAdd q, x)) i) p.2
  have hcast : ∀ {n : ℕ} (a : Fin n → Fin (q + q')),
      ContMDiff 𝓘(ℝ, Fin (q + q') → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ fun u ↦ u ∘ a := fun a ↦
    contMDiff_pi_space.2 fun i ↦ (contMDiff_pi_space.1 contMDiff_id (a i))
  have hsmooth : ∀ {X : ClosedManifold d} {n S : ℕ} {A : (Fin n → ℝ) × X.carrier → Fin S → ℝ},
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin S → ℝ) ∞ A → ∀ a : Fin n → Fin (q + q'),
        ContMDiff (𝓘(ℝ, Fin (q + q') → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin (max R R') → ℝ) ∞
          fun p : (Fin (q + q') → ℝ) × X.carrier ↦
            fun i : Fin (max R R') ↦ extendByZero (A (p.1 ∘ a, p.2)) i := by
    intro X n S A hA a
    refine contMDiff_pi_space.2 fun i ↦ ?_
    by_cases hi : (i : ℕ) < S
    · simpa [extendByZero, hi, comp_def] using (contMDiff_pi_space.1 hA ⟨i, hi⟩).comp
        (((hcast a).comp contMDiff_fst).prodMk contMDiff_snd)
    · simpa [extendByZero, hi] using contMDiff_const
  have hrec : ∀ s z, Sum.elim (e s) (e' s) z =
      extendByZero (G₀ (Fin.append (φ s) (φ' s), z)) := by
    rintro s (x | x) <;> funext j <;> by_cases hj : j < max R R'
    · simp [G₀, extendByZero, hj, hval, comp_def]
    · simp [extendByZero, hj, hval, show ¬ j < R by omega]
    · simp [G₀, extendByZero, hj, hval', comp_def]
    · simp [extendByZero, hj, hval', show ¬ j < R' by omega]
  have hG₁ : ContMDiff (𝓘(ℝ, Fin (q + q') → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin (max R R') → ℝ) ∞ G₀ :=
    contMDiff_prod_sum (hsmooth hG _) (hsmooth hG' _)
  refine ⟨q + q', max R R', G₀, fun s ↦ Fin.append (φ s) (φ' s), hG₁, ?_, hrec,
    fun s ↦ ⟨?_, ?_⟩⟩
  · refine continuous_pi fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa [comp_def] using (continuous_apply i).comp hφ
    · simpa [comp_def] using (continuous_apply i).comp hφ'
  · intro z z' hz
    have h : Sum.elim (e s) (e' s) z = Sum.elim (e s) (e' s) z' := by
      rw [hrec, hrec]; exact congrArg extendByZero hz
    have he : Injective (e s) := fun x y hxy ↦ (hemb s).1 (extendByZero_injective (by
      rw [← hval, ← hval]; exact hxy))
    have he' : Injective (e' s) := fun x y hxy ↦ (hemb' s).1 (extendByZero_injective (by
      rw [← hval', ← hval']; exact hxy))
    exact he.sumElim he' (fun x y ↦ (hd s).ne_of_mem (mem_range_self x) (mem_range_self y)) h
  · have hG₀ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin (max R R') → ℝ) ∞
        fun z : M.carrier ⊕ M'.carrier ↦ G₀ (Fin.append (φ s) (φ' s), z) :=
      hG₁.comp (contMDiff_const.prodMk contMDiff_id)
    rintro (x | x)
    · rw [← mfderiv_comp_inl ((hG₀ _).mdifferentiableAt (by simp))]
      have hc := mfderiv_comp (f := (fun z ↦ G₀ (Fin.append (φ s) (φ' s), z)) ∘ Sum.inl)
        (g := fun (y : Fin (max R R') → ℝ) (i : Fin R) ↦ y (Fin.castLE (le_max_left R R') i)) x
        (by exact (differentiable_pi.2 fun i ↦ differentiable_apply _).differentiableAt
          |>.mdifferentiableAt)
        ((hG₀.comp ContMDiff.inl).mdifferentiableAt (by simp))
      have heq : (fun (y : Fin (max R R') → ℝ) (i : Fin R) ↦ y (Fin.castLE (le_max_left R R') i)) ∘
          ((fun z ↦ G₀ (Fin.append (φ s) (φ' s), z)) ∘ Sum.inl) = fun x ↦ G (φ s, x) :=
        funext fun y ↦ funext fun i ↦ by simp [G₀, extendByZero, comp_def]
      have hi := (hemb s).2 x
      rw [← heq, hc] at hi
      exact Injective.of_comp hi
    · rw [← mfderiv_comp_inr ((hG₀ _).mdifferentiableAt (by simp))]
      have hc := mfderiv_comp (f := (fun z ↦ G₀ (Fin.append (φ s) (φ' s), z)) ∘ Sum.inr)
        (g := fun (y : Fin (max R R') → ℝ) (i : Fin R') ↦ y (Fin.castLE (le_max_right R R') i)) x
        (by exact (differentiable_pi.2 fun i ↦ differentiable_apply _).differentiableAt
          |>.mdifferentiableAt)
        ((hG₀.comp ContMDiff.inr).mdifferentiableAt (by simp))
      have heq : (fun (y : Fin (max R R') → ℝ) (i : Fin R') ↦
          y (Fin.castLE (le_max_right R R') i)) ∘
          ((fun z ↦ G₀ (Fin.append (φ s) (φ' s), z)) ∘ Sum.inr) = fun x ↦ G' (φ' s, x) :=
        funext fun y ↦ funext fun i ↦ by simp [G₀, extendByZero, comp_def]
      have hi := (hemb' s).2 x
      rw [← heq, hc] at hi
      exact Injective.of_comp hi

end Closed

variable {a : SimplexCategory} {I : IntervalGrid k a.len}

section Closed

variable {M M' : ClosedManifold d} {e : TopologicalSimplex a.len → M.carrier → ℕ → ℝ}
  {e' : TopologicalSimplex a.len → M'.carrier → ℕ → ℝ}

/-- Two disjoint thickened families, labelled apart. -/
def thickeningPair (I : IntervalGrid k a.len) (he : IsEmbeddingFamily e)
    (he' : IsEmbeddingFamily e') (hd : ∀ s, Disjoint (range (e s)) (range (e' s))) :
    BordismFamilyOfDim (d + 1) 1 2 k a.len :=
  BordismFamilyOfDim.pair (thickeningFamily I he) (thickeningFamily I he') rfl
    (disjoint_left.2 fun p hp hp' ↦ disjoint_left.1 (hd p.2) hp.2 hp'.2)

/-- The fold of a pair of thickenings is the thickening of the disjoint union. -/
theorem thickeningPair_fold (he : IsEmbeddingFamily e) (he' : IsEmbeddingFamily e')
    (hd : ∀ s, Disjoint (range (e s)) (range (e' s))) :
    (thickeningPair I he he' hd).reindex (SegalGamma.sumMap 2).toFun (fun _ ↦ OrderHom.id) (𝟙 a) =
      thickeningFamily I (he.sum he' hd) := by
  refine BordismFamilyOfDim.ext I.reindex_id (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine (BordismFamilyOfDim.fold_part _).trans (Set.ext fun p ↦ ?_)
  show (timeParam p ∈ I.box ∧ _) ∨ (timeParam p ∈ I.box ∧ _) ↔
    timeParam p ∈ I.box ∧ p.1.1 ∈ range (Sum.elim (e p.2) (e' p.2))
  rw [Sum.elim_range, mem_union, and_or_left]

end Closed

section Elements

variable {M N M' N' : ClosedManifold d} {W : UnorientedBordism M N}
  {W' : UnorientedBordism M' N'} {e₀ : TopologicalSimplex a.len → M.carrier → ℕ → ℝ}
  {e₁ : TopologicalSimplex a.len → N.carrier → ℕ → ℝ}
  {e₀' : TopologicalSimplex a.len → M'.carrier → ℕ → ℝ}
  {e₁' : TopologicalSimplex a.len → N'.carrier → ℕ → ℝ}
  {c₀ c₁ : TopologicalSimplex a.len → ℝ} {η η' : ℝ}
  {ι : TopologicalSimplex a.len → W.carrier → (ℕ → ℝ) × ℝ}
  {ι' : TopologicalSimplex a.len → W'.carrier → (ℕ → ℝ) × ℝ}

/-- Two families of maps form one of the disjoint union. -/
theorem IsSimplexFamily.sum {l : ℕ} {ι : TopologicalSimplex l → W.carrier → (ℕ → ℝ) × ℝ}
    {ι' : TopologicalSimplex l → W'.carrier → (ℕ → ℝ) × ℝ} (h : IsSimplexFamily W ι)
    (h' : IsSimplexFamily W' ι') :
    IsSimplexFamily (W.sum W') fun s ↦ Sum.elim (ι s) (ι' s) := by
  obtain ⟨q, F, φ, ⟨R, hR, hF⟩, hφ, hval⟩ := h
  obtain ⟨q', F', φ', ⟨R', hR', hF'⟩, hφ', hval'⟩ := h'
  refine ⟨q + q', fun u ↦ Sum.elim (F (u ∘ Fin.castAdd q')) (F' (u ∘ Fin.natAdd q)),
    fun s ↦ Fin.append (φ s) (φ' s), ⟨max R R', ?_, ?_⟩, ?_, fun s ↦ ?_⟩
  · rintro u (w | w) j hj
    exacts [hR _ w j ((le_max_left _ _).trans hj), hR' _ w j ((le_max_right _ _).trans hj)]
  · have key : ∀ {X Y : ClosedManifold d} {V : UnorientedBordism X Y} {n S : ℕ}
        {A : (Fin n → ℝ) → V.carrier → (ℕ → ℝ) × ℝ}, (∀ u v j, S ≤ j → (A u v).1 j = 0) →
        ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin S → ℝ) × ℝ) ∞
          (fun p : (Fin n → ℝ) × V.carrier ↦ truncate S (A p.1 p.2)) →
        ∀ a : Fin n → Fin (q + q'), ContMDiff (𝓘(ℝ, Fin (q + q') → ℝ).prod (collarModel d))
          𝓘(ℝ, (Fin (max R R') → ℝ) × ℝ) ∞
          fun p : (Fin (q + q') → ℝ) × V.carrier ↦ truncate (max R R') (A (p.1 ∘ a) p.2) := by
      intro X Y V n S A hA hAs a
      have hc : ContMDiff 𝓘(ℝ, Fin (q + q') → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ fun u ↦ u ∘ a :=
        contMDiff_pi_space.2 fun i ↦ contMDiff_pi_space.1 contMDiff_id (a i)
      have h₁ := (contMDiff_prod_module_iff _).1
        (hAs.comp ((hc.comp contMDiff_fst).prodMk (contMDiff_snd (I := 𝓘(ℝ, Fin (q + q') → ℝ)))))
      refine (contMDiff_prod_module_iff _).2 ⟨contMDiff_pi_space.2 fun i ↦ ?_, h₁.2⟩
      by_cases hi : (i : ℕ) < S
      · exact contMDiff_pi_space.1 h₁.1 ⟨i, hi⟩
      · exact (contMDiff_const (c := (0 : ℝ))).congr fun p ↦ hA _ _ i (not_lt.1 hi)
    exact contMDiff_prod_sum (key hR hF _) (key hR' hF' _)
  · refine continuous_pi fun i ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa [comp_def] using (continuous_apply i).comp hφ
    · simpa [comp_def] using (continuous_apply i).comp hφ'
  · funext z
    rcases z with w | w <;> simp [hval, hval', comp_def]

/-- Two elements' data with disjoint images form those of the disjoint union. -/
theorem IsElementData.sum (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (h' : IsElementData W' I e₀' e₁' c₀ c₁ η ι')
    (hd : ∀ s, Disjoint (range (ι s)) (range (ι' s))) :
    IsElementData (W.sum W') I (fun s ↦ Sum.elim (e₀ s) (e₀' s))
      (fun s ↦ Sum.elim (e₁ s) (e₁' s)) c₀ c₁ η fun s ↦ Sum.elim (ι s) (ι' s) where
  isSimplexFamily := h.isSimplexFamily.sum h'.isSimplexFamily
  continuous_start := h.continuous_start
  continuous_stop := h.continuous_stop
  isProductEnded s := by
    simpa only [min_self] using (h.isProductEnded s).sum (h'.isProductEnded s) (hd s)
  submersive s z j hj hlo hhi h0 := by
    obtain ⟨R, hR⟩ := ((h.isProductEnded s).sum (h'.isProductEnded s) (hd s)).exists_immersed
    have hsm : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞
        fun v : W.carrier ⊕ W'.carrier ↦ (Sum.elim (ι s) (ι' s) v).2 :=
      ((contMDiff_prod_module_iff _).1 hR.contMDiff).2
    rcases z with w | w
    · exact h.submersive s w j hj hlo hhi
        ((mfderiv_comp_inl ((hsm (Sum.inl w)).mdifferentiableAt (by simp))).trans h0)
    · exact h'.submersive s w j hj hlo hhi
        ((mfderiv_comp_inr ((hsm (Sum.inr w)).mdifferentiableAt (by simp))).trans h0)

/-- Two disjoint elements, labelled apart. -/
def elementPair (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (h' : IsElementData W' I e₀' e₁' c₀ c₁ η' ι')
    (hd : ∀ s, Disjoint (range (ι s)) (range (ι' s))) :
    BordismFamilyOfDim (d + 1) 1 2 k a.len :=
  BordismFamilyOfDim.pair (elementFamily h) (elementFamily h') rfl
    (disjoint_left.2 fun p hp hp' ↦ disjoint_left.1
      ((h.isProductEnded p.2).disjoint_extendedImage (h'.isProductEnded p.2) (hd p.2)) hp.2 hp'.2)

/-- The fold of a pair of elements is the element of the disjoint union. -/
theorem elementPair_fold (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (h' : IsElementData W' I e₀' e₁' c₀ c₁ η ι')
    (hd : ∀ s, Disjoint (range (ι s)) (range (ι' s))) :
    (elementPair h h' hd).reindex (SegalGamma.sumMap 2).toFun (fun _ ↦ OrderHom.id) (𝟙 a) =
      elementFamily (h.sum h' hd) := by
  refine BordismFamilyOfDim.ext I.reindex_id (funext fun β ↦ ?_)
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine (BordismFamilyOfDim.fold_part _).trans (Set.ext fun p ↦ ?_)
  show (timeParam p ∈ I.box ∧ _) ∨ (timeParam p ∈ I.box ∧ _) ↔
    timeParam p ∈ I.box ∧ (p.1.1, p.1.2 0) ∈ extendedImage (W.sum W') _ _ _ _ _
  rw [extendedImage_sum, mem_union, and_or_left]

end Elements

end Canon.Bordism
