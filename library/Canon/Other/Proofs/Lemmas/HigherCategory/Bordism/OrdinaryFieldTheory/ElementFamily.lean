import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EmbeddingBlend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductEnded

/-!
# Elements from families of embeddings with product ends

A family over a simplex of product-ended embeddings of a bordism, smooth in finitely many
parameters which depend continuously on the simplex, is continued by products and cut to a grid
whose intervals lie where the time is submersive: an element of the bordisms in one direction.

## Main definitions

* `Canon.Bordism.IsSimplexFamily`, `Canon.Bordism.IsElementData`, `Canon.Bordism.elementFamily`.

## Main results

* `Canon.Bordism.elementFamily_reindex`, `Canon.Bordism.isEmbeddedBordism_elementFamily`.
-/

open CategoryTheory Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d l : ℕ} {k : Fin 1 → ℕ} {M N : ClosedManifold d} (W : UnorientedBordism M N)

/-- A family over a simplex of maps of `W` which is smooth in a point of some `ℝ^q` depending
continuously on the simplex. -/
def IsSimplexFamily (ι : TopologicalSimplex l → W.carrier → (ℕ → ℝ) × ℝ) : Prop :=
  ∃ (q : ℕ) (F : (Fin q → ℝ) → W.carrier → (ℕ → ℝ) × ℝ) (φ : TopologicalSimplex l → Fin q → ℝ),
    IsSmoothFamily W F ∧ Continuous φ ∧ ∀ s, ι s = F (φ s)

/-- What makes an element: a family of product-ended embeddings, and a grid in whose intervals the
time of a point outside the product ends has nonzero differential. -/
structure IsElementData (I : IntervalGrid k l) (e₀ : TopologicalSimplex l → M.carrier → ℕ → ℝ)
    (e₁ : TopologicalSimplex l → N.carrier → ℕ → ℝ) (c₀ c₁ : TopologicalSimplex l → ℝ) (η : ℝ)
    (ι : TopologicalSimplex l → W.carrier → (ℕ → ℝ) × ℝ) : Prop where
  isSimplexFamily : IsSimplexFamily W ι
  continuous_start : Continuous c₀
  continuous_stop : Continuous c₁
  isProductEnded : ∀ s, IsProductEnded W (e₀ s) (e₁ s) (c₀ s) (c₁ s) η (ι s)
  submersive : ∀ s w j, (ι s w).2 ∈ Icc ((I 0).lo j s) ((I 0).hi j s) → c₀ s + η ≤ (ι s w).2 →
    (ι s w).2 ≤ c₁ s - η → mfderiv (collarModel d) 𝓘(ℝ, ℝ) (fun v ↦ (ι s v).2) w ≠ 0

variable {W} {I : IntervalGrid k l} {e₀ : TopologicalSimplex l → M.carrier → ℕ → ℝ}
  {e₁ : TopologicalSimplex l → N.carrier → ℕ → ℝ} {c₀ c₁ : TopologicalSimplex l → ℝ} {η : ℝ}
  {ι : TopologicalSimplex l → W.carrier → (ℕ → ℝ) × ℝ}

/-- Intervals inside the product ends need no further condition. -/
theorem IsElementData.of_intervals (hι : IsSimplexFamily W ι) (h₀ : Continuous c₀)
    (h₁ : Continuous c₁) (h : ∀ s, IsProductEnded W (e₀ s) (e₁ s) (c₀ s) (c₁ s) η (ι s))
    (hI : ∀ s j, (I 0).hi j s < c₀ s + η ∨ c₁ s - η < (I 0).lo j s) :
    IsElementData W I e₀ e₁ c₀ c₁ η ι :=
  ⟨hι, h₀, h₁, h, fun s w j hj ha hb ↦ by
    rcases hI s j with h' | h' <;> linarith [hj.1, hj.2]⟩

/-- A single immersed map is a family. -/
theorem isSimplexFamily_const {f : W.carrier → (ℕ → ℝ) × ℝ} {R : ℕ} (hf : IsImmersedIn W R f) :
    IsSimplexFamily W fun _ : TopologicalSimplex l ↦ f :=
  ⟨0, fun _ ↦ f, fun _ ↦ 0, ⟨R, fun _ ↦ hf.eq_zero, hf.contMDiff.comp contMDiff_snd⟩,
    continuous_const, fun _ ↦ rfl⟩

namespace IsSimplexFamily

variable (hι : IsSimplexFamily W ι)
include hι

/-- A family lies in finitely many coordinates. -/
theorem exists_bound : ∃ R, ∀ s w j, R ≤ j → (ι s w).1 j = 0 := by
  obtain ⟨q, F, φ, ⟨R, hR, -⟩, -, hval⟩ := hι
  exact ⟨R, fun s w j hj ↦ by rw [hval]; exact hR _ _ j hj⟩

/-- A family is continuous. -/
theorem continuous : Continuous fun p : TopologicalSimplex l × W.carrier ↦ ι p.1 p.2 := by
  obtain ⟨q, F, φ, ⟨R, hR, hF⟩, hφ, hval⟩ := hι
  have hc : Continuous fun p : TopologicalSimplex l × W.carrier ↦ truncate R (F (φ p.1) p.2) :=
    hF.continuous.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  simp only [hval]
  refine (continuous_pi fun j ↦ ?_).prodMk hc.snd
  by_cases hj : j < R
  · exact (continuous_apply (⟨j, hj⟩ : Fin R)).comp hc.fst
  · simp only [hR _ _ j (not_lt.1 hj)]
    exact continuous_const

end IsSimplexFamily

/-- The boundary embedding read off along a collar is a family of embeddings. -/
theorem isEmbeddingFamily_boundary {X : ClosedManifold d} {j : X.Collar → W.carrier}
    (hj : IsOpenEmbedding j) (hjs : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ j)
    (hι : IsSimplexFamily W ι) (hinj : ∀ s, Injective (ι s))
    (himm : ∀ s, ∃ R, IsImmersedIn W R (ι s)) {e : TopologicalSimplex l → X.carrier → ℕ → ℝ}
    {c : TopologicalSimplex l → ℝ} (hje : ∀ s x, ι s (j (x, 0)) = (e s x, c s)) :
    IsEmbeddingFamily e := by
  obtain ⟨q, F, φ, ⟨R, hR, hF⟩, hφ, hval⟩ := hι
  have hpt : ContMDiff (𝓡 d) (collarModel d) ∞ fun x : X.carrier ↦ j (x, 0) :=
    hjs.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  let G : (Fin q → ℝ) × X.carrier → Fin R → ℝ := fun p ↦ (truncate R (F p.1 (j (p.2, 0)))).1
  have hG : ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ G :=
    ((contMDiff_prod_module_iff _).1
      (hF.comp (contMDiff_fst.prodMk (hpt.comp contMDiff_snd)))).1
  have he : ∀ s x, e s x = extendByZero (G (φ s, x)) := fun s x ↦ funext fun i ↦ by
    have hFe : (F (φ s) (j (x, 0))).1 = e s x := by rw [← hval, hje]
    by_cases hi : i < R
    · simp [G, truncate, extendByZero, hi, hFe]
    · simp [extendByZero, hi, ← hFe, hR _ _ i (not_lt.1 hi)]
  refine ⟨q, R, G, φ, hG, hφ, he, fun s ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩⟩
  · have h : e s x = e s y := by rw [he, he]; exact congrArg extendByZero hxy
    exact congrArg Prod.fst (hj.injective (hinj s ((hje s x).trans (h ▸ (hje s y).symm))))
  · obtain ⟨R', hR'⟩ := himm s
    have hGx : MDifferentiableAt (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x ↦ G (φ s, x)) x :=
      (hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hj₀ : Injective
        (mfderiv (𝓡 d) (collarModel d) (fun x : X.carrier ↦ j (x, 0)) x) := by
      have hinl : MDifferentiableAt (𝓡 d) (collarModel d)
          (fun x : X.carrier ↦ ((x, 0) : X.Collar)) x :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      rw [show (fun x : X.carrier ↦ j (x, 0)) = j ∘ fun x ↦ ((x, 0) : X.Collar) from rfl,
        mfderiv_comp x ((hjs _).mdifferentiableAt (by simp)) hinl]
      refine Injective.comp (g := mfderiv (collarModel d) (collarModel d) j (x, 0))
        ((hjs _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
      rw [mfderiv_prodMk (f := fun x : X.carrier ↦ x) (g := fun _ ↦ (0 : EuclideanHalfSpace 1))
        mdifferentiableAt_id mdifferentiableAt_const]
      rw [← Function.id_def, mfderiv_id]
      exact fun a b hab ↦ congrArg Prod.fst hab
    let A : (Fin R → ℝ) → (Fin R' → ℝ) × ℝ := fun y ↦
      (fun i ↦ if h : (i : ℕ) < R then y ⟨i, h⟩ else 0, c s)
    have hA : Differentiable ℝ A := by
      refine (differentiable_pi.2 fun i ↦ ?_).prodMk (differentiable_const _)
      by_cases h : (i : ℕ) < R <;> simp only [h, dite_true, dite_false] <;> fun_prop
    have hcomp : (truncate R' ∘ ι s) ∘ (fun x : X.carrier ↦ j (x, 0)) =
        A ∘ fun x ↦ G (φ s, x) := funext fun y ↦ Prod.ext (funext fun i ↦ by
          by_cases h : (i : ℕ) < R
          · simp [A, truncate, hje, he, extendByZero, h]
          · simp [A, truncate, hje, he, extendByZero, h])
        (by simp [A, truncate, hje])
    have hc₁ := mfderiv_comp (f := fun x : X.carrier ↦ j (x, 0)) (g := truncate R' ∘ ι s) x
      (hR'.contMDiff.mdifferentiableAt (by simp)) (hpt.mdifferentiableAt (by simp))
    have hc₂ := mfderiv_comp (f := fun x ↦ G (φ s, x)) (g := A) x (hA _).mdifferentiableAt hGx
    have h3 : Injective (mfderiv (𝓡 d) 𝓘(ℝ, (Fin R' → ℝ) × ℝ) (A ∘ fun x ↦ G (φ s, x)) x) := by
      rw [← hcomp, hc₁]
      exact (hR'.injective_mfderiv _).comp hj₀
    rw [hc₂] at h3
    exact Injective.of_comp h3

namespace IsElementData

variable (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
include h

/-- The incoming ends form a family of embeddings. -/
theorem isEmbeddingFamily_in : IsEmbeddingFamily e₀ :=
  isEmbeddingFamily_boundary W.isOpenEmbedding_inCollar W.isLocalDiffeomorph_inCollar
    h.isSimplexFamily (fun s ↦ (h.isProductEnded s).injective)
    (fun s ↦ (h.isProductEnded s).exists_immersed) fun s ↦ (h.isProductEnded s).apply_in

/-- The outgoing ends form a family of embeddings. -/
theorem isEmbeddingFamily_out : IsEmbeddingFamily e₁ :=
  isEmbeddingFamily_boundary W.isOpenEmbedding_outCollar W.isLocalDiffeomorph_outCollar
    h.isSimplexFamily (fun s ↦ (h.isProductEnded s).injective)
    (fun s ↦ (h.isProductEnded s).exists_immersed) fun s ↦ (h.isProductEnded s).apply_out

omit h in
/-- Before the width of the incoming end the continued image is the product. -/
theorem _root_.Canon.Bordism.IsProductEnded.mem_extendedImage_in {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {u v : ℝ} {f : W.carrier → (ℕ → ℝ) × ℝ}
    (hf : IsProductEnded W a b u v η f) {p : (ℕ → ℝ) × ℝ} (hp : p.2 < u + η) :
    p ∈ extendedImage W a b u v f ↔ p.1 ∈ range a := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rintro ((⟨w, rfl⟩ | ⟨hp', -⟩) | ⟨-, hp'⟩)
    · exact hf.slice_in w hp
    · exact hp'
    · exact absurd (mem_Ici.1 hp') (by linarith [hf.separated, hf.pos])
  · rcases le_or_gt p.2 u with hu | hu
    · exact Or.inl (Or.inr ⟨⟨x, hx⟩, hu⟩)
    · obtain ⟨w, hw⟩ := hf.product_in x p.2 ⟨hu.le, hp⟩
      exact Or.inl (Or.inl ⟨w, hw.trans (Prod.ext hx rfl)⟩)

omit h in
/-- After the width of the outgoing end the continued image is the product. -/
theorem _root_.Canon.Bordism.IsProductEnded.mem_extendedImage_out {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {u v : ℝ} {f : W.carrier → (ℕ → ℝ) × ℝ}
    (hf : IsProductEnded W a b u v η f) {p : (ℕ → ℝ) × ℝ} (hp : v - η < p.2) :
    p ∈ extendedImage W a b u v f ↔ p.1 ∈ range b := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rintro ((⟨w, rfl⟩ | ⟨-, hp'⟩) | ⟨hp', -⟩)
    · exact hf.slice_out w hp
    · exact absurd (mem_Iic.1 hp') (by linarith [hf.separated, hf.pos])
    · exact hp'
  · rcases le_or_gt v p.2 with hu | hu
    · exact Or.inr ⟨⟨x, hx⟩, hu⟩
    · obtain ⟨w, hw⟩ := hf.product_out x p.2 ⟨hp, hu.le⟩
      exact Or.inl (Or.inl ⟨w, hw.trans (Prod.ext hx rfl)⟩)

omit h in
/-- Between the two times the continued image is the image of the interior. -/
theorem _root_.Canon.Bordism.IsProductEnded.mem_extendedImage_between {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {u v : ℝ} {f : W.carrier → (ℕ → ℝ) × ℝ}
    (hf : IsProductEnded W a b u v η f) {p : (ℕ → ℝ) × ℝ} (hu : u < p.2) (hv : p.2 < v) :
    p ∈ extendedImage W a b u v f ↔
      ∃ w, (collarModel d).IsInteriorPoint w ∧ f w = p := by
  refine ⟨?_, fun ⟨w, _, hw⟩ ↦ Or.inl (Or.inl ⟨w, hw⟩)⟩
  rintro ((⟨w, rfl⟩ | ⟨-, hp'⟩) | ⟨-, hp'⟩)
  · refine ⟨w, ?_, rfl⟩
    by_contra hw
    have hw' : w ∈ (collarModel d).boundary W.carrier := by
      rw [← ModelWithCorners.compl_interior]
      exact hw
    rw [W.boundary_eq] at hw'
    rcases hw' with ⟨⟨x, t⟩, (ht : t = 0), rfl⟩ | ⟨⟨x, t⟩, (ht : t = 0), rfl⟩ <;> subst ht
    · exact hu.ne' (congrArg Prod.snd (hf.apply_in x))
    · exact hv.ne (congrArg Prod.snd (hf.apply_out x))
  · exact absurd (mem_Iic.1 hp') (not_le.2 hu)
  · exact absurd (mem_Ici.1 hp') (not_le.2 hv)

/-- The continued images form a closed set. -/
theorem isClosed : IsClosed
    {p : Point 1 l | (p.1.1, p.1.2 0) ∈
      extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2)} := by
  have hK : IsClosed (range fun p : TopologicalSimplex l × W.carrier ↦ (ι p.1 p.2, p.1)) :=
    (isCompact_range (h.isSimplexFamily.continuous.prodMk continuous_fst)).isClosed
  have h₀ : IsClosed ({p : Point 1 l | p.1.1 ∈ range (e₀ p.2)} ∩ {p | p.1.2 0 ≤ c₀ p.2}) :=
    h.isEmbeddingFamily_in.isClosed.inter
      (isClosed_le (by fun_prop) (h.continuous_start.comp continuous_snd))
  have h₁ : IsClosed ({p : Point 1 l | p.1.1 ∈ range (e₁ p.2)} ∩ {p | c₁ p.2 ≤ p.1.2 0}) :=
    h.isEmbeddingFamily_out.isClosed.inter
      (isClosed_le (h.continuous_stop.comp continuous_snd) (by fun_prop))
  convert ((hK.preimage (by fun_prop :
    Continuous fun p : Point 1 l ↦ ((p.1.1, p.1.2 0), p.2))).union h₀).union h₁ using 1
  ext p
  refine or_congr (or_congr ⟨fun ⟨w, hw⟩ ↦ ⟨(p.2, w), Prod.ext hw rfl⟩, fun ⟨⟨s, w⟩, hw⟩ ↦
    ⟨w, (congrArg Prod.snd hw) ▸ congrArg Prod.fst hw⟩⟩ Iff.rfl) Iff.rfl

/-- The continued images, cut to the grid, form a family of bordisms. -/
theorem isBordismFamilyOfDim : IsBordismFamilyOfDim (d + 1) I
    {p | timeParam p ∈ I.box ∧ (p.1.1, p.1.2 0) ∈
      extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2)} := by
  set S : Set (Point 1 l) := {p | timeParam p ∈ I.box ∧ (p.1.1, p.1.2 0) ∈
      extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2)}
  have hclosed : ∀ p ∈ closure S, timeParam p ∈ I.box → p ∈ S := fun p hp hb ↦
    ⟨hb, closure_minimal (fun q (hq : q ∈ S) ↦ hq.2) h.isClosed hp⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' S) := by
    have hc : IsCompact (range fun p : TopologicalSimplex l × W.carrier ↦ (ι p.1 p.2).1) :=
      isCompact_range (continuous_fst.comp h.isSimplexFamily.continuous)
    refine (((Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
      (hc.image (continuous_apply j)).isBounded).union h.isEmbeddingFamily_in.isBounded).union
      h.isEmbeddingFamily_out.isBounded).subset ?_
    rintro _ ⟨p, ⟨-, (⟨w, hw⟩ | hp) | hp⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨(p.2, w), congrArg Prod.fst hw⟩)
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨p.2, hp.1⟩))
    · exact Or.inr (mem_iUnion.2 ⟨p.2, hp.1⟩)
  obtain ⟨q, F, φ, ⟨R, hR, hF⟩, hφ, hval⟩ := h.isSimplexFamily
  obtain ⟨R₀, hR₀⟩ := h.isEmbeddingFamily_in.exists_bound
  obtain ⟨R₁, hR₁⟩ := h.isEmbeddingFamily_out.exists_bound
  have hz₀ : ∀ s a j, R ≤ j → e₀ s a j = 0 := fun s a j hj ↦
    (congrFun (congrArg Prod.fst ((h.isProductEnded s).apply_in a)) j).symm.trans
      (by rw [hval]; exact hR _ _ j hj)
  have hz₁ : ∀ s a j, R ≤ j → e₁ s a j = 0 := fun s a j hj ↦
    (congrFun (congrArg Prod.fst ((h.isProductEnded s).apply_out a)) j).symm.trans
      (by rw [hval]; exact hR _ _ j hj)
  have hzero : ∀ p ∈ S, ∀ j, R ≤ j → p.1.1 j = 0 := by
    rintro p ⟨-, (⟨w, hw⟩ | hp) | hp⟩ j hj
    · rw [← (congrArg Prod.fst hw :)]
      rw [hval]
      exact hR _ _ j hj
    · obtain ⟨x, hx⟩ := hp.1
      exact (congrFun hx j).symm.trans (hz₀ _ x j hj)
    · obtain ⟨x, hx⟩ := hp.1
      exact (congrFun hx j).symm.trans (hz₁ _ x j hj)
  -- the image of the interior
  let f : (Fin q → ℝ) × W.carrier → (Fin R → ℝ) × (Fin 1 → ℝ) :=
    fun a ↦ ((truncate R (F a.1 a.2)).1, fun _ ↦ (F a.1 a.2).2)
  have hf : ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (collarModel d))
      𝓘(ℝ, (Fin R → ℝ) × (Fin 1 → ℝ)) ∞ f := by
    have h' := (contMDiff_prod_module_iff _).1 hF
    exact h'.1.prodMk_space (contMDiff_pi_space.2 fun _ ↦ h'.2)
  have hfι : ∀ (s : TopologicalSimplex l) (w : W.carrier) (b : (Fin R → ℝ) × (Fin 1 → ℝ)),
      f (φ s, w) = b ↔ ι s w = ((inclPoint R (b, s)).1.1, (inclPoint R (b, s)).1.2 0) := by
    intro s w b
    rw [hval, Prod.ext_iff, Prod.ext_iff]
    refine and_congr ⟨fun hb ↦ funext fun j ↦ ?_, fun hb ↦ funext fun j ↦ ?_⟩
      ⟨fun hb ↦ congrFun hb 0, fun hb ↦ funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact hb⟩
    · by_cases hj : j < R
      · simp [inclPoint, hj, ← hb, f, truncate]
      · simp [inclPoint, hj, hR _ _ j (not_lt.1 hj)]
    · simp [f, truncate, hb, inclPoint]
  have hfinj : ∀ s, Injective fun w ↦ f (φ s, w) := fun s w w' hww ↦
    (h.isProductEnded s).injective (((hfι s w _).1 hww).trans ((hfι s w' _).1 rfl).symm)
  have hfd : ∀ s w, Injective
      (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × (Fin 1 → ℝ)) (fun w ↦ f (φ s, w)) w) := by
    intro s w
    obtain ⟨R', hR'⟩ := (h.isProductEnded s).exists_immersed
    refine injective_mfderiv_of_comp (g := truncate R' ∘ ι s)
      (φ := fun y : (Fin R → ℝ) × (Fin 1 → ℝ) ↦
        ((fun i ↦ if hi : (i : ℕ) < R then y.1 ⟨i, hi⟩ else 0 : Fin R' → ℝ), y.2 0))
      ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) ?_
      (Eventually.of_forall fun v ↦ Prod.ext (funext fun i ↦ ?_) ?_) (hR'.injective_mfderiv w)
    · refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun i ↦ ?_) (by fun_prop)
      by_cases hi : (i : ℕ) < R <;> simp only [hi, dite_true, dite_false] <;> fun_prop
    · by_cases hi : (i : ℕ) < R
      · simp [f, truncate, hi, hval]
      · simp [f, truncate, hi, hval, hR _ _ i (not_lt.1 hi)]
    · simp [f, truncate, hval]
  have hmid := isFibrewiseSubmanifold_image hf hφ hfinj hfd
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hmid
  -- the two ends
  have hends : ∀ {X : ClosedManifold d} {e : TopologicalSimplex l → X.carrier → ℕ → ℝ},
      IsEmbeddingFamily e → (∀ s x j, R ≤ j → e s x j = 0) →
      IsFibrewiseSubmanifold (d + 1) {p : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l |
        (inclPoint R p).1.1 ∈ range (e p.2)} := by
    intro X e he he0
    obtain ⟨q', G', φ', hG', hφ', hback, hG'd⟩ := he.exists_smooth_le he0
    have hG'inj : ∀ s, Injective fun x ↦ G' (φ' s, x) := fun s x y hxy ↦ he.injective s (by
      rw [hback, hback]; exact congrArg extendByZero hxy)
    convert isFibrewiseSubmanifold_thickening hG' hφ' hG'inj hG'd using 1
    ext p
    refine exists_congr fun x ↦ ?_
    rw [hback]
    exact extendByZero_injective.eq_iff
  have hbox : IsOpen {y : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l |
      (y.1.2, y.2) ∈ I.box} := I.isOpen_box.preimage (by fun_prop)
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ⟨R, hzero, IsFibrewiseSubmanifold.of_local fun x hx ↦ ?_⟩)
      (isClosed := hclosed)
      (proper := fun L hL hLb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hL hLb)
      (bounded := hbdd)
      (submersive := fun p hp i j hj ↦ ?_)
  · have hpe := h.isProductEnded x.2
    obtain ⟨hxb, hxm⟩ := hx
    rcases lt_or_ge (x.1.2 0) (c₀ x.2 + η) with hlo | hlo
    · refine ⟨_, {y | (y.1.2, y.2) ∈ I.box} ∩ {y | y.1.2 0 < c₀ y.2 + η},
        hends h.isEmbeddingFamily_in hz₀, (hpe.mem_extendedImage_in hlo).1 hxm,
        hbox.inter (isOpen_lt (by fun_prop) ((h.continuous_start.comp continuous_snd).add
          continuous_const)), ⟨hxb, hlo⟩, fun y hy ↦ ?_⟩
      exact (and_iff_right hy.1).trans ((h.isProductEnded y.2).mem_extendedImage_in hy.2)
    rcases lt_or_ge (c₁ x.2 - η) (x.1.2 0) with hhi | hhi
    · refine ⟨_, {y | (y.1.2, y.2) ∈ I.box} ∩ {y | c₁ y.2 - η < y.1.2 0},
        hends h.isEmbeddingFamily_out hz₁, (hpe.mem_extendedImage_out hhi).1 hxm,
        hbox.inter (isOpen_lt ((h.continuous_stop.comp continuous_snd).sub continuous_const)
          (by fun_prop)), ⟨hxb, hhi⟩, fun y hy ↦ ?_⟩
      exact (and_iff_right hy.1).trans ((h.isProductEnded y.2).mem_extendedImage_out hy.2)
    have hu : c₀ x.2 < x.1.2 0 := by linarith [hpe.pos]
    have hv : x.1.2 0 < c₁ x.2 := by linarith [hpe.pos]
    refine ⟨_, {y | (y.1.2, y.2) ∈ I.box} ∩ ({y | c₀ y.2 < y.1.2 0} ∩ {y | y.1.2 0 < c₁ y.2}),
      hmid, ?_, hbox.inter ((isOpen_lt (h.continuous_start.comp continuous_snd) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (h.continuous_stop.comp continuous_snd))), ⟨hxb, hu, hv⟩,
      fun y hy ↦ ?_⟩
    · obtain ⟨w, hw, hwp⟩ := (hpe.mem_extendedImage_between hu hv).1 hxm
      exact ⟨w, hw, (hfι _ _ _).2 hwp⟩
    · exact (and_iff_right hy.1).trans (((h.isProductEnded y.2).mem_extendedImage_between
        (p := ((inclPoint R y).1.1, y.1.2 0)) hy.2.1 hy.2.2).trans
        (exists_congr fun w ↦ and_congr_right fun _ ↦ (hfι _ _ _).symm))
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨hpb, hpm⟩ := hp
    have hpe := h.isProductEnded p.2
    have hline : ∀ {U : Set ℝ} {A : Set (ℕ → ℝ)}, IsOpen U → p.1.2 0 ∈ U →
        (∀ t ∈ U, (p.1.1, t) ∈ extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2) ↔
          p.1.1 ∈ A) → SurjectsOntoTimesFrom (verticalTangent S p) 0 := by
      intro U A hU hpU hiff
      have hA : p.1.1 ∈ A := (hiff _ hpU).1 hpm
      refine surjectsOntoTimesFrom_of_line (hzero p ⟨hpb, hpm⟩) ?_ 0
      have hc : Continuous fun t : ℝ ↦
          timeParam (((p.1.1, p.1.2 + fun _ ↦ t), p.2) : Point 1 l) :=
        continuous_timeParam.comp (by fun_prop)
      have hc' : Continuous fun t : ℝ ↦ p.1.2 0 + t := by fun_prop
      filter_upwards [hc.continuousAt.eventually (I.isOpen_box.mem_nhds
        (show timeParam (((p.1.1, p.1.2 + fun _ ↦ (0 : ℝ)), p.2) : Point 1 l) ∈ I.box by
          simpa [← Pi.zero_def, timeParam] using hpb)),
        hc'.continuousAt.eventually (hU.mem_nhds (show p.1.2 0 + 0 ∈ U by simpa using hpU))]
        with t ht htU
      exact ⟨ht, (hiff _ htU).2 hA⟩
    rcases lt_or_ge (p.1.2 0) (c₀ p.2 + η) with hlo | hlo
    · exact hline (U := Iio (c₀ p.2 + η)) isOpen_Iio hlo fun t ht ↦ hpe.mem_extendedImage_in ht
    rcases lt_or_ge (c₁ p.2 - η) (p.1.2 0) with hhi | hhi
    · exact hline (U := Ioi (c₁ p.2 - η)) isOpen_Ioi hhi fun t ht ↦ hpe.mem_extendedImage_out ht
    obtain ⟨w, hw, hwp⟩ := (hpe.mem_extendedImage_between (by linarith [hpe.pos])
      (by linarith [hpe.pos])).1 hpm
    have hwt : (ι p.2 w).2 = p.1.2 0 := by rw [hwp]
    have hne := h.submersive p.2 w j (hwt ▸ hj) (hwt ▸ hlo) (hwt ▸ hhi)
    obtain ⟨U, v₀, ψ, hU, hv₀, hψ₀, -, -, -, hg, hgd⟩ := exists_parametrisation hf hφ hw p.2
    obtain ⟨u, hu⟩ : ∃ u, (fibreDeriv (fun a : _ × TopologicalSimplex l ↦ f (φ a.2, ψ a.1))
        (v₀, p.2) u).2 0 ≠ 0 := by
      by_contra! hall
      refine hne (ContinuousLinearMap.ext fun u ↦ ?_)
      let T : (Fin R → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
      have hcomp : (fun v ↦ (ι p.2 v).2) = T ∘ fun v ↦ f (φ p.2, v) := funext fun v ↦ by
        rw [hval]; rfl
      have hc := mfderiv_comp (f := fun v ↦ f (φ p.2, v)) (g := T) w T.mdifferentiableAt
        ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      rw [hcomp, hc, mfderiv_eq_fderiv, T.fderiv, ← hgd]
      exact hall u
    have hd : HasDerivAt (fun t : ℝ ↦ f (φ p.2, ψ (v₀ + t • u)))
        (fibreDeriv (fun a : _ × TopologicalSimplex l ↦ f (φ a.2, ψ a.1)) (v₀, p.2) u) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ v₀ + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
      have h2 := hg.hasFDerivAt (q := (v₀, p.2)) ⟨hv₀, trivial⟩
      exact (show v₀ = v₀ + (0 : ℝ) • u by simp) ▸ h2.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hincl : ∀ b : (Fin R → ℝ) × (Fin 1 → ℝ),
        inclLinear 1 R b = (inclPoint R (b, p.2)).1 := fun b ↦ by rw [inclPoint_eq]
    refine surjectsOntoTimesFrom_of_curve hd ?_ ?_ hu 0
    · rw [hincl, zero_smul, add_zero, hψ₀]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · exact ((congrArg Prod.fst ((hfι p.2 w _).1 rfl)).symm.trans (congrArg Prod.fst hwp))
      · rw [Fin.fin_one_eq_zero i]
        exact ((congrArg Prod.snd ((hfι p.2 w _).1 rfl)).symm.trans (congrArg Prod.snd hwp))
    · have hc : Continuous fun b : (Fin R → ℝ) × (Fin 1 → ℝ) ↦ (b.2, p.2) := by fun_prop
      have h0 : ((f (φ p.2, ψ (v₀ + (0 : ℝ) • u))).2, p.2) ∈ I.box := by
        rw [zero_smul, add_zero, hψ₀]
        have : (f (φ p.2, w)).2 = p.1.2 := funext fun i ↦ by
          rw [Fin.fin_one_eq_zero i]
          show (F (φ p.2) w).2 = _
          rw [← hval, hwt]
        rw [this]
        exact hpb
      filter_upwards [(hc.continuousAt.comp hd.continuousAt).eventually
        (I.isOpen_box.mem_nhds h0)] with t ht
      refine ⟨by rw [hincl]; exact ht, Or.inl (Or.inl ⟨ψ (v₀ + t • u), ?_⟩)⟩
      rw [hincl]
      exact (hfι p.2 _ _).1 rfl

omit h in
/-- Pulled back along an affine map of simplices, with a reindexed grid, the data stay such. -/
theorem reindex {a b : SimplexCategory} {k' : Fin 1 → ℕ} {I : IntervalGrid k b.len}
    {e₀ : TopologicalSimplex b.len → M.carrier → ℕ → ℝ}
    {e₁ : TopologicalSimplex b.len → N.carrier → ℕ → ℝ} {c₀ c₁ : TopologicalSimplex b.len → ℝ}
    {ι : TopologicalSimplex b.len → W.carrier → (ℕ → ℝ) × ℝ}
    (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) :
    IsElementData W (I.reindex g f) (e₀ ∘ TopologicalSimplex.map f)
      (e₁ ∘ TopologicalSimplex.map f) (c₀ ∘ TopologicalSimplex.map f)
      (c₁ ∘ TopologicalSimplex.map f) η (ι ∘ TopologicalSimplex.map f) where
  isSimplexFamily := by
    obtain ⟨q, F, φ, hF, hφ, hval⟩ := h.isSimplexFamily
    exact ⟨q, F, φ ∘ TopologicalSimplex.map f, hF,
      hφ.comp (TopologicalSimplex.map f).continuous, fun s ↦ hval _⟩
  continuous_start := h.continuous_start.comp (TopologicalSimplex.map f).continuous
  continuous_stop := h.continuous_stop.comp (TopologicalSimplex.map f).continuous
  isProductEnded _ := h.isProductEnded _
  submersive _ w j hj ha hb := h.submersive _ w (g 0 j) hj ha hb

end IsElementData

/-- The continued images of a family of product-ended embeddings, cut to a grid. -/
def elementFamily (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) :
    BordismFamilyOfDim (d + 1) 1 1 k l where
  intervals := I
  part _ := {p | timeParam p ∈ I.box ∧ (p.1.1, p.1.2 0) ∈
    extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2)}
  isBordismFamily _ := h.isBordismFamilyOfDim
  disjoint i j hij := absurd (Subsingleton.elim i j) hij

/-- The grid of the family of element data is the given grid. -/
@[simp]
theorem elementFamily_intervals (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) :
    (elementFamily h).intervals = I := rfl

/-- The part of the family of element data is the extended image over the grid. -/
@[simp]
theorem elementFamily_part (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) (β : Fin 1) :
    (elementFamily h).part β = {p | timeParam p ∈ I.box ∧ (p.1.1, p.1.2 0) ∈
      extendedImage W (e₀ p.2) (e₁ p.2) (c₀ p.2) (c₁ p.2) (ι p.2)} := rfl

/-- Reindexing an element reindexes the grid and pulls the family back. -/
theorem elementFamily_reindex {a b : SimplexCategory} {k' : Fin 1 → ℕ} {I : IntervalGrid k b.len}
    {e₀ : TopologicalSimplex b.len → M.carrier → ℕ → ℝ}
    {e₁ : TopologicalSimplex b.len → N.carrier → ℕ → ℝ} {c₀ c₁ : TopologicalSimplex b.len → ℝ}
    {ι : TopologicalSimplex b.len → W.carrier → (ℕ → ℝ) × ℝ}
    (h : IsElementData W I e₀ e₁ c₀ c₁ η ι) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (f : a ⟶ b) :
    (elementFamily h).reindex some g f = elementFamily (h.reindex g f) := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  exact ⟨fun ⟨hb, _, _, hp⟩ ↦ ⟨hb, hp.2⟩,
    fun hp ↦ ⟨hp.1, β, rfl, I.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩⟩

/-- An element whose grid lies before the end of the incoming product is a thickening of the
incoming end. -/
theorem elementFamily_eq_thickening_in (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, (I 0).hi (Fin.last (k 0)) s ≤ c₀ s + η) :
    elementFamily h = thickeningFamily I h.isEmbeddingFamily_in := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun hp ↦ ?_)
  exact (h.isProductEnded p.2).mem_extendedImage_in ((hp 0).2.trans_le (hI p.2))

/-- An element whose grid lies after the start of the outgoing product is a thickening of the
outgoing end. -/
theorem elementFamily_eq_thickening_out (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hI : ∀ s, c₁ s - η ≤ (I 0).lo 0 s) :
    elementFamily h = thickeningFamily I h.isEmbeddingFamily_out := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ and_congr_right fun hp ↦ ?_)
  exact (h.isProductEnded p.2).mem_extendedImage_out ((hI p.2).trans_lt (hp 0).1)

/-- When the two times are the third points, the element of an embedding is the embedded
bordism. -/
theorem isEmbeddedBordism_elementFamily {I : IntervalGrid k 0}
    {e₀ : TopologicalSimplex 0 → M.carrier → ℕ → ℝ} {e₁ : TopologicalSimplex 0 → N.carrier → ℕ → ℝ}
    {c₀ c₁ : TopologicalSimplex 0 → ℝ} {ι : TopologicalSimplex 0 → W.carrier → (ℕ → ℝ) × ℝ}
    (h : IsElementData W I e₀ e₁ c₀ c₁ η ι)
    (hemb : ∃ R : ℕ, (∀ w j, R ≤ j → (ι (stdSimplex.vertex 0) w).1 j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
        fun w ↦ ((fun j : Fin R ↦ (ι (stdSimplex.vertex 0) w).1 j), (ι (stdSimplex.vertex 0) w).2))
    (h₀ : c₀ (stdSimplex.vertex 0) = (2 * (I 0).lo 0 (stdSimplex.vertex 0) +
      (I 0).hi 0 (stdSimplex.vertex 0)) / 3)
    (h₁ : c₁ (stdSimplex.vertex 0) = ((I 0).lo (Fin.last (k 0)) (stdSimplex.vertex 0) +
      2 * (I 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0)) / 3) :
    IsEmbeddedBordism (elementFamily h) W (e₀ (stdSimplex.vertex 0))
      (e₁ (stdSimplex.vertex 0)) := by
  set s : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hpe := h.isProductEnded s
  refine ⟨ι s, hemb, ?_, fun x ↦ by rw [hpe.apply_in x, h₀]; rfl,
    fun y ↦ by rw [hpe.apply_out y, h₁]; rfl⟩
  have hl : (I 0).lo 0 s < c₀ s := by linarith [(I 0).lo_lt_hi 0 s]
  have hr : c₁ s < (I 0).hi (Fin.last (k 0)) s := by
    linarith [(I 0).lo_lt_hi (Fin.last (k 0)) s]
  have htime : ∀ w, (ι s w).2 ∈ Icc ((2 * (I 0).lo 0 s + (I 0).hi 0 s) / 3)
      (((I 0).lo (Fin.last (k 0)) s + 2 * (I 0).hi (Fin.last (k 0)) s) / 3) := fun w ↦ by
    rw [← h₀, ← h₁]; exact hpe.time_mem w
  ext q
  simp only [elementFamily_intervals]
  refine ⟨?_, fun ⟨hq, p, ⟨_, hp⟩, hp1, hp2⟩ ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    refine ⟨htime w, (((ι s w).1, fun _ ↦ (ι s w).2), s), ⟨fun i ↦ ?_, ?_⟩, rfl, rfl⟩
    · rw [Fin.fin_one_eq_zero i]
      exact ⟨hl.trans_le (hpe.time_mem w).1, ((hpe.time_mem w).2).trans_lt hr⟩
    · exact Or.inl (Or.inl ⟨w, rfl⟩)
  · obtain ⟨hq0, hq1⟩ : c₀ s ≤ q.2 ∧ q.2 ≤ c₁ s := by rw [h₀, h₁]; exact hq
    have hs : p.2 = s := Subtype.ext (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      exact (Fin.sum_univ_one _).symm.trans (p.2.2.2.trans (s.2.2.symm.trans (Fin.sum_univ_one _))))
    rw [hs, hp1, hp2] at hp
    rcases hp with (hw | ⟨⟨x, hx⟩, hq'⟩) | ⟨⟨y, hy⟩, hq'⟩
    · exact hw
    · exact ⟨W.inCollar (x, 0), (hpe.apply_in x).trans (Prod.ext hx (le_antisymm hq0 hq'))⟩
    · exact ⟨W.outCollar (y, 0), (hpe.apply_out y).trans (Prod.ext hy (le_antisymm hq' hq1))⟩

end Canon.Bordism
