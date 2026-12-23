import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.PairPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightExistence

/-!
# Labelled pairs of embedded bordisms exist

A straight embedding of a disjoint union of bordisms restricts to straight embeddings of the
summands, and so gives a pair at `⟨2⟩` of embedded bordisms with prescribed embeddings of the
disjoint unions of their ends.

## Main results

* `Canon.Bordism.IsStraight.comp_inl`, `Canon.Bordism.IsStraight.comp_inr`.
* `Canon.Bordism.exists_isEmbeddedBordism_pair`: pairs of embedded bordisms.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord halfLineMk)

variable {d : ℕ} {M M' N N' : ClosedManifold d}

variable {W : UnorientedBordism M N} {W' : UnorientedBordism M' N'}
  {e₀ : (M.disjointUnion M').carrier → ℕ → ℝ} {e₁ : (N.disjointUnion N').carrier → ℕ → ℝ}
  {c₀ c₁ η : ℝ} {ι : (W.sum W').carrier → (ℕ → ℝ) × ℝ}

/-- A straight embedding of a disjoint union is straight on the first summand. -/
theorem IsStraight.comp_inl (h : IsStraight (W.sum W') e₀ e₁ c₀ c₁ η ι) :
    IsStraight W (e₀ ∘ Sum.inl) (e₁ ∘ Sum.inl) c₀ c₁ η (ι ∘ Sum.inl) where
  exists_immersed := by
    obtain ⟨R, hR⟩ := h.exists_immersed
    refine ⟨R, fun w ↦ hR.eq_zero _, hR.contMDiff.comp ContMDiff.inl, fun w ↦ ?_⟩
    have hc := mfderiv_comp_inl ((hR.contMDiff (Sum.inl w)).mdifferentiableAt (by simp))
    exact (congrArg (fun L ↦ Injective L) (congrArg DFunLike.coe hc)).mpr (hR.injective_mfderiv _)
  injective := h.injective.comp Sum.inl_injective
  pos := h.pos
  separated := h.separated
  apply_in x := h.apply_in (Sum.inl x)
  apply_out y := h.apply_out (Sum.inl y)
  time_mem w := h.time_mem _
  straight_in p hp := h.straight_in (Sum.inl p.1, p.2) hp
  straight_out p hp := h.straight_out (Sum.inl p.1, p.2) hp
  product_in x t ht := by
    obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 ht.1)⟩
    refine ⟨W.inCollar (x, r), (h.straight_in (Sum.inl x, r) (by rw [hr]; linarith [ht.2])).trans
      (Prod.ext rfl ?_)⟩
    show c₀ + halfLineCoord r = t
    rw [hr]; ring
  product_out y t ht := by
    obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 ht.2)⟩
    refine ⟨W.outCollar (y, r), (h.straight_out (Sum.inl y, r) (by rw [hr]; linarith [ht.1])).trans
      (Prod.ext rfl ?_)⟩
    show c₁ - halfLineCoord r = t
    rw [hr]; ring
  slice_in w hw := by
    obtain ⟨x | x, hx⟩ := h.slice_in (Sum.inl w) hw
    · exact ⟨x, hx⟩
    · obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 (h.time_mem (Sum.inl w)).1)⟩
      have ht : (ι (Sum.inl w)).2 < c₀ + η := hw
      refine absurd (h.injective ((h.straight_in (Sum.inr x, r)
        (show halfLineCoord r < η by rw [hr]; linarith)).trans
          (Prod.ext hx ?_))) Sum.inr_ne_inl
      show c₀ + halfLineCoord r = _
      rw [hr]; ring
  slice_out w hw := by
    obtain ⟨y | y, hy⟩ := h.slice_out (Sum.inl w) hw
    · exact ⟨y, hy⟩
    · obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 (h.time_mem (Sum.inl w)).2)⟩
      have ht : c₁ - η < (ι (Sum.inl w)).2 := hw
      refine absurd (h.injective ((h.straight_out (Sum.inr y, r)
        (show halfLineCoord r < η by rw [hr]; linarith)).trans
          (Prod.ext hy ?_))) Sum.inr_ne_inl
      show c₁ - halfLineCoord r = _
      rw [hr]; ring

/-- A straight embedding of a disjoint union is straight on the second summand. -/
theorem IsStraight.comp_inr (h : IsStraight (W.sum W') e₀ e₁ c₀ c₁ η ι) :
    IsStraight W' (e₀ ∘ Sum.inr) (e₁ ∘ Sum.inr) c₀ c₁ η (ι ∘ Sum.inr) where
  exists_immersed := by
    obtain ⟨R, hR⟩ := h.exists_immersed
    refine ⟨R, fun w ↦ hR.eq_zero _, hR.contMDiff.comp ContMDiff.inr, fun w ↦ ?_⟩
    have hc := mfderiv_comp_inr ((hR.contMDiff (Sum.inr w)).mdifferentiableAt (by simp))
    exact (congrArg (fun L ↦ Injective L) (congrArg DFunLike.coe hc)).mpr (hR.injective_mfderiv _)
  injective := h.injective.comp Sum.inr_injective
  pos := h.pos
  separated := h.separated
  apply_in x := h.apply_in (Sum.inr x)
  apply_out y := h.apply_out (Sum.inr y)
  time_mem w := h.time_mem _
  straight_in p hp := h.straight_in (Sum.inr p.1, p.2) hp
  straight_out p hp := h.straight_out (Sum.inr p.1, p.2) hp
  product_in x t ht := by
    obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 ht.1)⟩
    refine ⟨W'.inCollar (x, r), (h.straight_in (Sum.inr x, r) (by rw [hr]; linarith [ht.2])).trans
      (Prod.ext rfl ?_)⟩
    show c₀ + halfLineCoord r = t
    rw [hr]; ring
  product_out y t ht := by
    obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 ht.2)⟩
    refine ⟨W'.outCollar (y, r), (h.straight_out (Sum.inr y, r) (by rw [hr]; linarith [ht.1])).trans
      (Prod.ext rfl ?_)⟩
    show c₁ - halfLineCoord r = t
    rw [hr]; ring
  slice_in w hw := by
    obtain ⟨x | x, hx⟩ := h.slice_in (Sum.inr w) hw
    · obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 (h.time_mem (Sum.inr w)).1)⟩
      have ht : (ι (Sum.inr w)).2 < c₀ + η := hw
      refine absurd (h.injective ((h.straight_in (Sum.inl x, r)
        (show halfLineCoord r < η by rw [hr]; linarith)).trans
          (Prod.ext hx ?_))) Sum.inl_ne_inr
      show c₀ + halfLineCoord r = _
      rw [hr]; ring
    · exact ⟨x, hx⟩
  slice_out w hw := by
    obtain ⟨y | y, hy⟩ := h.slice_out (Sum.inr w) hw
    · obtain ⟨r, hr⟩ : ∃ r, halfLineCoord r = _ :=
        ⟨halfLineMk _, max_eq_left (sub_nonneg.2 (h.time_mem (Sum.inr w)).2)⟩
      have ht : c₁ - η < (ι (Sum.inr w)).2 := hw
      refine absurd (h.injective ((h.straight_out (Sum.inl y, r)
        (show halfLineCoord r < η by rw [hr]; linarith)).trans
          (Prod.ext hy ?_))) Sum.inl_ne_inr
      show c₁ - halfLineCoord r = _
      rw [hr]; ring
    · exact ⟨y, hy⟩

/-- Two bordisms are labelled apart in one element at `⟨2⟩`, over prescribed embeddings of the
disjoint unions of their ends: its parts and its fold are embedded bordisms between thickenings. -/
theorem exists_isEmbeddedBordism_pair (W : UnorientedBordism M N) (W' : UnorientedBordism M' N')
    (he₀ : ∃ R : ℕ, (∀ x j, R ≤ j → e₀ x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ e₀ x j)
    (he₁ : ∃ R : ℕ, (∀ x j, R ≤ j → e₁ x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ e₁ x j) :
    let P := (PBordOfDim (d + 1) 1).segalSpaces
    ∃ σ : ((P.obj (SegalGamma.mk 2)) _⦋1⦌) _⦋0⦌,
      let part := fun f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1 ↦
        ((P.map f).app (op ⦋1⦌)).app (op ⦋0⦌) σ
      let vertex := fun (i : Fin 2) (f : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) ↦
        ((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ i).app (op ⦋0⦌) (part f)
      (IsEmbeddedBordism (part (SegalGamma.proj 2 0)) W (e₀ ∘ Sum.inl) (e₁ ∘ Sum.inl) ∧
        IsThickening (vertex 0 (SegalGamma.proj 2 0)) M (e₀ ∘ Sum.inl) ∧
        IsThickening (vertex 1 (SegalGamma.proj 2 0)) N (e₁ ∘ Sum.inl)) ∧
      (IsEmbeddedBordism (part (SegalGamma.proj 2 1)) W' (e₀ ∘ Sum.inr) (e₁ ∘ Sum.inr) ∧
        IsThickening (vertex 0 (SegalGamma.proj 2 1)) M' (e₀ ∘ Sum.inr) ∧
        IsThickening (vertex 1 (SegalGamma.proj 2 1)) N' (e₁ ∘ Sum.inr)) ∧
      IsEmbeddedBordism (part (SegalGamma.sumMap 2)) (W.sum W') e₀ e₁ ∧
        IsThickening (vertex 0 (SegalGamma.sumMap 2)) (M.disjointUnion M') e₀ ∧
        IsThickening (vertex 1 (SegalGamma.sumMap 2)) (N.disjointUnion N') e₁ := by
  intro P
  obtain ⟨η, ι, h⟩ := exists_isStraight (W.sum W') he₀ he₁ (show (0 : ℝ) < 1 from one_pos)
  have hη := h.pos
  have hη' := h.separated
  let I : IntervalGrid (stepIndex ⦋1⦌) 0 := fun i ↦
    { lo := fun j _ ↦ if j = 0 then -(η / 4) else 1 - η / 2
      hi := fun j _ ↦ if j = 0 then η / 2 else 1 + η / 4
      continuous_lo := fun _ ↦ continuous_const
      continuous_hi := fun _ ↦ continuous_const
      lo_lt_hi := fun j _ ↦ by split_ifs <;> linarith
      monotone_lo := fun _ j j' hjj ↦ by
        dsimp only
        split_ifs with h₁ h₂ h₂ <;>
          first | linarith | exact absurd (le_antisymm (h₂ ▸ hjj) (Fin.zero_le j)) h₁
      monotone_hi := fun _ j j' hjj ↦ by
        dsimp only
        split_ifs with h₁ h₂ h₂ <;>
          first | linarith | exact absurd (le_antisymm (h₂ ▸ hjj) (Fin.zero_le j)) h₁ }
  have h0lo : ∀ s, (I 0).lo 0 s = -(η / 4) := fun s ↦
    show (if (0 : Fin 2) = 0 then -(η / 4) else 1 - η / 2) = _ from if_pos rfl
  have h0hi : ∀ s, (I 0).hi 0 s = η / 2 := fun s ↦
    show (if (0 : Fin 2) = 0 then η / 2 else 1 + η / 4) = _ from if_pos rfl
  have h1lo : ∀ s, (I 0).lo 1 s = 1 - η / 2 := fun s ↦
    show (if (1 : Fin 2) = 0 then -(η / 4) else 1 - η / 2) = _ from if_neg (by decide)
  have h1hi : ∀ s, (I 0).hi 1 s = 1 + η / 4 := fun s ↦
    show (if (1 : Fin 2) = 0 then η / 2 else 1 + η / 4) = _ from if_neg (by decide)
  have hI : ∀ s (j : Fin (stepIndex ⦋1⦌ 0 + 1)),
      (I 0).hi j s < 0 + η ∨ 1 - η < (I 0).lo j s := fun s j ↦
    (Fin.forall_fin_two (p := fun j : Fin 2 ↦ (I 0).hi j s < 0 + η ∨ 1 - η < (I 0).lo j s)).2
      ⟨Or.inl ((h0hi s).le.trans_lt (by linarith)),
        Or.inr (lt_of_lt_of_le (by linarith) (h1lo s).ge)⟩ j
  have mk : ∀ {X Y : ClosedManifold d} {V : UnorientedBordism X Y} {a : X.carrier → ℕ → ℝ}
      {b : Y.carrier → ℕ → ℝ} {f : V.carrier → (ℕ → ℝ) × ℝ} (hV : IsStraight V a b 0 1 η f),
      ∃ hD : IsElementData V I (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 0) (fun _ ↦ 1) η fun _ ↦ f,
        IsEmbeddedBordism (elementFamily hD) V a b ∧
        IsThickening (d := d) (((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 0).app (op ⦋0⦌)
          (elementFamily hD)) X a ∧
        IsThickening (d := d) (((P.obj (SegalGamma.mk 1)).vertexMap ⦋1⦌ 1).app (op ⦋0⦌)
          (elementFamily hD)) Y b := fun hV ↦
    let hD := IsElementData.of_intervals
      (isSimplexFamily_const hV.exists_immersed.choose_spec) continuous_const continuous_const
      (fun _ ↦ hV.toIsProductEnded) hI
    ⟨hD, isEmbeddedBordism_elementFamily hD hV.exists_isSmoothEmbedding
        (by show (0 : ℝ) = _; rw [h0lo, h0hi]; ring)
        (by show (1 : ℝ) = ((I 0).lo 1 _ + 2 * (I 0).hi 1 _) / 3; rw [h1lo, h1hi]; ring),
      isThickening_vertexMap_zero hD fun s ↦ by rw [h0hi]; linarith,
      isThickening_vertexMap_one hD fun s ↦ by rw [h1lo]; linarith⟩
  obtain ⟨hD₀, hW⟩ := mk h.comp_inl
  obtain ⟨hD₁, hW'⟩ := mk h.comp_inr
  obtain ⟨hD, hsum⟩ := mk h
  have hd : ∀ _ : TopologicalSimplex (SimplexCategory.mk 0).len,
      Disjoint (range (ι ∘ Sum.inl)) (range (ι ∘ Sum.inr)) := fun _ ↦
    disjoint_left.2 fun _ ⟨_, hx⟩ ⟨_, hy⟩ ↦ Sum.inl_ne_inr (h.injective (hx.trans hy.symm))
  refine ⟨elementPair (a := ⦋0⦌) hD₀ hD₁ hd, ?_⟩
  intro part vertex
  have p₀ : part (SegalGamma.proj 2 0) = elementFamily hD₀ := by
    show BordismFamilyOfDim.reindex (a := ⦋0⦌) (b := ⦋0⦌) (elementPair (a := ⦋0⦌) hD₀ hD₁ hd)
      _ (fun _ ↦ OrderHom.id) (𝟙 ⦋0⦌) = _
    unfold elementPair
    exact BordismFamilyOfDim.pair_proj_zero
  have p₁ : part (SegalGamma.proj 2 1) = elementFamily hD₁ := by
    show BordismFamilyOfDim.reindex (a := ⦋0⦌) (b := ⦋0⦌) (elementPair (a := ⦋0⦌) hD₀ hD₁ hd)
      _ (fun _ ↦ OrderHom.id) (𝟙 ⦋0⦌) = _
    unfold elementPair
    exact BordismFamilyOfDim.pair_proj_one
  have p : part (SegalGamma.sumMap 2) = elementFamily hD :=
    (elementPair_fold hD₀ hD₁ hd).trans
      (elementFamily_congr _ hD rfl (funext fun _ ↦ Sum.elim_comp_inl_inr e₀)
        (funext fun _ ↦ Sum.elim_comp_inl_inr e₁) rfl rfl
        (funext fun _ ↦ Sum.elim_comp_inl_inr ι))
  simp only [vertex]
  rw [p₀, p₁, p]
  exact ⟨hW, hW', hsum⟩

end Canon.Bordism
