import Canon.LinearAlgebra.RootSystem.ElementaryConjugation
import Canon.LinearAlgebra.RootSystem.ElementaryConjugation.Sanity

noncomputable section

open Set RootPairing

namespace NT.Witnesses.LinearAlgebra.RootSystem.ElementaryConjugation

/-- The multiplication pairing `ℝ × ℝ → ℝ` is perfect. -/
instance mulPerfPair : (LinearMap.mul ℝ ℝ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp⟩⟩

/-- Roots `±1` of `A₁`. -/
def rootA1 : Fin 2 ↪ ℝ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- Coroots `±2` of `A₁`. -/
def corootA1 : Fin 2 ↪ ℝ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] lemma rootA1_apply (i : Fin 2) : rootA1 i = ![1, -1] i := rfl
@[simp] lemma corootA1_apply (i : Fin 2) : corootA1 i = ![2, -2] i := rfl

/-- The root pairing of `A₁` on `𝔞 = 𝔞* = ℝ`. -/
def pairingA1 : RootPairing (Fin 2) ℝ ℝ ℝ where
  toLinearMap := LinearMap.mul ℝ ℝ
  root := rootA1
  coroot := corootA1
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

lemma pairingA1_toLinearMap_root (i : Fin 2) (x : ℝ) :
    pairingA1.toLinearMap (pairingA1.root i) x = ![1, -1] i * x := rfl

/-- The base `Δ = {α}` of `A₁` (`α = 1`). -/
def baseA1 : pairingA1.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pairingA1]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp [pairingA1]⟩)

/-- The opposite base `{-α}` of `A₁`: its fundamental chamber is `s_α C = {x < 0}`. -/
def baseA1' : pairingA1.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp [pairingA1]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp [pairingA1]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp [pairingA1]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp⟩)

/-- The simple reflection `s_α`. -/
def sA1 : pairingA1.weylGroup := weylGroup.ofIdx pairingA1 0

lemma weylGroupToPerm_sA1 (i : Fin 2) : pairingA1.weylGroupToPerm sA1 i = Equiv.swap 0 1 i :=
  rfl

/-- `x ∈ w C_∅` iff `α(w⁻¹ x) > 0`, for `Θ = Ω = ∅` in `A₁`. -/
lemma mem_translateChamber_iff (w : pairingA1.weylGroup)
    (x : pairingA1.rootVanishingSubspace ∅) :
    x ∈ baseA1.translateChamber ∅ ∅ w ↔
      0 < ![1, -1] (pairingA1.weylGroupToPerm w 0) * (x : ℝ) := by
  show (_ ∈ pairingA1.rootVanishingSubspace ∅ ∧ ∀ i ∈ baseA1.support, i ∉ (∅ : Set (Fin 2)) →
    0 < pairingA1.toLinearMap (pairingA1.root i) (Equiv.coweightEquiv _ _ w.1 x)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h0 := h 0 (Finset.mem_singleton_self 0) (notMem_empty 0)
    rwa [Base.toLinearMap_root_coweightEquiv, pairingA1_toLinearMap_root] at h0
  · intro h
    refine ⟨by simp [rootVanishingSubspace], fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, Base.toLinearMap_root_coweightEquiv,
      pairingA1_toLinearMap_root]
    exact h

/-- `𝔞_∅ = 𝔞`, as a subtype. -/
abbrev aA1 : Type := pairingA1.rootVanishingSubspace (∅ : Set (Fin 2))

/-- The point of `𝔞_∅` with coordinate `t`. -/
def ptA1 (t : ℝ) : aA1 := ⟨t, by simp [rootVanishingSubspace]⟩

/-- `C_Θ` of the opposite base is `{x < 0}`. -/
lemma mem_fundamentalChamber'_iff (x : aA1) :
    (x : ℝ) ∈ baseA1'.fundamentalChamber ∅ ↔ (x : ℝ) < 0 := by
  show (_ ∈ pairingA1.rootVanishingSubspace ∅ ∧ ∀ i ∈ baseA1'.support, i ∉ (∅ : Set (Fin 2)) →
    0 < pairingA1.toLinearMap (pairingA1.root i) (x : ℝ)) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h1 := h 1 (Finset.mem_singleton_self 1) (notMem_empty 1)
    rw [pairingA1_toLinearMap_root] at h1
    simp at h1
    linarith
  · intro h
    refine ⟨x.2, fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, pairingA1_toLinearMap_root]
    simp
    linarith

/-- The labels `w₀ = 1`, `w₁ = s_α`. -/
def eltA1 : Fin 2 → pairingA1.weylGroup := ![1, sA1]

/-- The chamber `C₀ = C_∅ = {x > 0}`. -/
lemma translateChamber_eltA1_zero :
    baseA1.translateChamber ∅ ∅ (eltA1 0) = {x : aA1 | 0 < (x : ℝ)} := by
  ext x
  rw [mem_translateChamber_iff]
  simp [eltA1]

/-- The chamber `C₁ = s_α C = {x < 0}`. -/
lemma translateChamber_eltA1_one :
    baseA1.translateChamber ∅ ∅ (eltA1 1) = {x : aA1 | (x : ℝ) < 0} := by
  ext x
  rw [mem_translateChamber_iff]
  simp only [eltA1, Matrix.cons_val_one, Matrix.cons_val_zero, weylGroupToPerm_sA1,
    Equiv.swap_apply_left, mem_ofPred_eq]
  simp

lemma isChamber_eltA1 (k : Fin 2) :
    (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 k)) := by
  fin_cases k
  · have he : baseA1.translateChamber ∅ ∅ (eltA1 0) =
        Subtype.val ⁻¹' baseA1.fundamentalChamber ∅ := by
      ext x
      rfl
    show (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 0))
    rw [he]
    refine baseA1.isChamber_fundamentalChamber ⟨1, ?_⟩
    refine ⟨by simp [rootVanishingSubspace], fun i hi _ => ?_⟩
    rw [Finset.mem_singleton.mp hi, pairingA1_toLinearMap_root]
    simp
  · have he : baseA1.translateChamber ∅ ∅ (eltA1 1) =
        Subtype.val ⁻¹' baseA1'.fundamentalChamber ∅ := by
      rw [translateChamber_eltA1_one]
      ext x
      exact (mem_fundamentalChamber'_iff x).symm
    show (pairingA1.rootArrangement ∅).IsChamber (baseA1.translateChamber ∅ ∅ (eltA1 1))
    rw [he]
    refine baseA1'.isChamber_fundamentalChamber ⟨(ptA1 (-1) : ℝ), ?_⟩
    rw [mem_fundamentalChamber'_iff]
    show (-1 : ℝ) < 0
    norm_num

/-- `α` restricted to `𝔞_∅`. -/
lemma domRestrict_apply (x : aA1) :
    (pairingA1.toLinearMap (pairingA1.root 0)).domRestrict
      (pairingA1.rootVanishingSubspace ∅) x = (x : ℝ) := by
  rw [LinearMap.domRestrict_apply, pairingA1_toLinearMap_root]
  simp

/-- `C_∅` and `s_α C` are adjacent across the wall `ker α = 0`. -/
lemma adjacent_eltA1 : (pairingA1.rootArrangement ∅).Adjacent
    (baseA1.translateChamber ∅ ∅ (eltA1 0)) (baseA1.translateChamber ∅ ∅ (eltA1 1)) := by
  rw [translateChamber_eltA1_zero, translateChamber_eltA1_one]
  set f := (pairingA1.toLinearMap (pairingA1.root 0)).domRestrict
    (pairingA1.rootVanishingSubspace ∅) with hf
  have hf0 : f ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (ptA1 1)
    rw [hf, domRestrict_apply] at this
    simp [ptA1] at this
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [hf, domRestrict_apply] at hx
    exact Subtype.ext hx
  refine ⟨fun h => ?_, _, ⟨0, fun h0 => ?_, hf0, rfl⟩, ?_⟩
  · have : ptA1 1 ∈ {x : aA1 | (x : ℝ) < 0} := by
      rw [← h]
      show (0 : ℝ) < 1
      norm_num
    simp [ptA1] at this
    linarith
  · have h0' : pairingA1.root 0 ∈ Submodule.span ℝ (pairingA1.root '' ∅) := h0
    rw [image_empty, Submodule.span_empty, Submodule.mem_bot] at h0'
    simp [pairingA1] at h0'
  · rw [hker, Submodule.span_eq_bot]
    rintro x ⟨h1, h2⟩
    have c1 : closure {x : aA1 | 0 < (x : ℝ)} ⊆ {x : aA1 | 0 ≤ (x : ℝ)} :=
      closure_minimal (fun _ hy => by simp only [mem_ofPred_eq] at hy ⊢; exact hy.le)
        (isClosed_le continuous_const continuous_subtype_val)
    have c2 : closure {x : aA1 | (x : ℝ) < 0} ⊆ {x : aA1 | (x : ℝ) ≤ 0} :=
      closure_minimal (fun _ hy => by simp only [mem_ofPred_eq] at hy ⊢; exact hy.le)
        (isClosed_le continuous_subtype_val continuous_const)
    exact Subtype.ext (le_antisymm (c2 h2) (c1 h1))

/-- The gallery `C_∅, s_α C` of `𝔞_∅ = 𝔞` in type `A₁`, of length one. -/
def galleryA1 : (pairingA1.rootArrangement ∅).Gallery where
  length := 1
  chamber k := baseA1.translateChamber ∅ ∅ (eltA1 k)
  isChamber := isChamber_eltA1
  adjacent k := by
    fin_cases k
    exact adjacent_eltA1

/-- The labelled gallery `C_∅ = C₀, C₁ = s_α C` of `𝔞_∅ = 𝔞` in type `A₁` (`Θ = ∅`), with
labels `(Ω₀, w₀) = (∅, 1)`, `(Ω₁, w₁) = (∅, s_α)`; its word is `x₁ = s_α`, the elementary
conjugation of `∅ ⊂ Δ`.
See more: Casselman, notes on admissible representations, §1.2, unnumbered (p. 9). -/
def labelledGalleryA1 : baseA1.LabelledGallery (∅ : Set (Fin 2)) where
  gallery := galleryA1
  label _ := ∅
  elt := eltA1
  label_subset _ := empty_subset _
  image_label _ := image_empty _
  chamber_eq _ := rfl
  label_zero := rfl
  elt_zero := rfl

/-- Non-degeneracy: the gallery has length one and its word is `[s_α]`, with `s_α ≠ 1`. -/
theorem labelledGalleryA1_word : labelledGalleryA1.word = [sA1] ∧ sA1 ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · simp [Base.LabelledGallery.word, labelledGalleryA1, galleryA1, eltA1]
  · have := congrArg (fun w => pairingA1.weylGroupToPerm w 0) h
    simp only [weylGroupToPerm_sA1, map_one, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_left] at this
    exact absurd this (by decide)

end NT.Witnesses.LinearAlgebra.RootSystem.ElementaryConjugation
