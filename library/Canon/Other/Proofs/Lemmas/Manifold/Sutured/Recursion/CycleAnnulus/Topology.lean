import Canon.Other.Proofs.Lemmas.Manifold.DiscAboveLevel
import Canon.Other.Proofs.Lemmas.Manifold.HalfLevelCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.FilledSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Blend

/-!
# The sheet of a blend about the filled sutures

Beyond radius two the sheet of a blend retracts onto the first sheet beyond radius four; within
radius two it is a band over arcs of the filled sutures. So its Euler characteristic is that of
these parts less that of the seam at radius two.

## Main results

* `Canon.Sutured.Piece.IsCycleBlend.exists_retraction`
* `Canon.Sutured.Piece.IsCycleBlend.hasEulerChar_sheet`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₁ φ : N → ℂ} {π : N → N} {L ρ : N → ℝ} {X : Set N} {O : N → Set N}

/-- The sheet of a blend is the level of the imaginary part where the real part is positive. -/
theorem IsCycleBlend.sheet_eq (hB : P.IsCycleBlend φ₁ φ π L ρ X O) :
    P.sheet φ = {x | x ∈ {y | 0 < (φ y).re} ∧ 0 ≤ P.height x ∧ (φ x).im = 0} := by
  ext x
  exact ⟨fun hx => ⟨by simp [hx.2], hx.1, by simp [hx.2]⟩,
    fun hx => ⟨hx.2.1, hB.isSheet.eq_one_of_im_eq_zero hx.2.1 hx.2.2 hx.1.le⟩⟩

/-- Beyond radius four the sheets are the same. -/
theorem IsCycleBlend.sheet_inter_outer (hB : P.IsCycleBlend φ₁ φ π L ρ X O) :
    P.sheet φ ∩ {x | 4 ≤ ρ x} = P.sheet φ₁ ∩ {x | 4 ≤ ρ x} := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1, (hB.outer x h.1.1 h.2).1 h.1.2⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, (hB.outer x h.1.1 h.2).2 h.1.2⟩, h.2⟩⟩

/-- Within radius two the sheet lies over the part of the filled sutures at which the angle is at
least one half. -/
theorem IsCycleBlend.sheet_inter_inner (hB : P.IsCycleBlend φ₁ φ π L ρ X O) :
    P.sheet φ ∩ {x | ρ x ≤ 2} =
      {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ {p ∈ P.filled | 1 / 2 ≤ L p}} := by
  ext x
  exact ⟨fun h => ⟨h.1, h.2, (hB.inner x h.1 h.2).1, (hB.inner x h.1 h.2).2.1⟩,
    fun h => ⟨h.1, h.2.1⟩⟩

/-- The seam lies over the crossings. -/
theorem IsCycleBlend.sheet_inter_seam (hB : P.IsCycleBlend φ₁ φ π L ρ X O)
    (hX : X = {p ∈ P.filled | L p = 1 / 2}) :
    P.sheet φ ∩ {x | ρ x = 2} = {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ X} := by
  subst hX
  ext x
  refine ⟨fun h => ?_, fun h => ⟨h.1, (hB.inner x h.1 h.2.1).2.2.2 h.2.2.2⟩⟩
  obtain ⟨hf, -, he⟩ := hB.inner x h.1 (le_of_eq h.2)
  exact ⟨h.1, le_of_eq h.2, hf, he.1 h.2⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The sheet beyond radius two moves, keeping to radii at most four where it starts so, onto its
part beyond radius four. -/
theorem IsCycleBlend.exists_retraction (hB : P.IsCycleBlend φ₁ φ π L ρ X O) :
    ∃ Γ : ℝ × N → N, Continuous Γ ∧ (∀ x, Γ (0, x) = x) ∧ (∀ x, 4 ≤ ρ x → ∀ t, Γ (t, x) = x) ∧
      (∀ x ∈ P.sheet φ, 2 ≤ ρ x → ∀ t ∈ Icc (0 : ℝ) 1,
        Γ (t, x) ∈ P.sheet φ ∧ 2 ≤ ρ (Γ (t, x)) ∧ ρ (Γ (t, x)) ≤ max 4 (ρ x)) ∧
      ∀ x ∈ P.sheet φ, 2 ≤ ρ x → 4 ≤ ρ (Γ (1, x)) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hB.isSheet.contMDiff
  obtain ⟨Γ, hΓ, h0, hfix, hin, h1, -⟩ := exists_halfLevelRetraction (a := 2) (b := 4)
    hB.contMDiff him hh hB.isSheet.isCompact_sheet.isClosed
    (isOpen_lt continuous_const (Complex.continuous_re.comp hB.isSheet.contMDiff.continuous))
    (fun x hx => show 0 < (φ x).re by simp [show φ x = 1 from hx.1.2])
    (fun y hy _ _ => by
      rw [hB.sheet_eq]
      exact ⟨And.right, fun h => ⟨hy, h⟩⟩)
    (hB.isSheet.isCompact_sheet.inter_right (isClosed_Icc.preimage hB.contMDiff.continuous))
    (fun x hx => (hB.transverse x hx.1 hx.2).1) fun x hx => (hB.transverse x hx.1 hx.2).2
  exact ⟨Γ, hΓ, h0, hfix, fun x hx h2 t ht =>
    ⟨(hin x hx h2 t ht).1, h2.trans (hin x hx h2 t ht).2.1, (hin x hx h2 t ht).2.2⟩, h1⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The Euler characteristic of finitely many disjoint contractible compact sets is their number. -/
private theorem hasEulerChar_iUnion {ι : Type*} [Fintype ι] {A : ι → Set N}
    (hA : ∀ i, IsCompact (A i)) (hd : Pairwise (Disjoint on A))
    (h : ∀ i, ContractibleSpace (A i)) : HasEulerChar ↥(⋃ i, A i) (Fintype.card ι) := by
  have key := HasEulerChar.biUnion_of_isCompact (Finset.univ : Finset ι) (A := A)
    (χ := fun _ => 1) (fun i _ => hA i) (hd.set_pairwise _)
    fun i _ => have := h i; hasEulerChar_of_contractible
  rw [show (⋃ i, A i) = ⋃ i ∈ Finset.univ, A i by simp]
  simpa [-mem_univ] using key

/-- If beyond radius four the first sheet is a union of disjoint contractible sets and the angle is
at least one half on disjoint contractible sets, the Euler characteristic of the sheet is their
number less that of the crossings. -/
theorem IsCycleBlend.hasEulerChar_sheet (hB : P.IsCycleBlend φ₁ φ π L ρ X O)
    (hX : X = {p ∈ P.filled | L p = 1 / 2}) (hXf : X.Finite) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : ι → Set N} (hC : ∀ i, IsCompact (C i)) (hCd : Pairwise (Disjoint on C))
    (hCc : ∀ i, ContractibleSpace (C i))
    (hCU : ⋃ i, C i = P.sheet φ₁ ∩ {x | 4 ≤ ρ x})
    {A : κ → Set N} (hA : ∀ i, IsCompact (A i)) (hAd : Pairwise (Disjoint on A))
    (hAc : ∀ i, ContractibleSpace (A i)) (hAU : ⋃ i, A i = {p ∈ P.filled | 1 / 2 ≤ L p}) :
    HasEulerChar (P.sheet φ) ((Fintype.card ι : ℤ) + Fintype.card κ - X.ncard) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hB.isSheet.contMDiff
  have hρc := hB.contMDiff.continuous
  -- a band over a contractible set is contractible
  have hband : ∀ B ⊆ {p ∈ P.filled | 1 / 2 ≤ L p}, IsClosed B → ContractibleSpace ↥B →
      IsCompact {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ B} ∧
        ContractibleSpace ↥{x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ B} := fun B hB' hBc _ => by
    obtain ⟨e⟩ := hB.slice B hB' hBc
    have : ContractibleSpace ↥(Icc (-1 : ℝ) 1) :=
      (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
    exact ⟨hB.isSheet.isCompact_sheet.inter_right ((isClosed_le hρc continuous_const).inter
      (hBc.preimage hB.continuous)), e.contractibleSpace⟩
  have hinner : HasEulerChar ↥(P.sheet φ ∩ {x | ρ x ≤ 2}) (Fintype.card κ) := by
    have h := fun i => hband (A i) (hAU ▸ subset_iUnion A i) (hA i).isClosed (hAc i)
    rw [hB.sheet_inter_inner, ← hAU, show {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ ⋃ i, A i} =
      ⋃ i, {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ A i} by ext x; simp]
    exact hasEulerChar_iUnion (fun i => (h i).1)
      (fun i j hij => ((hAd hij).preimage π).mono (fun _ hx => hx.2.2) fun _ hx => hx.2.2)
      fun i => (h i).2
  have hseam : HasEulerChar ↥(P.sheet φ ∩ {x | ρ x = 2}) X.ncard := by
    have := hXf.fintype
    have h := fun p : X => hband {(p : N)}
      (singleton_subset_iff.2 (by
        obtain ⟨h1, h2⟩ := hX.le p.2
        exact ⟨h1, h2.ge⟩)) isClosed_singleton inferInstance
    rw [hB.sheet_inter_seam hX, show {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ X} =
      ⋃ p : X, {x ∈ P.sheet φ | ρ x ≤ 2 ∧ π x ∈ ({(p : N)} : Set N)} by ext x; simp,
      show X.ncard = Fintype.card X by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]]
    exact hasEulerChar_iUnion (fun p => (h p).1) (fun p q hpq => disjoint_left.2 fun x hx hy =>
      hpq (Subtype.ext ((mem_singleton_iff.1 hx.2.2).symm.trans hy.2.2))) fun p => (h p).2
  obtain ⟨Γ, hΓ, h0, hfix, hin, h1⟩ := hB.exists_retraction
  have houter : HasEulerChar ↥(P.sheet φ ∩ {x | 2 ≤ ρ x}) (Fintype.card ι) := by
    have h := hasEulerChar_iUnion hC hCd hCc
    rw [hCU, ← hB.sheet_inter_outer] at h
    exact h.of_homotopyEquiv (homotopyEquivOfRetraction
      (A := P.sheet φ ∩ {x | 2 ≤ ρ x}) (B := P.sheet φ ∩ {x | 4 ≤ ρ x})
      (fun x hx => ⟨hx.1, le_trans (show (2 : ℝ) ≤ 4 by norm_num) hx.2⟩) Γ hΓ (fun x _ => h0 x)
      (fun x hx t ht => ⟨(hin x hx.1 hx.2 t ht).1, (hin x hx.1 hx.2 t ht).2.1⟩)
      (fun x hx => ⟨(hin x hx.1 hx.2 1 (right_mem_Icc.2 zero_le_one)).1, h1 x hx.1 hx.2⟩)
      fun x hx => hfix x hx.2 1)
  have key := HasEulerChar.of_halfLevel_cut hB.contMDiff him hh
    (isOpen_lt continuous_const (Complex.continuous_re.comp hB.isSheet.contMDiff.continuous))
    hB.sheet_eq hB.isSheet.isCompact_sheet
    (fun x hx h => (hB.transverse x hx (by rw [h]; norm_num)).1)
    (fun x hx h => (hB.transverse x hx (by rw [h]; norm_num)).2) hinner houter hseam
  rwa [add_comm (Fintype.card κ : ℤ)] at key

end Canon.Sutured.Piece

end
