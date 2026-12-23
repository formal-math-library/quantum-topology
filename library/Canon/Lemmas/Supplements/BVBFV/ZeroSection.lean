/-
The zero section over which the matched residual fields of two glued pieces are integrated.
-/
import Canon.FieldTheory.BVBFV.ReducedFields
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Embedding

/-!
# The zero section of a splitting along the seam

A splitting of the residual fields of two glued pieces selects the fields that are matched on the
seam: the `a₁` in `σ₁(L₁^×)` and the `b₂` in `σ₂(L₂^×)`.  With `a₂` and `b₁` zero they are the zero
section `L^×`.  It is Lagrangian in the orthogonal of the reduced space, and the form of the seam is
nondegenerate on it.

## Main results

* `Supplements.ZeroSection.isLagrangianIn`: the zero section is Lagrangian.
* `Supplements.ZeroSection.eq_zero_of_seamForm`: the form of the seam is nondegenerate on it.
* `Supplements.ZeroSection.mem_iSup_map_componentCoordinates`: the zero section in coordinates.
-/

open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.ZeroSection

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- The BV pairing vanishes if the products of the components have integral zero. -/
theorem residualPairing_eq_zero {g h : ℤ} {v : ResidualFields P g} {w : ResidualFields P h}
    (h₁ : ∀ k k', classPairing P k'.1 k.1 (v.2 k) (w.1 k') = 0)
    (h₂ : ∀ k k', classPairing P k'.1 k.1 (w.2 k) (v.1 k') = 0) :
    residualPairing P g h v w = 0 := by
  have key : ∀ {g h : ℤ} {v : ResidualFields P g} {w : ResidualFields P h},
      (∀ k k', classPairing P k'.1 k.1 (v.2 k) (w.1 k') = 0) → orderedPairing P g h v w = 0 := by
    intro g h v w h₁
    rw [orderedPairing_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hq : ((n + 1 - p : ℕ) : ℤ) = (n : ℤ) - 1 - g
    · by_cases hp : (p : ℤ) = 1 - h
      · rw [compB_apply hq, compA_apply hp, h₁ ⟨_, hq⟩ ⟨p, hp⟩, mul_zero]
      · rw [compA, dif_neg hp, LinearMap.zero_apply, map_zero, mul_zero]
    · rw [compB, dif_neg hq, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, mul_zero]
  rw [residualPairing_apply, key h₁, key h₂, add_zero]

/-- The pairing of `b₁` with a class `a₁`. -/
theorem pairForm_residualA {g : ℤ} (v : PairResidual P₁ P₂ g) (hp : p ≤ n + 1)
    (x : P₁.cohomologyA p) :
    pairForm (residualPairing P₁) (residualPairing P₂) g (1 - p) v (residualA P₁ p x, 0) =
      (-1) ^ (1 + n * (1 + p)) *
        classPairing P₁ p (n + 1 - p) (compB P₁ g (n + 1 - p) v.1) x :=
  (congrArg₂ (· + ·) (residualPairing_residualA P₁ v.1 hp x)
    (map_zero (residualPairing P₂ g (1 - p) v.2))).trans (add_zero _)

/-- The pairing of `a₂` with a class `b₂`. -/
theorem pairForm_residualB {g : ℤ} (v : PairResidual P₁ P₂ g) (hq : q ≤ n + 1)
    (y : P₂.cohomologyB q) :
    pairForm (residualPairing P₁) (residualPairing P₂) g ((n : ℤ) - 1 - q) v
        (0, residualB P₂ q y) = (-1) ^ (1 + n * (1 + (n + 1 - q))) *
      classPairing P₂ (n + 1 - q) q y (compA P₂ g (n + 1 - q) v.2) :=
  (congrArg₂ (· + ·) (map_zero (residualPairing P₁ g ((n : ℤ) - 1 - q) v.1))
    (residualPairing_residualB P₂ v.2 hq y)).trans (zero_add _)

/-- The integral over the seam separates `L₁^×` from zero by `L₂^×`. -/
theorem eq_zero_of_mem_crossA (C : SeamSplitting G) {x : LinearMap.range (G.seamA p)}
    (hx : x ∈ C.crossA p) (h : ∀ q, ∀ y ∈ C.crossB q, G.poincare q p y x = 0) : x = 0 := by
  refine Submodule.disjoint_def.1 (C.isCompl_crossA p).1 x hx ?_
  simp only [Submodule.mem_comap, BoundaryGluing.orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker,
    Submodule.subtype_apply]
  intro q y
  obtain ⟨d, hd, u, hu, e⟩ := Submodule.mem_sup.1 ((codisjoint_iff.1 (C.isCompl_crossB q).2).ge
    (Submodule.mem_top (x := (⟨G.seamB q y, y, rfl⟩ : LinearMap.range (G.seamB q)))))
  obtain ⟨x', hx'⟩ := x.2
  simp only [Submodule.mem_comap, BoundaryGluing.orthogonalB, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.flip_apply, Submodule.subtype_apply] at hu
  rw [show G.seamB q y = d + u from congrArg Subtype.val e.symm, map_add, LinearMap.add_apply,
    h q d hd, zero_add]
  exact (congrArg _ hx'.symm).trans (hu p x')

/-- The integral over the seam separates `L₂^×` from zero by `L₁^×`. -/
theorem eq_zero_of_mem_crossB (C : SeamSplitting G) {y : LinearMap.range (G.seamB q)}
    (hy : y ∈ C.crossB q) (h : ∀ p, ∀ x ∈ C.crossA p, G.poincare q p y x = 0) : y = 0 := by
  refine Submodule.disjoint_def.1 (C.isCompl_crossB q).1 y hy ?_
  simp only [Submodule.mem_comap, BoundaryGluing.orthogonalB, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.flip_apply, Submodule.subtype_apply]
  intro p x
  obtain ⟨c, hc, u, hu, e⟩ := Submodule.mem_sup.1 ((codisjoint_iff.1 (C.isCompl_crossA p).2).ge
    (Submodule.mem_top (x := (⟨G.seamA p x, x, rfl⟩ : LinearMap.range (G.seamA p)))))
  obtain ⟨y', hy'⟩ := y.2
  simp only [Submodule.mem_comap, BoundaryGluing.orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker,
    Submodule.subtype_apply] at hu
  rw [show G.seamA p x = c + u from congrArg Subtype.val e.symm, map_add, h p c hc, zero_add]
  exact (LinearMap.congr_fun (congrArg _ hy'.symm) _).trans (hu q y')

/-- The seam pairs classes by integration of the restrictions. -/
theorem classSeamPairing_eq (x : P₁.cohomologyA p) (y : P₂.cohomologyB q) :
    G.classSeamPairing p q y x = G.poincare q p (G.seamB q y) (G.seamA p x) := by
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  rw [G.classSeamPairing_apply, G.poincare_seam]

/-- The zero section is a graded subspace of the residual fields of the pieces. -/
theorem exists_submodule (C : SeamSplitting G) :
    ∃ L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g), ∀ g v, v ∈ L g ↔ v.1.2 = 0 ∧ v.2.1 = 0 ∧
      (∀ k, v.1.1 k ∈ (C.crossA k.1).map (C.sectionA k.1)) ∧
        ∀ k, v.2.2 k ∈ (C.crossB k.1).map (C.sectionB k.1) :=
  ⟨fun _ =>
    { carrier := {v | v.1.2 = 0 ∧ v.2.1 = 0 ∧
        (∀ k, v.1.1 k ∈ (C.crossA k.1).map (C.sectionA k.1)) ∧
          ∀ k, v.2.2 k ∈ (C.crossB k.1).map (C.sectionB k.1)}
      zero_mem' := ⟨rfl, rfl, fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun hv hw => ⟨(congrArg₂ (· + ·) hv.1 hw.1).trans (add_zero _),
        (congrArg₂ (· + ·) hv.2.1 hw.2.1).trans (add_zero _),
        fun k => add_mem (hv.2.2.1 k) (hw.2.2.1 k), fun k => add_mem (hv.2.2.2 k) (hw.2.2.2 k)⟩
      smul_mem' := fun c _ hv => ⟨(congrArg (c • ·) hv.1).trans (smul_zero _),
        (congrArg (c • ·) hv.2.1).trans (smul_zero _),
        fun k => Submodule.smul_mem _ c (hv.2.2.1 k),
        fun k => Submodule.smul_mem _ c (hv.2.2.2 k)⟩ },
    fun _ _ => Iff.rfl⟩

section

variable {C : SeamSplitting G} {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
  (hL : ∀ g v, v ∈ L g ↔ v.1.2 = 0 ∧ v.2.1 = 0 ∧
    (∀ k, v.1.1 k ∈ (C.crossA k.1).map (C.sectionA k.1)) ∧
      ∀ k, v.2.2 k ∈ (C.crossB k.1).map (C.sectionB k.1))

include hL

/-- A field `a₁` in `σ₁(L₁^×)` is in the zero section. -/
theorem residualA_mem {x} (hx : x ∈ C.crossA p) :
    (residualA P₁ p (C.sectionA p x), 0) ∈ L (1 - p) := by
  refine (hL _ _).2 ⟨rfl, rfl, fun k => ?_, fun k => zero_mem _⟩
  obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
  exact ⟨x, hx, (componentA_residualA P₁ p _).symm⟩

/-- A field `b₂` in `σ₂(L₂^×)` is in the zero section. -/
theorem residualB_mem {y} (hy : y ∈ C.crossB q) :
    (0, residualB P₂ q (C.sectionB q y)) ∈ L ((n : ℤ) - 1 - q) := by
  refine (hL _ _).2 ⟨rfl, rfl, fun k => zero_mem _, fun k => ?_⟩
  obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
  exact ⟨y, hy, (componentB_residualB P₂ q _).symm⟩

/-- The zero section is orthogonal to the reduced fields. -/
theorem pairForm_eq_zero {g h : ℤ} {v : PairResidual P₁ P₂ g} (hv : v ∈ L g)
    {w : PairResidual P₁ P₂ h} (hA : ∀ k, w.2.1 k ∈ C.annihilatorA k.1)
    (hB : ∀ k, w.1.2 k ∈ C.annihilatorB k.1) :
    pairForm (residualPairing P₁) (residualPairing P₂) g h v w = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (hL _ _).1 hv
  have e₁ : residualPairing P₁ g h v.1 w.1 = 0 := by
    refine residualPairing_eq_zero (fun k k' => ?_) fun k k' => ?_
    · rw [h₁]
      exact LinearMap.map_zero₂ _ _
    · obtain ⟨x, hx, e⟩ := h₃ k'
      rw [← e]
      exact C.mem_annihilatorB.1 (hB k) _ x hx
  have e₂ : residualPairing P₂ g h v.2 w.2 = 0 := by
    refine residualPairing_eq_zero (fun k k' => ?_) fun k k' => ?_
    · obtain ⟨y, hy, e⟩ := h₄ k
      rw [← e]
      exact C.mem_annihilatorA.1 (hA k') _ y hy
    · rw [h₂]
      exact map_zero _
  exact (congrArg₂ (· + ·) e₁ e₂).trans (add_zero 0)

/-- **The zero section is Lagrangian** in the orthogonal of the reduced space. -/
theorem isLagrangianIn (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) :
    IsLagrangianIn (pairForm (residualPairing P₁) (residualPairing P₂)) L
      (orthogonal (pairForm (residualPairing P₁) (residualPairing P₂)) fun g =>
        LinearMap.range (C.embedding f₁ f₂ g)) := by
  have hC : IsReducedEmbedding G (C.embedding f₁ f₂) := ⟨C, f₁, f₂, rfl⟩
  have hΦ := (hC.isCompatibleIdentification (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) (isResidualPairing_residualPairing P)).1
  have hle : ∀ g, L g ≤ orthogonal (pairForm (residualPairing P₁) (residualPairing P₂))
      (fun g => LinearMap.range (C.embedding f₁ f₂ g)) g := fun g v hv => mem_orthogonal.2 <| by
    rintro h _ ⟨x, rfl⟩
    exact pairForm_eq_zero hL hv (fun k => (C.splitA f₁ f₂ k.1 (x.1 k)).2.2)
      fun k => (C.splitB f₁ f₂ k.1 (x.2 k)).1.2
  refine fun g => ⟨hle g, le_antisymm (fun v hv => ?_) fun v hv => ⟨mem_orthogonal.2
    fun h w hw => pairForm_eq_zero hL hv (fun k => ?_) fun k => ?_, hle g hv⟩⟩
  rotate_left
  · rw [((hL _ _).1 hw).2.1]
    exact zero_mem _
  · rw [((hL _ _).1 hw).1]
    exact zero_mem _
  have h₁ := mem_orthogonal.1 hv.1
  have h₂ := mem_orthogonal.1 hv.2
  have hB : ∀ k, v.1.2 k ∈ C.annihilatorB k.1 := by
    refine fun ⟨k, hk⟩ => C.mem_annihilatorB.2 fun p x hx => ?_
    by_cases hp : p + k = n + 1
    swap
    · rw [classPairing_eq_zero P₁ hp, LinearMap.zero_apply, LinearMap.zero_apply]
    obtain rfl : k = n + 1 - p := by omega
    have h := (pairForm_residualA v (by omega) _).symm.trans (h₁ _ _ (residualA_mem hL hx))
    rw [compB_apply hk] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  have hA : ∀ k, v.2.1 k ∈ C.annihilatorA k.1 := by
    refine fun ⟨k, hk⟩ => C.mem_annihilatorA.2 fun q y hy => ?_
    by_cases hq : k + q = n + 1
    swap
    · rw [classPairing_eq_zero P₂ hq, LinearMap.zero_apply, LinearMap.zero_apply]
    obtain rfl : k = n + 1 - q := by omega
    have h := (pairForm_residualB v (by omega) _).symm.trans (h₁ _ _ (residualB_mem hL hy))
    rw [compA_apply hk] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  choose a ha a' ha' eA using fun k => Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isCompl_map_sectionA _).2).ge (Submodule.mem_top (x := v.1.1 k)))
  choose b hb b' hb' eB using fun k => Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isCompl_map_sectionB _).2).ge (Submodule.mem_top (x := v.2.2 k)))
  let x : ResidualFields P g := (fun k => (C.gluing f₁ f₂).1 k.1 (⟨a k, ha k⟩, ⟨v.2.1 k, hA k⟩),
    fun k => (C.gluing f₁ f₂).2 k.1 (⟨v.1.2 k, hB k⟩, ⟨b k, hb k⟩))
  have hx : C.embedding f₁ f₂ g x = ((a, v.1.2), (v.2.1, b)) := by
    refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
      (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
    · exact congrArg (fun u => u.1.1) ((C.splitA f₁ f₂ k.1).apply_symm_apply _)
    · exact congrArg (fun u => u.1.1) ((C.splitB f₁ f₂ k.1).apply_symm_apply _)
    · exact congrArg (fun u => u.2.1) ((C.splitA f₁ f₂ k.1).apply_symm_apply _)
    · exact congrArg (fun u => u.2.1) ((C.splitB f₁ f₂ k.1).apply_symm_apply _)
  have hv' : v - C.embedding f₁ f₂ g x ∈ L g := by
    have eA' : ∀ k, v.1.1 k - a k ∈ (C.crossA k.1).map (C.sectionA k.1) := fun k => by
      rw [← eA k, add_sub_cancel_left]
      exact ha' k
    have eB' : ∀ k, v.2.2 k - b k ∈ (C.crossB k.1).map (C.sectionB k.1) := fun k => by
      rw [← eB k, add_sub_cancel_left]
      exact hb' k
    rw [hx]
    exact (hL _ _).2 ⟨sub_self _, sub_self _, eA', eB'⟩
  have h0 : x = 0 := ((isResidualPairing_residualPairing P).isOddSymplectic P).2.2.2.2 g x
    fun h y => by
      rw [← hΦ, ← sub_sub_cancel v (C.embedding f₁ f₂ g x), map_sub, LinearMap.sub_apply,
        h₂ h _ ⟨y, rfl⟩, mem_orthogonal.1 (hle g hv') h _ ⟨y, rfl⟩, sub_self]
  rwa [h0, map_zero, sub_zero] at hv'

/-- **The form of the seam is nondegenerate on the zero section.** -/
theorem eq_zero_of_seamForm (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {g : ℤ}
    {v : PairResidual P₁ P₂ g} (hv : v ∈ L g)
    (h : ∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) : v = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (hL _ _).1 hv
  have hs : ∀ g h : ℤ, koszulSign ℝ g h ≠ 0 := fun g h => left_ne_zero_of_mul_eq_one
    (koszulSign_mul_self g h)
  have hs' : ∀ q p, seamSign n q p ≠ 0 := fun q p => by simp [seamSign]
  refine Prod.ext (Prod.ext (funext fun k => ?_) h₁) (Prod.ext h₂ (funext fun k => ?_))
  · obtain ⟨x, hx, e⟩ := h₃ k
    suffices x = 0 by rw [← e, this, map_zero]; rfl
    refine eq_zero_of_mem_crossA C hx fun q y hy => ?_
    have h0 := h _ _ (residualB_mem hL hy)
    rw [G.seamForm_eq, G.seamBilin_apply, G.seamLinear_eq_zero fun p q _ _ _ => by
      rw [map_zero, map_zero], zero_add, G.seamLinear_apply (q := q) (by ring) k.2, ← e,
      show (residualB P₂ q (C.sectionB q y)).2 ⟨q, _⟩ = _ from componentB_residualB P₂ q _,
      classSeamPairing_eq, C.seamB_sectionB, C.seamA_sectionA] at h0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hs _ _))).resolve_left (hs' _ _)
  · obtain ⟨y, hy, e⟩ := h₄ k
    suffices y = 0 by rw [← e, this, map_zero]; rfl
    refine eq_zero_of_mem_crossB C hy fun p x hx => ?_
    have h0 := h _ _ (residualA_mem hL hx)
    rw [G.seamForm_eq, G.seamBilin_apply, G.seamLinear_eq_zero (v := (residualA P₁ p _, 0))
      fun p q _ _ _ => by rw [map_zero, map_zero, LinearMap.zero_apply], mul_zero, add_zero,
      G.seamLinear_apply k.2 (p := p) (by ring), ← e,
      show (residualA P₁ p (C.sectionA p x)).1 ⟨p, _⟩ = _ from componentA_residualA P₁ p _,
      classSeamPairing_eq, C.seamB_sectionB, C.seamA_sectionA] at h0
    exact (mul_eq_zero.1 h0).resolve_left (hs' _ _)

/-- **The zero section in coordinates:** in every component the coordinates of `a₁` and `b₂` are
those of classes in `σ₁(L₁^×)` and `σ₂(L₂^×)`, and those of `a₂` and `b₁` are zero. -/
theorem mem_iSup_map_componentCoordinates {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
    {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {ι : Type} [Fintype ι]
    {x : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ} :
    x ∈ ⨆ (i : ι) (g : ℤ), (L g).map
        (componentCoordinates (residualPairing P₁) (residualPairing P₂) i g) ↔
      ∀ i, (∀ r, x (false, i, Sum.inl r) = 0) ∧ (∀ r, x (true, i, Sum.inr r) = 0) ∧
        (∀ p : Fin (n + 2), ∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₁.basisA p j ∈
          (C.crossA p).map (C.sectionA p)) ∧
        ∀ p : Fin (n + 2), ∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₂.basisB p j ∈
          (C.crossB (n + 1 - p)).map (C.sectionB (n + 1 - p)) := by
  classical
  have hb₁ := isResidualPairing_residualPairing P₁
  have hb₂ := isResidualPairing_residualPairing P₂
  let cc := fun (i : ι) (g : ℤ) => componentCoordinates (c₁ := c₁) (c₂ := c₂)
    (residualPairing P₁) (residualPairing P₂) i g
  constructor
  · intro hx
    -- the condition defines a subspace
    let S : Submodule ℝ (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :=
      { carrier := {x | ∀ i, (∀ r, x (false, i, Sum.inl r) = 0) ∧
          (∀ r, x (true, i, Sum.inr r) = 0) ∧
          (∀ p : Fin (n + 2), ∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₁.basisA p j ∈
            (C.crossA p).map (C.sectionA p)) ∧
          ∀ p : Fin (n + 2), ∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₂.basisB p j ∈
            (C.crossB (n + 1 - p)).map (C.sectionB (n + 1 - p))}
        zero_mem' := fun i => by simp
        add_mem' := fun {x y} hx hy i => by
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hx i
          obtain ⟨k₁, k₂, k₃, k₄⟩ := hy i
          refine ⟨fun r => by simp [h₁, k₁], fun r => by simp [h₂, k₂], fun p => ?_, fun p => ?_⟩
          · simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using add_mem (h₃ p) (k₃ p)
          · simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using add_mem (h₄ p) (k₄ p)
        smul_mem' := fun a x hx i => by
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hx i
          refine ⟨fun r => by simp [h₁], fun r => by simp [h₂], fun p => ?_, fun p => ?_⟩
          · simpa only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum] using
              Submodule.smul_mem _ a (h₃ p)
          · simpa only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum] using
              Submodule.smul_mem _ a (h₄ p) }
    suffices h : (⨆ (i : ι) (g : ℤ), (L g).map (cc i g)) ≤ S from h hx
    refine iSup_le fun i => iSup_le fun g => Submodule.map_le_iff_le_comap.2 fun v hv i' => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hL _ _).1 hv
    by_cases hi : i' = i
    swap
    · simp [cc, componentCoordinates_apply, hi]
    subst hi
    have hcc : ∀ b r, cc i' g v (b, i', r) =
        pairRead c₁ c₂ (residualPairing P₁) (residualPairing P₂) (b, r) g v := fun b r =>
      (componentCoordinates_apply _ _ _).trans (if_pos rfl)
    refine ⟨fun r => ?_, fun r => ?_, fun p => ?_, fun p => ?_⟩
    · rw [hcc]
      refine (ResidualBases.coordinateRead_false hb₁ r.1 r.2 v.1).trans ?_
      rw [compB_eq_zero _ h₁, map_zero, Finsupp.zero_apply]
    · rw [hcc]
      refine (ResidualBases.coordinateRead_true hb₂ r.1 r.2 v.2).trans ?_
      rw [compA_eq_zero _ h₂, map_zero, Finsupp.zero_apply]
    · have e : ∀ j, cc i' g v (true, i', Sum.inl ⟨p, j⟩) =
          (c₁.basisA p).repr (compA P₁ g p v.1) j :=
        fun j => (hcc _ _).trans (ResidualBases.coordinateRead_true hb₁ p j v.1)
      simp only [e, Module.Basis.sum_repr]
      by_cases hp : ((p : ℕ) : ℤ) = 1 - g
      · rw [compA_apply hp]
        exact h₃ ⟨p, hp⟩
      · rw [compA, dif_neg hp]
        exact zero_mem _
    · have e : ∀ j, cc i' g v (false, i', Sum.inr ⟨p, j⟩) =
          (c₂.basisB p).repr (compB P₂ g (n + 1 - p) v.2) j :=
        fun j => (hcc _ _).trans (ResidualBases.coordinateRead_false hb₂ p j v.2)
      simp only [e, Module.Basis.sum_repr]
      by_cases hp : ((n + 1 - (p : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - g
      · rw [compB_apply hp]
        exact h₄ ⟨_, hp⟩
      · rw [compB, dif_neg hp]
        exact zero_mem _
  · intro hx
    have hmem : ∀ i g v, v ∈ L g → cc i g v ∈ ⨆ (i : ι) (g : ℤ), (L g).map (cc i g) :=
      fun i g v hv => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem _ ⟨_, hv, rfl⟩)
    have key : x = ∑ i, ((∑ p : Fin (n + 2), cc i (1 - (p : ℕ))
        (residualA P₁ p (∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₁.basisA p j), 0)) +
        ∑ p : Fin (n + 2), cc i ((n : ℤ) - 1 - (n + 1 - (p : ℕ) : ℕ))
          (0, residualB P₂ (n + 1 - p) (∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₂.basisB p j))) := by
      have eA : ∀ i (p : Fin (n + 2)), cc i (1 - (p : ℕ))
          (residualA P₁ p (∑ j, x (true, i, Sum.inl ⟨p, j⟩) • c₁.basisA p j), 0) =
          ∑ j, x (true, i, Sum.inl ⟨p, j⟩) • Pi.single (true, i, Sum.inl ⟨p, j⟩) (1 : ℝ) :=
        fun i p => by
          let f := (cc i (1 - (p : ℕ))).comp ((LinearMap.inl ℝ _ _).comp (residualA P₁ p))
          refine (map_sum f _ _).trans (Finset.sum_congr rfl fun j _ => (map_smul f _ _).trans ?_)
          exact congrArg _ (componentCoordinates_pairVector (c₁ := c₁) (c₂ := c₂) hb₁ hb₂ i
            (true, Sum.inl ⟨p, j⟩))
      have eB : ∀ i (p : Fin (n + 2)), cc i ((n : ℤ) - 1 - (n + 1 - (p : ℕ) : ℕ))
          (0, residualB P₂ (n + 1 - p) (∑ j, x (false, i, Sum.inr ⟨p, j⟩) • c₂.basisB p j)) =
          ∑ j, x (false, i, Sum.inr ⟨p, j⟩) • Pi.single (false, i, Sum.inr ⟨p, j⟩) (1 : ℝ) :=
        fun i p => by
          let f := (cc i ((n : ℤ) - 1 - (n + 1 - (p : ℕ) : ℕ))).comp
            ((LinearMap.inr ℝ _ _).comp (residualB P₂ (n + 1 - p)))
          refine (map_sum f _ _).trans (Finset.sum_congr rfl fun j _ => (map_smul f _ _).trans ?_)
          exact congrArg _ (componentCoordinates_pairVector (c₁ := c₁) (c₂ := c₂) hb₁ hb₂ i
            (false, Sum.inr ⟨p, j⟩))
      have h : x = ∑ y, x y • Pi.single y (1 : ℝ) := by
        conv_lhs => rw [← (Pi.basisFun ℝ _).sum_repr x]
        simp
      simp only [eA, eB]
      refine h.trans ?_
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, (hx _).1,
        (hx _).2.1, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· + ·) (Fintype.sum_sigma _) (Fintype.sum_sigma _)
    rw [key]
    refine Submodule.sum_mem _ fun i _ => add_mem (Submodule.sum_mem _ fun p _ => ?_)
      (Submodule.sum_mem _ fun p _ => ?_)
    · obtain ⟨y, hy, e⟩ := (hx i).2.2.1 p
      rw [← e]
      exact hmem _ _ _ (residualA_mem hL hy)
    · obtain ⟨y, hy, e⟩ := (hx i).2.2.2 p
      rw [← e]
      exact hmem _ _ _ (residualB_mem hL hy)

end

end Supplements.ZeroSection
