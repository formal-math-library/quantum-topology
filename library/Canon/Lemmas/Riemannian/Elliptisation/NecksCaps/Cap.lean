/-
Caps: complements of balls in closed model spaces.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Caps modelled on a punctured space

A cap of model `Q` in a space `X` is a subset parametrised by `Q` less the open unit ball of a
chart, with the image of the unit sphere of the chart as its rim.  A punctured projective space is
such a cap.

* `NecksCaps.IsPuncturedWith.union_product`: a cap and a product region glued along the rim make
  a cap of the same model.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

variable {Q X : Type*} [TopologicalSpace Q] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F]

/-- Two embeddings of compact subsets that agree where both are defined, and whose images meet
only there, give an embedding of the union. -/
theorem exists_isEmbedding_glue [T2Space Q] [T2Space X] {W P : Set Q} (hW : IsCompact W)
    (hP : IsCompact P) {f : W → X} {g : P → X} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : ∀ (q : Q) (h : q ∈ W) (h' : q ∈ P), f ⟨q, h⟩ = g ⟨q, h'⟩)
    (hmeet : ∀ (a : W) (b : P), f a = g b → (a : Q) ∈ P) :
    ∃ k : (W ∪ P : Set Q) → X, IsEmbedding k ∧ range k = range f ∪ range g ∧
      (∀ a : W, k ⟨a, Or.inl a.2⟩ = f a) ∧ ∀ b : P, k ⟨b, Or.inr b.2⟩ = g b := by
  classical
  let k : (W ∪ P : Set Q) → X := fun z =>
    if h : (z : Q) ∈ W then f ⟨z, h⟩ else g ⟨z, z.2.resolve_left h⟩
  have hkf : ∀ a : W, k ⟨a, Or.inl a.2⟩ = f a := fun a => dif_pos a.2
  have hkg : ∀ b : P, k ⟨b, Or.inr b.2⟩ = g b := fun b => by
    by_cases hb : (b : Q) ∈ W
    · exact (dif_pos hb).trans (hfg _ hb b.2)
    · exact dif_neg hb
  have hc : Continuous k := by
    have hu : {z : (W ∪ P : Set Q) | (z : Q) ∈ W} ∪ {z | (z : Q) ∈ P} = univ :=
      eq_univ_of_forall fun z => z.2
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hW.isClosed.preimage continuous_subtype_val)
      (hP.isClosed.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.continuous.comp (f := fun z : {z : (W ∪ P : Set Q) | (z : Q) ∈ W} =>
        (⟨(z.1 : Q), z.2⟩ : W)) ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _)).congr fun z => (hkf ⟨_, z.2⟩).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hg.continuous.comp (f := fun z : {z : (W ∪ P : Set Q) | (z : Q) ∈ P} =>
        (⟨(z.1 : Q), z.2⟩ : P)) ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _)).congr fun z => (hkg ⟨_, z.2⟩).symm
  have hinj : Function.Injective k := by
    have key : ∀ (a : W) (b : P), f a = g b → (a : Q) = b := fun a b h => by
      have ha : (a : Q) ∈ P := hmeet a b h
      rw [hfg _ a.2 ha] at h
      exact congrArg Subtype.val (hg.injective h)
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    refine Subtype.ext ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hkf ⟨x, hx⟩, hkf ⟨y, hy⟩] at hxy; exact (congrArg Subtype.val (hf.injective hxy) :)
    · rw [hkf ⟨x, hx⟩, hkg ⟨y, hy⟩] at hxy; exact key ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · rw [hkg ⟨x, hx⟩, hkf ⟨y, hy⟩] at hxy; exact (key ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm).symm
    · rw [hkg ⟨x, hx⟩, hkg ⟨y, hy⟩] at hxy; exact (congrArg Subtype.val (hg.injective hxy) :)
  have : CompactSpace (W ∪ P : Set Q) := isCompact_iff_compactSpace.1 (hW.union hP)
  refine ⟨k, (hc.isClosedEmbedding hinj).isEmbedding, ?_, hkf, hkg⟩
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨⟨z, hz | hz⟩, rfl⟩
    exacts [Or.inl ⟨_, (hkf ⟨z, hz⟩).symm⟩, Or.inr ⟨_, (hkg ⟨z, hz⟩).symm⟩]
  · rintro _ ⟨a, rfl⟩; exact ⟨_, hkf a⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨_, hkg b⟩

variable [NormedSpace ℝ F]

variable (Q F) in
/-- The set `K` is the image of an embedding of `Q` less the open unit ball of a chart, with rim
`A` the image of the unit sphere of the chart. -/
def IsPuncturedWith (K A : Set X) : Prop :=
  ∃ (i : F → Q) (f : ((i '' ball 0 1)ᶜ : Set Q) → X), IsOpenEmbedding i ∧ IsEmbedding f ∧
    range f = K ∧ f '' {q | (q : Q) ∈ i '' sphere 0 1} = A

variable {K L A B : Set X}

omit [NormedSpace ℝ F] in
/-- The rim of a cap lies in it. -/
theorem IsPuncturedWith.rim_subset (h : IsPuncturedWith Q F K A) : A ⊆ K := by
  obtain ⟨i, f, -, -, rfl, rfl⟩ := h
  exact image_subset_range _ _

omit [NormedSpace ℝ F] in
/-- A cap is nonempty when the unit sphere of its chart is. -/
theorem IsPuncturedWith.nonempty [Nonempty (sphere (0 : F) 1)] (h : IsPuncturedWith Q F K A) :
    K.Nonempty := by
  obtain ⟨i, f, hi, -, rfl, -⟩ := h
  obtain ⟨v⟩ := ‹Nonempty (sphere (0 : F) 1)›
  refine ⟨f ⟨i v, ?_⟩, mem_range_self _⟩
  rintro ⟨w, hw, hwv⟩
  rw [hi.injective hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 v.2] at hw
  exact lt_irrefl _ hw

variable [CompactSpace Q] [T2Space Q] [T2Space X] [FiniteDimensional ℝ F]

omit [T2Space Q] [FiniteDimensional ℝ F] [NormedSpace ℝ F] in
omit [T2Space X] in
/-- A cap is compact. -/
theorem IsPuncturedWith.isCompact (h : IsPuncturedWith Q F K A) : IsCompact K := by
  obtain ⟨i, f, hi, hf, rfl, -⟩ := h
  have : CompactSpace ((i '' ball 0 1)ᶜ : Set Q) :=
    isCompact_iff_compactSpace.1 (hi.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  exact isCompact_range hf.continuous

/-- A cap and a product region glued along the rim make a cap of the same model. -/
theorem IsPuncturedWith.union_product (h₁ : IsPuncturedWith Q F K A)
    (h₂ : IsProductBetween (sphere (0 : F) 1) L A B) (hKL : K ∩ L = A) :
    IsPuncturedWith Q F (K ∪ L) B := by
  obtain ⟨i, f, hi, hf, rfl, rfl⟩ := h₁
  obtain ⟨g, hg, rfl, hA, rfl⟩ := h₂
  have : ProperSpace F := FiniteDimensional.proper_real F
  set i₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set i₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let W : Set Q := (i '' ball 0 1)ᶜ
  have hWs : ∀ θ : sphere (0 : F) 1, i θ ∈ W := fun θ => by
    rintro ⟨w, hw, hwv⟩
    rw [hi.injective hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 θ.2] at hw
    exact lt_irrefl _ hw
  let fs : sphere (0 : F) 1 → X := fun θ => f ⟨i θ, hWs θ⟩
  have hfs : IsEmbedding fs :=
    hf.comp ((hi.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict W hWs)
  have hrange : range fs = range fun θ => g (θ, i₀) := by
    rw [hA]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨θ, rfl⟩; exact ⟨_, ⟨θ, θ.2, rfl⟩, rfl⟩
    · rintro _ ⟨⟨q, hq⟩, ⟨v, hv, hvq⟩, rfl⟩
      exact ⟨⟨v, hv⟩, congrArg f (Subtype.ext hvq)⟩
  let η : sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1 := hfs.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans (hg.comp (isEmbedding_prodMkLeft i₀)).toHomeomorph.symm)
  have hη : ∀ θ, g (η θ, i₀) = fs θ := fun θ => congrArg Subtype.val
    ((hg.comp (isEmbedding_prodMkLeft i₀)).toHomeomorph.apply_symm_apply _)
  -- the shell between the radii one half and one
  let P : Set Q := i '' {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let σ : sphere (0 : F) 1 × Icc (0 : ℝ) 1 → Q := fun q =>
    i ((1 - (q.2 : ℝ) / 2) • (q.1 : F))
  have hσn : ∀ q : sphere (0 : F) 1 × Icc (0 : ℝ) 1,
      ‖(1 - (q.2 : ℝ) / 2) • (q.1 : F)‖ = 1 - (q.2 : ℝ) / 2 := fun q => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [q.2.2.2])]
  have hσc : Continuous σ := hi.continuous.comp (by fun_prop)
  have hσi : Function.Injective σ := fun p q h => by
    have h' := hi.injective h
    have hn := congrArg norm h'
    rw [hσn, hσn] at hn
    have h2 : (p.2 : ℝ) = q.2 := by linarith
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h2)
    rw [h2] at h'
    exact smul_right_injective F (show 1 - (q.2 : ℝ) / 2 ≠ 0 by linarith [q.2.2.2]) h'
  have hσr : range σ = P := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, ⟨by rw [hσn]; linarith [q.2.2.2], by rw [hσn]; linarith [q.2.2.1]⟩, rfl⟩
    · rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
      refine ⟨(⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])⟩,
        ⟨2 - 2 * ‖x‖, by linarith, by linarith⟩), congrArg i ?_⟩
      show (1 - (2 - 2 * ‖x‖) / 2) • ‖x‖⁻¹ • x = x
      rw [show 1 - (2 - 2 * ‖x‖) / 2 = ‖x‖ by ring, smul_smul,
        mul_inv_cancel₀ (by linarith), one_smul]
  let eσ : (sphere (0 : F) 1 × Icc (0 : ℝ) 1) ≃ₜ P :=
    ((hσc.isClosedEmbedding hσi).isEmbedding).toHomeomorph.trans (Homeomorph.setCongr hσr)
  have heσ : ∀ q, (eσ q : Q) = σ q := fun _ => rfl
  let gP : P → X := fun z => g (η (eσ.symm z).1, (eσ.symm z).2)
  have hgP : IsEmbedding gP :=
    hg.comp ((η.prodCongr (Homeomorph.refl _)).isEmbedding.comp eσ.symm.isEmbedding)
  have hPc : IsCompact P := hσr ▸ isCompact_range hσc
  have hWc : IsCompact W := (hi.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hWP : ∀ q ∈ W, q ∈ P → ∃ θ : sphere (0 : F) 1, q = i θ := by
    rintro q hq ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 (le_antisymm hx (not_lt.1 fun h =>
      hq ⟨x, mem_ball_zero_iff.2 h, rfl⟩))⟩, rfl⟩
  have hat : ∀ (θ : sphere (0 : F) 1) (h : i θ ∈ P), gP ⟨i θ, h⟩ = fs θ := fun θ h => by
    have : eσ.symm ⟨i θ, h⟩ = (θ, i₀) := eσ.symm_apply_eq.2 (Subtype.ext (by
      rw [heσ]; show i θ = i ((1 - (0 : ℝ) / 2) • (θ : F)); simp))
    show g (η (eσ.symm ⟨i θ, h⟩).1, (eσ.symm ⟨i θ, h⟩).2) = fs θ
    rw [this, hη]
  obtain ⟨k, hk, hkr, -, hkg⟩ := exists_isEmbedding_glue hWc hPc hf hgP
    (fun q h h' => by
      obtain ⟨θ, rfl⟩ := hWP q h h'
      exact (hat θ h').symm)
    fun a b hab => by
      obtain ⟨⟨q, hq⟩, ⟨v, hv, hvq⟩, hfq⟩ := hKL.le
        (show f a ∈ range f ∩ range g from ⟨mem_range_self _, ⟨_, hab.symm⟩⟩)
      rw [← hf.injective hfq]
      exact ⟨v, ⟨by rw [mem_sphere_zero_iff_norm.1 hv]; norm_num,
        (mem_sphere_zero_iff_norm.1 hv).le⟩, hvq⟩
  -- the rescaled chart
  let s : F ≃ₜ F := Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)
  have hset : ((i ∘ s) '' ball 0 1)ᶜ = W ∪ P := by
    have hs : ∀ x : F, ‖s x‖ = ‖x‖ / 2 := fun x => by
      show ‖(1 / 2 : ℝ) • x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    ext q
    constructor
    · intro hq
      by_cases hqW : q ∈ W
      · exact Or.inl hqW
      · obtain ⟨x, hx, rfl⟩ := not_notMem.1 hqW
        refine Or.inr ⟨x, ⟨not_lt.1 fun h => hq ⟨s.symm x, ?_, congrArg i (s.apply_symm_apply x)⟩,
          (mem_ball_zero_iff.1 hx).le⟩, rfl⟩
        have hn := hs (s.symm x)
        rw [s.apply_symm_apply] at hn
        rw [mem_ball_zero_iff]; linarith
    · rintro hq ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff] at hy
      rcases hq with hq | ⟨x, ⟨hx, -⟩, hxy⟩
      · exact hq ⟨s y, mem_ball_zero_iff.2 (by rw [hs]; linarith), rfl⟩
      · rw [hi.injective hxy, hs] at hx; linarith
  refine ⟨i ∘ s, k ∘ Homeomorph.setCongr hset, hi.comp s.isOpenEmbedding,
    hk.comp (Homeomorph.setCongr hset).isEmbedding, ?_, ?_⟩
  · rw [(Homeomorph.setCongr hset).surjective.range_comp, hkr]
    refine congrArg (range f ∪ ·) ?_
    exact (((η.prodCongr (Homeomorph.refl _)).surjective.comp eσ.symm.surjective).range_comp g)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq⟩, ⟨v, hv, hvq⟩, rfl⟩
      have hvs : (eσ (⟨v, hv⟩, i₁) : Q) = q := by
        rw [heσ]
        exact (congrArg i (by show (1 - (1 : ℝ) / 2) • v = (1 / 2 : ℝ) • v; norm_num :
          (1 - (i₁ : ℝ) / 2) • v = s v)).trans hvq
      obtain rfl : (eσ (⟨v, hv⟩, i₁) : Q) = q := hvs
      refine ⟨η ⟨v, hv⟩, ?_⟩
      refine Eq.trans ?_ (hkg (eσ (⟨v, hv⟩, i₁))).symm
      show _ = g (η (eσ.symm (eσ _)).1, (eσ.symm (eσ _)).2)
      rw [eσ.symm_apply_apply]
    · rintro _ ⟨θ', rfl⟩
      obtain ⟨θ, rfl⟩ := η.surjective θ'
      have hq : (eσ (θ, i₁) : Q) = (i ∘ s) θ := by
        rw [heσ]
        exact congrArg i (by show (1 - (1 : ℝ) / 2) • (θ : F) = (1 / 2 : ℝ) • (θ : F); norm_num)
      refine ⟨⟨(eσ (θ, i₁) : Q), hset.symm.subset (Or.inr (eσ (θ, i₁)).2)⟩,
        ⟨θ, θ.2, hq.symm⟩, ?_⟩
      refine (hkg (eσ (θ, i₁))).trans ?_
      show g (η (eσ.symm (eσ _)).1, (eσ.symm (eσ _)).2) = _
      rw [eσ.symm_apply_apply]

end NecksCaps

end
