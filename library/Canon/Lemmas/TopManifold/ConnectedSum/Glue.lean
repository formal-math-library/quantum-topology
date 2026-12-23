/-
Connected sums along matching charts.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.TopManifold.ConnectedSum.Pieces

/-!
# Gluing oriented manifolds

Two spaces glued along open embeddings of a third form a manifold if both are manifolds, and
orientations of the two which agree on the overlap give one of the result.  So two oriented
manifolds of positive dimension have a connected sum along every two charts for which the matching
of the punctured charts by the inversion preserves orientation.

## Main results

* `TopManifold.exists_orientation_of_cover`: an orientation of a glued manifold.
* `TopManifold.exists_isSumBy`: the connected sum along two charts.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function

noncomputable section

universe u

namespace TopManifold

section Glued

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Two spaces glued along open embeddings of a third.**  If points outside the overlap have
neighbourhoods which meet it in disjoint sets, the result is Hausdorff. -/
theorem exists_glued {E : Type*} [TopologicalSpace E] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [Nonempty X] [Nonempty Y] {p : E → X}
    {q : E → Y} (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hsep : ∀ a ∉ range p, ∀ b ∉ range q, ∃ S T, IsOpen S ∧ IsOpen T ∧ a ∈ S ∧ b ∈ T ∧
      ∀ e, p e ∈ S → q e ∉ T) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (f : X → Z) (g : Y → Z), T2Space Z ∧
      SecondCountableTopology Z ∧ IsOpenEmbedding f ∧ IsOpenEmbedding g ∧
      range f ∪ range g = univ ∧ ∀ a b, f a = g b ↔ ∃ e, p e = a ∧ q e = b := by
  let σ : X → Y := extend p q fun _ => Classical.arbitrary Y
  let τ : Y → X := extend q p fun _ => Classical.arbitrary X
  have hσ : ∀ e, σ (p e) = q e := hp.injective.extend_apply _ _
  have hτ : ∀ e, τ (q e) = p e := hq.injective.extend_apply _ _
  let D : Manifold.OpenGluing X Y :=
    { U := ⟨range p, hp.isOpen_range⟩
      V := ⟨range q, hq.isOpen_range⟩
      σ := σ
      τ := τ
      σ_mem := by rintro _ ⟨e, rfl⟩; exact ⟨e, (hσ e).symm⟩
      τ_mem := by rintro _ ⟨e, rfl⟩; exact ⟨e, (hτ e).symm⟩
      τ_σ := by rintro _ ⟨e, rfl⟩; rw [hσ, hτ]
      σ_τ := by rintro _ ⟨e, rfl⟩; rw [hτ, hσ]
      continuousOn_σ := by
        rintro _ ⟨e, rfl⟩
        refine (hp.continuousAt_iff.1 ?_).continuousWithinAt
        rw [show σ ∘ p = q from funext hσ]
        exact hq.continuous.continuousAt
      continuousOn_τ := by
        rintro _ ⟨e, rfl⟩
        refine (hq.continuousAt_iff.1 ?_).continuousWithinAt
        rw [show τ ∘ q = p from funext hτ]
        exact hp.continuous.continuousAt }
  refine ⟨D.Space, _, D.inl, D.inr, D.t2Space fun a b ha hb => ?_, D.secondCountableTopology,
    D.isOpenEmbedding_inl, D.isOpenEmbedding_inr, eq_univ_of_forall fun z => ?_, fun a b => ?_⟩
  · obtain ⟨S, T, hS, hT, haS, hbT, h⟩ := hsep a ha b hb
    refine ⟨S, T, hS, hT, haS, hbT, ?_⟩
    rintro _ he ⟨e, rfl⟩
    exact fun h' => h e he (hσ e ▸ h')
  · obtain ⟨a | b, rfl⟩ := D.surjective_proj z
    exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]
  · rw [D.inl_eq_inr_iff]
    constructor
    · rintro ⟨⟨e, rfl⟩, h⟩
      exact ⟨e, rfl, (hσ e).symm.trans h⟩
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨⟨e, rfl⟩, hσ e⟩

/-- A space covered by the images of two manifolds under open embeddings is a manifold. -/
theorem isTopologicalManifold_of_cover {n : ℕ} {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [SecondCountableTopology Z] (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y)
    {f : X → Z} {g : Y → Z} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hcov : range f ∪ range g = univ) : IsTopologicalManifold n Z := by
  have push : ∀ {V : Type u} [TopologicalSpace V], IsTopologicalManifold n V →
      ∀ {h : V → Z}, IsOpenEmbedding h → ∀ v,
        (∃ Φ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin n)), h v ∈ Φ.source) ∨
          ∃ (_ : NeZero n) (Φ : OpenPartialHomeomorph Z (EuclideanHalfSpace n)),
            h v ∈ Φ.source ∧ (Φ (h v)).1 0 = 0 := by
    intro V _ hV h hh v
    have : Nonempty V := ⟨v⟩
    rcases hV.2.2 v with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · exact Or.inl ⟨(hh.toOpenPartialHomeomorph h).symm.trans Φ, by
        simp [hh.toOpenPartialHomeomorph_left_inv, hΦ]⟩
    · exact Or.inr ⟨inferInstance, (hh.toOpenPartialHomeomorph h).symm.trans Φ, by
        simp [hh.toOpenPartialHomeomorph_left_inv, hΦ], by
        simp [hh.toOpenPartialHomeomorph_left_inv, h0]⟩
  refine ⟨inferInstance, inferInstance, fun z => ?_⟩
  rcases hcov.ge (mem_univ z) with ⟨v, rfl⟩ | ⟨v, rfl⟩
  exacts [push hX hf v, push hY hg v]

/-- **An orientation of a glued manifold.**  Two families of generators, pushed forward, which
cover the interior and agree on the overlap give an orientation. -/
theorem exists_orientation_of_cover {n : ℕ} {Z : Type u} [TopologicalSpace Z] [T2Space X]
    [T2Space Y] (hZ : IsTopologicalManifold n Z) {μ : ClassFamily n X} {μ' : ClassFamily n Y}
    {U : Set X} {V : Set Y} (hμ : IsFamilyOn μ U) (hμ' : IsFamilyOn μ' V) {f : X → Z} {g : Y → Z}
    (hf : IsOpenEmbedding (U.domRestrict f))
    (hg : IsOpenEmbedding (V.domRestrict g)) (hI : manifoldInterior n Z = f '' U ∪ g '' V)
    (hcompat : ∀ ν ν', (∀ x ∈ U, Carries μ ν f x) → (∀ y ∈ V, Carries μ' ν' g y) →
      ∀ z ∈ f '' U, z ∈ g '' V → ν z = ν' z) :
    ∃ o : TopManifold.Orientation n Z, (∀ x ∈ U, Carries μ (localClass o) f x) ∧
      ∀ y ∈ V, Carries μ' (localClass o) g y := by
  classical
  have := hZ.t2Space
  obtain ⟨ν, hν⟩ := exists_carries hμ.1 hf μ
  obtain ⟨ν', hν'⟩ := exists_carries hμ'.1 hg μ'
  let ρ : ClassFamily n Z := fun z => if z ∈ f '' U then ν z else ν' z
  have h₁ : ∀ x ∈ U, Carries μ ρ f x := fun x hx => (hν x hx).congr_target (by
    simp only [ρ]
    rw [if_pos (mem_image_of_mem f hx)])
  have h₂ : ∀ y ∈ V, Carries μ' ρ g y := fun y hy => (hν' y hy).congr_target (by
    by_cases h : g y ∈ f '' U
    · simp only [ρ, if_pos h]
      exact (hcompat ν ν' hν hν' _ h (mem_image_of_mem g hy)).symm
    · simp only [ρ, if_neg h])
  have hfam : IsFamilyOn ρ (manifoldInterior n Z) := IsFamilyOn.of_local fun z hz => by
    rcases hI.subset hz with h | h
    · exact ⟨_, h, hI.symm.subset.trans' subset_union_left, hμ.image hf h₁⟩
    · exact ⟨_, h, hI.symm.subset.trans' subset_union_right, hμ'.image hg h₂⟩
  obtain ⟨o, ho⟩ := exists_orientation hZ hfam
  exact ⟨o, fun x hx => (h₁ x hx).congr_target (ho _ (hI.symm.subset
      (.inl (mem_image_of_mem f hx)))).symm, fun y hy => (h₂ y hy).congr_target (ho _
      (hI.symm.subset (.inr (mem_image_of_mem g hy)))).symm⟩

end Glued

variable {n : ℕ} [NeZero n]

/-- **The connected sum along two charts**, for which the matching `τ` of the punctured charts
preserves orientation. -/
theorem exists_isSumBy {A B : OrientedManifold.{u} n} {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
    {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)
    {τ : A.carrier → B.carrier}
    (hτ : ∀ x, x ≠ 0 → τ (i₁ x) = i₂ (EuclideanGeometry.inversion 0 1 x))
    (hc : ∀ x, x ≠ 0 →
      Carries (localClass A.orientation) (localClass B.orientation) τ (i₁ x)) :
    ∃ (P : OrientedManifold.{u} n) (j₁ : A.carrier → P.carrier) (j₂ : B.carrier → P.carrier),
      IsSumBy i₁ i₂ j₁ j₂ := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  have := hA.secondCountableTopology
  have := hB.secondCountableTopology
  have hsA : IsOpen ({i₁ 0}ᶜ : Set A.carrier) := isOpen_compl_singleton
  have hsB : IsOpen ({i₂ 0}ᶜ : Set B.carrier) := isOpen_compl_singleton
  let p : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → ({i₁ 0}ᶜ : Set A.carrier) := fun e =>
    ⟨i₁ e, fun h => e.2 (h₁.injective h)⟩
  let q : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → ({i₂ 0}ᶜ : Set B.carrier) := fun e =>
    ⟨i₂ (EuclideanGeometry.inversion 0 1 e.1),
      fun h => inversion_zero_one_ne_zero e.2 (h₂.injective h)⟩
  have hp : IsOpenEmbedding p := IsOpenEmbedding.of_comp _ hsA.isOpenEmbedding_subtypeVal
    (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
  have hq : IsOpenEmbedding q := IsOpenEmbedding.of_comp _ hsB.isOpenEmbedding_subtypeVal
    (h₂.comp isOpenEmbedding_inversion_zero_one)
  have hx₀ : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simp
  have : Nonempty ({i₁ 0}ᶜ : Set A.carrier) := ⟨p ⟨_, hx₀⟩⟩
  have : Nonempty ({i₂ 0}ᶜ : Set B.carrier) := ⟨q ⟨_, hx₀⟩⟩
  obtain ⟨Z, _, f, g, _, _, hf, hg, hcov, hfg⟩ := exists_glued hp hq fun a ha b hb => by
    have hout : ∀ {V : Type u} [TopologicalSpace V] [T2Space V]
        {i : EuclideanSpace ℝ (Fin n) → V}, IsOpenEmbedding i →
        ∀ a : ({i 0}ᶜ : Set V), (∀ x, x ≠ 0 → i x ≠ a) →
          IsOpen (Subtype.val ⁻¹' (i '' closedBall 0 1)ᶜ : Set ({i 0}ᶜ : Set V)) ∧
            a ∈ (Subtype.val ⁻¹' (i '' closedBall 0 1)ᶜ : Set ({i 0}ᶜ : Set V)) :=
      fun {V} _ _ {i} hi a ha =>
        ⟨((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image
          hi.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val, by
            rintro ⟨x, -, hx⟩
            rcases eq_or_ne x 0 with rfl | h0
            exacts [a.2 hx.symm, ha x h0 hx]⟩
    obtain ⟨hS, haS⟩ := hout h₁ a fun x hx h => ha ⟨⟨x, hx⟩, Subtype.ext h⟩
    obtain ⟨hT, hbT⟩ := hout h₂ b fun x hx h =>
      hb ⟨⟨_, inversion_zero_one_ne_zero hx⟩, Subtype.ext (by
        rw [← h]
        exact congrArg i₂ (EuclideanGeometry.inversion_inversion _ one_ne_zero x))⟩
    refine ⟨_, _, hS, hT, haS, hbT, fun e he he' => ?_⟩
    have n₁ : 1 < ‖e.1‖ := not_le.1 fun h =>
      he (mem_image_of_mem i₁ (mem_closedBall_zero_iff.2 h))
    have n₂ : 1 < ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin n)) 1 e.1‖ :=
      not_le.1 fun h => he' (mem_image_of_mem i₂ (mem_closedBall_zero_iff.2 h))
    rw [norm_inversion_zero_one] at n₂
    exact absurd n₂ (not_lt.2 (inv_le_one_of_one_le₀ n₁.le))
  have hZ := isTopologicalManifold_of_cover (hA.of_isOpen hsA) (hB.of_isOpen hsB) hf hg hcov
  have : Nonempty Z := ⟨f (p ⟨_, hx₀⟩)⟩
  let j₁ : A.carrier → Z := extend Subtype.val f fun _ => Classical.arbitrary Z
  let j₂ : B.carrier → Z := extend Subtype.val g fun _ => Classical.arbitrary Z
  have hj₁ : ({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁ = f :=
    funext fun a => Subtype.val_injective.extend_apply f (fun _ => Classical.arbitrary Z) a
  have hj₂ : ({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂ = g :=
    funext fun b => Subtype.val_injective.extend_apply g (fun _ => Classical.arbitrary Z) b
  have he₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁) := hj₁ ▸ hf
  have he₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂) := hj₂ ▸ hg
  have hr₁ : j₁ '' {i₁ 0}ᶜ = range f := by rw [← range_domRestrict, hj₁]
  have hr₂ : j₂ '' {i₂ 0}ᶜ = range g := by rw [← range_domRestrict, hj₂]
  have hglue : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := fun x hx =>
    (congrFun hj₁ (p ⟨x, hx⟩)).trans (((hfg _ _).2 ⟨⟨x, hx⟩, rfl, rfl⟩).trans
      (congrFun hj₂ (q ⟨x, hx⟩)).symm)
  have hmeet : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, h⟩
      obtain ⟨e, he, -⟩ := (hfg ⟨a, ha⟩ ⟨b, hb⟩).1
        ((congrFun hj₁ ⟨a, ha⟩).symm.trans (h.symm.trans (congrFun hj₂ ⟨b, hb⟩)))
      exact ⟨a, ⟨e, e.2, congrArg Subtype.val he⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem j₁ fun h => hx (h₁.injective h), hglue x hx ▸
        mem_image_of_mem j₂ fun h => inversion_zero_one_ne_zero hx (h₂.injective h)⟩
  -- the interior
  have hcov' : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ := by rw [hr₁, hr₂, hcov]
  have hI : manifoldInterior n Z = j₁ '' ({i₁ 0}ᶜ ∩ manifoldInterior n A.carrier) ∪
      j₂ '' ({i₂ 0}ᶜ ∩ manifoldInterior n B.carrier) := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · rcases hcov'.ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      exacts [.inl ⟨a, ⟨ha, (mem_manifoldInterior_iff_of_embedding hsA he₁ ha).1 hz⟩, rfl⟩,
        .inr ⟨b, ⟨hb, (mem_manifoldInterior_iff_of_embedding hsB he₂ hb).1 hz⟩, rfl⟩]
    · rintro _ (⟨a, ⟨ha, hai⟩, rfl⟩ | ⟨b, ⟨hb, hbi⟩, rfl⟩)
      exacts [(mem_manifoldInterior_iff_of_embedding hsA he₁ ha).2 hai,
        (mem_manifoldInterior_iff_of_embedding hsB he₂ hb).2 hbi]
  have := regularSpace_of_manifold hA
  have := regularSpace_of_manifold hB
  have hUo := hsA.inter (isOpen_manifoldInterior hA)
  have hVo := hsB.inter (isOpen_manifoldInterior hB)
  obtain ⟨o, ho₁, ho₂⟩ := exists_orientation_of_cover hZ
    ((isFamilyOn_localClass A.orientation hA).mono hUo inter_subset_right)
    ((isFamilyOn_localClass B.orientation hB).mono hVo inter_subset_right)
    (isOpenEmbedding_domRestrict_mono hsA he₁ hUo inter_subset_left)
    (isOpenEmbedding_domRestrict_mono hsB he₂ hVo inter_subset_left) hI
      fun ν ν' hν hν' z hz hz' => by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hmeet.subset
      ⟨image_mono inter_subset_left hz, image_mono inter_subset_left hz'⟩
    have a₁ := hν _ ⟨fun h => hx (h₁.injective h), mem_manifoldInterior_of_chart h₁ x⟩
    have a₂ := hν' _ ⟨fun h => inversion_zero_one_ne_zero hx (h₂.injective h),
      mem_manifoldInterior_of_chart h₂ _⟩
    rw [← hτ x hx] at a₂
    refine a₁.unique (((hc x hx).comp a₂).congr ?_)
    filter_upwards [(h₁.isOpenMap _ isOpen_compl_singleton).mem_nhds
      (mem_image_of_mem i₁ (show x ∈ ({0}ᶜ : Set _) from hx))]
    rintro _ ⟨y, hy, rfl⟩
    rw [comp_apply, hτ y hy, hglue y hy]
  exact ⟨⟨Z, hZ, o⟩, j₁, j₂, h₁, h₂, he₁, he₂,
    (preservesOn_iff hA hZ hsA he₁).2 fun a ha hai => ho₁ a ⟨ha, hai⟩,
    (preservesOn_iff hB hZ hsB he₂).2 fun b hb hbi => ho₂ b ⟨hb, hbi⟩, hcov', hmeet, hglue⟩

end TopManifold
