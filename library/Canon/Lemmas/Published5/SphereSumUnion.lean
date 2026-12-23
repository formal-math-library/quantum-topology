/-
Gluing along spheres and disjoint unions.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Published5.SphereSum.Balls

/-!
# Gluing two manifolds along a sphere, through their disjoint union

* `Published5.IsSphereSum.IsGluing.isSelfSum`: a manifold made of two manifolds with a ball cut out
  of each is their disjoint union with two balls cut out.
* `Published5.IsSphereSum.IsArc.union`: an arc in one of two manifolds stays one in their disjoint
  union.
-/

open CategoryTheory Set Metric
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Published5

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSphereSum

section Gluing

variable [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The image of a ball under an orientation-preserving open embedding is a ball. -/
theorem IsBall.comp {i : EuclideanSpace ℝ (Fin 3) → M₁} (h : IsBall o₁ i) {a : M₁ → M'}
    (ha : ∀ x ∈ range i, IsLocalDiffeomorphAt I₁ I' ∞ a x) (hinj : InjOn a (range i))
    (hp : ∀ x ∈ range i, o₁.PreservesAt o' a x) : IsBall o' (a ∘ i) :=
  ⟨fun x => (h.1 x).comp _ _ (ha _ ⟨x, rfl⟩),
    fun x y hxy => h.2.1 (hinj ⟨x, rfl⟩ ⟨y, rfl⟩ hxy), fun x =>
    Manifold.Orientation.PreservesAt.comp (hp _ ⟨x, rfl⟩) (h.2.2 x)
      ((ha _ ⟨x, rfl⟩).mdifferentiableAt (by simp)) ((h.1 x).mdifferentiableAt (by simp))⟩

/-- A manifold `M` made of two manifolds `M₁` and `M₂` with a ball cut out of each, glued along the
boundary spheres, is made of their disjoint union `M'` with two balls cut out. -/
theorem IsGluing.isSelfSum {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} {j₁ : M₁ → M} {j₂ : M₂ → M}
    (h : IsGluing o₁ o₂ o i₁ i₂ j₁ j₂) {a₁ : M₁ → M'} {a₂ : M₂ → M'}
    (ha₁ : IsLocalDiffeomorph I₁ I' ∞ a₁) (ha₂ : IsLocalDiffeomorph I₂ I' ∞ a₂)
    (hinj₁ : Function.Injective a₁) (hinj₂ : Function.Injective a₂) (hp₁ : o₁.Preserves o' a₁)
    (hp₂ : o₂.Preserves o' a₂) (hne : ∀ x y, a₁ x ≠ a₂ y) (hcov : range a₁ ∪ range a₂ = univ)
    {f : M' → M} (hf₁ : ∀ x, f (a₁ x) = j₁ x) (hf₂ : ∀ y, f (a₂ y) = j₂ y) :
    IsSelfSum.IsGluing o' o (a₁ ∘ i₁) (a₂ ∘ i₂) f := by
  obtain ⟨b₁, b₂, d₁, e₁, d₂, e₂, q₁, q₂, hun, hint, hj⟩ := h
  have hmem₁ : ∀ x, a₁ x ∈ ({(a₁ ∘ i₁) 0, (a₂ ∘ i₂) 0}ᶜ : Set M') ↔ x ≠ i₁ 0 := fun x => by
    simp [hinj₁.eq_iff, hne]
  have hmem₂ : ∀ y, a₂ y ∈ ({(a₁ ∘ i₁) 0, (a₂ ∘ i₂) 0}ᶜ : Set M') ↔ y ≠ i₂ 0 := fun y => by
    simp [hinj₂.eq_iff, (hne _ _).symm]
  have hcase : ∀ x, (∃ y, a₁ y = x) ∨ ∃ y, a₂ y = x := fun x =>
    (hcov ▸ mem_univ x : x ∈ range a₁ ∪ range a₂)
  have hd : ∀ x ∈ ({(a₁ ∘ i₁) 0, (a₂ ∘ i₂) 0}ᶜ : Set M'), IsLocalDiffeomorphAt I' I ∞ f x := by
    intro x hx
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase x
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (ha₁ y)
        ((funext hf₁ : f ∘ a₁ = j₁) ▸ d₁ ⟨y, (hmem₁ y).1 hx⟩)
    · exact Manifold.isLocalDiffeomorphAt_of_comp_right (ha₂ y)
        ((funext hf₂ : f ∘ a₂ = j₂) ▸ d₂ ⟨y, (hmem₂ y).1 hx⟩)
  refine ⟨b₁.comp (fun x _ => ha₁ x) hinj₁.injOn fun x _ => (hp₁ x).neg_neg,
    b₂.comp (fun x _ => ha₂ x) hinj₂.injOn fun x _ => hp₂ x, ?_, fun x => hd x x.2, ?_, ?_, ?_⟩
  · rw [disjoint_iff_forall_ne]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hne _ _
  · intro x hx
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase x
    · exact (hp₁ y).of_comp_right ((funext hf₁ : f ∘ a₁ = j₁) ▸ q₁ y ((hmem₁ y).1 hx))
        ((hd _ hx).mdifferentiableAt (by simp)) ((ha₁ y).mdifferentiableAt (by simp))
    · exact (hp₂ y).of_comp_right ((funext hf₂ : f ∘ a₂ = j₂) ▸ q₂ y ((hmem₂ y).1 hx))
        ((hd _ hx).mdifferentiableAt (by simp)) ((ha₂ y).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun m => ?_
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hun ▸ mem_univ m
    · exact ⟨a₁ x, (hmem₁ x).2 hx, hf₁ x⟩
    · exact ⟨a₂ x, (hmem₂ x).2 hx, hf₂ x⟩
  · have key : ∀ x y, x ≠ i₁ 0 → y ≠ i₂ 0 → (j₁ x = j₂ y ↔ ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧
        x = i₁ a ∧ y = i₂ (EuclideanGeometry.inversion 0 1 a)) := by
      intro x y hx hy
      constructor
      · intro hxy
        obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ : j₁ x ∈ j₁ '' (i₁ '' {0}ᶜ) :=
          hint ▸ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
        have ha0 : a ≠ 0 := ha
        refine ⟨a, ha0, e₁ hx (fun h0 => ha0 (b₁.2.1 h0)) hax.symm, e₂ hy (fun h0 => ?_) ?_⟩
        · have := b₂.2.1 h0
          exact ha0 (by simpa [EuclideanGeometry.inversion_eq_center'] using this)
        · rw [← hj a ha0, hax, hxy]
      · rintro ⟨a, ha, rfl, rfl⟩
        exact hj a ha
    intro x hx y hy
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hcase x <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcase y
    · rw [hf₁, hf₁, e₁.eq_iff ((hmem₁ x).1 hx) ((hmem₁ y).1 hy), hinj₁.eq_iff]
      simp [hne]
    · rw [hf₁, hf₂, key x y ((hmem₁ x).1 hx) ((hmem₂ y).1 hy)]
      simp [hne, (hne _ _).symm, hinj₁.eq_iff, hinj₂.eq_iff]
    · rw [hf₂, hf₁, eq_comm, key y x ((hmem₁ y).1 hy) ((hmem₂ x).1 hx)]
      simp [hne, (hne _ _).symm, hinj₁.eq_iff, hinj₂.eq_iff]
    · rw [hf₂, hf₂, e₂.eq_iff ((hmem₂ x).1 hx) ((hmem₂ y).1 hy), hinj₂.eq_iff]
      simp [(hne _ _).symm]

/-- A manifold with two balls cut out and their boundary spheres glued, carried by
diffeomorphisms. -/
theorem _root_.Published5.IsSelfSum.IsGluing.map {i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁}
    {j : M₁ → M} (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j) (b₁ : M₁ ≃ₘ^∞⟮I₁, I'⟯ M')
    (hb₁ : o₁.Preserves o' b₁) (b : M ≃ₘ^∞⟮I, I₂⟯ M₂) (hb : o.Preserves o₂ b) :
    IsSelfSum.IsGluing o' o₂ (b₁ ∘ i₁) (b₁ ∘ i₂) (b ∘ j ∘ b₁.symm) := by
  obtain ⟨c₁, c₂, hdis, hd, hp, hsurj, hj⟩ := h
  have hmem : ∀ x, b₁ x ∈ ({(b₁ ∘ i₁) 0, (b₁ ∘ i₂) 0}ᶜ : Set M') ↔
      x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁) := fun x => by simp
  have hf : ∀ x, (b ∘ j ∘ b₁.symm) (b₁ x) = b (j x) := fun x => by simp
  have hs₁ : ∀ y, ∃ x, b₁ x = y := b₁.surjective
  have hs : ∀ y, ∃ x, b x = y := b.surjective
  have hd' : ∀ x ∈ ({i₁ 0, i₂ 0}ᶜ : Set M₁),
      IsLocalDiffeomorphAt I₁ I₂ ∞ ((b ∘ j ∘ b₁.symm) ∘ b₁) x := fun x hx => by
    rw [show (b ∘ j ∘ b₁.symm) ∘ b₁ = b ∘ j from funext hf]
    exact (hd ⟨x, hx⟩).comp _ _ (b.isLocalDiffeomorph _)
  have hl : ∀ x, IsLocalDiffeomorphAt I₁ I' ∞ b₁ x := b₁.isLocalDiffeomorph
  refine ⟨c₁.comp (fun x _ => hl x) b₁.injective.injOn fun x _ => (hb₁ x).neg_neg,
    c₂.comp (fun x _ => hl x) b₁.injective.injOn fun x _ => hb₁ x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff b₁.injective).2 hdis
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := hs₁ x
    show IsLocalDiffeomorphAt I' I₂ ∞ (b ∘ j ∘ b₁.symm) (b₁ x)
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (b₁.isLocalDiffeomorph x)
      (hd' x ((hmem x).1 hx))
  · intro x hx
    obtain ⟨x, rfl⟩ := hs₁ x
    have hx' := (hmem x).1 hx
    refine (hb₁ x).of_comp_right ?_ ((Manifold.isLocalDiffeomorphAt_of_comp_right
      (b₁.isLocalDiffeomorph x) (hd' x hx')).mdifferentiableAt (by simp))
      (b₁.mdifferentiable (by simp) x)
    rw [show (b ∘ j ∘ b₁.symm) ∘ b₁ = b ∘ j from funext hf]
    exact (hb _).comp (hp x hx') (b.mdifferentiable (by simp) _) ((hd ⟨x, hx'⟩).mdifferentiableAt
      (by simp))
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨y, rfl⟩ := hs y
    obtain ⟨x, hx, rfl⟩ := hsurj ▸ mem_univ y
    exact ⟨b₁ x, (hmem x).2 hx, hf x⟩
  · intro x hx y hy
    obtain ⟨x, rfl⟩ := hs₁ x
    obtain ⟨y, rfl⟩ := hs₁ y
    have he : ∀ u v, b₁ u = b₁ v ↔ u = v := fun u v => b₁.injective.eq_iff
    rw [hf, hf, show b (j x) = b (j y) ↔ j x = j y from b.injective.eq_iff,
      hj x ((hmem x).1 hx) y ((hmem y).1 hy)]
    simp only [Function.comp_apply, he]

end Gluing

/-! ### Figures -/

section Figure

variable {C : Type*} [Category C]

/-- An arc in one of two manifolds is an arc in their disjoint union. -/
theorem IsArc.union {i : EuclideanSpace ℝ (Fin 3) → M₁} (hi : IsLocalDiffeomorph (𝓡 3) I₁ ∞ i)
    {F₁ : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((RibbonGraphB.unitSquare → M₁) × Arrow C)}
    {F₂ : Set (Σ x : M₂, TangentSpace I₂ x × TangentSpace I₂ x × C) ×
      Set ((RibbonGraphB.unitSquare → M₂) × Arrow C)} {X : Option C}
    {p v : EuclideanSpace ℝ (Fin 3)} (h : IsArc i F₁ X p v) {a₁ : M₁ → M'}
    (ha₁ : IsLocalDiffeomorph I₁ I' ∞ a₁) (hinj : Function.Injective a₁) {a₂ : M₂ → M'}
    (hne : ∀ x y, a₁ x ≠ a₂ y)
    {F' : Set (Σ x : M', TangentSpace I' x × TangentSpace I' x × C) ×
      Set ((RibbonGraphB.unitSquare → M') × Arrow C)}
    (h₁ : F'.1 = move I' I₁ a₁ F₁.1 ∪ move I' I₂ a₂ F₂.1)
    (h₂ : F'.2 = (fun w => (a₁ ∘ w.1, w.2)) '' F₁.2 ∪ (fun w => (a₂ ∘ w.1, w.2)) '' F₂.2) :
    IsArc (a₁ ∘ i) F' X p v := by
  have e : F' = outside I' F₁ ∅ a₁ ⊔ outside I' F₂ ∅ a₂ :=
    Prod.ext (h₁.trans (by simp [outside])) (h₂.trans (by simp [outside]))
  rw [e]
  refine h.embedding hi ha₁ hinj (disjoint_left.2 ?_)
  rintro _ (⟨_, ⟨z, -, rfl⟩, rfl⟩ | hx) ⟨x, hxz⟩
  · exact hne _ _ hxz
  · obtain ⟨_, ⟨w, -, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hx
    exact hne _ _ hxz

/-- The part of a figure of a disjoint union outside two sets, one in each piece. -/
theorem outside_union {a₁ : M₁ → M'} {a₂ : M₂ → M'} (ha₁ : MDifferentiable I₁ I' a₁)
    (ha₂ : MDifferentiable I₂ I' a₂) (hinj₁ : Function.Injective a₁) (hinj₂ : Function.Injective a₂)
    (hne : ∀ x y, a₁ x ≠ a₂ y)
    {F₁ : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((RibbonGraphB.unitSquare → M₁) × Arrow C)}
    {F₂ : Set (Σ x : M₂, TangentSpace I₂ x × TangentSpace I₂ x × C) ×
      Set ((RibbonGraphB.unitSquare → M₂) × Arrow C)}
    {F' : Set (Σ x : M', TangentSpace I' x × TangentSpace I' x × C) ×
      Set ((RibbonGraphB.unitSquare → M') × Arrow C)}
    (h₁ : F'.1 = move I' I₁ a₁ F₁.1 ∪ move I' I₂ a₂ F₂.1)
    (h₂ : F'.2 = (fun w => (a₁ ∘ w.1, w.2)) '' F₁.2 ∪ (fun w => (a₂ ∘ w.1, w.2)) '' F₂.2)
    {K₁ : Set M₁} {K₂ : Set M₂} {f : M' → M} (hf₁ : ∀ x ∉ K₁, MDifferentiableAt I' I f (a₁ x))
    (hf₂ : ∀ x ∉ K₂, MDifferentiableAt I' I f (a₂ x)) :
    outside I F' (a₁ '' K₁ ∪ a₂ '' K₂) f =
      outside I F₁ K₁ (f ∘ a₁) ⊔ outside I F₂ K₂ (f ∘ a₂) := by
  have hK₁ : ∀ x, a₁ x ∈ a₁ '' K₁ ∪ a₂ '' K₂ ↔ x ∈ K₁ := fun x => by
    simp [hinj₁.eq_iff, (hne _ _).symm]
  have hK₂ : ∀ x, a₂ x ∈ a₁ '' K₁ ∪ a₂ '' K₂ ↔ x ∈ K₂ := fun x => by
    simp [hinj₂.eq_iff, hne]
  refine Prod.ext ?_ ?_
  · have e : {z ∈ F'.1 | z.1 ∉ a₁ '' K₁ ∪ a₂ '' K₂} = move I' I₁ a₁ {z ∈ F₁.1 | z.1 ∉ K₁} ∪
        move I' I₂ a₂ {z ∈ F₂.1 | z.1 ∉ K₂} := by
      ext z
      constructor
      · rintro ⟨hz, hzK⟩
        rw [h₁] at hz
        obtain ⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩ := hz
        · exact Or.inl ⟨z₀, ⟨hz₀, fun h => hzK ((hK₁ _).2 h)⟩, rfl⟩
        · exact Or.inr ⟨z₀, ⟨hz₀, fun h => hzK ((hK₂ _).2 h)⟩, rfl⟩
      · rintro (⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩ | ⟨z₀, ⟨hz₀, hz₀K⟩, rfl⟩)
        · exact ⟨h₁ ▸ Or.inl ⟨z₀, hz₀, rfl⟩, fun h => hz₀K ((hK₁ _).1 h)⟩
        · exact ⟨h₁ ▸ Or.inr ⟨z₀, hz₀, rfl⟩, fun h => hz₀K ((hK₂ _).1 h)⟩
    show move I I' f {z ∈ F'.1 | z.1 ∉ a₁ '' K₁ ∪ a₂ '' K₂} = move I I₁ (f ∘ a₁) _ ∪
      move I I₂ (f ∘ a₂) _
    rw [e, ← move_move (fun _ _ => ha₁ _) fun z hz => hf₁ _ hz.2,
      ← move_move (fun _ _ => ha₂ _) fun z hz => hf₂ _ hz.2]
    exact image_union _ _ _
  · have e : {w ∈ F'.2 | Disjoint (range w.1) (a₁ '' K₁ ∪ a₂ '' K₂)} =
        (fun w => (a₁ ∘ w.1, w.2)) '' {w ∈ F₁.2 | Disjoint (range w.1) K₁} ∪
          (fun w => (a₂ ∘ w.1, w.2)) '' {w ∈ F₂.2 | Disjoint (range w.1) K₂} := by
      have d₁ : ∀ w : RibbonGraphB.unitSquare → M₁,
          Disjoint (range (a₁ ∘ w)) (a₁ '' K₁ ∪ a₂ '' K₂) ↔ Disjoint (range w) K₁ := fun w => by
        simp only [disjoint_left, forall_mem_range, Function.comp_apply, hK₁]
      have d₂ : ∀ w : RibbonGraphB.unitSquare → M₂,
          Disjoint (range (a₂ ∘ w)) (a₁ '' K₁ ∪ a₂ '' K₂) ↔ Disjoint (range w) K₂ := fun w => by
        simp only [disjoint_left, forall_mem_range, Function.comp_apply, hK₂]
      ext w
      constructor
      · rintro ⟨hw, hwK⟩
        rw [h₂] at hw
        obtain ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩ := hw
        · exact Or.inl ⟨w₀, ⟨hw₀, (d₁ _).1 hwK⟩, rfl⟩
        · exact Or.inr ⟨w₀, ⟨hw₀, (d₂ _).1 hwK⟩, rfl⟩
      · rintro (⟨w₀, ⟨hw₀, hw₀K⟩, rfl⟩ | ⟨w₀, ⟨hw₀, hw₀K⟩, rfl⟩)
        · exact ⟨h₂ ▸ Or.inl ⟨w₀, hw₀, rfl⟩, (d₁ _).2 hw₀K⟩
        · exact ⟨h₂ ▸ Or.inr ⟨w₀, hw₀, rfl⟩, (d₂ _).2 hw₀K⟩
    show (fun w => (f ∘ w.1, w.2)) '' {w ∈ F'.2 | Disjoint (range w.1) (a₁ '' K₁ ∪ a₂ '' K₂)} = _
    rw [e, image_union, image_image, image_image]
    rfl

end Figure

end IsSphereSum

end Published5
