import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Paths in a fibred family along a homotopy of the base

A family over `B` is a subcomplex of `B ⊗ V`, fibred over `B` by the projection. Its base change
along `f` is its preimage along `f ▷ V`. For a homotopy in the base of a fibred family, the paths
of the family over it form a span of trivial fibrations between the two base changes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

variable {A B V : SSet.{u}}

/-- A lifting property against the projection of a family passes to its base changes. -/
theorem hasLiftingProperty_preimage (G : (B ⊗ V).Subcomplex) (f : A ⟶ B) {K K' : SSet.{u}}
    (j : K' ⟶ K) [HasLiftingProperty j (G.ι ≫ fst B V)] :
    HasLiftingProperty j ((G.preimage (f ▷ V)).ι ≫ fst A V) := by
  refine ⟨fun {top σ} sq => ?_⟩
  have htop : SSet.Subcomplex.range (top ≫ (G.preimage (f ▷ V)).ι ≫ f ▷ V) ≤ G := by
    rintro n _ ⟨z, rfl⟩
    exact (top.app n z).2
  let top' : K' ⟶ (G : SSet.{u}) := SSet.Subcomplex.lift _ htop
  have sq' : CommSq top' j (G.ι ≫ fst B V) (σ ≫ f) := ⟨by
    simp only [top', SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    rw [reassoc_of% sq.w]⟩
  let l : K ⟶ A ⊗ V := lift σ (sq'.lift ≫ G.ι ≫ snd B V)
  have hl : l ≫ f ▷ V = sq'.lift ≫ G.ι := by
    ext1
    · simp [l, sq'.fac_right]
    · simp [l]
  have hlG : SSet.Subcomplex.range l ≤ G.preimage (f ▷ V) := by
    rintro n _ ⟨z, rfl⟩
    change (l ≫ f ▷ V).app n z ∈ G.obj n
    rw [hl]
    exact (sq'.lift.app n z).2
  refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift l hlG, ?_, ?_⟩
  · rw [← cancel_mono (G.preimage (f ▷ V)).ι, Category.assoc, SSet.Subcomplex.lift_ι]
    ext1
    · simpa [l] using sq.w.symm
    · simp only [l, comp_lift, lift_snd, sq'.fac_left_assoc, top', SSet.Subcomplex.lift_ι_assoc,
        Category.assoc, whiskerRight_snd]
  · simp [l]

/-- A base change of a fibred family is fibred. -/
theorem fibration_preimage (G : (B ⊗ V).Subcomplex) (f : A ⟶ B) [Fibration (G.ι ≫ fst B V)] :
    Fibration ((G.preimage (f ▷ V)).ι ≫ fst A V) :=
  (SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ j hj => by
    have := (SSet.modelCategoryQuillen.fibration_iff (G.ι ≫ fst B V)).1 inferInstance j hj
    exact hasLiftingProperty_preimage G f j

/-- The base change of a family along the identity is the family. -/
theorem preimage_id_whiskerRight (G : (B ⊗ V).Subcomplex) : G.preimage (𝟙 B ▷ V) = G := by
  rw [id_whiskerRight, SSet.Subcomplex.preimage_id]

/-- Base changes of a family compose. -/
theorem preimage_comp_whiskerRight {C : SSet.{u}} (G : (B ⊗ V).Subcomplex) (f : A ⟶ B)
    (g : C ⟶ A) : G.preimage ((g ≫ f) ▷ V) = (G.preimage (f ▷ V)).preimage (g ▷ V) := by
  rw [comp_whiskerRight, SSet.Subcomplex.preimage_comp]

/-- **The paths over a homotopy of the base join the two base changes of a fibred family by
trivial fibrations.** -/
theorem exists_span_of_homotopy (H : A ⊗ Δ[1] ⟶ B) (G : (B ⊗ V).Subcomplex)
    [Fibration (G.ι ≫ fst B V)] {f₀ f₁ : A ⟶ B} (h₀ : SSet.ι₀ ≫ H = f₀)
    (h₁ : SSet.ι₁ ≫ H = f₁) :
    ∃ (Z : SSet.{u}) (a : Z ⟶ (G.preimage (f₀ ▷ V) : SSet.{u}))
      (b : Z ⟶ (G.preimage (f₁ ▷ V) : SSet.{u})),
      (MorphismProperty.monomorphisms SSet.{u}).rlp a ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp b ∧
        a ≫ (G.preimage (f₀ ▷ V)).ι ≫ fst A V = b ≫ (G.preimage (f₁ ▷ V)).ι ≫ fst A V := by
  subst h₀ h₁
  let P : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj V
  let ev : (A ⊗ P) ⊗ Δ[1] ⟶ B ⊗ V :=
    lift (fst A P ▷ Δ[1] ≫ H)
      (snd A P ▷ Δ[1] ≫ (β_ P (Δ[1] : SSet.{u})).hom ≫ (ihom.ev (Δ[1] : SSet.{u})).app V)
  let Z : (A ⊗ P).Subcomplex :=
    { obj := fun n => {z | ∀ (m : SimplexCategoryᵒᵖ) (θ : n ⟶ m) (t : (Δ[1] : SSet.{u}).obj m),
        ev.app m ((A ⊗ P).map θ z, t) ∈ G.obj m}
      map := fun {n n'} τ z hz m θ t => by
        rw [← Functor.map_comp_apply]
        exact hz m (τ ≫ θ) t }
  have hZ : ∀ {K : SSet.{u}} {φ : K ⟶ A ⊗ P},
      SSet.Subcomplex.range (φ ▷ Δ[1] ≫ ev) ≤ G → SSet.Subcomplex.range φ ≤ Z := by
    intro K φ hφ n _ ⟨x, hx⟩ m θ t
    subst hx
    rw [← NatTrans.naturality_apply φ θ x]
    exact hφ m ⟨(K.map θ x, t), rfl⟩
  have hZev : SSet.Subcomplex.range (Z.ι ▷ Δ[1] ≫ ev) ≤ G := by
    rintro n _ ⟨⟨⟨z, hz⟩, t⟩, rfl⟩
    have := hz n (𝟙 n) t
    rwa [Functor.map_id_apply] at this
  -- evaluation at an end
  let e (v : Fin 2) {K : SSet.{u}} : K ⟶ K ⊗ Δ[1] :=
    lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
  let c (v : Fin 2) : (Z : SSet.{u}) ⟶ A ⊗ V :=
    lift (Z.ι ≫ fst A P) (e v ≫ Z.ι ▷ Δ[1] ≫ ev ≫ snd B V)
  have hc : ∀ v, c v ≫ (e v ≫ H) ▷ V = e v ≫ Z.ι ▷ Δ[1] ≫ ev := by
    intro v
    ext1
    · simp only [c, Category.assoc, whiskerRight_fst, lift_fst_assoc, ev, lift_fst]
      simp only [e, reassoc_of% HigherCat.lift_id_const_whiskerRight]
    · simp [c]
  have hcG : ∀ v, SSet.Subcomplex.range (c v) ≤ G.preimage ((e v ≫ H) ▷ V) := by
    rintro v n _ ⟨z, rfl⟩
    change (c v ≫ (e v ≫ H) ▷ V).app n z ∈ G.obj n
    rw [hc]
    exact hZev n ⟨(e v).app n z, rfl⟩
  have main : ∀ v, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.Subcomplex.lift (c v) (hcG v)) := by
    intro v K' K j hj
    refine ⟨fun {top l} sq => ?_⟩
    have : Mono j := hj
    let α : K ⟶ A := l ≫ (G.preimage ((e v ≫ H) ▷ V)).ι ≫ fst A V
    have htl : top ≫ c v = j ≫ l ≫ (G.preimage ((e v ≫ H) ▷ V)).ι := by
      rw [← Category.assoc j, ← sq.w, Category.assoc, SSet.Subcomplex.lift_ι]
    have hjα : j ≫ α = top ≫ Z.ι ≫ fst A P := by
      have := congrArg (· ≫ fst A V) htl
      simp only [c, Category.assoc, lift_fst] at this
      simp only [α]
      exact this.symm
    have htG : SSet.Subcomplex.range ((top ≫ Z.ι) ▷ Δ[1] ≫ ev) ≤ G := by
      rw [comp_whiskerRight_assoc]
      exact (Subfunctor.range_comp_le _ _).trans hZev
    let top' : K' ⊗ Δ[1] ⟶ (G : SSet.{u}) := SSet.Subcomplex.lift _ htG
    have hlG : SSet.Subcomplex.range
        (l ≫ (G.preimage ((e v ≫ H) ▷ V)).ι ≫ (e v ≫ H) ▷ V) ≤ G := by
      rintro n _ ⟨z, rfl⟩
      exact (l.app n z).2
    let l' : K ⟶ (G : SSet.{u}) := SSet.Subcomplex.lift _ hlG
    obtain ⟨L, hLB, hLtop, hLl⟩ := HigherCat.exists_lift_cylinder_of_mono j
      (p := G.ι ≫ fst B V) (α ▷ Δ[1] ≫ H) top' v l' (by
        simp only [top', SSet.Subcomplex.lift_ι_assoc, Category.assoc, ev, lift_fst]
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hjα, Category.assoc]) (by
        simp only [l', SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
        rw [← reassoc_of% HigherCat.lift_id_const_whiskerRight α v]
        simp only [α, e, Category.assoc]) (by
        rw [← cancel_mono G.ι]
        simp only [l', top', Category.assoc, SSet.Subcomplex.lift_ι]
        rw [← reassoc_of% htl, hc]
        simp only [e, ← reassoc_of% HigherCat.lift_id_const_whiskerRight, Category.assoc])
    let γ : K ⟶ P :=
      curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ L ≫ G.ι ≫ snd B V)
    have hφ : lift α γ ▷ Δ[1] ≫ ev = L ≫ G.ι := by
      ext1
      · simp only [ev, Category.assoc, lift_fst]
        rw [← comp_whiskerRight_assoc, lift_fst, hLB]
      · simp only [ev, Category.assoc, lift_snd]
        rw [← comp_whiskerRight_assoc, lift_snd, BraidedCategory.braiding_naturality_left_assoc,
          ← uncurry_eq, uncurry_curry, SymmetricCategory.symmetry_assoc]
    have hγ : j ≫ γ = top ≫ Z.ι ≫ snd A P := by
      apply uncurry_injective
      simp only [γ, uncurry_natural_left, uncurry_curry]
      rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hLtop]
      simp only [top', SSet.Subcomplex.lift_ι_assoc, Category.assoc, ev, lift_snd, uncurry_eq]
      rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
        SymmetricCategory.symmetry_assoc]
      simp
    have hφZ : SSet.Subcomplex.range (lift α γ) ≤ Z := hZ (by
      rw [hφ]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι]))
    refine CommSq.HasLift.mk' ⟨SSet.Subcomplex.lift (lift α γ) hφZ, ?_, ?_⟩
    · rw [← cancel_mono Z.ι, Category.assoc, SSet.Subcomplex.lift_ι]
      ext1
      · simpa using hjα
      · simpa using hγ
    · rw [← cancel_mono (G.preimage ((e v ≫ H) ▷ V)).ι, Category.assoc,
        SSet.Subcomplex.lift_ι]
      ext1
      · simp [c, α]
      · simp only [c, Category.assoc, lift_snd]
        have h : SSet.Subcomplex.lift (lift α γ) hφZ ≫ e v ≫ Z.ι ▷ Δ[1] ≫ ev =
            e v ≫ lift α γ ▷ Δ[1] ≫ ev := by
          simp only [e, reassoc_of% HigherCat.lift_id_const_whiskerRight]
          rw [← comp_whiskerRight_assoc, SSet.Subcomplex.lift_ι]
        rw [reassoc_of% h, reassoc_of% hφ]
        simp only [e, reassoc_of% hLl, l', SSet.Subcomplex.lift_ι_assoc, Category.assoc,
          whiskerRight_snd]
  exact ⟨Z, _, _, main 0, main 1, (SSet.Subcomplex.lift_ι_assoc _ _ _).trans
    ((lift_fst _ _).trans ((lift_fst _ _).symm.trans
      (SSet.Subcomplex.lift_ι_assoc _ _ _).symm))⟩

/-- Spans of trivial fibrations over a base compose. -/
theorem exists_span_comp {S Y₀ Y₁ Y₂ Z Z' : SSet.{u}} {p₀ : Y₀ ⟶ S} {p₁ : Y₁ ⟶ S}
    {p₂ : Y₂ ⟶ S} (a : Z ⟶ Y₀) (b : Z ⟶ Y₁) (a' : Z' ⟶ Y₂) (b' : Z' ⟶ Y₁)
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
    (hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b)
    (ha' : (MorphismProperty.monomorphisms SSet.{u}).rlp a')
    (hb' : (MorphismProperty.monomorphisms SSet.{u}).rlp b')
    (h : a ≫ p₀ = b ≫ p₁) (h' : a' ≫ p₂ = b' ≫ p₁) :
    ∃ (W : SSet.{u}) (c : W ⟶ Y₀) (d : W ⟶ Y₂),
      (MorphismProperty.monomorphisms SSet.{u}).rlp c ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp d ∧ c ≫ p₀ = d ≫ p₂ := by
  refine ⟨pullback b b', pullback.fst b b' ≫ a, pullback.snd b b' ≫ a',
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback b b').flip hb') ha,
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback b b') hb) ha', ?_⟩
  rw [Category.assoc, Category.assoc, h, h', pullback.condition_assoc]

end TangleGeneral
