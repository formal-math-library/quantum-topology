import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Retract

/-!
# The carrier of an induced object

A morphism out of the induced object of `X` is zero as soon as it vanishes on `X`: commuting with
the half-braidings carries the summand at the unit to every other summand. Hence the induced
object itself, and not only a retract of it, is induced from `X`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s) {u : ι}
  (e : s u ≅ 𝟙_ C) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : C)

omit [Preadditive C] [MonoidalPreadditive C] [Fintype ι] in
/-- A morphism out of `(T ⊗ X) ⊗ B` is recovered from its composite with the coevaluation of
`T`. -/
private theorem eq_coevalVia_whiskerRight {T B Z : C} (ψT : T ≅ ((Tᘁ)ᘁ : C))
    (F : (T ⊗ X) ⊗ B ⟶ Z) :
    F = 𝟙 _ ⊗≫ T ◁ (coevalVia ψT ▷ (X ⊗ B) ⊗≫ (Tᘁ : C) ◁ F) ⊗≫ evalVia ψT ▷ Z ⊗≫ 𝟙 _ := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ coevalVia ψT ▷ (X ⊗ B) ⊗≫
        ((T ⊗ (Tᘁ : C)) ◁ F ≫ evalVia ψT ▷ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ coevalVia ψT ⊗≫ evalVia ψT ▷ T) ▷ (X ⊗ B) ⊗≫ F ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [evalVia_zigzag]; monoidal

variable [HasFiniteBiproducts C]

include h e in
/-- A morphism of the centre out of the induced object of `X` which vanishes on `X` is zero. -/
theorem eq_zero_of_ι_comp_eq_zero (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0)
    (Z : DrinfeldCenter C) (f : inductionObj h ψ δ X h1 hδ hδ0 ⟶ Z)
    (hf : biproduct.ι (fun i => inductionSummand X s i) u ≫ f.f = 0) : f.f = 0 := by
  classical
  refine biproduct.hom_ext' _ _ fun t => Eq.trans ?_ comp_zero.symm
  set G : ∀ l, inductionSummand X s l ⟶ Z.1 := fun l =>
    biproduct.ι (fun i => inductionSummand X s i) l ≫ f.f with hG
  have hr : ∀ (U : C) i, biproduct.ι (fun i => inductionSummand X s i) u ▷ U ≫
      biproduct.π (fun i => inductionSummand X s i) i ▷ U =
        (biproduct.ι (fun i => inductionSummand X s i) u ≫ biproduct.π _ i) ▷ U := fun U i =>
    (comp_whiskerRight _ _ _).symm
  have hrow : ∀ U, ∑ l, inductionBlock h X U u l ≫ U ◁ G l = 0 := fun U => by
    have hc := congrArg (biproduct.ι (fun i => inductionSummand X s i) u ▷ U ≫ ·) (f.comm U)
    simp only [inductionObj, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      reassoc_of% (hr U), ← MonoidalCategory.whiskerLeft_comp] at hc
    rw [Finset.sum_eq_single u (fun i _ hi => by simp [biproduct.ι_π_ne _ hi.symm])
      (by simp)] at hc
    simp only [biproduct.ι_π_self, id_whiskerRight, Category.id_comp] at hc
    refine hc.symm.trans ?_
    rw [← comp_whiskerRight_assoc, hf]
    simp
  have hincl : ∀ (U : C) b,
      h.incl (U ⊗ s t) u b ▷ X ▷ ((s t)ᘁ : C) ⊗≫ U ◁ G t = 0 := fun U b => by
    have hz := congrArg (fun m => (α_ (s u ⊗ X) _ U).inv ≫ m) (hrow U)
    have hz' := congrArg
      (fun m => (s u ⊗ X) ◁ mateIncl (ψ u) (ψ t) (h.incl (U ⊗ s t) u b) ≫ m) hz
    simp only [comp_zero, inductionBlock, strand, tensorHom_def', Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc] at hz'
    rw [Finset.sum_eq_single t (fun l _ hl => Finset.sum_eq_zero fun c _ => by
      rw [h.comp_rightDual_eq_zero ψ hl.symm
        (mateIncl (ψ u) (ψ t) (h.incl (U ⊗ s t) u b) ≫ mateProj (h.proj (U ⊗ s l) u c))]
      simp) (by simp), Finset.sum_eq_single b (fun c _ hc => by
      rw [mateIncl_comp_mateProj ψ h h1 hδ hδ0 _ _ _ (h.incl_proj _ u b c), if_neg hc.symm]
      simp) (by simp), mateIncl_comp_mateProj ψ h h1 hδ hδ0 _ _ _ (h.incl_proj _ u b b),
      if_pos rfl, one_mul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at hz'
    refine ((smul_eq_zero_iff_right (mul_ne_zero (hδ0 u) (inv_ne_zero (hδ0 t)))).1 ?_)
    refine Eq.trans ?_ hz'
    congr 1
    simp [monoidalComp]
  have hgen : ∀ (U : C) (g : s u ⟶ U ⊗ s t), g ▷ X ▷ ((s t)ᘁ : C) ⊗≫ U ◁ G t = 0 :=
    fun U g => by
    have hg : ∀ b, (g ≫ h.proj (U ⊗ s t) u b) ≫ h.incl (U ⊗ s t) u b =
        (h.exists_smul u (g ≫ h.proj (U ⊗ s t) u b)).choose • h.incl (U ⊗ s t) u b := fun b => by
      conv_lhs => rw [(h.exists_smul u (g ≫ h.proj (U ⊗ s t) u b)).choose_spec]
      simp
    rw [h.eq_sum_incl g]
    simp only [monoidalComp, hg, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Linear.smul_comp]
    refine Finset.sum_eq_zero fun b _ => ?_
    exact (congrArg _ (hincl U b)).trans (smul_zero _)
  have hF := hgen ((s t)ᘁ : C) (e.hom ≫ coevalVia (ψ t))
  have hG0 : coevalVia (ψ t) ▷ (X ⊗ ((s t)ᘁ : C)) ⊗≫ ((s t)ᘁ : C) ◁ G t = 0 := by
    calc
      _ = 𝟙 _ ⊗≫ e.inv ▷ X ▷ ((s t)ᘁ : C) ⊗≫
          ((e.hom ≫ coevalVia (ψ t)) ▷ X ▷ ((s t)ᘁ : C) ⊗≫ ((s t)ᘁ : C) ◁ G t) := by
        conv_lhs => rw [← Category.id_comp (coevalVia (ψ t)), ← e.inv_hom_id]
        monoidal
      _ = _ := by rw [hF]; simp [monoidalComp]
  change G t = 0
  rw [eq_coevalVia_whiskerRight X (ψ t) (G t), hG0]
  simp [monoidalComp]

include h e in
/-- The induced object of `X` is induced from `X`. -/
theorem isInduced_inductionObj (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0)
    (hu : δ u • leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) :
    IsInduced h e ψ δ X (inductionObj h ψ δ X h1 hδ hδ0) (unitIncl e X) (unitProj e X) where
  incl_proj := unitIncl_unitProj e X
  braiding := unitIncl_braiding_unitProj h e X ψ h1 hδ hδ0
  average_eq_id := by
    let W := inductionObj h ψ δ X h1 hδ hδ0
    let g : W ⟶ W := averageHom (X := W) (Y := W) h h1 hδ (unitProj e X ≫ unitIncl e X) - 𝟙 W
    have hg : g.f = average (X := W) (Y := W) s ψ δ (unitProj e X ≫ unitIncl e X) - 𝟙 W.1 := rfl
    refine sub_eq_zero.1 (hg.symm.trans
      (eq_zero_of_ι_comp_eq_zero h e ψ δ X h1 hδ hδ0 W g ?_))
    have havg : unitIncl e X ≫ average (X := W) (Y := W) s ψ δ (unitProj e X ≫ unitIncl e X) =
        unitIncl e X :=
      incl_comp_average (Y := W) (Z := W) h e hu
        (unitIncl_braiding_unitProj h e X ψ h1 hδ hδ0) (unitIncl e X)
    refine (congrArg (_ ≫ ·) hg).trans ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ?_))
    conv_lhs => rw [← ι_unitProj_unitIncl h e X h1]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (unitProj e X ≫ ·) havg)))).trans ?_
    exact (ι_unitProj_unitIncl h e X h1).trans (Category.comp_id _).symm

end Canon.DrinfeldCenter
