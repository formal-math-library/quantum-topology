import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Cones of the unit of a functor

Let the arrows from values of a functor `H` to `H E` be represented by an object `A`.  Then `E` has
a canonical arrow to `A`; its cone is a cone of the unit of `H` at `E`.  For pullback of sheaves and
the unit sheaf it measures how far the unit sheaf is from its direct image.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsUnitCone`: cones of the unit.
* `SatakeTheory.MainEquivalence.IsUnitCone.push`: composites with fully faithful functors.
* `SatakeTheory.MainEquivalence.IsUnitCone.map`: base change.
* `SatakeTheory.MainEquivalence.IsUnitCone.nonempty_iso_of_value`: descent of isomorphisms.
-/

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `K` is a *cone of the unit* of a functor `H` at `E` if `E` has an arrow with cone `K` to the
object that represents arrows from the values of `H` to `H.obj E`. -/
def IsUnitCone (H : C ⥤ D) (E K : C) : Prop :=
  ∃ (A : C) (ε : H.obj A ⟶ H.obj E) (u : E ⟶ A) (g : A ⟶ K) (d : K ⟶ E⟦(1 : ℤ)⟧),
    (∀ N, Function.Bijective fun f : N ⟶ A => H.map f ≫ ε) ∧ H.map u ≫ ε = 𝟙 _ ∧
      Triangle.mk u g d ∈ distTriang C

namespace IsUnitCone

variable {H : C ⥤ D} {E K : C}

/-- Isomorphic objects are cones of the unit. -/
theorem of_iso (h : IsUnitCone H E K) {K' : C} (e : K ≅ K') : IsUnitCone H E K' := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  have h₂ : g ≫ e.hom ≫ e.inv = g := by simp
  refine ⟨A, ε, u, g ≫ e.hom, e.inv ≫ d, hε, hu, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((Category.assoc _ _ _).trans h₂).trans (Category.id_comp _).symm
  · exact (congrArg _ ((shiftFunctor C (1 : ℤ)).map_id E)).trans (Category.comp_id _)

/-- The cone depends on the object up to isomorphism. -/
theorem of_iso_left (h : IsUnitCone H E K) {E' : C} (e : E ≅ E') :
    IsUnitCone H E' K := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  have h₁ : (e.inv ≫ u) ≫ 𝟙 A = e.inv ≫ u := Category.comp_id _
  have h₃ : (d ≫ e.hom⟦(1 : ℤ)⟧' ) ≫ e.inv⟦(1 : ℤ)⟧' = 𝟙 K ≫ d := by simp [← Functor.map_comp]
  refine ⟨A, ε ≫ H.map e.hom, e.inv ≫ u, g, d ≫ e.hom⟦(1 : ℤ)⟧' , fun N => ?_, ?_,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) h₁
      ((Category.comp_id _).trans (Category.id_comp _).symm) h₃)⟩
  · simp_rw [← Category.assoc]
    exact ((H.mapIso e).homToEquiv (Z := H.obj N)).bijective.comp (hε N)
  · rw [H.map_comp, Category.assoc, ← Category.assoc (H.map u), hu, Category.id_comp,
      ← H.map_comp, e.inv_hom_id, H.map_id]

/-- Cones of the unit are unique. -/
theorem nonempty_iso (h : IsUnitCone H E K) {K' : C} (h' : IsUnitCone H E K') :
    Nonempty (K ≅ K') := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  obtain ⟨A', ε', u', g', d', hε', hu', hT'⟩ := h'
  obtain ⟨f, hf⟩ := (hε' A).2 ε
  obtain ⟨f', hf'⟩ := (hε A').2 ε'
  simp only at hf hf'
  let i : A ≅ A' := ⟨f, f', (hε A).1 (by simp [hf, hf']), (hε' A').1 (by simp [hf, hf'])⟩
  have hi : u ≫ i.hom = 𝟙 E ≫ u' := (hε' E).1 (by simp [i, hf, hu, hu'])
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hT hT' (Iso.refl E) i hi)⟩

/-- A functor that is bijective on arrows to `E` has the cone zero. -/
theorem isZero (h : IsUnitCone H E K)
    (hE : ∀ N, Function.Bijective (H.map : (N ⟶ E) → (H.obj N ⟶ H.obj E))) : IsZero K := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  obtain ⟨v, hv⟩ := (hE A).2 ε
  have : IsIso u := ⟨v, (hE E).1 (by simp [hv, hu]), (hε A).1 (by simp [hv, hu])⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).2 this

/-- The cone does not see a functor that is bijective on arrows to `H.obj E`. -/
theorem comp_iff (W : D ⥤ D') (hW : ∀ N, Function.Bijective
    (W.map : (H.obj N ⟶ H.obj E) → (W.obj (H.obj N) ⟶ W.obj (H.obj E)))) :
    IsUnitCone (H ⋙ W) E K ↔ IsUnitCone H E K := by
  have key (A : C) (ε : H.obj A ⟶ H.obj E) :
      (∀ N, Function.Bijective fun f : N ⟶ A => (H ⋙ W).map f ≫ W.map ε) ↔
        ∀ N, Function.Bijective fun f : N ⟶ A => H.map f ≫ ε :=
    forall_congr' fun N => by
      rw [← Function.Bijective.of_comp_iff' (hW N)]
      exact iff_of_eq (congrArg _ (funext fun f => (W.map_comp _ _).symm))
  constructor
  · rintro ⟨A, ε, u, g, d, hε, hu, hT⟩
    obtain ⟨ε, rfl⟩ := (hW A).2 ε
    exact ⟨A, ε, u, g, d, (key A ε).1 hε, (hW E).1 (by simpa using hu), hT⟩
  · rintro ⟨A, ε, u, g, d, hε, hu, hT⟩
    exact ⟨A, W.map ε, u, g, d, (key A ε).2 hε, by simp [← W.map_comp, hu], hT⟩

/-- The cone depends on the functor up to isomorphism. -/
theorem of_natIso {H' : C ⥤ D} (h : IsUnitCone H E K) (e : H ≅ H') : IsUnitCone H' E K := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  refine ⟨A, e.inv.app A ≫ ε ≫ e.hom.app E, u, g, d, fun N => ?_, ?_, hT⟩
  · have : (fun f : N ⟶ A => H'.map f ≫ e.inv.app A ≫ ε ≫ e.hom.app E) =
        (fun a => e.inv.app N ≫ a ≫ e.hom.app E) ∘ fun f => H.map f ≫ ε := by
      ext f
      simp
    rw [this]
    exact ((e.app N).homCongr (e.app E)).bijective.comp (hε N)
  · rw [← Category.assoc, e.inv.naturality, Category.assoc, reassoc_of% hu, e.inv_hom_id_app]

/-- **An object with the value of `E`** and no arrows to the cone is isomorphic to `E`. -/
theorem nonempty_iso_of_value (h : IsUnitCone H E K) [H.ReflectsIsomorphisms] {L : C}
    (φ : H.obj L ≅ H.obj E) (hL : ∀ f : L ⟶ K, f = 0) : Nonempty (L ≅ E) := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  obtain ⟨f, hf⟩ := (hε L).2 φ.hom
  obtain ⟨v, hv⟩ : ∃ v : L ⟶ E, f = v ≫ u := Triangle.coyoneda_exact₂ _ hT f (hL _)
  have hv' : H.map v = φ.hom := by
    simp [← hf, hv, hu]
  have : IsIso (H.map v) := hv' ▸ inferInstance
  have := isIso_of_reflects_iso v H
  exact ⟨asIso v⟩

section

variable {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

/-- **The cone of the unit of a composite** with a fully faithful functor is the direct image. -/
theorem push {P : B ⥤ C} {R : C ⥤ B} (adj : P ⊣ R) [P.Full] [P.Faithful] [P.CommShift ℤ]
    [P.IsTriangulated] {E : B} {K : C} (h : IsUnitCone H (P.obj E) K) :
    IsUnitCone (P ⋙ H) E (R.obj K) := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  let i : E ≅ R.obj (P.obj E) := asIso (adj.unit.app E)
  have h₃ : (R.map d ≫ (R.commShiftIso (1 : ℤ)).hom.app (P.obj E)) ≫ i.inv⟦(1 : ℤ)⟧' ≫
      i.hom⟦(1 : ℤ)⟧' = R.map d ≫ (R.commShiftIso (1 : ℤ)).hom.app (P.obj E) := by
    rw [← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine ⟨R.obj A, H.map (adj.counit.app A) ≫ ε, i.hom ≫ R.map u, R.map g,
    (R.map d ≫ (R.commShiftIso (1 : ℤ)).hom.app (P.obj E)) ≫ i.inv⟦(1 : ℤ)⟧' , fun N => ?_, ?_,
    isomorphic_distinguished _ (R.map_distinguished _ hT) _
      (Triangle.isoMk _ _ i (Iso.refl _) (Iso.refl _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        (((Category.assoc _ _ _).trans h₃).trans (Category.id_comp _).symm))⟩
  · have : (fun f : N ⟶ R.obj A => (P ⋙ H).map f ≫ H.map (adj.counit.app A) ≫ ε) =
        (fun f => H.map f ≫ ε) ∘ (adj.homEquiv N A).symm := funext fun f => by
      rw [Function.comp_apply, adj.homEquiv_counit, H.map_comp, Category.assoc]
      rfl
    rw [this]
    exact (hε (P.obj N)).comp (adj.homEquiv N A).symm.bijective
  · have h₁ : P.map (i.hom ≫ R.map u) ≫ adj.counit.app A = u := by simp [i]
    change H.map (P.map _) ≫ _ = _
    rw [← Category.assoc, ← H.map_comp, h₁, hu]
    rfl

variable {T : C ⥤ B} [T.CommShift ℤ] [T.IsTriangulated] {S : D ⥤ D'} {H' : B ⥤ D'}

/-- **Base change** of cones of the unit. -/
theorem map (h : IsUnitCone H E K) (e : H ⋙ S ≅ T ⋙ H')
    (he : ∀ {A : C} {ε : H.obj A ⟶ H.obj E},
      (∀ N, Function.Bijective fun f : N ⟶ A => H.map f ≫ ε) → ∀ N,
        Function.Bijective fun f : N ⟶ T.obj A => H'.map f ≫ e.inv.app A ≫ S.map ε ≫ e.hom.app E) :
    IsUnitCone H' (T.obj E) (T.obj K) := by
  obtain ⟨A, ε, u, g, d, hε, hu, hT⟩ := h
  refine ⟨T.obj A, _, T.map u, T.map g, _, he hε, ?_, T.map_distinguished _ hT⟩
  change (T ⋙ H').map u ≫ _ = _
  rw [← Category.assoc, e.inv.naturality, Category.assoc]
  change e.inv.app E ≫ S.map (H.map u) ≫ S.map ε ≫ _ = _
  rw [← S.map_comp_assoc, hu, S.map_id, Category.id_comp, e.inv_hom_id_app]
  rfl

/-- Cones of the unit do not see equivalences. -/
theorem map_equivalence [T.IsEquivalence] [S.Full] [S.Faithful] (h : IsUnitCone H E K)
    (e : H ⋙ S ≅ T ⋙ H') : IsUnitCone H' (T.obj E) (T.obj K) := by
  have h' : IsUnitCone (T ⋙ H') E K :=
    ((comp_iff S fun _ => ⟨S.map_injective, S.map_surjective⟩).2 h).of_natIso e
  refine h'.map (S := 𝟭 D') (Functor.rightUnitor _) fun {A ε} hε N => ?_
  let i := T.objObjPreimageIso N
  let j : (T.objPreimage N ⟶ A) ≃ (N ⟶ T.obj A) :=
    (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans (i.homCongr (Iso.refl _))
  rw [← Function.Bijective.of_comp_iff _ j.bijective]
  refine Eq.mp (congrArg _ (funext fun f => ?_))
    (((H'.mapIso i).homCongr (Iso.refl _)).bijective.comp (hε (T.objPreimage N)))
  simp [j, Functor.FullyFaithful.homEquiv]

end

end IsUnitCone

end SatakeTheory.MainEquivalence
