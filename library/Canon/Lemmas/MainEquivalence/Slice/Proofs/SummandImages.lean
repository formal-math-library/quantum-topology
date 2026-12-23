import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ClosedFibres
import Canon.Lemmas.MainEquivalence.ConstantRank.UpToTorsion
import Canon.Lemmas.MainEquivalence.Slice.LocalisedSummand
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Direct images of summands of localisations

Let `p : C ⥤ D` and `e : D ⥤ E` be triangulated functors that preserve coproducts, `R` a noetherian
ring which acts on `C`, and `O` a compact object of `D`.  The functor `e` is bijective at a closed
point of `R` on the maps from `O` to the direct image of an object if this object is a summand of a
localisation, and if `e` is bijective on the maps to the direct image of the cone of a scalar.  Then
it is bijective up to torsion.

## Main results

* `SatakeTheory.MainEquivalence.isBijectiveAt_of_images`: bijectivity at a closed point.
* `SatakeTheory.MainEquivalence.isBijectiveUpToTorsion_of_isBijectiveAt`: bijectivity up to torsion.
-/

universe w v

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

section Images

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- The maps from a compact object preserve coproducts. -/
theorem preservesCoproducts_homFunctor {D : Type*} [Category.{max w v} D] [Preadditive D]
    [HasCoproducts.{w} D] (G : C ⥤ D) [G.Additive] {Y : D} (hY : factorsFiniteSums.{w} D Y)
    (J : Type w) [PreservesColimitsOfShape (Discrete J) G] :
    PreservesColimitsOfShape (Discrete J) (homFunctor R G Y) := by
  have (K : J → D) :=
    CoarseFunctor.Vanishing.preservesColimit_preadditiveCoyonedaObj (G := Y) (hY K)
  have : PreservesColimitsOfShape (Discrete J) (preadditiveCoyonedaObj Y) :=
    preservesColimitsOfShape_of_discrete _
  have : PreservesColimitsOfShape (Discrete J)
      (homFunctor R G Y ⋙ forget₂ (ModuleCat.{max w v} R) AddCommGrpCat.{max w v}) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (G ⋙ preadditiveCoyonedaObj Y ⋙ forget₂ _ AddCommGrpCat.{max w v}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{max w v})

/-- Finiteness of maps along an adjunction. -/
theorem finite_homFunctor_of_adjunction {R : Type*} [CommRing R] {C D : Type*} [Category* C]
    [Category.{v} D] [Preadditive C] [Preadditive D] [Linear R C] {q : D ⥤ C} {p : C ⥤ D}
    [p.Additive] (a : q ⊣ p) {O : D} {I : C} (u : q.obj O ≅ I) (M : C) [Module.Finite R (I ⟶ M)] :
    Module.Finite R ((homFunctor R p O).obj M) := by
  let θ : (I ⟶ M) →ₗ[R] (homFunctor R p O).obj M :=
    { toFun f := a.homEquiv _ _ (u.hom ≫ f)
      map_add' f f' := by
        rw [Preadditive.comp_add, a.homEquiv_unit, a.homEquiv_unit, a.homEquiv_unit, p.map_add]
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' r f := by
        have h : u.hom ≫ (r • f) = (u.hom ≫ f) ≫ (r • 𝟙 _) := by simp
        rw [h, a.homEquiv_naturality_right]
        rfl }
  exact .of_surjective θ ((a.homEquiv _ _).surjective.comp fun f => ⟨u.inv ≫ f, by simp⟩)

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear R]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- Finiteness on shifts. -/
theorem finite_homFunctor_shift {D : Type*} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] (G : C ⥤ D) [G.Additive] [G.CommShift ℤ] {Y : D}
    {M : C} {i j : ℤ} (hij : i + j = 0) {t : Finset (Y⟦i⟧ ⟶ G.obj M)}
    (ht : AddSubgroup.closure {g | ∃ f ∈ t, ∃ r : R, g = f ≫ G.map (r • 𝟙 M)} = ⊤) :
    Module.Finite R ((homFunctor R G Y).obj (M⟦j⟧)) := by
  classical
  let T : (Y⟦i⟧ ⟶ G.obj M) →+ (Y ⟶ G.obj (M⟦j⟧)) :=
    { toFun := fun g => (shiftFunctorCompIsoId D i j hij).inv.app Y ≫
        (shiftFunctor D j).map g ≫ (G.commShiftIso j).inv.app M
      map_zero' := by simp
      map_add' := by simp }
  have hT : Function.Surjective T := fun g => by
    obtain ⟨g', hg'⟩ := (shiftFunctor D j).map_surjective
      ((shiftFunctorCompIsoId D i j hij).hom.app Y ≫ g ≫ (G.commShiftIso j).hom.app M)
    refine ⟨g', ?_⟩
    change _ ≫ (shiftFunctor D j).map g' ≫ _ = g
    simp [hg']
  let t' : Finset ((homFunctor R G Y).obj (M⟦j⟧)) := t.image T
  let P : Submodule R ((homFunctor R G Y).obj (M⟦j⟧)) := Submodule.span R (t' : Set _)
  refine ⟨t', eq_top_iff.2 fun g _ => ?_⟩
  obtain ⟨g, rfl⟩ := hT g
  have hg := AddSubgroup.mem_top g
  rw [← ht] at hg
  refine AddSubgroup.closure_induction
    (p := fun x _ => (show (homFunctor R G Y).obj (M⟦j⟧) from T x) ∈ P) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, r, rfl⟩
    have h : T (a ≫ G.map (r • 𝟙 M)) = T a ≫ G.map (r • 𝟙 (M⟦j⟧)) := by
      change _ ≫ (shiftFunctor D j).map (a ≫ G.map _) ≫ _ = (_ ≫ (shiftFunctor D j).map a ≫ _) ≫ _
      rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
        G.commShiftIso_inv_naturality, Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [h]
    exact P.smul_mem r (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem T ha)))
  · rw [map_zero]
    exact P.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact P.add_mem hx hy
  · intro x _ hx
    rw [map_neg]
    exact P.neg_mem hx

variable {D E : Type*} [Category.{max w v} D] [Category.{max w v} E] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C]
  [Pretriangulated D] [Pretriangulated E] [HasCoproducts.{w} D] [HasCoproducts.{w} E]
  {p : C ⥤ D} [p.CommShift ℤ] [p.IsTriangulated] {e : D ⥤ E} [e.CommShift ℤ] [e.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) p]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) e] {O : D}

/-- **Bijectivity at a closed point** for summands of localisations of direct images. -/
theorem isBijectiveAt_of_images [IsNoetherianRing R] [IsTriangulated C]
    (hO : factorsFiniteSums.{w} D O) (hO' : factorsFiniteSums.{w} E (e.obj O)) {m : Ideal R}
    (hm : m.IsMaximal) {t : R} (ht : t ∈ m) {A N M A' L P : C} {φ : A ⟶ A} {q : A ⟶ N}
    {d : N ⟶ A⟦(1 : ℤ)⟧} (hN : Triangle.mk φ q d ∈ distTriang C) {b : A ⟶ M}
    {b' : M ⟶ A⟦(1 : ℤ)⟧} (hM : Triangle.mk (t • 𝟙 A) b b' ∈ distTriang C)
    (hu : e.homBijectiveFrom O (p.obj M))
    (hG : ∀ i : ℤ, Module.Finite R ((homFunctor R p O).obj (N⟦i⟧)))
    (hF : ∀ i : ℤ, ∃ s : Finset ((e.obj O)⟦i⟧ ⟶ e.obj (p.obj N)), AddSubgroup.closure
      {g | ∃ f ∈ s, ∃ r : R, g = f ≫ e.map (p.map (r • 𝟙 N))} = ⊤)
    {l : A ⟶ A'} {l' : A' ⟶ L} {l'' : L ⟶ A⟦(1 : ℤ)⟧} (hL : Triangle.mk l l' l'' ∈ distTriang C)
    (hL' : ∀ (H : C ⥤ ModuleCat.{max w v} R) [H.Additive]
      [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] (y : H.obj L),
        ∃ n : ℕ, H.map (t ^ n • 𝟙 L) y = 0) (ht' : IsIso (t • 𝟙 A')) {φ' : A' ⟶ A'}
    (hφ : φ ≫ l = l ≫ φ') {a : P ⟶ A'} {r : A' ⟶ P} (hr : a ≫ r = 𝟙 P) (ha : a ≫ φ' = 0) (i : ℤ) :
    IsInjectiveAt (mapHom R p O e) m (P⟦i⟧) ∧ IsSurjectiveAt (mapHom R p O e) m (P⟦i⟧) := by
  have hp (X : C) (i : ℤ) : Function.Bijective ((mapHom R p O e).app (X⟦i⟧)) ↔
      Function.Bijective (e.map : (O ⟶ (p.obj X)⟦i⟧) → _) :=
    ⟨e.map_bijective_of_iso (Iso.refl O) ((p.commShiftIso i).app X),
      e.map_bijective_of_iso (Iso.refl O) ((p.commShiftIso i).symm.app X)⟩
  have key (H : C ⥤ ModuleCat.{max w v} R) [H.Additive] [H.Linear R]
      [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] (i : ℤ) (x : H.obj (L⟦i⟧)) :
      ∃ n : ℕ, t ^ n • x = 0 := by
    obtain ⟨n, hn⟩ := hL' (shiftFunctor C i ⋙ H) x
    refine ⟨n, Eq.trans ?_ hn⟩
    have h : H.map ((t ^ n • 𝟙 L)⟦i⟧' ) = t ^ n • 𝟙 _ := by simp
    exact congr($h x).symm
  have (J : Type w) := preservesCoproducts_homFunctor.{w, v} (R := R) p hO J
  have (J : Type w) := preservesCoproducts_homFunctor.{w, v} (R := R) (p ⋙ e) hO' J
  refine isBijectiveAt_of_retract hm ht hN hM (fun i => ?_) hG (fun i => ?_) hL (key _) (key _) ht'
    hφ hr ha i
  · exact (ConcreteCategory.isIso_iff_bijective _).2 ((hp M i).2 (hu i))
  · obtain ⟨s, hs⟩ := hF (-i)
    exact finite_homFunctor_shift (p ⋙ e) (neg_add_cancel i) hs

end Images

section Torsion

variable {R : Type*} [CommRing R] {C D E C' : Type*} [Category* C] [Category.{v} D] [Category.{v} E]
  [Category* C'] [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive C'] [Linear R C]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R] {p : C ⥤ D} [p.Additive] [p.CommShift ℤ] {e : D ⥤ E}
  [e.Additive] [e.CommShift ℤ] {O : D} {P : C} {m : Ideal R}

/-- Bijectivity at a closed point is bijectivity up to torsion. -/
theorem isBijectiveUpToTorsion_of_isBijectiveAt (h : ∀ i : ℤ,
      IsInjectiveAt (mapHom R p O e) m (P⟦i⟧) ∧ IsSurjectiveAt (mapHom R p O e) m (P⟦i⟧))
    {F : C' ⥤ D} {M : C'} (κ : p.obj P ≅ F.obj M) (χ : R → (M ⟶ M)) (hχ : ∀ r ∉ m, χ r ≠ 0)
    (hκ : ∀ r : R, p.map (r • 𝟙 P) ≫ κ.hom = κ.hom ≫ F.map (χ r)) :
    IsBijectiveUpToTorsion e O F M := by
  intro n
  let u := (shiftFunctorCompIsoId D n (-n) (add_neg_cancel n)).inv.app O
  let T (g : O⟦n⟧ ⟶ F.obj M) : O ⟶ p.obj (P⟦-n⟧) :=
    u ≫ (g ≫ κ.inv)⟦-n⟧' ≫ (p.commShiftIso (-n)).inv.app P
  let T' (y : e.obj (O⟦n⟧) ⟶ e.obj (F.obj M)) : e.obj O ⟶ e.obj (p.obj (P⟦-n⟧)) :=
    e.map u ≫ (e.commShiftIso (-n)).hom.app _ ≫ (y ≫ e.map κ.inv)⟦-n⟧' ≫
      (e.commShiftIso (-n)).inv.app _ ≫ e.map ((p.commShiftIso (-n)).inv.app P)
  have hT (g) : e.map (T g) = T' (e.map g) := by
    simp only [T, T', Functor.map_comp, Category.assoc]
    rw [← e.commShiftIso_hom_naturality_assoc, ← e.commShiftIso_hom_naturality_assoc,
      Iso.hom_inv_id_app_assoc]
  have hr (r : R) : (p.map (r • 𝟙 P))⟦-n⟧' ≫ (p.commShiftIso (-n)).inv.app P =
      (p.commShiftIso (-n)).inv.app P ≫ p.map (r • 𝟙 (P⟦-n⟧)) := by
    rw [← (shiftFunctor C (-n)).map_id, ← (shiftFunctor C (-n)).map_smul,
      p.commShiftIso_inv_naturality]
  have hκ' (r : R) : F.map (χ r) ≫ κ.inv = κ.inv ≫ p.map (r • 𝟙 P) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hκ, Category.assoc, κ.hom_inv_id, Category.comp_id]
  have h₁ (g) (r : R) : T (g ≫ F.map (χ r)) = T g ≫ p.map (r • 𝟙 _) := by
    simp only [T, Category.assoc, hκ', ← hr]
    simp only [Functor.map_comp, Category.assoc]
  have h₂ (y) (r : R) : T' (y ≫ e.map (F.map (χ r))) = T' y ≫ e.map (p.map (r • 𝟙 _)) := by
    simp only [T', Category.assoc, ← e.map_comp, hκ', ← hr]
    simp only [Functor.map_comp, Category.assoc, ← e.commShiftIso_inv_naturality_assoc]
  have h₃ : Function.Injective T := fun g g' h =>
    (shiftFunctor D (-n)).map_injective (by simpa [T, cancel_epi, cancel_mono] using h)
  have h₃' : Function.Surjective T := fun x => by
    obtain ⟨g, hg⟩ := (shiftFunctor D (-n)).map_surjective
      (inv u ≫ x ≫ (p.commShiftIso (-n)).hom.app P)
    exact ⟨g ≫ κ.hom, by simp [T, hg]⟩
  have h₄ : Function.Injective T' := fun y y' h =>
    (shiftFunctor E (-n)).map_injective (by simpa [T', cancel_epi, cancel_mono] using h)
  refine ⟨fun g hg => ?_, fun y => ?_⟩
  · obtain ⟨r, hr, h₀⟩ := (h (-n)).1 (T g) ((hT g).trans (by simp [hg, T']; rfl))
    exact ⟨χ r, hχ r hr, h₃ ((h₁ g r).trans (Eq.trans h₀ (by simp [T]; rfl)))⟩
  · obtain ⟨r, hr, x, hx⟩ := (h (-n)).2 (T' y)
    obtain ⟨g, rfl⟩ := h₃' x
    exact ⟨χ r, hχ r hr, g, h₄ ((hT g).symm.trans (hx.trans (h₂ y r).symm))⟩

end Torsion

end SatakeTheory.MainEquivalence
