import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree

/-!
# Classes that factor through the lowest cohomology of a complex

Let `G` live in degrees `≥ m` with `ε : G ⟶ T` into a single object. If `A` has no extensions of
degree `r - j` by the cohomology of `G` in the degrees `j > m`, every class in `Ext^r(A, T)` that
factors through `G[r]` is the composite of a class in `Ext^{r-m}(A, H^m G)` with the class of
degree `m` of `H^m G ⟶ G ⟶ T`. Also `G` lives in degrees `≥ m` as soon as maps from its cohomology
in lower degrees into it are detected by `ε` and none of them is nonzero.

## Main results

* `SatakeTheory.isGE_of_subsingleton_ext`
* `SatakeTheory.exists_lowest_factor`, `SatakeTheory.exists_class_of_map_single`
-/

noncomputable section

universe w w' v u

open CategoryTheory CategoryTheory.Abelian Limits Pretriangulated DerivedCategory

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w'} C] [HasDerivedCategory.{w} C]

/-- A map of the object in degree `m` to a single object is a class of degree `m`, and composition
with it is composition of classes. -/
theorem exists_class_of_map_single {L T : C} {p m r : ℕ} (h : p + m = r)
    (φ : (singleFunctor C (m : ℤ)).obj L ⟶ (singleFunctor C 0).obj T) :
    ∃ (β : Ext.{w'} L T m)
      (e : ((singleFunctor C (m : ℤ)).obj L)⟦(r : ℤ)⟧ ≅ ((singleFunctor C 0).obj L)⟦(p : ℤ)⟧),
      ∀ (A : C) (α : Ext.{w'} A L p),
        (α.comp β h).hom = α.hom ≫ e.inv ≫ φ⟦(r : ℤ)⟧' := by
  let e₀ : ((singleFunctor C (m : ℤ)).obj L)⟦(m : ℤ)⟧ ≅ (singleFunctor C 0).obj L :=
    ((singleFunctors C).shiftIso (m : ℤ) 0 (m : ℤ) (by omega)).app L
  have hr : (m : ℤ) + p = r := by omega
  refine ⟨Ext.homEquiv.symm (e₀.inv ≫ φ⟦(m : ℤ)⟧' ),
    (shiftFunctorAdd' (DerivedCategory C) (m : ℤ) (p : ℤ) (r : ℤ) hr).app _ ≪≫
      (shiftFunctor (DerivedCategory C) (p : ℤ)).mapIso e₀, fun A α => ?_⟩
  rw [Ext.comp_hom]
  simp only [ShiftedHom.comp, Ext.hom, Equiv.apply_symm_apply, Iso.trans_inv, Iso.app_inv,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  congr 2
  exact (shiftFunctorAdd' (DerivedCategory C) (m : ℤ) (p : ℤ) (r : ℤ) hr).inv.naturality φ

/-- A shift of the object in degree `j` receives nothing from `A` when there are no extensions
of the matching degree. -/
theorem subsingleton_hom_single_shift (A B : C) (j r : ℤ)
    (h : ∀ i : ℕ, (i : ℤ) + j = r → Subsingleton (Ext.{w'} A B i)) :
    Subsingleton ((singleFunctor C 0).obj A ⟶ ((singleFunctor C j).obj B)⟦r⟧) := by
  have := subsingleton_hom_single.{w, w'} A B (r - j) 0 fun i hi => h i (by omega)
  exact (((singleFunctors C).shiftIso r (-(r - j)) j (by omega)).app B).homToEquiv.subsingleton

/-- **A complex whose low cohomology has no maps into it lives in the higher degrees.** -/
theorem isGE_of_subsingleton_ext {G : DerivedCategory C} {T : C}
    (ε : G ⟶ (singleFunctor C 0).obj T) (S : ObjectProperty C) (hS : ∀ i, S ((homologyFunctor C i).obj G))
    (hε : ∀ i Y, S Y → Function.Injective fun f : (singleFunctor C i).obj Y ⟶ G => f ≫ ε)
    [S.IsClosedUnderIsomorphisms] {a m : ℤ} [G.IsGE a]
    (hzero : ∀ Y, S Y → ∀ i : ℕ, (i : ℤ) < m → Subsingleton (Ext.{w'} Y T i)) : G.IsGE m := by
  suffices ∀ l : ℕ, a + l ≤ m → G.IsGE (a + l) by
    rcases lt_or_ge m a with h | h
    · exact TStructure.t.isGE_of_ge G m a h.le
    · obtain ⟨l, rfl⟩ := Int.le.dest h
      exact this l le_rfl
  intro l
  induction l with
  | zero => intro _; simpa
  | succ l ih =>
    intro hl
    obtain ⟨c, hc⟩ : ∃ c : ℤ, a + l = c := ⟨_, rfl⟩
    rw [show a + ((l + 1 : ℕ) : ℤ) = c + 1 by push_cast; omega]
    have : G.IsGE c := hc ▸ ih (by omega)
    let K := (TStructure.t.truncLE c).obj G
    have : K.IsLE c := inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE c).obj G) c)
    have : K.IsGE c := inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE c).obj G) c)
    let ι : K ⟶ G := (TStructure.t.truncLEι c).app G
    have hH : IsIso ((homologyFunctor C c).map ι) := by
      let Tr := (TStructure.t.triangleLEGE c (c + 1) rfl).obj G
      have hT : Tr ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished c (c + 1) rfl G
      have : Tr.obj₃.IsGE (c + 1) :=
        inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (c + 1)).obj G) (c + 1))
      have h₁ : Mono ((homologyFunctor C c).map Tr.mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff Tr hT (c - 1) c).2
          ((isZero_of_isGE Tr.obj₃ (c + 1) (c - 1) (by omega)).eq_of_src _ _)
      have h₂ : Epi ((homologyFunctor C c).map Tr.mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff Tr hT c).2
          ((isZero_of_isGE Tr.obj₃ (c + 1) c (by omega)).eq_of_tgt _ _)
      exact @isIso_of_mono_of_epi _ _ _ _ _ _ h₁ h₂
    obtain ⟨e⟩ := nonempty_iso_single_homology K c
    have hY : S ((homologyFunctor C c).obj K) :=
      S.prop_of_iso (asIso ((homologyFunctor C c).map ι)).symm (hS c)
    suffices hι : ι = 0 by
      refine (isGE_iff G (c + 1)).2 fun i hi => ?_
      rcases eq_or_lt_of_le (show i ≤ c by omega) with rfl | hlt
      · have h0 : (homologyFunctor C i).map ι = 0 := by rw [hι, Functor.map_zero]
        exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2
          ((cancel_mono ((homologyFunctor C i).map ι)).1
            ((Category.id_comp _).trans (h0.trans zero_comp.symm))))
          (asIso ((homologyFunctor C i).map ι)).symm
      · exact isZero_of_isGE G c i hlt
    refine (cancel_epi e.inv).1 ((hε c _ hY) ?_)
    have h0 : Subsingleton ((singleFunctor C c).obj ((homologyFunctor C c).obj K) ⟶
        (singleFunctor C 0).obj T) := by
      have := subsingleton_hom_single.{w, w'} ((homologyFunctor C c).obj K) T 0 c
        fun i hi => hzero _ hY i (by omega)
      rwa [neg_zero] at this
    exact h0.elim _ _

/-- **Maps into the shift of a complex factor through its lowest cohomology** when the higher
ones receive nothing. -/
theorem exists_lowest_factor (G : DerivedCategory C) (A : C) (S : ObjectProperty C)
    [S.IsClosedUnderIsomorphisms] (hS : ∀ i, S ((homologyFunctor C i).obj G)) {m b : ℤ}
    [G.IsGE m] [G.IsLE b] (r : ℤ)
    (hvan : ∀ Y, S Y → ∀ (i : ℕ) (j : ℤ), m < j → (i : ℤ) + j = r →
      Subsingleton (Ext.{w'} A Y i)) :
    ∃ L : C, S L ∧ ∃ ι : (singleFunctor C m).obj L ⟶ G,
      ∀ f : (singleFunctor C 0).obj A ⟶ G⟦r⟧,
        ∃ g : (singleFunctor C 0).obj A ⟶ ((singleFunctor C m).obj L)⟦r⟧, g ≫ ι⟦r⟧' = f := by
  let Tr := (TStructure.t.triangleLEGE m (m + 1) rfl).obj G
  have hT : Tr ∈ distTriang _ := TStructure.t.triangleLEGE_distinguished m (m + 1) rfl G
  have h₁ : Tr.obj₁.IsLE m :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE m).obj G) m)
  have h₁' : Tr.obj₁.IsGE m :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE m).obj G) m)
  have h₃ : Tr.obj₃.IsGE (m + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (m + 1)).obj G) (m + 1))
  have h₃' : Tr.obj₃.IsLE b :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE (m + 1)).obj G) b)
  have hm₁ : Mono ((homologyFunctor C m).map Tr.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff Tr hT (m - 1) m).2
      ((isZero_of_isGE Tr.obj₃ (m + 1) (m - 1) (by omega)).eq_of_src _ _)
  have hm₂ : Epi ((homologyFunctor C m).map Tr.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff Tr hT m).2
      ((isZero_of_isGE Tr.obj₃ (m + 1) m (by omega)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi ((homologyFunctor C m).map Tr.mor₁)
  obtain ⟨e⟩ := nonempty_iso_single_homology Tr.obj₁ m
  have h0 : ∀ f : (singleFunctor C 0).obj A ⟶ Tr.obj₃⟦r⟧, f = 0 := by
    let P : ObjectProperty (DerivedCategory C) :=
      fun K => ∀ f : (singleFunctor C 0).obj A ⟶ K⟦r⟧, f = 0
    have : P.IsClosedUnderIsomorphisms := ⟨fun i hK f => by
      rw [← cancel_mono (i.inv⟦r⟧' ), zero_comp]
      exact hK _⟩
    refine LanglandsSatake.prop_of_homology_mem_interval P
      (fun K hK f => ((shiftFunctor _ r).map_isZero hK).eq_of_tgt _ _) (fun T' hT' hl hr f => ?_)
      S (a := m + 1) (b := b)
      (fun j hj _ Y hY f => (subsingleton_hom_single_shift A Y j r
        fun i hi => hvan Y hY i j (by omega) hi).elim f 0) Tr.obj₃ (fun i hi _ => ?_)
    · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T' hT' r) f
        (hr _)
      exact hg.trans (by rw [hl g]; exact zero_comp)
    · have : Mono ((homologyFunctor C i).map Tr.mor₂) :=
        (HomologySequence.mono_homologyMap_mor₂_iff Tr hT i).2
          ((isZero_of_isLE Tr.obj₁ m i (by omega)).eq_of_src _ _)
      have : Epi ((homologyFunctor C i).map Tr.mor₂) :=
        (HomologySequence.epi_homologyMap_mor₂_iff Tr hT i (i + 1)).2
          ((isZero_of_isLE Tr.obj₁ m (i + 1) (by omega)).eq_of_tgt _ _)
      have := isIso_of_mono_of_epi ((homologyFunctor C i).map Tr.mor₂)
      exact S.prop_of_iso (asIso ((homologyFunctor C i).map Tr.mor₂)) (hS i)
  refine ⟨_, S.prop_of_iso (asIso ((homologyFunctor C m).map Tr.mor₁)).symm (hS m),
    e.inv ≫ Tr.mor₁, fun f => ?_⟩
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished Tr hT r) f (h0 _)
  have hm : ((shiftFunctor (Triangle (DerivedCategory C)) r).obj Tr).mor₁ =
      (r.negOnePow : ℤ) • Tr.mor₁⟦r⟧' := rfl
  refine ⟨(r.negOnePow : ℤ) • g ≫ e.hom⟦r⟧' , Eq.trans ?_ (hg.trans (congrArg (g ≫ ·) hm)).symm⟩
  refine (Preadditive.zsmul_comp _ _ _).trans (Eq.trans ?_ (Preadditive.comp_zsmul g _ _).symm)
  exact congrArg _ ((Category.assoc g _ _).trans (congrArg (g ≫ ·)
    (((shiftFunctor _ r).map_comp _ _).symm.trans
      (congrArg (shiftFunctor _ r).map (Iso.hom_inv_id_assoc e Tr.mor₁)))))

end SatakeTheory

end
