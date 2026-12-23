import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.GluedWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SchemeCovers

/-!
# Points with roots at all images cover a closed part of the scheme of families

Let a smooth scheme be a window for families of points of finitely many windows.  The points with a
root at each image have the maps of their points in the scheme and cover the closed part over the
closed parts of the windows.

## Main results

* `SatakeTheory.IsGluedWindow.compl`: the complement of the closed part.
* `SatakeTheory.IsGluedWindow.coversClosed`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsTheory.CrystalPoint
open DerivedGeometry.ClassicalPrestack (ofFunctor)

noncomputable section

namespace SatakeTheory

section Values

variable {k : Type u} [CommRing k] {S P : ClassicalPrestack k}

theorem imageMap_injective (G : S.toBasedCategory ⥤ᵇ P.toBasedCategory) {a b : S.obj}
    {φ ψ : S.p.obj a ⟶ S.p.obj b} (h : imageMap G φ = imageMap G ψ) : φ = ψ :=
  (cancel_mono _).1 ((cancel_epi _).1 h)

theorem imageMap_comp_functor {Q : ClassicalPrestack k} (F : Q.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (G : S.toBasedCategory ⥤ᵇ P.toBasedCategory) {a b : Q.obj} (φ : Q.p.obj a ⟶ Q.p.obj b) :
    imageMap (F.comp G) φ = imageMap G (imageMap F φ) := by
  simp only [imageMap, Category.assoc, eqToHom_trans]
  exact (eqToHom_trans_assoc _ _ _).symm

variable {F : CommAlgCat.{u} k ⥤ Type u} (G : S.toBasedCategory ⥤ᵇ (ofFunctor F).toBasedCategory)
  {a b : S.obj}

/-- Maps to a functor of sets depend on the map of algebras. -/
theorem map_eq_of_map_p_eq {f f' : a ⟶ b} (h : S.p.map f = S.p.map f') : G.map f = G.map f' :=
  CategoryOfElements.ext _ _ _ ((map_p_map G f).trans ((congrArg (imageMap G) h).trans
    (map_p_map G f').symm))

/-- Maps of algebras that keep the elements are maps to the functor of sets. -/
theorem exists_map_p_eq {φ : S.p.obj a ⟶ S.p.obj b}
    (h : F.map φ (ClassicalPrestack.valueAt G a) = ClassicalPrestack.valueAt G b) :
    ∃ m : G.obj a ⟶ G.obj b, (ofFunctor F).p.map m = imageMap G φ := by
  have key : ∀ {A B A' B' : CommAlgCat.{u} k} (g : A' ⟶ B') (p : A = A') (q : B = B')
      (x : F.obj A) (y : F.obj B), F.map g (F.map (eqToHom p) x) = F.map (eqToHom q) y →
        F.map (eqToHom p ≫ g ≫ eqToHom q.symm) x = y := by
    rintro A B _ _ g rfl rfl x y e
    simpa using e
  exact ⟨CategoryOfElements.homMk _ _ (imageMap G φ) (key _ _ _ _ _ h), rfl⟩

end Values

variable {k : Type u} [Field k] {ι : Type} {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k}
  {β : ∀ i, (P i).baseCenter} {V : ∀ i, SchemeWindow (P i) (β i)}
  {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory} (hT : IsJoint T)

namespace IsGluedWindow

section Maps

variable {W : Over (Spec (CommRingCat.of k))} {pr : ∀ i, W ⟶ (V i).scheme.obj}
  (h : IsGluedWindow V T pr)

include hT in
/-- **Maps of points with roots at all images are maps of the points of the scheme.** -/
theorem bijective_map (a b : (windowSource V T).obj)
    (hb : _root_.IsReduced ((windowSource V T).p.obj b)) :
    Function.Bijective (h.toScheme.map : (a ⟶ b) → (h.toScheme.obj a ⟶ h.toScheme.obj b)) := by
  have hb' (i : ι) : _root_.IsReduced ((P i).p.obj ((T i).obj b.1.obj)) :=
    ((T i).w_obj b.1.obj).symm ▸ hb
  refine ⟨fun f f' hf => ?_, fun m => ?_⟩
  · have e : (windowSource V T).p.map f = (windowSource V T).p.map f' := congrArg Subtype.val hf
    exact (isJoint_toSource (fun i => (V i).roots) hT).hom_ext e fun i =>
      ((V i).bijective_map ((toWindow V T i).obj a) ((toWindow V T i).obj b) (hb' i)).1
        (map_eq_of_map_p_eq ((V i).toScheme) ((map_p_map _ _).trans
          ((congrArg (imageMap _) e).trans (map_p_map _ _).symm)))
  · let φ : (windowSource V T).p.obj a ⟶ (windowSource V T).p.obj b := m.1
    have key (i : ι) : ∃ g : (toWindow V T i).obj a ⟶ (toWindow V T i).obj b,
        (V i).source.p.map g = imageMap (toWindow V T i) φ := by
      obtain ⟨m', hm'⟩ := exists_map_p_eq ((toWindow V T i).comp (V i).toScheme) (φ := φ) (by
        change testHom φ ≫ windowPoint i a = windowPoint i b
        refine (congrArg (testHom φ ≫ ·) (h.toScheme_comp a i).symm).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pr i) m.2).trans (h.toScheme_comp b i)))
      obtain ⟨g, rfl⟩ :=
        ((V i).bijective_map ((toWindow V T i).obj a) ((toWindow V T i).obj b) (hb' i)).2 m'
      refine ⟨g, imageMap_injective (V i).toScheme ((map_p_map _ g).symm.trans
        (hm'.trans (imageMap_comp_functor _ _ φ)))⟩
    choose g hg using key
    obtain ⟨f, ⟨hf, -⟩, -⟩ := isJoint_toSource (fun i => (V i).roots) hT φ g hg
    exact ⟨f, CategoryOfElements.ext _ _ _ hf⟩

end Maps

section Cover

variable {W : (smoothSeparatedFiniteType k).FullSubcategory} {pr : ∀ i, W.obj ⟶ (V i).scheme.obj}

variable (pr) in
/-- The points of the scheme off the closed part of some window. -/
def compl : W.obj.left.Opens :=
  ⨆ i, (pr i).left ⁻¹ᵁ (V i).compl

theorem subset_compl_iff {Z : Over (Spec (CommRingCat.of k))} (w : Z ⟶ W.obj) :
    Set.range w.left ⊆ (compl pr : Set W.obj.left)ᶜ ↔
      ∀ i, Set.range (w ≫ pr i).left ⊆ ((V i).compl : Set (V i).scheme.obj.left)ᶜ := by
  simp only [compl, Set.subset_def, Set.forall_mem_range, Set.mem_compl_iff, SetLike.mem_coe,
    TopologicalSpace.Opens.mem_iSup, not_exists]
  exact forall_comm

/-- Points of the closed part come from the windows smooth locally. -/
theorem exists_windowPoints [Finite ι] (a : (schemePrestack W.obj).obj)
    (hred : _root_.IsReduced a.1) (ha : Set.range a.2.left ⊆ (compl pr : Set W.obj.left)ᶜ)
    (p : PrimeSpectrum a.1) : ∃ (a' : (schemePrestack W.obj).obj) (m : a ⟶ a'),
      (∀ i, ∃ (b : (V i).source.obj) (φ : (V i).source.p.obj b ⟶ a'.1),
        testHom φ ≫ schemePoint (V i).toScheme b = a'.2 ≫ pr i) ∧
      m.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.1.hom.toRingHom) := by
  refine exists_smooth_forall (X := schemePrestack W.obj)
    (S := fun a => _root_.IsReduced a.1 ∧ Set.range a.2.left ⊆ (compl pr : Set W.obj.left)ᶜ)
    (fun {a b} m hm ha => ⟨?_, ?_⟩) (fun i a a' m ⟨b, φ, hφ⟩ => ⟨b, φ ≫ m.1, ?_⟩)
    (fun i x hx q => ?_) a ⟨hred, ha⟩ p
  · have : _root_.IsReduced ((schemePrestack W.obj).p.obj a) := ha.1
    algebraize [((schemePrestack W.obj).p.map m).hom.toRingHom]
    exact (isReduced_of_smooth ((schemePrestack W.obj).p.obj a)
      ((schemePrestack W.obj).p.obj b) :)
  · exact (congrArg (fun w => Set.range w.left ⊆ _) m.2).mp
      (range_comp_left_subset (testHom m.1) ha.2)
  · obtain ⟨b, n, hn, hq⟩ := (V i).coversLocus_toScheme.exists_smooth ⟨x.1, x.2 ≫ pr i⟩
      ((subset_compl_iff x.2).1 hx.2 i) hx.1 q
    refine ⟨⟨((V i).toScheme.obj b).1, testHom n.1 ≫ x.2⟩, ⟨n.1, rfl⟩,
      ⟨b, eqToHom ((V i).toScheme.w_obj b).symm, ?_⟩, hn, hq⟩
    refine (testHom_comp_schemePoint_symm _ b).trans (n.2.symm.trans ?_)
    exact (Category.assoc (testHom n.1) (show testScheme x.1 ⟶ W.obj from x.2) (pr i)).symm
  · rw [PuncturedDiscData.testHom_comp, Category.assoc, hφ]
    exact testHom_comp_snd_comp m (pr i)

variable (h : IsGluedWindow V T pr)

/-- The points of the prestack have their points in the closed part. -/
theorem range_toScheme_subset (b : (windowSource V T).obj)
    (hb : _root_.IsReduced ((windowSource V T).p.obj b)) :
    Set.range (h.toScheme.obj b).2.left ⊆ (compl pr : Set W.obj.left)ᶜ := by
  refine (subset_compl_iff _).2 fun i => ?_
  have hb' : _root_.IsReduced ((P i).p.obj ((T i).obj b.1.obj)) := ((T i).w_obj b.1.obj).symm ▸ hb
  have key := range_schemePoint_subset (V i).toScheme
    ((V i).coversLocus_toScheme.mem ((toWindow V T i).obj b) hb')
  exact (congrArg (fun w => Set.range w.left ⊆ _) ((h.toScheme_comp b i).trans
    (schemePoint_comp (V i).toScheme (toWindow V T i) b))).mpr (range_comp_left_subset _ key)

/-- **Points with roots at all images cover the closed part of the scheme.** -/
theorem coversLocus [Finite ι] :
    CoversLocus h.toScheme {a | Set.range a.2.left ⊆ (compl pr : Set W.obj.left)ᶜ} where
  mem := h.range_toScheme_subset
  exists_smooth a ha hred p := by
    obtain ⟨⟨R, w⟩, m, hy, hm⟩ := exists_windowPoints a hred ha p
    choose b φ hφ using hy
    obtain ⟨q, rfl, g, hg⟩ := h.exists_glue w b φ hφ
    let s : (windowSource V T).obj := ⟨⟨q, fun i => (V i).level_of_hom (g i) (b i).1.property⟩,
      fun i => (V i).roots.map (ObjectProperty.homMk (g i)) (b i).2⟩
    have hs : h.toScheme.obj s = ⟨_, w⟩ := congrArg (Sigma.mk _) (h.hom_ext fun i => by
      let g' : b i ⟶ (toWindow V T i).obj s :=
        CategoryOfElements.homMk _ _ (ObjectProperty.homMk (g i)) rfl
      have hg' : (V i).source.p.map g' = φ i ≫ eqToHom ((T i).w_obj q).symm := hg i
      refine (h.toScheme_comp s i).trans ((schemePoint_comp _ _ s).trans (Eq.trans ?_ (hφ i)))
      refine (congrArg (_ ≫ ·) ((testHom_comp_schemePoint _ g').symm.trans
        (congrArg (testHom · ≫ _) hg'))).trans ?_
      exact testHom_eqToHom_comp (φ i) ((T i).w_obj q).symm _)
    refine ⟨s, ?_⟩
    rw [hs]
    exact ⟨m, hm⟩

include h hT in
/-- **Points with roots at all images cover the closed part, with the same maps.** -/
theorem coversClosed [Finite ι] {d : ℕ}
    (hd : (compl pr : Set W.obj.left)ᶜ ⊆ ClassicalLanglands.dimensionLocus W.obj d) :
    CoversClosed h.toScheme (compl pr) d :=
  ⟨hd, h.coversLocus, h.bijective_map hT⟩

end Cover

end IsGluedWindow

end SatakeTheory

end
