import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Rigid
import Canon.Lemmas.LanglandsSpectral.RK1.PointDeRham
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenSquare

/-!
# Systems of crystals on products of schemes

Let `Z` be a finite product of schemes `X i` over a field of characteristic zero, with opens `U i`,
and let `V` be the product of these opens.  If systems of crystals on the factors shrink off the
opens `U i`, then their exterior product shrinks off `V`.

## Main results

* `SatakeTheory.CoarseFunctor.ShrinksOff.exterior_openDeRham`: two factors.
* `SatakeTheory.CoarseFunctor.shrinksOff_unit`: no factor.
* `SatakeTheory.CoarseFunctor.shrinksOff_exteriorProduct`: finitely many factors.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick
open CategoryTheory.Limits (IsZero IsLimit BinaryFan Fan)
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)
open BeilinsonDrinfeldGrassmannian (isPullback_openRestriction isPullback_openLE
  openLE_comp_inclusion)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A product is the product of one factor with the product of the others. -/
theorem exists_isLimit_binaryFan {C : Type*} [Category* C] {ι : Type*} {X : ι → C} {Z : C}
    {pr : ∀ i, Z ⟶ X i} (hZ : IsLimit (Fan.mk Z pr)) (i₀ : ι) {W : C}
    {y : ∀ j : {j // j ≠ i₀}, W ⟶ X j} (hW : IsLimit (Fan.mk W y)) :
    ∃ w : Z ⟶ W, (∀ j, w ≫ y j = pr j) ∧ Nonempty (IsLimit (BinaryFan.mk w (pr i₀))) := by
  classical
  let w : Z ⟶ W := Limits.Fan.IsLimit.lift hW fun j => pr j
  have hw (j) : w ≫ y j = pr j := Limits.Fan.IsLimit.fac hW _ j
  have h {A : C} (a : A ⟶ W) (b : A ⟶ X i₀) : ∃ f : A ⟶ Z, f ≫ w = a ∧ f ≫ pr i₀ = b := by
    obtain ⟨g, h₀, h⟩ : ∃ g : ∀ i, A ⟶ X i, g i₀ = b ∧ ∀ j : {j // j ≠ i₀}, g j = a ≫ y j :=
      ⟨fun i => if h : i = i₀ then h ▸ b else a ≫ y ⟨i, h⟩, by simp, fun j => by simp [j.2]⟩
    refine ⟨Limits.Fan.IsLimit.lift hZ g, Limits.Fan.IsLimit.hom_ext hW _ _ fun j => ?_,
      (Limits.Fan.IsLimit.fac hZ g i₀).trans h₀⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hw j)).trans
      ((Limits.Fan.IsLimit.fac hZ g j).trans (h j)))
  choose f hf hf' using @h
  refine ⟨w, hw, ⟨BinaryFan.isLimitMk (fun s => f s.fst s.snd) (fun s => hf _ _) (fun s => hf' _ _)
    fun s m h₁ h₂ => Limits.Fan.IsLimit.hom_ext hZ _ _ fun i => ?_⟩⟩
  by_cases hi : i = i₀
  · subst hi
    exact h₂.trans (hf' _ _).symm
  · have := h₁.trans (hf s.fst s.snd).symm
    have := congrArg (· ≫ y ⟨i, hi⟩) this
    simpa [hw] using this

variable {k : Type u} [Field k]

/-- The de Rham prestack of a product of schemes is a product. -/
theorem isIso_prodLift_schemeDeRham {T W Z : Over (Spec (CommRingCat.of k))} {w : Z ⟶ W} {p : Z ⟶ T}
    (hZ : IsLimit (BinaryFan.mk w p)) :
    IsIso (prod.lift ((schemeDeRham k).map w) ((schemeDeRham k).map p)) := by
  have : IsIso ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj :=
    isIso_proj_schemeDeRham_point k
  let e := asIso (((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj)
  refine isIso_prodLift_of_isPullback ((isPullback_functorDeRham (Scheme.isPullback_schemePoints
    (IsPullback.of_is_product' hZ Over.mkIdTerminal))).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      e (by simp) (by simp) ?_ ?_)
  · exact (Hom.points_proj _).trans (Category.id_comp _).symm
  · exact (Hom.points_proj _).trans (Category.id_comp _).symm

variable [CharZero k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Exterior products of systems of crystals** on a product of two schemes. -/
theorem ShrinksOff.exterior_openDeRham {T W Z : Over (Spec (CommRingCat.of k))} {w : Z ⟶ W}
    {p : Z ⟶ T} (hZ : IsLimit (BinaryFan.mk w p)) {U : T.left.Opens} {U' : W.left.Opens}
    {P : ℤ ⥤ ColoursQCoh hm ((schemeDeRham k).obj T)}
    {L : ℤ ⥤ ColoursQCoh hm ((schemeDeRham k).obj W)} (hP : ShrinksOff (openDeRham U) P)
    (hL : ShrinksOff (openDeRham U') L) : ShrinksOff (openDeRham (p.left ⁻¹ᵁ U ⊓ w.left ⁻¹ᵁ U'))
      (P ⋙ pullbackColourMap hm ((schemeDeRham k).map p) ⊗
        L ⋙ pullbackColourMap hm ((schemeDeRham k).map w)) := by
  let D := schemeDeRham k
  have hD {A B C E : Over (Spec (CommRingCat.of k))} {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ E} {g : C ⟶ E}
      (sq : IsPullback a b f g) : IsPullback (Hom.points (D.map a)) (Hom.points (D.map b))
        (Hom.points (D.map f)) (Hom.points (D.map g)) :=
    isPullback_functorDeRham (Scheme.isPullback_schemePoints sq)
  exact hP.exterior hL (isIso_prodLift_schemeDeRham hZ) (hD (isPullback_openRestriction p U).flip)
    (hD (isPullback_openRestriction w U').flip) (hD (isPullback_openLE
      (inf_le_left : p.left ⁻¹ᵁ U ⊓ w.left ⁻¹ᵁ U' ≤ _) inf_le_right le_rfl))
    ((D.map_comp _ _).symm.trans (congrArg D.map (openLE_comp_inclusion _)))

attribute [local instance] preadditiveColours

/-- The structure sheaf of the point, as a constant system. -/
theorem shrinksOff_unit {Z : Over (Spec (CommRingCat.of k))} (hZ : Limits.IsTerminal Z) :
    ShrinksOff (openDeRham (⊤ : Z.left.Opens))
      (𝟙_ (ℤ ⥤ ColoursQCoh hm ((schemeDeRham k).obj Z))) := by
  let D := schemeDeRham k
  let e : Z ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) := hZ.uniqueUpToIso Over.mkIdTerminal
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsIso Z.hom := by
    rw [← Over.w e.hom]
    exact IsIso.comp_isIso' this (inferInstanceAs (IsIso (𝟙 _)))
  have : IsAffine Z.left := .of_isIso Z.hom
  obtain ⟨h₁, h₂, h₃⟩ := isAffineMorphism_openDeRham (isAffineOpen_top Z.left)
  refine ⟨exists_isPerfectCover_schemeDeRham Z, ⟨h₁, h₂, h₃⟩, fun _ => ?_, fun K hK => ?_⟩
  · have : IsIso (toPoint (D.obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :=
      isIso_of_isIso_points (isIso_proj_schemeDeRham_point k)
    have hY : IsPerfectArtinStack (D.obj Z) := isPerfectArtinStack_of_iso
      (D.mapIso e ≪≫ asIso (toPoint (D.obj (Over.mk (𝟙 (Spec (CommRingCat.of k))))))).symm
        (isPerfectArtinStack_pointPrestack k)
    exact factorsFiniteSums_of_exactPairing hY (𝟙_ _) (𝟙_ _)
  · have : IsIso (openι (⊤ : Z.left.Opens)) :=
      have : IsIso ((Over.forget _).map (openι (⊤ : Z.left.Opens))) :=
        inferInstanceAs (IsIso Z.left.topIso.hom)
      isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso (D.map (openι (⊤ : Z.left.Opens))) := inferInstance
    have := isEquivalence_pullbackColourMap_of_isIso hm (D.map (openι (⊤ : Z.left.Opens)))
    have hK' : 𝟙 K = 0 := (pullbackColourMap hm (D.map (openι ⊤))).map_injective (hK.eq_of_src _ _)
    exact fun n g => ⟨n, le_rfl, ((IsZero.iff_id_eq_zero K).2 hK').eq_of_tgt _ _⟩

/-- **Systems of crystals on products.** -/
theorem shrinksOff_exteriorProduct {ι : Type*} [Finite ι] {X : ι → Over (Spec (CommRingCat.of k))}
    {Z : Over (Spec (CommRingCat.of k))} {pr : ∀ i, Z ⟶ X i} (hZ : IsLimit (Fan.mk Z pr))
    {U : ∀ i, (X i).left.Opens} {P : ∀ i, ℤ ⥤ ColoursQCoh hm ((schemeDeRham k).obj (X i))}
    (hP : ∀ i, ShrinksOff (openDeRham (U i)) (P i)) {l : List ι} (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    {V : Z.left.Opens} (hV : ∀ z, z ∈ V ↔ ∀ i, (pr i).left z ∈ U i) :
    ShrinksOff (openDeRham V) (Functor.pi' P ⋙
      exteriorProduct (fun i => pullbackColourMap hm ((schemeDeRham k).map (pr i))) l) := by
  induction h : l.length generalizing ι Z with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 h
    have hι : IsEmpty ι := ⟨fun i => List.not_mem_nil (hl' i)⟩
    have hZ' : Limits.IsTerminal Z := .ofUniqueHom (fun A => Limits.Fan.IsLimit.lift hZ isEmptyElim)
      fun A m => Limits.Fan.IsLimit.hom_ext hZ _ _ isEmptyElim
    obtain rfl : V = ⊤ := top_unique fun z _ => (hV z).2 isEmptyElim
    exact (shrinksOff_unit hZ').of_iso (Iso.refl _)
  | succ n ih =>
    obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_length_eq_add_one h
    obtain ⟨h₀, hl⟩ := List.nodup_cons.1 hl
    have hne (j) (hj : j ∈ l') : j ≠ i₀ := fun e => h₀ (e ▸ hj)
    let l'' : List {j // j ≠ i₀} := l'.attachWith _ hne
    have hl'' : l''.map Subtype.val = l' := List.attachWith_map_subtype_val _
    have := Finite.of_injective _ (Subtype.val_injective (p := fun j => j ≠ i₀))
    let W : Over (Spec (CommRingCat.of k)) := ∏ᶜ fun j : {j // j ≠ i₀} => X j
    let y (j : {j // j ≠ i₀}) : W ⟶ X j := Limits.Pi.π _ j
    have hW : IsLimit (Fan.mk W y) := Limits.productIsProduct _
    obtain ⟨w, hw, ⟨hZ'⟩⟩ := exists_isLimit_binaryFan hZ i₀ hW
    let V' : W.left.Opens := ⟨{z | ∀ j : {j // j ≠ i₀}, (y j).left z ∈ U j}, by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j : {j // j ≠ i₀} => ((y j).left ⁻¹ᵁ U j).2⟩
    have hz (z : Z.left) (j : {j // j ≠ i₀}) : (y j).left (w.left z) = (pr j).left z := by
      rw [← hw]
      rfl
    have hV' : V = (pr i₀).left ⁻¹ᵁ U i₀ ⊓ w.left ⁻¹ᵁ V' := by
      ext z
      refine (hV z).trans ⟨fun h => ⟨h i₀, fun j => ?_⟩, fun h i => ?_⟩
      · exact hz z j ▸ h j
      · by_cases hi : i = i₀
        · exact hi ▸ h.1
        · exact hz z ⟨i, hi⟩ ▸ h.2 ⟨i, hi⟩
    have hmem (j : {j // j ≠ i₀}) : j ∈ l'' := by
      obtain ⟨j', hj', h⟩ := List.mem_map.1 (hl''.symm ▸ (List.mem_cons.1 (hl' j)).resolve_left j.2)
      exact Subtype.ext h ▸ hj'
    have h' := ih hW (fun j => hP j) (.of_map _ (hl''.symm ▸ hl)) hmem (V := V') (fun _ => Iff.rfl)
      (by simpa [l''] using h)
    let F (i : ι) := pullbackColourMap hm ((schemeDeRham k).map (pr i))
    let F' (j : {j // j ≠ i₀}) := pullbackColourMap hm ((schemeDeRham k).map (y j))
    obtain ⟨e⟩ := nonempty_exteriorProduct_cons_iso (F := F) (f := Subtype.val) (F' := F')
      (G := pullbackColourMap hm ((schemeDeRham k).map w)) (fun j => by
        dsimp only [F]
        rw [← hw, Functor.map_comp]
        exact ⟨(pullbackColourMapComp hm _ _).symm⟩) P i₀ l''
    rw [hV', ← hl'']
    exact ((hP i₀).exterior_openDeRham hZ' h').of_iso e

end SatakeTheory.CoarseFunctor
