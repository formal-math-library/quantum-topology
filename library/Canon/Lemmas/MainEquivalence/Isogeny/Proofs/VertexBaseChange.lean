import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.UniversalArrowValues

/-!
# Base change of right adjoints at each vertex of a base

A functor `f`, and a functor `F` of families over a base, have right adjoints.  Suppose that
families `ρ` and `σ` of functors take `f` to `F`, and that over each vertex of the base the counit
of `f` stays universal.  Then the families take the right adjoint of `f` to that of `F`.

See more: Lurie, *Higher algebra*, Section 4.7.4 and Proposition 7.3.2.6.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_mapHo_comp_of_isEquivalence`: universal arrows may be tested
  in equivalent ∞-categories.
* `SatakeTheory.CoarseFunctor.equivalent_whiskerLeft_rightAdjoint`: base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A transformation that is couniversal in equivalent ∞-categories is couniversal. -/
theorem bijective_mapHo_comp_of_isEquivalence {K N X₀ X Y₀ Y : SSet.{u}} [Quasicategory Y₀]
    [Quasicategory Y] {i : X₀ ⟶ X} (hi : IsEquivalence i) {j : Y₀ ⟶ Y} (hj : IsEquivalence j)
    {A : X ⟶ Y} {U : X₀ ⟶ Y₀} (e : i ≫ A = U ≫ j) {f : K ⟶ X} {g : K ⟶ Y} {T : K ⊗ Δ[1] ⟶ Y}
    (T₀ : ι₀ ≫ T = f ≫ A) (T₁ : ι₁ ≫ T = g) {f₀ : N ⟶ X₀} {g₀ : N ⟶ Y₀} {H : N ⊗ Δ[1] ⟶ Y₀}
    (H₀ : ι₀ ≫ H = f₀ ≫ U) (H₁ : ι₁ ≫ H = g₀) {c : N ⟶ K} (hc : c ≫ f = f₀ ≫ i)
    (hT : c ▷ Δ[1] ≫ T = H ≫ j) {x : N _⦋0⦌}
    (h : ∀ V, Function.Bijective fun g : V ⟶ (mapHo f₀).obj (HomotopyCategory.mk x) =>
      (mapHo U).map g ≫ (homotopyHo H H₀ H₁).app (HomotopyCategory.mk x)) (V) :
    Function.Bijective fun g : V ⟶ (mapHo f).obj (HomotopyCategory.mk (c.app _ x)) =>
      (mapHo A).map g ≫ (homotopyHo T T₀ T₁).app (HomotopyCategory.mk (c.app _ x)) := by
  have := hi.1
  have : (mapHo i).IsEquivalence := isEquivalence_hoFunctor_map hi
  have : (mapHo j).IsEquivalence := isEquivalence_hoFunctor_map hj
  have h₁ (V₀) {B : X₀ ⟶ Y} (hB : B = U ≫ j) {g'} (B₀ : ι₀ ≫ H ≫ j = f₀ ≫ B)
      (B₁ : ι₁ ≫ H ≫ j = g') :
      Function.Bijective fun g : V₀ ⟶ (mapHo f₀).obj (HomotopyCategory.mk x) =>
        (mapHo B).map g ≫ (homotopyHo (H ≫ j) B₀ B₁).app (HomotopyCategory.mk x) := by
    subst hB
    subst H₁
    subst B₁
    refine (congrArg Function.Bijective (funext fun g => ?_)).mpr
      ((Functor.FullyFaithful.map_bijective (.ofFullyFaithful (mapHo j)) _ _).comp (h V₀))
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
    exact ((mapHo j).map_comp ((mapHo U).map (HomotopyCategory.homMk g.toTruncated))
      ((homotopyHo H H₀ rfl).app (HomotopyCategory.mk x))).symm
  obtain ⟨V₀, ⟨a⟩⟩ : ∃ V₀, Nonempty ((mapHo i).obj V₀ ≅ V) :=
    ⟨_, ⟨(mapHo i).objObjPreimageIso V⟩⟩
  have h₂ {f' : N ⟶ X} (hf : f' = f₀ ≫ i) {T' : N ⊗ Δ[1] ⟶ Y} (hT' : T' = H ≫ j) {g'}
      (B₀ : ι₀ ≫ T' = f' ≫ A) (B₁ : ι₁ ≫ T' = g') :
      Function.Bijective fun g : V ⟶ (mapHo f').obj (HomotopyCategory.mk x) =>
        (mapHo A).map g ≫ (homotopyHo T' B₀ B₁).app (HomotopyCategory.mk x) := by
    subst hf
    subst hT'
    have h₃ := h₁ V₀ e (by rw [B₀, Category.assoc]) B₁
    have h₄ := (a.homFromEquiv (Z := (mapHo (f₀ ≫ i)).obj (HomotopyCategory.mk x))).bijective.comp
      (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (mapHo i)) V₀
        ((mapHo f₀).obj (HomotopyCategory.mk x)))
    refine (Function.Bijective.of_comp_iff _ h₄).1 ((congrArg Function.Bijective (funext fun g =>
      ?_)).mpr (((mapHo A).mapIso a).homFromEquiv.bijective.comp h₃))
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
    exact (congrArg (· ≫ _) (Functor.map_comp (mapHo A) _ _)).trans (Category.assoc _ _ _)
  refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mpr
    (h₂ hc hT (g' := c ≫ g) (by rw [ι₀_comp_assoc, T₀, Category.assoc]) (by rw [ι₁_comp_assoc, T₁]))
  exact congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext
    (HoCat.component_whiskerRight _ _ x).symm)

attribute [local instance] quasicategory_fibre

local instance (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

variable {B : SSet.{u}} {M N : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B} [InnerFibration m]
  [InnerFibration n] {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}

/-- **Base change at each vertex.**  Let families of functors `ρ` and `σ` over `B` take `f` to `F`.
Over a vertex they are functors `w` and `v`, and `F` is a functor `U`, up to equivalence.  If the
counit of `f` stays universal for `U`, then `ρ` and `σ` take the right adjoint of `f` to that
of `F`. -/
theorem equivalent_whiskerLeft_rightAdjoint (hadj : adj.IsOver m n) {K L : SSet.QCat.{u}}
    {f : K ⟶ L} {q : L ⟶ K} (a : InfinityCat.Adjunction f q) {ρ : B ⊗ K.obj ⟶ M.obj}
    (hρ : ρ ≫ m = fst _ _) {σ : B ⊗ L.obj ⟶ N.obj} (hσ : σ ≫ n = fst _ _)
    (e : B ◁ f.hom ≫ σ = ρ ≫ F.hom)
    (h : ∀ s : B _⦋0⦌, ∃ (X Y : SSet.{u}) (_ : Quasicategory Y) (i : X ⟶ fibre m s)
      (j : Y ⟶ fibre n s) (U : X ⟶ Y) (w : K.obj ⟶ X) (v : L.obj ⟶ Y), IsEquivalence i ∧
        IsEquivalence j ∧ i ≫ (fibre m s).ι ≫ F.hom = U ≫ j ≫ (fibre n s).ι ∧
        lift (SSet.const s) (𝟙 _) ≫ ρ = w ≫ i ≫ (fibre m s).ι ∧
        lift (SSet.const s) (𝟙 _) ≫ σ = v ≫ j ≫ (fibre n s).ι ∧ f.hom ≫ v = w ≫ U ∧
        ∀ x V H₀ H₁, Function.Bijective
          fun g : V ⟶ (mapHo (q.hom ≫ w)).obj (HomotopyCategory.mk x) => (mapHo U).map g ≫
            (homotopyHo (f := (q.hom ≫ w) ≫ U) (g := v) (a.counit ≫ v) H₀ H₁).app
              (HomotopyCategory.mk x)) :
    AreNaturallyEquivalentOver m (B ◁ q.hom ≫ ρ) (σ ≫ G.hom) := by
  let T := lift (fst _ _ ≫ fst _ _) (snd B _ ▷ Δ[1] ≫ a.counit) ≫ σ
  have hρ' : (B ◁ q.hom ≫ ρ) ≫ m = fst _ _ := by rw [Category.assoc, hρ, whiskerLeft_fst]
  have hT : T ≫ n = fst _ _ ≫ fst _ _ := by rw [Category.assoc, hσ, lift_fst]
  refine equivalent_comp_rightAdjoint_of_bijective hadj hρ' hσ (T := T) ?_ ?_ hT
    fun s x v T₀ T₁ => ?_
  · rw [Category.assoc, ← e, comp_lift_assoc, ι₀_fst_assoc, ι₀_comp_assoc, a.ι₀_counit,
      ← whiskerLeft_comp_assoc]
    rfl
  · rw [comp_lift_assoc, ι₁_fst_assoc, ι₁_comp_assoc, a.ι₁_counit, Category.comp_id, lift_fst_snd,
      Category.id_comp]
  obtain ⟨X, Y, _, i, j, U, w, v, hi, hj, hU, hw, hv, hf, h⟩ := h s
  let c : L.obj ⟶ fibre (fst B L.obj) s :=
    Subcomplex.lift (lift (SSet.const s) (𝟙 _)) (range_le_fibre _ _ _ (lift_fst _ _))
  have hc : c ≫ (fibre _ _).ι = lift (SSet.const s) (𝟙 _) := Subcomplex.lift_ι _ _
  obtain ⟨y, rfl⟩ : ∃ y, c.app _ y = x :=
    ⟨x.1.2, Subtype.ext (Prod.ext ((SSet.const_app_vertex s x.1.2).trans
      ((vertex_mem_fibre_iff _ _ _).1 x.2).symm) rfl)⟩
  refine bijective_mapHo_comp_of_isEquivalence hi hj ?_ T₀ T₁ (f₀ := q.hom ≫ w)
    (H := a.counit ≫ v) (by rw [reassoc_of% a.ι₀_counit, hf, Category.assoc])
    (by rw [reassoc_of% a.ι₁_counit]) ?_ ?_ (fun V => h y V _ _) _
  · rw [← cancel_mono (fibre n s).ι, Category.assoc, Category.assoc, ← hU]
    exact congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)
  · rw [← cancel_mono (fibre m s).ι, Category.assoc, Category.assoc, Category.assoc, ← hw]
    refine (congrArg (c ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [reassoc_of% hc, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.id_comp,
      Category.comp_id]
  · rw [← cancel_mono (fibre n s).ι, Category.assoc, Category.assoc, Category.assoc, ← hv,
      fibreTransformation_ι, ← comp_whiskerRight_assoc, hc, comp_lift_assoc, whiskerRight_fst_assoc,
      lift_fst, comp_const, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp,
      comp_lift_assoc, comp_const, Category.comp_id]

end SatakeTheory.CoarseFunctor

end
