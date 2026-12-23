import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows

/-!
# Maps from exterior products to sheaves of parameters

Let `S` be an affine prestack of parameters and `Z` a finite product of schemes `X i`.  On the
products of `S` with the de Rham prestacks of the factors let bundles be tensored with crystals that
are induced from charts.  Then the maps from the exterior product of these sheaves to a connective
sheaf from `S` are sums of products of forms on the factors and sections on `S`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isStronglyInitial_prod`: products of affine prestacks are affine.
* `SatakeTheory.CoarseFunctor.mem_formProducts_prod`: maps from products of two sheaves.
* `SatakeTheory.CoarseFunctor.mem_formProducts_exteriorProduct`: finitely many sheaves.
* `SatakeTheory.CoarseFunctor.exists_sum_exteriorForm`: bundles tensored with induced crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open CategoryTheory.Limits (IsLimit Fan)
open SatakeTheory.Tori LanglandsTheory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Squares

variable {k : Type u} [Field k] (S : Prestack k) {V : Prestack k}

/-- The projection to one factor of a product is an isomorphism if the other factor is the point. -/
theorem isIso_prodFst (hV : IsIso (toPoint V)) : IsIso (prod.fst S V) :=
  ⟨prod.lift (𝟙 S) (toPoint S ≫ inv (toPoint V)), prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
    ((cancel_mono (toPoint V)).1 (toPoint_ext _ _)), prod.lift_fst _ _⟩

/-- A map to one factor of a product, as a base change over the product. -/
theorem exists_chartSquare {W Z : Prestack k} {z₁ : Z ⟶ W} {z₂ : Z ⟶ V}
    (hZ : IsIso (prod.lift z₁ z₂)) {Y : Prestack k} (d : Y ⟶ V) :
    ∃ g : prod (prod S W) Y ⟶ prod S Z, g ≫ prod.map (𝟙 S) z₁ = prod.fst _ Y ∧
      g ≫ prod.map (𝟙 S) z₂ = prod.map (prod.fst S W) (𝟙 Y) ≫ prod.map (𝟙 S) d ∧
      g ≫ prod.fst S Z = prod.map (prod.fst S W) (𝟙 Y) ≫ prod.fst S Y ∧
      IsPullback (Hom.points (prod.map (prod.fst S W) (𝟙 Y))) (Hom.points g)
        (Hom.points (prod.map (𝟙 S) d)) (Hom.points (prod.map (𝟙 S) z₂)) := by
  let i := prod.lift z₁ z₂
  have : IsIso (prod.map (𝟙 S) i) := ⟨prod.map (𝟙 S) (inv i),
    by rw [prod.map_id_comp, IsIso.hom_inv_id, prod.map_id_id],
    by rw [prod.map_id_comp, IsIso.inv_hom_id, prod.map_id_id]⟩
  let e : prod S Z ⟶ prod (prod S W) V := prod.map (𝟙 S) i ≫ (prodAssoc S W V).inv
  have he₁ : e ≫ prod.fst _ V = prod.map (𝟙 S) z₁ := by
    rw [Category.assoc, prodAssoc, prod.lift_fst, prodMap_comp_prodMap, Category.comp_id,
      prod.lift_fst]
  have he₂ : e ≫ prod.snd _ V = prod.snd S Z ≫ z₂ := by
    rw [Category.assoc, prodAssoc, prod.lift_snd, ← Category.assoc, prod.map_snd, Category.assoc,
      prod.lift_snd]
  obtain ⟨g, hg⟩ : ∃ g, g ≫ e = prod.map (𝟙 (prod S W)) d := ⟨prod.map (𝟙 _) d ≫ inv e, by simp⟩
  have h₁ : g ≫ prod.map (𝟙 S) z₁ = prod.fst (prod S W) Y := by
    rw [← he₁, reassoc_of% hg, prod.map_fst, Category.comp_id]
  have h₂ : g ≫ prod.snd S Z ≫ z₂ = prod.snd (prod S W) Y ≫ d := by
    rw [← he₂, reassoc_of% hg, prod.map_snd]
  have h₃ : g ≫ prod.fst S Z = prod.map (prod.fst S W) (𝟙 Y) ≫ prod.fst S Y := by
    have h : prod.map (𝟙 S) z₁ ≫ prod.fst S W = prod.fst S Z :=
      (prod.map_fst _ _).trans (Category.comp_id _)
    rw [← h, reassoc_of% h₁, prod.map_fst]
  have h₄ : g ≫ prod.map (𝟙 S) z₂ = prod.map (prod.fst S W) (𝟙 Y) ≫ prod.map (𝟙 S) d := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.map_fst, Category.comp_id,
        Category.comp_id, h₃]
    · rw [Category.assoc, Category.assoc, prod.map_snd, prod.map_snd, h₂, ← Category.assoc,
        prod.map_snd, Category.comp_id]
  refine ⟨g, h₁, h₄, h₃, IsPullback.of_right ?_ (congrArg Hom.points h₄.symm)
    (isPullback_prodMap_id S d).flip⟩
  have : IsIso (Hom.points e) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e))
  have hg' : Hom.points g ≫ Hom.points e = Hom.points (prod.map (𝟙 (prod S W)) d) :=
    congrArg Hom.points hg
  have he' : Hom.points e ≫ Hom.points (prod.snd (prod S W) V) =
      Hom.points (prod.map (𝟙 S) z₂) ≫ Hom.points (prod.snd S V) :=
    congrArg Hom.points (he₂.trans (prod.map_snd _ _).symm)
  have hb : Hom.points (prod.map (prod.fst S W) (𝟙 Y)) ≫ Hom.points (prod.snd S Y) =
      Hom.points (prod.snd (prod S W) Y) :=
    congrArg Hom.points ((prod.map_snd _ _).trans (Category.comp_id _))
  exact (isPullback_prodMap_id (prod S W) d).flip.of_iso (Iso.refl _) (Iso.refl _)
    (asIso (Hom.points e)).symm (Iso.refl _) (by simp [hb]) (by simp [← hg']) (by simp)
      (by simp [← he'])

end Squares

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {S V W Z Y : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)

section

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)

include hw hy in
/-- **Products of affine prestacks** are affine. -/
theorem exists_isStronglyInitial_prod :
    ∃ z : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial z := by
  have := quasicategory_dgPoints S
  let p := dgPointsMap (prod.fst S Y)
  have hp : IsAffineMorphism p := isAffineMorphism_dgPointsMap _ (leftFibrations_points_prodFst S Y)
    (isEquivalence_toAnimated k) (isAffineMorphism_points_prodFst hy S)
  exact (exists_isStronglyInitial_iff_of_iso (asIso (Limits.pullback.snd (𝟙 _) p))).1
    (hp.exists_isStronglyInitial_pullback (MorphismProperty.id_mem leftHornInclusions.rlp _) hw)

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

include hy in
/-- On an affine prestack connective sheaves with connective duals have dual bases. -/
theorem exists_affineDualBasis {K K' U : ColoursQCoh hm Y} [ExactPairing K K']
    (hK : toSkeleton K ∈ connectiveClasses Y) (hK' : toSkeleton K' ∈ connectiveClasses Y)
    (e : U ≅ K) :
    ∃ (n : ℕ) (ψ : Fin n → (U ⟶ 𝟙_ _)) (s : Fin n → (𝟙_ _ ⟶ U)), 𝟙 U = ∑ j, ψ j ≫ s j := by
  obtain ⟨n, a, a', h⟩ := exists_sum_tensorSection hy hK hK' (η_ K K')
  refine ⟨n, fun j => e.hom ≫ (λ_ K).inv ≫ a' j ▷ K ≫ ε_ K K', fun j => a j ≫ e.inv, ?_⟩
  have h₁ := congrArg (fun f => e.hom ≫ f ≫ e.inv) (id_eq_sum_of_coevaluation h)
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₁

include hw hy in
/-- **Maps from exterior products of two sheaves.**  If the maps from `T'` are sums of products of
forms and sections, then so are the maps from the exterior product of `T'` with a sheaf `T` that is
induced from an affine chart. -/
theorem mem_formProducts_prod {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d)
    (hd' : leftFibrations (Hom.points d)) {z₁ : Z ⟶ W} {z₂ : Z ⟶ V} (hZ : IsIso (prod.lift z₁ z₂))
    {T : ColoursQCoh hm (prod S V)} {U : ColoursQCoh hm (prod S Y)}
    {u : U ⟶ (pullbackColourMap hm (prod.map (𝟙 S) d)).obj T}
    (hu : (pullbackColourMap hm (prod.map (𝟙 S) d)).IsUniversalArrowTo u) {n : ℕ}
    {ψ : Fin n → (U ⟶ 𝟙_ _)} {s : Fin n → (𝟙_ _ ⟶ U)} (hU : 𝟙 U = ∑ j, ψ j ≫ s j)
    {T' : ColoursQCoh hm (prod S W)} {κ : Type*} {f : κ → (T' ⟶ 𝟙_ _)}
    (h : ∀ N, toSkeleton N ∈ connectiveClasses S →
      ∀ t, t ∈ formProducts (pullbackColourMap hm (prod.fst S W)) f N)
    {N : ColoursQCoh hm S} (hN : toSkeleton N ∈ connectiveClasses S)
    (φ : (pullbackColourMap hm (prod.map (𝟙 S) z₂)).obj T ⊗
      (pullbackColourMap hm (prod.map (𝟙 S) z₁)).obj T' ⟶
        (pullbackColourMap hm (prod.fst S Z)).obj N) :
    φ ∈ formProducts (pullbackColourMap hm (prod.fst S Z)) (fun i : (T ⟶ 𝟙_ _) × κ =>
      (((pullbackColourMap hm (prod.map (𝟙 S) z₂)).map i.1 ≫ η _) ⊗ₘ
        ((pullbackColourMap hm (prod.map (𝟙 S) z₁)).map (f i.2) ≫ η _)) ≫ (λ_ _).hom) N := by
  obtain ⟨g, h₁, h₂, h₃, sq⟩ := exists_chartSquare S hZ d
  -- base change of the push-forward along the chart
  have hr := leftFibrations_points_prodFst S Y
  have hr' := isAffineMorphism_points_prodFst hy S
  obtain ⟨R₀, adj₀, ⟨i⟩⟩ := exists_iso_tensorRight_of_affine hm (prod.fst S Y) hr hr'
  obtain ⟨R, adj, -⟩ := exists_affineProjection hm (prod.fst (prod S W) Y)
    (leftFibrations_points_prodFst (prod S W) Y) (isAffineMorphism_points_prodFst hy (prod S W))
  have w₁ : prod.map (prod.fst S W) (𝟙 Y) ≫ prod.fst S Y = prod.fst (prod S W) Y ≫ prod.fst S W :=
    prod.map_fst _ _
  obtain ⟨e, _, -, he⟩ := exists_baseChangeSquare hm (prod.fst S Y) hr hr' (prod.fst S W) w₁
    (isPullback_points_of_bases (isPullback_points_prodFst S Y)
      (isPullback_points_prodFst (prod S W) Y) w₁ ((prod.map_snd _ _).trans (Category.comp_id _)))
  have := he adj₀ adj ((pullbackColourMap hm (prod.fst S Y)).obj N)
  have hN' : toSkeleton (R₀.obj ((pullbackColourMap hm (prod.fst S Y)).obj N)) ∈
      connectiveClasses S := by
    have h₄ : toSkeleton (R₀.obj ((pullbackColourMap hm (prod.fst S Y)).obj N)) =
        toSkeleton N * toSkeleton (R₀.obj (𝟙_ _)) :=
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.app N⟩).trans
        (Skeleton.toSkeleton_tensorObj N _)
    exact h₄ ▸ mul_mem hN (toSkeleton_pushforward_mem_connectiveClasses hr hr' adj₀)
  -- the squares of pullbacks
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨τ, _, hτ⟩ : ∃ τ : pullbackColourMap hm (prod.map (𝟙 S) d) ⋙
      pullbackColourMap hm (prod.map (prod.fst S W) (𝟙 Y)) ≅
        pullbackColourMap hm (prod.map (𝟙 S) z₂) ⋙ pullbackColourMap hm g,
      NatTrans.IsMonoidal τ.hom ∧ ∀ A, ∃ h, τ.hom.app A = eqToHom h := by
    obtain ⟨τ, h, hτ⟩ := exists_colourPullback_square h₂.symm
    exact ⟨τ, h, fun A => ⟨_, hτ A⟩⟩
  obtain ⟨σ, _⟩ : ∃ σ : pullbackColourMap hm (prod.fst S Y) ⋙
      pullbackColourMap hm (prod.map (prod.fst S W) (𝟙 Y)) ≅
        pullbackColourMap hm (prod.fst S Z) ⋙ pullbackColourMap hm g,
      NatTrans.IsMonoidal σ.hom := by
    obtain ⟨σ, h, -⟩ := exists_colourPullback_square h₃.symm
    exact ⟨σ, h⟩
  obtain ⟨ρ, _⟩ : ∃ ρ : pullbackColourMap hm (prod.map (𝟙 S) z₁) ⋙ pullbackColourMap hm g ≅
      pullbackColourMap hm (prod.fst (prod S W) Y), NatTrans.IsMonoidal ρ.hom :=
    h₁ ▸ ⟨pullbackColourMapComp hm g _, inferInstance⟩
  -- the universal arrow over the product
  have hc := (isPullback_prodMap_id S d).flip
  refine mem_formProducts_tensor τ.hom σ ρ hu (isUniversalArrowTo_pullback_tensor
    (hd.of_isPullback hd' hc) (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hc hd')
      sq hτ hu _) hU (fun t => ?_)
        (fun χ => mem_formProducts_of_exchange adj₀ adj e.hom (fun t => h _ hN' t) χ) φ
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_prod hw hy
  obtain ⟨n, c, a, rfl⟩ := exists_sum_pulledSection hw hz (prod.fst S Y) hN t
  exact sum_mem fun i _ => AddSubmonoid.subset_closure ⟨(c i, a i), rfl⟩

end

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Forms on pullbacks along composites. -/
theorem exists_pullback_iso_of_form {A B C : Prestack k} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C}
    (h : a ≫ b = c) (T : ColoursQCoh hm C) :
    ∃ e : (pullbackColourMap hm a).obj ((pullbackColourMap hm b).obj T) ≅
      (pullbackColourMap hm c).obj T, ∀ g : T ⟶ 𝟙_ _, e.hom ≫ (pullbackColourMap hm c).map g ≫ η _ =
        (pullbackColourMap hm a).map ((pullbackColourMap hm b).map g ≫ η _) ≫ η _ := by
  subst h
  exact ⟨(pullbackColourMapComp hm a b).app T, fun g => by
    simpa using app_map_form (pullbackColourMapComp hm a b).hom g⟩

variable {ι : Type*} [Finite ι] {X : ι → Over (Spec (CommRingCat.of k))} {Y : ι → Prestack k}
  {d : ∀ i, Y i ⟶ (schemeDeRham k).obj (X i)} (hd : ∀ i, IsUniversallyLeftAdjointable (d i))
  (hd' : ∀ i, leftFibrations (Hom.points (d i))) {y : ∀ i, (dgPoints (Y i) : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsStronglyInitial (y i)) {P : ∀ i, ColoursQCoh hm ((schemeDeRham k).obj (X i))}
  {a : ∀ i, 𝟙_ _ ⟶ (pullbackColourMap hm (d i)).obj (P i)}
  (ha : ∀ i, (pullbackColourMap hm (d i)).IsUniversalArrowTo (a i))
  {E E' : ∀ i, ColoursQCoh hm (prod S ((schemeDeRham k).obj (X i)))}
  [∀ i, ExactPairing (E i) (E' i)]
  (hE : ∀ i, toSkeleton (E i) ∈ connectiveClasses _)
  (hE' : ∀ i, toSkeleton (E' i) ∈ connectiveClasses _) {N : ColoursQCoh hm S}
  (hN : toSkeleton N ∈ connectiveClasses S) {Z : Over (Spec (CommRingCat.of k))} {pr : ∀ i, Z ⟶ X i}
  (hZ : IsLimit (Fan.mk Z pr))

include hw hd hd' hy hN hZ

/-- **Maps from exterior products** of sheaves that are induced from affine charts are sums of
products of forms and sections. -/
theorem mem_formProducts_exteriorProduct
    {T : ∀ i, ColoursQCoh hm (prod S ((schemeDeRham k).obj (X i)))}
    (hT : ∀ i, ∃ (U : ColoursQCoh hm (prod S (Y i)))
      (u : U ⟶ (pullbackColourMap hm (prod.map (𝟙 S) (d i))).obj (T i)) (n : ℕ)
      (ψ : Fin n → (U ⟶ 𝟙_ _)) (s : Fin n → (𝟙_ _ ⟶ U)),
        (pullbackColourMap hm (prod.map (𝟙 S) (d i))).IsUniversalArrowTo u ∧
          𝟙 U = ∑ j, ψ j ≫ s j) {l : List ι} (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    (φ : (exteriorProduct
      (fun i => pullbackColourMap hm (prod.map (𝟙 S) ((schemeDeRham k).map (pr i)))) l).obj T ⟶
        (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))).obj N) :
    φ ∈ formProducts (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z)))
      (fun g : ∀ i, T i ⟶ 𝟙_ _ => exteriorForm (fun i => (pullbackColourMap hm
        (prod.map (𝟙 S) ((schemeDeRham k).map (pr i)))).map (g i) ≫ η _) l) N := by
  induction h : l.length generalizing ι Z N with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 h
    have hι : IsEmpty ι := ⟨fun i => List.not_mem_nil (hl' i)⟩
    have hZ' : Limits.IsTerminal Z := .ofUniqueHom (fun A => Limits.Fan.IsLimit.lift hZ isEmptyElim)
      fun A m => Limits.Fan.IsLimit.hom_ext hZ _ _ isEmptyElim
    have : IsIso (toPoint ((schemeDeRham k).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :=
      isIso_of_isIso_points (isIso_proj_schemeDeRham_point k)
    have h₁ : IsIso (toPoint ((schemeDeRham k).obj Z)) := by
      rw [toPoint_ext (toPoint _) ((schemeDeRham k).map (hZ'.uniqueUpToIso Over.mkIdTerminal).hom ≫
        toPoint _)]
      infer_instance
    have := isIso_prodFst S h₁
    have := isEquivalence_pullbackColourMap_of_isIso hm (prod.fst S ((schemeDeRham k).obj Z))
    obtain ⟨x, hx⟩ := (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))).map_surjective
      (η _ ≫ φ)
    refine AddSubmonoid.subset_closure ⟨(isEmptyElim, x), ?_⟩
    change 𝟙 _ ≫ ε _ ≫ (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))).map x = φ
    rw [hx, Category.id_comp]
    exact Functor.Monoidal.ε_η_assoc _ _
  | succ n ih =>
    obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_length_eq_add_one h
    obtain ⟨h₀, hl⟩ := List.nodup_cons.1 hl
    have hne (j) (hj : j ∈ l') : j ≠ i₀ := fun e => h₀ (e ▸ hj)
    obtain ⟨l, rfl⟩ : ∃ l : List {j // j ≠ i₀}, l.map Subtype.val = l' :=
      ⟨l'.attachWith _ hne, List.attachWith_map_subtype_val _⟩
    have := Finite.of_injective _ (Subtype.val_injective (p := fun j => j ≠ i₀))
    let W : Over (Spec (CommRingCat.of k)) := ∏ᶜ fun j : {j // j ≠ i₀} => X j
    let t (j : {j // j ≠ i₀}) : W ⟶ X j := Limits.Pi.π _ j
    have hW : IsLimit (Fan.mk W t) := Limits.productIsProduct _
    obtain ⟨v, hv, ⟨hZ'⟩⟩ := exists_isLimit_binaryFan hZ i₀ hW
    have hmem (j : {j // j ≠ i₀}) : j ∈ l := by
      obtain ⟨j', hj', h⟩ := List.mem_map.1 ((List.mem_cons.1 (hl' j)).resolve_left j.2)
      exact Subtype.ext h ▸ hj'
    let F (i : ι) := pullbackColourMap hm (prod.map (𝟙 S) ((schemeDeRham k).map (pr i)))
    let F' (j : {j // j ≠ i₀}) := pullbackColourMap hm (prod.map (𝟙 S) ((schemeDeRham k).map (t j)))
    have he (j : {j // j ≠ i₀}) : prod.map (𝟙 S) ((schemeDeRham k).map v) ≫
        prod.map (𝟙 S) ((schemeDeRham k).map (t j)) =
          prod.map (𝟙 S) ((schemeDeRham k).map (pr j)) := by
      rw [prod.map_id_comp, ← Functor.map_comp, hv]
    have h₁ (N) (hN : toSkeleton N ∈ connectiveClasses S)
        (φ : (exteriorProduct F' l).obj (fun j => T j) ⟶
          (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj W))).obj N) :
        φ ∈ formProducts (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj W)))
          (fun g : ∀ j : {j // j ≠ i₀}, T j ⟶ 𝟙_ _ =>
            exteriorForm (fun j => (F' j).map (g j) ≫ η (F' j)) l) N :=
      ih (ι := {j // j ≠ i₀}) (X := fun j => X j) (Y := fun j => Y j) (d := fun j => d j)
        (fun j => hd j) (fun j => hd' j) (y := fun j => y j) (fun j => hy j) hN hW
          (T := fun j => T j) (fun j => hT j) (.of_map _ hl) hmem φ (by simpa using h)
    obtain ⟨U, u, m, ψ, s, hu, hU⟩ := hT i₀
    exact mem_formProducts_cons (F := F) (C := T) (F' := F') (C' := fun j => T j)
      (K := fun i => T i ⟶ 𝟙_ _) (s := fun i g => (F i).map g ≫ η (F i))
      (s' := fun j g => (F' j).map g ≫ η (F' j)) (fun j => exists_pullback_iso_of_form (he j) (T j))
      (fun φ => mem_formProducts_prod hw (hy i₀) (hd i₀) (hd' i₀)
        (isIso_prodLift_schemeDeRham hZ') hu hU h₁ hN φ) φ

include ha hE hE'

/-- **Maps from exterior products** to a connective sheaf of parameters are sums of products of
forms. -/
theorem exists_sum_exteriorForm {l : List ι} (hl : l.Nodup) (hl' : ∀ i, i ∈ l)
    (φ : (exteriorProduct
      (fun i => pullbackColourMap hm (prod.map (𝟙 S) ((schemeDeRham k).map (pr i)))) l).obj
        (fun i => E i ⊗ (pullbackColourMap hm (prod.snd S _)).obj (P i)) ⟶
          (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))).obj N) :
    ∃ (n : ℕ) (g : Fin n → ∀ i, E i ⊗ (pullbackColourMap hm (prod.snd S _)).obj (P i) ⟶ 𝟙_ _)
      (x : Fin n → (𝟙_ _ ⟶ N)), φ = ∑ j, exteriorForm (fun i => (pullbackColourMap hm
        (prod.map (𝟙 S) ((schemeDeRham k).map (pr i)))).map (g j i) ≫ η _) l ≫
          ε (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))) ≫
            (pullbackColourMap hm (prod.fst S ((schemeDeRham k).obj Z))).map (x j) := by
  refine exists_sum_of_mem_formProducts (mem_formProducts_exteriorProduct hw hd hd' hy hN hZ
    (fun i => ?_) hl hl' φ)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let c := prod.map (𝟙 S) (d i)
  obtain ⟨e, he⟩ : ∃ e : pullbackColourMap hm (d i) ⋙ pullbackColourMap hm (prod.snd S (Y i)) ≅
      pullbackColourMap hm (prod.snd S _) ⋙ pullbackColourMap hm c,
        ∀ A, ∃ h, e.hom.app A = eqToHom h := by
    obtain ⟨e, -, he⟩ := exists_colourPullback_square (prod.map_snd (𝟙 S) (d i)).symm
    exact ⟨e, fun A => ⟨_, he A⟩⟩
  have hu := isUniversalArrowTo_pullback_tensor (hd i) (hd' i) (isPullback_prodMap_id S (d i)).flip
    he (ha i) (E i)
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_prod hw (hy i)
  have hc {K : ColoursQCoh hm (prod S _)} (hK : toSkeleton K ∈ connectiveClasses _) :
      toSkeleton ((pullbackColourMap hm c).obj K) ∈ connectiveClasses _ :=
    toSkeleton_pullbackColourMap hm c K ▸ pullbackClass_mem_connectiveClasses c hK
  let _ := Functor.Monoidal.mapExactPairing (pullbackColourMap hm c) (E i) (E' i)
  obtain ⟨n, ψ, s, hU⟩ := exists_affineDualBasis hz (hc (hE i)) (hc (hE' i)) (whiskerRightIso
    (Functor.Monoidal.εIso (pullbackColourMap hm (prod.snd S (Y i)))).symm _ ≪≫ λ_ _)
  exact ⟨_, _, n, ψ, s, (Functor.IsUniversalArrowTo.postcomp_iff (β_ _ (E i)).hom _).2 hu, hU⟩

end SatakeTheory.CoarseFunctor

end
