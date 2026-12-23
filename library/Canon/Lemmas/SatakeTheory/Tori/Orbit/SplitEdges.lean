import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.FreeSections.DiscreteCone
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates

/-!
# Right adjoints and coCartesian edges along arrows by which the fibres split

Let a map of families keep the colours up to equivalence, and let `g` be an arrow such that an
object over its source is a pair of colours and an object over its target.  A right adjoint of the
map over the base keeps coCartesian edges along `g`, and along `f` as soon as it does along `f ≫ g`.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.isStronglyCocartesian_map_of_adjunction`: the first statement for ordinary
  categories.
* `SatakeTheory.isHomLift_counit`: counits over the base.
* `SatakeTheory.isCoCartesianEdge_rightAdjoint_of_split`
* `SatakeTheory.isCoCartesianEdge_rightAdjoint_of_comp`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

namespace SatakeTheory

section Categories

open CategoryTheory Functor Category IsHomLift SegalAction LinearHom

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- **Right adjoints over the base preserve cocartesian arrows** along the arrows of Segal's
condition, and their counits at the sources lie over isomorphisms. -/
theorem isStronglyCocartesian_map_of_adjunction (hr : IsTensored q r o T)
    (hr' : IsTensored q r' o T) (F : LinearHom q r r') {K : 𝒩 ⥤ 𝒳} (adj : F.toFunctor ⊣ K)
    (hK : ∀ {R S : 𝒟} (f : R ⟶ S) {n n' : 𝒩} (φ : n ⟶ n'),
      (r' ⋙ q).IsHomLift f φ → (r ⋙ q).IsHomLift f (K.map φ))
    (hε : ∀ n : 𝒩, (r' ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj n)) (adj.counit.app n))
    {d : 𝒟} (t : d ⟶ o) (ht : T t) {n n' : 𝒩} (φ : n ⟶ n')
    (hφ : (r' ⋙ q).IsStronglyCocartesian t φ) :
    (r ⋙ q).IsStronglyCocartesian t (K.map φ) ∧ IsIso (r'.map (adj.counit.app n)) := by
  have hKφ := hK t φ hφ.toIsHomLift
  obtain rfl : (r' ⋙ q).obj n = d := domain_eq (r' ⋙ q) t φ
  obtain rfl : (r' ⋙ q).obj n' = o := codomain_eq (r' ⋙ q) t φ
  let L := F.toFunctor
  let ε : ∀ m, L.obj (K.obj m) ⟶ m := adj.counit.app
  have hεm : ∀ m, (r' ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj m)) (ε m) := hε
  have hεφ : L.map (K.map φ) ≫ ε n' = ε n ≫ φ := adj.counit.naturality φ
  have hrε : q.IsHomLift (𝟙 ((r' ⋙ q).obj n)) (r'.map (ε n)) := SegalAction.isHomLift_map _ _
  have ext : ∀ {y : 𝒳} {m : 𝒩} {a b : y ⟶ K.obj m}, L.map a ≫ ε m = L.map b ≫ ε m → a = b :=
    fun {y m a b} h => (adj.homEquiv y m).symm.injective
      ((adj.homEquiv_counit _ _ _).trans (h.trans (adj.homEquiv_counit _ _ _).symm))
  let j := F.overIso.app (K.obj n)
  have hj : q.IsHomLift (𝟙 _) j.hom := F.isHomLift_app (K.obj n) (domain_eq (r ⋙ q) t (K.map φ))
  -- the pair of the colours of `n` and of `K n'`
  obtain ⟨x, c, i, hc, hi⟩ : ∃ (x : 𝒳) (c : x ⟶ K.obj n') (i : r.obj x ≅ r'.obj n),
    (r ⋙ q).IsStronglyCocartesian t c ∧ q.IsHomLift (𝟙 _) i.hom :=
      hr.exists_pair t ht (r'.obj n) rfl (Fiber.mk (codomain_eq (r ⋙ q) t (K.map φ)))
  have hFx := F.isHomLift_app x (domain_eq (r ⋙ q) t c)
  have hLc : (r' ⋙ q).IsHomLift t (L.map c) := F.isHomLift_map t c
  -- an arrow from it to `K n`
  obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := hr'.existsUnique_lift t ht φ hφ (𝟙 _) (F.overIso.hom.app x ≫ i.hom)
    (L.map c ≫ ε n') inferInstance (by rw [id_comp]; infer_instance)
  obtain ⟨v, hv⟩ : ∃ v : x ⟶ K.obj n, L.map v ≫ ε n = u :=
    ⟨adj.homEquiv x n u, (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  have hvφ : v ≫ K.map φ = c := ext (by rw [L.map_comp, assoc, hεφ, reassoc_of% hv, hu₂])
  -- and one back
  obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := hr.existsUnique_lift t ht c hc (𝟙 _)
    (j.inv ≫ r'.map (ε n) ≫ i.inv) (K.map φ) inferInstance (by rw [id_comp]; infer_instance)
  have hvw : v ≫ w = 𝟙 x := by
    refine (hr.existsUnique_lift t ht c hc (𝟙 _) (𝟙 _) c (IsHomLift.id (domain_eq (r ⋙ q) t c))
      (by rw [id_comp]; infer_instance)).unique ⟨?_, ?_⟩ ⟨r.map_id x, id_comp c⟩
    · have h : r.map v ≫ j.inv = (F.overIso.app x).inv ≫ r'.map (L.map v) :=
        (F.overIso.inv.naturality v)
      rw [r.map_comp, hw₁, reassoc_of% h, ← r'.map_comp_assoc, hv, hu₁]
      simp
    · rw [assoc, hw₂, hvφ]
  have hwv : w ≫ v = 𝟙 _ := by
    refine ext ?_
    rw [L.map_comp, assoc, hv, L.map_id, id_comp]
    refine (hr'.existsUnique_lift t ht φ hφ (𝟙 _) (r'.map (ε n)) (ε n ≫ φ) hrε
      (by rw [id_comp]; infer_instance)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · have h : r'.map (L.map w) ≫ F.overIso.hom.app x = j.hom ≫ r.map w := F.map_eq w
      rw [r'.map_comp, hu₁, reassoc_of% h, hw₁]
      simp
    · rw [assoc, hu₂, ← L.map_comp_assoc, hw₂, hεφ]
  have : IsIso w := ⟨v, hwv, hvw⟩
  have hw : (r ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj n)) w := by
    have : q.IsHomLift (𝟙 ((r' ⋙ q).obj n)) (r.map w) := hw₁ ▸ inferInstance
    exact isHomLift_of_map _ _
  have := IsStronglyCocartesian.of_isIso (r ⋙ q) (𝟙 ((r' ⋙ q).obj n)) w
  refine ⟨?_, ?_⟩
  · rw [← hw₂, ← id_comp t]
    infer_instance
  · have h : j.hom ≫ r.map w ≫ i.hom = r'.map (ε n) := by simp [hw₁]
    exact h ▸ inferInstance

end Categories

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.SegalFibration CategoryTheory.SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.FreeSections (app_edge_of_isHomLift)
open InfinityCat.MapEdge (component)

variable {D : Type u} [Category.{0} D] {C : SSet.{u}} {p : C ⟶ nerve D}

section

variable {M N : SSet.{u}} {κ : M ⟶ C} {γ : N ⟶ C}

/-- A map of families that keeps the colours up to equivalence, on homotopy categories. -/
theorem exists_linearHom (hp : IsCoCartesianFibration p) (hM : IsCoCartesianFibration (κ ≫ p))
    (hN : IsCoCartesianFibration (γ ≫ p)) (P : M ⟶ N)
    (hP : AreNaturallyEquivalentOver p (P ≫ γ) κ)
    (hPc : ∀ e, IsCoCartesianEdge (κ ≫ p) e → IsCoCartesianEdge (γ ≫ p) (P.app _ e)) :
    ∃ F : LinearHom (indexFunctor p) (mapHo κ) (mapHo γ), F.toFunctor = mapHo P := by
  have := hp.1
  have := hM.1
  have := hN.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration (κ ≫ p)
  have := quasicategory_of_innerFibration (γ ≫ p)
  obtain ⟨H, hH, H₀, H₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 hP
  have hPκ : P ≫ γ ≫ p = κ ≫ p := by
    rw [← H₁, Category.assoc, hH.comp_eq, ι₁_fst_assoc, Category.assoc]
  have hi : ∀ k : M _⦋0⦌, IsInvertibleEdge (component H H₀ H₁ k) := fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (component H H₀ H₁ k).edge) rfl
      (CatTransfer.isInvertibleTransformation_of_isVerticalHomotopy hH k)
  have hiso : ∀ x, IsIso ((homotopyHo H H₀ H₁).app x) := fun x => by
    obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
    exact (isInvertibleEdge_iff_isIso_class _).1 (hi k)
  have := NatIso.isIso_of_isIso_app (homotopyHo H H₀ H₁)
  have hk : ∀ k : M _⦋0⦌, p.app _ (component H H₀ H₁ k).edge =
      ComposableArrows.mk₁ (𝟙 (nerveEquiv (p.app _ (κ.app _ k)))) := fun k => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hH.comp_eq, component_fst_comp, Category.assoc, hPκ]
    exact (mk₁_id_eq _).symm
  refine ⟨{
    toFunctor := mapHo P
    overIso := eqToIso (mapHo_comp P γ).symm ≪≫ asIso (homotopyHo H H₀ H₁)
    isHomLift_overIso := fun x => ?_
    map_cocartesian := fun f x y φ hφ => ?_ }, rfl⟩
  · obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective x
    have h := isHomLift_homMk p (component H H₀ H₁ k) _ (hk k)
    have e : (eqToIso (mapHo_comp P γ).symm ≪≫ asIso (homotopyHo H H₀ H₁)).hom.app
        (HomotopyCategory.mk k) = HomotopyCategory.homMk (component H H₀ H₁ k).toTruncated :=
      (congrArg (· ≫ (homotopyHo H H₀ H₁).app (HomotopyCategory.mk k))
        (eqToHom_app (mapHo_comp P γ).symm _)).trans (Category.id_comp _)
    rw [e]
    exact h
  · rw [mapHo_comp_indexFunctor] at hφ ⊢
    exact isStronglyCocartesian_map hM P hPκ hPc f φ hφ

/-- Segal's condition along one arrow, on homotopy categories. -/
theorem isTensored_of_arrow (hp : IsCoCartesianFibration p) (hM : IsCoCartesianFibration (κ ≫ p))
    (hκ : ∀ e, IsCoCartesianEdge (κ ≫ p) e → IsCoCartesianEdge p (κ.app _ e)) {Y Z : D} (g : Y ⟶ Z)
    {a : (fibre (κ ≫ p) (nerveEquiv.symm Y) : SSet.{u}) ⟶ fibre (κ ≫ p) (nerveEquiv.symm Z)}
    (ha : IsAssociatedFunctor (κ ≫ p) (nerve.edgeMk g) a)
    (h : IsEquivalence (lift (fibreMap κ (rfl : κ ≫ p = _) (nerveEquiv.symm Y)) a)) :
    IsTensored (indexFunctor p) (mapHo κ) Z fun d t => (⟨d, t⟩ : Σ d, d ⟶ Z) = ⟨Y, g⟩ :=
  isTensored hM hp hκ fun _ _ ht => ⟨nerveEquiv.symm Y, nerve.edgeMk g, g, a, ht, rfl, ha, h⟩

end

section

variable {M N : SSet.QCat.{u}} {pM : M.obj ⟶ nerve D} {pN : N.obj ⟶ nerve D} {κ : M.obj ⟶ C}
  {γ : N.obj ⟶ C} {P : M ⟶ N} {ρ : N ⟶ M} {adj : InfinityCat.Adjunction P ρ}
  (hadj : adj.IsOver pM pN)

include hadj in
/-- **The counit over the base**, on homotopy categories, lies over identities. -/
theorem isHomLift_counit (hγ : γ ≫ p = pN) (n) : (mapHo γ ⋙ indexFunctor p).IsHomLift
    (𝟙 ((mapHo γ ⋙ indexFunctor p).obj n)) (adj.homotopyCategoryAdjunction.counit.app n) := by
  subst hγ
  obtain ⟨n, rfl⟩ : ∃ m : N.obj _⦋0⦌, HomotopyCategory.mk m = n := HomotopyCategory.mk_surjective n
  have h := isHomLift_homMk (γ ≫ p) (TwoCells.componentEdge (f := ρ ≫ P) (g := 𝟙 N) adj.counit
    adj.ι₀_counit adj.ι₁_counit n) (𝟙 (nerveEquiv ((γ ≫ p).app _ n))) (by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, hadj.2.2.2.1, component_fst_comp]
      exact (mk₁_id_eq _).symm)
  rw [mapHo_comp_indexFunctor]
  exact h

variable (hp : IsCoCartesianFibration p) (hκp : κ ≫ p = pM) (hγp : γ ≫ p = pN)
  (hM : IsCoCartesianFibration pM) (hN : IsCoCartesianFibration pN)
  (hP : AreNaturallyEquivalentOver p (P.hom ≫ γ) κ)
  (hPc : ∀ e, IsCoCartesianEdge pM e → IsCoCartesianEdge pN (P.hom.app _ e))
  (hκ : ∀ e, IsCoCartesianEdge pM e → IsCoCartesianEdge p (κ.app _ e))
  (hγ : ∀ e, IsCoCartesianEdge pN e → IsCoCartesianEdge p (γ.app _ e)) {X Y Z : D} {g : Y ⟶ Z}
  {a : (fibre pM (nerveEquiv.symm Y) : SSet.{u}) ⟶ fibre pM (nerveEquiv.symm Z)}
  (ha : IsAssociatedFunctor pM (nerve.edgeMk g) a)
  (hA : IsEquivalence (lift (fibreMap κ hκp (nerveEquiv.symm Y)) a))
  {b : (fibre pN (nerveEquiv.symm Y) : SSet.{u}) ⟶ fibre pN (nerveEquiv.symm Z)}
  (hb : IsAssociatedFunctor pN (nerve.edgeMk g) b)
  (hB : IsEquivalence (lift (fibreMap γ hγp (nerveEquiv.symm Y)) b))

include hadj hp hM hN hP hPc hκ hγ ha hA hb hB

/-- **Right adjoints over the base keep coCartesian edges** along an arrow by which the fibres
split. -/
theorem isCoCartesianEdge_rightAdjoint_of_split {e : N.obj _⦋1⦌} (he : IsCoCartesianEdge pN e)
    (heg : pN.app _ e = ComposableArrows.mk₁ g) : IsCoCartesianEdge pM (ρ.hom.app _ e) := by
  subst hκp hγp
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  obtain ⟨⟨L, i, hi, hc⟩, (rfl : L = mapHo P.hom)⟩ := exists_linearHom hp hM hN P.hom hP hPc
  let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
  have hE : (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian g
      (HomotopyCategory.homMk E.toTruncated) := by
    rw [mapHo_comp_indexFunctor]
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E) he g heg
  have hρ : mapHo ρ.hom ⋙ indexFunctor (κ ≫ p) = indexFunctor (γ ≫ p) := by
    rw [mapHo_comp_indexFunctor, hadj.2.1]
  have key := isStronglyCocartesian_map_of_adjunction (isTensored_of_arrow hp hM hκ g ha hA)
    (isTensored_of_arrow hp hN hγ g hb hB) (⟨mapHo P.hom, i, hi, hc⟩ : LinearHom (indexFunctor p)
      (mapHo κ) (mapHo γ)) (K := mapHo ρ.hom) adj.homotopyCategoryAdjunction
    (fun f n n' φ hφ => by
      rw [mapHo_comp_indexFunctor] at hφ ⊢
      rw [← hρ] at hφ
      exact isHomLift_map_of_comp _ _ f φ)
    (isHomLift_counit hadj rfl) g rfl _ hE
  rw [mapHo_comp_indexFunctor] at key
  exact isCoCartesianEdge_of_isStronglyCocartesian hM (E.map ρ.hom) g (he := key.1)

/-- **Right adjoints over the base that keep the colours** keep coCartesian edges along `f` as soon
as they do along `f ≫ g`, for an arrow `g` by which the fibres split. -/
theorem isCoCartesianEdge_rightAdjoint_of_comp (hρ : AreNaturallyEquivalentOver p (ρ.hom ≫ κ) γ)
    (f : X ⟶ Y) (h : ∀ e, IsCoCartesianEdge pN e → pN.app _ e = ComposableArrows.mk₁ (f ≫ g) →
      IsCoCartesianEdge pM (ρ.hom.app _ e)) {e : N.obj _⦋1⦌} (he : IsCoCartesianEdge pN e)
    (hef : pN.app _ e = ComposableArrows.mk₁ f) : IsCoCartesianEdge pM (ρ.hom.app _ e) := by
  subst hκp hγp
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  have := hp.1
  have := quasicategory_of_innerFibration p
  have hover : ∀ e : N.obj _⦋1⦌, (κ ≫ p).app _ (ρ.hom.app _ e) = (γ ≫ p).app _ e := fun e =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hadj.2.1 (op ⦋1⦌)) e
  let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
  have hE := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E) he f hef
  obtain ⟨e', he₁, heg, he'⟩ := hN.2 (N.obj.δ 0 e) (ComposableArrows.mk₁ g) (by
    rw [δ_naturality_apply, hef]
    exact ComposableArrows.ext₀ rfl)
  let E' : Edge (N.obj.δ 0 e) (N.obj.δ 0 e') := Edge.mk e' he₁ rfl
  have hE' := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E') he' g heg
  obtain ⟨K, hK⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk E.toTruncated ≫ HomotopyCategory.homMk E'.toTruncated)
  have hKs : (indexFunctor (γ ≫ p)).IsStronglyCocartesian (f ≫ g)
      (HomotopyCategory.homMk K.toTruncated) := by
    rw [hK]
    infer_instance
  have hKρ : HomotopyCategory.homMk (K.map ρ.hom).toTruncated =
      HomotopyCategory.homMk (E.map ρ.hom).toTruncated ≫
        HomotopyCategory.homMk (E'.map ρ.hom).toTruncated :=
    (congrArg (mapHo ρ.hom).map hK).trans ((mapHo ρ.hom).map_comp _ _)
  have hρK := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := K.map ρ.hom)
    (h K.edge (isCoCartesianEdge_of_isStronglyCocartesian hN K (f ≫ g)) (app_edge_of_isHomLift K _))
    (f ≫ g) ((hover _).trans (app_edge_of_isHomLift K _))
  have hρE' := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E'.map ρ.hom)
    (isCoCartesianEdge_rightAdjoint_of_split hadj hp rfl rfl hM hN hP hPc hκ hγ ha hA hb hB he' heg)
    g ((hover _).trans heg)
  have hcE := IsCoCartesianEdge.isStronglyCocartesian_homMk (p := p) (e := (E.map ρ.hom).map κ)
    ((hρ.isCoCartesianEdge_app_iff hp e).2 (hγ _ he)) f ((hover _).trans hef)
  have hl := isHomLift_homMk (κ ≫ p) (E.map ρ.hom) f ((hover _).trans hef)
  rw [← mapHo_comp_indexFunctor] at hρK hρE' hl
  have := (isTensored_of_arrow hp hM hκ g ha hA).isStronglyCocartesian_of_comp f g rfl
    (HomotopyCategory.homMk (E.map ρ.hom).toTruncated)
    (HomotopyCategory.homMk (E'.map ρ.hom).toTruncated) hcE (hKρ ▸ hρK)
  rw [mapHo_comp_indexFunctor] at this
  exact isCoCartesianEdge_of_isStronglyCocartesian hM (E.map ρ.hom) f

end

end SatakeTheory
