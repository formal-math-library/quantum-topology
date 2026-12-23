import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Carries
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitEdges

/-!
# Right adjoints and coCartesian edges where transport is local

Let a map of families over the nerve of a category have a right adjoint over it, and let `f` be an
arrow of the base.  Suppose that transport along `f` is bijective on the morphisms out of certain
objects and on those out of their images, and that morphisms out of the transports of these objects
see isomorphisms.  Then the right adjoint keeps coCartesian edges over `f`.  This is the case when
transport along `f` is restriction to a part, and the objects are supported there.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.LiftsAlong`: an object whose arrows over `f` factor through cocartesian ones.
* `SatakeTheory.isStronglyCocartesian_map_of_liftsAlong`: the criterion for ordinary categories.
* `SatakeTheory.isCoCartesianEdge_rightAdjoint_of_carries`: the criterion for families.
-/

universe u

open CategoryTheory Functor Category IsHomLift

namespace SatakeTheory

section Categories

variable {𝒟 𝒳 𝒩 A B : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒩] [Category* A] [Category* B]

/-- Arrows out of `Y` over `f` factor uniquely through cocartesian arrows. -/
def LiftsAlong (π : 𝒳 ⥤ 𝒟) {d d' : 𝒟} (f : d ⟶ d') (Y : 𝒳) : Prop :=
  ∀ ⦃x x' : 𝒳⦄ (c : x ⟶ x'), π.IsStronglyCocartesian f c → ∀ g : Y ⟶ x', π.IsHomLift f g →
    ∃! h : Y ⟶ x, π.IsHomLift (𝟙 d) h ∧ h ≫ c = g

variable {π : 𝒳 ⥤ 𝒟} {d d' : 𝒟} {f : d ⟶ d'}

/-- Arrows over `f` out of an object of the fibre factor uniquely through cocartesian arrows if
transport is bijective on its morphisms. -/
theorem liftsAlong_of_bijective {ιA : A ⥤ 𝒳} {ιB : B ⥤ 𝒳} (hA : π.IsFibreModel d ιA)
    (hB : π.IsFibreModel d' ιB) {G : A ⥤ B} (τ : ∀ y, ιA.obj y ⟶ ιB.obj (G.obj y))
    (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m)) {z : A}
    (h : ∀ v, Function.Bijective fun m : z ⟶ v => G.map m) : LiftsAlong π f (ιA.obj z) := by
  intro x x' c hc g hg
  obtain ⟨v, rfl⟩ := hA.exists_obj_eq x (domain_eq π f c)
  have := hτ z
  have := hτ v
  obtain ⟨i, hi, hi'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := f) (τ v) c
  have key : ∀ m : z ⟶ v, ιA.map m ≫ c = τ z ≫ ιB.map (G.map m) ≫ i.hom := fun m => by
    rw [← hi', reassoc_of% hnat]
  obtain ⟨m, hm⟩ := hB.exists_map_eq
    (IsStronglyCocartesian.map π f (τ z) (g := 𝟙 d') (comp_id f).symm g ≫ i.inv) inferInstance
  obtain ⟨m, rfl⟩ := (h v).2 m
  have hg' : ιA.map m ≫ c = g := by
    rw [key, hm, assoc, Iso.inv_hom_id, comp_id, IsStronglyCocartesian.fac]
  refine ⟨ιA.map m, ⟨hA.isHomLift m, hg'⟩, ?_⟩
  rintro _ ⟨hm₁, hm₂⟩
  obtain ⟨m', rfl⟩ := hA.exists_map_eq _ hm₁
  have := hB.isHomLift (G.map m)
  have := hB.isHomLift (G.map m')
  refine congrArg ιA.map ((h v).1 (hB.map_injective ((cancel_mono i.hom).1 ?_)))
  exact IsStronglyCocartesian.ext π f (τ z) (𝟙 d') (by rw [← key, ← key, hm₂, hg'])

/-- **Right adjoints over the base keep cocartesian arrows** over `f`, if isomorphisms of the target
are seen by arrows out of transports of objects such that arrows over `f` out of these and out of
their images factor uniquely through cocartesian arrows. -/
theorem isStronglyCocartesian_map_of_liftsAlong {π' : 𝒩 ⥤ 𝒟} {L : 𝒳 ⥤ 𝒩} {K : 𝒩 ⥤ 𝒳}
    (adj : L ⊣ K)
    (hL : ∀ {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y),
      π.IsHomLift f φ → π'.IsHomLift f (L.map φ))
    (hK : ∀ {R S : 𝒟} (f : R ⟶ S) {n m : 𝒩} (φ : n ⟶ m),
      π'.IsHomLift f φ → π.IsHomLift f (K.map φ))
    (hη : ∀ x, π.IsHomLift (𝟙 (π.obj x)) (adj.unit.app x))
    (hε : ∀ n, π'.IsHomLift (𝟙 (π'.obj n)) (adj.counit.app n)) {I : Type*} {Y y : I → 𝒳}
    {κ : ∀ i, Y i ⟶ y i} (hκ : ∀ i, π.IsStronglyCocartesian f (κ i))
    (h₁ : ∀ i, LiftsAlong π f (Y i)) (h₂ : ∀ i, LiftsAlong π' f (L.obj (Y i)))
    (hdet : ∀ {x x' : 𝒳} (w : x ⟶ x'), π.IsHomLift (𝟙 d') w →
      (∀ i (t : y i ⟶ x'), π.IsHomLift (𝟙 d') t →
        ∃! u : y i ⟶ x, π.IsHomLift (𝟙 d') u ∧ u ≫ w = t) → IsIso w)
    (hlift : ∀ x : 𝒳, π.obj x = d → ∃ (x' : 𝒳) (c : x ⟶ x'), π.IsStronglyCocartesian f c)
    {n n' : 𝒩} (φ : n ⟶ n') (hφ : π'.IsStronglyCocartesian f φ) :
    π.IsStronglyCocartesian f (K.map φ) := by
  have hKφ := hK f φ inferInstance
  obtain ⟨x, c, hc⟩ := hlift (K.obj n) (domain_eq π f (K.map φ))
  let w := IsStronglyCocartesian.map π f c (g := 𝟙 d') (comp_id f).symm (K.map φ)
  have hw : c ≫ w = K.map φ := IsStronglyCocartesian.fac π f c _ _
  have hε' : ∀ {m : 𝒩} {R : 𝒟}, π'.obj m = R → π'.IsHomLift (𝟙 R) (adj.counit.app m) := by
    rintro m _ rfl
    exact hε m
  have hη' : ∀ {z : 𝒳} {R : 𝒟}, π.obj z = R → π.IsHomLift (𝟙 R) (adj.unit.app z) := by
    rintro z _ rfl
    exact hη z
  have hadj : ∀ {z : 𝒳} {m : 𝒩} (g : z ⟶ K.obj m),
      adj.unit.app z ≫ K.map (L.map g ≫ adj.counit.app m) = g := fun g => by simp
  have : IsIso w := hdet w inferInstance fun i t ht => by
    have := hκ i
    have := hε' (codomain_eq π' f φ)
    have := hε' (domain_eq π' f φ)
    have := hη' (domain_eq π f (κ i))
    have := hL f (κ i ≫ t) inferInstance
    obtain ⟨h, ⟨hh, hhφ⟩, huniq⟩ := h₂ i φ hφ (L.map (κ i ≫ t) ≫ adj.counit.app n') inferInstance
    have := hK (𝟙 d) h hh
    have hg : (adj.unit.app _ ≫ K.map h) ≫ K.map φ = κ i ≫ t := by
      rw [assoc, ← K.map_comp, hhφ, hadj]
    refine ⟨IsStronglyCocartesian.map π f (κ i) (g := 𝟙 d') (comp_id f).symm
      ((adj.unit.app _ ≫ K.map h) ≫ c), ⟨inferInstance, ?_⟩, ?_⟩
    · refine IsStronglyCocartesian.ext π f (κ i) (𝟙 d') ?_
      rw [← assoc, IsStronglyCocartesian.fac, assoc, hw, hg]
    · rintro u ⟨hu, hut⟩
      refine IsStronglyCocartesian.ext π f (κ i) (𝟙 d') ?_
      rw [IsStronglyCocartesian.fac]
      obtain ⟨v, ⟨hv, hvc⟩, -⟩ := h₁ i c hc (κ i ≫ u) inferInstance
      have := hL (𝟙 d) v hv
      have hvh : L.map v ≫ adj.counit.app n = h := huniq _ ⟨inferInstance, by
        rw [assoc, ← adj.counit_naturality, ← L.map_comp_assoc, ← hw, reassoc_of% hvc, hut]⟩
      rw [← hvc, ← hvh, hadj]
  rw [← hw, ← comp_id f]
  have := IsStronglyCocartesian.of_isIso π (𝟙 d') w
  infer_instance

variable {A' B' : Type*} [Category* A'] [Category* B']

/-- Bijectivity on the morphisms out of an object, along a square of functors. -/
theorem bijective_map_of_iso {E : A ⥤ A'} [E.IsEquivalence] {E' : B ⥤ B'} [E'.Full] [E'.Faithful]
    {R : A ⥤ B} {G : A' ⥤ B'} (θ : E ⋙ G ≅ R ⋙ E') {z : A}
    (h : ∀ v, Function.Bijective fun m : z ⟶ v => R.map m) {z' : A'} (i : z' ≅ E.obj z) (v : A') :
    Function.Bijective fun m : z' ⟶ v => G.map m := by
  let j := E.objObjPreimageIso v
  let φ := (FullyFaithful.ofFullyFaithful E).homEquiv.trans (i.symm.homCongr j)
  let ψ := (FullyFaithful.ofFullyFaithful E').homEquiv.trans (((θ.app z).symm ≪≫
    G.mapIso i.symm).homCongr ((θ.app (E.objPreimage v)).symm ≪≫ G.mapIso j))
  refine (Function.Bijective.of_comp_iff _ φ.bijective).1 ?_
  have e : (fun m : z' ⟶ v => G.map m) ∘ φ = ψ ∘ fun m => R.map m := funext fun m => by
    have hm : θ.hom.app z ≫ E'.map (R.map m) = G.map (E.map m) ≫ θ.hom.app _ :=
      (θ.hom.naturality m).symm
    simp [φ, ψ, Iso.homCongr, FullyFaithful.homEquiv, reassoc_of% hm]
  exact e ▸ ψ.bijective.comp (h _)

/-- Isomorphisms seen by morphisms out of a family of objects, along an equivalence. -/
theorem isIso_of_forall_bijective_comp (E : B ⥤ B') [E.IsEquivalence] {I : Type*} {y : I → B}
    (h : ∀ {x x' : B} (t : x ⟶ x'), (∀ i, Function.Bijective fun m : y i ⟶ x => m ≫ t) → IsIso t)
    {y' : I → B'} (e : ∀ i, y' i ≅ E.obj (y i)) {x x' : B'} (t : x ⟶ x')
    (ht : ∀ i, Function.Bijective fun m : y' i ⟶ x => m ≫ t) : IsIso t := by
  let j := E.objObjPreimageIso x
  let j' := E.objObjPreimageIso x'
  have : IsIso (E.preimage (j.hom ≫ t ≫ j'.inv)) := h _ fun i => by
    let φ := (FullyFaithful.ofFullyFaithful E).homEquiv.trans ((e i).symm.homCongr j)
    let φ' := (FullyFaithful.ofFullyFaithful E).homEquiv.trans ((e i).symm.homCongr j')
    have hφ : φ' ∘ (fun m => m ≫ E.preimage (j.hom ≫ t ≫ j'.inv)) = (fun m => m ≫ t) ∘ φ :=
      funext fun m => by simp [φ, φ', Iso.homCongr, FullyFaithful.homEquiv]
    exact (Function.Bijective.of_comp_iff' φ'.bijective _).1 (hφ ▸ (ht i).comp φ.bijective)
  have ht' : t = j.inv ≫ E.map (E.preimage (j.hom ≫ t ≫ j'.inv)) ≫ j'.hom := by simp
  rw [ht']
  infer_instance

end Categories

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor
  isCoCartesianEdge_of_isStronglyCocartesian)
open InfinityCat.MapEdge (component)

variable {D : Type u} [Category.{0} D] {M N : SSet.QCat.{u}} {pM : M.obj ⟶ nerve D}
  {pN : N.obj ⟶ nerve D} {S T : D} {f : S ⟶ T}
  {a : (fibre pM (nerveEquiv.symm S) : SSet.{u}) ⟶ fibre pM (nerveEquiv.symm T)}
  (ha : IsAssociatedFunctor pM (nerve.edgeMk f) a)

include ha in
/-- Transport between fibres is cocartesian in the homotopy category. -/
theorem exists_natTrans_transport :
    ∃ τ : mapHo (fibre pM (nerveEquiv.symm S)).ι ⟶ mapHo a ⋙ mapHo (fibre pM _).ι,
      ∀ x, (indexFunctor pM).IsStronglyCocartesian f (τ.app x) := by
  have : Quasicategory M.obj := M.property
  obtain ⟨g, hg, hg₀, hg₁⟩ := ha
  obtain ⟨τ, hτ, -⟩ := exists_natTrans_of_coCartesianHomotopy hg (F := mapHo (fibre pM _).ι)
    (G := mapHo a ⋙ mapHo (fibre pM _).ι) (by rw [hg₀]) (by rw [hg₁, mapHo_comp])
  exact ⟨τ, hτ⟩

variable {P : M ⟶ N} {ρ : N ⟶ M} {adj : InfinityCat.Adjunction P ρ} (hadj : adj.IsOver pM pN)
  (hM : IsCoCartesianFibration pM) (hN : IsCoCartesianFibration pN)

include hadj hM hN

include ha in
/-- The criterion for the fibres themselves. -/
theorem isCoCartesianEdge_rightAdjoint_of_bijective
    {b : (fibre pN (nerveEquiv.symm S) : SSet.{u}) ⟶ fibre pN (nerveEquiv.symm T)}
    (hb : IsAssociatedFunctor pN (nerve.edgeMk f) b) {I : Type*}
    {z : I → ((truncation 2).obj (fibre pM (nerveEquiv.symm S) : SSet.{u})).HomotopyCategory}
    (h₁ : ∀ i v, Function.Bijective fun m : z i ⟶ v => (mapHo a).map m)
    (h₂ : ∀ i v, Function.Bijective fun m : (mapHo (fibreMap P.hom hadj.1 _)).obj (z i) ⟶ v =>
      (mapHo b).map m)
    (hdet : ∀ {x x'} (w : x ⟶ x'),
      (∀ i, Function.Bijective fun t : (mapHo a).obj (z i) ⟶ x => t ≫ w) → IsIso w)
    {e : N.obj _⦋1⦌} (he : IsCoCartesianEdge pN e) (hef : pN.app _ e = ComposableArrows.mk₁ f) :
    IsCoCartesianEdge pM (ρ.hom.app _ e) := by
  have := hM.1
  have := hN.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  obtain ⟨τ, hτ⟩ := exists_natTrans_transport ha
  obtain ⟨σ, hσ⟩ := exists_natTrans_transport hb
  let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
  have hE := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E) he f hef
  have hP : mapHo P.hom ⋙ indexFunctor pN = indexFunctor pM := by
    rw [mapHo_comp_indexFunctor, hadj.1]
  have hρ : mapHo ρ.hom ⋙ indexFunctor pM = indexFunctor pN := by
    rw [mapHo_comp_indexFunctor, hadj.2.1]
  have hS := isFibreModel_fibreHo (p := pM) S
  have hT := isFibreModel_fibreHo (p := pM) T
  have hη : ∀ m : M.obj _⦋0⦌, pM.app _
      (TwoCells.componentEdge (f := 𝟙 M) (g := P ≫ ρ) adj.unit adj.ι₀_unit adj.ι₁_unit m).edge =
        ComposableArrows.mk₁ (𝟙 (nerveEquiv (pM.app _ m))) := fun m => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hadj.2.2.1, component_fst_comp]
    exact (mk₁_id_eq _).symm
  have hε : ∀ n : N.obj _⦋0⦌, pN.app _
      (TwoCells.componentEdge (f := ρ ≫ P) (g := 𝟙 N) adj.counit adj.ι₀_counit adj.ι₁_counit
        n).edge = ComposableArrows.mk₁ (𝟙 (nerveEquiv (pN.app _ n))) := fun n => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hadj.2.2.2.1, component_fst_comp]
    exact (mk₁_id_eq _).symm
  refine isCoCartesianEdge_of_isStronglyCocartesian hM (E.map ρ.hom) f
    (he := isStronglyCocartesian_map_of_liftsAlong (π := indexFunctor pM) (π' := indexFunctor pN)
      adj.homotopyCategoryAdjunction (fun f x y φ hφ => ?_) (fun f x y φ hφ => ?_) (fun m => ?_)
      (fun n => ?_) (κ := fun i => τ.app (z i)) (fun i => hτ _) (fun i => liftsAlong_of_bijective hS
        hT (fun y => τ.app y) hτ (fun m => τ.naturality m) (h₁ i)) (fun i => ?_) ?_ ?_ _ hE)
  · rw [← hP] at hφ
    exact isHomLift_map_of_comp _ _ f φ
  · rw [← hρ] at hφ
    exact isHomLift_map_of_comp _ _ f φ
  · obtain ⟨m, rfl⟩ := HomotopyCategory.mk_surjective m
    exact isHomLift_homMk pM _ _ (hη m)
  · obtain ⟨n, rfl⟩ := HomotopyCategory.mk_surjective n
    exact isHomLift_homMk pN _ _ (hε n)
  · have h := liftsAlong_of_bijective (isFibreModel_fibreHo (p := pN) S)
      (isFibreModel_fibreHo (p := pN) T) (fun y => σ.app y) hσ (fun m => σ.naturality m) (h₂ i)
    have hz : (mapHo (fibre pN _).ι).obj ((mapHo (fibreMap P.hom hadj.1 _)).obj (z i)) =
        (mapHo P.hom).obj ((mapHo (fibre pM (nerveEquiv.symm S)).ι).obj (z i)) :=
      Functor.congr_obj ((mapHo_comp _ _).symm.trans (mapHo_comp _ _)) _
    exact hz ▸ h
  · intro x x' w hw hd
    obtain ⟨x, rfl⟩ := hT.exists_obj_eq x (domain_eq _ (𝟙 T) w)
    obtain ⟨x', rfl⟩ := hT.exists_obj_eq x' (codomain_eq _ (𝟙 T) w)
    obtain ⟨w, rfl⟩ := hT.exists_map_eq w hw
    have : IsIso w := hdet w fun i => by
      refine ⟨fun t t' h => hT.map_injective ((hd i _ (hT.isHomLift (t ≫ w))).unique
        ⟨hT.isHomLift t, (Functor.map_comp _ _ _).symm⟩
        ⟨hT.isHomLift t', (Functor.map_comp _ _ _).symm.trans (congrArg _ h.symm)⟩), fun t => ?_⟩
      obtain ⟨u, ⟨hu, hut⟩, -⟩ := hd i _ (hT.isHomLift t)
      obtain ⟨u, rfl⟩ := hT.exists_map_eq (x := (mapHo a).obj (z i)) u hu
      exact ⟨u, hT.map_injective ((Functor.map_comp _ _ _).trans hut)⟩
    exact Functor.map_isIso _ w
  · intro x hx
    obtain ⟨x, rfl⟩ := hS.exists_obj_eq x hx
    exact ⟨_, τ.app x, hτ x⟩

/-- **Right adjoints over the base keep coCartesian edges** over `f`, if isomorphisms over its
target are seen by morphisms out of transports of objects such that transport is bijective on the
morphisms out of these and out of their images.  The fibres are given up to equivalence. -/
theorem isCoCartesianEdge_rightAdjoint_of_carries {K K' L L' : SSet.{u}}
    {E : K ⟶ fibre pM (nerveEquiv.symm S)} (hE : IsEquivalence E)
    {E' : K' ⟶ fibre pM (nerveEquiv.symm T)} (hE' : IsEquivalence E') {r : K ⟶ K'}
    (hr : Carries pM f E (r ≫ E')) {B : L ⟶ fibre pN (nerveEquiv.symm S)} (hB : IsEquivalence B)
    {B' : L' ⟶ fibre pN (nerveEquiv.symm T)} (hB' : IsEquivalence B') {s : L ⟶ L'}
    (hs : Carries pN f B (s ≫ B')) {I : Type*}
    {z : I → ((truncation 2).obj K).HomotopyCategory}
    {w : I → ((truncation 2).obj L).HomotopyCategory}
    (hw : ∀ i, Nonempty ((mapHo (E ≫ fibreMap P.hom hadj.1 _)).obj (z i) ≅ (mapHo B).obj (w i)))
    (h₁ : ∀ i v, Function.Bijective fun m : z i ⟶ v => (mapHo r).map m)
    (h₂ : ∀ i v, Function.Bijective fun m : w i ⟶ v => (mapHo s).map m)
    (hdet : ∀ {x x'} (t : x ⟶ x'),
      (∀ i, Function.Bijective fun m : (mapHo r).obj (z i) ⟶ x => m ≫ t) → IsIso t)
    {e : N.obj _⦋1⦌} (he : IsCoCartesianEdge pN e) (hef : pN.app _ e = ComposableArrows.mk₁ f) :
    IsCoCartesianEdge pM (ρ.hom.app _ e) := by
  have := hM.1
  have := hN.1
  have := hE.1
  have := hE'.2.1
  have := hB.1
  have := hB'.2.1
  obtain ⟨a, ha⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM (nerve.edgeMk f)
  obtain ⟨b, hb⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hN (nerve.edgeMk f)
  obtain ⟨θ⟩ := ((carries_comp ha E).unique hM hr).nonempty_iso_hoFunctor
  obtain ⟨η⟩ := ((carries_comp hb B).unique hN hs).nonempty_iso_hoFunctor
  have hE₁ : (mapHo E).IsEquivalence := isEquivalence_hoFunctor_map hE
  have hE₂ : (mapHo E').IsEquivalence := isEquivalence_hoFunctor_map hE'
  have hB₁ : (mapHo B).IsEquivalence := isEquivalence_hoFunctor_map hB
  have hB₂ : (mapHo B').IsEquivalence := isEquivalence_hoFunctor_map hB'
  have θ' : mapHo E ⋙ mapHo a ≅ mapHo r ⋙ mapHo E' :=
    eqToIso (mapHo_comp _ _).symm ≪≫ θ ≪≫ eqToIso (mapHo_comp _ _)
  have η' : mapHo B ⋙ mapHo b ≅ mapHo s ⋙ mapHo B' :=
    eqToIso (mapHo_comp _ _).symm ≪≫ η ≪≫ eqToIso (mapHo_comp _ _)
  refine isCoCartesianEdge_rightAdjoint_of_bijective ha hadj hM hN hb
    (z := fun i => (mapHo E).obj (z i))
    (fun i v => bijective_map_of_iso θ' (h₁ i) (Iso.refl _) v) (fun i v => ?_)
    (fun t ht => isIso_of_forall_bijective_comp (mapHo E') hdet (fun i => θ'.app (z i)) t ht) he hef
  obtain ⟨j⟩ := hw i
  exact bijective_map_of_iso η' (h₂ i)
    (eqToIso (Functor.congr_obj (mapHo_comp _ _).symm _) ≪≫ j) v

end SatakeTheory
