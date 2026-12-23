import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.TensorCat.ConstantTensorFamily

/-!
# Families of monoidal products given by sums

A diagram `𝓜` of commutative monoids over the multi-indices gives a functor on Segal's category
whose cells are elements of the monoids and whose tensor product is the sum. Where it is symmetric
monoidal, labelled objects and arrows form a family of monoidal products, with symmetry, as soon
as the third label is always the sum of the first two.

Its levels are discrete. So an arrow between two objects is an element of the monoid of all arrows
with these ends, and an arrow of a space of arrows is one of the next level.

## Main definitions and results

* `TensorCat.AdditiveFamily.arrowDiagram 𝓜`: the diagram of the arrows.
* `TensorCat.AdditiveFamily.arrowEntry`: the element of the monoid that an arrow is.
* `TensorCat.AdditiveFamily.exists_homSpaceArrow`: a vertex of the space of all arrows is an arrow
  between its ends.
* `TensorCat.AdditiveFamily.isSymmetricTensorFamily_gammaMonoid`: sums form a family.
-/

universe w

namespace TensorCat.AdditiveFamily

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory
open TCPresentation (homSpaceArrow)

variable {n : ℕ}

section Ends

/-- The map of multi-indices that picks an end of the first direction. -/
def endIndex (n : ℕ) (i : Fin 2) :
    zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) fun _ => SimplexCategory.const _ _ 0

/-- An end of a vertex of the space of all arrows: its source for `0`, its target for `1`. -/
def endObj (X : NUpleSimplicialSpace.{w} (n + 1)) (i : Fin 2) (a : (X.curry _⦋1⦌).Obj) : X.Obj :=
  (X.map (endIndex n i).op).app (op ⦋0⦌) a

/-- Maps preserve ends. -/
theorem endObj_objMap {X Y : NUpleSimplicialSpace.{w} (n + 1)} (φ : X ⟶ Y) (i : Fin 2)
    (a : (X.curry _⦋1⦌).Obj) :
    endObj Y i (objMap ((curryMap φ).app (op ⦋1⦌)) a) = objMap φ (endObj X i a) :=
  (congrArg (fun t => t.app (op ⦋0⦌) a) (φ.naturality (endIndex n i).op)).symm

/-- An end is the object whose degenerate image is the end point. -/
theorem endObj_eq (X : NUpleSimplicialSpace.{w} (n + 1)) (i : Fin 2) (a : (X.curry _⦋1⦌).Obj)
    (x : X.Obj)
    (h : ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex n))).app (op ⦋0⦌)
        a = (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) x) :
    endObj X i a = x := by
  let ι : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    Fin.cases (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) fun _ => SimplexCategory.const _ _ 0
  have h₁ : endIndex n i = ι ≫ (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex n)) := by
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  have h₂ : ι ≫ toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ := hom_zeroIndex_ext _ _
  have e₁ : endObj X i a = (X.map ι.op).app (op ⦋0⦌)
      (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex n))).app
        (op ⦋0⦌) a) :=
    congrArg (fun t => t.app (op ⦋0⦌) a)
      ((congrArg (fun u => X.map u.op) h₁).trans (X.map_comp _ ι.op))
  rw [e₁, h]
  exact congrArg (fun t => t.app (op ⦋0⦌) x) ((X.map_comp (toZero _).op ι.op).symm.trans
    ((congrArg (fun u => X.map u.op) h₂).trans (X.map_id _)))

/-- Over a base with only constant paths, a vertex of a homotopy fibre lies over the base
point. -/
theorem app_fst_eq {E Z : SSet.{w}} (hZ : HasConstantPaths Z) (f : E ⟶ Z) (z : Δ[0] ⟶ Z)
    (p : (hoPullback f z) _⦋0⦌) :
    f.app (op ⦋0⦌) ((hoPullback.fst f z).app (op ⦋0⦌) p) = SSet.yonedaEquiv z := by
  obtain ⟨e, w, hp⟩ :=
    hoPullback.exists_eq_lift_of_hasConstantPaths hZ f z (SSet.yonedaEquiv.symm p)
  have h₁ := congrArg (fun φ : Δ[0] ⟶ hoPullback f z =>
    SSet.yonedaEquiv (φ ≫ hoPullback.fst f z)) hp
  simp only [hoPullback.lift_fst, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_const] at h₁
  rw [h₁, ← SSet.yonedaEquiv_const (f.app (op ⦋0⦌) e), ← SSet.const_comp, w, Category.id_comp]

variable (X : NUpleSimplicialSpace.{w} (n + 1))

/-- The ends of an arrow from `x` to `y` are `x` and `y`. -/
theorem endObj_homSpaceArrow (hX : ∀ K, HasConstantPaths (X.obj K)) (x y : X.Obj)
    (f : (X.homSpace x y).Obj) :
    endObj X 0 (objMap (homSpaceArrow X x y) f) = x ∧
      endObj X 1 (objMap (homSpaceArrow X x y) f) = y := by
  have h := app_fst_eq ((hX _).tensor (hX _)) _ _ f
  exact ⟨endObj_eq X 0 _ x ((congrArg Prod.fst h).trans (SSet.yonedaEquiv_const _)),
    endObj_eq X 1 _ y ((congrArg Prod.snd h).trans (SSet.yonedaEquiv_const _))⟩

/-- A vertex of the space of all arrows is an arrow between its ends. -/
theorem exists_homSpaceArrow {x y : X.Obj} (a : (X.curry _⦋1⦌).Obj) (hx : endObj X 0 a = x)
    (hy : endObj X 1 a = y) : ∃ f : (X.homSpace x y).Obj, objMap (homSpaceArrow X x y) f = a := by
  subst hx hy
  exact HigherFusion.exists_homSpaceArrow_eq_of_ends X a _ _ rfl rfl

/-- In every level an arrow is determined by the vertex under it. -/
theorem homSpaceArrow_injective (hX : ∀ K, HasConstantPaths (X.obj K)) (x y : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Injective (((homSpaceArrow X x y).app K).app (op ⦋0⦌)) :=
  hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _

/-- The arrow under the image of an arrow is the image of the arrow under it. -/
theorem homSpaceArrow_homSpaceMap {X Y : NUpleSimplicialSpace.{w} (n + 1)} (φ : X ⟶ Y)
    {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap φ x y) f) =
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) f) :=
  congrArg (fun q => (q.app (op (zeroIndex n))).app (op ⦋0⦌) f)
    (homSpaceMapOfEq_comp_fst φ (x := x) (y := y) rfl rfl)

end Ends

/-- If the arrow `u` lies over the vertex whose image is the vertex under `f`, the functor induced
on homotopy categories sends the class of `u` to that of `f`. -/
theorem map_homMk_comp_eqToHom {W X : NUpleSimplicialSpace.{w} (n + 1)} (φ : W ⟶ X)
    (hX : ∀ K, HasConstantPaths (X.obj K)) {p p' : W.Obj} (u : (W.homSpace p p').Obj)
    {x x' : X.Obj} (f : (X.homSpace x x').Obj) (hx : objMap φ p = x) (hx' : objMap φ p' = x')
    (h : objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W p p') u) =
      objMap (homSpaceArrow X x x') f) :
    (hoCat.map φ).map (hoCat.homMk u) ≫ eqToHom (congrArg hoCat.mk hx') =
      eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homMk f := by
  subst hx hx'
  have hf : objMap (homSpaceMap φ p p') u = f :=
    homSpaceArrow_injective X hX _ _ _ ((homSpaceArrow_homSpaceMap φ u).trans h)
  exact (Category.comp_id _).trans ((hoCat.map_map_homMk φ u).trans
    ((congrArg hoCat.homMk hf).trans (Category.id_comp _).symm))

/-- Pushing a pair forward along the fold adds its entries. -/
theorem gammaPush_foldMorphism {N : Type w} [AddCommMonoid N] (p : Fin 2 → N) :
    gammaPush (m := 2) (k := 1) foldMorphism.hom.toFun p = fun _ => p 0 + p 1 := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, foldMorphism]

/-- Pushing a pair forward along the exchange of `1` and `2` exchanges its entries. -/
theorem gammaPush_swapMorphism {N : Type w} [AddCommMonoid N] (p : Fin 2 → N) :
    gammaPush (m := 2) (k := 2) swapMorphism.hom.toFun p = ![p 1, p 0] := by
  funext j
  fin_cases j <;> simp [gammaPush, Fin.sum_univ_two, swapMorphism]

section Gamma

/-- The arrows of a diagram of commutative monoids: the first index is set to `⦋1⦌`. -/
def arrowDiagram (𝓜 : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{w}) :
    (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{w} :=
  (Prod.sectR ⦋1⦌ _ ⋙ consFunctor n).op ⋙ 𝓜

/-- The element of the monoid that an object is. -/
def entry (𝓜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{w})
    (x : ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj) : 𝓜.obj (op (zeroIndex n)) :=
  (show Fin 1 → 𝓜.obj (op (zeroIndex n)) from x) 0

variable (𝓜 : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{w})

/-- The element of the monoid that an arrow is. -/
noncomputable def arrowEntry {x y : ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj}
    (f : (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace x y).Obj) :
    (arrowDiagram 𝓜).obj (op (zeroIndex n)) :=
  entry (arrowDiagram 𝓜) (objMap (homSpaceArrow _ x y) f)

/-- The ends of the element that an arrow is. -/
theorem map_arrowEntry {x y : ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj}
    (f : (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace x y).Obj) :
    𝓜.map (endIndex n 0).op (arrowEntry 𝓜 f) = entry 𝓜 x ∧
      𝓜.map (endIndex n 1).op (arrowEntry 𝓜 f) = entry 𝓜 y :=
  have h := endObj_homSpaceArrow ((gammaMonoid.obj 𝓜).obj (1 : ℕ))
    (fun _ => hasConstantPaths_discrete _) x y f
  ⟨congrFun h.1 0, congrFun h.2 0⟩

/-- Two arrows form an arrow between pairs. -/
theorem exists_pair_arrow {x x' y y' : ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj}
    (f : (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace x x').Obj)
    (g : (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace y y').Obj)
    (p p' : ((gammaMonoid.obj 𝓜).obj (2 : ℕ)).Obj)
    (hp : (show Fin 2 → 𝓜.obj (op (zeroIndex (n + 1))) from p) = ![entry 𝓜 x, entry 𝓜 y])
    (hp' : (show Fin 2 → 𝓜.obj (op (zeroIndex (n + 1))) from p') = ![entry 𝓜 x', entry 𝓜 y']) :
    ∃ u : (((gammaMonoid.obj 𝓜).obj (2 : ℕ)).homSpace p p').Obj,
      (show Fin 2 → (arrowDiagram 𝓜).obj (op (zeroIndex n)) from
        objMap (homSpaceArrow _ p p') u) = ![arrowEntry 𝓜 f, arrowEntry 𝓜 g] := by
  refine exists_homSpaceArrow ((gammaMonoid.obj 𝓜).obj (2 : ℕ))
    (![arrowEntry 𝓜 f, arrowEntry 𝓜 g] : Fin 2 → (arrowDiagram 𝓜).obj (op (zeroIndex n)))
    (Eq.trans (funext fun j => ?_) hp.symm) (Eq.trans (funext fun j => ?_) hp'.symm) <;>
    fin_cases j
  exacts [(map_arrowEntry 𝓜 f).1, (map_arrowEntry 𝓜 g).1, (map_arrowEntry 𝓜 f).2,
    (map_arrowEntry 𝓜 g).2]

/-- The two entries of an arrow between pairs, and their sum. -/
theorem map_pair_arrow {p p' : ((gammaMonoid.obj 𝓜).obj (2 : ℕ)).Obj}
    (u : (((gammaMonoid.obj 𝓜).obj (2 : ℕ)).homSpace p p').Obj)
    {a b : (arrowDiagram 𝓜).obj (op (zeroIndex n))}
    (hu : (show Fin 2 → (arrowDiagram 𝓜).obj (op (zeroIndex n)) from
      objMap (homSpaceArrow _ p p') u) = ![a, b])
    {x x' : ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj}
    (f : (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace x x').Obj) :
    (a = arrowEntry 𝓜 f →
      objMap ((curryMap ((gammaMonoid.obj 𝓜).map (SegalGamma.segalMorphism 2 0))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ p p') u) = objMap (homSpaceArrow _ x x') f) ∧
    (b = arrowEntry 𝓜 f →
      objMap ((curryMap ((gammaMonoid.obj 𝓜).map (SegalGamma.segalMorphism 2 1))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ p p') u) = objMap (homSpaceArrow _ x x') f) ∧
    (a + b = arrowEntry 𝓜 f →
      objMap ((curryMap ((gammaMonoid.obj 𝓜).map foldMorphism)).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ p p') u) = objMap (homSpaceArrow _ x x') f) := by
  refine ⟨fun h => funext fun j => ?_, fun h => funext fun j => ?_, fun h => funext fun j => ?_⟩
  all_goals obtain rfl : j = 0 := Subsingleton.elim _ _
  · exact (gammaPush_segalMorphism 2 0 _ 0).trans ((congrFun hu 0).trans h)
  · exact (gammaPush_segalMorphism 2 1 _ 0).trans ((congrFun hu 1).trans h)
  · exact (congrFun (gammaPush_foldMorphism _) 0).trans
      ((congrArg₂ (· + ·) (congrFun hu 0) (congrFun hu 1)).trans h)

/-- Where a diagram of commutative monoids gives a symmetric monoidal higher category, labelled
objects and arrows form a family of monoidal products with symmetry when the third label is the
sum of the first two, for objects, for arrows and for exchanges. -/
theorem isSymmetricTensorFamily_gammaMonoid (hA : IsSymmetricMonoidal (gammaMonoid.obj 𝓜))
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → ((gammaMonoid.obj 𝓜).obj (1 : ℕ)).Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B, (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B, (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B, (((gammaMonoid.obj 𝓜).obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj)
    (hK : ∀ τ, entry 𝓜 (K τ) = entry 𝓜 (F τ) + entry 𝓜 (G τ))
    (hm : ∀ {τ τ' : T} (s : S τ τ'),
      arrowEntry 𝓜 (Km s) = arrowEntry 𝓜 (Fm s) + arrowEntry 𝓜 (Gm s))
    (hb : ∀ β, arrowEntry 𝓜 (Kb β) = arrowEntry 𝓜 (Fb β) + arrowEntry 𝓜 (Gb β)) :
    IsSymmetricTensorFamily (gammaMonoid.obj 𝓜) l r F G K Fm Gm Km Fb Gb Kb := by
  let A := gammaMonoid.obj 𝓜
  have hX : ∀ K, HasConstantPaths ((A.obj (1 : ℕ)).obj K) := fun _ => hasConstantPaths_discrete _
  let t : T → (A.obj (2 : ℕ)).Obj := fun τ =>
    (![entry 𝓜 (F τ), entry 𝓜 (G τ)] : Fin 2 → 𝓜.obj (op (zeroIndex (n + 1))))
  have h₁ : ∀ τ, objMap (A.map (SegalGamma.segalMorphism 2 0)) (t τ) = F τ := fun τ =>
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaPush_segalMorphism 2 0 _ 0
  have h₂ : ∀ τ, objMap (A.map (SegalGamma.segalMorphism 2 1)) (t τ) = G τ := fun τ =>
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaPush_segalMorphism 2 1 _ 0
  have h₃ : ∀ τ, objMap (A.map foldMorphism) (t τ) = K τ := fun τ =>
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (congrFun (gammaPush_foldMorphism _) 0).trans (hK τ).symm
  refine ⟨hA, fun τ => hoCat.mk (t τ), fun τ => eqToIso (congrArg hoCat.mk (h₁ τ)),
    fun τ => eqToIso (congrArg hoCat.mk (h₂ τ)), fun τ => eqToIso (congrArg hoCat.mk (h₃ τ)),
    fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, hu⟩ := exists_pair_arrow 𝓜 (Fm s) (Gm s) (t τ) (t τ') rfl rfl
    exact ⟨hoCat.homMk u,
      map_homMk_comp_eqToHom _ hX u (Fm s) (h₁ τ) (h₁ τ') ((map_pair_arrow 𝓜 u hu _).1 rfl),
      map_homMk_comp_eqToHom _ hX u (Gm s) (h₂ τ) (h₂ τ') ((map_pair_arrow 𝓜 u hu _).2.1 rfl),
      map_homMk_comp_eqToHom _ hX u (Km s) (h₃ τ) (h₃ τ')
        ((map_pair_arrow 𝓜 u hu _).2.2 (hm s).symm)⟩
  · obtain ⟨u, hu⟩ := exists_pair_arrow 𝓜 (Fb β) (Gb β) (objMap (A.map swapMorphism) (t (l β)))
      (t (r β)) (gammaPush_swapMorphism _) rfl
    exact ⟨hoCat.homMk u,
      (map_homMk_comp_eqToHom _ hX u (Fb β)
        ((objMap_swapMorphism_segalMorphism_zero A _).trans (h₂ _)) (h₁ _)
        ((map_pair_arrow 𝓜 u hu _).1 rfl)).trans
          (eqToHom_trans_assoc _ (congrArg hoCat.mk (h₂ _)) _).symm,
      (map_homMk_comp_eqToHom _ hX u (Gb β)
        ((objMap_swapMorphism_segalMorphism_one A _).trans (h₁ _)) (h₂ _)
        ((map_pair_arrow 𝓜 u hu _).2.1 rfl)).trans
          (eqToHom_trans_assoc _ (congrArg hoCat.mk (h₁ _)) _).symm,
      (map_homMk_comp_eqToHom _ hX u (Kb β)
        ((objMap_swapMorphism_foldMorphism A _).trans (h₃ _)) (h₃ _)
        ((map_pair_arrow 𝓜 u hu _).2.2 (hb β).symm)).trans
          (eqToHom_trans_assoc _ (congrArg hoCat.mk (h₃ _)) _).symm⟩

end Gamma

end TensorCat.AdditiveFamily
