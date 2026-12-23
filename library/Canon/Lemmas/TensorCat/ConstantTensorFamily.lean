/-
Constant labels as a family of monoidal products.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.TensorCat.TC.Presentation

/-!
# Constant labels as a family of monoidal products

The two `Γ`-objects of a commutative monoid `M` in which labels can be computed are the constant
one, whose objects are the elements, and the one with a single object, whose arrows are the
elements. In the first, cells all labelled by an idempotent element form a family of monoidal
products. In the second, arrows all labelled by an element `x` form one exactly when `x` is a
coboundary.

## Main results

* `TensorCat.isSymmetricTensorFamily_gammaConst_const`: elements as objects.
* `TensorCat.isSymmetricTensorFamily_deloopGamma_const_iff`: elements as arrows.
* `TensorCat.objMap_homSpaceArrow_idHom_eq`: the arrow of an identity.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MonoidalCategory CartesianMonoidalCategory
open TensorCat.TCPresentation (homSpaceArrow)

universe w

namespace TensorCat

section ConstDiscrete

variable {S : Type w} {n : ℕ}

/-- In a constant uple space at a discrete simplicial set there is at most one arrow between two
objects. -/
theorem subsingleton_homSpace_const_discrete
    (x y : (NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).Obj) :
    Subsingleton ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).homSpace x y).Obj := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  refine ⟨fun u v => hoPullback.fst_app_injective hZ _ _ ?_⟩
  have key : ∀ w' : ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).homSpace x y).Obj,
      (hoPullback.fst _ _).app (op ⦋0⦌) w' = x := fun w' => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) w') (hZ.hoPullback_condition
      ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
      ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint x)
        ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint y)).app
          (op (zeroIndex n))))
    exact congrArg Prod.fst h
  exact (key u).trans (key v).symm

/-- The homotopy category of a constant uple space at a discrete simplicial set has at most one
morphism between two objects. -/
theorem subsingleton_hom_hoCat_const_discrete
    (p q : hoCat (NUpleSimplicialSpace.const (n + 1) (discrete.obj S))) :
    Subsingleton (p ⟶ q) := by
  have key : ∀ {p q : hoCat (NUpleSimplicialSpace.const (n + 1) (discrete.obj S))} (f : p ⟶ q),
      ∃ h : p = q, f = eqToHom h := by
    intro p q f
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    refine hoCat.hom_induction (X := NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
      (P := fun {x y} g => ∃ h : hoCat.mk x = hoCat.mk y, g = eqToHom h) (fun x => ⟨rfl, rfl⟩)
      ?_ f
    rintro x y z g a ⟨h, rfl⟩
    obtain rfl : y = z := eq_of_homSpace_const_discrete a
    obtain rfl : a = _ := (subsingleton_homSpace_const_discrete y y).elim _ (idHom _ y)
    exact ⟨h, by rw [hoCat.homMk_idHom, Category.comp_id]⟩
  exact ⟨fun f g => by
    obtain ⟨h, rfl⟩ := key f
    obtain ⟨-, rfl⟩ := key g
    rfl⟩

end ConstDiscrete

/-- The identity arrow of an object, in the space of all arrows, is the degenerate arrow. -/
theorem objMap_homSpaceArrow_idHom_eq {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

variable {M : Type w} [AddCommMonoid M]

/-- The push of a pair along the exchange is the exchanged pair. -/
theorem gammaPush_swapMorphism (p : Fin 2 → M) :
    gammaPush (m := 2) (k := 2) swapMorphism.hom.toFun p = ![p 1, p 0] := by
  funext j
  fin_cases j
  · simp [gammaPush, Fin.sum_univ_two, swapMorphism]
  · simp [gammaPush, Fin.sum_univ_two, swapMorphism]

/-- In the `Γ`-object of a commutative monoid, constant in the multi-index, labelled cells all
equal to an idempotent element form a family of monoidal products. -/
theorem isSymmetricTensorFamily_gammaConst_const {n : ℕ} {x : M} (hx : x + x = x) {T : Type*}
    {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj)
    (hF : ∀ τ, F τ = fun _ => x) (hG : ∀ τ, G τ = fun _ => x) (hK : ∀ τ, K τ = fun _ => x)
    (Fm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (K (l β)) (K (r β))).Obj) :
    IsSymmetricTensorFamily ((gammaConst (n + 1)).obj (AddCommMonCat.of M)) l r F G K
      Fm Gm Km Fb Gb Kb := by
  let A := (gammaConst (n + 1)).obj (AddCommMonCat.of M)
  have hthin : ∀ p q : hoCat (A.obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    subsingleton_hom_hoCat_const_discrete (S := Fin 1 → M)
  let p : (A.obj (2 : ℕ)).Obj := fun _ => x
  have h₁ := gammaConst_map_segalMorphism (n := n + 1) 2 0 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₂ := gammaConst_map_segalMorphism (n := n + 1) 2 1 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₃ := (gammaConst_map_fold (n := n + 1) p (op (zeroIndex (n + 1))) (op ⦋0⦌)).trans
    (funext fun _ => hx)
  have hs : objMap (A.map swapMorphism) p = p := by
    change gammaPush (m := 2) (k := 2) swapMorphism.hom.toFun p = p
    rw [gammaPush_swapMorphism]
    funext j
    fin_cases j <;> rfl
  exact ⟨(isSymmetricMonoidalComplete_gammaConst (n + 1) M).1, fun _ => hoCat.mk p,
    fun τ => eqToIso (congrArg hoCat.mk (h₁.trans (hF τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₂.trans (hG τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₃.trans (hK τ).symm)),
    fun _ => ⟨𝟙 _, (hthin _ _).elim _ _, (hthin _ _).elim _ _, (hthin _ _).elim _ _⟩,
    fun _ => ⟨eqToHom (congrArg hoCat.mk hs), (hthin _ _).elim _ _, (hthin _ _).elim _ _,
      (hthin _ _).elim _ _⟩⟩

/-- In the `Γ`-object of a commutative group with one object, arrows all equal to an element form a
family of monoidal products exactly when the element is the difference of two values of some
function at the ends of every arrow. -/
theorem isSymmetricTensorFamily_deloopGamma_const_iff {M : Type w} [AddCommGroup M] (x : M)
    {T : Type*} {S : T → T → Type*} {B : Type*} [IsEmpty B] {l r : B → T}
    {Fb Gb Kb : B → (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
      (deloopGamma.point M 1) (deloopGamma.point M 1)).Obj} :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) (S := S) l r
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.point M 1)
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x)
        (fun _ => deloopGamma.arrow M x) (fun _ => deloopGamma.arrow M x) Fb Gb Kb ↔
      ∃ c : T → M, ∀ {τ τ' : T}, S τ τ' → c τ = c τ' + x := by
  let A := deloopGamma.obj (AddCommMonCat.of M)
  have hcomp {p q q' r : hoCat (A.obj (1 : ℕ))} {f : p ⟶ q} {a' : q ⟶ r} {a : p ⟶ q'}
      {g : q' ⟶ r} : f ≫ a' = a ≫ g ↔ deloopGamma.hoTuple f 0 + deloopGamma.hoTuple a' 0 =
        deloopGamma.hoTuple a 0 + deloopGamma.hoTuple g 0 := by
    rw [← deloopGamma.hoTuple_injective.eq_iff, deloopGamma.hoTuple_comp, deloopGamma.hoTuple_comp,
      funext_iff, Fin.forall_fin_one, Pi.add_apply, Pi.add_apply]
  have harrow : deloopGamma.hoTuple (hoCat.homMk (deloopGamma.arrow M x)) 0 = x :=
    congrFun ((deloopGamma.hoTuple_homMk _).trans (deloopGamma.homEquiv_arrow M x)) 0
  have h₁ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u) 0 = deloopGamma.hoTuple u 0 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (gammaPush_segalMorphism 2 0 _ 0)
  have h₂ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u) 0 = deloopGamma.hoTuple u 1 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (gammaPush_segalMorphism 2 1 _ 0)
  have h₃ {p q : hoCat (A.obj (2 : ℕ))} (u : p ⟶ q) : deloopGamma.hoTuple
      ((hoCat.map (A.map foldMorphism)).map u) 0 =
        deloopGamma.hoTuple u 0 + deloopGamma.hoTuple u 1 :=
    (congrFun (deloopGamma.hoTuple_map _ u) 0).trans (by
      simp [gammaPush, Fin.sum_univ_two, foldMorphism])
  constructor
  · rintro ⟨-, t, a, b, c, h, -⟩
    refine ⟨fun τ => deloopGamma.hoTuple (c τ).hom 0 - deloopGamma.hoTuple (a τ).hom 0 -
      deloopGamma.hoTuple (b τ).hom 0, fun {τ τ'} s => ?_⟩
    obtain ⟨u, e₁, e₂, e₃⟩ := h s
    rw [hcomp, harrow] at e₁ e₂ e₃
    rw [h₁] at e₁
    rw [h₂] at e₂
    rw [h₃] at e₃
    dsimp only
    rw [eq_sub_of_add_eq e₃.symm, eq_sub_of_add_eq e₁, eq_sub_of_add_eq e₂]
    abel
  · rintro ⟨c, hc⟩
    let p : hoCat (A.obj (2 : ℕ)) := hoCat.mk (deloopGamma.point M 2)
    let q : hoCat (A.obj (1 : ℕ)) := hoCat.mk (deloopGamma.point M 1)
    choose e he using fun (r : hoCat (A.obj (1 : ℕ))) (y : M) =>
      deloopGamma.exists_iso_hoTuple_eq r q fun _ => y
    obtain ⟨u, hu⟩ := deloopGamma.exists_hoTuple_eq p p fun _ => x
    refine ⟨isSymmetricMonoidal_deloopGamma M, fun _ => p, fun _ => e _ 0, fun _ => e _ 0,
      fun τ => e _ (c τ), fun {τ τ'} s => ⟨u, hcomp.2 ?_, hcomp.2 ?_, hcomp.2 ?_⟩, isEmptyElim⟩
    · rw [h₁, hu, he, harrow, add_comm]
    · rw [h₂, hu, he, harrow, add_comm]
    · rw [h₃, hu, he, he, harrow]
      dsimp only
      rw [hc s]
      abel

end TensorCat
