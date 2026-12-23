import Canon.Lemmas.SatakeTheory.Tori.Mates.ActionOnArrows
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitEdges

/-!
# Counits over the base and the action of words

A functor that commutes with the action of words has a right adjoint over the base.  This adjoint
commutes with the action of a word up to an arrow, which is invertible if and only if the word keeps
the counit couniversal.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.adjointValue`, `SatakeTheory.counitHom`: the right adjoint and its counit on a fibre.
* `SatakeTheory.bijective_counitHom`: it is couniversal.
* `SatakeTheory.isLeftAdjoint_fibreFunctor`: the adjunction on a fibre.
* `SatakeTheory.bijective_comp_iff_actHom`: the comparison with the action of a word.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category IsHomLift SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  {F : LinearHom q r r'} {K : 𝒩 ⥤ 𝒳} (adj : F.toFunctor ⊣ K)
  (hK : ∀ {R S : 𝒟} (f : R ⟶ S) {n n' : 𝒩} (φ : n ⟶ n'),
    (r' ⋙ q).IsHomLift f φ → (r ⋙ q).IsHomLift f (K.map φ))
  (hε : ∀ n : 𝒩, (r' ⋙ q).IsHomLift (𝟙 ((r' ⋙ q).obj n)) (adj.counit.app n))

/-- The value of the right adjoint at an object of a fibre. -/
def adjointValue (n : (r' ⋙ q).Fiber o) : (r ⋙ q).Fiber o :=
  Fiber.mk (a := K.obj (Fiber.fiberInclusion.obj n))
    (have := hK (𝟙 o) (Fiber.fiberInclusion.map (𝟙 n)) (𝟙 n : n ⟶ n).2
     domain_eq (r ⋙ q) (𝟙 o) (K.map (Fiber.fiberInclusion.map (𝟙 n))))

/-- The counit at an object of a fibre. -/
def counitHom (n : (r' ⋙ q).Fiber o) : F.fibreFunctor.obj (adjointValue hK n) ⟶ n :=
  ⟨adj.counit.app (Fiber.fiberInclusion.obj n), by
    have h := hε (Fiber.fiberInclusion.obj n)
    have e : (r' ⋙ q).obj (Fiber.fiberInclusion.obj n) = o := n.2
    rwa [e] at h⟩

/-- **The counit is couniversal** among the arrows of the fibre. -/
theorem bijective_counitHom (n : (r' ⋙ q).Fiber o) (V : (r ⋙ q).Fiber o) :
    Function.Bijective fun d : V ⟶ adjointValue hK n =>
      F.fibreFunctor.map d ≫ counitHom adj hK hε n := by
  have key (d : V ⟶ adjointValue hK n) :
      Fiber.fiberInclusion.map (F.fibreFunctor.map d ≫ counitHom adj hK hε n) =
        (adj.homEquiv _ _).symm (Fiber.fiberInclusion.map d) :=
    (adj.homEquiv_counit _ _ _).symm
  refine ⟨fun d d' h => Fiber.hom_ext ((adj.homEquiv _ _).symm.injective ?_), fun g => ?_⟩
  · exact (key d).symm.trans ((congrArg Fiber.fiberInclusion.map h).trans (key d'))
  · let g' : F.toFunctor.obj (Fiber.fiberInclusion.obj V) ⟶ Fiber.fiberInclusion.obj n :=
      Fiber.fiberInclusion.map g
    let d : Fiber.fiberInclusion.obj V ⟶ K.obj (Fiber.fiberInclusion.obj n) := adj.homEquiv _ _ g'
    let ε : F.toFunctor.obj (K.obj (Fiber.fiberInclusion.obj n)) ⟶ Fiber.fiberInclusion.obj n :=
      Fiber.fiberInclusion.map (counitHom adj hK hε n)
    have hd : F.toFunctor.map d ≫ ε = g' :=
      (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply g')
    let f : o ⟶ o := eqToHom V.2.symm ≫ (r ⋙ q).map d ≫ eqToHom (adjointValue hK n).2
    have hf : (r ⋙ q).IsHomLift f d := IsHomLift.of_fac _ _ _ V.2 (adjointValue hK n).2 rfl
    have hFd := F.isHomLift_map f d
    have hc : (r' ⋙ q).IsHomLift (𝟙 o) ε := (counitHom adj hK hε n).2
    have hg : (r' ⋙ q).IsHomLift (f ≫ 𝟙 o) g' := hd ▸ inferInstance
    have hg' : (r' ⋙ q).IsHomLift (𝟙 o) g' := g.2
    have h₁ : f = 𝟙 o := (comp_id f).symm.trans ((IsHomLift.fac (r' ⋙ q) (f ≫ 𝟙 o) g').trans
      (IsHomLift.fac (r' ⋙ q) (𝟙 o) g').symm)
    exact ⟨⟨d, h₁ ▸ hf⟩, Fiber.hom_ext hd⟩

include hK hε in
/-- The functor on a fibre has a right adjoint. -/
theorem isLeftAdjoint_fibreFunctor (o : 𝒟) : (F.fibreFunctor (o := o)).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (G_obj := adjointValue hK)
    (fun V n => (Equiv.ofBijective _ (bijective_counitHom adj hK hε n V)).symm)
    fun _ V n f g => (Equiv.symm_apply_eq _).2 ((congrArg (F.fibreFunctor.map f ≫ ·)
      ((Equiv.ofBijective _ (bijective_counitHom adj hK hε n V)).apply_symm_apply g).symm).trans
        ((assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (F.fibreFunctor.map_comp f _).symm)))).isLeftAdjoint

variable (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)

/-- **The right adjoint and the action of a word** are compared by the counit: an arrow out of the
value on the right adjoint is given by the action of the word on the counit. -/
theorem exists_iso_actHom (W : Word q o T) {x : 𝒩} (i : r'.obj x ≅ W.obj)
    [q.IsHomLift (𝟙 (q.obj W.obj)) i.hom] {n z : (r' ⋙ q).Fiber o}
    (π : x ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c]
    {y : (r ⋙ q).Fiber o} (κ : K.obj x ⟶ Fiber.fiberInclusion.obj y)
    [(r ⋙ q).IsStronglyCocartesian W.s κ] (θ : y ⟶ adjointValue hK z)
    (hθ : κ ≫ Fiber.fiberInclusion.map θ = K.map c) :
    ∃ (β : y ≅ hr.valueFiber W (adjointValue hK n)) (β' : z ≅ hr'.valueFiber W n),
      (F.fibreFunctor.map θ ≫ counitHom adj hK hε z) ≫ β'.hom =
        F.fibreFunctor.map β.hom ≫ actHom F hr hr' W (counitHom adj hK hε n) := by
  obtain ⟨h, hi⟩ := isStronglyCocartesian_map_of_adjunction hr hr' F adj hK hε W.t W.mem π ‹_›
  have hx : (r' ⋙ q).obj x = q.obj W.obj := domain_eq (r' ⋙ q) W.t π
  have hεx : (r' ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) (adj.counit.app x) := by
    have h := hε x
    rwa [hx] at h
  have hrε : q.IsHomLift (𝟙 (q.obj W.obj)) (r'.map (adj.counit.app x)) :=
    SegalAction.isHomLift_map _ _
  have hF : q.IsHomLift (𝟙 (q.obj W.obj)) (F.overIso.app (K.obj x)).hom :=
    F.isHomLift_app (K.obj x) (domain_eq (r ⋙ q) W.s κ)
  let j : r.obj (K.obj x) ≅ W.obj :=
    (F.overIso.app (K.obj x)).symm ≪≫ asIso (r'.map (adj.counit.app x)) ≪≫ i
  have hj : q.IsHomLift (𝟙 (q.obj W.obj)) j.hom := by
    change q.IsHomLift _ ((F.overIso.app (K.obj x)).inv ≫ r'.map (adj.counit.app x) ≫ i.hom)
    infer_instance
  let π₀ : K.obj x ⟶ Fiber.fiberInclusion.obj (adjointValue hK n) := K.map π
  have hπ₀ : (r ⋙ q).IsStronglyCocartesian W.t π₀ := h
  exact F.exists_iso_of_spans_hom hr W hr' j i π₀ κ π c (adj.counit.app x) (by simp [j])
    (counitHom adj hK hε n) (F.fibreFunctor.map θ ≫ counitHom adj hK hε z)
    (adj.counit.naturality π) ((assoc _ _ _).symm.trans ((congrArg (· ≫ adj.counit.app _)
      ((F.toFunctor.map_comp _ _).symm.trans (congrArg F.toFunctor.map hθ))).trans
        (adj.counit.naturality c)))

/-- **The comparison of the right adjoint with the action of a word** is couniversal among the
arrows out of an object if and only if the word keeps the counit so. -/
theorem bijective_comp_iff_actHom (W : Word q o T) {x : 𝒩} (i : r'.obj x ≅ W.obj)
    [q.IsHomLift (𝟙 (q.obj W.obj)) i.hom] {n z : (r' ⋙ q).Fiber o}
    (π : x ⟶ Fiber.fiberInclusion.obj n) [(r' ⋙ q).IsStronglyCocartesian W.t π]
    (c : x ⟶ Fiber.fiberInclusion.obj z) [(r' ⋙ q).IsStronglyCocartesian W.s c]
    {y : (r ⋙ q).Fiber o} (κ : K.obj x ⟶ Fiber.fiberInclusion.obj y)
    [(r ⋙ q).IsStronglyCocartesian W.s κ] (θ : y ⟶ adjointValue hK z)
    (hθ : κ ≫ Fiber.fiberInclusion.map θ = K.map c) (V : (r ⋙ q).Fiber o) :
    (Function.Bijective fun e : V ⟶ y => e ≫ θ) ↔
      Function.Bijective fun e : V ⟶ hr.valueFiber W (adjointValue hK n) =>
        F.fibreFunctor.map e ≫ actHom F hr hr' W (counitHom adj hK hε n) := by
  obtain ⟨β, β', h⟩ := exists_iso_actHom adj hK hε hr hr' W i π c κ θ hθ
  rw [← Function.Bijective.of_comp_iff' (bijective_counitHom adj hK hε z V),
    ← Function.Bijective.of_comp_iff' β'.homToEquiv.bijective,
    ← Function.Bijective.of_comp_iff _ β.homToEquiv.bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun d => ?_))
  change (F.fibreFunctor.map (d ≫ θ) ≫ counitHom adj hK hε z) ≫ β'.hom =
    F.fibreFunctor.map (d ≫ β.hom) ≫ actHom F hr hr' W (counitHom adj hK hε n)
  rw [F.fibreFunctor.map_comp, F.fibreFunctor.map_comp, assoc, assoc, assoc, ← h, assoc]

end SatakeTheory
