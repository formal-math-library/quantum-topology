import Canon.Models.NerveFiberLegs

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C]

/-- The vertex `j` of `Λ[2, 2]` as an object of the walking cospan (`2 ↦ one`). -/
def cospanObj : Fin 3 → WalkingCospan := ![WalkingCospan.left, WalkingCospan.right,
  WalkingCospan.one]

/-- The pairs of vertices joined by an edge of `Λ[2, 2]`. -/
def CospanAllowed (a b : Fin 3) : Prop := a = b ∨ b = 2

/-- The morphism of the walking cospan for an edge `a ⟶ b` of `Λ[2, 2]`. -/
def cospanHom (a b : Fin 3) (h : CospanAllowed a b) : cospanObj a ⟶ cospanObj b := by
  by_cases hab : a = b
  · exact eqToHom (congrArg cospanObj hab)
  · obtain rfl : b = 2 := h.resolve_left hab
    revert a
    exact Fin.cases (fun _ _ => WalkingCospan.Hom.inl) (Fin.cases (fun _ _ => WalkingCospan.Hom.inr)
      (Fin.cases (fun _ _ => 𝟙 _) fun i => i.elim0))

/-- `Fin 2 × WalkingCospan` is thin. -/
scoped instance subsingleton_hom_cospan (a b : Fin 2 × WalkingCospan) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The simplicial set `Δ¹ × (Λ[2, 2] × Δ⁰)` carrying the legs of a cone over a cospan. -/
abbrev ConeShape : SSet.{u} := Δ[1] ⊗ ((Λ[2, 2] : SSet.{u}) ⊗ Δ[0])

/-- The horn coordinate of a vertex of `ConeShape`. -/
def coneHornCoord (v : ConeShape.{u} _⦋0⦌) : Fin 3 := stdSimplex.obj₀Equiv v.2.1.1

/-- The coordinate of a vertex of `ConeShape` in `Fin 2 × WalkingCospan`. -/
def coneCoord (v : ConeShape.{u} _⦋0⦌) : Fin 2 × WalkingCospan :=
  (stdSimplex.obj₀Equiv v.1, cospanObj (coneHornCoord v))

/-- The endpoints of an edge of `ConeShape` are ordered and joined in `Λ[2, 2]`. -/
theorem coneAllowed_of_simplex (s : ConeShape.{u} _⦋1⦌) :
    stdSimplex.obj₀Equiv (ConeShape.δ 1 s).1 ≤ stdSimplex.obj₀Equiv (ConeShape.δ 0 s).1 ∧
      CospanAllowed (coneHornCoord (ConeShape.δ 1 s)) (coneHornCoord (ConeShape.δ 0 s)) := by
  obtain ⟨a, ⟨k, hk⟩, t⟩ := s
  have ha : a 0 ≤ a 1 := stdSimplex.monotone_apply a (Fin.zero_le 1)
  have hk' : k 0 ≤ k 1 := stdSimplex.monotone_apply k (Fin.zero_le 1)
  rw [mem_horn_iff] at hk
  refine ⟨ha, ?_⟩
  show k 0 = k 1 ∨ k 1 = 2
  generalize e0 : k 0 = k0 at *
  generalize e1 : k 1 = k1 at *
  fin_cases k0 <;> fin_cases k1 <;> simp at hk' ⊢
  exact hk (Set.eq_univ_of_forall fun j => by
    fin_cases j
    · exact Or.inl ⟨0, e0⟩
    · exact Or.inl ⟨1, e1⟩
    · exact Or.inr rfl)

/-- The morphism of `Fin 2 × WalkingCospan` of an edge of `ConeShape`. -/
def coneHom {v w : ConeShape.{u} _⦋0⦌} (e : Edge v w) : coneCoord v ⟶ coneCoord w := by
  have h := coneAllowed_of_simplex e.edge
  rw [e.src_eq, e.tgt_eq] at h
  exact (homOfLE h.1, cospanHom _ _ h.2)

/-- The map `Δ¹ × Λ[2, 2] ⟶ N C` of a functor `Fin 2 × WalkingCospan ⥤ C` (a cone over a
cospan, `0` the apex, `1` the cospan). -/
def coneLegsMap (F : Fin 2 × WalkingCospan ⥤ C) : ConeShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun v => F.obj (coneCoord v))
    (fun e => F.map (coneHom (Edge.ofTruncated (X := ConeShape) e)))
    (fun _ => (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))
    (fun _ => (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))))

/-- The functor `Fin 2 × WalkingCospan ⥤ C` of a pullback cone (`0` the apex, `1` the
cospan). -/
def coneFunctor {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    Fin 2 × WalkingCospan ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ s.π)

/-- The vertex of `Fun(Λ[2, 2], Fun(Δ¹, N C))` of the legs of a pullback cone. -/
def coneLegsVertex {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    ((ihom (Λ[2, 2] : SSet.{u})).obj (sHom Δ[1] (nerve C))) _⦋0⦌ :=
  yonedaEquiv (curry ((Functor.functorHomEquiv Δ[1] (nerve C) _).symm
    ((Functor.homObjEquiv Δ[1] (nerve C) _).symm (coneLegsMap (coneFunctor s)))))

/-- The legs of `coneLegsVertex s`, transposed, are `coneLegsMap`. -/
theorem expSHom_coneLegs {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    (expSHom Δ[1] (nerve C)).Φ ((expIhom _ _).Φ (SSet.yonedaEquiv.symm (coneLegsVertex s))) =
      coneLegsMap (coneFunctor s) := by
  simp only [coneLegsVertex, Equiv.symm_apply_apply]
  show (expSHom Δ[1] (nerve C)).Φ (uncurry (curry _)) = _
  rw [uncurry_curry]
  exact (expSHom Δ[1] (nerve C)).Φ.apply_symm_apply _

/-- `coneLegsMap F` on an edge is the morphism of `F` along it. -/
theorem coneLegsMap_app_one (F : Fin 2 × WalkingCospan ⥤ C) (s : ConeShape.{u} _⦋1⦌) :
    (coneLegsMap F).app _ s = ComposableArrows.mk₁ (F.map (coneHom (Edge.mk' s))) := by
  rw [coneLegsMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

/-- Two parallel morphisms of the thin category give the same edge. -/
theorem cone_mk₁_map_eq (F : Fin 2 × WalkingCospan ⥤ C) {a b : Fin 2 × WalkingCospan}
    (f g : a ⟶ b) : ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ (F.map g) := by
  rw [Subsingleton.elim f g]

/-- The legs of the cone at `1` are the cospan. -/
theorem coneLegsMap_restrict_one {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    lift (const (stdSimplex.obj₀Equiv.symm 1) : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1])
      (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)) ≫
      coneLegsMap (coneFunctor s) = hornCospan.{u} (edgeOf f) (edgeOf g) := by
  apply horn₂₂.isPushout.hom_ext
  · rw [show horn₂₂.ι₀₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g) =
        SSet.yonedaEquiv.symm (edgeOf f).edge from horn₂₂.isPushout.inl_desc _ _ _,
      eq_comm, Equiv.symm_apply_eq, SSet.yonedaEquiv_comp,
      NatTrans.comp_app, ConcreteCategory.comp_apply, coneLegsMap_app_one]
    refine Eq.trans ?_ (cone_mk₁_map_eq (coneFunctor s) (a := ((1 : Fin 2), WalkingCospan.left))
      (b := (1, WalkingCospan.one)) (𝟙 _, WalkingCospan.Hom.inl) _)
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp f)).symm
  · rw [show horn₂₂.ι₁₂ ≫ hornCospan.{u} (edgeOf f) (edgeOf g) =
        SSet.yonedaEquiv.symm (edgeOf g).edge from horn₂₂.isPushout.inr_desc _ _ _,
      eq_comm, Equiv.symm_apply_eq, SSet.yonedaEquiv_comp,
      NatTrans.comp_app, ConcreteCategory.comp_apply, coneLegsMap_app_one]
    refine Eq.trans ?_ (cone_mk₁_map_eq (coneFunctor s) (a := ((1 : Fin 2), WalkingCospan.right))
      (b := (1, WalkingCospan.one)) (𝟙 _, WalkingCospan.Hom.inr) _)
    exact (congrArg ComposableArrows.mk₁ (Category.id_comp g)).symm

/-- `Λ[2, 2] × Δ⁰ ⟶ Λ[2, 2] ⟶ Λ[2, 2] × Δ⁰` is the identity. -/
theorem fst_lift_eq₂₂ :
    fst (Λ[2, 2] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- At the apex coordinate `0` the cone functor is constant at the apex. -/
theorem coneFunctor_map_of_fst_zero {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}
    (s : PullbackCone f g) {p q : Fin 2 × WalkingCospan} (hp : p.1 = 0) (hq : q.1 = 0)
    (k : p ⟶ q) :
    ComposableArrows.mk₁ ((coneFunctor s).map k) = ComposableArrows.mk₁ (𝟙 s.pt) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain rfl : p₁ = 0 := hp
  obtain rfl : q₁ = 0 := hq
  exact congrArg ComposableArrows.mk₁ (Category.id_comp _)

/-- The pullback condition of the cone vertex: the legs restrict to the apex at `0` and to the
cospan at `1`. -/
theorem coneLegs_condition {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    SSet.yonedaEquiv.symm (coneLegsVertex s) ≫
        lift ((ihom (Λ[2, 2] : SSet.{u})).map ((nerve C).evVertex 0))
          ((ihom (Λ[2, 2] : SSet.{u})).map ((nerve C).evVertex 1)) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm s.pt) ≫
        lift (curry (snd _ (nerve C) ≫ (nerve C).toEHomStdSimplexZero))
          (const (diagramVertex (hornCospan.{u} (edgeOf f) (edgeOf g) ≫
            (nerve C).toEHomStdSimplexZero))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, expSHom_coneLegs]
    show _ = (expSHom _ _).Φ (uncurry (_ ≫ curry _))
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, whiskerLeft_snd,
      (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd]
    apply esep_nerve C
    intro a
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, coneLegsMap_app_one,
      coneFunctor_map_of_fst_zero s rfl rfl, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply, yonedaEquiv_symm_nerve_app]
  · simp only [Category.assoc, lift_snd]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, expSHom_coneLegs, comp_const,
      show (const (diagramVertex (hornCospan.{u} (edgeOf f) (edgeOf g) ≫
          (nerve C).toEHomStdSimplexZero)) : (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (hornCospan.{u} (edgeOf f) (edgeOf g) ≫
          (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])]
    rw [diagramVertex, Equiv.symm_apply_apply]
    show _ = (expSHom _ _).Φ (uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc, (expSHom _ _).nat, expSHom_toEHom, whiskerLeft_snd,
      whisker_const_eq, Category.assoc, ← coneLegsMap_restrict_one s, ← Category.assoc (fst _ _),
      comp_lift, comp_const, fst_lift_eq₂₂]

/-- The cone of `SSet.coneSpace (hornCospan f g)` in `nerve C` of a pullback cone of `C`: apex
`s.pt`, legs `coneLegsVertex s`. -/
def coneVertex {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y} (s : PullbackCone f g) :
    (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (coneLegsVertex s))
    (SSet.yonedaEquiv.symm (nerveEquiv.symm s.pt)) (coneLegs_condition s))

end NerveFiberLegs
