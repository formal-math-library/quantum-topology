import Canon.Models.NerveFiberConeVertex

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- The simplicial set `Δ¹ × (Λ[2, 2] × Δ¹)` carrying the legs of an edge of a cone space. -/
abbrev CEShape : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ ((Λ[2, 2] : SSet.{u}) ⊗ Δ[1])

/-- The cone coordinate of `(a, t)`: `0` the source apex, `1` the target apex, `2` the
cospan. -/
def chi (a t : Fin 2) : Fin 3 := if a = 1 then 2 else if t = 0 then 0 else 1

/-- `chi` is monotone. -/
theorem chi_mono : ∀ a a' t t' : Fin 2, a ≤ a' → t ≤ t' → chi a t ≤ chi a' t' := by
  unfold chi; decide

/-- `chi 0 t` is an apex coordinate. -/
theorem chi_zero_ne (t : Fin 2) : chi 0 t ≠ 2 := by
  fin_cases t <;> decide

/-- The coordinate of a vertex of `CEShape` in `Fin 3 × WalkingCospan`. -/
def ceCoord (v : CEShape.{u} _⦋0⦌) : Fin 3 × WalkingCospan :=
  (chi (stdSimplex.obj₀Equiv v.1) (stdSimplex.obj₀Equiv v.2.2),
    cospanObj (stdSimplex.obj₀Equiv v.2.1.1))

/-- The endpoints of an edge of `CEShape` are ordered and joined in the horn. -/
theorem ceAllowed (s : CEShape.{u} _⦋1⦌) :
    (ceCoord (CEShape.δ 1 s)).1 ≤ (ceCoord (CEShape.δ 0 s)).1 ∧
      CospanAllowed (stdSimplex.obj₀Equiv (CEShape.δ 1 s).2.1.1)
        (stdSimplex.obj₀Equiv (CEShape.δ 0 s).2.1.1) := by
  obtain ⟨a, k, b⟩ := s
  have h := coneAllowed_of_simplex.{u} ((a, (k, t₁)) : ConeShape.{u} _⦋1⦌)
  exact ⟨chi_mono _ _ _ _ h.1 (stdSimplex.monotone_apply b (Fin.zero_le 1)), h.2⟩

/-- The morphism of `Fin 3 × WalkingCospan` of an edge of `CEShape`. -/
def ceHom {v w : CEShape.{u} _⦋0⦌} (e : Edge v w) : ceCoord v ⟶ ceCoord w := by
  have h := ceAllowed e.edge
  rw [e.src_eq, e.tgt_eq] at h
  exact (homOfLE h.1, cospanHom _ _ h.2)

/-- `Fin 3 × WalkingCospan` is thin. -/
scoped instance subsingleton_hom_three_cospan (a b : Fin 3 × WalkingCospan) :
    Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The map `CEShape ⟶ N C` of a functor `Fin 3 × WalkingCospan ⥤ C`. -/
def ceMap (F : Fin 3 × WalkingCospan ⥤ C) : CEShape.{u} ⟶ nerve C :=
  nerveLift (Truncated.HomotopyCategory.lift (fun v => F.obj (ceCoord v))
    (fun e => F.map (ceHom (Edge.ofTruncated (X := CEShape) e)))
    (fun _ => (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))
    (fun _ => (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))))

/-- `ceMap F` on an edge is the morphism of `F` along it. -/
theorem ceMap_app_one (F : Fin 3 × WalkingCospan ⥤ C) (s : CEShape.{u} _⦋1⦌) :
    (ceMap F).app _ s = ComposableArrows.mk₁ (F.map (ceHom (Edge.mk' s))) := by
  rw [ceMap, nerveLift_app_one]
  refine congrArg _ ?_
  exact Category.id_comp _

/-- `ceMap F` on a vertex is the object of `F` at it. -/
theorem ceMap_app_zero (F : Fin 3 × WalkingCospan ⥤ C) (v : CEShape.{u} _⦋0⦌) :
    (ceMap F).app _ v = nerveEquiv.symm (F.obj (ceCoord v)) := by
  rw [ceMap, nerveLift_app_zero]
  rfl

/-- The functor `Fin 3 × WalkingCospan ⥤ C` of a morphism `m` of pullback cones. -/
def coneEdgeFunctor (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) :
    Fin 3 × WalkingCospan ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₂ ((Functor.const WalkingCospan).map m) s'.π)

/-- On the target face the edge functor is the cone functor of `s'`. -/
theorem coneEdgeFunctor_tgt (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    (p q : Fin 2 × WalkingCospan)
    (k : ((chi p.1 1, p.2) : Fin 3 × WalkingCospan) ⟶ (chi q.1 1, q.2)) (k' : p ⟶ q) :
    ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k) =
      ComposableArrows.mk₁ ((coneFunctor s').map k') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨k₁', k₂'⟩ := k'
  obtain rfl : k₂ = k₂' := Subsingleton.elim _ _
  have h := leOfHom k₁'
  revert k₁ k₁'
  fin_cases p₁ <;> fin_cases q₁ <;> intro k₁ k₁' <;> rfl

/-- On the source face the edge functor is the cone functor of `s`. -/
theorem coneEdgeFunctor_src (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    (hm : (Functor.const WalkingCospan).map m ≫ s'.π = s.π) (p q : Fin 2 × WalkingCospan)
    (k : ((chi p.1 0, p.2) : Fin 3 × WalkingCospan) ⟶ (chi q.1 0, q.2)) (k' : p ⟶ q) :
    ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k) =
      ComposableArrows.mk₁ ((coneFunctor s).map k') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨k₁', k₂'⟩ := k'
  obtain rfl : k₂ = k₂' := Subsingleton.elim _ _
  have h := leOfHom k₁'
  revert k₁ k₁'
  fin_cases p₁ <;> fin_cases q₁ <;> intro k₁ k₁'
  · rfl
  · show ComposableArrows.mk₁ (((Functor.const WalkingCospan).map m ≫ s'.π).app p₂ ≫ _) = _
    rw [hm]
    rfl
  · exact absurd h (by simp)
  · rfl

/-- Away from the cospan the edge functor depends only on the cone coordinates. -/
theorem coneEdgeFunctor_apex (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    (p q p' q' : Fin 3 × WalkingCospan) (hp : p.1 = p'.1) (hq : q.1 = q'.1) (h2 : q.1 ≠ 2)
    (k : p ⟶ q) (k' : p' ⟶ q') :
    ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k) =
      ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k') := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨p₁', p₂'⟩ := p'
  obtain ⟨q₁', q₂'⟩ := q'
  obtain rfl : p₁ = p₁' := hp
  obtain rfl : q₁ = q₁' := hq
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨k₁', k₂'⟩ := k'
  have h := leOfHom k₁
  revert k₁ k₁' h2
  fin_cases p₁ <;> fin_cases q₁ <;> intro h2 k₁ k₁' <;>
    first | rfl | (exact (h2 rfl).elim) | (exact absurd h (by simp))

/-- `coneEdgeFunctor_src` with the endpoints given by equations. -/
theorem coneEdgeFunctor_src' (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    (hm : (Functor.const WalkingCospan).map m ≫ s'.π = s.π)
    {a b : Fin 3 × WalkingCospan} {p q : Fin 2 × WalkingCospan} (k : a ⟶ b) (k' : p ⟶ q)
    (ha : a = (chi p.1 0, p.2)) (hb : b = (chi q.1 0, q.2)) :
    ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k) =
      ComposableArrows.mk₁ ((coneFunctor s).map k') := by
  subst ha hb
  exact coneEdgeFunctor_src s s' m hm p q k k'

/-- `coneEdgeFunctor_tgt` with the endpoints given by equations. -/
theorem coneEdgeFunctor_tgt' (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    {a b : Fin 3 × WalkingCospan} {p q : Fin 2 × WalkingCospan} (k : a ⟶ b) (k' : p ⟶ q)
    (ha : a = (chi p.1 1, p.2)) (hb : b = (chi q.1 1, q.2)) :
    ComposableArrows.mk₁ ((coneEdgeFunctor s s' m).map k) =
      ComposableArrows.mk₁ ((coneFunctor s').map k') := by
  subst ha hb
  exact coneEdgeFunctor_tgt s s' m p q k k'

/-- The apex edge `{0} × {0} × Δ¹` of `CEShape`. -/
def coneApexIncl : (Δ[1] : SSet.{u}) ⟶ CEShape.{u} :=
  lift (const v₀) (lift (const cv₀) (𝟙 _))

/-- A map `Δ¹ × (K × A) ⟶ N C` restricting to an apex map at `0` and to the diagram at `1` gives
a map `A ⟶ coneSpace p`. -/
theorem cone_cond {K A : SSet.{u}} {p : K ⟶ nerve C}
    (G : (Δ[1] : SSet.{u}) ⊗ (K ⊗ A) ⟶ nerve C) (ap : A ⟶ nerve C)
    (h₀ : ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ A)) ≫ G = snd _ _ ≫ snd _ _ ≫ ap)
    (h₁ : ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ A)) ≫ G = snd _ _ ≫ fst _ _ ≫ p) :
    (expIhom K _).Φ.symm ((expSHom Δ[1] (nerve C)).Φ.symm G) ≫
        lift ((ihom K).map ((nerve C).evVertex 0)) ((ihom K).map ((nerve C).evVertex 1)) =
      ap ≫ lift (curry (snd K (nerve C) ≫ (nerve C).toEHomStdSimplexZero))
        (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero))) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₀,
      (expIhom _ _).nat]
    show _ = (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry, (expSHom _ _).nat, (expSHom _ _).nat, expSHom_toEHom]
    simp only [whiskerLeft_snd_assoc, whiskerLeft_snd]
  · simp only [Category.assoc, lift_snd, comp_const]
    apply (expIhom _ _).Φ.injective
    apply (expSHom _ _).Φ.injective
    rw [uncurry_comp_map, expSHom_evVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₁,
      ← comp_const (stdSimplex.isTerminalObj₀.from A),
      show (const (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) :
        (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.yonedaEquiv.symm (diagramVertex (p ≫ (nerve C).toEHomStdSimplexZero)) from
        SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]),
      (expIhom _ _).nat, diagramVertex, Equiv.symm_apply_apply]
    show _ = (expSHom _ _).Φ (_ ≫ uncurry (curry _))
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc, (expSHom _ _).nat, (expSHom _ _).nat,
      expSHom_toEHom]
    simp only [Category.assoc, whiskerLeft_snd_assoc, whiskerLeft_snd, whiskerLeft_fst]

/-- At the cospan end the edge map is the cospan. -/
theorem ceFace_one (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ ((Λ[2, 2] : SSet.{u}) ⊗ Δ[1])) ≫
        ceMap (coneEdgeFunctor s s' m) =
      snd _ _ ≫ fst _ _ ≫ hornCospan.{u} (edgeOf f) (edgeOf g) := by
  rw [← coneLegsMap_restrict_one s']
  apply esep_nerve C
  intro z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [ceMap_app_one, coneLegsMap_app_one]
  obtain ⟨t, k, b⟩ := z
  exact coneEdgeFunctor_tgt' s s' m _ _ (by rfl) (by rfl)

/-- At the apex end the edge map is its apex edge. -/
theorem ceFace_zero (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ ((Λ[2, 2] : SSet.{u}) ⊗ Δ[1])) ≫
        ceMap (coneEdgeFunctor s s' m) =
      snd _ _ ≫ snd _ _ ≫ coneApexIncl ≫ ceMap (coneEdgeFunctor s s' m) := by
  apply esep_nerve C
  intro z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [ceMap_app_one, ceMap_app_one]
  obtain ⟨t, k, b⟩ := z
  exact coneEdgeFunctor_apex s s' m _ _ _ _ (by rfl) (by rfl) (fun h => chi_zero_ne _ h) _ _

/-- The legs and apex of an edge of the cone space of a morphism of pullback cones. -/
def coneEdgeLift (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) :
    (Δ[1] : SSet.{u}) ⟶ coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g)) :=
  pullback.lift ((expIhom _ _).Φ.symm ((expSHom Δ[1] (nerve C)).Φ.symm
      (ceMap (coneEdgeFunctor s s' m))))
    (coneApexIncl ≫ ceMap (coneEdgeFunctor s s' m))
    (cone_cond _ _ (ceFace_zero s s' m) (ceFace_one s s' m))

/-- The legs of `coneEdgeLift` are `ceMap` of the edge functor. -/
theorem coneSimplexLegs_edgeLift (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) :
    coneSimplexLegs (SSet.yonedaEquiv (coneEdgeLift s s' m)) = ceMap (coneEdgeFunctor s s' m) := by
  rw [coneSimplexLegs, coneEdgeLift, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The apexes of the ends of `coneEdgeLift`. -/
theorem coneApex_edgeLift (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt) (i : Fin 2) :
    coneApex ((coneSpace _).δ i (SSet.yonedaEquiv (coneEdgeLift s s' m))) =
      (ceMap (coneEdgeFunctor s s' m)).app _ (CEShape.δ i (coneApexIncl.app _ ι₁)) := by
  rw [coneApex, ← δ_app, ← SSet.yonedaEquiv_comp, coneEdgeLift, pullback.lift_snd,
    SSet.yonedaEquiv_comp, δ_app]
  rfl

/-- The edge `coneVertex s ⟶ coneVertex s'` of a morphism of pullback cones. -/
def coneEdge (s s' : PullbackCone f g) (m : s.pt ⟶ s'.pt)
    (hm : (Functor.const WalkingCospan).map m ≫ s'.π = s.π) :
    (coneSpace (hornCospan.{u} (edgeOf f) (edgeOf g))).Edge (coneVertex s) (coneVertex s') :=
  Edge.mk (SSet.yonedaEquiv (coneEdgeLift s s' m))
    (by
      refine coneSpace_vertex_ext ?_ fun v => ?_
      · rw [coneApex_edgeLift, ceMap_app_zero, coneApex_coneVertex]
        rfl
      · have : coneSimplexLegs ((coneSpace _).δ 1 (SSet.yonedaEquiv (coneEdgeLift s s' m))) =
            coneSimplexLegs (coneVertex s) := by
          rw [coneSimplexLegs_coneVertex]
          refine (coneSimplexLegs_map (SimplexCategory.δ 1) _).trans ?_
          rw [coneSimplexLegs_edgeLift]
          apply esep_nerve C
          intro z
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ceMap_app_one, coneLegsMap_app_one]
          obtain ⟨a, k, t⟩ := z
          obtain rfl : t = t₁ := pt_eq _ _
          exact coneEdgeFunctor_src' s s' m hm _ _ (by rfl) (by rfl)
        rw [this])
    (by
      refine coneSpace_vertex_ext ?_ fun v => ?_
      · rw [coneApex_edgeLift, ceMap_app_zero, coneApex_coneVertex]
        rfl
      · have : coneSimplexLegs ((coneSpace _).δ 0 (SSet.yonedaEquiv (coneEdgeLift s s' m))) =
            coneSimplexLegs (coneVertex s') := by
          rw [coneSimplexLegs_coneVertex]
          refine (coneSimplexLegs_map (SimplexCategory.δ 0) _).trans ?_
          rw [coneSimplexLegs_edgeLift]
          apply esep_nerve C
          intro z
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ceMap_app_one, coneLegsMap_app_one]
          obtain ⟨a, k, t⟩ := z
          exact coneEdgeFunctor_tgt' s s' m _ _ (by rfl) (by rfl)
        rw [this])

end NerveFiberLegs
