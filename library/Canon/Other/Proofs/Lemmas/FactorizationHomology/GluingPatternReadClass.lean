import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontImages

/-!
# Classes of motions of discs read at the standard families

A class of motions between families of discs is read as the class of its shadow between the
standard families of their orders, through the canonical classes. Reading is faithful, functorial
and commutes with renumbering.

## Main definitions

* `Canon.GluingPattern.readClass`: the reading of a class of motions of discs.

## Main results

* `Canon.GluingPattern.readClass_comp`, `Canon.GluingPattern.readClass_injective`
* `Canon.GluingPattern.readClass_relabel`
* `Canon.GluingPattern.readClass_standardLift`, `Canon.GluingPattern.readClass_discFrontLoop`
-/

open CategoryTheory

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- A class of motions of discs, read between the standard families of the orders of its ends. -/
def readClass {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r)}
    {ν ν' : Equiv.Perm (Fin r)} (h : P.order (P.shadow r x.as) = ν)
    (h' : P.order (P.shadow r y.as) = ν') (f : x ⟶ y) :
    FundamentalGroupoid.mk (P.standardFamily ν) ⟶ FundamentalGroupoid.mk (P.standardFamily ν') :=
  inv (P.canonicalHom _ h) ≫ (FundamentalGroupoid.map (P.shadow r)).map f ≫ P.canonicalHom _ h'

private theorem conj_comp {C : Type*} [Category* C] {W X Y Z Y' Z' : C} (a : X ⟶ W) [IsIso a]
    (b : Y ⟶ Y') [IsIso b] (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z ⟶ Z') :
    inv a ≫ (f ≫ g) ≫ c = (inv a ≫ f ≫ b) ≫ inv b ≫ g ≫ c := by
  simp

private theorem conj_map {C D : Type*} [Groupoid C] [Groupoid D] (G : C ⥤ D) {X Y W W' : C}
    {U V : D} {a : X ⟶ W} {b : Y ⟶ W'} {f : X ⟶ Y} {a' : U ⟶ G.obj W}
    {b' : V ⟶ G.obj W'} {f' : U ⟶ V} (hU : U = G.obj X) (hV : V = G.obj Y)
    (ha : a' = eqToHom hU ≫ G.map a) (hb : b' = eqToHom hV ≫ G.map b)
    (hf : f' = eqToHom hU ≫ G.map f ≫ eqToHom hV.symm) :
    inv a' ≫ f' ≫ b' = G.map (inv a ≫ f ≫ b) := by
  subst hU hV ha hb hf
  simp

variable {P} {x y z : FundamentalGroupoid (DiscEmbeddings P.orientation r)}
  {ν ν' ν'' : Equiv.Perm (Fin r)} {h : P.order (P.shadow r x.as) = ν}
  {h' : P.order (P.shadow r y.as) = ν'}

theorem readClass_comp (h'' : P.order (P.shadow r z.as) = ν'') (f : x ⟶ y) (g : y ⟶ z) :
    P.readClass h h'' (f ≫ g) = P.readClass h h' f ≫ P.readClass h' h'' g := by
  exact (congrArg (fun t => inv (P.canonicalHom _ h) ≫ t ≫ P.canonicalHom _ h'')
    ((FundamentalGroupoid.map (P.shadow r)).map_comp f g)).trans
      (conj_comp _ (P.canonicalHom _ h') _ _ _)

theorem readClass_id : P.readClass h h (𝟙 x) = 𝟙 _ := by
  exact (IsIso.inv_comp_eq _).2
    ((congrArg (· ≫ _) ((FundamentalGroupoid.map (P.shadow r)).map_id x)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

theorem readClass_inv (f : x ⟶ y) : P.readClass h' h (inv f) = inv (P.readClass h h' f) := by
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← readClass_comp, IsIso.hom_inv_id, readClass_id]

theorem readClass_injective : Function.Injective (P.readClass h h') := fun f g e => by
  refine (FundamentalGroupoid.map (P.shadow r)).map_injective ?_
  exact (cancel_mono (P.canonicalHom _ h')).1
    ((cancel_epi (inv (P.canonicalHom _ h))).1 e)

theorem readClass_eqToHom (e : x = y) (h' : P.order (P.shadow r y.as) = ν) :
    P.readClass h h' (eqToHom e) = 𝟙 _ := by
  subst e
  exact readClass_id

theorem order_shadow_relabel (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings P.orientation r) :
    P.order (P.shadow r ((DiscConfiguration.relabel τ).precomp e)) =
      τ⁻¹ * P.order (P.shadow r e) := by
  rw [P.shadow_relabel_precomp, P.order_subfamily]

theorem map_shadow_relabel (τ : Equiv.Perm (Fin r)) :
    (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙
        FundamentalGroupoid.map (P.shadow r) :
      FundamentalGroupoid (DiscEmbeddings P.orientation r) ⥤ _) =
      FundamentalGroupoid.map (P.shadow r) ⋙
        FundamentalGroupoid.map (P.subfamily τ τ.injective) := by
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  exact congrArg FundamentalGroupoid.map (ContinuousMap.ext (P.shadow_relabel_precomp τ))

theorem eqToHom_comp_canonicalHom {c c' : P.PointFamily r} (e : c = c')
    (h : P.order c' = ν) :
    eqToHom (congrArg FundamentalGroupoid.mk e) ≫ P.canonicalHom c' h =
      P.canonicalHom c (by rw [e, h]) := by
  subst e
  simp

variable (h h') in
/-- Reading commutes with renumbering. -/
theorem readClass_relabel (τ : Equiv.Perm (Fin r)) (f : x ⟶ y) :
    P.readClass (x := (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).obj x)
        (y := (FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).obj y)
        ((order_shadow_relabel τ x.as).trans (congrArg (τ⁻¹ * ·) h))
        ((order_shadow_relabel τ y.as).trans (congrArg (τ⁻¹ * ·) h'))
        ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map f) =
      (FundamentalGroupoid.map (P.subfamily τ τ.injective)).map (P.readClass h h' f) := by
  refine conj_map (FundamentalGroupoid.map (P.subfamily τ τ.injective))
    (a := P.canonicalHom _ h) (b := P.canonicalHom _ h')
    (congrArg FundamentalGroupoid.mk (P.shadow_relabel_precomp τ x.as))
    (congrArg FundamentalGroupoid.mk (P.shadow_relabel_precomp τ y.as)) ?_ ?_
    (Functor.congr_hom (map_shadow_relabel (P := P) τ) f)
  all_goals rw [P.map_subfamily_canonicalHom]
  all_goals exact (eqToHom_comp_canonicalHom (P.shadow_relabel_precomp τ _) _).symm

/-- Equal maps of families give equal readings. -/
theorem readClass_map_congr {r' : ℕ}
    {f g : C(DiscEmbeddings P.orientation r', DiscEmbeddings P.orientation r)} (e : f = g)
    {x y : FundamentalGroupoid (DiscEmbeddings P.orientation r')}
    (h : P.order (P.shadow r ((FundamentalGroupoid.map f).obj x).as) = ν)
    (h' : P.order (P.shadow r ((FundamentalGroupoid.map f).obj y).as) = ν') (p : x ⟶ y)
    (k : P.order (P.shadow r ((FundamentalGroupoid.map g).obj x).as) = ν)
    (k' : P.order (P.shadow r ((FundamentalGroupoid.map g).obj y).as) = ν') :
    P.readClass h h' ((FundamentalGroupoid.map f).map p) =
      P.readClass k k' ((FundamentalGroupoid.map g).map p) := by
  subst e
  rfl

variable (P)

/-- The lift of a loop of points is read as that loop. -/
theorem readClass_standardLift
    (g : FundamentalGroupoid.mk (P.standardFamily (1 : Equiv.Perm (Fin r))) ⟶
      FundamentalGroupoid.mk (P.standardFamily 1)) :
    P.readClass (P.order_shadow_standard r) (P.order_shadow_standard r) (P.standardLift g) = g :=
  (IsIso.inv_comp_eq _).2 (P.map_shadow_standardLift g)

/-- The loop of two discs round a handle is read as that of the first point. -/
theorem readClass_discFrontLoop (a : Fin n) :
    P.readClass (P.order_shadow_standard 2) (P.order_shadow_standard 2) (P.discFrontLoop a) =
      pathHom (P.frontLoop a 1) :=
  (IsIso.inv_comp_eq _).2 (P.map_shadow_discFrontLoop a)

end Canon.GluingPattern

end
