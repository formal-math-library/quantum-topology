import Canon.Lemmas.CobordismLurie.Equivariant.Projection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.StatementNotions.Supercohomology.Evaluation
import Canon.Lemmas.StatementNotions.Supercohomology.FreeOrbit

/-!
# Maps of superspaces from a free superspace

Fermion parity acts freely on the product of a space `K` with `Bℤ/2`.  Homotopy classes of maps of
superspaces from this product are the homotopy classes of maps of simplicial sets from `K`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherFusion
  HigherCat

namespace StatementNotions

/-- If fermion parity acts freely on the source, every map of superspaces up to coherent homotopy is
homotopic to an equivariant map. -/
theorem exists_toMapSpace {X Y : Superspace.{0}} [SSet.KanComplex Y.X]
    (hX : ∀ (n : SimplexCategoryᵒᵖ) (x : X.X.obj n),
      Function.Injective fun z : BZTwo.{0}.X.obj n => smulApp BZTwo.X X.X z x)
    (a : (Superspace.mapSpace X Y) _⦋0⦌) :
    ∃ f : X ⟶ Y, SSet.π₀.mk (Superspace.toMapSpace f) = SSet.π₀.mk a := by
  obtain ⟨b, hb⟩ := (CobordismLurie.Equivariant.isWeakEquivalence_precomp_snd_universalSpace
    (Y := Y.X) hX).bijective_mapπ₀.2 (SSet.π₀.mk a)
  induction b with | mk b
  refine ⟨{
    hom :=
      { app := fun c => ↾fun x => b.1.app c (c.unop.const ⦋0⦌ 0).op x
        naturality := fun c d θ => by
          ext x
          exact ihom_app_map b.1 (c.unop.const ⦋0⦌ 0).op θ x }
    isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun c z x => b.2 c _ z x }, Eq.trans ?_ hb⟩
  refine congrArg SSet.π₀.mk (Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun d => ?_)))
  have h : (c.unop.const ⦋0⦌ 0).op = d := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  ext p
  exact congrArg (fun d => b.1.app c d p.2) h

/-- A free superspace over a space `K`: every simplex has exactly one translate in `K`. -/
structure FreeSpace (X : Superspace.{0}) (K : SSet.{0}) where
  /-- The inclusion of `K`. -/
  incl : K ⟶ X.X
  /-- The simplex of `K` of a simplex. -/
  proj : X.X ⟶ K
  /-- The element that takes a simplex to `K`. -/
  back : X.X ⟶ BZTwo.{0}.X
  /-- The inclusion is a section. -/
  proj_incl {n : SimplexCategoryᵒᵖ} (k : K.obj n) : proj.app n (incl.app n k) = k
  /-- A simplex and its translates have the same simplex of `K`. -/
  proj_smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n) (x : X.X.obj n) :
    proj.app n (smulApp BZTwo.X X.X z x) = proj.app n x
  /-- The element of a translate. -/
  back_smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n) (x : X.X.obj n) :
    back.app n (smulApp BZTwo.X X.X z x) = mulApp BZTwo.X z (back.app n x)
  /-- The element takes the simplex to `K`. -/
  smul_back {n : SimplexCategoryᵒᵖ} (x : X.X.obj n) :
    smulApp BZTwo.X X.X (back.app n x) x = incl.app n (proj.app n x)

namespace FreeSpace

variable {X Y : Superspace.{0}} {K : SSet.{0}} (o : FreeSpace X K)

/-- The element of a simplex of `K` is the unit. -/
theorem back_incl {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    o.back.app n (o.incl.app n k) = oneApp BZTwo.X n := by
  have h := congrArg (o.back.app n) (o.smul_back (o.incl.app n k))
  rw [o.back_smul, mulApp_self, o.proj_incl] at h
  exact h.symm

/-- The map of superspaces given by a map from `K`. -/
noncomputable def extend (f : K ⟶ Y.X) : X ⟶ Y where
  hom :=
    { app := fun n => ↾fun x => smulApp BZTwo.X Y.X (o.back.app n x) (f.app n (o.proj.app n x))
      naturality := fun n m θ => by
        ext x
        refine Eq.trans ?_ (map_smulApp BZTwo.X Y.X θ _ _).symm
        exact congrArg₂ (smulApp BZTwo.X Y.X) (NatTrans.naturality_apply o.back θ x)
          ((congrArg (f.app m) (NatTrans.naturality_apply o.proj θ x)).trans
            (NatTrans.naturality_apply f θ _)) }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun c z x =>
    (congrArg₂ (fun w k => smulApp BZTwo.X Y.X w (f.app c k)) (o.back_smul z x)
      (o.proj_smul z x)).trans (mulApp_smulApp BZTwo.X Y.X z _ _)

/-- The extension of a map restricts to the map. -/
theorem incl_extend (f : K ⟶ Y.X) : o.incl ≫ (o.extend f).hom = f := by
  ext n k
  refine (congrArg₂ (fun w k => smulApp BZTwo.X Y.X w (f.app n k)) (o.back_incl k)
    (o.proj_incl k)).trans (oneApp_smulApp BZTwo.X Y.X _)

/-- A map of superspaces is the extension of its restriction. -/
theorem extend_incl (f : X ⟶ Y) : o.extend (o.incl ≫ f.hom) = f := by
  ext n x
  have h := (isModHom_iff_smulApp BZTwo.X X.X Y.X f.hom).1 f.isModHom n
  refine (congrArg (fun y => smulApp BZTwo.X Y.X (o.back.app n x) (f.hom.app n y))
    (o.smul_back x).symm).trans ?_
  rw [← h, ← mulApp_smulApp, mulApp_self, oneApp_smulApp]
  rfl

include o in
/-- Fermion parity acts freely. -/
theorem smul_injective (n : SimplexCategoryᵒᵖ) (x : X.X.obj n) :
    Function.Injective fun z : BZTwo.{0}.X.obj n => smulApp BZTwo.X X.X z x := by
  intro z w h
  have h' := congrArg (o.back.app n) h
  simp only [o.back_smul] at h'
  have h2 := congrArg (fun u => mulApp BZTwo.X u (o.back.app n x)) h'
  simpa only [mulApp_assoc, mulApp_self, mulApp_oneApp] using h2

variable [SSet.KanComplex Y.X]

/-- Extensions of homotopic maps are homotopic. -/
theorem mk_extend_eq {f g : K ⟶ Y.X} (H : SSet.Homotopy f g) :
    SSet.π₀.mk (Superspace.toMapSpace (o.extend f)) =
      SSet.π₀.mk (Superspace.toMapSpace (o.extend g)) := by
  let e : (Superspace.mapSpace X Y) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => smulApp BZTwo.X Y.X (o.back.app c p.2)
        (H.h.app c (o.proj.app c p.2, SSet.stdSimplex.objEquiv.symm b.unop))
       naturality := fun {c d} θ b => by
        ext p
        refine Eq.trans ?_ (map_smulApp BZTwo.X Y.X θ _ _).symm
        refine congrArg₂ (smulApp BZTwo.X Y.X) (NatTrans.naturality_apply o.back θ p.2) ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply H.h θ _)
        exact congrArg (H.h.app d) (Prod.ext (NatTrans.naturality_apply o.proj θ p.2) rfl) },
      fun c b z p => (congrArg₂ (fun w k => smulApp BZTwo.X Y.X w
        (H.h.app c (k, SSet.stdSimplex.objEquiv.symm b.unop))) (o.back_smul z p.2)
          (o.proj_smul z p.2)).trans (mulApp_smulApp BZTwo.X Y.X z _ _)⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine congrArg (smulApp BZTwo.X Y.X (o.back.app c p.2)) ?_
    refine Eq.trans ?_ (congrArg (fun f => f.app c (o.proj.app c p.2)) H.h₀)
    exact congrArg (fun q => H.h.app c (o.proj.app c p.2, q)) (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => congrArg
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom (Subsingleton.elim (α := Fin 1) _ 0)))))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine congrArg (smulApp BZTwo.X Y.X (o.back.app c p.2)) ?_
    refine Eq.trans ?_ (congrArg (fun f => f.app c (o.proj.app c p.2)) H.h₁)
    exact congrArg (fun q => H.h.app c (o.proj.app c p.2, q)) (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => congrArg
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom (Subsingleton.elim (α := Fin 1) _ 0)))))

/-- Homotopy classes of maps of superspaces from a free superspace are homotopy classes of maps of
simplicial sets. -/
noncomputable def classEquiv : HomotopyClass K Y.X ≃ SSet.π₀ (Superspace.mapSpace X Y) where
  toFun := Quot.lift (fun f => SSet.π₀.mk (Superspace.toMapSpace (o.extend f)))
    fun _ _ ⟨H⟩ => o.mk_extend_eq H
  invFun := SSet.π₀.lift (fun a => HomotopyClass.mk (o.incl ≫ underlying a)) fun _ _ e =>
    Quot.sound ⟨homotopyPrecomp o.incl (underlyingHomotopy e)⟩
  left_inv c := by
    induction c using Quot.ind with
    | mk f => exact congrArg HomotopyClass.mk (o.incl_extend f)
  right_inv c := by
    induction c with | mk a
    obtain ⟨f, hf⟩ := exists_toMapSpace o.smul_injective a
    rw [← hf]
    exact congrArg (fun f => SSet.π₀.mk (Superspace.toMapSpace f)) (o.extend_incl f)

end FreeSpace

section Product

variable {H : Type} [Group H] (θ : IdInvolution (SingleObj (ℤˣ × H)))
  (hθ : θ.app (SingleObj.star (ℤˣ × H)) = ((-1, 1) : ℤˣ × H))

include hθ in
/-- An element of `ℤ/2` acts on `{1, -1} × H` as the corresponding element of the first factor. -/
theorem pow_prod (z : Parity.{0}) (g : ℤˣ × H) :
    unitsHom (@id (ℤˣ × H) (θ.pow z (SingleObj.star (ℤˣ × H))) * g).1 = z * unitsHom g.1 ∧
      (@id (ℤˣ × H) (θ.pow z (SingleObj.star (ℤˣ × H))) * g).2 = g.2 := by
  unfold IdInvolution.pow
  split
  next h =>
    rw [h, one_mul]
    exact ⟨congrArg unitsHom (one_mul g.1), one_mul g.2⟩
  next h =>
    have h1 : z = ULift.up (Multiplicative.ofAdd 1) := by
      obtain ⟨z⟩ := z
      have : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
        unfold Multiplicative; decide
      rcases this z with rfl | rfl
      exacts [(h rfl).elim, rfl]
    have h2 : ∀ u, unitsHom (-1 * u) = ULift.up (Multiplicative.ofAdd 1) * unitsHom u := by decide
    rw [h1, hθ]
    exact ⟨h2 g.1, one_mul g.2⟩

/-- The classifying space of `{1, -1} × H`, on which fermion parity acts by `-1`, is free over the
classifying space of `H`. -/
noncomputable def freeSpaceProd : FreeSpace θ.superspace (nerve (SingleObj H)) where
  incl := nerveMap (SingleObj.mapHom H (ℤˣ × H) (MonoidHom.inr ℤˣ H))
  proj := nerveMap (SingleObj.mapHom (ℤˣ × H) H (MonoidHom.snd ℤˣ H))
  back := nerveMap (SingleObj.mapHom (ℤˣ × H) Parity.{0} (unitsHom.comp (MonoidHom.fst ℤˣ H)))
  proj_incl _ := rfl
  proj_smul := fun {n} z x => by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (pow_prod θ hθ (z.map f) (x.map f)).2
  back_smul := fun {n} z x => by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (pow_prod θ hθ (z.map f) (x.map f)).1
  smul_back := fun {n} x => by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h (g : ℤˣ × H) :
        @id (ℤˣ × H) (θ.pow (unitsHom g.1) (SingleObj.star (ℤˣ × H))) * g = (1, g.2) := by
      have h1 : ∀ a, unitsHom a = 1 → a = 1 := by decide
      have h2 : ∀ a, unitsHom a * unitsHom a = 1 := by decide
      obtain ⟨h3, h4⟩ := pow_prod θ hθ (unitsHom g.1) g
      exact Prod.ext (h1 _ (h3.trans (h2 _))) h4
    exact h (x.map f)

end Product

end StatementNotions
