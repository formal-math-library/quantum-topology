import Canon.Other.Proofs.Algebra.MoritaBicategory.Naturality

/-!
# Evaluation of structure cells of the Morita bicategory on pure tensors

In a composite of tensor products and composites of bimodules, tuples of elements of the factors
name pure tensors, the bimodules of the structure contributing their distinguished elements. A
structure isomorphism between two such composites only regroups and permutes the factors; the
class `Canon.Alg2.GenIso` finds this description of it by instance search, also for pastings, and
its value on a tuple holds by `rfl`.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData

variable {k : Type u} [CommRing k] {A A' A'' B B' B'' C C' D : Alg2 k}

/-- A type of names for pure tensors in a bimodule. -/
class Gen (M : A ⟶ B) where
  /-- The names. -/
  carrier : Type u
  /-- The element of the bimodule with a given name. -/
  gen : carrier → space M

/-- The single name of the distinguished element of a bimodule of an algebra map. -/
@[reducible]
noncomputable def genPt (M : A ⟶ B) [AlgHomRep M] : Gen M where
  carrier := PUnit.{u + 1}
  gen _ := pt M

/-- Every element as its own name. -/
@[reducible]
noncomputable def genSpace (M : A ⟶ B) : Gen M where
  carrier := space M
  gen := id

noncomputable instance algHomRepLeftUnitorInv (A : Alg2 k) :
    AlgHomRep (leftUnitor (B := Alg2 k) A).inv :=
  algHomRepOfAlgHom (leftUnitEquiv A).symm.toAlgHom

noncomputable instance algHomRepRightUnitorInv (A : Alg2 k) :
    AlgHomRep (rightUnitor (B := Alg2 k) A).inv :=
  algHomRepOfAlgHom (rightUnitEquiv A).symm.toAlgHom

instance preservesPtLeftUnitorUnit (A : Alg2 k) :
    PreservesPt (leftUnitor (B := Alg2 k) A).unit.hom :=
  preservesPtOfAlgEquivUnit (leftUnitEquiv A)

instance preservesPtLeftUnitorCounit (A : Alg2 k) :
    PreservesPt (leftUnitor (B := Alg2 k) A).counit.hom :=
  preservesPtOfAlgEquivCounit (leftUnitEquiv A)

instance preservesPtRightUnitorUnit (A : Alg2 k) :
    PreservesPt (rightUnitor (B := Alg2 k) A).unit.hom :=
  preservesPtOfAlgEquivUnit (rightUnitEquiv A)

instance preservesPtRightUnitorCounit (A : Alg2 k) :
    PreservesPt (rightUnitor (B := Alg2 k) A).counit.hom :=
  preservesPtOfAlgEquivCounit (rightUnitEquiv A)

@[reducible]
noncomputable instance genId (A : Alg2 k) : Gen (𝟙 A) := genPt _

@[reducible]
noncomputable instance genAssociator (A B C : Alg2 k) :
    Gen (associator (B := Alg2 k) A B C).hom := genPt _

@[reducible]
noncomputable instance genAssociatorInv (A B C : Alg2 k) :
    Gen (associator (B := Alg2 k) A B C).inv := genPt _

@[reducible]
noncomputable instance genLeftUnitor (A : Alg2 k) : Gen (leftUnitor (B := Alg2 k) A).hom :=
  genPt _

@[reducible]
noncomputable instance genLeftUnitorInv (A : Alg2 k) : Gen (leftUnitor (B := Alg2 k) A).inv :=
  genPt _

@[reducible]
noncomputable instance genRightUnitor (A : Alg2 k) : Gen (rightUnitor (B := Alg2 k) A).hom :=
  genPt _

@[reducible]
noncomputable instance genRightUnitorInv (A : Alg2 k) : Gen (rightUnitor (B := Alg2 k) A).inv :=
  genPt _

@[reducible]
noncomputable instance genBraiding (A B : Alg2 k) : Gen (braiding (B := Alg2 k) A B) := genPt _

@[reducible]
noncomputable instance genComp (f : A ⟶ B) (g : B ⟶ C) [Gen f] [Gen g] : Gen (f ≫ g) where
  carrier := Gen.carrier g × Gen.carrier f
  gen x := cmk f g (Gen.gen x.1) (Gen.gen x.2)

@[reducible]
noncomputable instance genTensor (f : A ⟶ B) (g : A' ⟶ B') [Gen f] [Gen g] :
    Gen (tensorHom f g) where
  carrier := Gen.carrier f × Gen.carrier g
  gen x := tmk f g (Gen.gen x.1) (Gen.gen x.2)

/-- A bimodule of an algebra map with a single name, that of its distinguished element. -/
class IsPtGen (M : A ⟶ B) [AlgHomRep M] [Gen M] where
  /-- The name. -/
  unique : Gen.carrier M ≃ PUnit.{u + 1}
  /-- It names the distinguished element. -/
  gen_eq : ∀ x, Gen.gen (M := M) x = pt M

noncomputable instance isPtGenId (A : Alg2 k) : IsPtGen (𝟙 A) := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenAssociator (A B C : Alg2 k) :
    IsPtGen (associator (B := Alg2 k) A B C).hom := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenAssociatorInv (A B C : Alg2 k) :
    IsPtGen (associator (B := Alg2 k) A B C).inv := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenLeftUnitor (A : Alg2 k) :
    IsPtGen (leftUnitor (B := Alg2 k) A).hom := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenLeftUnitorInv (A : Alg2 k) :
    IsPtGen (leftUnitor (B := Alg2 k) A).inv := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenRightUnitor (A : Alg2 k) :
    IsPtGen (rightUnitor (B := Alg2 k) A).hom := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenRightUnitorInv (A : Alg2 k) :
    IsPtGen (rightUnitor (B := Alg2 k) A).inv := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenBraiding (A B : Alg2 k) :
    IsPtGen (braiding (B := Alg2 k) A B) := ⟨.refl _, fun _ => rfl⟩

noncomputable instance isPtGenComp (f : A ⟶ B) (g : B ⟶ C) [AlgHomRep f] [AlgHomRep g] [Gen f]
    [Gen g] [IsPtGen f] [IsPtGen g] : IsPtGen (f ≫ g) :=
  ⟨(Equiv.prodCongr IsPtGen.unique IsPtGen.unique).trans (Equiv.punitProd PUnit), fun x => by
    rw [pt_comp, ← IsPtGen.gen_eq x.1, ← IsPtGen.gen_eq x.2]; rfl⟩

noncomputable instance isPtGenTensor (f : A ⟶ B) (g : A' ⟶ B') [AlgHomRep f] [AlgHomRep g]
    [Gen f] [Gen g] [IsPtGen f] [IsPtGen g] : IsPtGen (tensorHom f g) :=
  ⟨(Equiv.prodCongr IsPtGen.unique IsPtGen.unique).trans (Equiv.punitProd PUnit), fun x => by
    show tmk f g (Gen.gen x.1) (Gen.gen x.2) = pt (tensorBimodule f g)
    rw [pt_tensorBimodule, IsPtGen.gen_eq, IsPtGen.gen_eq]⟩

/-- The named elements generate the bimodule as a left module. -/
class IsGenerating (M : A ⟶ B) [Gen M] : Prop where
  /-- A property that passes to sums and holds at the multiples of named elements holds
  everywhere. -/
  induction : ∀ {motive : space M → Prop}, motive 0 →
    (∀ x y, motive x → motive y → motive (x + y)) →
    (∀ b t, motive (lact M b (Gen.gen t))) → ∀ x, motive x

instance isGeneratingOfIsPtGen (M : A ⟶ B) [AlgHomRep M] [Gen M] [IsPtGen M] : IsGenerating M where
  induction _ _ h x := by
    obtain ⟨b, rfl⟩ := exists_lact_pt M x
    have := h b ((IsPtGen.unique (M := M)).symm PUnit.unit)
    rwa [IsPtGen.gen_eq] at this

instance isGeneratingComp (f : A ⟶ B) (g : B ⟶ C) [Gen f] [Gen g] [IsGenerating f]
    [IsGenerating g] : IsGenerating (f ≫ g) where
  induction {motive} zero add h x := by
    induction x using cmk_induction with
    | zero => exact zero
    | add x y hx hy => exact add x y hx hy
    | tmul y x =>
      refine IsGenerating.induction (M := f) (motive := fun x => ∀ y, motive (cmk f g y x))
        (fun y => ?_) (fun x x' hx hx' y => ?_) (fun b t y => ?_) x y
      · rw [map_zero]; exact zero
      · rw [map_add]; exact add _ _ (hx y) (hx' y)
      · rw [← cmk_ract]
        refine IsGenerating.induction (M := g)
          (motive := fun z => motive (cmk f g z (Gen.gen t))) ?_ (fun z z' hz hz' => ?_)
          (fun c u => ?_) (ract g y b)
        · rw [map_zero, LinearMap.zero_apply]; exact zero
        · rw [map_add, LinearMap.add_apply]; exact add _ _ hz hz'
        · rw [← lact_cmk]; exact h c (u, t)

instance isGeneratingTensor (f : A ⟶ B) (g : A' ⟶ B') [Gen f] [Gen g] [IsGenerating f]
    [IsGenerating g] : IsGenerating (tensorHom f g) where
  induction {motive} zero add h x := by
    induction x using tmk_induction with
    | zero => exact zero
    | add x y hx hy => exact add x y hx hy
    | tmul x y =>
      refine IsGenerating.induction (M := f) (motive := fun x => ∀ y, motive (tmk f g x y))
        (fun y => ?_) (fun x x' hx hx' y => ?_) (fun b t y => ?_) x y
      · rw [map_zero, LinearMap.zero_apply]; exact zero
      · rw [map_add, LinearMap.add_apply]; exact add _ _ (hx y) (hx' y)
      · refine IsGenerating.induction (M := g)
          (motive := fun z => motive (tmk f g (lact f b (Gen.gen t)) z)) ?_ (fun z z' hz hz' => ?_)
          (fun c u => ?_) y
        · rw [map_zero]; exact zero
        · rw [map_add]; exact add _ _ hz hz'
        · rw [← lact_tmk]; exact h _ (t, u)

/-- Bimodule maps out of a generated bimodule agree if they agree on named elements. -/
lemma hom₂_ext_gen {M N : A ⟶ B} [Gen M] [IsGenerating M] {φ ψ : M ⟶ N}
    (h : ∀ t, app φ (Gen.gen t) = app ψ (Gen.gen t)) : φ = ψ :=
  hom₂_ext fun x => by
    refine IsGenerating.induction (motive := fun x => app φ x = app ψ x) ?_
      (fun x y hx hy => ?_) (fun b t => ?_) x
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, hx, hy]
    · rw [app_lact, app_lact, h]

/-- An isomorphism of bimodules described on names. -/
class GenIso {M N : A ⟶ B} [Gen M] [Gen N] (e : M ≅ N) where
  /-- The map of names. -/
  map : Gen.carrier M ≃ Gen.carrier N
  /-- The isomorphism sends named elements to named elements. -/
  app_gen : ∀ x, app e.hom (Gen.gen x) = Gen.gen (map x)

section Pasting

variable {L M N : A ⟶ B} [Gen L] [Gen M] [Gen N]

noncomputable instance (priority := low) genIsoOfPreservesPt [AlgHomRep M] [AlgHomRep N]
    [IsPtGen M] [IsPtGen N] (e : M ≅ N) [PreservesPt e.hom] : GenIso e where
  map := IsPtGen.unique.trans IsPtGen.unique.symm
  app_gen x := by rw [IsPtGen.gen_eq, IsPtGen.gen_eq, PreservesPt.app_pt]

noncomputable instance genIsoRefl : GenIso (Iso.refl M) := ⟨.refl _, fun _ => rfl⟩

noncomputable instance genIsoTrans (e : L ≅ M) (e' : M ≅ N) [GenIso e] [GenIso e'] :
    GenIso (e ≪≫ e') where
  map := (GenIso.map e).trans (GenIso.map e')
  app_gen x := by
    rw [Iso.trans_hom, app_comp, GenIso.app_gen, GenIso.app_gen]
    rfl

noncomputable instance genIsoSymm (e : M ≅ N) [GenIso e] : GenIso e.symm where
  map := (GenIso.map e).symm
  app_gen y := by
    conv_lhs => rw [← (GenIso.map e).apply_symm_apply y, ← GenIso.app_gen]
    exact LinearMap.congr_fun (congrArg app e.hom_inv_id) _

/-- The inverse is described by the inverse map of names. -/
lemma app_inv_gen (e : M ≅ N) [GenIso e] (y : Gen.carrier N) :
    app e.inv (Gen.gen y) = Gen.gen ((GenIso.map e).symm y) :=
  GenIso.app_gen (e := e.symm) y

end Pasting

section Whisker

variable {f f' : A ⟶ B} {g g' : B ⟶ C} [Gen f] [Gen f'] [Gen g] [Gen g']

noncomputable instance genIsoWhiskerLeft (e : g ≅ g') [GenIso e] :
    GenIso (whiskerLeftIso f e) where
  map := Equiv.prodCongr (GenIso.map e) (.refl _)
  app_gen x := (app_whiskerLeft_cmk f g e.hom _ _).trans
    (congrArg (fun y => cmk f g' y _) (GenIso.app_gen x.1))

noncomputable instance genIsoWhiskerRight (e : f ≅ f') [GenIso e] :
    GenIso (whiskerRightIso e g) where
  map := Equiv.prodCongr (.refl _) (GenIso.map e)
  app_gen x := (app_whiskerRight_cmk f g e.hom _ _).trans
    (congrArg (cmk f' g _) (GenIso.app_gen x.2))

noncomputable instance genIsoAssoc (h : C ⟶ D) [Gen h] : GenIso (α_ f g h) where
  map := (Equiv.prodAssoc _ _ _).symm
  app_gen x := app_associator_hom_cmk f g h (Gen.gen x.1) (Gen.gen x.2.1) (Gen.gen x.2.2)

noncomputable instance genIsoLeftUnit : GenIso (λ_ f) where
  map := Equiv.prodPUnit _
  app_gen x := (app_leftUnitor_hom_cmk f (Gen.gen x.1) (1 : A)).trans (ract_one f _)

noncomputable instance genIsoRightUnit : GenIso (ρ_ f) where
  map := Equiv.punitProd _
  app_gen x := (app_rightUnitor_hom_cmk f (1 : B) (Gen.gen x.2)).trans (lact_one f _)

end Whisker

section Structure

noncomputable instance genIsoTensorIso {f f' : A ⟶ B} {g g' : A' ⟶ B'} [Gen f] [Gen f'] [Gen g]
    [Gen g'] (e : f ≅ f') (e' : g ≅ g') [GenIso e] [GenIso e'] : GenIso (tensorIso e e') where
  map := Equiv.prodCongr (GenIso.map e) (GenIso.map e')
  app_gen x := (app_tensorMap_tmk e.hom e'.hom _ _).trans
    (congrArg₂ (fun y y' => tmk f' g' y y') (GenIso.app_gen x.1) (GenIso.app_gen x.2))

noncomputable instance genIsoTensorComp (f : A ⟶ B) (g : A' ⟶ B') (f' : B ⟶ C) (g' : B' ⟶ C')
    [Gen f] [Gen g] [Gen f'] [Gen g'] : GenIso (tensorComp f g f' g') where
  map := Equiv.prodProdProdComm _ _ _ _
  app_gen _ := app_interchange_inv f f' g g' _ _ _ _

noncomputable instance genIsoAssociatorNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') [Gen f]
    [Gen g] [Gen h] : GenIso (associatorNat f g h) where
  map :=
    { toFun := fun x => ((x.2.1.1, x.2.1.2, x.2.2), x.1)
      invFun := fun y => (y.2, (y.1.1, y.1.2.1), y.1.2.2) }
  app_gen x := app_associatorNat f g h _ _ _

noncomputable instance genIsoLeftUnitorNat (f : A ⟶ A') [Gen f] : GenIso (leftUnitorNat f) where
  map :=
    { toFun := fun x => (x.2.2, x.1)
      invFun := fun y => (y.2, PUnit.unit, y.1) }
  app_gen x := (app_leftUnitorNat f 1 (Gen.gen x.2.2)).trans
    (congrArg (fun y => cmk _ f y _) (one_smul k _))

noncomputable instance genIsoRightUnitorNat (f : A ⟶ A') [Gen f] :
    GenIso (rightUnitorNat f) where
  map :=
    { toFun := fun x => ((x.2, PUnit.unit), x.1)
      invFun := fun y => (y.2, y.1.1) }
  app_gen x := app_rightUnitorNat f (Gen.gen x.2)

noncomputable instance genIsoBraidingNat (f : A ⟶ A') (g : B ⟶ B') [Gen f] [Gen g] :
    GenIso (braidingNat f g) where
  map :=
    { toFun := fun x => ((x.2.2, x.2.1), x.1)
      invFun := fun y => (y.2, y.1.2, y.1.1) }
  app_gen x := app_braidingNat f g _ _

end Structure

section Coherence

variable {f g h i : A ⟶ B} [Gen f] [Gen g] [Gen h] [Gen i]

/-- The identification inserted by `⊗≫`, as an isomorphism described on names. -/
noncomputable instance genIsoBicategoricalIsoComp [BicategoricalCoherence g h]
    [GenIso (BicategoricalCoherence.iso (f := g) (g := h))] (e : f ≅ g) (e' : h ≅ i) [GenIso e]
    [GenIso e'] : GenIso (e ≪⊗≫ e') :=
  genIsoTrans e (BicategoricalCoherence.iso ≪≫ e')

noncomputable instance genIsoCoherenceRefl : GenIso (BicategoricalCoherence.refl f).iso :=
  genIsoRefl

variable [BicategoricalCoherence f g] [GenIso (BicategoricalCoherence.iso (f := f) (g := g))]

noncomputable instance genIsoCoherenceWhiskerLeft (e : C ⟶ A) [Gen e] :
    GenIso (BicategoricalCoherence.whiskerLeft e f g).iso :=
  genIsoWhiskerLeft _

noncomputable instance genIsoCoherenceWhiskerRight (e : B ⟶ C) [Gen e] :
    GenIso (BicategoricalCoherence.whiskerRight f g e).iso :=
  genIsoWhiskerRight _

noncomputable instance genIsoCoherenceLeft :
    GenIso (BicategoricalCoherence.left f g).iso :=
  genIsoTrans _ _

noncomputable instance genIsoCoherenceLeft' :
    GenIso (BicategoricalCoherence.left' f g).iso :=
  genIsoTrans _ _

noncomputable instance genIsoCoherenceRight :
    GenIso (BicategoricalCoherence.right f g).iso :=
  genIsoTrans _ _

noncomputable instance genIsoCoherenceRight' :
    GenIso (BicategoricalCoherence.right' f g).iso :=
  genIsoTrans _ _

end Coherence

section Coherence

variable (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (i : A ⟶ D) [Gen f] [Gen g] [Gen h] [Gen i]

noncomputable instance genIsoCoherenceAssoc [BicategoricalCoherence (f ≫ g ≫ h) i]
    [GenIso (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := i))] :
    GenIso (BicategoricalCoherence.assoc f g h i).iso :=
  genIsoTrans _ _

noncomputable instance genIsoCoherenceAssoc' [BicategoricalCoherence i (f ≫ g ≫ h)]
    [GenIso (BicategoricalCoherence.iso (f := i) (g := f ≫ g ≫ h))] :
    GenIso (BicategoricalCoherence.assoc' f g h i).iso :=
  genIsoTrans _ _

end Coherence

end Canon.Alg2
