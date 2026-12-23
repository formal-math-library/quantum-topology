import Canon.LanglandsSatake.ConvolutionPairing
import Mathlib.Tactic.Clean

/-!
# The clauses of a convolution pairing

The clauses of a universal and of a natural pairing at two objects, restated so that they are
used without unfolding the definitions.

## Main results

* `LanglandsSatake.isUniversalPairing_iff`
* `LanglandsSatake.isNaturalPairing_iff`
* `LanglandsSatake.IsUniversalPairing.exists_bijOn`
* `LanglandsSatake.IsNaturalPairing.exists_eq`

The definitions carry their own proofs that the products of graph ambients exist.  To compare the
classes over these proofs with the classes over the instances, both are read as values of one
function of the proof (`iff_ofProof`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- A value over one proof, read over another. -/
def ofProof {ι : Prop} {S : ι → Type u} {i j : ι} (s : S i) : S j :=
  s

/-- A statement about proofs does not depend on which proofs they are. -/
theorem iff_ofProof {ι : Prop} {S T : ι → Type u} (p : ∀ i, S i → T i → Prop) {i j : ι} {s : S j}
    {t : T j} : p i (ofProof s) (ofProof t) ↔ p j s t :=
  Iff.rfl

/-- Clauses from some gap between the levels on, compared one by one. -/
theorem exists_gap_congr {p q : ℕ → ℕ → ℕ → Prop} (h : ∀ a b c, p a b c ↔ q a b c) :
    (∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → p a b c) ↔
      ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → q a b c := by
  simp only [h]

/-- The classes along a multiplication `μ` from the pullback of the lift of `E` to `N`. -/
def PairingClass {a c : ℕ} {Z : Over (Spec (.of k))} (μ : Z ⟶ graphAmbient ρ a c)
    (E : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Z)) : Type u :=
  ∀ n : ℕ, Abelian.Ext ((modulePullback μ).obj ((graphLift ρ a c).obj E)) N n

/-- The clause of a universal pairing for one multiplication `μ`. -/
def UniversalClause (b : ℕ) {a c : ℕ} {Z : Over (Spec (.of k))} (μ : Z ⟶ graphAmbient ρ a c)
    {E : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (Y : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (ψ : PairingClass μ E N) : Prop :=
  Set.BijOn (fun f : Y ⟶ E => gradedPre ((modulePullback μ).map ((graphLift ρ a c).map f)) ψ)
    Set.univ (codimensionClasses μ (jetsDimension k H (2 * b)) ((graphLift ρ a c).obj Y) N : Set _)

/-- The clause of a natural pairing for one multiplication `μ` and one exterior product `F`. -/
def NaturalClause {a c : ℕ} {V W Z : Over (Spec (.of k))} (μ : Z ⟶ graphAmbient ρ a c)
    (F : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Z))
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf V)} (f : M ⟶ M')
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf W)} (g : N ⟶ N')
    {E E' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))} (h : E ⟶ E')
    (ψ : PairingClass μ E ((F.obj M).obj N)) (ψ' : PairingClass μ E' ((F.obj M').obj N')) : Prop :=
  gradedPre ((modulePullback μ).map ((graphLift ρ a c).map h)) ψ' =
    gradedPost ψ ((F.map f).app _ ≫ (F.obj _).map g)

/-- The clauses of a universal pairing do not depend on the proofs that the products exist.  The
`id` leaves the proofs `i` to unification. -/
theorem universalClause_iff
    {i : ∀ a b c, id (HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b))} :
    (∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b c, b ≥ a + n₀ →
      c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
      UniversalClause b (Z := @prod _ _ _ _ (i a b c)) (graphComp ρ a b c)
        (N := liftPair ρ P A B a b c) Y
        (ofProof (ι := HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
          (S := fun i => PairingClass (Z := @prod _ _ _ _ i) (graphComp ρ a b c)
            (StableSystem.obj (A ⊗ B).obj c) (liftPair ρ P A B a b c)) (ψ A B a b c))) ↔
     ∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b c, b ≥ a + n₀ →
      c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
      UniversalClause b (graphComp ρ a b c) Y (ψ A B a b c) :=
  forall₂_congr fun A B => exists_gap_congr fun a b c => forall₃_congr fun Y _ _ =>
    iff_ofProof (fun (i : HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) s _ =>
      UniversalClause b (Z := @prod _ _ _ _ i) (graphComp ρ a b c) (N := liftPair ρ P A B a b c)
        Y s) (T := fun _ => PUnit) (t := ⟨⟩)

/-- A universal pairing, written out. -/
theorem isUniversalPairing_iff :
    IsUniversalPairing ρ P ψ ↔ ∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b c, b ≥ a + n₀ →
      c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y → VanishesOffLevel ρ P (c - a) c Y →
      Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
            (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _) :=
  universalClause_iff

/-- The clauses of a natural pairing do not depend on the proofs that the products exist. -/
theorem naturalClause_iff
    {i : ∀ a b c, id (HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b))} :
    (∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
      (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
      (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
      (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
      StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
      StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      NaturalClause (Z := @prod _ _ _ _ (i a b c)) (graphComp ρ a b c)
        (LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
        ((graphLift ρ b c).map (fs.1 c)) ((graphLift ρ a b).map (gs.1 b)) (hs.1 c)
        (ofProof (ι := HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
          (S := fun i => PairingClass (Z := @prod _ _ _ _ i) (graphComp ρ a b c)
            (StableSystem.obj (A ⊗ B).obj c) (liftPair ρ P A B a b c)) (ψ A B a b c))
        (ofProof (ι := HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
          (S := fun i => PairingClass (Z := @prod _ _ _ _ i) (graphComp ρ a b c)
            (StableSystem.obj (A' ⊗ B').obj c) (liftPair ρ P A' B' a b c)) (ψ A' B' a b c))) ↔
    ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
      (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
      (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
      (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
      StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
      StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      NaturalClause (graphComp ρ a b c) (LanglandsSatake.externalProduct (graphAmbient ρ b c)
          (graphAmbient ρ a b))
        ((graphLift ρ b c).map (fs.1 c)) ((graphLift ρ a b).map (gs.1 b)) (hs.1 c)
        (ψ A B a b c) (ψ A' B' a b c) :=
  forall₄_congr fun _ _ _ _ => forall₅_congr fun _ _ fs gs hs => forall₃_congr fun _ _ _ =>
    exists_gap_congr fun a b c =>
      iff_ofProof fun (i : HasBinaryProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) s t =>
        NaturalClause (Z := @prod _ _ _ _ i) (graphComp ρ a b c)
          (LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b))
          ((graphLift ρ b c).map (fs.1 c)) ((graphLift ρ a b).map (gs.1 b)) (hs.1 c) s t

/-- A natural pairing, written out. -/
theorem isNaturalPairing_iff :
    IsNaturalPairing ρ P ψ ↔ ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
      (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
      (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
      (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
      StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
      StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (hs.1 c)))
          (ψ A' B' a b c) =
        gradedPost (ψ A B a b c)
          (((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
              ((graphLift ρ b c).map (fs.1 c))).app _ ≫
            ((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              ((graphLift ρ a b).map (gs.1 b))) :=
  zeta% clean% naturalClause_iff

/-- The bijections of a universal pairing. -/
theorem IsUniversalPairing.exists_bijOn (h : IsUniversalPairing ρ P ψ) (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ → ∀ Y, ρ.IsSatakeModule P c Y →
      VanishesOffLevel ρ P (c - a) c Y →
      Set.BijOn
        (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
          gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f))
            (ψ A B a b c))
        Set.univ
        (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c) : Set _) :=
  isUniversalPairing_iff.mp h A B

/-- The squares of a natural pairing. -/
theorem IsNaturalPairing.exists_eq (h : IsNaturalPairing ρ P ψ) {A A' B B' : ρ.SatakeCategory P}
    {f : A ⟶ A'} {g : B ⟶ B'} {fs : StableSystem.compatibleFamilies k A.obj A'.obj}
    {gs : StableSystem.compatibleFamilies k B.obj B'.obj}
    {hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj}
    (hf : StableSystem.Hom.mk fs = f.hom) (hg : StableSystem.Hom.mk gs = g.hom)
    (hh : StableSystem.Hom.mk hs = (f ⊗ₘ g).hom) : ∃ n₀, ∀ a b c, b ≥ a + n₀ → c ≥ b + n₀ →
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map (hs.1 c)))
          (ψ A' B' a b c) =
        gradedPost (ψ A B a b c)
          (((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).map
              ((graphLift ρ b c).map (fs.1 c))).app _ ≫
            ((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj _).map
              ((graphLift ρ a b).map (gs.1 b))) :=
  isNaturalPairing_iff.mp h A A' B B' f g fs gs hs hf hg hh

end SatakePackage.LanglandsSatake

end
