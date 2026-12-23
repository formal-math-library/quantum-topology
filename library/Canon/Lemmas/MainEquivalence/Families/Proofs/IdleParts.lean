import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChains
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalReading

/-!
# Chains of parts in which no Hecke colour acts

Let no Hecke colour act in a part of an operation of Hecke actions, and let its output be no Hecke
colour.  Then a bundle with a root, with points of the curve at the labels of the output, gives a
chain over the part: the chain without modifications if the output is the module, the points alone
if it is a base colour.  These chains are functorial.

## Main definitions

* `SatakeTheory.MainEquivalence.IdlePart`: such parts with bundles and points.
* `SatakeTheory.MainEquivalence.IdlePart.chains`: their chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke InfinityCat
open SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (Slot slotMap slotLabel)

namespace SatakeTheory.MainEquivalence

section Labels

variable {R S T : HeckeActionOperad.{u + 1}} {Q : HeckeActionOperad.{u + 1}} {f : R ⟶ S}
  {g : Q ⟶ T} {s : Slot S} {t : Slot T}

/-- The operation with an output of a given kind. -/
@[reducible] def slotOperation (f : R ⟶ S) (s : Slot S) : HeckeOperation.{u} :=
  ⟨R, S, f, slotPosition s⟩

theorem slotMap_post (o : slotOperation f s ⟶ slotOperation g t) : slotMap o.post t = some s := by
  have h := HeckeActionOperad.slotMap_of_positionsMap o.post o.map_root
  rwa [slot_slotPosition, slot_slotPosition] at h

/-- The output of a part goes to the module or to an output of its own kind. -/
def goesTo : Slot S → Slot T → Bool
  | .module, _ | .colour _, .colour _ | .scalar _, .scalar _ => true
  | _, _ => false

theorem goesTo_of_slotMap {h : T ⟶ S} (e : slotMap h t = some s) : goesTo s t = true := by
  rcases t with a | i | _
  · change (if (h.act a).isSome then some Slot.module else (h.points.index a).map Slot.colour) =
      some s at e
    split at e
    · obtain rfl := Option.some_injective _ e
      rfl
    · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 e
      rfl
  · obtain ⟨j | j, -, rfl⟩ := Option.map_eq_some_iff.1 e
    · rfl
    · rfl
  · obtain rfl := Option.some_injective _ e
    rfl

theorem goesTo_eq_true (o : slotOperation f s ⟶ slotOperation g t) : goesTo s t = true :=
  goesTo_of_slotMap (slotMap_post o)

/-- The labels of the output of a part, in those of the output of the whole. -/
def outputLabel (o : slotOperation f s ⟶ slotOperation g t) : Fin t.labels → Fin s.labels :=
  slotLabel o.post t s (slotMap_post o)

/-- No Hecke colour acts in a part, nor is one its output, and its output has one cluster. -/
def IsIdlePart (f : R ⟶ S) : Slot S → Prop
  | .colour a => (S.points.colour a).isHecke = false ∧ ∀ i j, (S.points.colour a).cluster i j
  | .scalar _ => True
  | .module => IsIdle ⟨R, S, f⟩

end Labels

section Cross

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {A : RootedGlobalChain.{u, u + 1} L}
  {B C : RootedColourChain.{u, u + 1} k H X}
  (hB : (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = false)

/-- Maps to the chain of some points over a base colour are maps that respect the points. -/
def toBaseColour (hχ : IsDetRatio χ) (f : CrossMap A.chain.operation B.operation)
    (φ : A.chain.algebra ⟶ B.colourChain.chain.algebra)
    (hp : ∀ i, B.colourChain.chain.points (B.colourChain.label i) =
      testHom φ ≫ A.chain.points (f.labelMap i)) : RootedCrossChain χ A B where
  chain :=
    { operation := f
      map := φ
      points_eq := hp
      restriction := fun n => (Bool.false_ne_true (hB.symm.trans n.isHecke)).elim
      naturality := fun {n} => (Bool.false_ne_true (hB.symm.trans n.isHecke)).elim }
  root D := (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim
  span_root D := (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim
  root_square D := (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim
  root_mul {D} := (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim

include hB in
/-- They are determined by the maps of operations and of algebras. -/
theorem toBaseColour_ext {f g : RootedCrossChain χ A B}
    (h : f.chain.operation = g.chain.operation) (h' : f.chain.map = g.chain.map) : f = g := by
  obtain ⟨⟨o, φ, hp, t, ht⟩, r, hr, hs, hm⟩ := f
  obtain ⟨⟨o', φ', hp', t', ht'⟩, r', hr', hs', hm'⟩ := g
  dsimp only at h h'
  subst h h'
  obtain rfl : t = t' := funext fun n => (Bool.false_ne_true (hB.symm.trans n.isHecke)).elim
  obtain rfl : r = r' := funext fun D => (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim
  rfl

include hB in
/-- So are those from the points over another colour. -/
theorem baseColour_ext {f g : C ⟶ B}
    (h : RootedColourChain.Hom.operation f = RootedColourChain.Hom.operation g)
    (h' : ChainPoint.Hom.map (RootedChainPoint.Hom.chain (RootedColourChain.Hom.point f)) =
      ChainPoint.Hom.map (RootedChainPoint.Hom.chain (RootedColourChain.Hom.point g))) : f = g := by
  refine RootedColourChain.Hom.ext' h (RootedChainPoint.Hom.ext' (ChainPoint.Hom.ext' ?_ h'
    fun n => (Bool.false_ne_true (hB.symm.trans n.isHecke)).elim) fun {_ D} _ _ _ =>
      (Bool.false_ne_true (hB.symm.trans D.isHecke)).elim)
  have e := (RootedColourChain.Hom.operation_eq f).trans ((congrArg
    ColourOperation.toFactorisation.map h).trans (RootedColourChain.Hom.operation_eq g).symm)
  exact (cancel_mono (eqToHom B.operation_eq)).1 ((cancel_epi (eqToHom C.operation_eq.symm)).1 e)

end Cross

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

variable (L) in
/-- A part in which no Hecke colour acts, with a bundle with a root and points of the curve at the
labels of its output. -/
structure IdlePart : Type (u + 1) where
  /-- The inputs. -/
  src : HeckeActionOperad.{u + 1}
  /-- The tuple that contains the output. -/
  tgt : HeckeActionOperad.{u + 1}
  /-- The morphism. -/
  hom : src ⟶ tgt
  /-- The output. -/
  slot : Slot tgt
  isIdle : IsIdlePart hom slot
  /-- The bundle with its root. -/
  root : SquareRootPoint L
  /-- The points. -/
  points : Fin slot.labels → (testScheme root.point.algebra ⟶ X)

namespace IdlePart

/-- The operation of a part. -/
@[reducible] def operation (A : IdlePart L) : HeckeOperation.{u} :=
  slotOperation A.hom A.slot

/-- A map to a part of the part and a map of bundles with roots, with points that correspond. -/
@[ext]
structure Hom (A B : IdlePart L) : Type u where
  /-- The map of operations. -/
  operation : A.operation ⟶ B.operation
  /-- The map of bundles with roots. -/
  root : A.root ⟶ B.root
  points_eq (i) : B.points i = testHom root.point.map ≫ A.points (outputLabel operation i)

instance category : Category.{u} (IdlePart L) where
  Hom := Hom
  id A := ⟨𝟙 _, 𝟙 _, fun i => by
    have h := HeckeActionOperad.slotLabel_id A.slot (slotMap_post (𝟙 A.operation)) i
    exact ((congrArg₂ (· ≫ ·) (PuncturedDiscData.testHom_id A.root.point.algebra)
      (congrArg A.points h)).trans (Category.id_comp _)).symm⟩
  comp {A B C} f g := ⟨f.operation ≫ g.operation, f.root ≫ g.root, fun i => by
    have h := HeckeActionOperad.slotLabel_comp g.operation.post f.operation.post
      (slotMap_post g.operation) (slotMap_post f.operation)
        (slotMap_post (f.operation ≫ g.operation)) i
    rw [g.points_eq, f.points_eq, ← Category.assoc]
    exact congrArg₂ (· ≫ ·) (PuncturedDiscData.testHom_comp _ _).symm (congrArg A.points h.symm)⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)


variable [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

section Colours

variable {σ τ : ColourOperation.{u + 1}} {R S : CommAlgCat.{u} k}

/-- The trivial chain of a tuple over an operation with a colour as output. -/
@[reducible] def colourPart (τ : ColourOperation.{u + 1}) {R : CommAlgCat.{u} k}
    (x : OperationTuple X (ColourOperation.toFactorisation.obj τ, R)) :
    RootedColourChain.{u, u + 1} k H X :=
  ⟨τ, (trivialChains X hH).obj ⟨(ColourOperation.toFactorisation.obj τ, R), ⟨x⟩⟩, rfl⟩

/-- It is functorial. -/
def colourPartMap {x : OperationTuple X (ColourOperation.toFactorisation.obj σ, R)}
    {y : OperationTuple X (ColourOperation.toFactorisation.obj τ, S)} (o : σ ⟶ τ) (φ : R ⟶ S)
    (h : OperationTuple.map X (ColourOperation.toFactorisation.map o, φ) x = y) :
    colourPart hH σ x ⟶ colourPart hH τ y where
  operation := o
  point := (trivialChains X hH).map ⟨(ColourOperation.toFactorisation.map o, φ),
    congrArg ULift.up h⟩
  operation_eq := (Category.id_comp _).trans (Category.comp_id _)

end Colours

/-- The chain of a part. -/
def chain : IdlePart L → HeckeChain χ hχ
  | ⟨S, T, f, .colour a, h, P, x⟩ => .right (.inl (colourPart hH ⟨S, T, f, a⟩ (R := P.point.algebra)
      ⟨x, fun i j hij => (hij (h.2 i j)).elim⟩))
  | ⟨S, T, f, .scalar i, _, P, _⟩ => .right (.inr (⟨S, T, f, i⟩, P.point.algebra))
  | ⟨S, T, f, .module, h, P, x⟩ => .left (IdleTuple.chain ⟨⟨S, T, f⟩, h, P, x⟩)

theorem toBase_chain (A : IdlePart L) : (HeckeChain.toBase χ hχ).obj (A.chain hH χ hχ) =
    (A.operation, A.root.point.algebra) := by
  obtain ⟨S, T, f, s, h, P, x⟩ := A
  rcases s with a | i | _
  · rfl
  · rfl
  · rfl

/-- The map of chains of a map of parts. -/
def mapChain : ∀ {A B : IdlePart L} (_ : A ⟶ B), A.chain hH χ hχ ⟶ B.chain hH χ hχ
  | ⟨S, T, f, .module, h, P, x⟩, ⟨S', T', f', .module, h', P', x'⟩, g =>
    (IdleTuple.chains L).map (X := ⟨⟨S, T, f⟩, h, P, x⟩) (Y := ⟨⟨S', T', f'⟩, h', P', x'⟩)
      ⟨Hom.operation g, Hom.root g, Hom.points_eq g⟩
  | ⟨_, _, _, .module, _, _, _⟩, ⟨_, _, _, .colour _, h', _, _⟩, g =>
    toBaseColour h'.1 hχ (Hom.operation g) (Hom.root g).point.map (Hom.points_eq g)
  | ⟨_, _, _, .module, _, _, _⟩, ⟨_, _, _, .scalar _, _, _, _⟩, g =>
    (Hom.operation g, (Hom.root g).point.map)
  | ⟨S, T, f, .colour a, _, _, _⟩, ⟨S', T', f', .colour b, _, _, _⟩, g =>
    (Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k)).map
      (colourPartMap hH (σ := ⟨S, T, f, a⟩) (τ := ⟨S', T', f', b⟩) (Hom.operation g)
        (Hom.root g).point.map (Subtype.ext (funext fun i => (Hom.points_eq g i).symm)))
  | ⟨_, _, _, .scalar _, _, _, _⟩, ⟨_, _, _, .scalar _, _, _, _⟩, g =>
    (Sum.inr_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k)).map
      (Hom.operation g, (Hom.root g).point.map)
  | ⟨_, _, _, .colour _, _, _, _⟩, ⟨_, _, _, .module, _, _, _⟩, g
  | ⟨_, _, _, .colour _, _, _, _⟩, ⟨_, _, _, .scalar _, _, _, _⟩, g
  | ⟨_, _, _, .scalar _, _, _, _⟩, ⟨_, _, _, .module, _, _, _⟩, g
  | ⟨_, _, _, .scalar _, _, _, _⟩, ⟨_, _, _, .colour _, _, _, _⟩, g =>
    (Bool.false_ne_true (goesTo_eq_true (Hom.operation g))).elim

/-- It lies over the maps of operations and of algebras. -/
theorem isHomLift_mapChain {A B : IdlePart L} (g : A ⟶ B) : (HeckeChain.toBase χ hχ).IsHomLift
    (Prod.mkHom (Hom.operation g) (Hom.root g).point.map) (mapChain hH χ hχ g) := by
  have key {e} (he : (HeckeChain.toBase χ hχ).map (mapChain hH χ hχ g) = e) :
      (HeckeChain.toBase χ hχ).IsHomLift e (mapChain hH χ hχ g) :=
    he ▸ IsHomLift.map (HeckeChain.toBase χ hχ) _
  have ho := goesTo_eq_true (Hom.operation g)
  obtain ⟨S, T, f, s, h, P, x⟩ := A
  obtain ⟨S', T', f', s', h', P', x'⟩ := B
  rcases s with a | i | _ <;> rcases s' with b | j | _
  · exact key rfl
  · exact (Bool.false_ne_true ho).elim
  · exact (Bool.false_ne_true ho).elim
  · exact (Bool.false_ne_true ho).elim
  · exact key rfl
  · exact (Bool.false_ne_true ho).elim
  · exact key rfl
  · exact key rfl
  · refine key ?_
    have e := CategoryTheory.Functor.congr_hom (IdleTuple.chains_comp_base (L := L))
      (X := ⟨⟨S, T, f⟩, h, P, x⟩) (Y := ⟨⟨S', T', f'⟩, h', P', x'⟩)
        ⟨Hom.operation g, Hom.root g, Hom.points_eq g⟩
    exact congrArg (fun g => Prod.mkHom (ModuleOperation.toOperation.map g.1) g.2)
      (e.trans ((Category.id_comp _).trans (Category.comp_id _)))

/-- Maps to the points over a colour or a scalar are determined by their base. -/
theorem hom_ext {A B : IdlePart L} (hB : goesTo B.slot (.module : Slot B.tgt) = false)
    {φ ψ : A.chain hH χ hχ ⟶ B.chain hH χ hχ}
    (h : (HeckeChain.toBase χ hχ).map φ = (HeckeChain.toBase χ hχ).map ψ) : φ = ψ := by
  obtain ⟨S, T, f, s, h₁, P, x⟩ := A
  obtain ⟨S', T', f', s', h', P', x'⟩ := B
  rcases s' with b | j | _
  · rcases s with a | i | _
    · exact ULift.ext _ _ (baseColour_ext h'.1 (congrArg Prod.fst h) (congrArg Prod.snd h))
    · exact PEmpty.elim φ
    · exact toBaseColour_ext h'.1 (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rcases s with a | i | _
    · exact PEmpty.elim φ
    · exact ULift.ext _ _ h
    · exact h
  · exact (Bool.false_ne_true hB.symm).elim

theorem mapChain_eq {A B : IdlePart L} {g : A ⟶ B} {φ : A.chain hH χ hχ ⟶ B.chain hH χ hχ}
    (hB : goesTo B.slot (.module : Slot B.tgt) = false)
    (h : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (Hom.operation g) (Hom.root g).point.map)
      φ) : mapChain hH χ hχ g = φ := by
  have := isHomLift_mapChain hH χ hχ g
  exact hom_ext hH χ hχ hB ((IsHomLift.fac' _ (Prod.mkHom (Hom.operation g)
    (Hom.root g).point.map) _).trans (IsHomLift.fac' _ _ φ).symm)

/-- The chains of parts. -/
def chains : IdlePart L ⥤ HeckeChain χ hχ where
  obj A := A.chain hH χ hχ
  map g := mapChain hH χ hχ g
  map_id A := by
    by_cases hA : goesTo A.slot (.module : Slot A.tgt) = false
    · exact mapChain_eq hH χ hχ hA (IsHomLift.id (toBase_chain hH χ hχ A))
    · obtain ⟨S, T, f, s, h, P, x⟩ := A
      obtain _ | _ | _ := s
      · exact (hA rfl).elim
      · exact (hA rfl).elim
      · exact (IdleTuple.chains L).map_id ⟨⟨S, T, f⟩, h, P, x⟩
  map_comp {A B C} f g := by
    by_cases hC : goesTo C.slot (.module : Slot C.tgt) = false
    · have := isHomLift_mapChain hH χ hχ f
      have := isHomLift_mapChain hH χ hχ g
      exact mapChain_eq hH χ hχ hC (inferInstanceAs ((HeckeChain.toBase χ hχ).IsHomLift
        (Prod.mkHom (Hom.operation f) (Hom.root f).point.map ≫
          Prod.mkHom (Hom.operation g) (Hom.root g).point.map) _))
    · have hg := goesTo_eq_true (Hom.operation g)
      have hf := goesTo_eq_true (Hom.operation f)
      obtain ⟨S, T, p, s, h, P, x⟩ := A
      obtain ⟨S', T', p', s', h', P', x'⟩ := B
      obtain ⟨S₁, T₁, p₁, s₁, h₁, P₁, x₁⟩ := C
      obtain _ | _ | _ := s₁
      · exact (hC rfl).elim
      · exact (hC rfl).elim
      obtain _ | _ | _ := s'
      · exact (Bool.false_ne_true hg).elim
      · exact (Bool.false_ne_true hg).elim
      obtain _ | _ | _ := s
      · exact (Bool.false_ne_true hf).elim
      · exact (Bool.false_ne_true hf).elim
      exact (IdleTuple.chains L).map_comp (X := ⟨⟨S, T, p⟩, h, P, x⟩)
        (Y := ⟨⟨S', T', p'⟩, h', P', x'⟩) (Z := ⟨⟨S₁, T₁, p₁⟩, h₁, P₁, x₁⟩)
        ⟨Hom.operation f, Hom.root f, Hom.points_eq f⟩
        ⟨Hom.operation g, Hom.root g, Hom.points_eq g⟩

/-- They lie over the operations and the algebras. -/
theorem isHomLift_chains_map {A B : IdlePart L} (g : A ⟶ B) :
    (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (Hom.operation g) (Hom.root g).point.map)
      ((chains hH χ hχ).map g) :=
  isHomLift_mapChain hH χ hχ g

end IdlePart

end SatakeTheory.MainEquivalence
