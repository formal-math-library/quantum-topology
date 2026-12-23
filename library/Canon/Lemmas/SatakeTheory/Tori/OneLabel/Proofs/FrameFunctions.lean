import Canon.Lemmas.LanglandsTheory.CartanPosition.Functions
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsTheory.Tori.TorusValue
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedTorsor
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FramedDiscs

/-!
# Functions on families of sections of the first bundle

For a torus the sections of the first bundle of a chain on a disc differ by families of units of the
functions on the disc.  These contract to the units of the algebra.  So functions on families of
sections are constant if they are so on sections with units.

## Main definitions and results

* `SatakeTheory.Tori.moveFrame`, `SatakeTheory.Tori.bijective_moveFrame`: the action of the group.
* `SatakeTheory.Tori.exists_discValues`: the values of functions on discs at their points.
* `SatakeTheory.Tori.hasConstantFunctions_families`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory
open LanglandsStatement.FactorisationOperation (identity colour labelMap Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (chainsOver wholeDisc wholeDiscHom wholeDisc_punctured card_points)
open scoped MonObj

namespace SatakeTheory.Tori

section Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {R R' : CommAlgCat.{u} k}

/-- Units at a basis of the characters, as a homomorphism. -/
def basisUnits (Λ : Type u) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : Type u)
    [CommGroup G] : (Fin (Module.finrank ℤ Λ) → G) ≃ (Multiplicative Λ →* G) :=
  ((Module.finBasis ℤ Λ).constr ℤ (M' := Additive G)).toEquiv.trans
    ((addMonoidHomLequivInt ℤ).symm.toEquiv.trans AddMonoidHom.toMultiplicativeLeft)

theorem basisUnits_comp {G G' : Type u} [CommGroup G] [CommGroup G'] (φ : G →* G')
    (u : Fin (Module.finrank ℤ Λ) → G) :
    φ.comp (basisUnits Λ G u) = basisUnits Λ G' fun i => φ (u i) := by
  have h : φ.toAdditive.toIntLinearMap ∘ₗ (Module.finBasis ℤ Λ).constr ℤ (M' := Additive G) u =
      (Module.finBasis ℤ Λ).constr ℤ (M' := Additive G') fun i => φ (u i) :=
    (Module.finBasis ℤ Λ).ext fun i =>
      (congrArg φ.toAdditive ((Module.finBasis ℤ Λ).constr_basis ℤ (M' := Additive G) u i)).trans
        ((Module.finBasis ℤ Λ).constr_basis ℤ (M' := Additive G') (fun i => φ (u i)) i).symm
  exact MonoidHom.ext fun x => LinearMap.congr_fun h x

/-- The point of a torus with given values at a basis of the characters. -/
def basisPoint (R : CommAlgCat.{u} k) (u : Fin (Module.finrank ℤ Λ) → (R : Type u)ˣ) :
    testScheme R ⟶ hopfGroup k H :=
  torusValue P R (basisUnits Λ _ u)

theorem bijective_basisPoint (hT : Function.Injective P.torus) :
    Function.Bijective (basisPoint P R) :=
  (torusValue_bijective P hT).comp (basisUnits Λ _).bijective

theorem testHom_basisPoint (φ : R ⟶ R') (u : Fin (Module.finrank ℤ Λ) → (R : Type u)ˣ) :
    testHom φ ≫ basisPoint P R u =
      basisPoint P R' fun i => Units.map φ.hom.toRingHom.toMonoidHom (u i) :=
  (testHom_torusValue P φ _).trans (congrArg (torusValue P R') (basisUnits_comp _ u))

end Points

section Act

/-- Points of a group that move a section of a torsor to the same one are equal. -/
theorem act_injective {k : Type u} [CommRing k] {G Y : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (Q : SchemeTorsor G Y) {s : Y ⟶ Q.tot} {g g' : Y ⟶ G}
    (h : lift s g ≫ Q.act = lift s g' ≫ Q.act) : g = g' := by
  have h' : lift s g = lift s g' :=
    Q.isPullback.hom_ext h ((lift_fst s g).trans (lift_fst s g').symm)
  exact (lift_snd s g).symm.trans ((congrArg (· ≫ snd _ _) h').trans (lift_snd s g'))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- The sections of the first bundle move under points of the group on the disc. -/
def moveFrame (s : StartFrame A)
    (g : testScheme (functionsFunctor.obj (A.discOn Set.univ)) ⟶ hopfGroup k H) :
    StartFrame A where
  isConnected := s.isConnected
  hom := lift s.hom g ≫
    (A.torsor ((ChainPoint.startNode s.isConnected.isHecke).around Set.univ)).act
  hom_proj := by
    rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc]
    exact s.hom_proj

/-- They do so simply transitively. -/
theorem bijective_moveFrame (s : StartFrame A) : Function.Bijective (moveFrame s) := by
  refine ⟨fun g g' h => act_injective
    (A.torsor ((ChainPoint.startNode s.isConnected.isHecke).around Set.univ)) (s := s.hom)
      (StartFrame.ext_iff.1 h), fun t => ?_⟩
  obtain ⟨g, hg⟩ := exists_act_eq
    (A.torsor ((ChainPoint.startNode s.isConnected.isHecke).around Set.univ)) s.hom_proj t.hom_proj
  exact ⟨g, StartFrame.ext hg⟩

/-- Maps of chains commute with it. -/
theorem push_moveFrame (s : StartFrame A)
    (g : testScheme (functionsFunctor.obj (A.discOn Set.univ)) ⟶ hopfGroup k H)
    (f : ChainPoint.Hom A B) (hf : KeepsStart f.operation) :
    (moveFrame s g).push f hf = moveFrame (s.push f hf)
      (functionsTestHom X (ChainPoint.pushDiscHom f (Set.subset_univ _)) ≫ g) := by
  refine (StartFrame.eq_push ?_).symm
  refine (lift_act_mapOver (ChainPoint.pushTorsor f
    (hf.start_le_lift s.isConnected.isHecke)) (s.push f hf).hom _).symm.trans ?_
  rw [s.push_hom, ← comp_lift_assoc]
  rfl

end Act

section Functions

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}}

variable (k H X ρ) in
/-- The discs of chains over an operation. -/
def wholeDiscs : (chainsOver k H X ρ).obj ⥤ PuncturedDiscData X where
  obj b := wholeDisc b.1
  map m := wholeDiscHom m.1
  map_id _ := PuncturedDiscData.Hom.ext rfl
  map_comp _ _ := PuncturedDiscData.Hom.ext rfl

/-- The constant functions on a disc. -/
def constants (D : PuncturedDiscData X) : D.algebra →ₐ[k] (functionsFunctor.obj D : Type u) where
  toRingHom := D.baseHom
  commutes' c := (algebraMap_functions D c).symm

/-- A map of algebras as a morphism. -/
def algebraHom {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : A →ₐ[k] B) : A ⟶ B :=
  CommAlgCat.ofHom f

variable (k H X ρ) in
/-- The constant functions on the discs. -/
def discConstants : (chainsOver k H X ρ).p ⟶ wholeDiscs k H X ρ ⋙ functionsFunctor where
  app b := algebraHom (constants (wholeDisc b.1))
  naturality b b' m := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    refine Eq.trans ?_ (PuncturedDiscData.functionsFunctor_baseHom (wholeDiscHom m.1) x).symm
    rfl)

variable [IsAlgClosed k]

/-- A retraction to the constants that kills the ideal of the graph commutes with maps of discs. -/
theorem map_retraction {D D' : PuncturedDiscData X} (f : D ⟶ D') (hD : D.points.card = 1)
    (hD' : D'.points.card = 1) {π : (functionsFunctor.obj D : Type u) →ₐ[D.algebra] D.algebra}
    (hπ : ∀ s, π s = 0 ↔ s ∈ graphsFunctionsIdeal D)
    {π' : (functionsFunctor.obj D' : Type u) →ₐ[D'.algebra] D'.algebra}
    (hπ' : ∀ s, π' s = 0 ↔ s ∈ graphsFunctionsIdeal D') (x : (functionsFunctor.obj D : Type u)) :
    π' ((functionsFunctor.map f).hom x) = f.map.hom (π x) := by
  have h : x - D.baseHom (π x) ∈ graphsFunctionsIdeal D := (hπ _).1 (by
    rw [map_sub]
    exact sub_eq_zero.2 (π.commutes (π x)).symm)
  have h' := (hπ' ((functionsFunctor.map f).hom (x - D.baseHom (π x)))).2
    (map_graphsFunctionsIdeal f hD hD' ▸ Ideal.mem_map_of_mem
      (functionsFunctor.map f).hom.toRingHom h)
  rw [map_sub, PuncturedDiscData.functionsFunctor_baseHom, map_sub, sub_eq_zero] at h'
  exact h'.trans (π'.commutes _)

variable [Subsingleton (Label ρ)]

variable (k H X ρ) in
/-- **The values of functions on the discs at their points.** -/
theorem exists_discValues : ∃ r : wholeDiscs k H X ρ ⋙ functionsFunctor ⟶ (chainsOver k H X ρ).p,
    (∀ b x, (r.app b).hom (((discConstants k H X ρ).app b).hom x) = x) ∧
      ∀ b x, IsUnit ((r.app b).hom x) → IsUnit x := by
  choose π hπ hu using fun b : (chainsOver k H X ρ).obj =>
    exists_retraction_disc (wholeDisc_punctured b.1) (card_points b)
  let r (b : (chainsOver k H X ρ).obj) :
      (functionsFunctor.obj (wholeDisc b.1) : Type u) →ₐ[k] b.1.algebra :=
    { (π b).toRingHom with
      commutes' := fun c => (congrArg (π b) (algebraMap_functions (wholeDisc b.1) c)).trans
        ((π b).commutes _) }
  exact ⟨{
    app b := algebraHom (r b)
    naturality b b' m := CommAlgCat.hom_ext (AlgHom.ext fun x =>
      map_retraction (wholeDiscHom m.1) (card_points b) (card_points b') (hπ b) (hπ b') x) },
    fun b x => (π b).commutes x, hu⟩

end Functions

section Families

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ρ : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)]
  {Q : ObjectProperty (chainsOver k H X ρ).obj} {hQ : ∀ {a b}, (a ⟶ b) → Q a → Q b}

variable (Q hQ) in
/-- The sections of the first bundle of the chains with a property. -/
def framesOn : (ClassicalPrestack.restrictPoints (chainsOver k H X ρ) Q hQ).obj ⥤ Type u :=
  Q.ι ⋙ discFrames k H X ρ

/-- **Functions on families of sections are constant** for a torus, if they are so on sections with
units of the algebras. -/
theorem hasConstantFunctions_families (hT : Function.Injective P.torus) {m : ℕ}
    (h : HasConstantFunctions (ClassicalPrestack.deRham (ClassicalPrestack.elementsPrestack _
      (withUnits (framesOn Q hQ) (Fin m × Fin (Module.finrank ℤ Λ)))))) :
    HasConstantFunctions (ClassicalPrestack.deRham (ClassicalPrestack.elementsPrestack _
      (families (framesOn Q hQ) (Fin (m + 1))))) := by
  obtain ⟨r, hr, hu⟩ := exists_discValues k H X ρ
  refine HasConstantFunctions.families
    (F := framesOn Q hQ) (Γ := Q.ι ⋙ wholeDiscs k H X ρ ⋙ functionsFunctor)
    (a := Functor.whiskerLeft Q.ι (discConstants k H X ρ)) (r := Functor.whiskerLeft Q.ι r)
    (act := fun z s u => moveFrame s (basisPoint P _ u)) ?_ ?_ ?_ ?_ h
  · exact fun z s => (bijective_moveFrame s).comp (bijective_basisPoint P hT)
  · intro z z' f s u
    refine (push_moveFrame s _ f.hom.1 (keepsStart_hom f.hom s)).trans ?_
    exact congrArg (moveFrame _) (testHom_basisPoint P _ u)
  · exact fun z => hr z.obj
  · exact fun z => hu z.obj

end Families

end SatakeTheory.Tori
