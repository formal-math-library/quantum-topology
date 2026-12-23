import Canon.Other.Proofs.Braid.LawrenceKrammer
import Canon.Other.Proofs.Lemmas.Braid.LawrenceKrammer.Lift
import Canon.Other.Proofs.Manifold.SingularHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The Lawrence–Krammer representation on the homology of the covering

A mapping class of the punctured disc acts on the second homology of the covering of the space of
pairs through the lift fixing the base point; this action commutes with that of the covering
transformations, which make the homology a module over `ℤ[q^{±1}, t^{±1}]`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon.LawrenceKrammer

open PuncturedDisc

variable {n : ℕ} [NeZero n]

/-- A map of the covering is a based lift of a homeomorphism of the punctured disc when it lies
over the induced map of pairs and fixes the base point `c̃₀`.

-/
def IsBasedLift (h : homeoGroup n) (g : C(Cover n, Cover n)) : Prop :=
  (∀ z, Cover.proj (g z) = PairSpace.map h (Cover.proj z)) ∧ g (Cover.base n) = Cover.base n

theorem existsUnique_isBasedLift (h : homeoGroup n) : ∃! g, IsBasedLift h g := by
  obtain ⟨g, hg, hg0, -⟩ := exists_lift h
  exact ⟨g, ⟨hg, hg0⟩, fun g' hg' =>
    Cover.eq_of_proj_eq (fun z => (hg'.1 z).trans (hg z).symm) (hg'.2.trans hg0.symm)⟩

/-- The lift of a homeomorphism to the covering that fixes the base point, which exists and is
unique.

-/
def basedLift (h : homeoGroup n) : C(Cover n, Cover n) :=
  (existsUnique_isBasedLift h).exists.choose

theorem isBasedLift_basedLift (h : homeoGroup n) : IsBasedLift h (basedLift h) :=
  (existsUnique_isBasedLift h).exists.choose_spec

theorem basedLift_eq {h : homeoGroup n} {g : C(Cover n, Cover n)}
    (hg : IsBasedLift h g) : basedLift h = g :=
  (existsUnique_isBasedLift h).unique (isBasedLift_basedLift h) hg

theorem basedLift_one : basedLift (1 : homeoGroup n) = ContinuousMap.id (Cover n) :=
  basedLift_eq ⟨fun _ => (PairSpace.map_one _).symm, rfl⟩

theorem basedLift_mul (g h : homeoGroup n) :
    basedLift (g * h) = (basedLift g).comp (basedLift h) :=
  basedLift_eq ⟨fun z => by
      rw [ContinuousMap.comp_apply, (isBasedLift_basedLift g).1, (isBasedLift_basedLift h).1,
        PairSpace.map_mul],
    by rw [ContinuousMap.comp_apply, (isBasedLift_basedLift h).2, (isBasedLift_basedLift g).2]⟩

theorem basedLift_deck (h : homeoGroup n) (d : ℤ × ℤ) :
    (basedLift h).comp (Cover.deck d) = (Cover.deck d).comp (basedLift h) := by
  obtain ⟨g, hg, hg0, hd⟩ := exists_lift h
  rw [basedLift_eq (g := g) ⟨hg, hg0⟩]
  exact ContinuousMap.ext (hd d)

/-- The second integral singular homology group `H₂(C̃)` of the covering of the space of pairs,
as an abelian group.


-/
def CoverHomology (n : ℕ) [NeZero n] : Type := singularHomology 2 (Cover n)
deriving AddCommGroup

/-- The endomorphism of the homology induced by a self-map of the covering. -/
def inducedEnd (f : C(Cover n, Cover n)) : AddMonoid.End (CoverHomology n) :=
  singularHomologyMap 2 f

theorem inducedEnd_comp (f g : C(Cover n, Cover n)) :
    inducedEnd (f.comp g) = inducedEnd f * inducedEnd g :=
  AddMonoidHom.ext fun a => singularHomologyMap_comp f g a

theorem inducedEnd_id : inducedEnd (ContinuousMap.id (Cover n)) = 1 :=
  AddMonoidHom.ext fun a => singularHomologyMap_id a

theorem inducedEnd_eq_of_homotopic {f g : C(Cover n, Cover n)} (h : f.Homotopic g) :
    inducedEnd f = inducedEnd g := by
  obtain ⟨H⟩ := h
  have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℤ ℤ) 2
  exact congrArg (fun k => k.hom.toAddMonoidHom) e

/-- The action of the covering transformations on the homology. -/
def deckAction (n : ℕ) [NeZero n] : Multiplicative (ℤ × ℤ) →* AddMonoid.End (CoverHomology n) where
  toFun d := inducedEnd (Cover.deck d.toAdd)
  map_one' := by
    rw [← inducedEnd_id]
    exact congrArg inducedEnd (ContinuousMap.ext Cover.deck_zero)
  map_mul' d e := by
    rw [← inducedEnd_comp]
    exact congrArg inducedEnd (ContinuousMap.ext (Cover.deck_add d.toAdd e.toAdd))

/-- The second integral singular homology `H₂(C̃)` as a module over `ℤ[q^{±1}, t^{±1}]`: the
monomial `qᵃtᵇ` acts by the map induced by the covering transformation `qᵃtᵇ`.

-/
instance coverHomologyModule (n : ℕ) [NeZero n] : Module LawrenceKrammerRing (CoverHomology n) :=
  Module.compHom _
    (AddMonoidAlgebra.lift ℤ (AddMonoid.End (CoverHomology n)) (ℤ × ℤ) (deckAction n)).toRingHom

theorem smul_def (x : LawrenceKrammerRing) (a : CoverHomology n) :
    x • a = AddMonoidAlgebra.lift ℤ (AddMonoid.End (CoverHomology n)) (ℤ × ℤ) (deckAction n) x a :=
  rfl

theorem single_smul (d : ℤ × ℤ) (k : ℤ) (a : CoverHomology n) :
    AddMonoidAlgebra.single d k • a = k • inducedEnd (Cover.deck d) a := by
  rw [smul_def, AddMonoidAlgebra.lift_single]
  rfl

theorem inducedEnd_map_smul {f : C(Cover n, Cover n)}
    (hf : ∀ d, f.comp (Cover.deck d) = (Cover.deck d).comp f)
    (x : LawrenceKrammerRing) (a : CoverHomology n) :
    inducedEnd f (x • a) = x • inducedEnd f a := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_smul, add_smul, map_add, hx, hy]
  | single d k =>
    rw [single_smul, single_smul, map_zsmul]
    exact congrArg (k • ·) (DFunLike.congr_fun
      (((inducedEnd_comp f _).symm.trans (congrArg inducedEnd (hf d))).trans (inducedEnd_comp _ f))
      a)

/-- The automorphism of the module `H₂(C̃)` induced by a homeomorphism of the punctured disc. -/
def inducedAutomorphism :
    homeoGroup n →* (CoverHomology n ≃ₗ[LawrenceKrammerRing] CoverHomology n) where
  toFun h :=
    { toFun := inducedEnd (basedLift h)
      map_add' := map_add _
      map_smul' := inducedEnd_map_smul (basedLift_deck h)
      invFun := inducedEnd (basedLift h⁻¹)
      left_inv := fun a => by
        show (inducedEnd (basedLift h⁻¹) * inducedEnd (basedLift h)) a = a
        rw [← inducedEnd_comp, ← basedLift_mul, inv_mul_cancel, basedLift_one, inducedEnd_id]
        rfl
      right_inv := fun a => by
        show (inducedEnd (basedLift h) * inducedEnd (basedLift h⁻¹)) a = a
        rw [← inducedEnd_comp, ← basedLift_mul, mul_inv_cancel, basedLift_one, inducedEnd_id]
        rfl }
  map_one' := LinearEquiv.ext fun a => by
    show inducedEnd (basedLift 1) a = a
    rw [basedLift_one, inducedEnd_id]
    rfl
  map_mul' g h := LinearEquiv.ext fun a => by
    show inducedEnd (basedLift (g * h)) a = _
    rw [basedLift_mul, inducedEnd_comp]
    rfl

theorem isotopicToId_le_ker_inducedAutomorphism :
    isotopicToId n ≤ (inducedAutomorphism (n := n)).ker := fun h hh => by
  refine LinearEquiv.ext fun a => ?_
  show inducedEnd (basedLift h) a = a
  rw [← inducedEnd_eq_of_homotopic (homotopic_id_of_mem_isotopicToId hh
    (isBasedLift_basedLift h).1 (isBasedLift_basedLift h).2), inducedEnd_id]
  rfl

/-- The homological Lawrence–Krammer representation of the braid group, in its form of mapping
class group of the punctured disc, by module automorphisms of `H₂(C̃)`: the class of `h` acts by
the map that the lift of `h` fixing `c̃₀` induces.


-/
def homologicalRep (n : ℕ) [NeZero n] :
    MappingClassGroup n →* (CoverHomology n ≃ₗ[LawrenceKrammerRing] CoverHomology n) :=
  QuotientGroup.lift (isotopicToId n) inducedAutomorphism isotopicToId_le_ker_inducedAutomorphism

theorem homologicalRep_mappingClass (h : homeoGroup n) (a : CoverHomology n) :
    homologicalRep n (mappingClass n h) a = singularHomologyMap 2 (basedLift h) a :=
  rfl

end Canon.LawrenceKrammer
