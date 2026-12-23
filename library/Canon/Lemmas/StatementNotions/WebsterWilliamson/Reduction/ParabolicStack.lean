import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Parabolic

/-!
# The quotient stack of a closed braid by triangular matrices

Let `P_i` be the closure of the Bruhat cell `B s_i B` in the general linear group, with `B` the
subgroup of the upper triangular matrices. It consists of the upper triangular block matrices with
one block of size two. The convolution of sheaves on the closures of the cells of a braid word is
a sheaf on the product of the `P_i`, modulo the action of one copy of `B` between any two letters.
With one more matrix in `B` and one more copy of `B`, which acts by conjugation, the two ends of the
braid are joined. This quotient stack has the same cohomology as `braidStack`.

## Main definitions

* `WebsterWilliamson.parabolicStack`: the product of the `P_i` modulo the copies of `B`.
* `WebsterWilliamson.parabolicTorusStack`: the same space modulo the diagonal matrices.

## Main results

* `WebsterWilliamson.isAffineBundle_parabolicTorusStackToParabolicStack`: the map to the quotient by
  the triangular matrices has affine spaces as fibres.
* `WebsterWilliamson.isAffineBundle_parabolicTorusStackToBraidStack`: so has the one to the quotient
  stack of the closed braid.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack parabolicSubgroup StatementNotions.WebsterWilliamson.Edge
  StatementNotions.WebsterWilliamson.Reduction

variable {n : ℕ}

theorem monotone_letterBlocks (i : Fin (n - 1)) : Monotone (letterBlocks i) := by
  intro p q h
  have h₁ : (Soergel.hi n i).1 = (Soergel.lo n i).1 + 1 := rfl
  unfold letterBlocks
  rw [Fin.le_def] at h
  split_ifs with hp hq hq
  · exact le_rfl
  · rw [Fin.le_def]
    rw [hp] at h
    omega
  · rw [Fin.ext_iff] at hp
    rw [hq] at h
    rw [Fin.le_def]
    omega
  · exact h

variable (w : List (Fin (n - 1) × Bool))

theorem monotone_levelBlocks (a : Fin (w.length + 1)) : Monotone (levelBlocks w a) := by
  induction a using Fin.lastCases with
  | last => simpa [levelBlocks] using monotone_id
  | cast a => simpa [levelBlocks] using monotone_letterBlocks _

/-- The points of the product of the `P_i` and of one copy of `B`. -/
abbrev ParabolicMatrices (A : Type*) [CommRing A] : Type _ :=
  ∀ a : Fin (w.length + 1), parabolicSubgroup (levelBlocks w a) A

/-- The inclusion of the upper triangular matrices in the upper triangular block matrices. -/
abbrev ofTriangular (a : Fin (w.length + 1)) (A : Type*) [CommRing A] :
    parabolicSubgroup (n := n) id A →* parabolicSubgroup (levelBlocks w a) A :=
  Subgroup.inclusion (le_of_monotone (monotone_levelBlocks w a))

/-- The levels act on the matrices between them, from the left and from the right. -/
abbrev parabolicAction (A : Type*) [CommRing A] :
    MulAction (Fin (w.length + 1) → parabolicSubgroup (n := n) id A) (ParabolicMatrices w A) where
  smul b g a := ofTriangular w a A (b a) * g a * (ofTriangular w a A (b (a + 1)))⁻¹
  one_smul g := by
    funext a
    change ofTriangular w a A 1 * _ * (ofTriangular w a A 1)⁻¹ = _
    rw [map_one, inv_one, one_mul, mul_one]
  mul_smul b b' g := by
    funext a
    change ofTriangular w a A (b a * b' a) * g a * (ofTriangular w a A (b (a + 1) * b' (a + 1)))⁻¹ =
      ofTriangular w a A (b a) * (ofTriangular w a A (b' a) * g a *
        (ofTriangular w a A (b' (a + 1)))⁻¹) * (ofTriangular w a A (b (a + 1)))⁻¹
    rw [map_mul, map_mul]
    group

variable (k : Type) [CommRing k]

/-- The product of the closures `P_i` of the Bruhat cells of a braid word and of one copy of `B`,
modulo the copies of `B` at the levels. -/
def parabolicStack : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (Fin (w.length + 1) → parabolicSubgroup (n := n) id A)
      map f := GrpCat.ofHom (MonoidHom.pi fun a ↦
        (parabolicSubgroup.map id f.hom.toRingHom).comp (Pi.evalMonoidHom _ a)) }
    { obj A := ParabolicMatrices w A
      map f := ↾fun g a ↦ parabolicSubgroup.map _ f.hom.toRingHom (g a) }
    (fun A ↦ parabolicAction w A)
    (fun {A B} f g x ↦ funext fun a ↦ by
      let b : Fin (w.length + 1) → parabolicSubgroup (n := n) id A := g
      let y : ParabolicMatrices w A := x
      let φ := parabolicSubgroup.map (levelBlocks w a) f.hom.toRingHom
      change φ (ofTriangular w a A (b a) * y a * (ofTriangular w a A (b (a + 1)))⁻¹) =
        φ (ofTriangular w a A (b a)) * φ (y a) * (φ (ofTriangular w a A (b (a + 1))))⁻¹
      rw [map_mul, map_mul, map_inv])

/-- The diagonal matrices at the levels. -/
def levelDiagonal (A : Type*) [CommRing A] :
    (Fin (w.length + 1) × Fin n → Aˣ) →* (Fin (w.length + 1) → parabolicSubgroup (n := n) id A) :=
  MonoidHom.pi fun a ↦ (Subgroup.inclusion blockSubgroup_le).comp
    ((blockSubgroup.diagonal id).comp (MonoidHom.pi fun q ↦ Pi.evalMonoidHom _ (a, q)))

theorem map_levelDiagonal {A B : CommAlgCat.{0} k} (f : A ⟶ B)
    (t : Fin (w.length + 1) × Fin n → Aˣ) : (parabolicStack w k).group.map f (levelDiagonal w A t) =
      levelDiagonal w B ((splitTorus k _).map f t) :=
  funext fun _ ↦ Subtype.ext (Units.ext (diagonal_map (map_zero f.hom)))

/-- The product of the `P_i` and of one copy of `B`, modulo the diagonal matrices at the levels. -/
def parabolicTorusStack : QuotientStack k :=
  QuotientStack.mk (splitTorus k (Fin (w.length + 1) × Fin n)) (parabolicStack w k).space
    (fun A ↦
      letI := parabolicAction w A
      MulAction.compHom (ParabolicMatrices w A) (levelDiagonal w A))
    fun {A B} f t x ↦ ((parabolicStack w k).space_map_smul f (levelDiagonal w A t) x).trans <|
      congrArg ((parabolicAction w B).smul · ((parabolicStack w k).space.map f x))
        (map_levelDiagonal w k f t)

/-- The map to the quotient by the triangular matrices. -/
def parabolicTorusStackToParabolicStack : Map (parabolicTorusStack w k) (parabolicStack w k) where
  onGroup A _ _ := levelDiagonal w A
  onPoints x := x
  onGroup_mapGroup f t := (map_levelDiagonal w k (CommAlgCat.ofHom f) t).symm
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The fibres are products of groups of unipotent matrices. -/
theorem isAffineBundle_parabolicTorusStackToParabolicStack :
    (parabolicTorusStackToParabolicStack w k).IsAffineBundle
      (Fin (w.length + 1) × AboveBlocks (n := n) id) := by
  refine .of_existsUnique (fun _ _ _ ↦ Function.bijective_id)
    (fun v a ↦ (ofBlocks 1 fun p ↦ v (a, p) : parabolicSubgroup (n := n) id _))
    (fun f v ↦ funext fun a ↦ (map_ofBlocks _ _ f.toRingHom).trans (by rw [map_one]; rfl))
    fun {C} _ _ h ↦ ?_
  choose σ hσ huniq using fun a ↦ existsUnique_ofBlocks_one_mul
    ((h : Fin (w.length + 1) → parabolicSubgroup (n := n) id C) a)
  choose t ht using fun a ↦ exists_diagonal_eq (σ a).2
  refine ⟨(fun p ↦ (σ p.1).1 p.2, fun p ↦ t p.1 p.2), funext fun a ↦ ?_, fun τ hτ ↦ ?_⟩
  · exact (congrArg (fun y ↦ ofBlocks 1 (σ a).1 * Subgroup.inclusion blockSubgroup_le y)
      (ht a)).trans (hσ a)
  · have h (a : Fin (w.length + 1)) := huniq a (fun p ↦ τ.1 (a, p),
      blockSubgroup.diagonal id fun q ↦ (τ.2 : Fin (w.length + 1) × Fin n → Cˣ) (a, q))
      (congrFun hτ a)
    refine Prod.ext (funext fun p ↦ congr(($(h p.1)).1 p.2)) (funext fun p ↦ ?_)
    exact congrFun (diagonal_injective (congr(($(h p.1)).2).trans (ht p.1).symm)) p.2

theorem blockPart_ofTriangular (a : Fin (w.length + 1)) {A : Type*} [CommRing A] (t : Fin n → Aˣ) :
    blockPart (ofTriangular w a A (Subgroup.inclusion blockSubgroup_le
      (blockSubgroup.diagonal id t))) = blockSubgroup.diagonal (levelBlocks w a) t :=
  blockPart_inclusion (blockSubgroup.diagonal (levelBlocks w a) t)

/-- The map to the quotient stack of the closed braid: the block diagonal parts of the matrices. -/
def parabolicTorusStackToBraidStack : Map (parabolicTorusStack w k) (braidStack w k) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := ((fun a ↦ blockPart ((x : ParabolicMatrices w A) a) : LevelMatrices w A))
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := funext fun a ↦ map_blockPart f.toRingHom _
  onPoints_smul {A} _ _ t x := funext fun a ↦ by
    refine (map_mul blockPart _ _).trans ?_
    rw [map_mul, map_inv]
    exact congrArg₂ (· * _ * ·⁻¹) (blockPart_ofTriangular w a _) (blockPart_ofTriangular w a _)

/-- The fibres are affine spaces: the entries above the blocks are free. -/
theorem isAffineBundle_parabolicTorusStackToBraidStack :
    (parabolicTorusStackToBraidStack w k).IsAffineBundle
      (Σ a, AboveBlocks (levelBlocks w a)) := fun A _ _ y ↦ by
  let y' : LevelMatrices w A := y
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := parabolicTorusStackToBraidStack w k) (y := y)
    (ι := Σ a, AboveBlocks (levelBlocks w a))
    (x := fun f v a ↦ ofBlocks (blockSubgroup.map _ f.toRingHom (y' a)) fun p ↦ v ⟨a, p⟩)
    (fun _ _ _ ↦ Function.bijective_id) (fun g f v ↦ funext fun a ↦ map_ofBlocks _ _ g.toRingHom)
    (fun f v ↦ funext fun a ↦ blockPart_ofBlocks _ _) fun f x' hx' ↦ ?_⟩
  choose s hs huniq using fun a ↦ existsUnique_ofBlocks (congrFun hx' a)
  exact ⟨fun p ↦ s p.1 p.2, funext hs, fun v hv ↦ funext fun p ↦
    congrFun (huniq p.1 (fun q ↦ v ⟨p.1, q⟩) (congrFun hv p.1)) p.2⟩

end WebsterWilliamson
