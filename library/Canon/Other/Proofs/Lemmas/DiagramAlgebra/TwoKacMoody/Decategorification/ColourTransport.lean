import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.DividedPower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LetterMap
import Canon.Other.Proofs.QuantumGroup.Sl2RootDatum

/-!
# One colour of a 2-Kac–Moody algebra

Rouquier's graded 2-Kac–Moody algebra of `sl₂` maps to every colour of every 2-Kac–Moody algebra
over every algebra over its scalars: a weight goes down to its value at the coroot, the degrees
are changed by a homomorphism, and all relations of several colours are vacuous for one. Divided
powers go to divided powers.

## Main definitions

* `Canon.TwoKacMoody.colourMap`: the map.

## Main statements

* `Canon.TwoKacMoody.respects_colourMap`: it sends relations to relations.
* `Canon.TwoKacMoody.k0Map_colourMap_dividedSummand`: the image of a divided power.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe u

variable {I : Type u}

/-- The signed index of colour `i` with the sign of a signed index of `sl₂`. -/
def SignedIndex.ofColour (i : I) : SignedIndex (Fin 1) → SignedIndex I
  | .pos _ => .pos i
  | .neg _ => .neg i

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation GradedTwoQuiver

/-- The generator of colour `i` of a generator of `sl₂`. -/
def Generator.ofColour (i : I) : Generator (Fin 1) → Generator I
  | .dot _ => .dot i
  | .cross _ _ => .cross i i
  | .unit _ => .unit i
  | .counit _ => .counit i
  | .crossInv _ _ => .crossInv i i
  | .cupInv _ m => .cupInv i m
  | .capInv _ m => .capInv i m

lemma Generator.source_ofColour (i : I) (g : Generator (Fin 1)) :
    (g.ofColour i).source = g.source.map (SignedIndex.ofColour i) := by
  cases g <;> rfl

lemma Generator.target_ofColour (i : I) (g : Generator (Fin 1)) :
    (g.ofColour i).target = g.target.map (SignedIndex.ofColour i) := by
  cases g <;> rfl

variable {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} (R : GeneralizedRootDatum C X)
  (deg : X → Generator I → Γ) (Q : I → I → MvPolynomial (Fin 2) k) (i : I) (e : ℤ →+ Γ)

/-- Degrees that on one colour are the image under `e` of those of `sl₂`. -/
def IsColourGrading : Prop :=
  ∀ μ g, deg μ (Generator.ofColour i g) =
    e (Generator.degree sl2RootDatum (R.coroot i μ) g)

lemma isColourGrading_zero (i : I) : IsColourGrading R (fun _ _ => (0 : Γ)) i 0 :=
  fun _ _ => rfl

lemma isColourGrading_degree [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) (i : I) :
    IsColourGrading R.toGeneralized (Generator.degree R) i
      (AddMonoidHom.mulLeft (D.d i : ℤ)) := by
  intro μ g
  have h₁ : ∀ a b : Fin 1, (CartanDatum.typeA 1).dot a b = 2 := fun a b => by
    rw [Subsingleton.elim b a]
    simp [CartanDatum.dot_self, CartanDatum.typeA]
  have h₂ : D.dot i i = D.d i * 2 := by rw [D.dot_self]; ring
  cases g <;>
    simp only [Generator.ofColour, Generator.degree, h₁, h₂, AddMonoidHom.coe_mulLeft] <;>
    simp [sl2RootDatum, CartanDatum.typeA, RootDatum.toGeneralized]

variable {k₀ : Type*} [CommRing k₀] [Algebra k₀ k]
  (P₀ : KLRParameters (CartanDatum.typeA 1) k₀)

variable {R deg i e} (hg : IsColourGrading R deg i e)

/-- The coroot takes the weight of an image path to the weight of the path. -/
lemma coroot_pathWeight_ofColour (x : SignedSequence (Fin 1)) :
    R.coroot i ((quiver R deg).pathWeight (x.map (SignedIndex.ofColour i))) =
      (quiver sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum)).pathWeight x := by
  induction x with
  | nil => simp
  | cons s x ih =>
    simp only [List.map_cons, GradedTwoQuiver.pathWeight_cons, map_add, ih]
    congr 1
    cases s <;>
      simp [SignedIndex.ofColour, R.coroot_root, C.a_self, sl2RootDatum,
        RootDatum.toGeneralized, GeneralizedRootDatum.signedRoot]

/-- The map from the graded 2-Kac–Moody algebra of `sl₂` into one colour. -/
def colourMap : LetterMap
    (presentation sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) P₀.Q)
    (presentation R deg Q) where
  obj := (R.coroot i).toAddMonoidHom
  letter := SignedIndex.ofColour i
  degree := e
  obj_pathWeight x := coroot_pathWeight_ofColour x
  map _ g := (quiver R deg).slice k [] (Generator.ofColour i g) []
  map_mem x g := slice_mem_homogeneous _ _ _ _ _ _
    (by rw [List.nil_append, List.append_nil]; exact Generator.source_ofColour i g)
    (by rw [List.nil_append, List.append_nil]; exact Generator.target_ofColour i g)
    ((congrArg (deg · _) (add_zero x)).trans (hg x g))

/-- The image of a slice. -/
@[simp] lemma colourMap_slice (lam : X) (l : SignedSequence (Fin 1)) (g : Generator (Fin 1))
    (r : SignedSequence (Fin 1)) :
    (colourMap Q P₀ hg).onDiagrams lam
        ((quiver sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum)).slice k₀ l g r) =
      (quiver R deg).slice k (l.map (SignedIndex.ofColour i)) (Generator.ofColour i g)
        (r.map (SignedIndex.ofColour i)) := by
  refine (LetterMap.onDiagrams_slice (colourMap Q P₀ hg) lam l g r).trans ?_
  simp [colourMap, GradedTwoQuiver.whisker_slice]

/-- Relations go to relations. -/
theorem respects_colourMap (hQ : Q i i = 0) : (colourMap Q P₀ hg).Respects := by
  intro x s t r hr
  have key : ∀ {s t : SignedSequence I} {r' : (quiver R deg).DiagramAlgebra k},
      Relation R deg Q x s t r' → r' ∈ (presentation R deg Q).relations x s t := fun h =>
    Congr.of_relation (S := presentation R deg Q) h
  have hobj : ∀ j : Fin 1,
      sl2RootDatum.toGeneralized.coroot j ((colourMap Q P₀ hg).obj x) = R.coroot i x := fun _ => rfl
  cases hr with
  | zigzagPos j =>
    simp only [map_sub, map_mul, map_one, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour] using key (Relation.zigzagPos x i)
  | zigzagNeg j =>
    simp only [map_sub, map_mul, map_one, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour] using key (Relation.zigzagNeg x i)
  | nilHeckeLeft j =>
    simp only [dotAt, map_sub, map_mul, map_one, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dotAt] using
      key (Relation.nilHeckeLeft x i)
  | nilHeckeRight j =>
    simp only [dotAt, map_sub, map_mul, map_one, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dotAt] using
      key (Relation.nilHeckeRight x i)
  | dotSlideLeft h => exact absurd (Subsingleton.elim _ _) h
  | dotSlideRight h => exact absurd (Subsingleton.elim _ _) h
  | crossSquare a b =>
    obtain rfl := Subsingleton.elim a b
    simp only [P₀.Q_self, map_sub, map_mul, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, hQ] using
      key (Relation.crossSquare x i i)
  | braid a b c h =>
    simp only [map_sub, map_mul, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour] using
      key (Relation.braid x i i i fun _ => rfl)
  | braidDifference h => exact absurd (Subsingleton.elim _ _) h
  | sigmaInv h => exact absurd (Subsingleton.elim _ _) h
  | invSigma h => exact absurd (Subsingleton.elim _ _) h
  | rhoInv j =>
    simp only [sigma, dottedCounit, dotAt, map_sub, map_add, map_sum, map_mul, map_pow, map_one,
      colourMap_slice Q P₀ hg x, hobj]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, sigma, dottedCounit, dotAt] using
      key (Relation.rhoInv x i)
  | invRho j =>
    simp only [sigma, dottedUnit, dotAt, map_sub, map_add, map_sum, map_mul, map_pow, map_one,
      colourMap_slice Q P₀ hg x, hobj]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, sigma, dottedUnit, dotAt] using
      key (Relation.invRho x i)
  | crossInvDottedCounit j m h =>
    simp only [dottedCounit, dotAt, map_mul, map_pow, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dottedCounit, dotAt] using
      key (Relation.crossInvDottedCounit x i m h)
  | cupInvSigma j m h =>
    simp only [sigma, map_mul, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, sigma] using
      key (Relation.cupInvSigma x i m h)
  | cupInvDottedCounit j m l hm hl =>
    simp only [dottedCounit, dotAt, map_sub, map_mul, map_pow,
      apply_ite ((colourMap Q P₀ hg).onDiagrams x),
      map_one, map_zero,
      colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dottedCounit, dotAt] using
      key (Relation.cupInvDottedCounit x i m l hm hl)
  | dottedUnitCrossInv j m h =>
    simp only [dottedUnit, dotAt, map_mul, map_pow, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dottedUnit, dotAt] using
      key (Relation.dottedUnitCrossInv x i m h)
  | sigmaCapInv j m h =>
    simp only [sigma, map_mul, colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, sigma] using
      key (Relation.sigmaCapInv x i m h)
  | dottedUnitCapInv j m l hm hl =>
    simp only [dottedUnit, dotAt, map_sub, map_mul, map_pow,
      apply_ite ((colourMap Q P₀ hg).onDiagrams x),
      map_one, map_zero,
      colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour, dottedUnit, dotAt] using
      key (Relation.dottedUnitCapInv x i m l hm hl)
  | cupInvOutside j m h =>
    simp only [colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour] using
      key (Relation.cupInvOutside x i m h)
  | capInvOutside j m h =>
    simp only [colourMap_slice Q P₀ hg x]
    simpa [colourMap, SignedIndex.ofColour, Generator.ofColour] using
      key (Relation.capInvOutside x i m h)

/-! ### Divided powers -/

/-- The image of a crossing of parallel strands. -/
lemma colourMap_strandCrossing (lam : X) (j : Fin 1) (m a : ℕ) :
    (colourMap Q P₀ hg).onDiagrams lam
        (strandCrossing k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m a) =
      strandCrossing k R deg i m a := by
  unfold strandCrossing
  split_ifs
  · rw [colourMap_slice]
    simp [SignedIndex.ofColour, Generator.ofColour]
  · exact map_zero _

/-- The image of a dot on parallel strands. -/
lemma colourMap_strandDot (lam : X) (j : Fin 1) (m a : ℕ) :
    (colourMap Q P₀ hg).onDiagrams lam
        (strandDot k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m a) =
      strandDot k R deg i m a := by
  unfold strandDot dotAt
  split_ifs
  · rw [colourMap_slice]
    simp [SignedIndex.ofColour, Generator.ofColour]
  · exact map_zero _

/-- The images of the nested units and counits. -/
lemma colourMap_nested (j : Fin 1) : ∀ (m : ℕ) (lam : X),
    (colourMap Q P₀ hg).onDiagrams lam
        (nestedUnit k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m) =
      nestedUnit k R deg i m ∧
    (colourMap Q P₀ hg).onDiagrams lam
        (nestedCounit k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m) =
      nestedCounit k R deg i m
  | 0, _ => ⟨map_one _, map_one _⟩
  | m + 1, lam => by
    constructor
    · unfold nestedUnit
      rw [map_mul, (colourMap_nested j m lam).1, LetterMap.onDiagrams_whisker]
      rw [colourMap_slice Q P₀ hg]
      simp [colourMap, SignedIndex.ofColour, Generator.ofColour]
    · unfold nestedCounit
      rw [map_mul, LetterMap.onDiagrams_whisker, (colourMap_nested j m _).2,
        colourMap_slice Q P₀ hg]
      simp [colourMap, SignedIndex.ofColour, Generator.ofColour]

/-- The image of the staircase of dots. -/
lemma colourMap_staircase (lam : X) (j : Fin 1) (m : ℕ) :
    (colourMap Q P₀ hg).onDiagrams lam (staircase
        (strandDot k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m) m) =
      staircase (strandDot k R deg i m) m :=
  (map_staircase ((colourMap Q P₀ hg).onDiagrams lam).toRingHom _ m).trans
    (congrArg (staircase · m) (funext (colourMap_strandDot Q P₀ hg lam j m)))

/-- The image of the longest word in the crossings. -/
lemma colourMap_longestWord (lam : X) (j : Fin 1) (m : ℕ) :
    (colourMap Q P₀ hg).onDiagrams lam (longestWord
        (strandCrossing k₀ sl2RootDatum.toGeneralized (Generator.degree sl2RootDatum) j m) m) =
      longestWord (strandCrossing k R deg i m) m :=
  (map_longestWord ((colourMap Q P₀ hg).onDiagrams lam).toRingHom _ m).trans
    (congrArg (longestWord · m) (funext (colourMap_strandCrossing Q P₀ hg lam j m)))

/-- The image of the idempotent of a divided power. -/
lemma colourMap_dividedIdempotent (lam : X) (s : SignedIndex (Fin 1)) (m : ℕ) :
    (colourMap Q P₀ hg).onDiagrams lam (dividedIdempotent k₀ sl2RootDatum.toGeneralized
        (Generator.degree sl2RootDatum) P₀.Q s m) =
      dividedIdempotent k R deg Q (SignedIndex.ofColour i s) m := by
  cases s with
  | pos j =>
    show (colourMap Q P₀ hg).onDiagrams lam (dividedIdempotentPos _ _ _ j m) =
      dividedIdempotentPos k R deg i m
    unfold dividedIdempotentPos
    rw [map_mul, colourMap_staircase, colourMap_longestWord]
  | neg j =>
    show (colourMap Q P₀ hg).onDiagrams lam (TwoPresentation.mate _ _ _ _ _) =
      TwoPresentation.mate _ _ _ _ _
    unfold TwoPresentation.mate
    rw [map_mul, map_mul, LetterMap.onDiagrams_whisker, LetterMap.onDiagrams_whisker,
      LetterMap.onDiagrams_whisker, (colourMap_nested Q P₀ hg j m _).1,
      (colourMap_nested Q P₀ hg j m _).2, map_mul, colourMap_staircase, colourMap_longestWord]
    simp [colourMap, SignedIndex.ofColour]

variable {Q} in
/-- The class of a divided power of `sl₂` goes to that of the colour. -/
theorem k0Map_colourMap_dividedSummand (hdeg : IsBalanced R deg) (hQ : ∀ j, Q j j = 0)
    (s : SignedIndex (Fin 1)) (m : ℕ) (t : ℤ) {lam mu : X}
    (h₀ : R.coroot i lam + (quiver sl2RootDatum.toGeneralized
      (Generator.degree sl2RootDatum)).pathWeight (List.replicate m s) = R.coroot i mu)
    (h : lam + (quiver R deg).pathWeight (List.replicate m (SignedIndex.ofColour i s)) = mu) :
    LetterMap.k0Map (respects_colourMap Q P₀ hg (hQ i)) lam mu
        (K0.of (dividedSummand (k := k₀) (isBalanced_degree sl2RootDatum) P₀.Q_self s m t h₀)) =
      K0.of (dividedSummand hdeg hQ (SignedIndex.ofColour i s) m (e t) h) := by
  have hM : (colourMap Q P₀ hg).Lands lam mu (List.replicate m s) := by
    show lam + (quiver R deg).pathWeight ((List.replicate m s).map (SignedIndex.ofColour i)) = mu
    rwa [List.map_replicate]
  refine (LetterMap.k0Map_of _ _).trans (SplitK0.of_eq_of_iso
    (LetterMap.onCompletionSummandIso (F := colourMap Q P₀ hg) _
      (M := ⟨List.replicate m s, h₀, t⟩) hM _ ?_
      (N := ⟨List.replicate m (SignedIndex.ofColour i s), h, e t⟩) _ ?_
      (ShiftedPath.ext' List.map_replicate rfl) ?_))
  · rw [ShiftedPath.homMk_comp]
    exact ShiftedPath.homMk_eq _ _
      (isIdempotent_dividedIdempotent (isBalanced_degree sl2RootDatum) _ s m P₀.Q_self)
  · rw [ShiftedPath.homMk_comp]
    exact ShiftedPath.homMk_eq _ _ (isIdempotent_dividedIdempotent hdeg _ _ m hQ)
  · refine (heq_of_eq (LetterMap.onShifted_homMk _ hM hM _ _)).trans ?_
    have hN : (colourMap Q P₀ hg).mapPath (lam := lam) (mu := mu) ⟨List.replicate m s, h₀, t⟩ hM =
        ⟨List.replicate m (SignedIndex.ofColour i s), h, e t⟩ :=
      ShiftedPath.ext' List.map_replicate rfl
    exact ShiftedPath.heq_of_comp_eqToHom (ShiftedPath.mk_comp_eqToHom hN hN _ _
      (colourMap_dividedIdempotent Q P₀ hg lam s m))

end TwoKacMoody

end Canon

end
