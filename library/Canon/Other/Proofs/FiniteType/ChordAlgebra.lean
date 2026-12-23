import Canon.Other.Proofs.FiniteType.ChordProduct
import Canon.Other.Proofs.FiniteType.GradedCompletion
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The algebra of chord diagrams on strands and its completion

The framed chord diagrams on `m` upward strands of all orders form a graded algebra under
stacking; its degree completion is the algebra in which associators live.
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum

variable {R : Type*} [CommRing R] {X : Skeleton} {m n : ℕ} {α β : Type*} [DecidableEq α]
  [DecidableEq β] [Fintype α] [Fintype β]

namespace FramedChordSpace

/-- The identification of the spaces of two equal orders. -/
def degreeCast {i j : ℕ} (h : i = j) : FramedChordSpace R X i ≃ₗ[R] FramedChordSpace R X j :=
  h ▸ LinearEquiv.refl R _

theorem degreeCast_ofDiagram {i j : ℕ} (h : i = j) (w : ChordWord X α) (w' : ChordWord X β)
    (hw : Fintype.card α = i) (hw' : Fintype.card β = j) (e : w.Equivalent w') :
    degreeCast h (ofDiagram R (w.diagram hw)) = ofDiagram R (w'.diagram hw') := by
  subst h
  exact congrArg (ofDiagram R) ((ChordWord.diagram_eq_iff hw hw').2 e)

@[simp] theorem degreeCast_degreeCast {i j k : ℕ} (h : i = j) (h' : j = k)
    (x : FramedChordSpace R X i) : degreeCast h' (degreeCast h x) = degreeCast (h.trans h') x := by
  subst h h'
  rfl

@[simp] theorem degreeCast_rfl {i : ℕ} (h : i = i) (x : FramedChordSpace R X i) :
    degreeCast h x = x := rfl

theorem gradedMk_eq {i j : ℕ} {x : FramedChordSpace R X i} {y : FramedChordSpace R X j}
    (h : i = j) (hxy : degreeCast h x = y) :
    (GradedMonoid.mk i x : GradedMonoid (FramedChordSpace R X)) = GradedMonoid.mk j y := by
  subst h hxy
  rfl

/-- The class of the strands without chords, the unit for stacking. -/
def one : FramedChordSpace R (Skeleton.strands m) 0 := ofDiagram R (ChordDiagram.empty _)

theorem stack_assoc {i j k : ℕ} (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j)
    (c : FramedChordSpace R (Skeleton.strands m) k) :
    degreeCast (add_assoc i j k) (stack (stack a b) c) = stack a (stack b c) := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram D' =>
      induction c using induction_on with
      | diagram D'' =>
        obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
        obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective D'
        obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D''
        simp only [stack_ofDiagram, ChordDiagram.stack_mk]
        rw [ChordWord.diagram, ChordWord.diagram, ChordDiagram.stack_mk, ChordDiagram.stack_mk]
        refine degreeCast_ofDiagram _ _ _ _ _ (((ChordWord.equivalent_relabel _ _).symm.stack
          (.refl w)).trans (ChordWord.Equivalent.trans ⟨Equiv.sumAssoc _ _ _, fun c => .of_eq ?_⟩
          ((ChordWord.Equivalent.refl u).stack (ChordWord.equivalent_relabel _ _))))
        simp [ChordWord.stack, List.map_map, Function.comp_def]
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul r x hx => simp only [map_smul, hx]
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

theorem one_stack (a : FramedChordSpace R (Skeleton.strands m) n) :
    degreeCast (zero_add n) (stack one a) = a := by
  induction a using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [one, stack_ofDiagram, ChordDiagram.empty, ChordDiagram.stack_mk]
    refine (degreeCast_ofDiagram _ _ w _ (Fintype.card_fin n) ⟨(Equiv.emptySum _ _), fun c =>
      .of_eq ?_⟩).trans (congrArg _ (w.diagram_eq_mk _ (Equiv.refl _) |>.trans
        (congrArg _ (ChordWord.ext (funext fun c => by simp)))))
    simp [ChordWord.stack, ChordWord.empty, List.map_map, Function.comp_def]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

theorem stack_one (a : FramedChordSpace R (Skeleton.strands m) n) :
    stack a one = a := by
  induction a using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [one, stack_ofDiagram, ChordDiagram.empty, ChordDiagram.stack_mk]
    refine congrArg _ ((w.stack _).diagram_eq_mk _ (Equiv.sumEmpty _ _) |>.trans
      (congrArg _ (ChordWord.ext (funext fun c => ?_))))
    simp [ChordWord.stack, ChordWord.empty, List.map_map, Function.comp_def]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

open FramedChordSpace

instance : GradedMonoid.GOne (FramedChordSpace R (Skeleton.strands m)) where
  one := one

/-- Stacking is the product, the left factor on top. -/
instance stackGMul : GradedMonoid.GMul (FramedChordSpace R (Skeleton.strands m)) where
  mul a b := stack a b

namespace FramedChordSpace

theorem graded_one_mul (a : GradedMonoid (FramedChordSpace R (Skeleton.strands m))) :
    1 * a = a :=
  gradedMk_eq (zero_add _) (one_stack _)

theorem graded_mul_one (a : GradedMonoid (FramedChordSpace R (Skeleton.strands m))) :
    a * 1 = a :=
  gradedMk_eq (add_zero _) (stack_one _)

theorem graded_mul_assoc (a b c : GradedMonoid (FramedChordSpace R (Skeleton.strands m))) :
    a * b * c = a * (b * c) :=
  gradedMk_eq (add_assoc _ _ _) (stack_assoc _ _ _)

theorem gMul_zero {i j : ℕ} (a : FramedChordSpace R (Skeleton.strands m) i) :
    GradedMonoid.GMul.mul a (0 : FramedChordSpace R (Skeleton.strands m) j) = 0 :=
  (stack a).map_zero

theorem zero_gMul {i j : ℕ} (b : FramedChordSpace R (Skeleton.strands m) j) :
    GradedMonoid.GMul.mul (0 : FramedChordSpace R (Skeleton.strands m) i) b = 0 :=
  LinearMap.congr_fun (map_zero stack) b

theorem gMul_add {i j : ℕ} (a : FramedChordSpace R (Skeleton.strands m) i)
    (b c : FramedChordSpace R (Skeleton.strands m) j) :
    GradedMonoid.GMul.mul a (b + c) = GradedMonoid.GMul.mul a b + GradedMonoid.GMul.mul a c :=
  (stack a).map_add b c

theorem add_gMul {i j : ℕ} (a b : FramedChordSpace R (Skeleton.strands m) i)
    (c : FramedChordSpace R (Skeleton.strands m) j) :
    GradedMonoid.GMul.mul (a + b) c = GradedMonoid.GMul.mul a c + GradedMonoid.GMul.mul b c :=
  LinearMap.congr_fun (map_add stack a b) c

theorem gMul_smul_one (r s : R) :
    GradedMonoid.mk 0 ((r * s) • (one (R := R) (m := m))) = GradedMonoid.mk (0 + 0)
      (GradedMonoid.GMul.mul (r • (one (R := R) (m := m))) (s • (one (R := R) (m := m)))) :=
  gradedMk_eq (zero_add 0).symm (by
    show (r * s) • (one (R := R) (m := m)) =
      stack (r • (one (R := R) (m := m))) (s • (one (R := R) (m := m)))
    simp [stack_one, mul_smul, smul_comm r s])

theorem smul_one_commutes (r : R) (x : GradedMonoid (FramedChordSpace R (Skeleton.strands m))) :
    GradedMonoid.mk 0 (r • (one (R := R) (m := m))) * x =
      x * GradedMonoid.mk 0 (r • (one (R := R) (m := m))) :=
  gradedMk_eq (add_comm _ _) (by
    obtain ⟨n, a⟩ := x
    show degreeCast _ (stack (r • (one (R := R) (m := m))) a) =
      stack a (r • (one (R := R) (m := m)))
    simp [stack_one, one_stack])

theorem smul_eq_smul_one_mul (r : R)
    (x : GradedMonoid (FramedChordSpace R (Skeleton.strands m))) :
    r • x = GradedMonoid.mk 0 (r • (one (R := R) (m := m))) * x :=
  gradedMk_eq (zero_add _).symm (by
    show degreeCast _ (r • x.2) = stack (r • (one (R := R) (m := m))) x.2
    conv_lhs => rw [← one_stack x.2, ← map_smul]
    simp)

end FramedChordSpace

/-- Stacking as the product of the graded family of framed chord diagrams on strands. -/
instance : GradedMonoid.GMonoid (FramedChordSpace R (Skeleton.strands m)) where
  one_mul := graded_one_mul
  mul_one := graded_mul_one
  mul_assoc := graded_mul_assoc

/-- The graded semiring of framed chord diagrams on strands. -/
instance : DirectSum.GSemiring (FramedChordSpace R (Skeleton.strands m)) where
  mul_zero := gMul_zero
  zero_mul := zero_gMul
  mul_add := gMul_add
  add_mul := add_gMul
  natCast k := k • one
  natCast_zero := zero_smul ℕ _
  natCast_succ k := succ_nsmul _ k

/-- The graded ring of framed chord diagrams on strands. -/
instance : DirectSum.GRing (FramedChordSpace R (Skeleton.strands m)) where
  intCast k := k • one
  intCast_ofNat k := natCast_zsmul _ k
  intCast_negSucc_ofNat k := negSucc_zsmul _ k

/-- The coefficient ring maps to multiples of the diagram without chords. -/
instance : DirectSum.GAlgebra R (FramedChordSpace R (Skeleton.strands m)) where
  toFun :=
    (LinearMap.toSpanSingleton R (FramedChordSpace R (Skeleton.strands m) 0) one).toAddMonoidHom
  map_one := one_smul R (one (R := R) (m := m))
  map_mul := gMul_smul_one
  commutes := smul_one_commutes
  smul_def := smul_eq_smul_one_mul

variable (R m)

/-- The algebra of framed chord diagrams on `m` vertical strands: the finite sums of classes of
diagrams of any orders, multiplied by stacking. -/
abbrev ChordSum : Type _ := ⨁ n, FramedChordSpace R (Skeleton.strands m) n

instance : Ring (ChordSum R m) := DirectSum.ring _

/-- The part of order `n` of the algebra of chord diagrams on strands.

-/
def chordGrading (n : ℕ) : Submodule R (⨁ n, FramedChordSpace R (Skeleton.strands m) n) :=
  LinearMap.range (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n)

theorem mul_mem_chordGrading {i j : ℕ} {x y : ChordSum R m} (hx : x ∈ chordGrading R m i)
    (hy : y ∈ chordGrading R m j) : x * y ∈ chordGrading R m (i + j) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨stack a b, (DirectSum.of_mul_of a b).symm⟩

instance : SetLike.GradedMonoid (chordGrading R m) where
  one_mem := ⟨one, rfl⟩
  mul_mem _ _ _ _ := mul_mem_chordGrading R m

/-- The degree completion of the algebra of framed chord diagrams on `m` upward strands (four-term
relations only): formal series with the term of index `n` of order `n`.


-/
abbrev ChordSeries : Type _ :=
  gradedCompletion (R := R) (A := ⨁ n, FramedChordSpace R (Skeleton.strands m) n) (chordGrading R m)

/-- Series of chord diagrams on strands form a ring under stacking. -/
instance : Ring (ChordSeries R m) :=
  inferInstance

/-- Series of chord diagrams on strands form a semiring under stacking. -/
instance : Semiring (ChordSeries R m) :=
  inferInstance

/-- Series of chord diagrams on strands form a monoid under stacking. -/
instance : Monoid (ChordSeries R m) :=
  inferInstance

/-- Series of chord diagrams on strands form an algebra over the coefficient ring. -/
instance : Algebra R (ChordSeries R m) :=
  inferInstance

theorem lof_mem_chordGrading {n : ℕ} (a : FramedChordSpace R (Skeleton.strands m) n) :
    DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n a ∈ chordGrading R m n :=
  ⟨a, rfl⟩

namespace ChordSeries

/-- The homogeneous part of order `n` of a series of chord diagrams.

-/
def component (n : ℕ) : ChordSeries R m →ₗ[R] FramedChordSpace R (Skeleton.strands m) n :=
  DirectSum.component R ℕ _ n ∘ₗ GradedCompletion.component n

variable {R m}

/-- The series with prescribed homogeneous parts. -/
def mk (a : ∀ n, FramedChordSpace R (Skeleton.strands m) n) : ChordSeries R m :=
  GradedCompletion.mk (fun n => DirectSum.lof R ℕ _ n (a n)) fun n => lof_mem_chordGrading R m (a n)

variable {m' : ℕ}
  (φ : ∀ n,
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] FramedChordSpace R (Skeleton.strands m') n)
  (map_one : φ 0 one = one)
  (map_stack : ∀ i j (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j),
    φ (i + j) (stack a b) = stack (φ i a) (φ j b))

include map_stack in
theorem lof_map_gMul {i j : ℕ} (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j) :
    ((DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) (i + j)) ∘ₗ φ (i + j))
        (GradedMonoid.GMul.mul a b) =
      ((DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) i) ∘ₗ φ i) a *
        ((DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) j) ∘ₗ φ j) b :=
  (congrArg (DirectSum.of (FramedChordSpace R (Skeleton.strands m')) (i + j))
    (map_stack i j a b)).trans (DirectSum.of_mul_of _ _).symm

theorem toAlgebra_mem_chordGrading {k : ℕ} {a : ChordSum R m} (ha : a ∈ chordGrading R m k) :
    DirectSum.toAlgebra R _
      (fun n => (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) n) ∘ₗ φ n)
      (congrArg (DirectSum.of (FramedChordSpace R (Skeleton.strands m')) 0) map_one)
      (fun a b => lof_map_gMul φ map_stack a b) a ∈ chordGrading R m' k := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨φ k b, (DirectSum.toAddMonoid_of (fun n => ((DirectSum.lof R ℕ
    (FramedChordSpace R (Skeleton.strands m')) n) ∘ₗ φ n).toAddMonoidHom) k b).symm⟩

/-- The homomorphism of completed algebras induced by a family of linear maps that preserves the
empty diagram and stacking. -/
def mapHom : ChordSeries R m →ₐ[R] ChordSeries R m' :=
  GradedCompletion.map
    (DirectSum.toAlgebra R _
      (fun n => (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m')) n) ∘ₗ φ n)
      (congrArg (DirectSum.of (FramedChordSpace R (Skeleton.strands m')) 0) map_one)
      fun a b => lof_map_gMul φ map_stack a b)
    fun _ _ ha => toAlgebra_mem_chordGrading φ map_one map_stack ha

end ChordSeries

end Canon.FiniteType
