import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Cell
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.TailImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineRelations

/-!
# The classes of the strands of a braid word

The class of a family of lines on the space of a braid word only depends on the character through
which the numbers of the strands act, and the class of a product of characters is the sum of their
classes. So the classes of the strands before the first letter are those of the strands after it,
except for the two strands of the letter, for which only the sum and the product agree.
-/

universe w

open scoped lp unitInterval
open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson Soergel

noncomputable section

namespace WebsterWilliamson.OpenBraid

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {n : ℕ} {l : Fin (n - 1) × Bool} {w v : List (Fin (n - 1) × Bool)} {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2}

/-- The class of the lines of an equivariant function with a given character. -/
def IsClassOf (x : CohomologyClass k (TopCat.of Line) 2) (χ : torus w → ℂˣ)
    (c : CohomologyClass k (TopCat.of (OpenBraid w)) 2) : Prop :=
  ∃ (v : Coordinates w → ℓ²(ℕ, ℂ)) (h : IsEquivariant χ v), pullClass (TopCat.ofHom h.line) x = c

namespace IsClassOf

variable {χ χ' : torus w → ℂˣ} {c c' : CohomologyClass k (TopCat.of (OpenBraid w)) 2}

/-- The class only depends on the character. -/
theorem eq (h : IsClassOf x χ c) (h' : IsClassOf x χ c') : c = c' := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨v', h', rfl⟩ := h'
  exact pullClass_eq_of_homotopic (X := TopCat.of (OpenBraid w)) (Y := TopCat.of Line)
    (h.homotopic_line h') x

/-- The class of a product of characters is the sum of the classes. -/
theorem add (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) (h : IsClassOf x χ c)
    (h' : IsClassOf x χ' c') : IsClassOf x (fun t ↦ χ t * χ' t) (c + c') := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨v', h', rfl⟩ := h'
  refine ⟨_, h.tensor h', ?_⟩
  have h₁ : (h.tensor h').line = tensorLine.comp (h.line.prodMk h'.line) := by
    ext1 y
    obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
    have h₂ : (h.tensor h').direction y = UnitVector.tensor (h.direction y, h'.direction y) := by
      refine Subtype.ext (Eq.symm ((tensor_smul ..).trans ?_))
      change _ = ((‖tensor (v y) (v' y)‖⁻¹ : ℝ) : ℂ) • tensor (v y) (v' y)
      rw [norm_tensor, mul_inv, Complex.ofReal_mul]
    rw [IsEquivariant.line_mk, h₂, ← tensorLine_line, ← h.line_mk, ← h'.line_mk]
    rfl
  refine (congrArg (fun f ↦ pullClass (TopCat.ofHom f) x) h₁).trans ?_
  refine (pullClass_comp (TopCat.ofHom (h.line.prodMk h'.line)) (TopCat.ofHom tensorLine)
    x).trans ?_
  rw [pullClass_tensorLine hx, pullClass_add, ← pullClass_comp, ← pullClass_comp]
  rfl

/-- The inverse image of a class under an equivariant map. -/
theorem comap (h : IsClassOf x χ c) (f : C(OpenBraid v, OpenBraid w))
    (F : Coordinates v → Coordinates w) (hF : Continuous F) (hf : ∀ y, f (mk y) = mk (F y))
    {χ' : torus v → ℂˣ} (hχ : ∀ t y, ∃ s : torus w, s • F y = F (t • y) ∧ χ s = χ' t) :
    IsClassOf x χ' (pullClass (TopCat.ofHom f) c) := by
  obtain ⟨u, h, rfl⟩ := h
  have h' : IsEquivariant χ' (u ∘ F) :=
    ⟨h.continuous.comp hF, fun y ↦ h.ne_zero _, fun t y ↦ by
      obtain ⟨s, hs, hs'⟩ := hχ t y
      rw [Function.comp_apply, ← hs, h.map_smul, hs']
      rfl⟩
  refine ⟨_, h', (congrArg (pullClass · x) ?_).trans (pullClass_comp _ _ x)⟩
  refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  refine (h'.line_mk y).trans (Eq.trans ?_ (congrArg h.line (hf y)).symm)
  exact (h.line_mk _).symm

end IsClassOf

/-- The class of the `q`-th strand before the first letter. -/
abbrev firstClass (x : CohomologyClass k (TopCat.of Line) 2) (w : List (Fin (n - 1) × Bool))
    (q : Fin n) : CohomologyClass k (TopCat.of (OpenBraid w)) 2 :=
  pullClass (TopCat.ofHom (firstLine w q)) x

/-- The class of the `q`-th strand after the last letter. -/
abbrev lastClass (x : CohomologyClass k (TopCat.of Line) 2) (w : List (Fin (n - 1) × Bool))
    (q : Fin n) : CohomologyClass k (TopCat.of (OpenBraid w)) 2 :=
  pullClass (TopCat.ofHom (lastLine w q)) x

theorem isClassOf_firstClass (q : Fin n) :
    IsClassOf x (fun t ↦ t.1 0 q) (firstClass x w q) :=
  ⟨_, Coordinates.isEquivariant_first w q, rfl⟩

theorem isClassOf_lastClass (q : Fin n) :
    IsClassOf x (fun t ↦ t.1 (Fin.last _) q) (lastClass x w q) :=
  ⟨_, Coordinates.isEquivariant_last w q, rfl⟩

section Frobenius

/-- The Frobenius map doubles the classes of characters. -/
theorem IsClassOf.pullClass_frobenius (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)
    {χ : torus w →* ℂˣ} {c : CohomologyClass k (TopCat.of (OpenBraid w)) 2}
    (h : IsClassOf x χ c) : pullClass (TopCat.ofHom frobenius) c = (2 : k) • c := by
  rw [two_smul]
  refine (h.comap frobenius Coordinates.frobenius Coordinates.continuous_frobenius
    (fun _ ↦ rfl) fun t y ↦ ⟨t ^ 2, (y.frobenius_smul t).symm, ?_⟩).eq (h.add hx h)
  rw [map_pow, sq]

end Frobenius

section Tail

theorem IsClassOf.pullClass_tail {χ : torus w → ℂˣ}
    {c : CohomologyClass k (TopCat.of (OpenBraid w)) 2} (h : IsClassOf x χ c) :
    IsClassOf x (fun t : torus (l :: w) ↦ χ (tailTorus t)) (pullClass (TopCat.ofHom tail) c) :=
  h.comap tail Coordinates.tail Coordinates.continuous_tail (fun _ ↦ rfl)
    fun t y ↦ ⟨tailTorus t, (Coordinates.tail_smul t y).symm, rfl⟩

/-- The strands of the other letters do not move. -/
theorem firstClass_cons {q : Fin n} (h : q ≠ lo n l.1) (h' : q ≠ hi n l.1) :
    firstClass x (l :: w) q = pullClass (TopCat.ofHom tail) (firstClass x w q) := by
  refine (isClassOf_firstClass q).eq ?_
  convert (isClassOf_firstClass (x := x) (w := w) q).pullClass_tail (l := l) using 2 with t
  exact (t.2 0).1 q h h'

theorem lastClass_cons (q : Fin n) :
    lastClass x (l :: w) q = pullClass (TopCat.ofHom tail) (lastClass x w q) :=
  (isClassOf_lastClass q).eq (isClassOf_lastClass (x := x) (w := w) q).pullClass_tail

/-- The sum of the classes of the two strands of a letter does not change. -/
theorem firstClass_add_firstClass (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) :
    firstClass x (l :: w) (lo n l.1) + firstClass x (l :: w) (hi n l.1) =
      pullClass (TopCat.ofHom tail)
        (firstClass x w (lo n l.1) + firstClass x w (hi n l.1)) := by
  refine ((isClassOf_firstClass _).add hx (isClassOf_firstClass _)).eq ?_
  convert ((isClassOf_firstClass (x := x) (w := w) (lo n l.1)).add hx
    (isClassOf_firstClass (hi n l.1))).pullClass_tail (l := l) using 2 with t
  exact (t.2 0).2

theorem pullClass_double (q : Fin n) :
    pullClass (TopCat.ofHom (double (l := l))) (firstClass x (l :: w) q) = firstClass x w q :=
  ((isClassOf_firstClass q).comap double _
    (Coordinates.continuous_cons.comp (.prodMk_right _)) (fun _ ↦ rfl) fun t y ↦
      (exists_smul_cons_double t y).imp fun _ h ↦ ⟨h.1, congrFun h.2 q⟩).eq
    (isClassOf_firstClass q)

theorem pullClass_swap (q : Fin n) :
    pullClass (TopCat.ofHom (swap (l := l))) (firstClass x (l :: w) q) =
      firstClass x w (Equiv.swap (lo n l.1) (hi n l.1) q) := by
  refine IsClassOf.eq (χ := fun t ↦ t.1 0 (Equiv.swap (lo n l.1) (hi n l.1) q)) ?_
    (isClassOf_firstClass _)
  exact (isClassOf_firstClass q).comap swap _
    (Coordinates.continuous_cons.comp (.prodMk_right _)) (fun _ ↦ rfl) fun t y ↦
      (exists_smul_cons_swap t y).imp fun _ h ↦ ⟨h.1, congrFun h.2 q⟩

/-- Where the matrix of the first letter is triangular, the strands do not move. -/
theorem pullClass_firstWall (q : Fin n) :
    pullClass (closedIncl (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w))
        (firstClass x (l :: w) q) =
      pullClass (closedIncl (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w))
        (pullClass (TopCat.ofHom tail) (firstClass x w q)) := by
  let i := closedIncl (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)
  have h : i = i ≫ TopCat.ofHom tail ≫ TopCat.ofHom double :=
    ConcreteCategory.hom_ext _ _ fun y ↦ (double_tail y.2).symm
  refine (congrArg (pullClass · (firstClass x (l :: w) q)) h).trans ?_
  refine (pullClass_comp i _ _).trans (congrArg (pullClass i) ((pullClass_comp _ _ _).trans ?_))
  exact congrArg (pullClass (TopCat.ofHom tail)) (pullClass_double q)

/-- On the other points the first strand of the letter continues the second one. -/
theorem pullClass_cell :
    pullClass (Opens.inclusion' (X := TopCat.of (OpenBraid (l :: w))) (cell l w))
        (firstClass x (l :: w) (lo n l.1)) =
      pullClass (Opens.inclusion' (X := TopCat.of (OpenBraid (l :: w))) (cell l w))
        (pullClass (TopCat.ofHom tail) (firstClass x w (hi n l.1))) := by
  let U := (Opens.toTopCat (TopCat.of (OpenBraid (l :: w)))).obj (cell l w)
  have : T2Space U := inferInstanceAs (T2Space (cell l w))
  let i : U ⟶ _ := Opens.inclusion' _
  let h : TopCat.of (U × I) ⟶ TopCat.of (OpenBraid (l :: w)) := TopCat.ofHom contract ≫ i
  have h₀ : cylinderEnd U 0 ≫ h = i :=
    ConcreteCategory.hom_ext _ _ fun y ↦ congrArg (fun y : cell l w ↦ y.1) (contract_zero y)
  have h₁ : cylinderEnd U 1 ≫ h = i ≫ TopCat.ofHom tail ≫ TopCat.ofHom swap :=
    ConcreteCategory.hom_ext _ _ fun y ↦ contract_one y
  have h₂ := pullClass_cylinderEnd h (firstClass x (l :: w) (lo n l.1)) 0 1
  rwa [h₀, h₁, pullClass_comp, pullClass_comp, pullClass_swap, Equiv.swap_apply_left] at h₂

end Tail

section Start

/-- The coordinates of the strands before the first letter. -/
def _root_.WebsterWilliamson.Coordinates.start (y : Coordinates w) :
    Coordinates ([] : List (Fin (n - 1) × Bool)) :=
  (fun a ↦ a.elim0, fun q ↦ ⟨y.first q, y.first_ne_zero q⟩)

theorem _root_.WebsterWilliamson.Coordinates.continuous_start :
    Continuous (Coordinates.start : Coordinates w → _) :=
  (continuous_pi fun a ↦ a.elim0).prodMk
    (continuous_pi fun q ↦ (Coordinates.continuous_first q).subtype_mk _)

theorem exists_smul_start (t : torus w) (y : Coordinates w) :
    ∃ s : torus ([] : List (Fin (n - 1) × Bool)), s • y.start = (t • y).start ∧ s.1 0 = t.1 0 :=
  ⟨⟨fun _ ↦ t.1 0, fun a ↦ a.elim0⟩, Prod.ext (funext fun a ↦ a.elim0)
    (funext fun q ↦ Subtype.ext (y.first_smul t q).symm), rfl⟩

/-- The strands before the first letter. -/
def start : C(OpenBraid w, OpenBraid ([] : List (Fin (n - 1) × Bool))) where
  toFun := Quotient.map Coordinates.start fun _ y ⟨t, ht⟩ ↦
    (exists_smul_start t y).imp fun _ h ↦ h.1.trans (congrArg _ ht)
  continuous_toFun := Coordinates.continuous_start.quotient_map' _

theorem exists_smul_cons_start (t : torus (l :: w)) (y : Coordinates (l :: w)) :
    ∃ s : torus [l], s • Coordinates.cons l (y.1 0) y.tail.start =
      .cons l ((t • y).1 0) (t • y).tail.start ∧ s.1 0 = t.1 0 := by
  obtain ⟨s, hs, hs'⟩ := exists_smul_start (tailTorus t) y.tail
  obtain ⟨s, rfl, h⟩ := exists_tailTorus_eq (l := l) (t.1 0) s
    (fun q h h' ↦ ((t.2 0).1 q h h').trans (congrFun hs' q).symm)
    ((t.2 0).2.trans (by rw [hs']; rfl))
  have h₂ (q : Fin n) : s.1 1 q = t.1 1 q := congrFun hs' q
  refine ⟨s, (Coordinates.cons_tail _).symm.trans (congrArg₂ _ (Subtype.ext ?_) hs), h⟩
  rw [smul_cons_apply_zero, h, h₂, h₂]
  rfl

/-- The first letter. -/
def startLetter : C(OpenBraid (l :: w), OpenBraid [l]) where
  toFun := Quotient.map (fun y ↦ .cons l (y.1 0) y.tail.start) fun _ y ⟨t, ht⟩ ↦
    (exists_smul_cons_start t y).imp fun _ h ↦ h.1.trans (by rw [← ht])
  continuous_toFun := (Coordinates.continuous_cons.comp
    (.prodMk ((continuous_apply 0).comp continuous_fst)
      (Coordinates.continuous_start.comp Coordinates.continuous_tail))).quotient_map' _

theorem pullClass_start (q : Fin n) :
    pullClass (TopCat.ofHom start) (firstClass x [] q) = firstClass x w q :=
  ((isClassOf_firstClass q).comap start _ Coordinates.continuous_start (fun _ ↦ rfl) fun t y ↦
    (exists_smul_start t y).imp fun _ h ↦ ⟨h.1, congrFun h.2 q⟩).eq (isClassOf_firstClass q)

theorem pullClass_startLetter (q : Fin n) :
    pullClass (TopCat.ofHom startLetter) (firstClass x [l] q) = firstClass x (l :: w) q :=
  ((isClassOf_firstClass q).comap startLetter _ (Coordinates.continuous_cons.comp
    (.prodMk ((continuous_apply 0).comp continuous_fst)
      (Coordinates.continuous_start.comp Coordinates.continuous_tail))) (fun _ ↦ rfl) fun t y ↦
    (exists_smul_cons_start t y).imp fun _ h ↦ ⟨h.1, congrFun h.2 q⟩).eq (isClassOf_firstClass q)

theorem pullClass_startLetter_tail {m : ℤ}
    (τ : CohomologyClass k (TopCat.of (OpenBraid ([] : List (Fin (n - 1) × Bool)))) m) :
    pullClass (TopCat.ofHom (startLetter (l := l) (w := w))) (pullClass (TopCat.ofHom tail) τ) =
      pullClass (TopCat.ofHom tail) (pullClass (TopCat.ofHom start) τ) := by
  rw [← pullClass_comp, ← pullClass_comp]
  refine congrArg (pullClass · τ) (ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  rfl

variable [IsDomain k] (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)
  (A : MvPolynomial (Fin n) k ≃ₐ[k]
    CohomologyRing k (TopCat.of (OpenBraid ([] : List (Fin (n - 1) × Bool)))))
  (hA : ∀ q, A (MvPolynomial.X q) = DirectSum.of _ 2 (firstClass x [] q))

include hx A hA

/-- The product of the classes of the two strands of a letter does not change. -/
theorem firstClass_comp_firstClass :
    (firstClass x (l :: w) (lo n l.1)).comp (firstClass x (l :: w) (hi n l.1))
        (show 2 + 2 = (4 : ℤ) from rfl) =
      pullClass (TopCat.ofHom tail)
        ((firstClass x w (lo n l.1)).comp (firstClass x w (hi n l.1)) rfl) := by
  have h := comp_eq_pullClass (π := TopCat.ofHom (tail (l := l) (w := [])))
    (s₀ := TopCat.ofHom double) (s₁ := TopCat.ofHom swap)
    (ConcreteCategory.hom_ext _ _ tail_double) (ConcreteCategory.hom_ext _ _ tail_swap)
    (isIso_biprodDesc_tail hx l []) (pullClass_double _) (v := firstClass x [l] (hi n l.1))
    (pullClass_double _) ((pullClass_swap _).trans (by rw [Equiv.swap_apply_left]))
    ((pullClass_swap _).trans (by rw [Equiv.swap_apply_right]))
    (comp_comm_of_polynomial A hA _ _) (eq_zero_of_polynomial A hA _ _ (Coordinates.lo_ne_hi l.1) _)
  have h' := congrArg (pullClass (TopCat.ofHom (startLetter (l := l) (w := w)))) h
  rwa [pullClass_startLetter_tail, pullClass_mul, pullClass_mul, pullClass_startLetter,
    pullClass_startLetter, pullClass_start, pullClass_start] at h'

end Start

end WebsterWilliamson.OpenBraid
