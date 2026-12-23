import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Canon.Lemmas.MainEquivalence.OpenCell.ChartFunction
import Canon.Lemmas.MainEquivalence.OpenCell.ColumnMinors

/-!
# Minors of the position of two reductions

Let a torsor `E` of a reductive group have a reduction `B` to a Borel subgroup and a reduction `Q`
to a subgroup of the opposite attractor of a cocharacter `l`.  Where `B` has a section `β` and the
torus torsor of a character of `Q` has a section `σ`, the minors of the position of `Q` with respect
to `β`, divided by the character, are functions on the base.

## Main definitions and results

* `HopfAlgebra.WeightRep.IsMinorFunction`: these functions.
* `HopfAlgebra.WeightRep.exists_isMinorFunction`: they exist.
* `HopfAlgebra.WeightRep.IsMinorFunction.transition`: how they change with the sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace HopfAlgebra.WeightRep

variable {k H L X X' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X']
  {P : BorelTorus k H X} {n : ℕ} (V : WeightRep P.torus n) {l : X →+ ℤ} {e : ℤ}
  {Y Y₀ : Over (Spec (CommRingCat.of k))} {p : Y₀ ⟶ Y} {B : SchemeTorsor P.borelGroup Y}
  {E : SchemeTorsor P.ambientGroup Y} {j : B.tot ⟶ E.tot}
  {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k))) Y₀} {r : Q.tot ⟶ E.tot}
  {F' : SchemeTorsor (SplitTorus.scheme k X') Y} {d : Q.tot ⟶ F'.tot} {A : Type u} [CommRing A]
  [Algebra k A]

variable (j r d) in
/-- The function on the base given by a minor of the position of two reductions, divided by a
character of the second. -/
def IsMinorFunction (ν : X') (β : overSpec (k := CommRingCat.of k) A ⟶ B.tot)
    (σ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot) (f : V.LowIndex l e → Fin n) (a : A) : Prop :=
  ∀ {R : Type u} [CommRing R] [Algebra k R] (i : A →ₐ[k] R)
    (x : overSpec (k := CommRingCat.of k) R ⟶ Q.tot) (g : Points k H R)
    (w : Points k (AddMonoidAlgebra k X') R), E.moved (overSpecMap i ≫ β ≫ j) g = x ≫ r →
      F'.moved (overSpecMap i ≫ σ) w = x ≫ d →
        V.columnMinor f g * pointHom w (AddMonoidAlgebra.single (-ν) 1) = i a

variable (l e) in
/-- The function on the group given by the minor whose rows are the columns. -/
def lowFunction : H :=
  ((Matrix.of V.c).toSquareBlockProp fun i => l (V.χ i) < e).det

/-- The values of the function. -/
theorem pointHom_lowFunction {R : Type u} [CommRing R] [Algebra k R] (g : Points k H R) :
    pointHom g (V.lowFunction l e) = V.lowMinor l e g := by
  rw [lowFunction, AlgHom.map_det]
  rfl

omit [IsAlgClosed k] in
/-- A character of a product. -/
theorem _root_.HopfAlgebra.pointHom_mul_single {M : Type u} [AddCommGroup M] {R : Type u}
    [CommRing R] [Algebra k R] (w w' : Points k (AddMonoidAlgebra k M) R) (χ : M) :
    pointHom (w * w') (AddMonoidAlgebra.single χ 1) =
      pointHom w (AddMonoidAlgebra.single χ 1) * pointHom w' (AddMonoidAlgebra.single χ 1) := by
  rw [pointHom_mul, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

variable {π : H →ₐc[k] L} {π' : AddMonoidAlgebra k X' →ₐc[k] L}

/-- **The functions exist.** -/
theorem exists_isMinorFunction [Mono p] (hj : InducesGroupTorsor (𝟙 _) B E j)
    (hr : r ≫ E.proj = Q.proj ≫ p) (hd : d ≫ F'.proj = Q.proj ≫ p)
    (hra : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] L)) ≫ E.act)
    (hda : Q.act ≫ d = lift (fst _ _ ≫ d)
      (snd _ _ ≫ algHomEquivSpec (π' : AddMonoidAlgebra k X' →ₐ[k] L)) ≫ F'.act)
    (hπ : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l), π a = 0) {ν : X'}
    (hν : π' (AddMonoidAlgebra.single ν 1) = π (V.lowFunction l e))
    {u : overSpec (k := CommRingCat.of k) A ⟶ Y₀}
    {β : overSpec (k := CommRingCat.of k) A ⟶ B.tot} (hβ : β ≫ B.proj = u ≫ p)
    {σ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot} (hσ : σ ≫ F'.proj = u ≫ p)
    (f : V.LowIndex l e → Fin n) : ∃ a : A, V.IsMinorFunction j r d ν β σ f a := by
  obtain ⟨a, ha⟩ := SchemeTorsor.exists_positionFunction (e := β ≫ j) (s := σ) hr hd hra hda
    (u := u) (by rw [Category.assoc, hj.comp_proj, Category.comp_id, hβ]) hσ
    (fun R _ _ g w => V.columnMinor f g * pointHom w (AddMonoidAlgebra.single (-ν) 1))
    (fun i g w => by
      rw [V.columnMinor_pointsMap, map_mul]
      rfl)
    (fun {R} _ _ g w m => by
      have hm : ∀ a ∈ attractorIdeal (innerAction P.torus) (-l),
          pointHom (Points.comap π m) a = 0 := fun a ha =>
        (congrArg (pointHom m) (hπ a ha)).trans (map_zero _)
      have h1 : V.lowMinor l e (Points.comap π m) *
          pointHom (Points.comap π' m) (AddMonoidAlgebra.single (-ν) 1) = 1 := by
        rw [← V.pointHom_lowFunction]
        change pointHom m (π (V.lowFunction l e)) *
          pointHom m (π' (AddMonoidAlgebra.single (-ν) 1)) = 1
        rw [← hν, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def, map_one, map_one]
      rw [V.columnMinor_mul_right hm, pointHom_mul_single, mul_mul_mul_comm, h1, mul_one])
  exact ⟨a, fun i x g w => ha i x g w⟩

omit [IsAlgClosed k] in
/-- A character of a point and the opposite character. -/
theorem _root_.HopfAlgebra.pointHom_single_neg_mul {M : Type u} [AddCommGroup M] {R : Type u}
    [CommRing R] [Algebra k R] (w : Points k (AddMonoidAlgebra k M) R) (χ : M) :
    pointHom w (AddMonoidAlgebra.single (-χ) 1) * pointHom w (AddMonoidAlgebra.single χ 1) = 1 := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, map_one]

omit [IsAlgClosed k] in
/-- The values of characters are units. -/
theorem _root_.HopfAlgebra.isUnit_pointHom_single {M : Type u} [AddCommGroup M] {R : Type u}
    [CommRing R] [Algebra k R] (w : Points k (AddMonoidAlgebra k M) R) (χ : M) :
    IsUnit (pointHom w (AddMonoidAlgebra.single χ 1)) :=
  .of_mul_eq_one _ ((mul_comm _ _).trans (pointHom_single_neg_mul w χ))

/-- The functions restrict. -/
theorem IsMinorFunction.res {V : WeightRep P.torus n} {ν : X'}
    {β : overSpec (k := CommRingCat.of k) A ⟶ B.tot}
    {σ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot} {f : V.LowIndex l e → Fin n} {a : A}
    (h : V.IsMinorFunction j r d ν β σ f a) {A' : Type u} [CommRing A'] [Algebra k A']
    (i : A →ₐ[k] A') :
    V.IsMinorFunction j r d ν (overSpecMap i ≫ β) (overSpecMap i ≫ σ) f (i a) :=
  fun i' x g w hg hw => h (i'.comp i) x g w (by
    rw [← hg, ← overSpecMap_comp, Category.assoc, Category.assoc]) (by
    rw [← hw, ← overSpecMap_comp, Category.assoc])

/-- The second reduction has a position over a larger algebra. -/
theorem exists_position (hj : InducesGroupTorsor (𝟙 _) B E j) (hr : r ≫ E.proj = Q.proj ≫ p)
    (hd : d ≫ F'.proj = Q.proj ≫ p) {u : overSpec (k := CommRingCat.of k) A ⟶ Y₀}
    {β : overSpec (k := CommRingCat.of k) A ⟶ B.tot} (hβ : β ≫ B.proj = u ≫ p)
    {σ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot} (hσ : σ ≫ F'.proj = u ≫ p) :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O) (i : A →ₐ[k] O)
      (x : overSpec (k := CommRingCat.of k) O ⟶ Q.tot) (g : Points k H O)
      (w : Points k (AddMonoidAlgebra k X') O), Function.Injective i ∧
        E.moved (overSpecMap i ≫ β ≫ j) g = x ≫ r ∧ F'.moved (overSpecMap i ≫ σ) w = x ≫ d := by
  let T := Q.pullback u
  have := T.flat
  have := T.surjective
  have := T.locallyOfFinitePresentation
  obtain ⟨O, _, _, _, _, x₀, hO, hx₀⟩ := exists_point_over T.proj
  let i : A →ₐ[k] O := IsScalarTower.toAlgHom k A O
  let x := x₀ ≫ Q.pullbackFst u
  have hx : x ≫ Q.proj = overSpecMap i ≫ u := by
    rw [Category.assoc, Q.pullbackFst_proj, reassoc_of% hx₀]
  obtain ⟨g, hg⟩ := E.exists_moved_eq (x := overSpecMap i ≫ β ≫ j) (y := x ≫ r) (by
    rw [Category.assoc, Category.assoc, hj.comp_proj, Category.comp_id, hβ, Category.assoc, hr,
      reassoc_of% hx])
  obtain ⟨w, hw⟩ := F'.exists_moved_eq (x := overSpecMap i ≫ σ) (y := x ≫ d) (by
    rw [Category.assoc, hσ, Category.assoc, hd, reassoc_of% hx])
  exact ⟨O, _, _, i, x, g, w, (RingHom.faithfullyFlat_algebraMap_iff.2 hO).injective, hg, hw⟩

/-- The functions are unique. -/
theorem IsMinorFunction.eq {V : WeightRep P.torus n} (hj : InducesGroupTorsor (𝟙 _) B E j)
    (hr : r ≫ E.proj = Q.proj ≫ p) (hd : d ≫ F'.proj = Q.proj ≫ p) {ν : X'}
    {u : overSpec (k := CommRingCat.of k) A ⟶ Y₀}
    {β : overSpec (k := CommRingCat.of k) A ⟶ B.tot} (hβ : β ≫ B.proj = u ≫ p)
    {σ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot} (hσ : σ ≫ F'.proj = u ≫ p)
    {f : V.LowIndex l e → Fin n} {a a' : A} (ha : V.IsMinorFunction j r d ν β σ f a)
    (ha' : V.IsMinorFunction j r d ν β σ f a') : a = a' := by
  obtain ⟨O, _, _, i, x, g, w, hi, hg, hw⟩ := exists_position hj hr hd hβ hσ
  exact hi ((ha i x g w hg hw).symm.trans (ha' i x g w hg hw))

variable {β₀ β₁ : overSpec (k := CommRingCat.of k) A ⟶ B.tot}
  {σ₀ σ₁ : overSpec (k := CommRingCat.of k) A ⟶ F'.tot} {ν : X'}
  {a₀ a₁ : (V.LowIndex l e → Fin n) → A}

/-- **Change of the sections.** -/
theorem IsMinorFunction.transition (hj : InducesGroupTorsor (𝟙 _) B E j)
    (hr : r ≫ E.proj = Q.proj ≫ p) (hd : d ≫ F'.proj = Q.proj ≫ p)
    (h₀ : ∀ f, V.IsMinorFunction j r d ν β₀ σ₀ f (a₀ f))
    (h₁ : ∀ f, V.IsMinorFunction j r d ν β₁ σ₁ f (a₁ f))
    {u : overSpec (k := CommRingCat.of k) A ⟶ Y₀} (hβ : β₁ ≫ B.proj = u ≫ p)
    (hσ : σ₁ ≫ F'.proj = u ≫ p)
    {b : Points k (H ⧸ P.borel) A} (hb : B.moved β₀ b = β₁)
    {w : Points k (AddMonoidAlgebra k X') A} (hw : F'.moved σ₀ w = σ₁)
    {t : Multiplicative X →* A} {v : Points k (H ⧸ P.radical) A}
    (hbt : subgroupPoints P.borel b =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t * subgroupPoints P.radical v)
    {h : X →+ ℤ} (hh : unipotentIdeal (innerAction P.torus) h = P.radical)
    {f : V.LowIndex l e → Fin n}
    (hf : ∀ f' : V.LowIndex l e → Fin n,
      ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → a₁ f' = 0) :
    a₀ f * pointHom w (AddMonoidAlgebra.single ν 1) =
      t (Multiplicative.ofAdd (∑ i, V.χ (f i))) * a₁ f := by
  obtain ⟨O, _, _, i, x, g, w', hi, hg, hw'⟩ := exists_position hj hr hd hβ hσ
  have hg₀ : E.moved (overSpecMap i ≫ β₀ ≫ j)
      (pointsMap k H i (subgroupPoints P.borel b) * g) = x ≫ r := by
    rw [SchemeTorsor.moved_mul, ← SchemeTorsor.comp_moved, ← hg, ← hb,
      SchemeTorsor.moved_comp (π := Bialgebra.Quotient.mkBialgHom (R := k) P.borel) hj.equivariant]
    rfl
  have hw₀ : F'.moved (overSpecMap i ≫ σ₀) (pointsMap k _ i w * w') = x ≫ d := by
    rw [SchemeTorsor.moved_mul, ← SchemeTorsor.comp_moved, hw, hw']
  have e₁ := h₁ f i x g w' hg hw'
  have e₀ := h₀ f i x _ _ hg₀ hw₀
  rw [hbt, map_mul, pointsMap_torusPoint, V.columnMinor_torusPoint_mul (h := h) (fun a ha =>
      (congrArg i (subgroupPoints_vanish P.radical v (hh.le ha))).trans (map_zero i))
    _ (fun f' hf' => by
      have h' := h₁ f' i x g w' hg hw'
      rw [hf f' hf', map_zero] at h'
      rw [← mul_one (V.columnMinor f' g), ← pointHom_single_neg_mul w' ν, ← mul_assoc, h',
        zero_mul]),
    pointHom_mul_single] at e₀
  refine hi ?_
  have hw₁ := pointHom_single_neg_mul (pointsMap k _ i w) ν
  change _ * i (pointHom w (AddMonoidAlgebra.single ν 1)) = 1 at hw₁
  rw [map_mul, map_mul, ← e₁, ← e₀]
  change i (t _) * _ * (_ * _) * _ = _
  linear_combination i (t (Multiplicative.ofAdd (∑ i, V.χ (f i)))) * V.columnMinor f g *
    pointHom w' (AddMonoidAlgebra.single (-ν) 1) * hw₁

end HopfAlgebra.WeightRep

end
