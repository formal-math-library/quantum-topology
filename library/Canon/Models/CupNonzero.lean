import Canon.Models.SingularCohomologyAdditive
import Canon.Models.SingularCohomologyHomotopy
import Canon.Models.SingularCupConnecting
import Mathlib.Topology.UnitInterval

open CategoryTheory Opposite TopPair

noncomputable section

namespace CupNonzero

variable (R : Type) [CommRing R]

/-- Singular cohomology `Hⁿ(−, −; R)` as a functor on pairs. -/
abbrev H (n : ℤ) : TopPair.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  SingularCohomology.cohomology R (ModuleCat.of R R) n

variable {R}

/-- Pulling back along `g` then along `f` is pulling back along `f ≫ g`. -/
theorem pull_comp (n : ℤ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : (H R n).obj (op (incl.obj Z))) :
    ((H R n).map (incl.map f).op).hom (((H R n).map (incl.map g).op).hom c) =
      ((H R n).map (incl.map (f ≫ g)).op).hom c := by
  rw [Functor.map_comp, op_comp, Functor.map_comp]
  rfl

variable (Y : TopCat.{0})

/-- The cylinder `Y × I`. -/
abbrev X : TopCat.{0} := TopCat.of (Y × unitInterval)

/-- The pair `(Y × I, Y × {0, 1})`. -/
abbrev P : TopPair.{0} := TopPair.ofSubset (X := X Y) {p | p.2 = 0 ∨ p.2 = 1}

/-- The projection `Y × I → Y`. -/
def pr : X Y ⟶ Y := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The end `Y → Y × {0, 1}` at `t`, `t = 0` or `t = 1`. -/
def top (t : unitInterval) (ht : t = 0 ∨ t = 1) : Y ⟶ (P Y).snd :=
  TopCat.ofHom ⟨fun y => ⟨(y, t), ht⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The family of two points. -/
abbrev Xpt : ULift.{0} Bool → TopCat.{0} := fun _ => TopCat.of PUnit

/-- The two-point space. -/
abbrev two : TopCat.{0} := TopCat.of (Σ i, Xpt i)

/-- `Y × {0, 1} → ∗ ⊔ ∗`, `true` on the top copy. -/
def g : (P Y).snd ⟶ two := TopCat.ofHom ⟨fun p => ⟨⟨decide ((2⁻¹ : ℝ) < (p.1.2 : ℝ))⟩, ⟨⟩⟩, by
  rw [continuous_discrete_rng]
  rintro ⟨⟨b⟩, ⟨⟩⟩
  have hc : Continuous fun p : (P Y).snd => (p.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have key : ∀ s t : Set (P Y).snd, IsOpen t → s = t → IsOpen s := fun s t ht h => h ▸ ht
  have key' : ∀ p : (P Y).snd, (p.1.2 : ℝ) < 2⁻¹ ∨ 2⁻¹ < (p.1.2 : ℝ) := fun p => by
    rcases p.2 with h | h <;> rw [h] <;> norm_num
  cases b
  · refine key _ _ (isOpen_lt hc (continuous_const (y := (2⁻¹ : ℝ)))) (Set.ext fun x => ?_)
    simp
    rcases key' x with h | h
    · exact ⟨fun _ => h, fun _ => h.le⟩
    · exact ⟨fun h' => absurd h' (not_le.2 h), fun h' => absurd h' h.not_gt⟩
  · refine key _ _ (isOpen_lt (continuous_const (y := (2⁻¹ : ℝ))) hc) (Set.ext fun x => ?_)
    simp
    exact Iff.rfl⟩

/-- The two ends `Y → Y × I` are homotopic. -/
theorem homotopic_ends :
    ContinuousMap.Homotopic (top Y 0 (Or.inl rfl) ≫ (P Y).map).hom
      (top Y 1 (Or.inr rfl) ≫ (P Y).map).hom :=
  ⟨{ toFun := fun q => (q.2, q.1)
     continuous_toFun := continuous_snd.prodMk continuous_fst
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- The class `a ∈ H⁰(Y × {0, 1})`: `1` on the top copy, `0` on the bottom one. -/
theorem exists_a : ∃ a : (H R 0).obj (op (incl.obj (P Y).snd)),
    ((H R 0).map (incl.map (top Y 1 (Or.inr rfl))).op).hom a = SingularCup.oneZ R Y ∧
      ((H R 0).map (incl.map (top Y 0 (Or.inl rfl))).op).hom a = 0 := by
  obtain ⟨a₀, ha₀⟩ := (SingularCohomology.additive Xpt R (ModuleCat.of R R) 0).2
    fun i => if i.down then SingularCup.oneZ R (TopCat.of PUnit) else 0
  refine ⟨((H R 0).map (incl.map (g Y)).op).hom a₀, ?_, ?_⟩
  · rw [pull_comp]
    have e : top Y 1 (Or.inr rfl) ≫ g Y =
        SingularCup.toPt Y ≫ TopCat.sigmaι.{0, 0} Xpt ⟨true⟩ := by
      refine TopCat.hom_ext (ContinuousMap.ext fun y => ?_)
      show (⟨⟨decide ((2⁻¹ : ℝ) < ((1 : unitInterval) : ℝ))⟩, ⟨⟩⟩ : Σ i, Xpt i) =
        ⟨⟨true⟩, ⟨⟩⟩
      norm_num
    rw [e, ← pull_comp]
    have h1 := congrFun ha₀ ⟨true⟩
    simp only [↓reduceIte] at h1
    rw [h1]
    exact SingularCup.map_oneZ R _
  · rw [pull_comp]
    have e : top Y 0 (Or.inl rfl) ≫ g Y =
        SingularCup.toPt Y ≫ TopCat.sigmaι.{0, 0} Xpt ⟨false⟩ := by
      refine TopCat.hom_ext (ContinuousMap.ext fun y => ?_)
      show (⟨⟨decide ((2⁻¹ : ℝ) < ((0 : unitInterval) : ℝ))⟩, ⟨⟩⟩ : Σ i, Xpt i) =
        ⟨⟨false⟩, ⟨⟩⟩
      norm_num
    rw [e, ← pull_comp]
    have h0 := congrFun ha₀ ⟨false⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, map_zero]

/-- Pulling back a product along a map of spaces. -/
theorem pull_mulZ {Z W : TopCat.{0}} (f : Z ⟶ W) {k n m : ℤ} (h : k + n = m)
    (x : (H R k).obj (op (incl.obj W))) (y : (H R n).obj (op (incl.obj W))) :
    ((H R m).map (incl.map f).op).hom (SingularCup.mulZ R W h x y) =
      SingularCup.mulZ R Z h (((H R k).map (incl.map f).op).hom x)
        (((H R n).map (incl.map f).op).hom y) :=
  SingularCup.map_relCupZ R _ _ (incl.map f) h x y

/-- The reduction: a non-zero class `x ∈ H¹(Y; R)` gives, on `(Y × I, Y × {0, 1})`, classes
`pr*x` of degree `1` and `δa` of degree `1` whose product is not zero. -/
theorem relCupZ_ne_zero (x : (H R 1).obj (op (incl.obj Y))) (hx : x ≠ 0) :
    ∃ a : (H R 0).obj (op (incl.obj (P Y).snd)),
      SingularCup.relCupZ R (P Y) (rfl : (1 : ℤ) + (0 + 1) = 1 + (0 + 1))
        (((H R 1).map (incl.map (pr Y)).op).hom x)
        (((SingularCohomology.δ R (ModuleCat.of R R) 0).app (op (P Y))).hom a) ≠ 0 := by
  obtain ⟨a, ha1, ha0⟩ := exists_a (R := R) Y
  refine ⟨a, fun h0 => hx ?_⟩
  have hδ := SingularCup.δ_mulZ R (P Y) (rfl : (1 : ℤ) + 0 = 1)
    (rfl : (1 : ℤ) + (0 + 1) = 1 + (0 + 1)) (((H R 1).map (incl.map (pr Y)).op).hom x) a
  rw [h0, smul_zero] at hδ
  obtain ⟨z, hz⟩ := (SingularCohomology.exact_mid R (ModuleCat.of R R) 1 (P Y) _).1 hδ
  have hends := congrArg ((H R 1).map (incl.map (top Y 1 (Or.inr rfl))).op).hom hz
  have hends0 := congrArg ((H R 1).map (incl.map (top Y 0 (Or.inl rfl))).op).hom hz
  rw [pull_comp] at hends hends0
  have hxz : ((H R 1).map (incl.map (top Y 1 (Or.inr rfl) ≫ (P Y).map)).op).hom z =
      ((H R 1).map (incl.map (top Y 0 (Or.inl rfl) ≫ (P Y).map)).op).hom z := by
    rw [SingularCohomology.homotopy R (ModuleCat.of R R) 1 (f := incl.map _) (g := incl.map _)
      ⟨⟨(homotopic_ends Y).some.symm, TopCat.Homotopy.refl (TopPair.Hom.snd (incl.map _)), by
        ext p
        exact PEmpty.elim p.1⟩⟩]
  rw [hxz, hends0] at hends
  have e : ∀ (t : unitInterval) (ht : t = 0 ∨ t = 1),
      ((H R 1).map (incl.map (top Y t ht)).op).hom
        (((H R 1).map (incl.map (P Y).map).op).hom (((H R 1).map (incl.map (pr Y)).op).hom x)) =
      x := fun t ht => by
    have h0 : (incl.map (pr Y)).op ≫ (incl.map (P Y).map).op ≫ (incl.map (top Y t ht)).op =
        𝟙 _ := rfl
    have h1 : (H R 1).map (incl.map (pr Y)).op ≫ (H R 1).map (incl.map (P Y).map).op ≫
        (H R 1).map (incl.map (top Y t ht)).op = 𝟙 _ :=
      (congrArg (fun φ => (H R 1).map (incl.map (pr Y)).op ≫ φ)
        ((H R 1).map_comp _ _).symm).trans (((H R 1).map_comp _ _).symm.trans
          ((congrArg (H R 1).map h0).trans ((H R 1).map_id _)))
    exact ConcreteCategory.congr_hom h1 x
  have hm : ∀ (t : unitInterval) (ht : t = 0 ∨ t = 1),
      ((H R 1).map (incl.map (top Y t ht)).op).hom (SingularCup.mulZ R (P Y).snd
        (rfl : (1 : ℤ) + 0 = 1)
        (((H R 1).map (incl.map (P Y).map).op).hom (((H R 1).map (incl.map (pr Y)).op).hom x))
          a) =
      SingularCup.mulZ R Y (rfl : (1 : ℤ) + 0 = 1) x
        (((H R 0).map (incl.map (top Y t ht)).op).hom a) := fun t ht => by
    rw [pull_mulZ, e]
  have h1 := hm 1 (Or.inr rfl)
  have h0' := hm 0 (Or.inl rfl)
  rw [ha1, SingularCup.mulZ_one] at h1
  rw [ha0, map_zero] at h0'
  exact h1.symm.trans ((hends.symm.trans h0'))

end CupNonzero

end
