/-
The homotopy on functionals of composite fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.FieldLeibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.FunctionalHomotopy
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.Slots

/-!
# The homotopy on functionals of composite fields

With a homotopy on each part of a polarised closed manifold the operators `h` and `π` act on every
composite field, and on a residual variable as zero and one.  Their symmetric extension to formal
functionals inverts the derivation of the fields up to `π` on all entries, keeps the symmetry in
the letters, lowers the degree by one, keeps the order and anticommutes with the Laplacian of the
residual fields.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.pointProjection`: `π` on a variable.
* `QuantisationTheory.BVBFV.RegularPrimitive.pointHomotopy`: `h` on a variable.
* `QuantisationTheory.BVBFV.RegularPrimitive.stateHomotopy`: the extension.
* `QuantisationTheory.BVBFV.RegularPrimitive.stateProjection`: `π` on all entries.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.fieldDerivation_stateHomotopy`: the identity.
* `QuantisationTheory.BVBFV.RegularPrimitive.stateHomotopy_pairInsert`: pairs are passed with a sign.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV (GradedMap compositeDegree sideForms koszulSign insertion)
open _root_.BVBFV (compositeSpace derivation formalFunctionals HasDegree)
open FieldTheoryResults.BVBFV
open FieldTheoryResults.BVBFV.ResidualStates (map_zero_vector)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {oN : Manifold.Orientation (𝓡 n) N}
  (H : ∀ inA : Bool, SideHomotopy oN (bif inA then aPart else aPartᶜ))

/-- The operator `π` on a variable. -/
def pointProjection :
    (compositeSpace n N ι ρ aPart deg).Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl c, v⟩ => ⟨Sum.inl c, v⟩
  | ⟨Sum.inr (inA, I, q), α⟩ => ⟨Sum.inr (inA, I, q), (H inA).projection q α⟩

/-- The operator `h` on a variable, with the sign of the parameter. -/
def pointHomotopy :
    (compositeSpace n N ι ρ aPart deg).Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl c, _⟩ => ⟨Sum.inl c, (0 : ℝ)⟩
  | ⟨Sum.inr (inA, I, 0), _⟩ =>
      ⟨Sum.inr (inA, I, 0), (0 : sideForms n N (bif inA then aPart else aPartᶜ) 0)⟩
  | ⟨Sum.inr (inA, I, q + 1), α⟩ => ⟨Sum.inr (inA, I, q),
      ((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
        (H inA).homotopy q α⟩

/-- **The homotopy on functionals.** -/
def stateHomotopy (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  functionalHomotopy (pointProjection H) (pointHomotopy H) F

/-- The functional on the images under `π` of all entries. -/
def stateProjection (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) :
    List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ :=
  fun l => F (l.map (pointProjection H))

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A part and its complement are closed. -/
theorem isClosed_bif (hA : IsClopen aPart) (inA : Bool) :
    IsClosed (bif inA then aPart else aPartᶜ) := by
  cases inA
  exacts [hA.compl.isClosed, hA.isClosed]

/-- A sign squares to one. -/
theorem negOnePow_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V] (a : ℤ) (x : V) :
    (((a.negOnePow : ℤˣ) : ℤ) : ℝ) • (((a.negOnePow : ℤˣ) : ℤ) : ℝ) • x = x := by
  rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  simp [show (a + a).negOnePow = 1 from Int.negOnePow_two_mul a ▸ by rw [two_mul]]

section Linear

variable {R : Type} [CommRing R] [Algebra ℝ R]
  {f : List (compositeSpace n N ι ρ aPart deg).Point → R}
  (hf : f ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) R) {inA : Bool}
  {I : {I : List ι // I ≠ []}} {q : ℕ} (a b : sideForms n N (bif inA then aPart else aPartᶜ) q)
  (m : List (compositeSpace n N ι ρ aPart deg).Point)

include hf

omit [T2Space N] [CompactSpace N] in
/-- A functional vanishes on the zero form in front. -/
theorem apply_zero_field :
    f (⟨Sum.inr (inA, I, q), (0 : sideForms n N (bif inA then aPart else aPartᶜ) q)⟩ :: m) = 0 :=
  map_zero_vector hf [] m (Sum.inr (inA, I, q))

omit [T2Space N] [CompactSpace N] in
/-- A functional is additive in a field in front. -/
theorem apply_add_field : f (⟨Sum.inr (inA, I, q), a + b⟩ :: m) =
    f (⟨Sum.inr (inA, I, q), a⟩ :: m) + f (⟨Sum.inr (inA, I, q), b⟩ :: m) :=
  hf.1 [] m (Sum.inr (inA, I, q)) a b

omit [T2Space N] [CompactSpace N] in
/-- A functional commutes with real factors of a field in front. -/
theorem apply_smul_field (t : ℝ) :
    f (⟨Sum.inr (inA, I, q), t • a⟩ :: m) = t • f (⟨Sum.inr (inA, I, q), a⟩ :: m) :=
  hf.2.1 [] m (Sum.inr (inA, I, q)) t a

omit [T2Space N] [CompactSpace N] in
/-- A functional of a difference in front. -/
theorem apply_sub_field : f (⟨Sum.inr (inA, I, q), a - b⟩ :: m) =
    f (⟨Sum.inr (inA, I, q), a⟩ :: m) - f (⟨Sum.inr (inA, I, q), b⟩ :: m) := by
  rw [eq_sub_iff_add_eq, ← apply_add_field hf, sub_add_cancel]

end Linear

/-- The differential of the left forms of `π` vanishes. -/
theorem signedDerivativeLinear_projection (hA : IsClopen aPart) (inA : Bool) (r : ℤ) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q) :
    _root_.BVBFV.signedDerivativeLinear (isClosed_bif hA inA) r q ((H inA).projection q α) =
      0 := by
  show _root_.BVBFV.signedDerivativeLinear _ r q (∑ i, _ • (H inA).left q i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  refine smul_eq_zero_of_right _ (Subtype.ext (funext fun y => ?_))
  show (_root_.BVBFV.signedDerivative _ r q _).1 y = 0
  rw [_root_.BVBFV.signedDerivative_apply (isClosed_bif hA inA), (H inA).extDeriv_left]
  exact smul_zero _

/-- The operator `π` of a differential vanishes, by Stokes' theorem. -/
theorem projection_signedDerivative (hA : IsClopen aPart) (inA : Bool) (r : ℤ) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q) :
    (H inA).projection (q + 1)
        (_root_.BVBFV.signedDerivativeLinear (isClosed_bif hA inA) r q α) = 0 := by
  show ∑ i, formPairing oN ((H inA).right (q + 1) i) _ • (H inA).left (q + 1) i = 0
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ?_ _
  set γ := (H inA).right (q + 1) i
  have hγ := (H inA).isSmoothForm_right (q + 1) i
  have hd : (_root_.BVBFV.signedDerivativeLinear (isClosed_bif hA inA) r q α).1 =
      (((r.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) α.1 :=
    funext (_root_.BVBFV.signedDerivative_apply (isClosed_bif hA inA) r α)
  have h0 : formPairing oN γ (Manifold.extDeriv (𝓡 n) α.1) = 0 := by
    rw [formPairing_extDeriv oN hγ α.2.1, (H inA).extDeriv_right]
    have h := formPairing_add_smul_left oN (Manifold.isSmoothForm_zero (I := 𝓡 n) (M := N)
      (k := n - (q + 1) + 1)) Manifold.isSmoothForm_zero α.2.1 1
    simp only [smul_zero, add_zero, one_mul, left_eq_add] at h
    rw [h, mul_zero]
  rw [hd]
  have h := formPairing_add_smul oN hγ α.2.1.extDeriv α.2.1.extDeriv
    ((((r.negOnePow : ℤˣ) : ℤ) : ℝ) - 1)
  rw [h0, mul_zero, add_zero] at h
  rwa [show Manifold.extDeriv (𝓡 n) α.1 + ((((r.negOnePow : ℤˣ) : ℤ) : ℝ) - 1) •
    Manifold.extDeriv (𝓡 n) α.1 = (((r.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) α.1 by
      rw [sub_smul, one_smul]; abel] at h

/-- **The operators are a homotopy of the derivation of the fields.** -/
theorem isPointHomotopy (hA : IsClopen aPart) {R : Type} [CommRing R] [Algebra ℝ R] :
    IsPointHomotopy (R := R) (pointProjection (ι := ι) (ρ := ρ) (deg := deg) H) (pointHomotopy H)
      (fieldMap ι ρ deg hA) where
  degree_projection := by rintro ⟨c | ⟨inA, I, q⟩, α⟩ <;> rfl
  degree_homotopy := by
    rintro ⟨c | ⟨inA, I, _ | q⟩, α⟩
    · exact Or.inr fun f hf m => map_zero_vector hf [] m (Sum.inl c)
    · exact Or.inr fun f hf m => map_zero_vector hf [] m (Sum.inr (inA, I, 0))
    · refine Or.inl ?_
      show compositeDegree n inA I.1.length - (q : ℤ) =
        compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) + 1
      push_cast
      ring
  projection_add f hf m := by
    rintro (c | ⟨inA, I, q⟩) v v'
    · exact hf.1 [] m (Sum.inl c) v v'
    · change sideForms n N (bif inA then aPart else aPartᶜ) q at v v'
      exact (congrArg (fun w => f (⟨Sum.inr (inA, I, q), w⟩ :: m))
        (map_add ((H inA).projection q) v v')).trans
          (apply_add_field hf ((H inA).projection q v) ((H inA).projection q v') m)
  projection_smul f hf m := by
    rintro (c | ⟨inA, I, q⟩) t v
    · exact hf.2.1 [] m (Sum.inl c) t v
    · change sideForms n N (bif inA then aPart else aPartᶜ) q at v
      exact (congrArg (fun w => f (⟨Sum.inr (inA, I, q), w⟩ :: m))
        (map_smul ((H inA).projection q) t v)).trans
          (apply_smul_field hf ((H inA).projection q v) m t)
  homotopy_add f hf m := by
    rintro (c | ⟨inA, I, _ | q⟩) v v'
    · have h0 : ∀ w, f (pointHomotopy H ⟨Sum.inl c, w⟩ :: m) = 0 :=
        fun _ => map_zero_vector hf [] m (Sum.inl c)
      rw [h0, h0, h0, add_zero]
    · have h0 : ∀ w, f (pointHomotopy H ⟨Sum.inr (inA, I, 0), w⟩ :: m) = 0 :=
        fun _ => apply_zero_field hf m
      rw [h0, h0, h0, add_zero]
    · change sideForms n N (bif inA then aPart else aPartᶜ) (q + 1) at v v'
      exact (congrArg (fun w => f (⟨Sum.inr (inA, I, q), w⟩ :: m))
        (map_add (((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) • (H inA).homotopy q) v v')).trans
          (apply_add_field hf _ _ m)
  homotopy_smul f hf m := by
    rintro (c | ⟨inA, I, _ | q⟩) t v
    · have h0 : ∀ w, f (pointHomotopy H ⟨Sum.inl c, w⟩ :: m) = 0 :=
        fun _ => map_zero_vector hf [] m (Sum.inl c)
      rw [h0, h0, Algebra.smul_def, mul_zero]
    · have h0 : ∀ w, f (pointHomotopy H ⟨Sum.inr (inA, I, 0), w⟩ :: m) = 0 :=
        fun _ => apply_zero_field hf m
      rw [h0, h0, Algebra.smul_def, mul_zero]
    · change sideForms n N (bif inA then aPart else aPartᶜ) (q + 1) at v
      exact (congrArg (fun w => f (⟨Sum.inr (inA, I, q), w⟩ :: m))
        (map_smul (((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) • (H inA).homotopy q) t v)).trans
          (apply_smul_field hf _ m t)
  field_projection f hf m := by
    rintro ⟨c | ⟨inA, I, q⟩, α⟩
    · rfl
    · refine (add_zero _).trans ?_
      refine Eq.trans (congrArg (fun w => f (⟨Sum.inr (inA, I, q + 1), w⟩ :: m))
        (signedDerivativeLinear_projection H hA inA _ q α)) ?_
      exact map_zero_vector hf [] m _
  projection_field f hf m := by
    rintro ⟨c | ⟨inA, I, q⟩, α⟩
    · rfl
    · refine (add_zero _).trans ?_
      refine Eq.trans (congrArg (fun w => f (⟨Sum.inr (inA, I, q + 1), w⟩ :: m))
        (projection_signedDerivative H hA inA _ q α)) ?_
      exact map_zero_vector hf [] m _
  homotopy_field f hf m := by
    rintro ⟨c | ⟨inA, I, q⟩, α⟩
    · exact (add_zero _).trans (sub_self _).symm
    have hS := isClosed_bif hA inA
    have hSd : ∀ (a : ℤ) (p : ℕ) (β : sideForms n N (bif inA then aPart else aPartᶜ) p),
        (_root_.BVBFV.signedDerivative (bif inA then aPart else aPartᶜ) a p β).1 =
          (((a.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) β.1 :=
      fun a p β => funext (_root_.BVBFV.signedDerivative_apply hS a β)
    have hdual : (((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
        (H inA).homotopy q (_root_.BVBFV.signedDerivative (bif inA then aPart else aPartᶜ)
          (compositeDegree n inA I.1.length - q) q α)).1 =
        ((H inA).coeff * (-1) ^ (n * q)) •
          kernelValue oN (H inA).kernel q (Manifold.extDeriv (𝓡 n) α.1) := by
      set e := compositeDegree n inA I.1.length - (q : ℤ)
      set w : sideForms n N (bif inA then aPart else aPartᶜ) (q + 1) :=
        ⟨Manifold.extDeriv (𝓡 n) α.1,
          _root_.BVBFV.extDeriv_mem_sideForms hS α⟩
      rw [show _root_.BVBFV.signedDerivative (bif inA then aPart else aPartᶜ) e q α =
          (((e.negOnePow : ℤˣ) : ℤ) : ℝ) • w from Subtype.ext (hSd e q α), map_smul,
        negOnePow_smul_self]
      rfl
    cases q with
    | zero =>
      refine Eq.trans (congrArg₂ (· + ·) (add_zero _) ((add_zero _).trans
        ((congrArg (fun w => f (⟨Sum.inr (inA, I, 0 + 1), w⟩ :: m))
          (map_zero (_root_.BVBFV.signedDerivativeLinear hS
            (compositeDegree n inA I.1.length - ((0 : ℕ) : ℤ)) 0))).trans
            (apply_zero_field hf m)))) ?_
      rw [add_zero]
      refine Eq.trans (congrArg (fun w => f (⟨Sum.inr (inA, I, 0), w⟩ :: m)) ?_)
        (apply_sub_field hf α ((H inA).projection 0 α) m)
      refine Subtype.ext (hdual.trans ?_)
      rw [mul_zero, pow_zero, mul_one, (H inA).homotopy_zero α.1 α.2]
      refine congrArg (α.1 - ·) ?_
      show _ = (∑ i, _ • (H inA).left 0 i : sideForms n N _ 0).1
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    | succ q =>
      refine Eq.trans (congrArg₂ (· + ·) (add_zero _) (add_zero _)) ?_
      refine Eq.trans (apply_add_field hf
        (((((compositeDegree n inA I.1.length - (q + 1 : ℕ)).negOnePow : ℤˣ) : ℤ) : ℝ) •
          (H inA).homotopy (q + 1) (_root_.BVBFV.signedDerivative (bif inA then aPart else aPartᶜ)
            (compositeDegree n inA I.1.length - (q + 1 : ℕ)) (q + 1) α))
        (_root_.BVBFV.signedDerivativeLinear hS (compositeDegree n inA I.1.length - q) q
          (((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
            (H inA).homotopy q α)) m).symm ?_
      refine Eq.trans (congrArg (fun w => f (⟨Sum.inr (inA, I, q + 1), w⟩ :: m)) ?_)
        (apply_sub_field hf α ((H inA).projection (q + 1) α) m)
      refine Subtype.ext ?_
      rw [Submodule.coe_add, show (_root_.BVBFV.signedDerivativeLinear hS
        (compositeDegree n inA I.1.length - q) q
          (((((compositeDegree n inA I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
            (H inA).homotopy q α)).1 = ((H inA).coeff * (-1) ^ (n * q)) •
              Manifold.extDeriv (𝓡 n) (kernelValue oN (H inA).kernel q α.1) from ?_]
      · refine (congrArg (· + _) hdual).trans ((add_comm _ _).trans ?_)
        rw [(H inA).homotopy_succ q α.1 α.2]
        refine congrArg (α.1 - ·) ?_
        show _ = (∑ i, _ • (H inA).left (q + 1) i : sideForms n N _ (q + 1)).1
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      · rw [map_smul, Submodule.coe_smul,
          show (_root_.BVBFV.signedDerivativeLinear hS (compositeDegree n inA I.1.length - q) q
            ((H inA).homotopy q α)).1 = _ from hSd _ q _, negOnePow_smul_self]
        exact Manifold.extDeriv_smul _ _

variable {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- Each coefficient of the homotopy is the homotopy of the coefficient. -/
theorem coeff_stateHomotopy (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) :
    (stateHomotopy H F l).coeff e =
      functionalHomotopy (pointProjection H) (pointHomotopy H) (fun m => (F m).coeff e) l :=
  map_slotHomotopy (HahnSeries.coeff.addMonoidHom e) (fun c x => by
    show (algebraMap ℂ (LaurentSeries ℂ) c * x).coeff e = c * x.coeff e
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    rfl) l F 0 0

/-- **The homotopy keeps the formal functionals of bounded order symmetric in the letters, and
the order.** -/
theorem hasOrderAtLeast_stateHomotopy {c : ℤ}
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hc : HasOrderAtLeast listWeight c F) : HasOrderAtLeast listWeight c (stateHomotopy H F) := by
  intro l e he
  rw [coeff_stateHomotopy]
  refine slotHomotopy_eq_zero
    (w := fun x : (compositeSpace n N ι ρ aPart deg).Point =>
      x.1.elim (fun _ => (1 : ℤ)) fun c => (c.2.1.1.length : ℤ)) (δ := 0)
    (fun x => ?_) (fun x => Or.inl ?_) (coeff_mem_formalFunctionals hF e) l 0 0
    fun m hm => hc m e ?_
  · obtain ⟨c | ⟨inA, I, q⟩, α⟩ := x <;> rfl
  · obtain ⟨c | ⟨inA, I, _ | q⟩, α⟩ := x <;> exact (add_zero _).symm
  · show 2 * e + listWeight m < c
    rw [show listWeight m = listWeight l by simpa [listWeight] using hm]
    exact he

/-- The homotopy keeps the bounded symmetric functionals. -/
theorem stateHomotopy_mem (hA : IsClopen aPart)
    (hF : F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg) :
    stateHomotopy H F ∈ boundedSymmetricFunctionals n N ι ρ aPart deg := by
  obtain ⟨⟨hf, c, hc⟩, hlet⟩ := hF
  refine ⟨⟨functionalHomotopy_mem (isPointHomotopy H hA) hf, c,
    hasOrderAtLeast_stateHomotopy H hf hc⟩, fun pre post inA u v a b q α => ?_⟩
  refine slotHomotopy_relation
    (Q := fun x x' : (compositeSpace n N ι ρ aPart deg).Point => ∃ (u v : List ι) (a b : ι) (q : ℕ)
      (α : sideForms n N (bif inA then aPart else aPartᶜ) q),
      x = ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ ∧
      x' = ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩)
    ?_ ?_ ?_ F ?_ pre post ⟨u, v, a, b, q, α, rfl, rfl⟩ 0 0
  · rintro _ _ ⟨u, v, a, b, q, α, rfl, rfl⟩
    exact ⟨u, v, a, b, q, _, rfl, rfl⟩
  · rintro _ _ ⟨u, v, a, b, _ | q, α, rfl, rfl⟩
    · exact ⟨u, v, a, b, 0, 0, rfl, rfl⟩
    · refine ⟨u, v, a, b, q, _, rfl, ?_⟩
      simp [pointHomotopy]
  · rintro _ _ ⟨u, v, a, b, q, α, rfl, rfl⟩
    show compositeDegree n inA (u ++ a :: b :: v).length - (q : ℤ) =
      compositeDegree n inA (u ++ b :: a :: v).length - (q : ℤ)
    simp
  · rintro pre post _ _ ⟨u, v, a, b, q, α, rfl, rfl⟩
    exact hlet pre post inA u v a b q α

/-- The homotopy lowers the degree by one. -/
theorem hasDegree_stateHomotopy
    (hf : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) {d : ℤ}
    (hF : HasDegree d F) : HasDegree (d - 1) (stateHomotopy H F) := by
  intro l hl
  refine slotHomotopy_eq_zero (w := fun x => (compositeSpace n N ι ρ aPart deg).degree x.1)
    (δ := 1) (fun x => ?_) (fun x => ?_) hf l 0 0 fun m hm => hF m fun he => hl ?_
  · obtain ⟨c | ⟨inA, I, q⟩, α⟩ := x <;> rfl
  · obtain ⟨c | ⟨inA, I, _ | q⟩, α⟩ := x
    · exact Or.inr fun g hg m => map_zero_vector hg [] m (Sum.inl c)
    · exact Or.inr fun g hg m => map_zero_vector hg [] m (Sum.inr (inA, I, 0))
    · refine Or.inl ?_
      show compositeDegree n inA I.1.length - (q : ℤ) =
        compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) + 1
      push_cast
      ring
  · simp only [_root_.BVBFV.GradedSpace.listDegree] at he ⊢
    linarith [hm]

/-- **The homotopy inverts the derivation of the fields up to `π` on all entries.** -/
theorem fieldDerivation_stateHomotopy (hA : IsClopen aPart)
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ)) :
    fieldDerivation (stateHomotopy H F) + stateHomotopy H (fieldDerivation F) =
      F - stateProjection H F := by
  funext l
  rw [Pi.add_apply, fieldDerivation_eq_derivation_fieldMap hA,
    fieldDerivation_eq_derivation_fieldMap hA]
  exact derivation_functionalHomotopy (isPointHomotopy H hA) hF l

/-- **The homotopy passes a pair of residual variables with its sign.** -/
theorem stateHomotopy_pairInsert
    (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    {r₀ r₁ : (Bool × ι × ρ) × ℝ}
    (hdeg : (compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₀.1) +
      (compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₁.1) = -1) :
    pairInsert r₀ r₁ (stateHomotopy H F) =
      (-1 : LaurentSeries ℂ) • stateHomotopy H (pairInsert r₀ r₁ F) := by
  funext l
  show slotHomotopy _ _ (residualVariable r₀ :: residualVariable r₁ :: l) F 0 0 = _
  rw [slotHomotopy_cons_fixed _ _ (show pointProjection H (residualVariable r₀) = _ from rfl) _ _
      (fun m => map_zero_vector hF [] m _),
    slotHomotopy_cons_fixed _ _ (show pointProjection H (residualVariable r₁) = _ from rfl) _ _
      (fun m => map_zero_vector (_root_.BVBFV.insertion_mem hF _) [] m _), ← mul_assoc,
    ← _root_.BVBFV.koszulSign_add_right]
  show koszulSign (LaurentSeries ℂ) (-1) ((compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₀.1) +
    (compositeSpace n N ι ρ aPart deg).degree (Sum.inl r₁.1)) * _ = _
  rw [hdeg, show koszulSign (LaurentSeries ℂ) (-1) (-1) = -1 by simp [koszulSign]]
  rfl

end QuantisationTheory.BVBFV.RegularPrimitive

end
