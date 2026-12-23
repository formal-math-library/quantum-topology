/-
The value of a morphism on the ends at three walls after transport across two corners.
-/
import Canon.Lemmas.SLnSkein.CornerExchange
import Canon.Lemmas.SLnSkein.FlipPairing

/-!
# The value at a triangle

A morphism from the unit to a word in three parts, the ends in three bands of one wall, is bent
at the first and the last part to a morphism from the opposite words to the middle one.  The
transports across two corners that share the middle side send it to a function of the states of
the three parts with values in an algebra.

A morphism on one part passes to the states when it is flippable and moves across the corner.
When the two transports are exchanged by the crossings, the value of two morphisms side by side,
with their parts sorted by braidings, is the product of the values.

## Main definitions

* `SLnSkein.VectorCat.bendSides G`: the bent morphism.
* `SLnSkein.VectorCat.triangleValue T T' G a b c`: its value.

## Main results

* `SLnSkein.VectorCat.triangleValue_comp_first`, `SLnSkein.VectorCat.triangleValue_comp_middle`,
  `SLnSkein.VectorCat.triangleValue_comp_last`: morphisms on one part pass to the states.
* `SLnSkein.VectorCat.triangleValue_sortedStack`: products.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u w

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type w} [Ring B] [Algebra R B] {v : Rˣ}

omit [Algebra R B] in
/-- The transport with the directions exchanged is the transport of the opposite word. -/
theorem wordTransport_flip (T : Bool → Fin n → Fin n → B) : ∀ (u : Word Bool) (p q),
    wordTransport v (fun x => T !x) u p q = wordTransport (R := R) v T u.flip
      ((flipState v u).symm p) ((flipState v u).symm q)
  | .unit, _, _ => rfl
  | .gen _, _, _ => rfl
  | .tensor l r, p, q =>
    congrArg₂ (· * ·) (wordTransport_flip T r p.2 q.2) (wordTransport_flip T l p.1 q.1)

/-- An equivariant morphism acts on the transports of the opposite words. -/
theorem IsEquivariant.sum_flipMat {T : Bool → Fin n → Fin n → B} {u w : Word Bool}
    {f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w}
    (hf : IsEquivariant v (fun x => T !x) f) (p : ((vectorBraiding (R := R) n v).val u.flip).ι)
    (q : ((vectorBraiding (R := R) n v).val w).ι) :
    ∑ p', flipMat f p' p • wordTransport v T w.flip p' ((flipState v w).symm q) =
      ∑ a, f a q • wordTransport v T u.flip p ((flipState v u).symm a) := by
  rw [← Equiv.sum_comp (flipState v w).symm]
  simpa [flipMat_apply, wordTransport_flip] using hf (flipState v u p) q

namespace VectorCat

variable {A M C A' M' C' : Word Bool} {T T' : Bool → Fin n → Fin n → B}

/-- The first and the last part bent to the source. -/
def bendSides (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩) :
    (⟨A.flip⟩ : VectorCat R n v) ⊗ ⟨C.flip⟩ ⟶ ⟨M⟩ :=
  bendRight (pairRight v C) (bendLeft (A := (⟨A⟩ : VectorCat R n v))
    (X := (⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩) (pairLeft v A) G)

variable (T T') in
/-- The value: the bent morphism, its sources carried across the two corners. -/
def triangleValue (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (a : ((vectorBraiding (R := R) n v).val A).ι) (b : ((vectorBraiding (R := R) n v).val M).ι)
    (c : ((vectorBraiding (R := R) n v).val C).ι) : B :=
  ∑ p, ∑ r, mat (bendSides G) (p, r) b •
    (wordTransport v T' C.flip r ((flipState v C).symm c) *
      wordTransport v T A.flip p ((flipState v A).symm a))

/-- **A morphism on the first part passes to its states.** -/
theorem triangleValue_comp_first {f : (⟨A⟩ : VectorCat R n v) ⟶ ⟨A'⟩} (hf : IsFlippable f)
    (he : IsEquivariant v (fun x => T !x) (mat f))
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩) (a' b c) :
    triangleValue T T' (A := A') (M := M) (C := C)
        (G ≫ (f ⊗ₘ 𝟙 ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩))) a' b c =
      ∑ a, mat f a a' • triangleValue T T' G a b c := by
  obtain ⟨f', hf₁, -, hf₃⟩ := hf
  have h : bendSides (A := A') (M := M) (C := C)
      (G ≫ (f ⊗ₘ 𝟙 ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩))) =
      f' ▷ (⟨C.flip⟩ : VectorCat R n v) ≫ bendSides G := by
    unfold bendSides
    erw [bendLeft_comp_tensorHom hf₁, Category.comp_id]
    exact comp_bendRight _ _ _
  have hm : ∀ p' r, mat (bendSides (A := A') (M := M) (C := C)
      (G ≫ (f ⊗ₘ 𝟙 ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩)))) (p', r) b =
      ∑ p, flipMat (mat f) p' p * mat (bendSides G) (p, r) b := by
    intro p' r
    rw [h, ← hf₃]
    exact RMat.whiskerRight_comp_apply (mat f') _ (mat (bendSides G)) (p', r) b
  calc _ = ∑ p, ∑ r, mat (bendSides G) (p, r) b •
          (wordTransport v T' C.flip r ((flipState v C).symm c) * ∑ p',
            flipMat (mat f) p' p • wordTransport v T A'.flip p' ((flipState v A').symm a')) := by
        simp only [triangleValue, hm, Finset.sum_smul, Finset.mul_sum, Finset.smul_sum,
          mul_smul_comm, smul_smul]
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = _ := by
        simp only [he.sum_flipMat]
        simp only [triangleValue, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
        rw [Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- **A morphism on the middle part passes to its states.** -/
theorem triangleValue_comp_middle (g : (⟨M⟩ : VectorCat R n v) ⟶ ⟨M'⟩)
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩) (a b' c) :
    triangleValue T T' (A := A) (M := M') (C := C)
        (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (g ⊗ₘ 𝟙 (⟨C⟩ : VectorCat R n v))) a b' c =
      ∑ b, mat g b b' • triangleValue T T' G a b c := by
  have h : bendSides (A := A) (M := M') (C := C)
      (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (g ⊗ₘ 𝟙 (⟨C⟩ : VectorCat R n v))) = bendSides G ≫ g := by
    unfold bendSides
    rw [← id_tensorHom]
    erw [bendLeft_comp_tensorHom IsTranspose.id]
    rw [Category.id_comp]
    refine (bendRight_comp_tensorHom (eZ := pairRight v C) (eW := pairRight v C)
      (f := 𝟙 (⟨C⟩ : VectorCat R n v)) (f' := 𝟙 _) ?_ _ _).trans ?_
    · simp
    · simp
  have hm : ∀ p r, mat (bendSides (A := A) (M := M') (C := C)
      (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (g ⊗ₘ 𝟙 (⟨C⟩ : VectorCat R n v)))) (p, r) b' =
      ∑ b, mat (bendSides G) (p, r) b * mat g b b' := fun p r => by
    rw [h]
    exact RMat.comp_apply _ _ _ _
  simp only [triangleValue, hm, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- **A morphism on the last part passes to its states.** -/
theorem triangleValue_comp_last {f : (⟨C⟩ : VectorCat R n v) ⟶ ⟨C'⟩} (hf : IsFlippable f)
    (he : IsEquivariant v (fun x => T' !x) (mat f))
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩) (a b c') :
    triangleValue T T' (A := A) (M := M) (C := C')
        (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (𝟙 (⟨M⟩ : VectorCat R n v) ⊗ₘ f)) a b c' =
      ∑ c, mat f c c' • triangleValue T T' G a b c := by
  obtain ⟨f', -, hf₂, hf₃⟩ := hf
  have h : bendSides (A := A) (M := M) (C := C')
      (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (𝟙 (⟨M⟩ : VectorCat R n v) ⊗ₘ f)) =
      (⟨A.flip⟩ : VectorCat R n v) ◁ f' ≫ bendSides G := by
    unfold bendSides
    rw [← id_tensorHom (⟨A⟩ : VectorCat R n v)]
    erw [bendLeft_comp_tensorHom IsTranspose.id]
    rw [Category.id_comp]
    refine (bendRight_comp_tensorHom hf₂.symm _ _).trans ?_
    rw [Category.comp_id]
  have hm : ∀ p r', mat (bendSides (A := A) (M := M) (C := C')
      (G ≫ (⟨A⟩ : VectorCat R n v) ◁ (𝟙 (⟨M⟩ : VectorCat R n v) ⊗ₘ f))) (p, r') b =
      ∑ r, flipMat (mat f) r' r * mat (bendSides G) (p, r) b := by
    intro p r'
    rw [h, ← hf₃]
    exact RMat.whiskerLeft_comp_apply _ (mat f') (mat (bendSides G)) (p, r') b
  calc _ = ∑ p, ∑ r, mat (bendSides G) (p, r) b •
          ((∑ r', flipMat (mat f) r' r • wordTransport v T' C'.flip r' ((flipState v C').symm c'))
            * wordTransport v T A.flip p ((flipState v A).symm a)) := by
        simp only [triangleValue, hm, Finset.sum_smul, Finset.sum_mul, Finset.smul_sum,
          smul_mul_assoc, smul_smul]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    _ = _ := by
        simp only [he.sum_flipMat]
        simp only [triangleValue, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
        rw [Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Two morphisms to three parts, side by side, the parts sorted. -/
def sortedStack (G₂ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (G₁ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A' (.tensor M' C')⟩) :
    (⟨.unit⟩ : VectorCat R n v) ⟶
      ⟨.tensor (.tensor A A') (.tensor (.tensor M M') (.tensor C C'))⟩ :=
  ((λ_ (𝟙_ (VectorCat R n v))).inv ≫ ((show 𝟙_ (VectorCat R n v) ⟶
        (⟨A⟩ : VectorCat R n v) ⊗ ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩) from G₂) ⊗ₘ
      (show 𝟙_ (VectorCat R n v) ⟶
        (⟨A'⟩ : VectorCat R n v) ⊗ ((⟨M'⟩ : VectorCat R n v) ⊗ ⟨C'⟩) from G₁)) ≫
    tensorδ (⟨A⟩ : VectorCat R n v) ⟨A'⟩ ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩)
      ((⟨M'⟩ : VectorCat R n v) ⊗ ⟨C'⟩)) ≫
  ((⟨A⟩ : VectorCat R n v) ⊗ ⟨A'⟩) ◁ tensorδ (⟨M⟩ : VectorCat R n v) ⟨M'⟩ ⟨C⟩ ⟨C'⟩

/-- The bent sorted stack is the interchange followed by the two bent morphisms. -/
theorem bendSides_sortedStack (G₂ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (G₁ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A' (.tensor M' C')⟩) :
    bendSides (A := .tensor A A') (M := .tensor M M') (C := .tensor C C') (sortedStack G₂ G₁) =
      tensorμ (⟨A.flip⟩ : VectorCat R n v) ⟨A'.flip⟩ ⟨C.flip⟩ ⟨C'.flip⟩ ≫
        (bendSides G₂ ⊗ₘ bendSides G₁) := by
  unfold bendSides sortedStack
  rw [← id_tensorHom]
  erw [bendLeft_comp_tensorHom IsTranspose.id]
  rw [Category.id_comp]
  erw [bendLeft_sorted]
  exact bendRight_sorted _ _ _ _

/-- The entries of the interchange of the middle two of four words. -/
theorem mat_tensorμ_comp_apply {W X Y Z U : Word Bool}
    (f : (vectorBraiding (R := R) n v).val (.tensor (.tensor W Y) (.tensor X Z)) ⟶
      (vectorBraiding n v).val U) (w : ((vectorBraiding (R := R) n v).val W).ι)
    (x : ((vectorBraiding (R := R) n v).val X).ι) (y : ((vectorBraiding (R := R) n v).val Y).ι)
    (z : ((vectorBraiding (R := R) n v).val Z).ι) (o) :
    (mat (tensorμ (⟨W⟩ : VectorCat R n v) ⟨X⟩ ⟨Y⟩ ⟨Z⟩) ≫ f) ((w, x), (y, z)) o =
      ∑ y', ∑ x', ((vectorBraiding (R := R) n v).braid X Y).hom (x, y) (y', x') *
        f ((w, y'), (x', z)) o := by
  have e : mat (tensorμ (⟨W⟩ : VectorCat R n v) ⟨X⟩ ⟨Y⟩ ⟨Z⟩) =
      (α_ _ _ _).hom ≫ (vectorBraiding (R := R) n v).val W ◁ (α_ _ _ _).inv ≫
        (vectorBraiding (R := R) n v).val W ◁
          (((vectorBraiding (R := R) n v).braid X Y).hom ▷ (vectorBraiding n v).val Z) ≫
        (vectorBraiding (R := R) n v).val W ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
    rfl
  rw [e]
  simp only [Category.assoc, RMat.associator_comp_apply, ← whiskerLeft_comp_assoc]
  rw [RMat.whiskerLeft_comp_apply]
  simp only [RMat.associator_inv_comp_apply]
  refine (RMat.sum_tensorObj _).trans (Finset.sum_congr rfl fun y' _ => ?_)
  refine (RMat.sum_tensorObj _).trans (Finset.sum_congr rfl fun x' _ => ?_)
  simp only [RMat.comp_associator_apply, RMat.whiskerRight_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The value of a sorted stack is the product of the values**, the upper factor first. -/
theorem triangleValue_sortedStack (h : ∀ u w, IsExchange v T T' u w)
    (G₂ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (G₁ : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A' (.tensor M' C')⟩) (a b c) :
    triangleValue T T' (A := .tensor A A') (M := .tensor M M') (C := .tensor C C')
        (sortedStack G₂ G₁) a b c =
      triangleValue T T' G₁ a.2 b.2 c.2 * triangleValue T T' G₂ a.1 b.1 c.1 := by
  have hm : ∀ p₂ p₁ r₂ r₁, mat (bendSides (A := .tensor A A') (M := .tensor M M')
      (C := .tensor C C') (sortedStack G₂ G₁)) ((p₂, p₁), (r₂, r₁)) b =
      ∑ r', ∑ p', ((vectorBraiding (R := R) n v).braid A'.flip C.flip).hom (p₁, r₂) (r', p') *
        (mat (bendSides G₂) (p₂, r') b.1 * mat (bendSides G₁) (p', r₁) b.2) := by
    intro p₂ p₁ r₂ r₁
    rw [bendSides_sortedStack]
    refine (mat_tensorμ_comp_apply (W := A.flip) (X := A'.flip) (Y := C.flip) (Z := C'.flip)
      (mat (bendSides G₂ ⊗ₘ bendSides G₁)) p₂ p₁ r₂ r₁ b).trans ?_
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun p' _ => congrArg _ ?_
    exact (congrFun (congrFun (GenBraiding.NatObj.tensorHom_val (bendSides G₂).1
      (bendSides G₁).1) _) _).trans (RMat.kron_apply _ _ _ _)
  set Y₁ := fun p => wordTransport v T A'.flip p ((flipState v A').symm a.2) with hY₁
  set Y₂ := fun p => wordTransport v T A.flip p ((flipState v A).symm a.1) with hY₂
  set X₁ := fun r => wordTransport v T' C'.flip r ((flipState v C').symm c.2) with hX₁
  set X₂ := fun r => wordTransport v T' C.flip r ((flipState v C).symm c.1) with hX₂
  calc triangleValue T T' (A := .tensor A A') (M := .tensor M M') (C := .tensor C C')
        (sortedStack G₂ G₁) a b c
      = ∑ p₂, ∑ p₁, ∑ r₂, ∑ r₁, mat (bendSides (A := .tensor A A') (M := .tensor M M')
          (C := .tensor C C') (sortedStack G₂ G₁)) ((p₂, p₁), (r₂, r₁)) b •
            ((X₁ r₁ * X₂ r₂) * (Y₁ p₁ * Y₂ p₂)) :=
        (RMat.sum_tensorObj _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => RMat.sum_tensorObj _)
    _ = ∑ p₂, ∑ r₁, ∑ r', ∑ p', (mat (bendSides G₂) (p₂, r') b.1 *
          mat (bendSides G₁) (p', r₁) b.2) • (X₁ r₁ * (Y₁ p' * X₂ r') * Y₂ p₂) := by
        have hx : ∀ r' p', Y₁ p' * X₂ r' = ∑ p₁, ∑ r₂,
            ((vectorBraiding (R := R) n v).braid A'.flip C.flip).hom (p₁, r₂) (r', p') •
              (X₂ r₂ * Y₁ p₁) := fun r' p' =>
          (h A'.flip C.flip (r', p') ((flipState v A').symm a.2)
            ((flipState v C).symm c.1)).trans (RMat.sum_tensorObj _)
        simp only [hm, hx, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by congr 1; ring
    _ = _ := by
        simp only [triangleValue, hY₁, hY₂, hX₁, hX₂, Finset.sum_mul, Finset.mul_sum,
          Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        exact Finset.sum_congr rfl fun p₂ _ => (Finset.sum_comm_cycle (s := Finset.univ)).symm

end VectorCat

end SLnSkein
