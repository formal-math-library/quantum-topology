/-
The symmetry changing the sign of the parameter, on the category of coloured strands.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ValueGrading
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# The change of the sign of the parameter on coloured strands

Let `n` be odd and let the ring endomorphism `σ` send the parameter `v` to `-v`.  Then `σ` fixes
the weights of crossings, turns and curls, so the morphisms whose entries `σ` multiplies by
`(-1) ^ k` form a grading of the ribbon category of coloured strands.  For three colours a vertex
has degree one.

## Main definitions

* `SLnSkein.signClass σ k`: the morphisms whose entries `σ` multiplies by `(-1) ^ k`.

## Main results

* `SLnSkein.isRibbonGrading_signClass`: these classes form a grading.
* `SLnSkein.signClass_vertexInHom`: a vertex changes the sign.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

namespace RMat

/-- The matrices whose entries an endomorphism multiplies by `(-1) ^ k`. -/
def SignEntries (σ : R →+* R) (k : ℕ) {X Y : RMat R} (f : X ⟶ Y) : Prop :=
  ∀ i j, σ (f i j) = (-1) ^ k * f i j

variable {σ : R →+* R} {X Y Z X' Y' : RMat R}

/-- Fixed entries are entries of degree zero. -/
theorem SignEntries.of_fixed {f : X ⟶ Y} (h : ∀ i j, σ (f i j) = f i j) :
    SignEntries σ 0 f := fun i j => by rw [h i j, pow_zero, one_mul]

/-- The matrix of a map has degree zero. -/
theorem SignEntries.perm (e : X.ι → Y.ι) : SignEntries σ 0 (RMat.perm e : X ⟶ Y) :=
  .of_fixed fun i j => by rw [RMat.perm, apply_ite σ, map_one, map_zero]

/-- An identity has degree zero. -/
theorem SignEntries.id (X : RMat R) : SignEntries σ 0 (𝟙 X) := by
  rw [← perm_id]
  exact .perm _

/-- Degrees add in composites. -/
theorem SignEntries.comp {a b : ℕ} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : SignEntries σ a f)
    (hg : SignEntries σ b g) : SignEntries σ (a + b) (f ≫ g) := fun i k => by
  simp only [comp_apply, map_sum, map_mul, Finset.mul_sum, hf i, hg _ k]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring

/-- Degrees add in tensor products. -/
theorem SignEntries.tensor {a b : ℕ} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : SignEntries σ a f)
    (hg : SignEntries σ b g) : SignEntries σ (a + b) (f ⊗ₘ g) := fun p q => by
  simp only [tensorHom_def', kron_apply, map_mul, hf p.1, hg p.2, pow_add]
  ring

/-- A multiple by a fixed scalar keeps the degree. -/
theorem SignEntries.smul {a : ℕ} {c : R} (hc : σ c = c) {f : X ⟶ Y} (hf : SignEntries σ a f) :
    SignEntries σ a (c • f) := fun i j => by
  simp only [smul_apply, map_mul, hc, hf i]
  ring

/-- A left whiskering of degree zero. -/
theorem SignEntries.whiskerLeft (W : RMat R) {f : X ⟶ Y} (hf : SignEntries σ 0 f) :
    SignEntries σ 0 (W ◁ f) :=
  (SignEntries.id W).tensor hf

/-- A right whiskering of degree zero. -/
theorem SignEntries.whiskerRight {f : X ⟶ Y} (hf : SignEntries σ 0 f) (W : RMat R) :
    SignEntries σ 0 (f ▷ W) :=
  hf.tensor (SignEntries.id W)

/-- The inverse of an isomorphism of degree zero has degree zero. -/
theorem SignEntries.inv {e : X ≅ Y} (he : SignEntries σ 0 e.hom) : SignEntries σ 0 e.inv := by
  let g : Y ⟶ X := fun i j => σ (e.inv i j)
  have h' : e.hom ≫ g = 𝟙 X := RMat.hom_ext fun i j => by
    have hij := congrArg σ ((comp_apply e.hom e.inv i j).symm.trans
      (congrFun (congrFun e.hom_inv_id i) j))
    simp only [map_sum, map_mul, he i, pow_zero, one_mul] at hij
    rw [id_apply, apply_ite σ, map_one, map_zero] at hij
    exact (comp_apply e.hom g i j).trans (hij.trans (id_apply X i j).symm)
  have h : g = e.inv := (cancel_epi e.hom).1 (h'.trans e.hom_inv_id.symm)
  exact .of_fixed fun i j => congrFun (congrFun h i) j

end RMat

open RMat

variable {σ : R →+* R} {v : Rˣ}

/-- The morphisms of coloured strands whose entries `σ` multiplies by `(-1) ^ k`. -/
def signClass (σ : R →+* R) (k : ℕ) : MorphismProperty (VectorCat R n v) :=
  fun _ _ f => SignEntries σ k f.1.1

/-- An even power of the parameter is fixed. -/
theorem map_zpow_of_even (hσ : σ v = -v) {m : ℤ} (hm : Even m) :
    σ ((v ^ m : Rˣ) : R) = ((v ^ m : Rˣ) : R) := by
  have h : Units.map σ.toMonoidHom v = -v := Units.ext hσ
  have h' : Units.map σ.toMonoidHom (v ^ m) = v ^ m := by rw [map_zpow, h, hm.neg_zpow]
  exact congrArg Units.val h'

/-- An even natural power of the parameter is fixed. -/
theorem map_pow_of_even (hσ : σ v = -v) {m : ℕ} (hm : Even m) :
    σ ((v ^ m : Rˣ) : R) = ((v ^ m : Rˣ) : R) := by
  have h := map_zpow_of_even hσ ((Int.even_coe_nat m).2 hm)
  rwa [zpow_natCast] at h

/-- The quantum parameter is fixed. -/
theorem map_qParam (hσ : σ v = -v) (n : ℕ) : σ (qParam n v) = qParam n v :=
  map_pow_of_even hσ ⟨n, two_mul n⟩

/-- The inverse of the quantum parameter is fixed. -/
theorem map_qParam_inv (hσ : σ v = -v) (n : ℕ) :
    σ ↑(qParam n v)⁻¹ = (↑(qParam n v)⁻¹ : R) := by
  rw [qParam, ← zpow_natCast, ← zpow_neg]
  exact map_zpow_of_even hσ (((Int.even_coe_nat _).2 ⟨n, two_mul n⟩).neg)

/-- The scalar of a crossing is fixed. -/
theorem map_inv_sq (hσ : σ v = -v) : σ ↑(v⁻¹ ^ 2) = (↑(v⁻¹ ^ 2) : R) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact map_zpow_of_even hσ ⟨-1, rfl⟩

/-- The positive crossings are fixed. -/
theorem map_rPos (hσ : σ v = -v) (a b c d : Fin n) : σ (rPos v a b c d) = rPos v a b c d := by
  simp only [rPos, posSwap, posStay, map_add, map_sub, map_mul, apply_ite σ, map_zero, map_one,
    map_inv_sq hσ, map_qParam hσ, map_qParam_inv hσ]

/-- The negative crossings are fixed. -/
theorem map_rNeg (hσ : σ v = -v) (a b c d : Fin n) : σ (rNeg v a b c d) = rNeg v a b c d := by
  simp only [rNeg, negSwap, negStay, map_add, map_sub, map_mul, apply_ite σ, map_zero, map_one,
    map_pow_of_even hσ even_two, map_qParam hσ, map_qParam_inv hσ]

/-- The wall constants are fixed for an odd number of colours. -/
theorem map_wallConst (hn : Odd n) (hσ : σ v = -v) (i : Fin n) :
    σ (wallConst v i) = wallConst v i ∧ σ ↑(wallConst v i)⁻¹ = (↑(wallConst v i)⁻¹ : R) := by
  have h : Units.map σ.toMonoidHom (wallConst v i) = wallConst v i := by
    refine Units.ext ?_
    have hv := map_pow_of_even hσ (Nat.Odd.sub_odd hn odd_one)
    simp only [wallConst, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, map_mul, map_pow, map_neg,
      map_qParam hσ] at hv ⊢
    rw [hv]
  exact ⟨congrArg Units.val h, congrArg Units.val ((map_inv (Units.map σ.toMonoidHom) _).trans
    (congrArg (·⁻¹) h))⟩

/-- The constant of a curl is fixed. -/
theorem map_curlConst (hσ : σ v = -v) : σ (curlConst n v) = curlConst n v := by
  simp only [curlConst, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    map_mul, map_pow, map_neg, map_one,
    map_zpow_of_even hσ (even_two_mul ((n : ℤ) ^ 2 - 1))]

/-- The crossings are fixed. -/
theorem signEntries_crossing (hn : Odd n) (hσ : σ v = -v) (x y : Bool) :
    SignEntries σ 0 (crossing (n := n) v x y).hom := .of_fixed fun p q => by
  obtain ⟨hc, -⟩ := map_wallConst hn hσ q.1
  obtain ⟨-, hb⟩ := map_wallConst hn hσ p.2
  simp only [crossing, pairMat, crossWeight]
  split_ifs
  · exact map_rPos hσ _ _ _ _
  · simp only [mixNeg, Units.val_mul, map_mul, hc, hb, map_rNeg hσ]

/-- The turns are fixed. -/
theorem signEntries_turns (hn : Odd n) (hσ : σ v = -v) :
    SignEntries σ 0 (cupMat (n := n) v) ∧ SignEntries σ 0 (capMat (n := n) v) :=
  ⟨.of_fixed fun _ q => by
      simp only [cupMat, apply_ite σ, map_zero, (map_wallConst hn hσ q.1).1],
    .of_fixed fun p _ => by
      simp only [capMat, apply_ite σ, map_zero, (map_wallConst hn hσ p.2).2]⟩

/-- The exchanges of a word and a strand are fixed. -/
theorem signEntries_braidR (hn : Odd n) (hσ : σ v = -v) : ∀ (u : Word Bool) (a : Bool),
    SignEntries σ 0 ((vectorBraiding (R := R) n v).braidR u a).hom
  | .unit, _ => (SignEntries.perm _).comp (SignEntries.perm _)
  | .gen c, a => signEntries_crossing hn hσ c a
  | .tensor l r, a => (SignEntries.perm _).comp
      (((signEntries_braidR hn hσ r a).whiskerLeft _).comp ((SignEntries.perm _).comp
        (((signEntries_braidR hn hσ l a).whiskerRight _).comp (SignEntries.perm _))))

/-- The braidings of words are fixed. -/
theorem signEntries_braid (hn : Odd n) (hσ : σ v = -v) : ∀ u w : Word Bool,
    SignEntries σ 0 ((vectorBraiding (R := R) n v).braid u w).hom
  | _, .unit => (SignEntries.perm _).comp (SignEntries.perm _)
  | u, .gen a => signEntries_braidR hn hσ u a
  | u, .tensor l r => (SignEntries.perm _).comp
      (((signEntries_braid hn hσ u l).whiskerRight _).comp ((SignEntries.perm _).comp
        (((signEntries_braid hn hσ u r).whiskerLeft _).comp (SignEntries.perm _))))

/-- The twists of words are fixed. -/
theorem signEntries_twist (hn : Odd n) (hσ : σ v = -v) : ∀ u : Word Bool,
    SignEntries σ 0 ((vectorBraiding (R := R) n v).twist u).hom
  | .unit => SignEntries.id _
  | .gen _ => (SignEntries.id _).smul (map_curlConst hσ)
  | .tensor l r => (signEntries_braid hn hσ l r).comp ((signEntries_braid hn hσ r l).comp
      ((signEntries_twist hn hσ l).tensor (signEntries_twist hn hσ r)))

/-- The turns of a word are fixed. -/
theorem signClass_pairing (hn : Odd n) (hσ : σ v = -v) : ∀ w : Word Bool,
    signClass σ 0 (@ExactPairing.coevaluation (VectorCat R n v) _ _ ⟨w⟩ ⟨w.dual⟩
        (VectorCat.pairing v w)) ∧
      signClass σ 0 (@ExactPairing.evaluation (VectorCat R n v) _ _ ⟨w⟩ ⟨w.dual⟩
        (VectorCat.pairing v w))
  | .unit =>
    ⟨(SignEntries.perm fun a => (a, PUnit.unit) : SignEntries σ 0 (ρ_ (𝟙_ (RMat R))).inv),
      (SignEntries.perm Prod.fst : SignEntries σ 0 (ρ_ (𝟙_ (RMat R))).hom)⟩
  | .gen _ => signEntries_turns hn hσ
  | .tensor l r => by
    obtain ⟨hl, hl'⟩ := signClass_pairing hn hσ l
    obtain ⟨hr, hr'⟩ := signClass_pairing hn hσ r
    refine ⟨?_, ?_⟩
    · change signClass σ 0 (@ExactPairing.coevaluation (VectorCat R n v) _ _ _ _
        (@ExactPairing.tensor (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
          (VectorCat.pairing v l) (VectorCat.pairing v r)))
      rw [@ExactPairing.tensor_coevaluation (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
        (VectorCat.pairing v l) (VectorCat.pairing v r)]
      simp [monoidalComp]
      exact hl.comp (((SignEntries.perm _).whiskerLeft _).comp
        (((hr.whiskerRight _).whiskerLeft _).comp
          (((SignEntries.perm _).whiskerLeft _).comp (SignEntries.perm _))))
    · change signClass σ 0 (@ExactPairing.evaluation (VectorCat R n v) _ _ _ _
        (@ExactPairing.tensor (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
          (VectorCat.pairing v l) (VectorCat.pairing v r)))
      rw [@ExactPairing.tensor_evaluation (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
        (VectorCat.pairing v l) (VectorCat.pairing v r)]
      simp [monoidalComp]
      exact (SignEntries.perm _).comp (((SignEntries.perm _).whiskerLeft _).comp
        (((hl'.whiskerRight _).whiskerLeft _).comp
          (((SignEntries.perm _).whiskerLeft _).comp hr')))

/-- **The classes of the symmetry form a grading** of the category of coloured strands. -/
theorem isRibbonGrading_signClass (hn : Odd n) (hσ : σ v = -v) :
    TangleB.RibbonCat.IsRibbonGrading (VectorCat.twist R n v)
      (signClass (n := n) (v := v) σ) where
  eqToHom_mem {X Y} e := by
    subst e
    exact SignEntries.id _
  comp hf hg := hf.comp hg
  tensor {a b X Y X' Y' f g} hf hg := by
    change SignEntries σ (a + b) (f.1 ⊗ₘ g.1).1
    rw [GenBraiding.NatObj.tensorHom_val]
    exact hf.tensor hg
  zero a X Y := fun i j => by
    change σ (0 : R) = (-1) ^ a * 0
    rw [map_zero, mul_zero]
  add {a X Y f g} hf hg := fun i j => by
    change σ (f.1.1 i j + g.1.1 i j) = (-1) ^ a * (f.1.1 i j + g.1.1 i j)
    rw [map_add, hf i j, hg i j, mul_add]
  associator _ _ _ := ⟨SignEntries.perm _, SignEntries.perm _⟩
  leftUnitor _ := ⟨SignEntries.perm _, SignEntries.perm _⟩
  rightUnitor _ := ⟨SignEntries.perm _, SignEntries.perm _⟩
  braiding X Y := ⟨signEntries_braid hn hσ X.word Y.word,
    (signEntries_braid hn hσ X.word Y.word).inv⟩
  pairing X := signClass_pairing hn hσ X.word
  twist X := ⟨signEntries_twist hn hσ X.word, (signEntries_twist hn hσ X.word).inv⟩

/-- The weight of a vertex of three strands changes the sign. -/
theorem map_vertexOut (hσ : σ v = -v) (w : Fin 3 → Fin 3) :
    σ (vertexOut v w) = -vertexOut v w := by
  have hc : σ ↑(vertexConst 3 v) = -(↑(vertexConst 3 v) : R) := by
    have h : Units.map σ.toMonoidHom v = -v := Units.ext hσ
    have h' : Units.map σ.toMonoidHom (vertexConst 3 v) = -vertexConst 3 v := by
      rw [vertexConst, map_zpow, h]
      exact Odd.neg_zpow (by decide) v
    exact congrArg Units.val h'
  simp only [vertexOut, QuantumGroup.FRT.signCoeff, map_mul, map_pow, map_neg, apply_ite σ,
    map_zero, map_qParam hσ, map_qParam_inv hσ, hc, neg_mul]

/-- The weight of a sink of three strands changes the sign. -/
theorem map_vertexIn (hσ : σ v = -v) (w : Fin 3 → Fin 3) :
    σ (vertexIn v w) = -vertexIn v w := by
  simp only [vertexIn, map_mul, map_prod, (map_wallConst (n := 3) (by decide) hσ _).1,
    map_vertexOut hσ, mul_neg]

/-- **A sink of three strands changes the sign.** -/
theorem signClass_vertexInHom (hσ : σ v = -v) (x : Bool) :
    signClass σ 1 (VectorCat.vertexInHom (n := 3) v x) := fun p _ => by
  change σ (vertexIn v (powStates v x 3 p)) = (-1) ^ 1 * vertexIn v (powStates v x 3 p)
  rw [pow_one, neg_one_mul, map_vertexIn hσ]

end SLnSkein
