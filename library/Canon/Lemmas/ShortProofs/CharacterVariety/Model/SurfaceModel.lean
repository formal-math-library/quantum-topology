/-
Functionals on the moduli algebra with classical values.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.OrderedLoops
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.RelatorTranslate
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily

/-!
# Functionals on the moduli algebra with classical values

The ordered loops `b 0, a 0, b 1, a 1, …` of a surface are realised by loop families for the
R-matrix, whose exchanges are the relations of the moduli algebra.  So for a tuple of families of
endomorphisms that commute with all morphisms there is a linear functional on the moduli algebra
with their values on the ordered products of the entries.

* `ShortProofs.CharacterVariety.Model.orderedLoop`: the order of the loops.
* `ShortProofs.CharacterVariety.Model.exists_functional_moduliAlgebra`: the functional.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup Coalgebra ChainFactorization

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {g : ℕ}

/-- The `p`-th of the loops `b 0, a 0, b 1, a 1, …`. -/
def orderedLoop (p : Fin (2 * g)) : SurfaceLoop g :=
  if p.val % 2 = 0 then .b ⟨p.val / 2, by omega⟩ else .a ⟨p.val / 2, by omega⟩

/-- The place of a loop or of its inverse in this order. -/
def loopPosition : SurfaceLoop g → Fin (2 * g)
  | .a i | .aInv i => ⟨2 * i.val + 1, by omega⟩
  | .b i | .bInv i => ⟨2 * i.val, by omega⟩

theorem loopPosition_orderedLoop (p : Fin (2 * g)) : loopPosition (orderedLoop p) = p := by
  unfold orderedLoop
  split_ifs <;> exact Fin.ext (by simp only [loopPosition]; omega)

theorem orderedLoop_mem_positiveLoops (p : Fin (2 * g)) :
    orderedLoop p ∈ ModuliGenerators.positiveLoops g := by
  unfold orderedLoop
  split_ifs
  exacts [⟨_, Or.inr rfl⟩, ⟨_, Or.inl rfl⟩]

theorem loopPosition_div_two (l : SurfaceLoop g) : (loopPosition l).val / 2 = l.handle.val := by
  cases l <;> simp only [loopPosition, SurfaceLoop.handle] <;> omega

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A loop family is `1` on an object with trivial action and degree `0`. -/
theorem IsLoopFamily.eq_one_of_trivial {B : Type*} [Ring B] [Algebra ℂ B]
    {R : RFamily G ℂ q} {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily R X) (V : FreeLusztigRep G ℂ q)
    (hV : ∀ h v, V.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) (hV₀ : V.obj.weight 0 = ⊤) :
    X V = 1 := by
  have := V.property.1; have := V.property.2
  refine matrix_ext_apply fun v => ?_
  let f : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ V := ObjectProperty.homMk
    ⟨LinearMap.toSpanSingleton ℂ V.obj.V v,
      fun h => LinearMap.ext fun c => by
        change (show ℂ from (LusztigRep.trivial G ℂ q).ρ h c) • v =
          V.obj.ρ h ((show ℂ from c) • v)
        rw [hV, smul_smul]
        exact congrArg (· • v) (trivial_rho_apply h c),
      fun x c hc => by
        by_cases hx : x = 0
        · subst hx; rw [hV₀]; exact Submodule.mem_top
        · show (show ℂ from c) • v ∈ _
          rw [show (show ℂ from c) = 0 from (Submodule.mem_bot ℂ).1
            (weight_trivial_eq_bot (G := G) (k := ℂ) (q := q) x hx ▸ hc), zero_smul]
          exact zero_mem _⟩
  have h : EndIntertwines (LinearMap.toSpanSingleton ℂ V.obj.V v)
      (1 : Module.End ℂ ℂ ⊗[ℂ] B) (X V) := by
    have h' := hX.natural f
    rw [hX.unit] at h'
    exact h'
  have key : ∀ (w : V.obj.V) (m : Module.End ℂ V.obj.V ⊗[ℂ] B),
      QuantumDModule.applyVec w m = applyMatrix m w := fun w m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [← key, ← key, show v = LinearMap.toSpanSingleton ℂ V.obj.V v 1 from (one_smul ℂ v).symm,
    ← rTensor_applyₗ_beforeMap B _ (X V), ← h, Algebra.TensorProduct.one_def, afterMap_tmul,
    Algebra.TensorProduct.one_def]
  rfl

variable (D : RibbonDatum G ℂ q)

open ModuliGenerators

/-- A scalar factor and its inverse cancel. -/
theorem sc_inv_mul_cancel {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Type*} [Ring B]
    [Algebra ℂ B] (u : (Module.End ℂ M)ˣ) (y : Module.End ℂ M ⊗[ℂ] B) :
    Slot.sc B u⁻¹.1 * (Slot.sc B u.1 * y) = y := by
  simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.one_def]

section Point

variable {B : Type 1} [Ring B] [Algebra ℂ B]
  (X : Fin (2 * g) → ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B)

/-- The matrix of a loop or an inverse loop. -/
def loopValue : SurfaceLoop g → ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B
  | .a i => X (loopPosition (.a i))
  | .b i => X (loopPosition (.b i))
  | .aInv i => fun V => Ring.inverse (X (loopPosition (.a i)) V)
  | .bInv i => fun V => Ring.inverse (X (loopPosition (.b i)) V)

theorem loopValue_positive {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    loopValue X l = X (loopPosition l) := by
  obtain ⟨i, rfl | rfl⟩ := hl <;> rfl

variable {X} (hX : ∀ p, IsLoopFamily (rFamily D) (X p))
  (hE : ∀ i j : Fin (2 * g), i < j → Exchange (rFamily D) (handleColour i j) (X i) (X j))

include hX in
theorem loopValue_mul_inv (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopValue X l V * loopValue X l.inv V = 1 := by
  have h : ∀ p, IsUnit (X p V) := fun p => (hX p).isUnit (isRMatrixFamily_rFamily D) V
  cases l
  · exact Ring.mul_inverse_cancel _ (h _)
  · exact Ring.mul_inverse_cancel _ (h _)
  · exact Ring.inverse_mul_cancel _ (h _)
  · exact Ring.inverse_mul_cancel _ (h _)

include hX hE in
set_option maxHeartbeats 1600000 in
-- the relations are checked at once
/-- **Loop families in the order of the loops give a map of the moduli algebra.** -/
theorem exists_algHom_moduliAlgebra :
    ∃ φ : moduliAlgebra D g →ₐ[ℂ] B, ∀ l V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix D g l V) = loopValue X l V := by
  classical
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  let Φ : TensorAlgebra ℂ (Space G q g) →ₐ[ℂ] B :=
    TensorAlgebra.lift ℂ (DFinsupp.lsum ℂ fun j : SurfaceLoop g × FreeLusztigRep G ℂ q =>
      entriesOf (loopValue X j.1 j.2))
  have hΦ : ∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ (ModuliGenerators.matrix l V) =
      loopValue X l V := fun l V => by
    have := V.property.1; have := V.property.2
    refine eq_of_entriesOf fun ξ => ?_
    rw [entriesOf_map, ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries,
      LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
    exact DFinsupp.lsum_single (R := ℂ) _ _ _ _
  have hzero : ∀ {M : Type} [AddCommGroup M] [Module ℂ M]
      (t : Module.End ℂ M ⊗[ℂ] TensorAlgebra ℂ (Space G q g))
      (ξ : Module.Dual ℂ (Module.End ℂ M)),
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ t = 0 → Φ (entriesOf t ξ) = 0 := by
    intro M _ _ t ξ ht
    rw [← entriesOf_map, ht, map_zero, LinearMap.zero_apply]
  have hconst : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M),
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ (const g f) = Slot.sc B f := fun f => by
    simp [ModuliGenerators.const]
  have hR : ∀ V W : FreeLusztigRep G ℂ q, (rFamily D V W).1 = rMatrix D V W := fun _ _ => rfl
  have hrel : ∀ r, Relator D g r → Φ r = 0 := fun r hr => by
    cases hr with
    | unit l hl V hV hV₀ ξ =>
      refine hzero _ ξ ?_
      rw [map_sub, map_one, hΦ, loopValue_positive X hl, (hX _).eq_one_of_trivial V hV hV₀,
        sub_self]
    | @naturality l hl V W f ξ =>
      have key : ∀ {U : Type} [AddCommGroup U] [Module ℂ U]
          (F : Module.End ℂ U →ₗ[ℂ] (V.obj.V →ₗ[ℂ] W.obj.V))
          (M : Module.End ℂ U ⊗[ℂ] TensorAlgebra ℂ (Space G q g)),
          Φ (entriesOf (F.rTensor _ M) ξ) =
            entriesOf (F.rTensor B (Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ M)) ξ :=
        fun {U} _ _ F M => by
          induction M using TensorProduct.induction_on with
          | zero => simp
          | tmul e a => simp [entriesOf_tmul]
          | add s t hs ht => simp [hs, ht]
      rw [map_sub, LinearMap.sub_apply, map_sub, key, key, hΦ, hΦ, loopValue_positive X hl,
        sub_eq_zero]
      exact congrArg (fun m => entriesOf m ξ) ((hX _).natural f)
    | fusion l hl V W ξ =>
      refine hzero _ ξ ?_
      rw [map_sub, sub_eq_zero, map_mul, map_mul, map_mul, hconst, hconst, map_leftFactor,
        map_rightFactor, hΦ, hΦ, loopValue_positive X hl]
      refine (hΦ l (ModuliGenerators.tensorObj V W)).trans ?_
      rw [loopValue_positive X hl, ← hR, Ring.inverse_unit]
      have h := (hX (loopPosition l)).fusion V W
      simp only [mul_assoc] at h ⊢
      refine Eq.trans ?_ (congrArg (Slot.sc B ((rFamily D V W)⁻¹).1 * ·) h)
      exact (sc_inv_mul_cancel _ _).symm
    | mulInv l V ξ =>
      refine hzero _ ξ ?_
      rw [map_sub, map_one, map_mul, hΦ, hΦ, loopValue_mul_inv D hX, sub_self]
    | handle i V W ξ =>
      refine hzero _ ξ ?_
      simp only [map_sub, map_mul, hconst, map_leftFactor, map_rightFactor, hΦ]
      rw [sub_eq_zero]
      have h := hE (loopPosition (.b i)) (loopPosition (.a i))
        (Fin.lt_def.2 (by simp [loopPosition])) V W
      have hc : handleColour (loopPosition (SurfaceLoop.b i)).val
          (loopPosition (SurfaceLoop.a i)).val = false :=
        decide_eq_false (by simp only [loopPosition]; omega)
      rw [hc, show crossing (rFamily D) false V W = (flipFamily (rFamily D) V W)⁻¹ from rfl,
        inv_inv] at h
      exact h
    | handles l m hl hm hlt V W ξ =>
      refine hzero _ ξ ?_
      simp only [map_sub, map_mul, hconst, map_leftFactor, map_rightFactor, hΦ]
      rw [sub_eq_zero, loopValue_positive X hl, loopValue_positive X hm, ← hR, Ring.inverse_unit]
      have hl' := loopPosition_div_two l
      have hm' := loopPosition_div_two m
      have hlt' : l.handle.val < m.handle.val := hlt
      have h := hE (loopPosition l) (loopPosition m) (Fin.lt_def.2 (by omega)) V W
      rw [show handleColour (loopPosition l).val (loopPosition m).val = true from
        decide_eq_true (by omega)] at h
      change _ = Slot.sc B (rFamily D V W).1 * _ * Slot.sc B ((rFamily D V W)⁻¹).1 * _ * _ at h
      simp only [mul_assoc] at h ⊢
      rw [h]
      exact sc_inv_mul_cancel _ _
  refine ⟨RingQuot.liftAlgHom ℂ ⟨Φ, ?_⟩, fun l V => ?_⟩
  · rintro _ _ ⟨rfl, r, hr, h, rfl⟩
    rw [map_zero]
    exact hrel _ (relator_tensorAct D hr h)
  · have := V.property.1; have := V.property.2
    refine eq_of_entriesOf fun ξ => ?_
    rw [entriesOf_map, loopMatrix, entriesOf_map]
    refine (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans ?_
    rw [← entriesOf_map, hΦ]

end Point

/-- **Functionals on the moduli algebra with classical values.** -/
theorem exists_functional_moduliAlgebra
    (z : Fin (2 * g) → ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V)
    (hz : ∀ p, ∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'),
      f.hom.1 ∘ₗ z p U = z p U' ∘ₗ f.hom.1) :
    ∃ χ : moduliAlgebra D g →ₗ[ℂ] ℂ, ∀ (W : Fin (2 * g) → FreeLusztigRep G ℂ q)
      (ξ : ∀ p, Module.Dual ℂ (Module.End ℂ (W p).obj.V)),
      χ (List.ofFn fun p => entriesOf (loopMatrix D g (orderedLoop p) (W p)) (ξ p)).prod =
        ∏ p, ξ p (z p (W p)) := by
  obtain ⟨B, _, _, X, hX, hE, hval⟩ :=
    exists_orderedLoops (G := G) (isRMatrixFamily_rFamily D) (2 * g)
  obtain ⟨φ, hφ⟩ := exists_algHom_moduliAlgebra D hX hE
  obtain ⟨χ, hχ⟩ := hval z hz
  refine ⟨χ ∘ₗ φ.toLinearMap, fun W ξ => (congrArg χ ?_).trans (hχ W ξ)⟩
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  rw [Function.comp_apply, ← entriesOf_map, hφ,
    loopValue_positive X (orderedLoop_mem_positiveLoops p), loopPosition_orderedLoop]

end ShortProofs.CharacterVariety.Model

end
