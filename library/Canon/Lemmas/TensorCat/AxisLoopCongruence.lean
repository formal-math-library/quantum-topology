/-
The congruence subgroup theorem for a modular category, from rotation operators on tensor
powers.
-/
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.ModularCongruence

/-!
# The kernel of the projective modular representation and loops around two axes

For a modular category over an algebraically closed field of characteristic zero, with `N` the
order of the diagonal matrix of the twists, this file reduces the inclusion
`Γ(N) ≤ ker (modularRep k θ)` to graphical statements about loops around an axis strand
(`Pivotal.leftAxisLoop`, `Pivotal.rightAxisLoop`) on a family of objects `P a m` (in use: the
tensor powers of the simple objects).

* `TensorCat.IsPremodular.endScalar_ribbonTrace_comp_encircleLeft_eq_sum`: for the loop `Ω'_Y`
  coloured `Y` around `Z`, closed on the left,
  `tr (g ≫ Ω'_Y) = ∑ a, s_{Y,a} * Tr (g | Hom(a, Z))`.
* `TensorCat.IsPremodular.sum_sMatrix_mul_trace_leftAxisLoop`: for `g : L ⊗ P ⟶ P ⊗ L` and
  classes `b`, `i` of simple objects, the traces of the loop of `L` around `b` and of the loop of
  `P` around `i` on the multiplicity spaces are exchanged by the S-matrix:
  `∑ c, s_{i,c} * Tr (loop of L around b | Hom(c, b ⊗ P)) =
    ∑ c, Tr (loop of P around i | Hom(c, L ⊗ i)) * s_{c,b}`.
* `TensorCat.rightComp_pow`: composition with a power is a power of composition.
* `TensorCat.rightComp_app_tensor_comp_inv_app_whiskerRight`,
  `TensorCat.rightComp_app_tensor_comp_whiskerLeft_inv_app`: on morphisms from a simple object
  into `B ⊗ P` (or `L ⊗ B`), `B` simple, the full turn of `P` around `B` is the ratio of the
  twists.
* `TensorCat.IsModular.exists_trace_families_of_axisLoops`: the matrices of traces required by
  `TensorCat.IsModular.Gamma_le_ker_modularRep_of_trace_families` are the traces of the powers
  of the rotation operators on the multiplicity spaces; the S-matrix intertwines them by
  `TensorCat.IsPremodular.sum_sMatrix_mul_trace_leftAxisLoop`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Trace

open CategoryTheory.Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The trace of an endomorphism encircled on the left.** In a pre-modular category over an
algebraically closed field, the trace of an endomorphism `g` of `Z` followed by the loop
coloured `Y` around `Z`, closed on the left, is the sum, over the classes `a` of simple objects,
of `s_{Y,a}` times the trace of the linear map `f ↦ f ≫ g` on `Hom(a, Z)`. -/
theorem IsPremodular.endScalar_ribbonTrace_comp_encircleLeft_eq_sum {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsPremodular k θ) (Y : C) {Z : C} (g : Z ⟶ Z) :
    endScalar k (ribbonTrace θ
        (g ≫ @Pivotal.encircleLeft C _ _ _ Y Yᘁ _ (twistedPairing θ Y) Z)) =
      ∑ a : SimpleClass C, endScalar k (sPairing θ Y a.out) *
        LinearMap.trace k (a.out ⟶ Z) (Linear.rightComp k a.out g) := by
  obtain ⟨tr, htr, hcyc, -, -, -⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) Z
  let _ := twistedPairing θ Y
  have key := D.trace_comp_eq_sum_trace_rightComp SimpleClass.homOrthogonal_out
    (fun a f => (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k a.out) f).imp
      fun _ h => h.symm) SimpleClass.id_out_ne_zero tr hcyc (Pivotal.encircleLeft Y Yᘁ)
    (fun A B f => Pivotal.encircleLeft_naturality Y Yᘁ f) g
  rw [htr, ← Pivotal.encircleLeft_naturality] at key
  rw [key]
  exact Finset.sum_congr rfl fun a _ => by rw [htr, hC.2.ribbonTrace_encircleLeft]

/-- **The S-matrix exchanges the loops around two axes.** In a pre-modular category over an
algebraically closed field let `g : L ⊗ P ⟶ P ⊗ L`, and let `b`, `i` be classes of simple
objects.  The sum over the classes `c` of `s_{i,c}` times the trace of the loop of `L` around
the axis `b` on `Hom(c, b ⊗ P)` equals the sum over `c` of the trace of the loop of `P` around
the axis `i` on `Hom(c, L ⊗ i)` times `s_{c,b}`. -/
theorem IsPremodular.sum_sMatrix_mul_trace_leftAxisLoop {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsPremodular k θ) (b i : SimpleClass C) {L P : C} (g : L ⊗ P ⟶ P ⊗ L) :
    ∑ c : SimpleClass C, sMatrix k θ i c *
        LinearMap.trace k (c.out ⟶ b.out ⊗ P) (Linear.rightComp k c.out
          (@Pivotal.leftAxisLoop C _ _ _ b.out P L Lᘁ _ (twistedPairing θ L) g)) =
      ∑ c : SimpleClass C,
        LinearMap.trace k (c.out ⟶ L ⊗ i.out) (Linear.rightComp k c.out
          (@Pivotal.rightAxisLoop C _ _ _ i.out L P Pᘁ _ (twistedPairing θ P) g)) *
        sMatrix k θ c b := by
  have h1 := hC.endScalar_ribbonTrace_comp_encircle_eq_sum k i.out
    (@Pivotal.leftAxisLoop C _ _ _ b.out P L Lᘁ _ (twistedPairing θ L) g)
  have h2 := hC.endScalar_ribbonTrace_comp_encircleLeft_eq_sum k b.out
    (@Pivotal.rightAxisLoop C _ _ _ i.out L P Pᘁ _ (twistedPairing θ P) g)
  rw [hC.2.ribbonTrace_leftAxisLoop_comp_encircle, h2] at h1
  calc
    _ = ∑ a : SimpleClass C, endScalar k (sPairing θ a.out i.out) *
          LinearMap.trace k (a.out ⟶ b.out ⊗ P) (Linear.rightComp k a.out
            (@Pivotal.leftAxisLoop C _ _ _ b.out P L Lᘁ _ (twistedPairing θ L) g)) :=
      Finset.sum_congr rfl fun c _ => by rw [sMatrix, sPairing_symm]
    _ = _ := h1.symm
    _ = _ := Finset.sum_congr rfl fun c _ => by rw [sMatrix, sPairing_symm, mul_comm]

end Trace

section Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Composition with a power of an endomorphism is the power of composition with it. -/
theorem rightComp_pow (X : C) {Z : C} (f : End Z) (n : ℕ) :
    Linear.rightComp k X (f ^ n) = (Linear.rightComp k X f : Module.End k (X ⟶ Z)) ^ n := by
  induction n with
  | zero =>
    ext g
    simp [End.one_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext g
    simp [End.mul_def]

/-- The inverse twist of an object whose endomorphism ring is `k` is the multiple of the identity
by the inverse of its scalar. -/
theorem inv_app_eq_inv_twistScalar_smul_id (θ : 𝟭 C ≅ 𝟭 C) {B : C}
    (hB : Function.Bijective (algebraMap k (End B))) :
    (θ.inv.app B : B ⟶ B) = (twistScalar k θ B)⁻¹ • 𝟙 B := by
  have h1 : twistScalar k θ B • (θ.inv.app B : B ⟶ B) = 𝟙 B := by
    have h3 : (θ.hom.app B : B ⟶ B) ≫ θ.inv.app B = 𝟙 B := θ.hom_inv_id_app B
    rw [← twistScalar_smul_id k θ hB, Linear.smul_comp] at h3
    exact ((congrArg (fun f => twistScalar k θ B • f) (Category.id_comp _)).symm.trans h3)
  rw [← h1, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ hB), one_smul]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- On morphisms from `X` to `B ⊗ P`, with `X` and `B` objects whose endomorphism rings are `k`,
composition with the twist of `B ⊗ P` followed by the inverse twist of `B` is multiplication by
the ratio of the twists of `X` and `B`. -/
theorem rightComp_app_tensor_comp_inv_app_whiskerRight (θ : 𝟭 C ≅ 𝟭 C) {X B : C}
    (hX : Function.Bijective (algebraMap k (End X)))
    (hB : Function.Bijective (algebraMap k (End B))) (P : C) :
    Linear.rightComp k X (θ.hom.app (B ⊗ P) ≫ θ.inv.app B ▷ P) =
      (twistScalar k θ X / twistScalar k θ B) • (1 : Module.End k (X ⟶ B ⊗ P)) := by
  ext f
  have hnat : f ≫ θ.hom.app (B ⊗ P) = θ.hom.app X ≫ f := θ.hom.naturality f
  change f ≫ θ.hom.app (B ⊗ P) ≫ θ.inv.app B ▷ P = _
  rw [← Category.assoc, hnat, ← twistScalar_smul_id k θ hX,
    inv_app_eq_inv_twistScalar_smul_id k θ hB]
  simp [div_eq_mul_inv, smul_smul, MonoidalLinear.smul_whiskerRight]
  rw [mul_comm]

/-- On morphisms from `X` to `L ⊗ B`, with `X` and `B` objects whose endomorphism rings are `k`,
composition with the twist of `L ⊗ B` followed by the inverse twist of `B` is multiplication by
the ratio of the twists of `X` and `B`. -/
theorem rightComp_app_tensor_comp_whiskerLeft_inv_app (θ : 𝟭 C ≅ 𝟭 C) {X B : C}
    (hX : Function.Bijective (algebraMap k (End X)))
    (hB : Function.Bijective (algebraMap k (End B))) (L : C) :
    Linear.rightComp k X (θ.hom.app (L ⊗ B) ≫ L ◁ θ.inv.app B) =
      (twistScalar k θ X / twistScalar k θ B) • (1 : Module.End k (X ⟶ L ⊗ B)) := by
  ext f
  have hnat : f ≫ θ.hom.app (L ⊗ B) = θ.hom.app X ≫ f := θ.hom.naturality f
  change f ≫ θ.hom.app (L ⊗ B) ≫ L ◁ θ.inv.app B = _
  rw [← Category.assoc, hnat, ← twistScalar_smul_id k θ hX,
    inv_app_eq_inv_twistScalar_smul_id k θ hB]
  simp [div_eq_mul_inv, smul_smul, MonoidalLinear.whiskerLeft_smul]
  rw [mul_comm]

end Scalar

section Main

open Matrix MatrixGroups

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- **The two families of traces of rotation operators.**  In a modular category over an
algebraically closed field suppose that for every class `a` of simple objects there are objects
`P a m` with `P a 1` isomorphic to `a`, morphisms `g a l m : P a l ⊗ P a m ⟶ P a m ⊗ P a l`, and
endomorphisms `EL a m X` of `X ⊗ P a m` and `ER a l A` of `P a l ⊗ A` such that, for
`l, m ≥ 1`, the loop of `P a l` around the axis `X` through `g a l m` is the `l`-th power of
`EL a m X`, the loop of `P a m` around the axis `A` through `g a l m` is the `m`-th power of
`ER a l A`, and the `m`-th power of `EL a m X` and the `l`-th power of `ER a l A` are full
turns: the twist of the tensor product followed by the inverse twist of the axis.  Then there
are matrices `ΘL a m l` and `ΘR a l m`, indexed by the classes, whose entries are the traces of
the `l`-th and `m`-th powers of endomorphisms of finite-dimensional spaces, the `m`-th and
`l`-th powers of these endomorphisms being the ratios of twists, such that the S-matrix
intertwines them, `S * ΘL a m l = ΘR a l m * S` for `l, m ≥ 1`, and `ΘL a 1 0` is the fusion
matrix of `a`. -/
theorem IsModular.exists_trace_families_of_axisLoops {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (P : SimpleClass C → ℕ → C)
    (g : ∀ (a : SimpleClass C) (l m : ℕ), P a l ⊗ P a m ⟶ P a m ⊗ P a l)
    (EL : ∀ (a : SimpleClass C) (m : ℕ) (X : C), End (X ⊗ P a m))
    (ER : ∀ (a : SimpleClass C) (l : ℕ) (A : C), End (P a l ⊗ A))
    (hP : ∀ a, Nonempty (P a 1 ≅ a.out))
    (hL : ∀ a l m X, 1 ≤ l → 1 ≤ m →
      @Pivotal.leftAxisLoop C _ _ _ X (P a m) (P a l) (P a l)ᘁ _ (twistedPairing θ (P a l))
        (g a l m) = EL a m X ^ l)
    (hR : ∀ a l m A, 1 ≤ l → 1 ≤ m →
      @Pivotal.rightAxisLoop C _ _ _ A (P a l) (P a m) (P a m)ᘁ _ (twistedPairing θ (P a m))
        (g a l m) = ER a l A ^ m)
    (hLm : ∀ a m X, 1 ≤ m → EL a m X ^ m = θ.hom.app (X ⊗ P a m) ≫ θ.inv.app X ▷ P a m)
    (hRl : ∀ a l A, 1 ≤ l → ER a l A ^ l = θ.hom.app (P a l ⊗ A) ≫ P a l ◁ θ.inv.app A) :
    ∃ ΘL ΘR : SimpleClass C → ℕ → ℕ → Matrix (SimpleClass C) (SimpleClass C) k,
      (∀ a m x b, 1 ≤ m → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
        (_ : Module.Finite k V) (E : Module.End k V),
        E ^ m = (twistScalar k θ x.out / twistScalar k θ b.out) • (1 : Module.End k V) ∧
          ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l)) ∧
      (∀ a l i x, 1 ≤ l → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
        (_ : Module.Finite k V) (E : Module.End k V),
        E ^ l = (twistScalar k θ x.out / twistScalar k θ i.out) • (1 : Module.End k V) ∧
          ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m)) ∧
      (∀ a m l, 1 ≤ m → 1 ≤ l → sMatrix k θ * ΘL a m l = ΘR a l m * sMatrix k θ) ∧
      ∀ a x b, ΘL a 1 0 x b = (fusionCoeff k a.out b.out x.out : k) := by
  have := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hend : ∀ x : SimpleClass C, Function.Bijective (algebraMap k (End x.out)) :=
    fun x => IsLocallyFinite.bijective_algebraMap_end k x.out
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  refine ⟨fun a m l => Matrix.of fun x b => LinearMap.trace k (x.out ⟶ b.out ⊗ P a m)
      ((Linear.rightComp k x.out (EL a m b.out) : Module.End k (x.out ⟶ b.out ⊗ P a m)) ^ l),
    fun a l m => Matrix.of fun i x => LinearMap.trace k (x.out ⟶ P a l ⊗ i.out)
      ((Linear.rightComp k x.out (ER a l i.out) : Module.End k (x.out ⟶ P a l ⊗ i.out)) ^ m),
    ?_, ?_, ?_, ?_⟩
  · intro a m x b hm
    refine ⟨(x.out ⟶ b.out ⊗ P a m), inferInstance, inferInstance, hfin _ _,
      Linear.rightComp k x.out (EL a m b.out), ?_, fun l => rfl⟩
    rw [← rightComp_pow, hLm a m b.out hm]
    exact rightComp_app_tensor_comp_inv_app_whiskerRight k θ (hend x) (hend b) _
  · intro a l i x hl
    refine ⟨(x.out ⟶ P a l ⊗ i.out), inferInstance, inferInstance, hfin _ _,
      Linear.rightComp k x.out (ER a l i.out), ?_, fun m => rfl⟩
    rw [← rightComp_pow, hRl a l i.out hl]
    exact rightComp_app_tensor_comp_whiskerLeft_inv_app k θ (hend x) (hend i) _
  · intro a m l hm hl
    dsimp only
    ext i b
    have key := h.1.sum_sMatrix_mul_trace_leftAxisLoop k b i (g a l m)
    rw [hL a l m b.out hl hm, hR a l m i.out hl hm] at key
    simp only [rightComp_pow] at key
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact key
  · intro a x b
    have := hfin x.out (b.out ⊗ P a 1)
    obtain ⟨e⟩ := hP a
    dsimp only
    rw [Matrix.of_apply, pow_zero, LinearMap.trace_one]
    congr 1
    exact (fusionCoeff_congr k (Iso.refl b.out) e (Iso.refl x.out)).trans
      (fusionCoeff_comm k b.out a.out x.out)

end Main

end TensorCat
