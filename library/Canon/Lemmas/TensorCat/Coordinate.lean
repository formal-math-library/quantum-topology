import Canon.TensorCat.Coordinate
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Coordinates of a monoidal functor to modules: first properties

Lemmas on the comparison isomorphism `TensorCat.tensorPowEquiv F X k : F (X^{⊗k}) ≃ (F X)^{⊗k}` of
a monoidal functor `F` to modules, and on the coordinates
`TensorCat.coordinate F φ : F M ≃ (F X)^{⊗k}` at an isomorphism `φ : X^{⊗k} ≅ M`.

* `TensorCat.consEquiv_tmul_tprod`: the helper `consEquiv` on pure tensors.
* `TensorCat.tensorPowEquiv_zero_ε`, `TensorCat.tensorPowEquiv_succ_μ`: the values of
  `tensorPowEquiv` on the images of the structure maps `ε` and `μ` of `F`.
* `TensorCat.tensorPowEquiv_naturality`: a monoidal natural transformation `τ : F ⟶ G` is carried
  to the tensor power `(τ_X)^{⊗k}`.
* `TensorCat.tensorPowEquiv_map_gen`: for a braided functor, braiding the factors `i`, `i + 1`
  of `X^{⊗(n+1)}` becomes the transposition of the tensor factors `i`, `i + 1`.
* `TensorCat.coordinate_map`, `TensorCat.coordinate_trans`: the functor moves coordinates along
  isomorphisms, `(F d a)(d ∘ φ) = a(φ)`.
* `TensorCat.coordinate_naturality`: a monoidal natural transformation `τ : F ⟶ G` acts on
  coordinates by the tensor power `(τ_X)^{⊗k}`.
* `TensorCat.coordinate_gen`: for a braided functor, the coordinates at `φ` and at `φ` preceded by
  the braiding of the factors `i`, `i + 1` differ by the transposition of these tensor factors.
* `TensorCat.eq_coordinate_of_map`: the coordinates are the only family of maps with the rule
  `(F d a)(d ∘ φ) = a(φ)` that restricts to the comparison isomorphism at the identity.
* `TensorCat.coordinate_tensorIso`: the coordinate of `μ (a ⊗ b)` at the labeling `φ ⊗ ψ` of
  `M ⊗ N` is the concatenation of the coordinates of `a` at `φ` and of `b` at `ψ`; here
  `TensorCat.tensorPowAdd X k l : X^{⊗(l+k)} ≅ X^{⊗k} ⊗ X^{⊗l}` and
  `TensorCat.appendEquiv R A k l : A^{⊗k} ⊗ A^{⊗l} ≃ A^{⊗(l+k)}`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w v u v' u'

section Module

variable (R : Type u) [CommSemiring R] (A : Type v) [AddCommMonoid A] [Module R A]

/-- On pure tensors, `consEquiv` puts the new factor in front:
`a ⊗ (a₁ ⊗ ⋯ ⊗ a_k) ↦ a ⊗ a₁ ⊗ ⋯ ⊗ a_k`. -/
theorem consEquiv_tmul_tprod (k : ℕ) (a : A) (f : Fin k → A) :
    consEquiv R A k (a ⊗ₜ[R] PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R (Fin.cons a f) := by
  simp only [consEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rw [PiTensorProduct.subsingletonEquiv_symm_apply']
  have h := TensorPower.tprod_mul_tprod R (fun _ : Fin 1 => a) f
  rw [TensorPower.gMul_def] at h
  rw [h, TensorPower.cast_tprod]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.append, Fin.addCases]
  · simp only [Function.comp_apply, Fin.cons_succ]
    have : Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j := by
      ext; simp [Nat.add_comm]
    rw [this, Fin.append_right]

/-- The inverse of `consEquiv` splits off the factor of index `0` of a pure tensor. -/
theorem consEquiv_symm_tprod (k : ℕ) (f : Fin (k + 1) → A) :
    (consEquiv R A k).symm (PiTensorProduct.tprod R f) =
      f 0 ⊗ₜ[R] PiTensorProduct.tprod R (Fin.tail f) := by
  rw [LinearEquiv.symm_apply_eq, consEquiv_tmul_tprod, Fin.cons_self_tail]

variable {R A} {B : Type v} [AddCommMonoid B] [Module R B]

/-- `consEquiv` is natural in the module: `f^{⊗(k+1)}` corresponds to `f ⊗ f^{⊗k}`. -/
theorem map_consEquiv (f : A →ₗ[R] B) (k : ℕ) (t : A ⊗[R] (⨂[R]^k A)) :
    PiTensorProduct.map (fun _ => f) (consEquiv R A k t) =
      consEquiv R B k (TensorProduct.map f (PiTensorProduct.map (fun _ => f)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
    induction s using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul_tprod r g =>
      simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.map_tmul,
        consEquiv_tmul_tprod, PiTensorProduct.map_tprod]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Exchanging the two factors that were added last by `consEquiv` is the transposition of the
indices `0` and `1`. -/
theorem reindex_swap_consEquiv_consEquiv (k : ℕ) (a b : A) (t : ⨂[R]^k A) :
    PiTensorProduct.reindex R (fun _ : Fin (k + 2) => A) (Equiv.swap 0 1)
        (consEquiv R A (k + 1) (a ⊗ₜ[R] consEquiv R A k (b ⊗ₜ[R] t))) =
      consEquiv R A (k + 1) (b ⊗ₜ[R] consEquiv R A k (a ⊗ₜ[R] t)) := by
  induction t using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul_tprod r g =>
    simp only [TensorProduct.tmul_smul, map_smul, consEquiv_tmul_tprod]
    rw [PiTensorProduct.reindex_tprod]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun m => ?_) j
      · simp
      · have h0 : (m.succ.succ : Fin (k + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h1 : (m.succ.succ : Fin (k + 2)) ≠ 1 := by
          intro h
          have := congrArg Fin.val h
          simp at this
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- A transposition of the old factors commutes with `consEquiv`, the indices moving up by
one. -/
theorem consEquiv_reindex_swap (k : ℕ) (x y : Fin k) (a : A) (t : ⨂[R]^k A) :
    consEquiv R A k (a ⊗ₜ[R] PiTensorProduct.reindex R (fun _ : Fin k => A) (Equiv.swap x y) t) =
      PiTensorProduct.reindex R (fun _ : Fin (k + 1) => A) (Equiv.swap x.succ y.succ)
        (consEquiv R A k (a ⊗ₜ[R] t)) := by
  induction t using PiTensorProduct.induction_on with
  | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
  | smul_tprod r g =>
    simp only [TensorProduct.tmul_smul, map_smul, consEquiv_tmul_tprod]
    rw [PiTensorProduct.reindex_tprod, consEquiv_tmul_tprod, PiTensorProduct.reindex_tprod]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : (0 : Fin (k + 1)) ≠ x.succ := (Fin.succ_ne_zero _).symm
      have h1 : (0 : Fin (k + 1)) ≠ y.succ := (Fin.succ_ne_zero _).symm
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    · have h : Equiv.swap x.succ y.succ j.succ = (Equiv.swap x y j).succ :=
        (Fin.succ_injective k).swap_apply x y j
      simp [h]

end Module

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.LaxBraided]

open Functor.LaxMonoidal

/-- A braided functor carries the braiding of the first two factors of `X ⊗ (X ⊗ Y)` to the
braiding of the first two factors of `F X ⊗ (F X ⊗ F Y)`. -/
theorem map_braidFirst (X Y : C) :
    F.obj X ◁ μ F X Y ≫ μ F X (X ⊗ Y) ≫ F.map (BraidRep.braidFirst X Y).hom =
      (BraidRep.braidFirst (F.obj X) (F.obj Y)).hom ≫ F.obj X ◁ μ F X Y ≫ μ F X (X ⊗ Y) := by
  simp only [BraidRep.braidFirst_hom, Functor.map_comp, Category.assoc]
  rw [associativity_inv_assoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
    Functor.LaxBraided.braided, comp_whiskerRight_assoc, associativity]

end Braided

section ModuleCat

variable {R : Type u} [CommRing R] (A B : ModuleCat.{u} R)

/-- In the category of modules, the braiding of the first two factors of `A ⊗ (A ⊗ B)` sends
`a ⊗ (b ⊗ p)` to `b ⊗ (a ⊗ p)`. -/
theorem braidFirst_apply (a b : A) (p : B) :
    (BraidRep.braidFirst A B).hom.hom (a ⊗ₜ[R] (b ⊗ₜ[R] p)) = b ⊗ₜ[R] (a ⊗ₜ[R] p) := by
  rw [BraidRep.braidFirst_hom]
  rfl

end ModuleCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]
variable (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (X : C)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit maps `ε : R ⟶ F 𝟙` and `η : F 𝟙 ⟶ R` of a monoidal functor to modules are inverse
to each other, on elements. -/
theorem η_ε_apply (r : R) : (η F).hom ((ε F).hom r) = r :=
  congrArg (fun f => f.hom r) (Functor.Monoidal.ε_η F)

/-- See `η_ε_apply`; the other composite. -/
theorem ε_η_apply (x : F.obj (𝟙_ C)) : (ε F).hom ((η F).hom x) = x :=
  congrArg (fun f => f.hom x) (Functor.Monoidal.η_ε F)

/-- The tensor comparison maps `μ` and `δ` of a monoidal functor to modules are inverse to each
other, on elements. -/
theorem δ_μ_apply (Y Z : C) (t : F.obj Y ⊗[R] F.obj Z) : (δ F Y Z).hom ((μ F Y Z).hom t) = t :=
  congrArg (fun f => f.hom t) (Functor.Monoidal.μ_δ F Y Z)

/-- See `δ_μ_apply`; the other composite. -/
theorem μ_δ_apply (Y Z : C) (x : F.obj (Y ⊗ Z)) : (μ F Y Z).hom ((δ F Y Z).hom x) = x :=
  congrArg (fun f => f.hom x) (Functor.Monoidal.δ_μ F Y Z)

/-- Unfolding of `tensorPowEquiv` at `k = 0`. -/
theorem tensorPowEquiv_zero_apply (x : F.obj (𝟙_ C)) :
    tensorPowEquiv F X 0 x = (PiTensorProduct.isEmptyEquiv (Fin 0)).symm ((η F).hom x) := rfl

/-- Unfolding of `tensorPowEquiv` at `k + 1`. -/
theorem tensorPowEquiv_succ_apply (k : ℕ) (x : F.obj (X ⊗ BraidRep.tensorPow X k)) :
    tensorPowEquiv F X (k + 1) x = consEquiv R (F.obj X) k
      (TensorProduct.map LinearMap.id (tensorPowEquiv F X k).toLinearMap
        ((δ F X (BraidRep.tensorPow X k)).hom x)) := rfl

/-- For `k = 0` the comparison isomorphism sends the image `ε r` of a scalar to `r` times the
empty tensor. -/
theorem tensorPowEquiv_zero_ε (r : R) :
    tensorPowEquiv F X 0 ((ε F).hom r) = r • PiTensorProduct.tprod R isEmptyElim := by
  rw [tensorPowEquiv_zero_apply, η_ε_apply]
  rfl

/-- The comparison isomorphism for `k + 1` on `μ (a ⊗ b)`: apply the one for `k` to `b` and put
`a` in front. -/
theorem tensorPowEquiv_succ_μ (k : ℕ) (a : F.obj X) (b : F.obj (BraidRep.tensorPow X k)) :
    tensorPowEquiv F X (k + 1) ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b)) =
      consEquiv R (F.obj X) k (a ⊗ₜ[R] tensorPowEquiv F X k b) := by
  rw [tensorPowEquiv_succ_apply, δ_μ_apply]
  rfl

/-- Every element of `F (X ⊗ X^{⊗k})` is the image under `μ` of a tensor. -/
theorem exists_μ_eq (Y Z : C) (x : F.obj (Y ⊗ Z)) :
    ∃ t : F.obj Y ⊗[R] F.obj Z, (μ F Y Z).hom t = x :=
  ⟨(δ F Y Z).hom x, μ_δ_apply F Y Z x⟩

/-- Two steps of the recursion of `tensorPowEquiv` at once. -/
theorem tensorPowEquiv_succ_succ_μ (k : ℕ) (a b : F.obj X) (p : F.obj (BraidRep.tensorPow X k)) :
    tensorPowEquiv F X (k + 2) ((μ F X (X ⊗ BraidRep.tensorPow X k)).hom
        (a ⊗ₜ[R] (μ F X (BraidRep.tensorPow X k)).hom (b ⊗ₜ[R] p))) =
      consEquiv R (F.obj X) (k + 1) (a ⊗ₜ[R] consEquiv R (F.obj X) k
        (b ⊗ₜ[R] tensorPowEquiv F X k p)) :=
  (tensorPowEquiv_succ_μ F X (k + 1) a ((μ F X (BraidRep.tensorPow X k)).hom (b ⊗ₜ[R] p))).trans
    (congrArg (fun z => consEquiv R (F.obj X) (k + 1) (a ⊗ₜ[R] z)) (tensorPowEquiv_succ_μ F X k b p))

/-- `F` of a left whiskering, on `μ (a ⊗ q)`. -/
theorem map_whiskerLeft_μ_apply {Y Z : C} (g : Y ⟶ Z) (a : F.obj X) (q : F.obj Y) :
    (F.map (X ◁ g)).hom ((μ F X Y).hom (a ⊗ₜ[R] q)) = (μ F X Z).hom (a ⊗ₜ[R] (F.map g).hom q) := by
  have h := congrArg (fun f => f.hom (a ⊗ₜ[R] q)) (μ_natural_right F X g)
  exact h.symm

variable {F} {G : C ⥤ ModuleCat.{w} R} [G.Monoidal]

/-- Naturality of the comparison isomorphism: a monoidal natural transformation `τ : F ⟶ G`
acts on `F (X^{⊗k})` as the tensor power `(τ_X)^{⊗k}` acts on `(F X)^{⊗k}`. -/
theorem tensorPowEquiv_naturality (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (k : ℕ)
    (x : F.obj (BraidRep.tensorPow X k)) :
    tensorPowEquiv G X k ((τ.app (BraidRep.tensorPow X k)).hom x) =
      PiTensorProduct.map (fun _ => (τ.app X).hom) (tensorPowEquiv F X k x) := by
  induction k with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r : R, (ε F).hom r = x := ⟨(η F).hom x, ε_η_apply F x⟩
    have h : (τ.app (𝟙_ C)).hom ((ε F).hom r) = (ε G).hom r :=
      congrArg (fun f => f.hom r) (NatTrans.IsMonoidal.unit (τ := τ))
    change tensorPowEquiv G X 0 ((τ.app (𝟙_ C)).hom ((ε F).hom r)) = _
    rw [h, tensorPowEquiv_zero_ε, tensorPowEquiv_zero_ε, map_smul, PiTensorProduct.map_tprod]
    congr 2
    funext i
    exact i.elim0
  | succ k ih =>
    obtain ⟨t, rfl⟩ := exists_μ_eq F X (BraidRep.tensorPow X k) x
    have h : ∀ t, (τ.app (X ⊗ BraidRep.tensorPow X k)).hom
        ((μ F X (BraidRep.tensorPow X k)).hom t) =
        (μ G X (BraidRep.tensorPow X k)).hom
          (TensorProduct.map (τ.app X).hom (τ.app (BraidRep.tensorPow X k)).hom t) := fun t =>
      congrArg (fun f => f.hom t) (NatTrans.IsMonoidal.tensor (τ := τ) X (BraidRep.tensorPow X k))
    change tensorPowEquiv G X (k + 1) ((τ.app (X ⊗ BraidRep.tensorPow X k)).hom _) = _
    rw [h]
    let L₁ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R] ⨂[R]^(k + 1) (G.obj X) :=
      (tensorPowEquiv G X (k + 1)).toLinearMap ∘ₗ (μ G X (BraidRep.tensorPow X k)).hom ∘ₗ
        TensorProduct.map (τ.app X).hom (τ.app (BraidRep.tensorPow X k)).hom
    let L₂ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R] ⨂[R]^(k + 1) (G.obj X) :=
      PiTensorProduct.map (fun _ => (τ.app X).hom) ∘ₗ
        (tensorPowEquiv F X (k + 1)).toLinearMap ∘ₗ (μ F X (BraidRep.tensorPow X k)).hom
    have hL : L₁ = L₂ := by
      refine TensorProduct.ext' fun a b => ?_
      change tensorPowEquiv G X (k + 1) ((μ G X (BraidRep.tensorPow X k)).hom
          (TensorProduct.map (τ.app X).hom (τ.app (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b))) =
        PiTensorProduct.map (fun _ => (τ.app X).hom)
          (tensorPowEquiv F X (k + 1) ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] b)))
      rw [TensorProduct.map_tmul, tensorPowEquiv_succ_μ, tensorPowEquiv_succ_μ, ih, map_consEquiv,
        TensorProduct.map_tmul]
    exact LinearMap.congr_fun hL t

section BraidedPower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {R : Type w} [CommRing R]
variable (F : C ⥤ ModuleCat.{w} R) [F.Braided] (X : C)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- `F` of the braiding of the first two factors, on `μ (a ⊗ μ (b ⊗ p))`. -/
theorem map_braidFirst_apply (Y : C) (a b : F.obj X) (p : F.obj Y) :
    (F.map (BraidRep.braidFirst X Y).hom).hom
        ((μ F X (X ⊗ Y)).hom (a ⊗ₜ[R] (μ F X Y).hom (b ⊗ₜ[R] p))) =
      (μ F X (X ⊗ Y)).hom (b ⊗ₜ[R] (μ F X Y).hom (a ⊗ₜ[R] p)) := by
  have h := congrArg (fun f => f.hom (a ⊗ₜ[R] (b ⊗ₜ[R] p))) (map_braidFirst F X Y)
  have h' : (BraidRep.braidFirst (F.obj X) (F.obj Y)).hom.hom (a ⊗ₜ[R] (b ⊗ₜ[R] p)) =
      b ⊗ₜ[R] (a ⊗ₜ[R] p) := braidFirst_apply _ _ a b p
  change _ = (μ F X (X ⊗ Y)).hom ((F.obj X ◁ μ F X Y).hom
    ((BraidRep.braidFirst (F.obj X) (F.obj Y)).hom.hom (a ⊗ₜ[R] (b ⊗ₜ[R] p)))) at h
  rw [h'] at h
  exact h

/-- For a braided functor `F` to modules, braiding the factors `i` and `i + 1` of `X^{⊗(n+1)}`
(the generator `BraidRep.gen X n i`) corresponds under the comparison isomorphism to the
transposition of the tensor factors `i` and `i + 1` of `(F X)^{⊗(n+1)}`. -/
theorem tensorPowEquiv_map_gen : ∀ (n : ℕ) (i : Fin n) (x : F.obj (BraidRep.tensorPow X (n + 1))),
    tensorPowEquiv F X (n + 1) ((F.map (BraidRep.gen X n i).hom).hom x) =
      PiTensorProduct.reindex R (fun _ : Fin (n + 1) => F.obj X) (Equiv.swap i.castSucc i.succ)
        (tensorPowEquiv F X (n + 1) x)
  | 0, i, _ => i.elim0
  | n + 1, i, x => by
    induction i using Fin.cases with
    | zero =>
      let P := BraidRep.tensorPow X n
      let m : F.obj X ⊗[R] (F.obj X ⊗[R] F.obj P) →ₗ[R] F.obj (X ⊗ (X ⊗ P)) :=
        (μ F X (X ⊗ P)).hom ∘ₗ TensorProduct.map LinearMap.id (μ F X P).hom
      let L₁ : F.obj X ⊗[R] (F.obj X ⊗[R] F.obj P) →ₗ[R] ⨂[R]^(n + 2) (F.obj X) :=
        (tensorPowEquiv F X (n + 2)).toLinearMap ∘ₗ
          (F.map (BraidRep.braidFirst X P).hom).hom ∘ₗ m
      let L₂ : F.obj X ⊗[R] (F.obj X ⊗[R] F.obj P) →ₗ[R] ⨂[R]^(n + 2) (F.obj X) :=
        (PiTensorProduct.reindex R (fun _ : Fin (n + 2) => F.obj X) (Equiv.swap 0 1)).toLinearMap ∘ₗ
          (tensorPowEquiv F X (n + 2)).toLinearMap ∘ₗ m
      have hL : L₁ = L₂ := by
        refine TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' fun b p => ?_)
        change tensorPowEquiv F X (n + 2) ((F.map (BraidRep.braidFirst X P).hom).hom
            ((μ F X (X ⊗ P)).hom (a ⊗ₜ[R] (μ F X P).hom (b ⊗ₜ[R] p)))) =
          PiTensorProduct.reindex R (fun _ : Fin (n + 2) => F.obj X) (Equiv.swap 0 1)
            (tensorPowEquiv F X (n + 2) ((μ F X (X ⊗ P)).hom (a ⊗ₜ[R] (μ F X P).hom (b ⊗ₜ[R] p))))
        rw [map_braidFirst_apply, tensorPowEquiv_succ_succ_μ, tensorPowEquiv_succ_succ_μ,
          reindex_swap_consEquiv_consEquiv]
      obtain ⟨t, rfl⟩ : ∃ t, m t = x := by
        obtain ⟨s, rfl⟩ := exists_μ_eq F X (X ⊗ P) x
        refine ⟨TensorProduct.map LinearMap.id (δ F X P).hom s, ?_⟩
        change (μ F X (X ⊗ P)).hom (TensorProduct.map LinearMap.id (μ F X P).hom
          (TensorProduct.map LinearMap.id (δ F X P).hom s)) = _
        congr 1
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
        have : (μ F X P).hom ∘ₗ (δ F X P).hom = LinearMap.id :=
          LinearMap.ext fun y => μ_δ_apply F X P y
        rw [this]
        simp
      exact LinearMap.congr_fun hL t
    | succ j =>
      let Q := BraidRep.tensorPow X (n + 1)
      let g : Q ⟶ Q := (BraidRep.gen X n j).hom
      let L₁ : F.obj X ⊗[R] F.obj Q →ₗ[R] ⨂[R]^(n + 2) (F.obj X) :=
        (tensorPowEquiv F X (n + 2)).toLinearMap ∘ₗ (F.map (X ◁ g)).hom ∘ₗ (μ F X Q).hom
      let L₂ : F.obj X ⊗[R] F.obj Q →ₗ[R] ⨂[R]^(n + 2) (F.obj X) :=
        (PiTensorProduct.reindex R (fun _ : Fin (n + 2) => F.obj X)
            (Equiv.swap j.succ.castSucc j.succ.succ)).toLinearMap ∘ₗ
          (tensorPowEquiv F X (n + 2)).toLinearMap ∘ₗ (μ F X Q).hom
      have hL : L₁ = L₂ := by
        refine TensorProduct.ext' fun a q => ?_
        change tensorPowEquiv F X (n + 2) ((F.map (X ◁ g)).hom ((μ F X Q).hom (a ⊗ₜ[R] q))) =
          PiTensorProduct.reindex R (fun _ : Fin (n + 2) => F.obj X)
            (Equiv.swap j.succ.castSucc j.succ.succ)
            (tensorPowEquiv F X (n + 2) ((μ F X Q).hom (a ⊗ₜ[R] q)))
        rw [map_whiskerLeft_μ_apply, tensorPowEquiv_succ_μ, tensorPowEquiv_succ_μ,
          tensorPowEquiv_map_gen n j q, consEquiv_reindex_swap, Fin.succ_castSucc]
      obtain ⟨t, rfl⟩ := exists_μ_eq F X Q x
      exact LinearMap.congr_fun hL t

end BraidedPower

section Coordinate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]
variable (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] {X M N : C} {k : ℕ}

theorem coordinate_apply (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) :
    coordinate F φ a = tensorPowEquiv F X k ((F.map φ.inv).hom a) :=
  rfl

theorem coordinate_symm_apply (φ : BraidRep.tensorPow X k ≅ M) (t : ⨂[R]^k (F.obj X)) :
    (coordinate F φ).symm t = (F.map φ.hom).hom ((tensorPowEquiv F X k).symm t) :=
  rfl

/-- At the identity labeling of `X^{⊗k}` the coordinate is the comparison isomorphism. -/
theorem coordinate_refl (a : F.obj (BraidRep.tensorPow X k)) :
    coordinate F (Iso.refl (BraidRep.tensorPow X k)) a = tensorPowEquiv F X k a := by
  rw [coordinate_apply, Iso.refl_inv, F.map_id]
  rfl

/-- The coordinate at `φ` of the image under `F φ` of an element of `F (X^{⊗k})`. -/
theorem coordinate_map (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj (BraidRep.tensorPow X k)) :
    coordinate F φ ((F.map φ.hom).hom a) = tensorPowEquiv F X k a := by
  rw [coordinate_apply]
  congr 1
  have h : F.map φ.hom ≫ F.map φ.inv = 𝟙 _ := by rw [← F.map_comp, φ.hom_inv_id, F.map_id]
  exact congrArg (fun f => f.hom a) h

/-- Changing the labeling by an isomorphism `d` of the labeled object:
`b(d ∘ φ) = (F d⁻¹ b)(φ)`. -/
theorem coordinate_trans_apply (φ : BraidRep.tensorPow X k ≅ M) (d : M ≅ N) (b : F.obj N) :
    coordinate F (φ ≪≫ d) b = coordinate F φ ((F.map d.inv).hom b) := by
  rw [coordinate_apply, coordinate_apply, Iso.trans_inv, F.map_comp]
  rfl

/-- The functor moves the coordinate at `φ` to the coordinate at `d ∘ φ`:
`(F d a)(d ∘ φ) = a(φ)`. -/
theorem coordinate_trans (φ : BraidRep.tensorPow X k ≅ M) (d : M ≅ N) (a : F.obj M) :
    coordinate F (φ ≪≫ d) ((F.map d.hom).hom a) = coordinate F φ a := by
  rw [coordinate_trans_apply]
  congr 1
  have h : F.map d.hom ≫ F.map d.inv = 𝟙 _ := by rw [← F.map_comp, d.hom_inv_id, F.map_id]
  exact congrArg (fun f => f.hom a) h

/-- Changing the labeling by an automorphism `σ` of `X^{⊗k}`: the coordinate at `φ ∘ σ` is the
coordinate at `φ`, moved by `F σ⁻¹` through the comparison isomorphism. -/
theorem coordinate_comp_left (σ : BraidRep.tensorPow X k ≅ BraidRep.tensorPow X k)
    (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) :
    coordinate F (σ ≪≫ φ) a =
      tensorPowEquiv F X k ((F.map σ.inv).hom ((tensorPowEquiv F X k).symm (coordinate F φ a))) := by
  rw [coordinate_apply, coordinate_apply, LinearEquiv.symm_apply_apply, Iso.trans_inv, F.map_comp]
  rfl

/-- The coordinates are determined by the rule `(F d a)(d ∘ φ) = a(φ)` and their value at the
identity labeling: a family `c φ` of maps `F M → (F X)^{⊗k}`, one for every isomorphism
`φ : X^{⊗k} ≅ M`, that satisfies this rule and is the comparison isomorphism at the identity of
`X^{⊗k}`, is the family of coordinates. -/
theorem eq_coordinate_of_map
    (c : ∀ {M : C}, (BraidRep.tensorPow X k ≅ M) → F.obj M → ⨂[R]^k (F.obj X))
    (hc : ∀ {M N : C} (φ : BraidRep.tensorPow X k ≅ M) (d : M ≅ N) (a : F.obj M),
      c (φ ≪≫ d) ((F.map d.hom).hom a) = c φ a)
    (h1 : ∀ a, c (Iso.refl (BraidRep.tensorPow X k)) a = tensorPowEquiv F X k a)
    (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) : c φ a = coordinate F φ a := by
  obtain ⟨b, rfl⟩ : ∃ b, (F.map φ.hom).hom b = a := ⟨(F.map φ.inv).hom a, by
    have h : F.map φ.inv ≫ F.map φ.hom = 𝟙 _ := by rw [← F.map_comp, φ.inv_hom_id, F.map_id]
    exact congrArg (fun f => f.hom a) h⟩
  have h2 := hc (Iso.refl (BraidRep.tensorPow X k)) φ b
  rw [Iso.refl_trans] at h2
  rw [h2, h1, coordinate_map]

variable {F} {G : C ⥤ ModuleCat.{w} R} [G.Monoidal]

/-- A monoidal natural transformation `τ : F ⟶ G` acts on coordinates by the tensor power of its
component at `X`: `(τ_M a)(φ) = (τ_X)^{⊗k} (a(φ))`. -/
theorem coordinate_naturality (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
    (φ : BraidRep.tensorPow X k ≅ M) (a : F.obj M) :
    coordinate G φ ((τ.app M).hom a) =
      PiTensorProduct.map (fun _ => (τ.app X).hom) (coordinate F φ a) := by
  rw [coordinate_apply, coordinate_apply, ← tensorPowEquiv_naturality X τ k]
  congr 1
  exact congrArg (fun f => f.hom a) (τ.naturality φ.inv).symm

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {R : Type w} [CommRing R] (F : C ⥤ ModuleCat.{w} R) [F.Braided] {X M : C}

/-- For a braided functor, the coordinate at the labeling `φ` preceded by the braiding of the
factors `i`, `i + 1` of `X^{⊗(n+1)}` is the coordinate at `φ` with the tensor factors `i`,
`i + 1` exchanged. -/
theorem coordinate_gen (n : ℕ) (i : Fin n) (φ : BraidRep.tensorPow X (n + 1) ≅ M)
    (a : F.obj M) :
    coordinate F (BraidRep.gen X n i ≪≫ φ) a =
      PiTensorProduct.reindex R (fun _ : Fin (n + 1) => F.obj X) (Equiv.swap i.castSucc i.succ)
        (coordinate F φ a) := by
  refine (coordinate_comp_left F (BraidRep.gen X n i) φ a).trans ?_
  generalize coordinate F φ a = t
  have h1 : (F.map (BraidRep.gen X n i).hom).hom ((F.map (BraidRep.gen X n i).inv).hom
      ((tensorPowEquiv F X (n + 1)).symm t)) = (tensorPowEquiv F X (n + 1)).symm t := by
    have h : F.map (BraidRep.gen X n i).inv ≫ F.map (BraidRep.gen X n i).hom = 𝟙 _ :=
      (F.map_comp _ _).symm.trans
        ((congrArg F.map (Iso.inv_hom_id (BraidRep.gen X n i))).trans (F.map_id _))
    exact congrArg (fun f => f.hom ((tensorPowEquiv F X (n + 1)).symm t)) h
  have h2 := tensorPowEquiv_map_gen F X n i ((F.map (BraidRep.gen X n i).inv).hom
    ((tensorPowEquiv F X (n + 1)).symm t))
  rw [h1, LinearEquiv.apply_symm_apply] at h2
  have h3 : ∀ z : ⨂[R]^(n + 1) (F.obj X),
      PiTensorProduct.reindex R (fun _ : Fin (n + 1) => F.obj X) (Equiv.swap i.castSucc i.succ)
        (PiTensorProduct.reindex R (fun _ : Fin (n + 1) => F.obj X)
          (Equiv.swap i.castSucc i.succ) z) = z := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      simp only [map_smul, PiTensorProduct.reindex_tprod]
      congr 2
      funext j
      exact congrArg f (Equiv.swap_apply_self _ _ j)
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (h3 _).symm.trans (congrArg _ h2.symm)

end Braided

end Coordinate

section Additivity

section AppendModule

variable (R : Type u) [CommSemiring R] (A : Type v) [AddCommMonoid A] [Module R A]

/-- Concatenation of tensor powers: the linear equivalence `A^{⊗k} ⊗ A^{⊗l} ≃ A^{⊗(l+k)}` with
`(a₁ ⊗ ⋯ ⊗ a_k) ⊗ (b₁ ⊗ ⋯ ⊗ b_l) ↦ a₁ ⊗ ⋯ ⊗ a_k ⊗ b₁ ⊗ ⋯ ⊗ b_l`. The factors of the first power
keep their indices and those of the second power come after them. -/
noncomputable def appendEquiv (k l : ℕ) : (⨂[R]^k A) ⊗[R] (⨂[R]^l A) ≃ₗ[R] ⨂[R]^(l + k) A :=
  TensorPower.mulEquiv ≪≫ₗ TensorPower.cast R A (Nat.add_comm k l)

/-- `appendEquiv` on pure tensors. -/
theorem appendEquiv_tprod (k l : ℕ) (f : Fin k → A) (g : Fin l → A) :
    appendEquiv R A k l (PiTensorProduct.tprod R f ⊗ₜ[R] PiTensorProduct.tprod R g) =
      PiTensorProduct.tprod R (fun i => Fin.append f g (Fin.cast (Nat.add_comm l k) i)) := by
  simp only [appendEquiv, LinearEquiv.trans_apply]
  have h := TensorPower.tprod_mul_tprod R f g
  rw [TensorPower.gMul_def] at h
  rw [h, TensorPower.cast_tprod]
  rfl

/-- Concatenating with the empty tensor on the left does nothing. -/
theorem appendEquiv_zero (l : ℕ) (t : ⨂[R]^l A) :
    appendEquiv R A 0 l (PiTensorProduct.tprod R isEmptyElim ⊗ₜ[R] t) = t := by
  induction t using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | smul_tprod r g =>
    simp only [TensorProduct.tmul_smul, map_smul]
    rw [appendEquiv_tprod]
    congr 2
    funext i
    have : Fin.cast (Nat.add_comm l 0) i = Fin.natAdd 0 i := by
      ext; simp
    rw [this, Fin.append_right]

/-- Putting a factor in front commutes with concatenation. -/
theorem consEquiv_appendEquiv (k l : ℕ) (a : A) (s : ⨂[R]^k A) (t : ⨂[R]^l A) :
    consEquiv R A (l + k) (a ⊗ₜ[R] appendEquiv R A k l (s ⊗ₜ[R] t)) =
      appendEquiv R A (k + 1) l (consEquiv R A k (a ⊗ₜ[R] s) ⊗ₜ[R] t) := by
  have key : ∀ (f : Fin k → A) (g : Fin l → A),
      consEquiv R A (l + k) (a ⊗ₜ[R] appendEquiv R A k l
        (PiTensorProduct.tprod R f ⊗ₜ[R] PiTensorProduct.tprod R g)) =
      appendEquiv R A (k + 1) l (consEquiv R A k (a ⊗ₜ[R] PiTensorProduct.tprod R f) ⊗ₜ[R]
        PiTensorProduct.tprod R g) := by
    intro f g
    rw [appendEquiv_tprod, consEquiv_tmul_tprod, consEquiv_tmul_tprod, appendEquiv_tprod]
    congr 1
    funext i
    rw [Fin.append_cons]
    simp only [Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  induction s using PiTensorProduct.induction_on with
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
  | smul_tprod r f =>
    induction t using PiTensorProduct.induction_on with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul_tprod r' g =>
      have hL : consEquiv R A (l + k) (a ⊗ₜ[R] appendEquiv R A k l
          ((r • PiTensorProduct.tprod R f) ⊗ₜ[R] (r' • PiTensorProduct.tprod R g))) =
          (r * r') • consEquiv R A (l + k) (a ⊗ₜ[R] appendEquiv R A k l
            (PiTensorProduct.tprod R f ⊗ₜ[R] PiTensorProduct.tprod R g)) := by
        rw [TensorProduct.smul_tmul_smul, map_smul, TensorProduct.tmul_smul, map_smul]
      have hR : appendEquiv R A (k + 1) l
          (consEquiv R A k (a ⊗ₜ[R] (r • PiTensorProduct.tprod R f)) ⊗ₜ[R]
            (r' • PiTensorProduct.tprod R g)) =
          (r * r') • appendEquiv R A (k + 1) l
            (consEquiv R A k (a ⊗ₜ[R] PiTensorProduct.tprod R f) ⊗ₜ[R]
              PiTensorProduct.tprod R g) := by
        rw [show a ⊗ₜ[R] (r • PiTensorProduct.tprod R f) =
          r • (a ⊗ₜ[R] PiTensorProduct.tprod R f) from TensorProduct.tmul_smul r a _,
          map_smul, TensorProduct.smul_tmul_smul, map_smul]
      rw [hL, hR, key]

end AppendModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : Type w} [CommRing R]

/-- Tensor powers add: the isomorphism `X^{⊗(l+k)} ≅ X^{⊗k} ⊗ X^{⊗l}` made of the unit and
associativity constraints. The first `k` factors of `X^{⊗(l+k)}` go to `X^{⊗k}` and the last `l`
factors to `X^{⊗l}`, in their order. -/
def tensorPowAdd (X : C) : (k l : ℕ) →
    (BraidRep.tensorPow X (l + k) ≅ BraidRep.tensorPow X k ⊗ BraidRep.tensorPow X l)
  | 0, l => (λ_ (BraidRep.tensorPow X l)).symm
  | k + 1, l => whiskerLeftIso X (tensorPowAdd X k l) ≪≫
      (α_ X (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).symm

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (F : C ⥤ ModuleCat.{w} R) [F.Monoidal] (X : C)

/-- `F` of the left unit constraint, on `μ (ε r ⊗ y)`. -/
theorem map_leftUnitor_μ_apply (Y : C) (r : R) (y : F.obj Y) :
    (F.map (λ_ Y).hom).hom ((μ F (𝟙_ C) Y).hom ((ε F).hom r ⊗ₜ[R] y)) = r • y := by
  have h := congrArg (fun f => f.hom (r ⊗ₜ[R] y)) (Functor.LaxMonoidal.left_unitality F Y)
  exact h.symm

/-- `F` of the associativity constraint, on `μ (μ (a ⊗ b) ⊗ c)`. -/
theorem map_associator_μ_apply (Y Z W : C) (a : F.obj Y) (b : F.obj Z) (c : F.obj W) :
    (F.map (α_ Y Z W).hom).hom ((μ F (Y ⊗ Z) W).hom ((μ F Y Z).hom (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
      (μ F Y (Z ⊗ W)).hom (a ⊗ₜ[R] (μ F Z W).hom (b ⊗ₜ[R] c)) := by
  have h := congrArg (fun f => f.hom ((a ⊗ₜ[R] b) ⊗ₜ[R] c)) (Functor.LaxMonoidal.associativity F Y Z W)
  exact h

/-- `F` of a tensor product of morphisms, on `μ (a ⊗ b)`. -/
theorem map_tensorHom_μ_apply {Y Y' Z Z' : C} (f : Y ⟶ Y') (g : Z ⟶ Z') (a : F.obj Y)
    (b : F.obj Z) :
    (F.map (f ⊗ₘ g)).hom ((μ F Y Z).hom (a ⊗ₜ[R] b)) =
      (μ F Y' Z').hom ((F.map f).hom a ⊗ₜ[R] (F.map g).hom b) := by
  have h := congrArg (fun f => f.hom (a ⊗ₜ[R] b)) (μ_natural F f g)
  exact h.symm

/-- The comparison isomorphism is additive: under `X^{⊗(l+k)} ≅ X^{⊗k} ⊗ X^{⊗l}` the element
`μ (x ⊗ y)` goes to the concatenation of the images of `x` and of `y`. -/
theorem tensorPowEquiv_tensorPowAdd (k l : ℕ) (x : F.obj (BraidRep.tensorPow X k))
    (y : F.obj (BraidRep.tensorPow X l)) :
    tensorPowEquiv F X (l + k) ((F.map (tensorPowAdd X k l).inv).hom
        ((μ F (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom (x ⊗ₜ[R] y))) =
      appendEquiv R (F.obj X) k l (tensorPowEquiv F X k x ⊗ₜ[R] tensorPowEquiv F X l y) := by
  induction k with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ r : R, (ε F).hom r = x := ⟨(η F).hom x, ε_η_apply F x⟩
    have h1 : (F.map (tensorPowAdd X 0 l).inv).hom
        ((μ F (𝟙_ C) (BraidRep.tensorPow X l)).hom ((ε F).hom r ⊗ₜ[R] y)) = r • y :=
      map_leftUnitor_μ_apply F (BraidRep.tensorPow X l) r y
    have h2 : tensorPowEquiv F X 0 ((ε F).hom r) = r • PiTensorProduct.tprod R isEmptyElim :=
      tensorPowEquiv_zero_ε F X r
    refine (congrArg (tensorPowEquiv F X l) h1).trans ?_
    rw [h2, ← TensorProduct.smul_tmul', map_smul, map_smul, appendEquiv_zero]
  | succ k ih =>
    obtain ⟨t, rfl⟩ := exists_μ_eq F X (BraidRep.tensorPow X k) x
    let L₁ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R] ⨂[R]^(l + (k + 1)) (F.obj X) :=
      (tensorPowEquiv F X (l + (k + 1))).toLinearMap ∘ₗ
        (F.map (tensorPowAdd X (k + 1) l).inv).hom ∘ₗ
        (μ F (BraidRep.tensorPow X (k + 1)) (BraidRep.tensorPow X l)).hom ∘ₗ
        (TensorProduct.mk R _ _).flip y ∘ₗ (μ F X (BraidRep.tensorPow X k)).hom
    let L₂ : F.obj X ⊗[R] F.obj (BraidRep.tensorPow X k) →ₗ[R] ⨂[R]^(l + (k + 1)) (F.obj X) :=
      (appendEquiv R (F.obj X) (k + 1) l).toLinearMap ∘ₗ
        (TensorProduct.mk R _ _).flip (tensorPowEquiv F X l y) ∘ₗ
        (tensorPowEquiv F X (k + 1)).toLinearMap ∘ₗ (μ F X (BraidRep.tensorPow X k)).hom
    have hinv : ∀ z, (F.map (tensorPowAdd X (k + 1) l).inv).hom z =
        (F.map (X ◁ (tensorPowAdd X k l).inv)).hom
          ((F.map (α_ X (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom).hom z) :=
      fun z => congrArg (fun f => f.hom z)
        (F.map_comp (α_ X (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom
          (X ◁ (tensorPowAdd X k l).inv))
    have hL : L₁ = L₂ := by
      refine TensorProduct.ext' fun a x' => ?_
      refine (congrArg (tensorPowEquiv F X (l + k + 1)) (hinv _)).trans ?_
      change tensorPowEquiv F X (l + k + 1) ((F.map (X ◁ (tensorPowAdd X k l).inv)).hom
          ((F.map (α_ X (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom).hom
            ((μ F (X ⊗ BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom
              ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] x') ⊗ₜ[R] y)))) =
        appendEquiv R (F.obj X) (k + 1) l
          (tensorPowEquiv F X (k + 1) ((μ F X (BraidRep.tensorPow X k)).hom (a ⊗ₜ[R] x')) ⊗ₜ[R]
            tensorPowEquiv F X l y)
      rw [map_associator_μ_apply, map_whiskerLeft_μ_apply, tensorPowEquiv_succ_μ,
        tensorPowEquiv_succ_μ, ih, consEquiv_appendEquiv]
    exact LinearMap.congr_fun hL t

variable {F X} {M N : C} {k l : ℕ}

/-- Coordinates of a tensor product. For labelings `φ : X^{⊗k} ≅ M` and `ψ : X^{⊗l} ≅ N`, the
coordinate of `μ (a ⊗ b) ∈ F (M ⊗ N)` at the labeling `φ ⊗ ψ` of `M ⊗ N` by `l + k` copies of
`X`, the first `k` copies labeling `M`, is the concatenation of the coordinates of `a` and of
`b`. -/
theorem coordinate_tensorIso (φ : BraidRep.tensorPow X k ≅ M) (ψ : BraidRep.tensorPow X l ≅ N)
    (a : F.obj M) (b : F.obj N) :
    coordinate F (tensorPowAdd X k l ≪≫ (φ ⊗ᵢ ψ)) ((μ F M N).hom (a ⊗ₜ[R] b)) =
      appendEquiv R (F.obj X) k l (coordinate F φ a ⊗ₜ[R] coordinate F ψ b) := by
  rw [coordinate_apply, coordinate_apply, coordinate_apply, ← tensorPowEquiv_tensorPowAdd]
  congr 1
  have h : (F.map (φ.inv ⊗ₘ ψ.inv)).hom ((μ F M N).hom (a ⊗ₜ[R] b)) =
      (μ F (BraidRep.tensorPow X k) (BraidRep.tensorPow X l)).hom
        ((F.map φ.inv).hom a ⊗ₜ[R] (F.map ψ.inv).hom b) := map_tensorHom_μ_apply F φ.inv ψ.inv a b
  rw [← h]
  have h2 : (tensorPowAdd X k l ≪≫ (φ ⊗ᵢ ψ)).inv = (φ.inv ⊗ₘ ψ.inv) ≫ (tensorPowAdd X k l).inv :=
    rfl
  rw [h2, F.map_comp]
  rfl

end Additivity

end TensorCat
