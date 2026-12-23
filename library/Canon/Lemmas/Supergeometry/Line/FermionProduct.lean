import Canon.Lemmas.Supergeometry.Line.ChangeOfTwist

/-!
# Products of Clifford twists

The tensor product of the twists of `m` and of `n` free fermions is that of `m + n` free fermions,
so that the twists of all degrees are powers of those of degree one and minus one.

## Main definitions

* `Supermanifold.LineTwist.Product T T' P`: the data that make the twist `P` the tensor product of
  the twists `T` and `T'`.
* `Supermanifold.cliffordProduct`: the tensor product of the twists of Fock spaces.
-/

open TopologicalSpace Set Filter Topology Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace Fock

/-- The map of copies given by a map of their indices. -/
abbrev reindex {ι κ : Type*} (i : ι → κ) {X : Type*} (x : Σ _ : ι, X) : Σ _ : κ, X :=
  ⟨i x.1, x.2⟩

variable {a b c : ℤ} {i : Fin a.natAbs → Fin c.natAbs} {j : Fin b.natAbs → Fin c.natAbs}

/-- The indices of `c` copies are those of `a` copies and of `b` copies, with the same signs. -/
structure IsSplit (i : Fin a.natAbs → Fin c.natAbs) (j : Fin b.natAbs → Fin c.natAbs) : Prop where
  bijective : Bijective (Sum.elim i j)
  sign_left : ∀ _ : Fin a.natAbs, c.sign = a.sign
  sign_right : ∀ _ : Fin b.natAbs, c.sign = b.sign

theorem IsSplit.bijective_reindex (h : IsSplit i j) (X : Type*) :
    Bijective (Sum.elim (reindex i (X := X)) (reindex j)) := by
  have e : Bijective (reindex (Sum.elim i j) (X := X)) :=
    ⟨h.bijective.1.sigma_map (β₂ := fun _ => X) fun _ => injective_id,
      h.bijective.2.sigma_map (β₂ := fun _ => X) fun _ => surjective_id⟩
  refine (congrArg Bijective (funext ?_)).mp
    (e.comp (Equiv.sumSigmaDistrib fun _ => X).symm.bijective)
  rintro (x | x) <;> rfl

theorem isSplit_add {a b : ℤ} (h : 0 ≤ a * b) :
    have e : a.natAbs + b.natAbs = (a + b).natAbs := by
      rcases mul_nonneg_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
    IsSplit (fun i : Fin a.natAbs => (i.castAdd b.natAbs).cast e)
      fun j : Fin b.natAbs => (j.natAdd a.natAbs).cast e := by
  intro e
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · refine (congrArg Bijective (funext ?_)).mp (finSumFinEquiv.trans (finCongr e)).bijective
    rintro (i | i) <;> rfl
  · have := i.2
    rcases mul_nonneg_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
  · have := j.2
    rcases mul_nonneg_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
    · rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

namespace Bordism

variable {P Q : Points.{u}} (B : Bordism P Q)

/-- The copies with indices `i`. -/
def copiesMap (i : Fin a.natAbs → Fin c.natAbs) (h : ∀ _ : Fin a.natAbs, c.sign = a.sign) :
    Map (B.copies a) (B.copies c) where
  onSource := reindex i
  onTarget := reindex i
  onPiece := reindex i
  source_neg _ := rfl
  target_neg _ := rfl
  piece_neg _ := rfl
  piece_source _ := rfl
  piece_target _ := rfl
  sign_source p := congrArg (fun n : ℤ => (n : ℝ) * P.sign p.2) (h p.1)
  sign_target p := congrArg (fun n : ℤ => (n : ℝ) * Q.sign p.2) (h p.1)

/-- Copies of a bordism are the disjoint union of fewer copies. -/
theorem isUnion_copies (h : IsSplit i j) :
    (B.copiesMap i h.sign_left).IsUnion (B.copiesMap j h.sign_right) :=
  ⟨h.bijective_reindex _, h.bijective_reindex _, h.bijective_reindex _⟩

end Bordism

end Fock

namespace Supermanifold

open Fock Fock.Bordism ModuleSheaf LineBordism.Over

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {K : ModelWithCorners ℝ E H} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]

/-- The data that make the twist `P` the tensor product of the twists `T` and `T'`: bilinear maps
that make the families of all bordisms tensor products and that are compatible with the maps of
bordisms, the units and the multiplications. -/
structure LineTwist.Product (T T' P : LineTwist K Z) where
  /-- The product of the sections over a bordism. -/
  mul : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁),
    Bilinear (T.obj B) (T'.obj B) (P.obj B)
  isTensor_mul : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S}
    (B : LineBordism.Over A₀ A₁), (mul B).IsTensor
  map_mul : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over K Z S'}
    {A₀ A₁ : LineObject.Over K Z S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : Map f B' B) U x y,
      (P.map φ).app U ((mul B).app U x y) = (mul B').app _ ((T.map φ).app U x) ((T'.map φ).app U y)
  glue_mul : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over K Z S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B) U x₂ y₂ x₁ y₁ p q, (T.obj B₁).HasDegree x₁ p → (T'.obj B₂).HasDegree y₂ q →
      (P.glue g).app U ((mul B₂).app U x₂ y₂) ((mul B₁).app U x₁ y₁) = (-1 : ℤ) ^ (p * q) •
        (mul B).app U ((T.glue g).app U x₂ x₁) ((T'.glue g).app U y₂ y₁)
  mul_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over K Z S),
    (mul (refl A)).app ⊤ (T.one A) (T'.one A) = P.one A
  union_mul : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over K Z S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : Union B C D) U x y x' y' p q, (T.obj C).HasDegree x' p → (T'.obj B).HasDegree y q →
      (P.union w).app U ((mul B).app U x y) ((mul C).app U x' y') = (-1 : ℤ) ^ (p * q) •
        (mul D).app U ((T.union w).app U x x') ((T'.union w).app U y y')

variable {T T' P T₁ T₁' P₁ : LineTwist K Z}

theorem LineTwist.Iso.hasDegree_hom (θ : T.Iso T') {S : Supermanifold.{u}}
    {A₀ A₁ : LineObject.Over K Z S} {B : LineBordism.Over A₀ A₁} {U : Opens S.space}
    {x : (T.obj B).sections U} {p : ℕ} (hx : (T.obj B).HasDegree x p) :
    (T'.obj B).HasDegree ((θ.hom B).app U x) p :=
  ((θ.hom B).map_parity U x).symm.trans ((congrArg _ hx).trans (map_zsmul _ _ _))

/-- Isomorphic twists have isomorphic tensor products. -/
def LineTwist.Product.congr (m : Product T T' P) (θ : T₁.Iso T) (θ' : T₁'.Iso T')
    (κ : P.Iso P₁) : Product T₁ T₁' P₁ where
  mul B := ((m.mul B).precomp (θ.hom B) (θ'.hom B)).postcomp (κ.hom B)
  isTensor_mul B := (m.isTensor_mul B).congr (θ.inv_hom B) (θ.hom_inv B) (θ'.inv_hom B)
    (θ'.hom_inv B) (κ.inv_hom B) (κ.hom_inv B) fun _ _ _ => rfl
  map_mul φ U x y := (κ.hom_map φ U _).symm.trans (congrArg ((κ.hom _).app _)
    ((m.map_mul φ U _ _).trans (congrArg₂ (fun x y => (m.mul _).app _ x y) (θ.hom_map φ U x).symm
      (θ'.hom_map φ U y).symm)))
  glue_mul g U x₂ y₂ x₁ y₁ p q hx hy := (κ.hom_glue g U _ _).symm.trans ((congrArg _
    ((m.glue_mul g U _ _ _ _ p q (θ.hasDegree_hom hx) (θ'.hasDegree_hom hy)).trans
      (congrArg _ (congrArg₂ (fun x y => (m.mul _).app U x y) (θ.hom_glue g U x₂ x₁).symm
        (θ'.hom_glue g U y₂ y₁).symm)))).trans (map_zsmul _ _ _))
  mul_one A := (congrArg ((κ.hom _).app ⊤) ((congrArg₂ (fun x y => (m.mul _).app ⊤ x y)
    (θ.hom_one A) (θ'.hom_one A)).trans (m.mul_one A))).trans (κ.hom_one A)
  union_mul w U x y x' y' p q hx hy := (κ.hom_union w U _ _).symm.trans ((congrArg _
    ((m.union_mul w U _ _ _ _ p q (θ.hasDegree_hom hx) (θ'.hasDegree_hom hy)).trans
      (congrArg _ (congrArg₂ (fun x y => (m.mul _).app U x y) (θ.hom_union w U x x').symm
        (θ'.hom_union w U y y').symm)))).trans (map_zsmul _ _ _))

end Product

variable {a b c : ℤ} {i : Fin a.natAbs → Fin c.natAbs} {j : Fin b.natAbs → Fin c.natAbs}
  (h : IsSplit i j)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {K : ModelWithCorners ℝ E H} [K.Boundaryless] {Z : Type}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z]

/-- The product of the Fock spaces of copies of a bordism. -/
def LineBordism.copiesProduct {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S}
    (B : LineBordism Y₀ Y₁) :
    LocalSystem.Product (B.fockSystem a) (B.fockSystem b) (B.fockSystem c) where
  app s := ((B.pieces s).isUnion_copies h).union
  app_parity s := Fock.Iso.parity_union _
  isFlat_app s := by
    filter_upwards [B.eventually_exists_isTransport s] with t ⟨φ, hφ⟩ v w
    have e n : (B.fockSystem n).transport s t = (hφ.isIso.copies n).iso.map := hφ.transport_eq n
    rw [e, e, e]
    exact (Fock.Iso.map_union (fun _ => rfl) (fun _ => rfl) v w).symm

theorem LineObject.copiesProduct_one {S : Supermanifold.{0}} (Y : LineObject S) (s : S.space) :
    (Y.refl.copiesProduct h).app s (LineBordism.fockOne a Y s) (LineBordism.fockOne b Y s) =
      LineBordism.fockOne c Y s := by
  refine (Fock.Iso.union_toSpace _ 1 1).trans (congrArg _ ?_)
  rw [map_one, map_one, mul_one]

theorem LineBordism.Map.IsUnion.fock_copiesProduct {S : Supermanifold.{0}}
    {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
    {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D}
    (w : φ.IsUnion ψ) (s : S.space) (x : B.Fock a s) {y : B.Fock b s} {x' : C.Fock a s}
    (y' : C.Fock b s) {p q : ℕ} (hy : Fock.Pieces.parity _ y = (-1 : ℤ) ^ p • y)
    (hx : Fock.Pieces.parity _ x' = (-1 : ℤ) ^ q • x') :
    w.fock c s ((B.copiesProduct h).app s x y) ((C.copiesProduct h).app s x' y') =
      (-1 : ℤ) ^ (p * q) • (D.copiesProduct h).app s (w.fock a s x x') (w.fock b s y y') :=
  Fock.Iso.union_union (U₁ := (isUnion_copies (B.pieces s) h).iso)
    (U₂ := (isUnion_copies (C.pieces s) h).iso) (U := ((w.pieces s).copies c).iso)
    (V₁ := ((w.pieces s).copies a).iso) (V₂ := ((w.pieces s).copies b).iso)
    (V := (isUnion_copies (D.pieces s) h).iso) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) x y' hy hx

/-- The twist of the Fock spaces of copies of bordisms is a tensor product. -/
def cliffordProduct : LineTwist.Product ((flatCliffordTwist a).toLineTwist K Z)
    ((flatCliffordTwist b).toLineTwist K Z) ((flatCliffordTwist c).toLineTwist K Z) where
  mul B := (B.toLineBordism.copiesProduct h).onSections
  isTensor_mul _ := LocalSystem.Product.isTensor_onSections fun _ => Fock.Iso.bijective_union _
  map_mul {_ _ f _ _ _ _ _ B} _ _ x y := LocalSystem.Map.pullback_mul
    (fun t v w => Fock.Iso.symm_map_eq ((Fock.Iso.map_union (fun _ => rfl) (fun _ => rfl) _ _).trans
      (congrArg₂ (fun v w => (B.toLineBordism.copiesProduct h).app (f t) v w)
        (Fock.Iso.map_symm_map _ v) (Fock.Iso.map_symm_map _ w)))) x y
  glue_mul g _ x₂ _ _ y₁ _ _ hx hy := LocalSystem.Product.mul_mul_mul_comm
    (fun s _ v₁ u₂ _ p q hu hv => (((g.isGluing.pieces s).copies a).glue_union
      ((g.isGluing.pieces s).copies b) ((g.isGluing.pieces s).copies c) (isUnion_copies _ h)
        (isUnion_copies _ h) (isUnion_copies _ h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) u₂ v₁ hv hu).trans
            (congrArg ((-1 : ℤ) ^ · • _) (mul_comm q p))) hx hy y₁ x₂
  mul_one A := (LocalSystem.Product.mul_toSection _ ((flatCliffordTwist a).isFlat_one_on A.1 ⊤)
    ((flatCliffordTwist b).isFlat_one_on A.1 ⊤)).trans
    (Subtype.ext (funext fun s => congrArg (1 ⊗ₜ ·) (A.1.copiesProduct_one h s.1)))
  union_mul w _ x _ _ y' _ _ hx hy := LocalSystem.Product.mul_mul_mul_comm
    (fun s _ v₁ u₂ _ p q hu hv => (w.isUnion.fock_copiesProduct h s u₂ v₁ hv hu).trans
      (congrArg ((-1 : ℤ) ^ · • _) (mul_comm q p))) hx hy y' x

end

end Supermanifold

end

