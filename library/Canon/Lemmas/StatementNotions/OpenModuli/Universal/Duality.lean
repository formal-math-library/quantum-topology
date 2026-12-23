/-
An interval of open surfaces is dual to its opposite.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.FreeContravariant
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Zigzag
import Canon.Lemmas.StatementNotions.OpenModuli.QuasiEquivalence
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Functor

/-!
# Duals of intervals

When an object `P'` pairs with the last factor `P` of an object, a morphism into that object becomes
a morphism from the source beside `P'`; a copairing that satisfies the zigzag law moves it back. In
the category of open surfaces the interval from `p` to `q` and its opposite are such objects.

## Main definitions

* `StatementNotions.OpenModuli.Universal.bend`: a factor of the target moved to the source.
* `StatementNotions.OpenModuli.Universal.unbend`: the way back.
* `StatementNotions.OpenModuli.Universal.pairLast`, `StatementNotions.OpenModuli.Universal.copair`: the
  pairing and the copairing of open surfaces.

## Main results

* `StatementNotions.OpenModuli.Universal.isHomologyIso_of_retract_sign`: a retract up to signs of a
  quasi-isomorphism is a quasi-isomorphism.
* `StatementNotions.OpenModuli.Universal.unbend_bend`: moving a factor to the source and back.
-/

universe v u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension TheoryCalabiYau GComplex

section Retract

variable {R : Type u} [CommRing R]

/-- A retract up to Koszul signs of a quasi-isomorphism is a quasi-isomorphism. -/
theorem isHomologyIso_of_retract_sign {C D : GComplex.{u, v} R} {X Y : Type v} [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] {dX : X →ₗ[R] X} {dY : Y →ₗ[R] Y}
    {g : C.carrier →ₗ[R] D.carrier} {g' : X →ₗ[R] Y} (hg : g ∘ₗ C.d = D.d ∘ₗ g)
    (hdeg : ∀ {m x}, x ∈ C.deg m → g x ∈ D.deg m) (n : ℤ) (i : C.carrier →ₗ[R] X)
    (r : X →ₗ[R] C.carrier) (j : D.carrier →ₗ[R] Y) (s : Y →ₗ[R] D.carrier)
    (hi : ∀ x, dX (i x) = koszul R n • i (C.d x)) (hr : ∀ x, r (dX x) = C.d (r x))
    (hj : ∀ y, dY (j y) = koszul R n • j (D.d y)) (hs : ∀ y, s (dY y) = D.d (s y))
    (hri : ∀ {m x}, x ∈ C.deg m → r (i x) = koszul R (m * n) • x)
    (hsj : ∀ {m y}, y ∈ D.deg m → s (j y) = koszul R (m * n) • y)
    (hji : ∀ x, g' (i x) = j (g x)) (hsr : ∀ x, g (r x) = s (g' x))
    (h : IsHomologyIso dX dY g') : IsHomologyIso C.d D.d g := by
  have ht : ∀ (E : GComplex.{u, v} R) (x : E.carrier), E.d (E.scale (fun m => koszul R (m * n)) x) =
      koszul R n • E.scale (fun m => koszul R (m * n)) (E.d x) := fun E => by
    refine E.induction (by simp) (fun {m x} hx => ?_) fun x y hx hy => by
      simp only [map_add, hx, hy, smul_add]
    rw [E.scale_apply _ hx, E.scale_apply _ (E.d_mem hx), map_smul, smul_smul, ← koszul_add]
    exact congrArg (koszul R · • E.d x) (by ring)
  have hc : ∀ x, g (C.scale (fun m => koszul R (m * n)) x) =
      D.scale (fun m => koszul R (m * n)) (g x) := by
    refine C.induction (by simp) (fun {m x} hx => ?_) fun x y hx hy => by
      simp only [map_add, hx, hy]
    rw [C.scale_apply _ hx, D.scale_apply _ (hdeg hx), map_smul]
  refine IsHomologyIso.of_retract hg (i ∘ₗ C.scale fun m => koszul R (m * n)) r
    (j ∘ₗ D.scale fun m => koszul R (m * n)) s (fun x => ?_) hr (fun y => ?_) hs ?_ ?_
    (fun x => ?_) hsr h
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hi, ht, map_smul, smul_smul, koszul_self,
      one_smul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hj, ht, map_smul, smul_smul, koszul_self,
      one_smul]
  · refine C.induction (by simp) (fun {m x} hx => ?_) fun x y hx hy => by
      simp only [map_add, hx, hy]
    rw [LinearMap.comp_apply, C.scale_apply _ hx, map_smul, map_smul, hri hx, smul_smul,
      koszul_self, one_smul]
  · refine D.induction (by simp) (fun {m x} hx => ?_) fun x y hx hy => by
      simp only [map_add, hx, hy]
    rw [LinearMap.comp_apply, D.scale_apply _ hx, map_smul, map_smul, hsj hx, smul_smul,
      koszul_self, one_smul]
  · rw [LinearMap.comp_apply, hji, hc, LinearMap.comp_apply]

end Retract

section Bend

variable {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B] [Linear R B]
  [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] {X Y Z P P' U : B}

theorem comp_tensorHom_id (f : X ⟶ Y) (g : Y ⟶ Z) (P : B) :
    tensorHom (f ≫ g) (𝟙 P) = tensorHom f (𝟙 P) ≫ tensorHom g (𝟙 P) := by
  induction f using DirectSum.Decomposition.inductionOn (homDeg X Y) with
  | zero => simp
  | homogeneous f =>
    rw [tensorHom_comp _ _ f.2 (id_mem P), mul_zero, Int.negOnePow_zero, one_smul,
      Category.comp_id]
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, hf, hf']

variable (X) in
/-- A morphism into `Z` as a morphism into `Y`, when `ε` pairs `Z` with `P'`. -/
def bend (ε : tensorObj Z P' ⟶ Y) : (X ⟶ Z) →ₗ[R] (tensorObj X P' ⟶ Y) :=
  Linear.rightComp R (tensorObj X P') ε ∘ₗ tensorHom.flip (𝟙 P')

theorem d_bend {e : ℤ} {ε : tensorObj Z P' ⟶ Y} (hε : ε ∈ homDeg _ _ e)
    (hd : ChainDGCategory.d _ _ ε = 0) (φ : X ⟶ Z) : ChainDGCategory.d _ _ (bend X ε φ) =
      e.negOnePow • bend X ε (ChainDGCategory.d _ _ φ) := by
  show ChainDGCategory.d _ _ (tensorHom φ (𝟙 P') ≫ ε) =
    e.negOnePow • (tensorHom (ChainDGCategory.d _ _ φ) (𝟙 P') ≫ ε)
  have hi : ChainDGCategory.d _ _ (𝟙 P') = 0 := (closed B).id_mem P'
  rw [d_comp _ hε, hd, Limits.comp_zero, zero_add]
  congr 2
  induction φ using DirectSum.Decomposition.inductionOn (homDeg X Z) with
  | zero => simp
  | homogeneous φ => rw [d_tensorHom _ φ.2, hi, map_zero, smul_zero, add_zero]
  | add φ ψ hφ hψ => simp only [map_add, LinearMap.add_apply, hφ, hψ]

/-- A morphism from `X ⊗ P'` as a morphism from `X`. -/
def unbend (η : X ⟶ tensorObj (tensorObj X P') P) (κ : tensorObj Y P ⟶ Z) :
    (tensorObj X P' ⟶ Y) →ₗ[R] (X ⟶ Z) :=
  Linear.leftComp R Z η ∘ₗ Linear.rightComp R _ κ ∘ₗ tensorHom.flip (𝟙 P)

theorem d_unbend {η : X ⟶ tensorObj (tensorObj X P') P} {κ : tensorObj Y P ⟶ Z}
    (hη : ChainDGCategory.d _ _ η = 0) (hκ : closedDegZero B κ) (ψ : tensorObj X P' ⟶ Y) :
    ChainDGCategory.d _ _ (unbend η κ ψ) = unbend η κ (ChainDGCategory.d _ _ ψ) := by
  have hi : ChainDGCategory.d _ _ (𝟙 P) = 0 := (closed B).id_mem P
  show ChainDGCategory.d _ _ (η ≫ tensorHom ψ (𝟙 P) ≫ κ) =
    η ≫ tensorHom (ChainDGCategory.d _ _ ψ) (𝟙 P) ≫ κ
  induction ψ using DirectSum.Decomposition.inductionOn (homDeg (tensorObj X P') Y) with
  | zero => simp
  | homogeneous ψ =>
    rw [← Category.assoc, d_comp _ hκ.1, hκ.2, Limits.comp_zero, zero_add, Int.negOnePow_zero,
      one_smul, d_comp _ (tensorHom_mem ψ.2 (id_mem P)), hη, Limits.zero_comp, smul_zero, add_zero,
      d_tensorHom _ ψ.2, hi, map_zero, smul_zero, add_zero, Category.assoc]
  | add φ ψ hφ hψ =>
    simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add, hφ, hψ]

/-- Moving an object from the target to the source and back. -/
theorem unbend_bend {ρ : X ⟶ tensorObj X U} {ρ' : Z ⟶ tensorObj Z U} {φ : X ⟶ Z}
    (hρ : ρ ≫ tensorHom φ (𝟙 U) = φ ≫ ρ') {c : U ⟶ tensorObj P' P} {m n : ℤ}
    (hc : c ∈ homDeg _ _ n) {ε : tensorObj Z P' ⟶ Y} {κ : tensorObj Y P ⟶ Z}
    (h : ρ' ≫ tensorHom (𝟙 Z) c ≫ (associator Z P' P).inv ≫ tensorHom ε (𝟙 P) ≫ κ = 𝟙 Z)
    (hφ : φ ∈ homDeg _ _ m) {η : X ⟶ tensorObj (tensorObj X P') P}
    (hη : η = ρ ≫ tensorHom (𝟙 X) c ≫ (associator X P' P).inv) :
    unbend η κ (bend X ε φ) = (m * n).negOnePow • φ := by
  subst hη
  show (ρ ≫ tensorHom (𝟙 X) c ≫ (associator X P' P).inv) ≫
    tensorHom (tensorHom φ (𝟙 P') ≫ ε) (𝟙 P) ≫ κ = (m * n).negOnePow • φ
  have h₂ : (associator X P' P).inv ≫ tensorHom (tensorHom φ (𝟙 P')) (𝟙 P) =
      tensorHom φ (𝟙 (tensorObj P' P)) ≫ (associator Z P' P).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, associator_naturality, tensorHom_id]
  have h₃ : tensorHom (𝟙 X) c ≫ tensorHom φ (𝟙 (tensorObj P' P)) = tensorHom φ c := by
    rw [Splitting.tensorHom_comp_zero _ _ (id_mem X), Category.id_comp, Category.comp_id]
  have h₄ : tensorHom φ (𝟙 U) ≫ tensorHom (𝟙 Z) c = (m * n).negOnePow • tensorHom φ c := by
    rw [tensorHom_comp _ _ hφ hc, Category.comp_id, Category.id_comp]
  have h₅ : tensorHom φ c = (m * n).negOnePow • (tensorHom φ (𝟙 U) ≫ tensorHom (𝟙 Z) c) := by
    rw [h₄, smul_smul, Int.units_mul_self, one_smul]
  rw [comp_tensorHom_id]
  simp only [Category.assoc]
  rw [← Category.assoc (associator X P' P).inv, h₂, ← Category.assoc (tensorHom (𝟙 X) c),
    ← Category.assoc (tensorHom (𝟙 X) c), h₃, h₅]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  rw [← Category.assoc ρ, hρ, Category.assoc, h, Category.comp_id]

end Bend

section Unit

open StrictUnitalDGSymmetricMonoidalCategory

/-- The union with the strict unit object is natural. -/
theorem tensor_unit_comp {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B]
    [Linear R B] [ChainDGCategory R B] [StrictUnitalDGSymmetricMonoidalCategory R B] {X Y : B}
    (φ : X ⟶ Y) : eqToHom (tensor_unit (R := R) X).symm ≫ tensorHom (R := R) φ (𝟙 unit) =
      φ ≫ eqToHom (tensor_unit Y).symm := by
  have h := tensorHom_unit (R := R) φ
  rw [← cancel_mono (eqToHom (tensor_unit (R := R) Y)), Category.assoc, h]
  simp

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- The category of open surfaces has a strict unit object. -/
@[implicit_reducible]
def openUnital : StrictUnitalDGSymmetricMonoidalCategory K (Open K d L) :=
  fullStrictUnital _ OpenClosed.hasNoClosed_tensorObj rfl

/-- The object without intervals. -/
def emptyObject : Open K d L := ⟨OpenClosed.empty K d L, rfl⟩

theorem tensor_emptyObject (X : Open K d L) : tensorObj X emptyObject = X :=
  (openUnital (K := K) (d := d) (L := L)).tensor_unit X

theorem comp_tensor_emptyObject {X Y : Open K d L} (φ : X ⟶ Y) :
    eqToHom (tensor_emptyObject X).symm ≫ tensorHom φ (𝟙 emptyObject) =
      φ ≫ eqToHom (tensor_emptyObject Y).symm :=
  letI := openUnital (K := K) (d := d) (L := L)
  tensor_unit_comp φ

/-- Strips that keep every position are the identity of equal objects. -/
theorem relabelHom_eq_eqToHom {X Y : Open K d L} (h : X = Y)
    (e : BoundaryIso X.obj.boundary Y.obj.boundary) (he : ∀ o, (e.intervals o).val = o.val) :
    relabelHom e = eqToHom h := by
  subst h
  rw [show e = BoundaryIso.refl _ from boundaryIso_ext X.property fun o => he o, relabelHom_refl,
    eqToHom_refl]

theorem openObject_nil : (openObject [] : Open K d L) = emptyObject := by
  obtain ⟨a, ha⟩ := exists_eq_openObject (emptyObject : Open K d L)
  have h : a.length = 0 := congrArg (fun X : Open K d L => X.obj.boundary.numOpen) ha.symm
  rw [ha, List.length_eq_zero_iff.1 h]

theorem tensor_openObject_nil (X : Open K d L) : tensorObj X (openObject []) = X := by
  rw [openObject_nil, tensor_emptyObject]

theorem comp_tensor_openObject_nil {X Y : Open K d L} (φ : X ⟶ Y) :
    eqToHom (tensor_openObject_nil X).symm ≫ tensorHom φ (𝟙 (openObject [])) =
      φ ≫ eqToHom (tensor_openObject_nil Y).symm := by
  have key : ∀ (U : Open K d L) (h : ∀ X : Open K d L, tensorObj X U = X), U = emptyObject →
      eqToHom (h X).symm ≫ tensorHom φ (𝟙 U) = φ ≫ eqToHom (h Y).symm := by
    rintro U h rfl
    exact comp_tensor_emptyObject φ
  exact key _ tensor_openObject_nil openObject_nil

theorem eqToHom_eq_appendInv (a : List (L × L)) :
    eqToHom (tensor_openObject_nil (openObject a : Open K d L)).symm =
      permHom (IntervalPerm.ofEq (List.append_nil a).symm) ≫ appendInv a [] := by
  refine Eq.trans (relabelHom_eq_eqToHom _ _ fun o => ?_).symm (relabelHom_comp _ _).symm
  rfl

end Unit

section Zigzag

variable {L : Type u} {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- The copairing of an interval and its opposite. -/
def copair (p q : L) : (openObject [] : Open K d L) ⟶
    tensorObj (openObject [(q, p)]) (openObject [(p, q)]) :=
  discCell (.copairing q p) ≫ appendInv [(q, p)] [(p, q)]

/-- The last of the intervals paired with its opposite. -/
def pairLast (b : List (L × L)) (p q : L) :
    tensorObj (openObject (b ++ [(p, q)]) : Open K d L) (openObject [(q, p)]) ⟶ openObject b :=
  (appendHom (b ++ [(p, q)]) [(q, p)] ≫ permHom (IntervalPerm.ofEq
    (show (b ++ [(p, q)]) ++ [(q, p)] = b ++ (Disc.pairing p q).source from
      List.append_assoc _ _ _))) ≫ discHom (.pairing p q) b ≫
        permHom (IntervalPerm.ofEq (List.append_nil b))

theorem appendHom_appendInv (a b : List (L × L)) : appendHom a b ≫ appendInv a b =
    𝟙 (tensorObj (openObject a : Open K d L) (openObject b)) :=
  (relabelHom_comp (X := tensorObj (openObject a) (openObject b)) (Y := openObject (a ++ b))
    (Z := tensorObj (openObject a) (openObject b)) _ _).trans
      ((congrArg _ (BoundaryIso.self_trans_symm _)).trans (relabelHom_refl _))

theorem appendInv_discCell (g : Disc L) (a : List (L × L)) :
    appendInv a g.source ≫ tensorHom (𝟙 (openObject a : Open K d L)) (discCell g) =
      discHom g a ≫ appendInv a g.target := by
  have h := congrArg (fun f => appendInv a g.source ≫ f ≫ appendInv a g.target)
    (appendHom_discHom (K := K) (d := d) g a)
  simp only [Category.assoc] at h
  rw [appendHom_appendInv, Category.comp_id, ← Category.assoc (appendInv _ _),
    appendInv_appendHom, Category.id_comp] at h
  exact h.symm

theorem appendInv_assoc (a b c : List (L × L)) :
    appendInv a (b ++ c) ≫ tensorHom (𝟙 (openObject a : Open K d L)) (appendInv b c) ≫
        (associator (openObject a) (openObject b) (openObject c)).inv ≫
          tensorHom (appendHom a b) (𝟙 (openObject c)) ≫ appendHom (a ++ b) c =
      permHom (IntervalPerm.ofEq (List.append_assoc a b c).symm) := by
  have h := congrArg (fun f => f ≫ permHom (IntervalPerm.ofEq (List.append_assoc a b c).symm))
    (appendHom_assoc (K := K) (d := d) a b c)
  have hi : ∀ (a b : List (L × L)) (h : a = b), (permHom (IntervalPerm.ofEq h) :
      (openObject a : Open K d L) ⟶ _) ≫ permHom (IntervalPerm.ofEq h.symm) = 𝟙 _ := by
    rintro a _ rfl
    exact (permHom_comp _ _).trans (permHom_refl a)
  simp only [Category.assoc, hi, Category.comp_id] at h
  rw [h, Iso.inv_hom_id_assoc, ← Category.assoc (tensorHom _ _) (tensorHom _ _),
    Splitting.tensorHom_comp_zero _ _ (id_mem _), appendInv_appendHom, Category.comp_id,
    tensorHom_id, Category.id_comp, ← Category.assoc, appendInv_appendHom, Category.id_comp]

theorem permHom_ofEq_tensorHom {a b : List (L × L)} (h : a = b) (c : List (L × L)) :
    tensorHom (permHom (IntervalPerm.ofEq h) : (openObject a : Open K d L) ⟶ _)
        (𝟙 (openObject c)) ≫ appendHom b c =
      appendHom a c ≫ permHom (IntervalPerm.ofEq (congrArg (· ++ c) h)) := by
  subst h
  have e : ∀ c : List (L × L), permHom (IntervalPerm.ofEq rfl) = 𝟙 (openObject c : Open K d L) :=
    permHom_refl
  rw [e, e, tensorHom_id, Category.id_comp, Category.comp_id]

theorem zigzag_tensor (b : List (L × L)) (p q : L) :
    eqToHom (tensor_openObject_nil (openObject (b ++ [(p, q)]) : Open K d L)).symm ≫
      tensorHom (𝟙 (openObject (b ++ [(p, q)]))) (copair p q) ≫
        (associator (openObject (b ++ [(p, q)])) (openObject [(q, p)]) (openObject [(p, q)])).inv ≫
          tensorHom (pairLast b p q) (𝟙 (openObject [(p, q)])) ≫ appendHom b [(p, q)] =
            𝟙 (openObject (b ++ [(p, q)])) := by
  let g : Disc L := .copairing q p
  let h : Disc L := .pairing p q
  let c : List (L × L) := b ++ [(p, q)]
  have h₁ : tensorHom (𝟙 (openObject c : Open K d L)) (copair p q) =
      tensorHom (𝟙 (openObject c)) (discCell g) ≫
        tensorHom (𝟙 (openObject c)) (appendInv [(q, p)] [(p, q)]) :=
    (TheoryCalabiYau.tensorHom_id_comp _ _).symm
  have h₂ : tensorHom (pairLast b p q : _ ⟶ (openObject b : Open K d L)) (𝟙 (openObject [(p, q)])) ≫
      appendHom b [(p, q)] = tensorHom (appendHom c [(q, p)]) (𝟙 (openObject [(p, q)])) ≫
        appendHom (c ++ [(q, p)]) [(p, q)] ≫
          permHom (IntervalPerm.ofEq (congrArg (· ++ [(p, q)]) (show c ++ [(q, p)] =
            b ++ h.source from List.append_assoc _ _ _))) ≫ betweenHom h b [(p, q)] ≫
              permHom (IntervalPerm.ofEq (congrArg (· ++ [(p, q)]) (List.append_nil b))) := by
    rw [pairLast, comp_tensorHom_id, comp_tensorHom_id, comp_tensorHom_id]
    simp only [Category.assoc]
    refine congrArg (tensorHom (appendHom c [(q, p)]) (𝟙 (openObject [(p, q)])) ≫ ·) ?_
    refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (permHom_ofEq_tensorHom _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (appendHom_betweenHom h b [(p, q)]).symm).trans (Category.assoc _ _ _))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (permHom_ofEq_tensorHom _ _)).trans
      (Category.assoc _ _ _))
  have key : ∀ {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Open K d L} {r : A₀ ⟶ A₂} {s : A₀ ⟶ A₁} {i : A₁ ⟶ A₂}
      {t : A₂ ⟶ A₃} {u : A₁ ⟶ A₄} {i' : A₄ ⟶ A₃} {t' : A₃ ⟶ A₅} {a : A₅ ⟶ A₆} {v : A₆ ⟶ A₇}
      {j : A₇ ⟶ A₈} {π : A₄ ⟶ A₈}, r = s ≫ i → i ≫ t = u ≫ i' → i' ≫ t' ≫ a ≫ v ≫ j = π →
      ∀ {A₉ : Open K d L} (w : A₈ ⟶ A₉), r ≫ (t ≫ t') ≫ a ≫ (v ≫ j ≫ w) = s ≫ u ≫ π ≫ w := by
    intro A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ r s i t u i' t' a v j π hr ht hπ A₉ w
    subst hr hπ
    simp only [Category.assoc]
    rw [← Category.assoc i, ht]
    simp only [Category.assoc]
  rw [h₁, h₂]
  refine (key (eqToHom_eq_appendInv c) (appendInv_discCell g c)
    (appendInv_assoc c [(q, p)] [(p, q)]) _).trans (Eq.trans ?_ (zigzagHom_beside p q b))
  refine congrArg (_ ≫ ·) (congrArg (discHom g c ≫ ·) ((permHom_comp_assoc _ _ _).trans ?_))
  exact congrArg (· ≫ _) (congrArg permHom (IntervalPerm.ext_pos fun i => rfl))

end Zigzag

section Closed

theorem closed_comp {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B] [Linear R B]
    [ChainDGCategory R B] {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {m n : ℤ}
    (hf : f ∈ homDeg X Y m ∧ ChainDGCategory.d X Y f = 0)
    (hg : g ∈ homDeg Y Z n ∧ ChainDGCategory.d Y Z g = 0) :
    f ≫ g ∈ homDeg X Z (m + n) ∧ ChainDGCategory.d X Z (f ≫ g) = 0 :=
  ⟨comp_mem hf.1 hg.1, (closed B).comp_mem f g hf.2 hg.2⟩

theorem closed_eqToHom {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B]
    [Linear R B] [ChainDGCategory R B] {X Y : B} (h : X = Y) : closedDegZero B (eqToHom h) := by
  subst h
  exact (closedDegZero B).id_mem X

theorem closed_tensorHom {R : Type*} [CommRing R] {B : Type*} [Category* B] [Preadditive B]
    [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B] {X X' Y Y' : B}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {m n : ℤ} (hf : f ∈ homDeg X X' m ∧ ChainDGCategory.d X X' f = 0)
    (hg : g ∈ homDeg Y Y' n ∧ ChainDGCategory.d Y Y' g = 0) :
    tensorHom f g ∈ homDeg _ _ (m + n) ∧ ChainDGCategory.d _ _ (tensorHom f g) = 0 :=
  ⟨tensorHom_mem hf.1 hg.1, by
    rw [d_tensorHom _ hf.1, hf.2, hg.2, map_zero, map_zero, LinearMap.zero_apply, smul_zero,
      add_zero]⟩

variable {L : Type u} {K : Type u} [Field K] [CharZero K] {d : ℤ} (p q : L)

theorem closed_appendInv (a b : List (L × L)) :
    closedDegZero (Open K d L) (appendInv a b) :=
  closedDegZero_relabelHom (X := openObject (a ++ b)) (Y := tensorObj (openObject a) (openObject b))
    (appendIso a b).symm

theorem closed_copair : (copair p q : (openObject [] : Open K d L) ⟶ _) ∈ homDeg _ _ (-d) ∧
    ChainDGCategory.d _ _ (copair p q : (openObject [] : Open K d L) ⟶ _) = 0 :=
  add_zero (-d) ▸ closed_comp (f := discCell (.copairing q p)) ⟨discCell_mem _,
    d_discCell_small _ (by simp [Disc.branes])⟩ (closed_appendInv [(q, p)] [(p, q)])

theorem closed_pairLast (b : List (L × L)) :
    (pairLast b p q : _ ⟶ (openObject b : Open K d L)) ∈ homDeg _ _ d ∧
      ChainDGCategory.d _ _ (pairLast b p q : _ ⟶ (openObject b : Open K d L)) = 0 := by
  let h : Disc L := .pairing p q
  have hd : ChainDGCategory.d _ _ (discHom h b : (openObject (b ++ h.source) : Open K d L) ⟶ _) =
      0 := by
    rw [d_discHom, d_discCell_small h (by simp [h, Disc.branes]), map_zero, Limits.zero_comp,
      Limits.comp_zero]
  have := closed_comp (closed_comp (closedDegZero_appendHom (K := K) (d := d) (b ++ [(p, q)])
    [(q, p)]) (closedDegZero_permHom (K := K) (d := d) (IntervalPerm.ofEq
      (show (b ++ [(p, q)]) ++ [(q, p)] = b ++ h.source from List.append_assoc _ _ _))))
        (closed_comp ⟨discHom_mem h b, hd⟩ (closedDegZero_permHom (K := K) (d := d)
          (IntervalPerm.ofEq (show b ++ h.target = b from List.append_nil b))))
  rw [show (0 : ℤ) + 0 + (h.deg d + 0) = d by simp [h, Disc.deg]] at this
  exact this

/-- The copairing beside an object. -/
def copairBeside (X : Open K d L) :
    X ⟶ tensorObj (tensorObj X (openObject [(q, p)])) (openObject [(p, q)]) :=
  eqToHom (tensor_openObject_nil X).symm ≫ tensorHom (𝟙 X) (copair p q) ≫
    (associator X (openObject [(q, p)]) (openObject [(p, q)])).inv

theorem d_copairBeside (X : Open K d L) : ChainDGCategory.d _ _ (copairBeside p q X) = 0 :=
  (closed_comp (closed_eqToHom (tensor_openObject_nil X).symm) (closed_comp
    (closed_tensorHom ((closedDegZero (Open K d L)).id_mem X) (closed_copair p q))
      (closedDegZero_relabelHom (X := tensorObj X (tensorObj (openObject [(q, p)])
        (openObject [(p, q)]))) (Y := tensorObj (tensorObj X (openObject [(q, p)]))
          (openObject [(p, q)])) (BoundaryIso.assoc _ _ _).symm))).2

theorem unbend_bend_open (X : Open K d L) (b : List (L × L)) {m : ℤ}
    {φ : X ⟶ openObject (b ++ [(p, q)])} (hφ : φ ∈ homDeg _ _ m) :
    unbend (copairBeside p q X) (appendHom b [(p, q)]) (bend X (pairLast b p q) φ) =
      (m * d).negOnePow • φ := by
  have h := unbend_bend (comp_tensor_openObject_nil φ) (closed_copair p q).1
    (zigzag_tensor b p q) hφ (η := copairBeside p q X) rfl
  rwa [mul_neg, Int.negOnePow_neg] at h

end Closed

end StatementNotions.OpenModuli.Universal

end
