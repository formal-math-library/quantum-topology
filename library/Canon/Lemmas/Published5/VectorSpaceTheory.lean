/-
The tensor product of vector spaces as a theory of marked surfaces.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.PrOperad.CellMap.Cells
import Canon.Lemmas.Published5.VectorSpaceTensor

/-!
# The theory of vector spaces

Every surface has the category of vector spaces as its value, and surfaces that are embedded in one
act by the tensor product.  The isomorphisms are those that send pure tensors to pure tensors.

* `Published5.VectorSpaces.TensorHom K α`: a morphism of families of categories that forms tensor
  products over the fibres of `α`; `Published5.VectorSpaces.tensorHom K α`: one such morphism.
* `Published5.VectorSpaces.tensorTheory K`: the map from marked surfaces to locally presentable
  linear categories.
* `Published5.VectorSpaces.tensorTheory_app`: its value at a triangle of embeddings.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.MarkedPointSurface
open InfinityCat

noncomputable section

namespace Published5.VectorSpaces

variable (K : Type w) [Field K]

/-- `n` copies of the category of vector spaces. -/
abbrev spaces (n : ℕ) : PrOp.Fam.{w} K :=
  ⟨n, fun _ => {
    carrier := ModuleCat.{w} K
    isLocallyPresentable := isLocallyPresentable_moduleCat K }⟩

variable {K}

variable (K) in
/-- A morphism that forms tensor products over the fibres of the map `α`. -/
structure TensorHom {m n : ℕ} (α : Fin m → Option (Fin n)) where
  /-- The morphism. -/
  hom : spaces K m ⟶ spaces K n
  index_eq : hom.1.1 = fun o => o.bind α
  /-- The pure tensors. -/
  pure (V : Fin m → ModuleCat.{w} K) (j : Fin n) :
    MultilinearMap K (fun i : {i // α i = some j} => V i.1)
      ((Hom.functor hom).obj V j : ModuleCat K)
  map_pure {V W : Fin m → ModuleCat.{w} K} (f : V ⟶ W) (j : Fin n)
      (x : ∀ i : {i // α i = some j}, V i.1) :
    ((Hom.functor hom).map f j : (_ : ModuleCat K) ⟶ _) (pure V j x) = pure W j fun i => f i.1 (x i)
  isTensor (V : Fin m → ModuleCat.{w} K) (j : Fin n) : IsTensor (pure V j)

namespace TensorHom

variable (K) in
/-- The identity forms tensor products of one vector space. -/
def identity (m : ℕ) : TensorHom K (some : Fin m → Option (Fin m)) where
  hom := 𝟙 _
  index_eq := funext fun o => by cases o <;> rfl
  pure V j := {
    toFun := fun x => x ⟨j, rfl⟩
    map_update_add' := fun x i v v' => by
      obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
      simp only [Function.update_self]
      rfl
    map_update_smul' := fun x i c v => by
      obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
      simp only [Function.update_self]
      rfl }
  map_pure _ _ _ := rfl
  isTensor V j κ b :=
    letI : Unique {i : Fin m // some i = some j} :=
      ⟨⟨⟨j, rfl⟩⟩, fun i => Subtype.ext (Option.some_injective _ i.2)⟩
    ⟨(b ⟨j, rfl⟩).reindex (Equiv.piUnique κ).symm,
      Module.Basis.reindex_apply (b ⟨j, rfl⟩) (Equiv.piUnique κ).symm⟩

/-- The pure tensors of a tuple of vectors. -/
def tuple {m n : ℕ} {α : Fin m → Option (Fin n)} (T : TensorHom K α) (V : Fin m → ModuleCat.{w} K)
    (x : ∀ i, V i) (j : Fin n) : ((Hom.functor T.hom).obj V j : ModuleCat K) :=
  T.pure V j fun i => x i.1

variable (K) in
/-- The tensor products over the fibres of a map. -/
def pi {m n : ℕ} (α : Fin m → Option (Fin n)) : TensorHom K α where
  hom := Hom.mk' α (fun j => tensorFunctor K {i // α i = some j})
    fun _ => isCocontinuousMultilinear_tensorFunctor K
  index_eq := rfl
  pure _ _ := PiTensorProduct.tprod K
  map_pure _ _ _ := PiTensorProduct.map_tprod _ _
  isTensor _ _ _ b := ⟨Basis.piTensorProduct b, Basis.piTensorProduct_apply b⟩

/-! ### Composites -/

section Composite

variable {l m n : ℕ} {α : Fin l → Option (Fin m)} {β : Fin m → Option (Fin n)}
  {γ : Fin l → Option (Fin n)} (h : ∀ i, (α i).bind β = γ i)

/-- The fibres of a composite map. -/
def fibre {p : Fin n} (j : {j // β j = some p}) (i : {i // α i = some j.1}) :
    {i // γ i = some p} :=
  ⟨i.1, by rw [← h, i.2]; exact j.2⟩

theorem fibre_bijective (p : Fin n) : Function.Bijective
    fun q : Σ j : {j // β j = some p}, {i // α i = some j.1} => fibre h q.1 q.2 := by
  constructor
  · rintro ⟨⟨j, hj⟩, i, hi⟩ ⟨⟨j', hj'⟩, i', hi'⟩ e
    obtain rfl : i = i' := congrArg Subtype.val e
    obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans hi')
    rfl
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 ((h i).trans hi)
    exact ⟨⟨⟨j, hj'⟩, i, hj⟩, rfl⟩

/-- The pure tensors of pure tensors. -/
def nested (T : TensorHom K α) (S : TensorHom K β) (V : Fin l → ModuleCat.{w} K) (p : Fin n) :
    MultilinearMap K (fun i : {i // γ i = some p} => V i.1)
      ((Hom.functor (T.hom ≫ S.hom)).obj V p : ModuleCat K) where
  toFun x := S.pure _ p fun j => T.pure V j.1 fun i => x (fibre h j i)
  map_update_add' x i v v' := by
    classical
    obtain ⟨q, rfl⟩ := (fibre_bijective h p).2 i
    let M := (S.pure ((Hom.functor T.hom).obj V) p).compMultilinearMap fun j => T.pure V j.1
    have e (u) := congrArg M (Function.update_comp_eq_of_injective' x (fibre_bijective h p).1 q u)
    exact (e _).trans ((M.map_update_add _ q v v').trans (congrArg₂ (· + ·) (e v).symm (e v').symm))
  map_update_smul' x i c v := by
    classical
    obtain ⟨q, rfl⟩ := (fibre_bijective h p).2 i
    let M := (S.pure ((Hom.functor T.hom).obj V) p).compMultilinearMap fun j => T.pure V j.1
    have e (u) := congrArg M (Function.update_comp_eq_of_injective' x (fibre_bijective h p).1 q u)
    exact (e _).trans ((M.map_update_smul _ q c v).trans (congrArg (c • ·) (e v).symm))

theorem isTensor_nested (T : TensorHom K α) (S : TensorHom K β) (V : Fin l → ModuleCat.{w} K)
    (p : Fin n) : IsTensor (nested h T S V p) := fun κ b => by
  choose B hB using fun j : {j // β j = some p} => T.isTensor V j.1 _ fun i => b (fibre h j i)
  obtain ⟨C, hC⟩ := S.isTensor _ p _ B
  let e : (∀ i, κ i) ≃ ∀ (j : {j // β j = some p}) (i : {i // α i = some j.1}), κ (fibre h j i) :=
    ((Equiv.ofBijective _ (fibre_bijective h p)).piCongrLeft κ).symm.trans
      (Equiv.piCurry fun (j : {j // β j = some p}) (i : {i // α i = some j.1}) => κ (fibre h j i))
  exact ⟨C.reindex e.symm, fun σ => (C.reindex_apply e.symm σ).trans ((hC (e σ)).trans
    (congrArg (S.pure _ p) (funext fun j => hB j _)))⟩

/-- There is exactly one isomorphism from the tensor products over a composite map to the composite
that sends pure tensors to pure tensors of pure tensors. -/
theorem existsUnique_cell (R : TensorHom K γ) (T : TensorHom K α) (S : TensorHom K β) :
    ∃! a : R.hom ⟶ T.hom ≫ S.hom, ∀ (V : Fin l → ModuleCat.{w} K) (p : Fin n)
      (x : ∀ i : {i // γ i = some p}, V i.1),
        (cellApp a V p : (_ : ModuleCat K) ⟶ _) (R.pure V p x) = nested h T S V p x := by
  choose e he using fun V p => (R.isTensor V p).exists_iso (isTensor_nested h T S V p)
  refine ⟨Hom.homMk ?_ (NatIso.ofComponents (fun V => Pi.isoMk fun p => e V p) fun {V W} f =>
    funext fun p => (R.isTensor V p).hom_ext fun x => ?_), fun V p x => he V p x, fun a ha => ?_⟩
  · refine R.index_eq.trans (funext fun o => ?_)
    change o.bind γ = S.hom.1.1 (T.hom.1.1 o)
    rw [T.index_eq, S.index_eq]
    cases o with
    | none => rfl
    | some i => exact (h i).symm
  · refine (congrArg (e W p).hom (R.map_pure f p x)).trans ((he W p _).trans (Eq.symm ?_))
    refine (congrArg ((Hom.functor S.hom).map ((Hom.functor T.hom).map f) p) (he V p x)).trans ?_
    refine (S.map_pure _ p _).trans (congrArg (S.pure _ p) (funext fun j => ?_))
    exact T.map_pure f j.1 _
  · exact cell_ext fun V => funext fun p => (R.isTensor V p).hom_ext fun x =>
      (ha V p x).trans (he V p x).symm

end Composite

end TensorHom

open TensorHom

/-! ### A choice of tensor products -/

open Classical in
variable (K) in
/-- Tensor products over the fibres of a map, with the identity over the identity map. -/
def tensorHom {m n : ℕ} (α : Fin m → Option (Fin n)) : TensorHom K α :=
  if h : (⟨m, some⟩ : Σ n, Fin m → Option (Fin n)) = ⟨n, α⟩ then
    Eq.rec (motive := fun s _ => TensorHom K s.2) (identity K m) h
  else pi K α

theorem tensorHom_some (m : ℕ) :
    tensorHom K (some : Fin m → Option (Fin m)) = identity K m :=
  dif_pos rfl

theorem tensorHom_hom_eq_id {m : ℕ} {α : Fin m → Option (Fin m)} (hα : α = some) :
    (tensorHom K α).hom = 𝟙 _ := by
  subst hα
  rw [tensorHom_some]
  rfl

section Cell

variable {l m n : ℕ} {α : Fin l → Option (Fin m)} {β : Fin m → Option (Fin n)}
  {γ : Fin l → Option (Fin n)} (h : ∀ i, (α i).bind β = γ i)

/-- The tensor products over a composite map are isomorphic to tensor products of tensor
products. -/
def tensorCell : (tensorHom K γ).hom ⟶ (tensorHom K α).hom ≫ (tensorHom K β).hom :=
  (existsUnique_cell h (tensorHom K γ) (tensorHom K α) (tensorHom K β)).choose

theorem tensorCell_pure (V : Fin l → ModuleCat.{w} K) (p : Fin n)
    (x : ∀ i : {i // γ i = some p}, V i.1) :
    (cellApp (tensorCell h) V p : (_ : ModuleCat K) ⟶ _) ((tensorHom K γ).pure V p x) =
      nested h (tensorHom K α) (tensorHom K β) V p x :=
  (existsUnique_cell h (tensorHom K γ) (tensorHom K α) (tensorHom K β)).choose_spec.1 V p x

theorem eq_tensorCell {a : (tensorHom K γ).hom ⟶ (tensorHom K α).hom ≫ (tensorHom K β).hom}
    (ha : ∀ (V : Fin l → ModuleCat.{w} K) (p : Fin n) (x : ∀ i : {i // γ i = some p}, V i.1),
      (cellApp a V p : (_ : ModuleCat K) ⟶ _) ((tensorHom K γ).pure V p x) =
        nested h (tensorHom K α) (tensorHom K β) V p x) : a = tensorCell h :=
  (existsUnique_cell h (tensorHom K γ) (tensorHom K α) (tensorHom K β)).choose_spec.2 a ha

/-- An isomorphism between tensor products of tensor products is the canonical one if and only if it
sends the pure tensors of pure tensors of vectors to such. -/
theorem tensorCell_comp_eq_iff {m' : ℕ} {α' : Fin l → Option (Fin m')}
    {β' : Fin m' → Option (Fin n)} (h' : ∀ i, (α' i).bind β' = γ i)
    (a : (tensorHom K α).hom ≫ (tensorHom K β).hom ⟶
      (tensorHom K α').hom ≫ (tensorHom K β').hom) :
    tensorCell h ≫ a = tensorCell h' ↔
      ∀ (V : Fin l → ModuleCat.{w} K) (x : ∀ i, V i) (p : Fin n),
        (cellApp a V p : (_ : ModuleCat K) ⟶ _)
            ((tensorHom K β).tuple _ ((tensorHom K α).tuple V x) p) =
          (tensorHom K β').tuple _ ((tensorHom K α').tuple V x) p := by
  constructor
  · intro e V x p
    have key : (cellApp (tensorCell h ≫ a) V p : (_ : ModuleCat K) ⟶ _) =
        cellApp (tensorCell h') V p := by
      rw [e]
    exact (congrArg (cellApp a V p) (tensorCell_pure h V p _)).symm.trans
      ((ConcreteCategory.congr_hom key ((tensorHom K γ).pure V p fun i => x i.1)).trans
        (tensorCell_pure h' V p _))
  · intro e
    classical
    refine eq_tensorCell h' fun V p x => ?_
    obtain ⟨y, rfl⟩ : ∃ y : ∀ i, V i, (fun i : {i // γ i = some p} => y i.1) = x :=
      ⟨fun i => if hi : γ i = some p then x ⟨i, hi⟩ else 0, funext fun i => dif_pos i.2⟩
    exact (congrArg (cellApp a V p) (tensorCell_pure h V p _)).trans (e V y p)

end Cell

theorem tensorCell_id_left {m n : ℕ} {α : Fin m → Option (Fin m)} {β : Fin m → Option (Fin n)}
    (hα : α = some) (h : ∀ i, (α i).bind β = β i)
    (e : (tensorHom K β).hom = (tensorHom K α).hom ≫ (tensorHom K β).hom) :
    tensorCell h = eqToHom e := by
  subst hα
  refine (eq_tensorCell h fun V p x => ?_).symm
  have key (T : TensorHom K some) (hT : T = identity K m) (S : TensorHom K β)
      (e : S.hom = T.hom ≫ S.hom) :
      (cellApp (eqToHom e) V p : (_ : ModuleCat K) ⟶ _) (S.pure V p x) = nested h T S V p x := by
    subst hT
    rfl
  exact key _ (tensorHom_some m) _ e

theorem tensorCell_id_right {m n : ℕ} {α : Fin m → Option (Fin n)} {β : Fin n → Option (Fin n)}
    (hβ : β = some) (h : ∀ i, (α i).bind β = α i)
    (e : (tensorHom K α).hom = (tensorHom K α).hom ≫ (tensorHom K β).hom) :
    tensorCell h = eqToHom e := by
  subst hβ
  refine (eq_tensorCell h fun V p x => ?_).symm
  have key (T : TensorHom K some) (hT : T = identity K n) (S : TensorHom K α)
      (e : S.hom = S.hom ≫ T.hom) :
      (cellApp (eqToHom e) V p : (_ : ModuleCat K) ⟶ _) (S.pure V p x) = nested h S T V p x := by
    subst hT
    rfl
  exact key _ (tensorHom_some n) _ e

/-! ### The theory -/

variable (K) in
/-- The tensor product of vector spaces, as data on the nerve of finite pointed sets. -/
def tensorData : CellMap K NFin.{w + 2} where
  obj a := spaces K (nerveEquiv a).card
  map e := (tensorHom K (nerve.homEquiv e)).hom
  cell h := tensorCell fun i => congrFun (nerve.homEquiv_comp h) i
  map_id a := tensorHom_hom_eq_id (nerve.homEquiv_id a)
  cell_idComp _ := tensorCell_id_left (nerve.homEquiv_id _) _ _
  cell_compId _ := tensorCell_id_right (nerve.homEquiv_id _) _ _
  cocycle _ _ _ _ _ _ _ _ _ V := funext fun p => by
    refine (TensorHom.isTensor _ V p).hom_ext fun x => ?_
    refine (congrArg ((Hom.functor _).map (cellApp (tensorCell _) V) p)
      (tensorCell_pure _ V p x)).trans ?_
    refine Eq.trans ?_ (congrArg (cellApp (tensorCell _) _ p) (tensorCell_pure _ V p x)).symm
    refine (TensorHom.map_pure _ _ p _).trans (Eq.trans ?_ (tensorCell_pure _ _ p _).symm)
    exact congrArg (TensorHom.pure _ _ p) (funext fun j => tensorCell_pure _ V j.1 _)

theorem tensorData_app_mk₂ {X Y Z : FinPtd.{w + 2}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {γ : Fin X.card → Option (Fin Z.card)} (h : ∀ i, (f i).bind g = γ i) :
    (tensorData K).toHom.app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      PrOp.triangle (tensorHom K f).hom (tensorHom K g).hom (tensorCell h) := by
  obtain rfl : γ = f ≫ g := funext fun i => (h i).symm
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  rw [← show t.simplex = ComposableArrows.mk₂ f g from
    CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ _ t.d₂ t.d₀]
  refine ((tensorData K).toHom_app_triangle t).trans ?_
  have key (f' : Fin X.card → Option (Fin Y.card)) (g' : Fin Y.card → Option (Fin Z.card))
      (γ' : Fin X.card → Option (Fin Z.card)) (hf : f' = f) (hg : g' = g) (hγ : γ' = f ≫ g)
      (h' : ∀ i, (f' i).bind g' = γ' i) :
      PrOp.triangle (tensorHom K f').hom (tensorHom K g').hom (tensorCell h') =
        PrOp.triangle (tensorHom K f).hom (tensorHom K g).hom (tensorCell h) := by
    subst hf hg hγ
    rfl
  exact key _ _ _ (nerve.homEquiv_edgeMk f) (nerve.homEquiv_edgeMk g) (nerve.homEquiv_edgeMk _) _

variable (K) in
/-- The tensor product of vector spaces, as a theory of marked surfaces. -/
def tensorTheory : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} K :=
  (Mkd2Op.{w + 1}).2 ≫ (tensorData K).toHom

/-- The value of the theory at a triangle of embeddings. -/
theorem tensorTheory_app {A B C : Families.{w + 1}} {F : A ⟶ B} {G : B ⟶ C} {H : A ⟶ C}
    {γ : Path H (F ≫ G)} {s : (Mkd2Op.{w + 1}).1 _⦋2⦌}
    (hs : s.1 = OperadicNerve.triangle F G γ) {α : Fin A.1 → Option (Fin B.1)}
    {β : Fin B.1 → Option (Fin C.1)} {δ : Fin A.1 → Option (Fin C.1)}
    (hα : OperadicNerve.Fam.Hom.index F = α) (hβ : OperadicNerve.Fam.Hom.index G = β)
    (h : ∀ i, (α i).bind β = δ i) :
    (tensorTheory K).app (op ⦋2⦌) s =
      PrOp.triangle (tensorHom K α).hom (tensorHom K β).hom (tensorCell h) := by
  subst hα hβ
  refine (congrArg ((tensorData K).toHom.app (op ⦋2⦌)) ?_).trans (tensorData_app_mk₂
    (X := FinPtd.of A.1) (Y := FinPtd.of B.1) (Z := FinPtd.of C.1) _ _ h)
  refine (congrArg ((OperadicNerve.proj _ _).app (op ⦋2⦌)) hs).trans ?_
  exact CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ _
    ((SSet.δ_naturality_apply _ 2 _).symm.trans
      ((congrArg _ (OperadicNerve.δ_two_triangle F G γ)).trans (OperadicNerve.proj_app_edge F)))
    ((SSet.δ_naturality_apply _ 0 _).symm.trans
      ((congrArg _ (OperadicNerve.δ_zero_triangle F G γ)).trans (OperadicNerve.proj_app_edge G)))

end Published5.VectorSpaces
