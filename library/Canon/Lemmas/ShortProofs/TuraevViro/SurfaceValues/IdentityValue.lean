/-
The value of a union of annuli, one for each of a family of circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.RangeUnion
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Split
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SplitEuler
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnulusValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourDescent

/-!
# The value of the identity surface of a family of circles

A triangulated surface with two discs for each of `n` pieces, each piece connected and the count
of cells two for each, is a union of annuli.  Its space is that of the morphisms between the
objects of the colours of the circles, the colours of the first discs dualised, naturally in all
colours.

## Main results

* `ShortProofs.TuraevViroExtended.exists_coevaluationEquiv`: morphisms from a dual as vectors.
* `ShortProofs.TuraevViroExtended.exists_identityValue`: the value of the union.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro Relation
open Supplements (circleProduct)
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Morphisms from a right dual are the vectors of the product, linearly and naturally. -/
theorem exists_coevaluationEquiv [RigidCategory C] :
    ∃ L : ∀ a b : DrinfeldCenter C, (aᘁ ⟶ b) ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ a ⊗ b),
      ∀ {a a' b b' : DrinfeldCenter C} (g : a ⟶ a') (g' : b ⟶ b') (f : aᘁ ⟶ b),
        L a' b' ((gᘁ) ≫ f ≫ g') = L a b f ≫ (g ⊗ₘ g') := by
  refine ⟨fun a b => LinearEquiv.ofBijective
    ({ toFun := fun f => η_ a (aᘁ) ≫ a ◁ f
       map_add' := fun f f' => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
       map_smul' := fun r f => by
        rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, RingHom.id_apply] } :
      (aᘁ ⟶ b) →ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ a ⊗ b)) ?_, fun {a a' b b'} g g' f => ?_⟩
  · have h : (fun f : aᘁ ⟶ b => η_ a (aᘁ) ≫ a ◁ f) =
        fun f => tensorLeftHomEquiv (𝟙_ _) a (aᘁ) b ((ρ_ (aᘁ)).hom ≫ f) := by
      funext f
      simp [tensorLeftHomEquiv]
      monoidal
    show Function.Bijective fun f : aᘁ ⟶ b => η_ a (aᘁ) ≫ a ◁ f
    rw [h]
    exact ((tensorLeftHomEquiv (𝟙_ _) a (aᘁ) b).bijective.comp
      (Iso.homFromEquiv (ρ_ (aᘁ))).symm.bijective)
  · show η_ a' (a'ᘁ) ≫ a' ◁ ((gᘁ) ≫ f ≫ g') = (η_ a (aᘁ) ≫ a ◁ f) ≫ (g ⊗ₘ g')
    simp only [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    rw [coevaluation_comp_rightAdjointMate]
    simp only [Category.assoc, MonoidalCategory.tensorHom_def]
    rw [← MonoidalCategory.whisker_exchange_assoc]

variable [IsAlgClosed k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

omit [IsAlgClosed k] in
/-- The morphisms between objects of colours of one circle more are the tensor products of those
of the first circle and of the others. -/
theorem exists_colouringEquiv (n : ℕ)
    (x y : Fin (n + 1) → (V.imageObj Z TuraevViro.circleObj).carrier) :
    ∃ E : (x 0 ⟶ y 0) ⊗[k] ((circleProduct Z n).obj (fun j => x j.succ) ⟶
        (circleProduct Z n).obj (fun j => y j.succ)) ≃ₗ[k]
          ((circleProduct Z (n + 1)).obj x ⟶ (circleProduct Z (n + 1)).obj y),
      ∀ f h, E (f ⊗ₜ h) = (tensorMap Z TuraevViro.circleObj (circles n)).functor.map
        (V.box.pureHom f h) := by
  obtain ⟨E, hE⟩ := (V.box.isDeligneProduct _ _).exists_homEquiv (x 0) (y 0)
    ((circleProduct Z n).obj fun j => x j.succ) ((circleProduct Z n).obj fun j => y j.succ)
  let F := (tensorMap Z TuraevViro.circleObj (circles n)).functor
  have : F.IsEquivalence := isEquivalence_tensorMap Z _ _
  have hF : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
  exact ⟨E.trans (LinearEquiv.ofBijective (F.mapLinearMap k) hF.homEquiv.bijective),
    fun f h => congrArg F.map (hE f h)⟩

/-- The state space of a surface without vertices is the field, and every vector is in the image
of the operator of the cylinder. -/
theorem nonempty_range_equiv_of_noVertex {ι : Type} [IsEmpty ι]
    {K : PreAbstractSimplicialComplex (Fin 0)} {P : Set (Fin 3 → Fin 0)} {v : ι → Fin 0}
    (S : DiscClosure K P v) (Y : ι → Center C)
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (k ≃ₗ[k] LinearMap.range (S.projector k Y r)) := by
  classical
  have : IsEmpty K.OrdEdge := ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty K.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  have hid : S.projector k Y r = LinearMap.id := by
    refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _)
      (S.space k Y) _ _ _ _ fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    show cylinderOperator k _ _ _ _ r (S.include_ k Y l (PiTensorProduct.tprod k a)) =
      S.include_ k Y l (PiTensorProduct.tprod k a)
    unfold cylinderOperator
    rw [Nat.card_of_isEmpty, pow_zero, one_smul]
    let _ : DecidableEq (K.OrdEdge → TensorCat.SimpleClass C) := fun a b =>
      Classical.propDecidable _
    refine (DirectSum.toModule_lof k l _).trans ?_
    rw [finsum_unique]
    erw [finsum_unique]
    simp only [finprod_of_isEmpty, mul_one, one_smul]
    obtain rfl : (default : K.OrdEdge → TensorCat.SimpleClass C) = l := Subsingleton.elim _ _
    refine congrArg (S.include_ k Y _) ?_
    unfold StringNet.discLoopsTensor StringNet.discProject
    refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans ?_
    rw [finsum_unique]
    refine (PiTensorProduct.map_tprod _ _).trans ?_
    exact congrArg (PiTensorProduct.tprod k) (funext fun f => isEmptyElim f)
  let M := fun l : K.OrdEdge → TensorCat.SimpleClass C =>
    StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
      fun e => (l e).out
  let e₁ : k ≃ₗ[k] M default :=
    (PiTensorProduct.isEmptyEquiv (R := k) (K.OrdTriangle ⊕ ι)).symm
  let _ : DecidableEq (K.OrdEdge → TensorCat.SimpleClass C) := fun a b =>
    Classical.propDecidable _
  have hinc : Function.Bijective (S.include_ k Y default) := by
    let π := DirectSum.component k (K.OrdEdge → TensorCat.SimpleClass C) (fun l => M l) default
    have h : ∀ x, π (S.include_ k Y default x) = x := fun x =>
      DirectSum.component.lof_self (M := fun l => (M l : Type _)) k default x
    refine ⟨Function.LeftInverse.injective h,
      Function.RightInverse.surjective (g := π) fun z => DirectSum.ext_component k fun l => ?_⟩
    obtain rfl := Subsingleton.elim default l
    exact h _
  let e₂ : k ≃ₗ[k] S.space k Y := e₁.trans (LinearEquiv.ofBijective (S.include_ k Y default) hinc)
  exact ⟨e₂.trans (LinearEquiv.ofTop _
    (LinearMap.range_eq_top.2 (by rw [hid]; exact Function.surjective_id))).symm⟩

/-- Without vertices the identities of the colours act by the identity. -/
theorem colourMap_id_of_noVertex (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    [MonoidalLinear k C] [IsFusion k C] {ι : Type} [IsEmpty ι]
    {K : PreAbstractSimplicialComplex (Fin 0)} {P : Set (Fin 3 → Fin 0)} {v : ι → Fin 0}
    (S : DiscClosure K P v) (Y : ι → Center C) :
    S.colourMap k (fun j => 𝟙 (Y j)) = LinearMap.id := by
  classical
  have : IsEmpty K.OrdTriangle := ⟨fun t => t.1.1.elim0⟩
  refine @DirectSum.linearMap_ext _ _ _ _ _ _ (fun a b => Classical.propDecidable _) (S.space k Y)
    _ _ _ _ fun l => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  refine (ShortProofs.TuraevViro.colourMap_incl k S (fun j => 𝟙 (Y j)) l _).trans
    (congrArg (S.include_ k Y l) ?_)
  refine (PiTensorProduct.map_tprod _ _).trans ?_
  exact congrArg (PiTensorProduct.tprod k) (funext fun f => isEmptyElim f)

variable (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The value of a union of annuli.**  For two discs on each of `n` connected pieces with two
vertices, edges and 2-cells counted for each, the space at colours `W` is that of the morphisms
from the object of the duals of the first colours to that of the second ones, naturally. -/
theorem exists_identityValue
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    [e.functor.Additive] [e.functor.Linear k] :
    ∀ (n : ℕ) {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)} {P : Set (Fin 3 → Fin N)}
      {v : Fin n ⊕ Fin n → Fin N} (S : DiscClosure K P v) (c : Fin N → Fin n),
      (∀ a b, {a, b} ∈ K.faces → c a = c b) →
      (∀ a b, c a = c b → ReflTransGen (fun x y => {x, y} ∈ K.faces) a b) →
      (∀ j, c (v j) = Sum.elim id id j) →
      ((2 * n : ℤ) ≤ N - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ (Fin n ⊕ Fin n))) →
      ∃ Φ : ∀ W : Fin n ⊕ Fin n → DrinfeldCenter C,
          ((circleProduct Z n).obj (fun j => e.functor.obj ((W (Sum.inl j))ᘁ)) ⟶
              (circleProduct Z n).obj fun j => e.functor.obj (W (Sum.inr j))) ≃ₗ[k]
            LinearMap.range (S.projector k (fun j => (W j : Center C)) r),
        ∀ (W W' : Fin n ⊕ Fin n → DrinfeldCenter C) (g : ∀ j, W j ⟶ W' j)
          (x : (circleProduct Z n).obj (fun j => e.functor.obj ((W (Sum.inl j))ᘁ)) ⟶
            (circleProduct Z n).obj fun j => e.functor.obj (W (Sum.inr j))),
          (Φ W' ((circleProduct Z n).map (fun j => e.functor.map ((g (Sum.inl j))ᘁ)) ≫ x ≫
              (circleProduct Z n).map fun j => e.functor.map (g (Sum.inr j)))).1 =
            S.colourMap k (fun j => g j) (Φ W x).1 := by
  intro n
  induction n with
  | zero =>
    intro N K P v S c _ _ _ _
    obtain rfl : N = 0 := by
      rcases N with _ | N
      exacts [rfl, (c 0).elim0]
    have hu := isEquivalence_unitMap Z
    have hA : Function.Bijective (LinearMap.toSpanSingleton k _
        (𝟙 ((unitMap Z).functor.obj V.unitObj))) := by
      have h := (Functor.FullyFaithful.ofFullyFaithful (unitMap Z).functor).homEquiv.bijective.comp
        V.unitObj_scalar
      refine Eq.mp (congrArg Function.Bijective (funext fun a => ?_)) h
      exact ((unitMap Z).functor.map_smul _ _).trans
        (congrArg (a • ·) ((unitMap Z).functor.map_id _))
    let B := fun W : Fin 0 ⊕ Fin 0 → DrinfeldCenter C =>
      (nonempty_range_equiv_of_noVertex S (fun j => (W j : Center C)) r).some
    refine ⟨fun W => (LinearEquiv.ofBijective _ hA).symm.trans (B W), fun W W' g x => ?_⟩
    obtain rfl : W = W' := funext fun j => isEmptyElim j
    obtain rfl : g = fun j => 𝟙 (W j) := funext fun j => isEmptyElim j
    have hid := colourMap_id_of_noVertex k S fun j => (W j : Center C)
    refine Eq.trans ?_ (LinearMap.congr_fun hid _).symm
    refine congrArg (fun y => (((LinearEquiv.ofBijective _ hA).symm.trans (B W)) y).1) ?_
    exact (Category.id_comp _).trans (Category.comp_id x)
  | succ n ih =>
    intro N K P v S c hc hconn hv hχ
    classical
    have hclosed : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, c x = c y := fun s hs x hx y hy =>
      hc x y (PreAbstractSimplicialComplex.mem_faces_of_subset hs
        (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩) ⟨x, by simp⟩)
    let U : Finset (Fin N) := Finset.univ.filter fun x => c x = 0
    let j₁ : Fin 1 ⊕ Fin 1 → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map (fun _ => 0) fun _ => 0
    let j₂ : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.succ Fin.succ
    have hj : Function.Bijective (Sum.elim j₁ j₂) := by
      constructor
      · rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;>
          simp [j₁, j₂, Fin.succ_ne_zero] at h <;>
          first
            | (obtain rfl := Subsingleton.elim a b; rfl)
            | (obtain rfl := h; rfl)
            | exact absurd h.symm (Fin.succ_ne_zero _)
      · rintro (j | j) <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        exacts [⟨.inl (.inl 0), rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inl (.inr 0), rfl⟩,
          ⟨.inr (.inr i), rfl⟩]
    obtain ⟨n₁, n₂, i₁, i₂, v₁, v₂, K₁, K₂, P₁, P₂, S₁, S₂, h, hr₁, hr₂, hv₁, hv₂⟩ :=
      ShortProofs.TuraevViro.exists_isDisjointUnion S U
        (fun s hs x hx y hy => by simp [U, hclosed s hs x hx y hy]) hj
        (fun a => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hv]; rcases a with a | a <;> rfl⟩)
        (fun a => by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hv]
          rcases a with a | a <;> exact Fin.succ_ne_zero a)
    have hc₁ : ∀ a, c (i₁ a) = 0 := fun a => by
      have : i₁ a ∈ (U : Set (Fin N)) := hr₁ ▸ Set.mem_range_self a
      simpa [U] using this
    have hc₂ : ∀ a, c (i₂ a) ≠ 0 := fun a => by
      have : i₂ a ∈ (↑U : Set (Fin N))ᶜ := hr₂ ▸ Set.mem_range_self a
      simpa [U] using this
    -- paths and faces in the parts
    have hpart : ∀ {m : ℕ} {ι' : Type} {K' : PreAbstractSimplicialComplex (Fin m)}
        {P' : Set (Fin 3 → Fin m)} {v' : ι' → Fin m} {S' : DiscClosure K' P' v'}
        {i : Fin m → Fin N} {j : ι' → Fin (n + 1) ⊕ Fin (n + 1)},
        ShortProofs.TuraevViro.IsPart S S' i j →
        (∀ s ∈ K.faces, (∀ z ∈ s, z ∈ Set.range i) → ∃ a ∈ K'.faces, a.image i = s) →
        (∀ a z, c (i a) = c z → z ∈ Set.range i) →
        ∀ a b, c (i a) = c (i b) → ReflTransGen (fun x y => {x, y} ∈ K'.faces) a b := by
      intro m ι' K' P' v' S' i j hp hf hcl a b hab
      suffices hs : ∀ z, ReflTransGen (fun x y => {x, y} ∈ K.faces) (i a) z →
          ∃ b', i b' = z ∧ ReflTransGen (fun x y => {x, y} ∈ K'.faces) a b' by
        obtain ⟨b', hb', h'⟩ := hs _ (hconn _ _ hab)
        rwa [← hp.strictMono.injective hb']
      intro z hz
      induction hz with
      | refl => exact ⟨a, rfl, .refl⟩
      | @tail p q _ hpq ihp =>
        obtain ⟨p', rfl, hp'⟩ := ihp
        obtain ⟨q', rfl⟩ := hcl p' q (hc _ _ hpq)
        obtain ⟨s, hs, he⟩ := hf _ hpq (by simp)
        refine ⟨q', rfl, hp'.tail ?_⟩
        have : ({p', q'} : Finset (Fin m)) = s := Finset.image_injective hp.strictMono.injective
          (by rw [Finset.image_insert, Finset.image_singleton, he])
        exact this ▸ hs
    have hconn₁ : ∀ a b, ReflTransGen (fun x y => {x, y} ∈ K₁.faces) a b := fun a b =>
      hpart h.left (fun s hs hz => (h.cover s hs).resolve_right fun ⟨b, hb, he⟩ => by
          obtain ⟨z, hzs⟩ := (K.isRelLowerSet_faces hs).1
          obtain ⟨x, hx⟩ := hz z hzs
          obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.symm ▸ hzs)
          exact h.disjoint x y (hx.trans hy.symm))
        (fun a z e => hr₁ ▸ by simp [U, ← e, hc₁]) a b ((hc₁ a).trans (hc₁ b).symm)
    let c₂ : Fin n₂ → Fin n := fun a => (c (i₂ a)).pred (hc₂ a)
    have hc₂' : ∀ a b, {a, b} ∈ K₂.faces → c₂ a = c₂ b := fun a b hab => by
      have := hc _ _ (by simpa using h.right.image_mem _ hab)
      simp [c₂, this]
    have hconn₂ : ∀ a b, c₂ a = c₂ b → ReflTransGen (fun x y => {x, y} ∈ K₂.faces) a b :=
      fun a b e => hpart h.right (fun s hs hz => (h.cover s hs).resolve_left fun ⟨b, hb, he⟩ => by
          obtain ⟨z, hzs⟩ := (K.isRelLowerSet_faces hs).1
          obtain ⟨y, hy⟩ := hz z hzs
          obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (he.symm ▸ hzs)
          exact h.disjoint x y (hx.trans hy.symm))
        (fun a z e => hr₂ ▸ by simp [U, ← e, hc₂]) a b (Fin.pred_inj.1 e)
    have hne : Nonempty K₁.Dart := ⟨S₁.discBase (Sum.inl 0)⟩
    have h₁le := ShortProofs.TuraevViro.euler_le_two_mul S₁ (fun _ => (0 : Fin 1))
      (fun _ _ _ => rfl) fun a b _ => hconn₁ a b
    have h₂le := ShortProofs.TuraevViro.euler_le_two_mul S₂ c₂ hc₂' hconn₂
    have hsum := h.euler_add
    push_cast at hχ h₁le
    have hg := ShortProofs.TuraevViro.hasGenus_of_euler S₁ hne hconn₁ (by omega)
    obtain ⟨Φ₁, hΦ₁⟩ := exists_annulusValue k hdim r S₁ (a := Sum.inr 0) (b := Sum.inl 0)
      (by simp) (by rintro (j | j) <;> simp [Subsingleton.elim j 0]) hg
    obtain ⟨Φ₂, hΦ₂⟩ := ih S₂ c₂ hc₂' hconn₂ (fun j => by
      refine Fin.succ_injective _ ?_
      rw [Fin.succ_pred, hv₂, hv]
      rcases j with j | j <;> rfl) (by omega)
    obtain ⟨L, hL⟩ := exists_coevaluationEquiv (k := k) (C := C)
    choose E hE using exists_colouringEquiv Z n
    let M : ∀ a b : DrinfeldCenter C, (a ⟶ b) ≃ₗ[k] (e.functor.obj a ⟶ e.functor.obj b) :=
      fun a b => LinearEquiv.ofBijective (e.functor.mapLinearMap k)
        (Functor.FullyFaithful.ofFullyFaithful e.functor).homEquiv.bijective
    let Ψ := fun W : Fin (n + 1) ⊕ Fin (n + 1) → DrinfeldCenter C =>
      (E (fun j => e.functor.obj ((W (Sum.inl j))ᘁ)) (fun j => e.functor.obj (W (Sum.inr j)))).symm
        |>.trans ((TensorProduct.congr
          ((M _ _).symm.trans ((L (W (Sum.inl 0)) (W (Sum.inr 0))).trans
            (Φ₁ fun j => W (j₁ j)).symm)) (Φ₂ fun j => W (j₂ j))).trans
          (h.rangeUnion k (fun j => (W j : Center C)) r))
    refine ⟨Ψ, fun W W' g x => ?_⟩
    obtain ⟨z, rfl⟩ := (E (fun j => e.functor.obj ((W (Sum.inl j))ᘁ))
      (fun j => e.functor.obj (W (Sum.inr j)))).surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, Submodule.coe_add]
      exact congrArg₂ (· + ·) hz hz'
    | tmul f₀ y =>
      obtain ⟨f, rfl⟩ := (M _ _).surjective f₀
      let F := (tensorMap Z TuraevViro.circleObj (circles n)).functor
      have hy : (circleProduct Z (n + 1)).map (fun j => e.functor.map ((g (Sum.inl j))ᘁ)) ≫
          E _ _ (M _ _ f ⊗ₜ y) ≫ (circleProduct Z (n + 1)).map (fun j => e.functor.map (g (Sum.inr j)))
          = E _ _ (M _ _ ((g (Sum.inl 0))ᘁ ≫ f ≫ g (Sum.inr 0)) ⊗ₜ
              ((circleProduct Z n).map (fun j => e.functor.map ((g (Sum.inl j.succ))ᘁ)) ≫ y ≫
                (circleProduct Z n).map fun j => e.functor.map (g (Sum.inr j.succ)))) := by
        rw [hE, hE]
        show F.map _ ≫ F.map _ ≫ F.map _ = F.map _
        refine ((congrArg (F.map _ ≫ ·) (F.map_comp _ _).symm).trans (F.map_comp _ _).symm).trans ?_
        refine congrArg F.map (((congrArg (_ ≫ ·) (V.box.pureHom_comp _ _ _ _).symm).trans
          (V.box.pureHom_comp _ _ _ _).symm).trans (congrArg₂ V.box.pureHom ?_ rfl))
        show _ = e.functor.map _
        rw [e.functor.map_comp, e.functor.map_comp]
        rfl
      have hΨ : ∀ W f y, (Ψ W (E _ _ (M _ _ f ⊗ₜ y))).1 =
          h.spaceUnion k (fun j => (W j : Center C))
            (((Φ₁ fun j => W (j₁ j)).symm (L _ _ f)).1 ⊗ₜ[k] (Φ₂ (fun j => W (j₂ j)) y).1) :=
        fun W f y =>
        (congrArg (fun z => (h.rangeUnion k (fun j => (W j : Center C)) r (TensorProduct.congr
            ((M _ _).symm.trans ((L _ _).trans (Φ₁ fun j => W (j₁ j)).symm))
            (Φ₂ fun j => W (j₂ j)) z)).1) ((E _ _).symm_apply_apply _)).trans
          (congrArg (fun z => h.spaceUnion k (fun j => (W j : Center C))
              (((Φ₁ fun j => W (j₁ j)).symm (L _ _ z)).1 ⊗ₜ[k] (Φ₂ (fun j => W (j₂ j)) y).1))
            ((M _ _).symm_apply_apply f))
      rw [hy, hΨ, hΨ]
      refine Eq.trans ?_ (LinearMap.congr_fun (h.colourMap_union k _ fun j => g j) _).symm
      refine congrArg (h.spaceUnion k _) (congrArg₂ (· ⊗ₜ[k] ·) ?_ (hΦ₂ _ _ (fun j => g (j₂ j)) y))
      let a := (Φ₁ fun j => W (j₁ j)).symm (L _ _ f)
      let a' : LinearMap.range (S₁.projector k (fun j => (W' (j₁ j) : Center C)) r) :=
        ⟨_, colourMap_mem_range_projector k S₁ r (fun j => g (j₁ j)) a.2⟩
      refine congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_) :
        (Φ₁ fun j => W' (j₁ j)).symm (L _ _ ((g (Sum.inl 0))ᘁ ≫ f ≫ g (Sum.inr 0))) = a')
      refine (hΦ₁ _ _ (fun j => g (j₁ j)) a a' rfl).trans (Eq.trans ?_ (hL _ _ f).symm)
      exact congrArg (· ≫ (g (Sum.inl 0) ⊗ₘ g (Sum.inr 0)))
        ((Φ₁ fun j => W (j₁ j)).apply_symm_apply _)

end ShortProofs.TuraevViroExtended

end
