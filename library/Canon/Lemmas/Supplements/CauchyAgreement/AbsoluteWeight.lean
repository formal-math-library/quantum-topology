import Canon.CategoryTheory.Adjunction.UnitCounit
import Canon.Lemmas.Supplements.CauchyAgreement.DualBasis

/-!
# Absolute weights over modules

A weight is absolute if every functor preserves the colimits with this weight.  For categories
enriched in modules over a commutative ring these are the weights with a finite dual basis, that is,
the retracts of finite sums of represented presheaves.

* `Supplements.CauchyAgreement.DualBasis.isColimit_iff_exists`: a cocone whose weight has a finite
  dual basis is a colimit exactly if some maps satisfy equations, which every functor preserves.
* `Supplements.CauchyAgreement.isColimit_selfCocone`: a presheaf is the colimit of the represented
  presheaves with itself as weight.
* `Supplements.CauchyAgreement.isAbsoluteWeight_iff`: a weight is absolute exactly if it has a
  finite dual basis.

If the weight `W` is absolute, the functor represented by `W` preserves the second colimit, so the
identity of `W` is a finite sum of endomorphisms that factor through represented presheaves.

See more: R. Street, *Absolute colimits in enriched categories*.
-/

universe t u v

open CategoryTheory MonoidalCategory Opposite TensorProduct
open ComplementaryLemmas.CompactProjective (comp act IsNatural isNatural_ι isColimit_iff add_comp
  smul_comp comp_add comp_smul act_add act_smul)

noncomputable section

namespace Supplements.CauchyAgreement

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {k : Type u} [CommRing k] {D : Type u} [EnrichedCategory (ModuleCat.{u} k) D]
  {W : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)}
  {E : Type v} [EnrichedCategory (ModuleCat.{u} k) E] {F : EnrichedFunctor (ModuleCat.{u} k) D E}

/-- A functor preserves the composition of elements. -/
theorem map_comp_apply {E' : Type t} [EnrichedCategory (ModuleCat.{u} k) E']
    (G : EnrichedFunctor (ModuleCat.{u} k) E E') {x y z : E} (f : x ⟶[ModuleCat.{u} k] y)
    (g : y ⟶[ModuleCat.{u} k] z) :
    (G.map x z).hom (comp f g) = comp ((G.map x y).hom f) ((G.map y z).hom g) :=
  ConcreteCategory.congr_hom (G.map_comp x y z) (f ⊗ₜ g)

theorem id_comp {x y : E} (f : x ⟶[ModuleCat.{u} k] y) :
    comp ((eId (ModuleCat.{u} k) x).hom (1 : k)) f = f :=
  ConcreteCategory.congr_hom (e_id_comp (ModuleCat.{u} k) x y) f

theorem sum_comp {ι : Type*} (s : Finset ι) {x y z : E} (f : ι → (x ⟶[ModuleCat.{u} k] y))
    (g : y ⟶[ModuleCat.{u} k] z) : comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g := by
  rw [comp, sum_tmul, map_sum]
  rfl

theorem comp_sum {ι : Type*} (s : Finset ι) {x y z : E} (f : x ⟶[ModuleCat.{u} k] y)
    (g : ι → (y ⟶[ModuleCat.{u} k] z)) : comp f (∑ i ∈ s, g i) = ∑ i ∈ s, comp f (g i) := by
  rw [comp, tmul_sum, map_sum]
  rfl

namespace DualBasis

variable (B : DualBasis W)

attribute [local instance] DualBasis.fintype

/-- **Colimits whose weight has a finite dual basis are equational.**  A cocone is a colimit exactly
if there are maps `s i` from its vertex to the values at the basis objects which satisfy two
equations with the maps of the cocone. -/
theorem isColimit_iff_exists (c : Enriched.WeightedCocone W F) : c.IsColimit ↔
    ∃ s : ∀ i, c.pt ⟶[ModuleCat.{u} k] F.obj (B.obj i),
      (∀ d w i, comp ((c.ι d).hom w) (s i) = (F.map d (B.obj i)).hom (B.coord i d w)) ∧
      ∑ i, comp (s i) ((c.ι (B.obj i)).hom (B.elt i)) =
        (eId (ModuleCat.{u} k) c.pt).hom (1 : k) := by
  have hι (d : D) (w : W.obj (op d)) : ∑ i, comp ((F.map d (B.obj i)).hom (B.coord i d w))
      ((c.ι (B.obj i)).hom (B.elt i)) = (c.ι d).hom w := by
    conv_rhs => rw [← B.sum_act d w, map_sum]
    exact Finset.sum_congr rfl fun i _ => ((isNatural_ι c).act d _ _ _).symm
  rw [isColimit_iff]
  constructor
  · intro h
    have key (i : B.ι) := h (F.obj (B.obj i)) (fun d => (F.map d (B.obj i)).hom ∘ₗ B.coord i d)
      ⟨fun d d' f w => (congrArg (F.map d (B.obj i)).hom (B.coord_act i f w)).trans
        (map_comp_apply F f (B.coord i d' w))⟩
    choose s hs _ using key
    refine ⟨s, fun d w i => hs i d w, ?_⟩
    obtain ⟨g, -, hg⟩ := h c.pt (fun d => (c.ι d).hom) (isNatural_ι c)
    refine (hg _ fun d w => ?_).trans (hg _ fun d w => comp_id _).symm
    rw [comp_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hι d w)
    rw [← comp_assoc, hs]
    rfl
  · rintro ⟨s, hs, h⟩ n φ hφ
    have hφ' (d : D) (w : W.obj (op d)) : ∑ i, comp ((F.map d (B.obj i)).hom (B.coord i d w))
        (φ (B.obj i) (B.elt i)) = φ d w := by
      conv_rhs => rw [← B.sum_act d w, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hφ.act d _ _ _).symm
    refine ⟨∑ i, comp (s i) (φ (B.obj i) (B.elt i)), fun d w => ?_, fun g hg => ?_⟩
    · rw [comp_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (hφ' d w)
      rw [← comp_assoc, hs]
    · have h' := congrArg (comp · g) h
      rw [id_comp, sum_comp] at h'
      refine h'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [comp_assoc, hg]

include B in
/-- A weight with a finite dual basis is absolute. -/
theorem isAbsoluteWeight : Enriched.IsAbsoluteWeight.{t} W := by
  intro M _ N _ F G c hc
  rw [B.isColimit_iff_exists] at hc ⊢
  obtain ⟨s, hs, h⟩ := hc
  refine ⟨fun i => (G.map c.pt (F.obj (B.obj i))).hom (s i), fun d w i => ?_, ?_⟩
  · exact (map_comp_apply G _ _).symm.trans (congrArg (G.map _ _).hom (hs d w i))
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (G.map_id c.pt) (1 : k))
    refine Eq.trans ?_ (congrArg (G.map c.pt c.pt).hom h)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_comp_apply G _ _).symm

end DualBasis

/-! ### The presheaves of modules -/

/-- The module of the natural maps between two presheaves of modules. -/
def naturalSubmodule (P Q : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)) :
    Submodule k (∀ a : D, P.obj (op a) →ₗ[k] Q.obj (op a)) where
  carrier := {θ | ∀ (a b : D) (f : a ⟶[ModuleCat.{u} k] b) (p : P.obj (op b)),
    θ a (act P f p) = act Q f (θ b p)}
  add_mem' hθ hη a b f p :=
    (congrArg₂ (· + ·) (hθ a b f p) (hη a b f p)).trans (act_add_right f _ _).symm
  zero_mem' a b f _ :=
    (map_zero ((Q.map (op b) (op a)).hom f : Q.obj (op b) ⟶ Q.obj (op a)).hom).symm
  smul_mem' r _ hθ a b f p := (congrArg (r • ·) (hθ a b f p)).trans (act_smul_right f r _).symm

/-- The presheaves of modules and their natural maps, as a category enriched in modules. -/
@[implicit_reducible]
def presheafEnrichment : EnrichedCategory (ModuleCat.{u} k)
    (EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)) where
  Hom P Q := ModuleCat.of k (naturalSubmodule P Q)
  id P := ModuleCat.ofHom (LinearMap.toSpanSingleton k (naturalSubmodule P P)
    ⟨fun _ => LinearMap.id, fun _ _ _ _ => rfl⟩)
  comp P Q R := ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (θ : naturalSubmodule P Q) (η : naturalSubmodule Q R) =>
      (⟨fun a => η.1 a ∘ₗ θ.1 a, fun a b f p => (congrArg (η.1 a) (θ.2 a b f p)).trans
        (η.2 a b f (θ.1 b p))⟩ : naturalSubmodule P R))
    (fun θ θ' η => Subtype.ext (funext fun a => LinearMap.ext fun p =>
      map_add (η.1 a) (θ.1 a p) (θ'.1 a p)))
    (fun r θ η => Subtype.ext (funext fun a => LinearMap.ext fun p =>
      map_smul (η.1 a) r (θ.1 a p)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)))
  id_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun θ => Subtype.ext (funext fun a =>
    LinearMap.ext fun p => congrArg (θ.1 a) (one_smul k p)))
  comp_id _ _ := ModuleCat.hom_ext (LinearMap.ext fun θ => Subtype.ext (funext fun a =>
    LinearMap.ext fun p => one_smul k (θ.1 a p)))
  assoc _ _ _ _ := ModuleCat.MonoidalCategory.tensor_ext₃ fun _ _ _ => rfl

attribute [local instance] presheafEnrichment

theorem act_id {d : D} (w : W.obj (op d)) : act W ((eId (ModuleCat.{u} k) d).hom (1 : k)) w = w :=
  (congrArg (fun g => (g.hom (1 : k) : W.obj (op d) ⟶ W.obj (op d)).hom w)
    (W.map_id (op d))).trans (one_smul k w)

variable (k) in
/-- The presheaf represented by an object. -/
abbrev represented (d : D) : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k) :=
  closedEnrichedCoyoneda (ModuleCat.{u} k) (op d)

/-- The map of represented presheaves that a morphism gives. -/
def representedMap {d d' : D} (g : d ⟶[ModuleCat.{u} k] d') :
    naturalSubmodule (represented k d) (represented k d') :=
  ⟨fun a => (eComp (ModuleCat.{u} k) a d d').hom ∘ₗ
    (TensorProduct.mk k (a ⟶[ModuleCat.{u} k] d) (d ⟶[ModuleCat.{u} k] d')).flip g,
    fun _ _ f h => comp_assoc f h g⟩

variable (k D) in
/-- The embedding of a category in its presheaves. -/
def representedFunctor : EnrichedFunctor (ModuleCat.{u} k) D
    (EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)) where
  obj := represented k
  map d d' := ModuleCat.ofHom (Y := naturalSubmodule (represented k d) (represented k d')) {
    toFun g := representedMap g
    map_add' g g' := Subtype.ext (funext fun a => LinearMap.ext fun f =>
      comp_add (x := a) (y := d) (z := d') f g g')
    map_smul' r g := Subtype.ext (funext fun a => LinearMap.ext fun f =>
      comp_smul (x := a) (y := d) (z := d') f r g) }
  map_id d := ModuleCat.hom_ext (LinearMap.ext_ring (Subtype.ext (funext fun a =>
    LinearMap.ext fun f => (comp_id (x := a) (y := d) f).trans
      (one_smul k (f : a ⟶[ModuleCat.{u} k] d)).symm)))
  map_comp d d' d'' := ModuleCat.MonoidalCategory.tensor_ext fun g h => Subtype.ext (funext fun a =>
    LinearMap.ext fun f => (comp_assoc (w := a) (x := d) (y := d') (z := d'') f g h).symm)

variable (W) in
/-- A presheaf as a cocone under the represented presheaves with itself as weight. -/
def selfCocone : Enriched.WeightedCocone W (representedFunctor k D) where
  pt := W
  ι d := ModuleCat.ofHom {
    toFun w := (⟨fun a => {
        toFun f := act W f w
        map_add' f f' := act_add (W := W) (d := a) (d' := d) f f' w
        map_smul' r f := act_smul (W := W) (d := a) (d' := d) r f w },
          fun a b f h => act_comp (P := W) (x := a) (y := b) (z := d) f h w⟩ :
          naturalSubmodule (represented k d) W)
    map_add' w w' := Subtype.ext (funext fun a => LinearMap.ext fun f =>
      act_add_right (P := W) (x := a) (y := d) f w w')
    map_smul' r w := Subtype.ext (funext fun a => LinearMap.ext fun f =>
      act_smul_right (P := W) (x := a) (y := d) f r w) }
  naturality d d' := ModuleCat.MonoidalCategory.tensor_ext fun f w => Subtype.ext (funext fun a =>
    LinearMap.ext fun h => (act_comp (P := W) (x := a) (y := d) (z := d') h f w).symm)

/-- The value of a natural map at an element. -/
def naturalValue {P Q : EnrichedFunctor (ModuleCat.{u} k) Dᵒᵖ (ModuleCat.{u} k)} (a : D)
    (p : P.obj (op a)) : naturalSubmodule P Q →ₗ[k] Q.obj (op a) where
  toFun θ := θ.1 a p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (W) in
/-- **The Yoneda lemma**: a presheaf is the colimit of the represented presheaves with itself as
weight. -/
theorem isColimit_selfCocone : (selfCocone W).IsColimit := by
  rw [isColimit_iff]
  intro n φ hφ
  let e (a : D) : a ⟶[ModuleCat.{u} k] a := (eId (ModuleCat.{u} k) a).hom (1 : k)
  let ψ (d : D) (w : W.obj (op d)) : naturalSubmodule (represented k d) n := φ d w
  have hψ {a b : D} (f : a ⟶[ModuleCat.{u} k] b) (w : W.obj (op b)) :
      (ψ a (act W f w)).1 a (e a) = (ψ b w).1 a f :=
    (congrArg (fun θ : naturalSubmodule (represented k a) n => θ.1 a (e a))
      (hφ.act a b f w)).trans (congrArg ((ψ b w).1 a) (id_comp f))
  let g : naturalSubmodule W n := ⟨fun a =>
    naturalValue (P := represented k a) (Q := n) a (e a) ∘ₗ φ a, fun a b f w =>
    (hψ f w).trans ((congrArg ((ψ b w).1 a) (comp_id f).symm).trans ((ψ b w).2 a b f (e b)))⟩
  refine ⟨g, fun d w => Subtype.ext (funext fun a => LinearMap.ext fun f => hψ f w),
    fun g' hg' => Subtype.ext (funext fun a => LinearMap.ext fun w => ?_)⟩
  exact (congrArg (g'.1 a) (act_id w).symm).trans
    (congrArg (fun θ : naturalSubmodule (represented k a) n => θ.1 a (e a)) (hg' a w))

/-- The natural endomorphism of a presheaf that is composed of a natural map to a represented
presheaf and the map back that an element gives. -/
def through (s : Σ d : D, naturalSubmodule W (represented k d) × W.obj (op d)) :
    naturalSubmodule W W :=
  ⟨fun a => {
    toFun p := act W (s.2.1.1 a p) s.2.2
    map_add' p q := (congrArg (act W · s.2.2) (map_add (s.2.1.1 a) p q)).trans (act_add _ _ _)
    map_smul' r p := (congrArg (act W · s.2.2) (map_smul (s.2.1.1 a) r p)).trans (act_smul _ _ _) },
    fun a b f p => (congrArg (act W · s.2.2) (s.2.1.2 a b f p)).trans (act_comp _ _ _)⟩

/-- An absolute weight has a finite dual basis. -/
theorem nonempty_dualBasis_of_isAbsoluteWeight (h : Enriched.IsAbsoluteWeight.{u + 1} W) :
    Nonempty (DualBasis W) := by
  have hG := h _ (ModuleCat.{u} k) (representedFunctor k D) (closedEnrichedCoyoneda _ W)
    (selfCocone W) (isColimit_selfCocone W)
  rw [isColimit_iff] at hG
  let S := Submodule.span k (Set.range (through (W := W)))
  let n := ModuleCat.of k (naturalSubmodule W W ⧸ S)
  obtain ⟨g, -, hg⟩ := hG n (fun _ => 0) ⟨fun d d' f w => (comp_zero _).symm⟩
  have h₁ := hg (ModuleCat.ofHom S.mkQ) fun d w => ModuleCat.hom_ext (LinearMap.ext fun θ =>
    (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨⟨d, θ, w⟩, rfl⟩))
  let e : naturalSubmodule W W := ⟨fun _ => LinearMap.id, fun _ _ _ _ => rfl⟩
  have hS : e ∈ S := (Submodule.Quotient.mk_eq_zero S).1 (congrArg
    (fun m : ModuleCat.of k (naturalSubmodule W W) ⟶ n => m.hom e)
      (h₁.trans (hg 0 fun d w => comp_zero _).symm))
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hS
  refine ⟨{
    ι := l.support
    fintype := inferInstance
    obj s := s.1.1
    elt s := l s.1 • s.1.2.2
    coord s c := s.1.2.1.1 c
    coord_act s c c' f p := s.1.2.1.2 c c' f p
    sum_act c p := ?_ }⟩
  have h₃ := congrArg (naturalValue c p) hl
  rw [Finsupp.sum, map_sum, ← Finset.sum_coe_sort] at h₃
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h₃
  exact (act_smul_right _ _ _).trans (map_smul (naturalValue c p) (l s.1) (through s.1)).symm

/-- **Absolute weights over modules** are the weights with a finite dual basis. -/
theorem isAbsoluteWeight_iff : Enriched.IsAbsoluteWeight.{u + 1} W ↔ Nonempty (DualBasis W) :=
  ⟨nonempty_dualBasis_of_isAbsoluteWeight, fun ⟨B⟩ => B.isAbsoluteWeight⟩

end Supplements.CauchyAgreement
