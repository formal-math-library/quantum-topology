import Canon.Lemmas.StringNet.Transition
import Canon.Lemmas.StringNet.VertexMoveStateSum

/-!
# Sequences of elementary moves: composites, inverses, and uniqueness of the state sum

A sequence of elementary moves between two cell decompositions of a surface gives the state sum
`f` of the cylinder cut along the sequence and a relation `R` between the string nets dual to
the two decompositions (`StringNet.IsTransition`). This file proves that such sequences can be
composed and reversed, with the state sums composing as cylinders do, and that the state sum is
determined by the relation: the cell decomposition of the cylinder that the sequence gives
plays no role (Balsam and Kirillov, Theorem 4.4).

## Main results

* `StringNet.IsTransition.cylinderStateSum_comp`: the state sum of the cylinder along a
  sequence of moves is not changed by the state sum of the cylinder over the last
  decomposition.
* `StringNet.IsTransition.trans`: two sequences of moves, one after the other, form a sequence
  of moves; the state sums and the relations compose.
* `StringNet.IsTransition.exists_symm`: the moves of a sequence can be undone in the opposite
  order; the state sums of the two cylinders compose to the state sums of the cylinders over
  the two decompositions.
* `StringNet.IsTransition.bijOn`: the state sum of the cylinder along a sequence of moves is a
  bijection between the Turaev–Viro spaces of the two decompositions.
* `StringNet.IsTransition.eq_of_forall_exists_rel`: two sequences of moves between the same
  decompositions that relate every string net to a common string net have the same state sum.
* `StringNet.IsTransition.eq_cylinderStateSum`: a sequence of moves from a decomposition to
  itself that relates every string net to itself has the state sum of the cylinder over the
  decomposition.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- A sequence of elementary moves with state sum `f` and relation `R` is one with state sum
`f'` and relation `R'`, when `f = f'` and `R` and `R'` relate the same string nets. -/
theorem IsTransition.congr {f f' : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R R' : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) (hf : f = f')
    (hR : ∀ a b, R a b ↔ R' a b) : IsTransition k r Dg M o base M' o' base' f' R' := by
  have hRR' : R = R' := funext fun a => funext fun b => propext (hR a b)
  rw [← hf, ← hRR']
  exact h

/-- The state sum of the cylinder along a sequence of elementary moves is not changed by the
state sum of the cylinder over the last decomposition: its values lie in the Turaev–Viro space
of the last decomposition. -/
theorem IsTransition.cylinderStateSum_comp
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    weightedCylinderSum k M' o' base'.1 r.1 ∘ₗ f = f := by
  induction h with
  | refl => exact cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hb _ _ =>
    rw [← LinearMap.comp_assoc, cylinderStateSum_comp_eraseVertexStateSum k h ho
      base₁.2 hb base₂.2 r Dg]
  | @addVertex _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hb _ _ =>
    rw [← LinearMap.comp_assoc, cylinderStateSum_comp_addVertexStateSum k h ho base₂.2 hb base₁.2
        r Dg]
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hd hd' hb _ _ =>
    rw [← LinearMap.comp_assoc, cylinderStateSum_comp_eraseEdgeStateSum k h ho
      base₁.2 hd hd' hb base₂.2 r]
  | @addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ _ base₁ base₂ _ _ _ _ h ho hd hd' hb _ _ =>
    rw [← LinearMap.comp_assoc, cylinderStateSum_comp_addEdgeStateSum k h ho base₂.2 hd hd' hb
      base₁.2 r]

/-- **Sequences of elementary moves compose.** A sequence of moves from `M` to `M'` followed by
a sequence of moves from `M'` to `M''` is a sequence of moves from `M` to `M''`: its state sum
is the composite of the two state sums, as the cylinder is the two cylinders glued along `M'`,
and its relation is the composite of the two relations. -/
theorem IsTransition.trans
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    {D'' V'' E'' F'' : Type t} [Finite D''] {M'' : CombinatorialMapB D'' V'' E'' F''}
    {o'' : Orientation M''} {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}}
    {g : stateSpace k C M' o' base' →ₗ[k] stateSpace k C M'' o'' base''}
    {S : space k C M' o' base'.1 → space k C M'' o'' base''.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M' o' base' M'' o'' base'' g S) :
    IsTransition k r Dg M o base M'' o'' base'' (g ∘ₗ f) fun a c => ∃ b, R a b ∧ S b c := by
  induction h' with
  | refl =>
    exact h.congr k r Dg M o base (h.cylinderStateSum_comp k r Dg M o base).symm
      fun a c => ⟨fun hac => ⟨c, hac, rfl⟩,
        fun ⟨b, hab, hbc⟩ => h.rel_of_toClosed_eq k r Dg M o base hab hbc⟩
  | eraseVertex hv ho hb _ ih =>
    exact (IsTransition.eraseVertex hv ho hb ih).congr k r Dg M o base
      (LinearMap.comp_assoc _ _ _).symm
      fun a c => ⟨fun ⟨b, ⟨b', hab', hb'b⟩, hbc⟩ => ⟨b', hab', b, hb'b, hbc⟩,
        fun ⟨b', hab', b, hb'b, hbc⟩ => ⟨b, ⟨b', hab', hb'b⟩, hbc⟩⟩
  | addVertex hv ho hb _ ih =>
    exact (IsTransition.addVertex hv ho hb ih).congr k r Dg M o base
      (LinearMap.comp_assoc _ _ _).symm fun a c => Iff.rfl
  | eraseEdge he ho hd hd' hb _ ih =>
    exact (IsTransition.eraseEdge he ho hd hd' hb ih).congr k r Dg M o base
      (LinearMap.comp_assoc _ _ _).symm
      fun a c => ⟨fun ⟨b, ⟨b', hab', hb'b⟩, hbc⟩ => ⟨b', hab', b, hb'b, hbc⟩,
        fun ⟨b', hab', b, hb'b, hbc⟩ => ⟨b, ⟨b', hab', hb'b⟩, hbc⟩⟩
  | addEdge he ho hd hd' hb _ ih =>
    exact (IsTransition.addEdge he ho hd hd' hb ih).congr k r Dg M o base
      (LinearMap.comp_assoc _ _ _).symm fun a c => Iff.rfl

/-- **A sequence of elementary moves can be undone.** For a sequence of moves from `M` to `M'`
with state sum `f` and relation `R`, the inverse moves in the opposite order form a sequence
from `M'` to `M` whose relation is the converse of `R` and whose state sum `g` satisfies
`g ∘ f = A` and `f ∘ g = A'`, the state sums of the cylinders over `M` and `M'`: the two
cylinders glued along `M'`, or along `M`, are a cylinder over one decomposition. So `f` and `g`
are inverse isomorphisms between the Turaev–Viro spaces of `M` and `M'`, the ranges of `A` and
`A'`. -/
theorem IsTransition.exists_symm
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ g : stateSpace k C M' o' base' →ₗ[k] stateSpace k C M o base,
      IsTransition k r Dg M' o' base' M o base g (fun b a => R a b) ∧
      g ∘ₗ f = weightedCylinderSum k M o base.1 r.1 ∧
      f ∘ₗ g = weightedCylinderSum k M' o' base'.1 r.1 := by
  induction h with
  | refl =>
    exact ⟨weightedCylinderSum k M o base.1 r.1,
      (IsTransition.refl (k := k) (r := r) (Dg := Dg) (M := M) (o := o) (base := base)).congr k r
        Dg M o base rfl fun a b => eq_comm,
      cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩,
      cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩⟩
  | @eraseVertex _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d hv ho hb hf ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    have h2 := (isTransition_addVertexStateSum (k := k) (r := r) (Dg := Dg) hv ho
      hb).trans k r Dg M₂ o₂ base₂ hg
    refine ⟨g ∘ₗ addVertexStateSum k hv ho hb base₂.2 r Dg, h2.congr k r Dg M₂ o₂ base₂ rfl
      fun c a => ⟨fun ⟨b, hcb, hab⟩ => ⟨b, hab, hcb.symm⟩,
        fun ⟨b, hab, hbc⟩ => ⟨b, hbc.symm, hab⟩⟩, ?_, ?_⟩
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f,
        addVertexStateSum_comp_eraseVertexStateSum k hv ho base₁.2 hb base₂.2 r Dg,
        hf.cylinderStateSum_comp k r Dg M o base, hgf]
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g f, hfg,
        cylinderStateSum_comp_addVertexStateSum k hv ho base₁.2 hb base₂.2 r Dg,
        eraseVertexStateSum_comp_addVertexStateSum k hv ho base₁.2 hb base₂.2 r Dg]
  | @addVertex _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d hv ho hb hf ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    have h2 := (isTransition_eraseVertexStateSum (k := k) (r := r) (Dg := Dg) hv ho
      hb).trans k r Dg M₂ o₂ base₂ hg
    refine ⟨g ∘ₗ eraseVertexStateSum k hv ho hb base₁.2 r Dg, h2.congr k r Dg M₂ o₂ base₂ rfl
      fun c a => ⟨fun ⟨b, hcb, hab⟩ => hf.rel_of_toClosed_eq k r Dg M o base hab hcb.symm,
        fun hac => ⟨_, rfl, hac⟩⟩, ?_, ?_⟩
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f,
        eraseVertexStateSum_comp_addVertexStateSum k hv ho base₂.2 hb base₁.2 r Dg,
        hf.cylinderStateSum_comp k r Dg M o base, hgf]
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g f, hfg,
        cylinderStateSum_comp_eraseVertexStateSum k hv ho base₂.2 hb base₁.2 r Dg,
        addVertexStateSum_comp_eraseVertexStateSum k hv ho base₂.2 hb base₁.2 r Dg]
  | @eraseEdge _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d he ho hd hd' hb hf ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    have h2 := (isTransition_addEdgeStateSum (k := k) (r := r) (Dg := Dg) hd hd' he ho
      hb).trans k r Dg M₂ o₂ base₂ hg
    refine ⟨g ∘ₗ addEdgeStateSum k he ho hd hd' hb base₂.2 r, h2.congr k r Dg M₂ o₂ base₂
      rfl fun c a => ⟨fun ⟨b, hcb, hab⟩ => ⟨b, hab, hcb.symm⟩,
        fun ⟨b, hab, hbc⟩ => ⟨b, hbc.symm, hab⟩⟩, ?_, ?_⟩
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f,
        addEdgeStateSum_comp_eraseEdgeStateSum k he ho base₁.2 hd hd' hb base₂.2 r,
        hf.cylinderStateSum_comp k r Dg M o base, hgf]
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g f, hfg,
        cylinderStateSum_comp_addEdgeStateSum k he ho base₁.2 hd hd' hb base₂.2 r,
        eraseEdgeStateSum_comp_addEdgeStateSum k he ho base₁.2 hd hd' hb base₂.2 r]
  | @addEdge _ _ _ _ _ _ _ _ _ _ M₁ M₂ o₁ o₂ base₁ base₂ f R ι d he ho hd hd' hb hf ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    have h2 := (isTransition_eraseEdgeStateSum (k := k) (r := r) (Dg := Dg) hd hd' he ho
      hb).trans k r Dg M₂ o₂ base₂ hg
    refine ⟨g ∘ₗ eraseEdgeStateSum k he ho hd hd' hb base₁.2 r, h2.congr k r Dg M₂ o₂ base₂
      rfl fun c a => ⟨fun ⟨b, hcb, hab⟩ => hf.rel_of_toClosed_eq k r Dg M o base hab hcb.symm,
        fun hac => ⟨_, rfl, hac⟩⟩, ?_, ?_⟩
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc f,
        eraseEdgeStateSum_comp_addEdgeStateSum k he ho base₂.2 hd hd' hb base₁.2 r,
        hf.cylinderStateSum_comp k r Dg M o base, hgf]
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g f, hfg,
        cylinderStateSum_comp_eraseEdgeStateSum k he ho base₂.2 hd hd' hb base₁.2 r,
        addEdgeStateSum_comp_eraseEdgeStateSum k he ho base₂.2 hd hd' hb base₁.2 r]

/-- **The Turaev–Viro spaces of two cell decompositions of a surface are isomorphic.** The
state sum of the cylinder along a sequence of elementary moves from `M` to `M'` restricts to a
bijection from the range of the state sum of the cylinder over `M` to the range of the state
sum of the cylinder over `M'` (Balsam and Kirillov, Theorem 4.4). -/
theorem IsTransition.bijOn
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    Set.BijOn f (LinearMap.range (weightedCylinderSum k M o base.1 r.1))
      (LinearMap.range (weightedCylinderSum k M' o' base'.1 r.1)) := by
  obtain ⟨g, hg, hgf, hfg⟩ := h.exists_symm k r Dg M o base
  have hAg := hg.cylinderStateSum_comp k r Dg M' o' base'
  have hgfA : ∀ z, g (f (weightedCylinderSum k M o base.1 r.1 z)) =
      weightedCylinderSum k M o base.1 r.1 z :=
    fun z => (LinearMap.congr_fun hgf _).trans
      (LinearMap.congr_fun
        (cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩) z)
  refine ⟨fun x _ => ⟨f x, LinearMap.congr_fun (h.cylinderStateSum_comp k r Dg M o base) x⟩,
    ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [← hgfA x, ← hgfA y, hxy]
  · rintro _ ⟨z, rfl⟩
    exact ⟨g z, ⟨g z, LinearMap.congr_fun hAg z⟩, LinearMap.congr_fun hfg z⟩

/-- **The state sum of the cylinder between two cell decompositions does not depend on the
sequence of moves.** Two sequences of elementary moves from `M` to `M'` that relate every
string net dual to `M` to a common string net dual to `M'` have the same state sum: the cell
decomposition of the cylinder that a sequence gives plays no role (Balsam and Kirillov,
Theorem 4.4). -/
theorem IsTransition.eq_of_forall_exists_rel
    {f g : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R R' : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M o base M' o' base' g R')
    (hR : ∀ a, ∃ b, R a b ∧ R' a b) : f = g := by
  obtain ⟨T, hT, hρ⟩ := h.exists_linearEquiv k r Dg M o base
  obtain ⟨T', hT', hρ'⟩ := h'.exists_linearEquiv k r Dg M o base
  have hs : Function.Surjective (toClosed k C M o base.1) := Submodule.mkQ_surjective _
  have hTT' : T = T' := LinearEquiv.ext fun z => by
    obtain ⟨a, rfl⟩ := hs z
    obtain ⟨b, hab, hab'⟩ := hR a
    rw [hT a b hab, hT' a b hab']
  have hDg : Dg.1 ≠ 0 := fun h0 => by
    have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rw [PivotalCategoryB.categoryDim, ← sq_eq_finsum_scalarDim_sq k Dg.2, h0,
      zero_pow two_ne_zero] at hne
    exact hne rfl
  have hfg : (Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base'.1 ∘ₗ
      weightedDualGraphMap k M' o' base'.1 r.1) ∘ₗ f =
          (Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base'.1 ∘ₗ
      weightedDualGraphMap k M' o' base'.1 r.1) ∘ₗ g := by
    rw [hρ, hρ', hTT']
  refine eq_of_cylinderStateSum_comp_eq k M' o' base'.1 base'.2
      ⟨r.1, r.2.1⟩ f g
    (h.cylinderStateSum_comp k r Dg M o base)
    (h'.cylinderStateSum_comp k r Dg M o base) (LinearMap.ext fun x => ?_)
  have hx := LinearMap.congr_fun hfg x
  exact smul_right_injective _ (pow_ne_zero (Nat.card V') (inv_ne_zero hDg)) hx

/-- The state sum of the cylinder along a sequence of elementary moves is determined by the
relation of the sequence. -/
theorem IsTransition.eq
    {f g : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M o base M' o' base' g R) : f = g :=
  h.eq_of_forall_exists_rel k r Dg M o base h' fun a =>
    (h.exists_rel k r Dg M o base a).imp fun _ hab => ⟨hab, hab⟩

/-- **A closed sequence of elementary moves that fixes the string nets is a cylinder.** A
sequence of moves from a cell decomposition to itself that relates every string net to itself
has the state sum of the cylinder over the decomposition. -/
theorem IsTransition.eq_cylinderStateSum
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M o base}
    {R : space k C M o base.1 → space k C M o base.1 → Prop}
    (h : IsTransition k r Dg M o base M o base f R) (hR : ∀ a, R a a) :
    f = weightedCylinderSum k M o base.1 r.1 :=
  h.eq_of_forall_exists_rel k r Dg M o base IsTransition.refl fun a => ⟨a, hR a, rfl⟩

end StringNet
