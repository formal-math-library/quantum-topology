import Canon.Lemmas.Supergeometry.FlatHom
import Canon.Lemmas.Supergeometry.Line.FlatTwist
import Canon.Lemmas.Supergeometry.Line.TwistAlgebra

/-!
# Dual twists

Vectors for a twist and for its dual give linear maps between the spaces of the dual at the two ends
of a bordism.

## Main definitions

* `Supermanifold.FlatTwist.Duality T T'`: the twists `T` and `T'` are dual to each other.
* `Supermanifold.FlatTwist.Duality.toHom`: the linear maps that belong to vectors for both twists.
-/

open TopologicalSpace Set Filter Topology Module SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold

open LineBordism

/-- A vector of a super vector space may be assumed to be homogeneous. -/
theorem parity_induction {F : Type*} [AddCommGroup F] [Module ℝ F] {P : F →ₗ[ℝ] F}
    (hP : ∀ v, P (P v) = v) {C : F → Prop} (add : ∀ v w, C v → C w → C (v + w))
    (homogeneous : ∀ p v, P v = (-1 : ℤ) ^ p • v → C v) (v : F) : C v := by
  obtain ⟨v₀, v₁, h₀, h₁, rfl⟩ := exists_eq_add_of_parity hP v
  exact add _ _ (homogeneous _ _ h₀) (homogeneous _ _ h₁)

/-- The map of an identity bordism, followed by the map of a core to another one. -/
theorem LineBordism.Map.comp_onFamily_ofObject {S' S : Supermanifold.{u}} {f : Hom S' S}
    {M' M : Supermanifold.{u}} {A' : Set M'.space} {A : Set M.space} {Y' : LineObject S'}
    {Y : LineObject S} {ψ : LineObject.Map f Y' Y} {o' : Germ (range Y'.incl) A'}
    {o : Germ (range Y.incl) A} {k : Germ A' A} (h : o.comp ψ.germ = k.comp o') :
    k.comp (o'.comp (.ofSubset (core_refl Y').subset)) =
      (o.comp (.ofSubset (core_refl Y).subset)).comp (ofObject ψ).onFamily := by
  refine (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) (h.symm.trans
    ((congrArg (Germ.comp · _) (o.comp_ofSubset_comp_ofSubset (core_refl Y).superset
      (core_refl Y).subset).symm).trans (Germ.comp_assoc _ _ _)))).trans (Germ.comp_assoc _ _ _))

/-- A duality of two locally constant twists: perfect pairings of the super vector spaces of all
bordisms, for which gluing bordisms on one side is adjoint to gluing them on the other. -/
structure FlatTwist.Duality (T T' : FlatTwist.{u}) where
  /-- The pairing at a bordism. -/
  pair : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s,
    (T.obj B).fibre s →ₗ[ℝ] (T'.obj B).fibre s →ₗ[ℝ] ℝ
  pair_parity : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s x y,
    pair B s ((T.obj B).parity s x) ((T'.obj B).parity s y) = pair B s x y
  pair_transport : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s,
    ∀ᶠ t in 𝓝 s, ∀ x y,
      pair B t ((T.obj B).transport s t x) ((T'.obj B).transport s t y) = pair B s x y
  pair_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : LineBordism.Map f B' B) (h : φ.IsFibrewise) t x y,
      pair B' t ((T.map φ h).app t x) ((T'.map φ h).app t y) = pair B (f t) x y
  existsUnique_pair : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) s
    (l : (T.obj B).fibre s →ₗ[ℝ] ℝ), ∃! y, ∀ x, pair B s x y = l x
  pair_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s x₂ y₂ x₁ y₁ v p q,
    (T.obj B₁).parity s x₁ = (-1 : ℤ) ^ p • x₁ → (T'.obj B₂).parity s y₂ = (-1 : ℤ) ^ q • y₂ →
      (∀ u, pair Y₁.refl s u v = pair B₁ s ((T.glue B₁.isGluing_reflRight).app s u x₁) y₁) →
        pair B s ((T.glue g).app s x₂ x₁) ((T'.glue g).app s y₂ y₁) =
          (-1) ^ (p * q) * pair B₂ s x₂ ((T'.glue B₂.isGluing_reflLeft).app s y₂ v)
  pair_union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) s x y x' y' p q,
    (T.obj C).parity s x' = (-1 : ℤ) ^ p • x' → (T'.obj B).parity s y = (-1 : ℤ) ^ q • y →
      pair D s ((T.union w).app s x x') ((T'.union w).app s y y') =
        (-1) ^ (p * q) * (pair B s x y * pair C s x' y')
  /-- The pairings with the products of the algebras at both ends are perfect. -/
  existsUnique_pair_glue : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)
    s (b : (T.obj Y₁.refl).fibre s →ₗ[ℝ] (T'.obj Y₀.refl).fibre s →ₗ[ℝ] ℝ),
    ∃! z : (T.obj B).fibre s ⊗[ℝ] (T'.obj B).fibre s, ∀ u w, TensorProduct.lift ((pair B s).compl₁₂
      ((T.glue B.isGluing_reflRight).app s u)
      ((T'.glue B.isGluing_reflLeft).app s |>.flip w)) z = b u w

namespace FlatTwist

section Assoc

variable (T : FlatTwist.{u}) {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S}
  {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) (s : S.space)

/-- Gluing commutes with the action of the algebra of the target. -/
theorem refl_glue (u x y) : (T.glue B.isGluing_reflRight).app s u ((T.glue g).app s x y) =
    (T.glue g).app s ((T.glue B₂.isGluing_reflRight).app s u x) y :=
  T.glue_assoc g B.isGluing_reflRight B₂.isGluing_reflRight g g₁.id_comp
    (g₂.id_comp.trans g₂.comp_id.symm)
    ((congrArg (Germ.comp · _) g.2.1.2.1.symm).trans (Germ.comp_assoc _ _ _)) s y x u

/-- Gluing commutes with the action of the algebra of the source. -/
theorem glue_refl (x y w) : (T.glue B.isGluing_reflLeft).app s ((T.glue g).app s x y) w =
    (T.glue g).app s x ((T.glue B₁.isGluing_reflLeft).app s y w) :=
  (T.glue_assoc B₁.isGluing_reflLeft g g B.isGluing_reflLeft
    ((Germ.comp_assoc _ _ _).symm.trans (congrArg (Germ.comp · _) g.2.1.1))
    (g₁.comp_id.trans g₁.id_comp.symm) g₂.id_comp.symm s w y x).symm

/-- The two ways to glue an identity bordism from two copies of itself agree. -/
theorem glue_reflLeft (Y : LineObject S) :
    T.glue Y.refl.isGluing_reflLeft = T.glue Y.refl.isGluing_reflRight := by
  have h {g₁ g₂ g₁' g₂' : Germ Y.refl.core Y.refl.core} (g : IsGluing g₁ g₂) (g' : IsGluing g₁' g₂')
      (h₁ : g₁ = g₁') (h₂ : g₂ = g₂') : T.glue g = T.glue g' := by
    subst h₁ h₂
    rfl
  exact h _ _ (outgoing_refl_comp Y) (outgoing_refl_comp Y).symm

end Assoc

namespace Duality

variable {T T' : FlatTwist.{u}} (D : Duality T T') {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S}
  (B : LineBordism Y₀ Y₁) (s : S.space)

/-- The vectors for the second twist are the functionals on those for the first one. -/
def toDual : (T'.obj B).fibre s ≃ₗ[ℝ] Dual ℝ ((T.obj B).fibre s) :=
  .ofBijective (D.pair B s).flip ((Function.bijective_iff_existsUnique _).2 fun l =>
    (D.existsUnique_pair B s l).imp fun _ h => ⟨LinearMap.ext h.1, fun z hz =>
      h.2 z (LinearMap.congr_fun hz)⟩)

variable {B s}

theorem ext_pair {y y' : (T'.obj B).fibre s} (h : ∀ x, D.pair B s x y = D.pair B s x y') : y = y' :=
  (D.toDual B s).injective (LinearMap.ext h)

theorem pair_toDual_symm (l : Dual ℝ ((T.obj B).fibre s)) (x) :
    D.pair B s x ((D.toDual B s).symm l) = l x :=
  LinearMap.congr_fun ((D.toDual B s).apply_symm_apply l) x

variable (B s)

/-- The linear map between the spaces of the second twist at the two ends that belongs to vectors
for both twists. -/
def action : (T.obj B).fibre s →ₗ[ℝ] (T'.obj B).fibre s →ₗ[ℝ]
    (T'.obj Y₀.refl).fibre s →ₗ[ℝ] (T'.obj Y₁.refl).fibre s :=
  .mk₂ ℝ (fun x y => (D.toDual Y₁.refl s).symm.toLinearMap ∘ₗ
      ((D.pair B s).compl₁₂ ((T.glue B.isGluing_reflRight).app s |>.flip x)
        ((T'.glue B.isGluing_reflLeft).app s y)).flip)
    (fun x x' y => LinearMap.ext fun w => D.ext_pair fun u => by simp [pair_toDual_symm])
    (fun c x y => LinearMap.ext fun w => D.ext_pair fun u => by simp [pair_toDual_symm])
    (fun x y y' => LinearMap.ext fun w => D.ext_pair fun u => by simp [pair_toDual_symm])
    (fun c x y => LinearMap.ext fun w => D.ext_pair fun u => by simp [pair_toDual_symm])

theorem pair_action (u x y w) : D.pair Y₁.refl s u (D.action B s x y w) =
    D.pair B s ((T.glue B.isGluing_reflRight).app s u x)
      ((T'.glue B.isGluing_reflLeft).app s y w) :=
  D.pair_toDual_symm _ u

theorem parity_action (x y w) : (T'.obj Y₁.refl).parity s (D.action B s x y w) =
    D.action B s ((T.obj B).parity s x) ((T'.obj B).parity s y)
      ((T'.obj Y₀.refl).parity s w) := D.ext_pair fun u => by
  rw [pair_action, ← (T.obj Y₁.refl).parity_parity s u, D.pair_parity, pair_action,
    ← LocalSystem.Product.app_parity, ← LocalSystem.Product.app_parity, D.pair_parity]

/-- The linear maps that belong to vectors for both twists, in families. -/
def toHom : LocalSystem.Product (T.obj B) (T'.obj B)
    (.hom (T'.obj Y₀.refl) (T'.obj Y₁.refl)) where
  app := D.action B
  app_parity s x y := LinearMap.ext fun w => by
    refine (D.parity_action B s x y _).trans (congrArg _ ?_)
    exact (T'.obj Y₀.refl).parity_parity s w
  isFlat_app s := by
    filter_upwards [(T.glue B.isGluing_reflRight).isFlat_app s,
      (T'.glue B.isGluing_reflLeft).isFlat_app s, D.pair_transport B s, D.pair_transport Y₁.refl s,
      (T.obj Y₁.refl).bijective_transport s, (T'.obj Y₀.refl).bijective_transport s,
      (T'.obj Y₁.refl).bijective_transport s] with t h h' k k' i j j' x y
    change _ = LocalSystem.homTransport _ _ s t _
    rw [LocalSystem.homTransport_eq j j']
    refine (homMap_eq j j' fun w => D.ext_pair fun u => ?_).symm
    obtain ⟨u, rfl⟩ := i.2 u
    exact (D.pair_action B t _ _ _ _).trans ((congrArg₂ (fun x y => D.pair B t x y) (h u x)
      (h' y w)).trans ((k _ _).trans ((D.pair_action B s u x y w).symm.trans (k' _ _).symm)))

theorem map_action {S' : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} (φ : LineBordism.Map f B' B)
    (h : φ.IsFibrewise) (t x y w) :
    D.action B' t ((T.map φ h).app t x) ((T'.map φ h).app t y)
      ((T'.map _ (Map.isFibrewise_ofObject h.1)).app t w) =
        (T'.map _ (Map.isFibrewise_ofObject h.2.1)).app t (D.action B (f t) x y w) :=
  D.ext_pair fun u => by
    obtain ⟨u, rfl⟩ := (T.bijective_map _ (Map.isFibrewise_ofObject h.2.1) t).2 u
    rw [D.pair_map, pair_action, pair_action, ← D.pair_map φ h,
      T.map_glue B'.isGluing_reflRight B.isGluing_reflRight φ (.ofObject φ.onTarget) φ h
        (Map.isFibrewise_ofObject h.2.1) h (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)
        (Map.comp_onFamily_ofObject φ.outgoing_comp),
      T'.map_glue B'.isGluing_reflLeft B.isGluing_reflLeft (.ofObject φ.onSource) φ φ
        (Map.isFibrewise_ofObject h.1) h h (Map.comp_onFamily_ofObject φ.incoming_comp)
        (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)]

/-- The linear maps of glued vectors are composites. -/
theorem action_comp {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) (s : S.space)
    (x₂ y₁) {y₂ x₁ p q} (hx : (T.obj B₁).parity s x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : (T'.obj B₂).parity s y₂ = (-1 : ℤ) ^ q • y₂) :
    D.action B₂ s x₂ y₂ ∘ₗ D.action B₁ s x₁ y₁ =
      (-1 : ℤ) ^ (p * q) • D.action B s ((T.glue g).app s x₂ x₁) ((T'.glue g).app s y₂ y₁) :=
  LinearMap.ext fun w => D.ext_pair fun u => by
    have h := D.pair_glue g s ((T.glue B₂.isGluing_reflRight).app s u x₂) y₂ x₁
      ((T'.glue B₁.isGluing_reflLeft).app s y₁ w) (D.action B₁ s x₁ y₁ w) p q hx hy
      fun u => D.pair_action B₁ s u x₁ y₁ w
    rw [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, pair_action, pair_action, refl_glue,
      glue_refl, h, zsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

theorem action_one (Y : LineObject S) : D.action Y.refl s (T.one Y s) (T'.one Y s) = .id :=
  LinearMap.ext fun w => D.ext_pair fun u => by
    rw [pair_action, ← T.glue_reflLeft, T.glue_one, T'.glue_reflLeft, T'.one_glue,
      LinearMap.id_apply]

/-- The linear maps of disjoint unions are tensor products. -/
theorem action_union {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
    {E : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B E} {ψ : LineBordism.Map (.id S) C E}
    (w : φ.IsUnion ψ) (s : S.space) (x y') {y x' p q}
    (hx : (T.obj C).parity s x' = (-1 : ℤ) ^ p • x')
    (hy : (T'.obj B).parity s y = (-1 : ℤ) ^ q • y) :
    homTensor ((T'.obj Y₀.refl).parity s) ((T'.obj Z₀.refl).parity s) ((T'.obj Z₁.refl).parity s)
        ((T'.union (Map.isUnion_ofObject w.2.1)).app s)
        (T'.bijective_union (Map.isUnion_ofObject w.1) s) (D.action B s x y) (D.action C s x' y') =
      (-1 : ℤ) ^ (p * q) • D.action E s ((T.union w).app s x x') ((T'.union w).app s y y') := by
  induction x using parity_induction ((T.obj B).parity_parity s) with
  | add x₀ x₁ h₀ h₁ => simp only [map_add, LinearMap.add_apply, smul_add, h₀, h₁]
  | homogeneous a x h =>
  induction y' using parity_induction ((T'.obj C).parity_parity s) with
  | add y₀ y₁ h₀ h₁ => simp only [map_add, smul_add, h₀, h₁]
  | homogeneous d y' h' =>
  refine hom_ext_of_tensor ((T'.obj Y₀.refl).parity_parity s) ((T'.obj Z₀.refl).parity_parity s)
    (T'.bijective_union (Map.isUnion_ofObject w.1) s) fun r _ w₀ w₁ hr _ => D.ext_pair fun u =>
    LinearMap.congr_fun (hom_ext_of_tensor (k := (D.pair W₁.refl s).flip _)
      (k' := (D.pair W₁.refl s).flip _) ((T.obj Y₁.refl).parity_parity s)
      ((T.obj Z₁.refl).parity_parity s) (T.bijective_union (Map.isUnion_ofObject w.2.1) s)
      fun _ j u₀ u₁ _ hj => ?_) u
  have hC : homParity ((T'.obj Z₀.refl).parity s) ((T'.obj Z₁.refl).parity s)
      (D.action C s x' y') = (-1 : ℤ) ^ (p + d) • D.action C s x' y' := by
    refine ((D.toHom C).app_parity s x' y').trans ?_
    change D.action C s _ _ = _
    rw [hx, h', map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm]
  have hB : (T'.obj Y₁.refl).parity s (D.action B s x y w₀) =
      (-1 : ℤ) ^ (r + q + a) • D.action B s x y w₀ := by
    rw [parity_action, h, hy, hr, map_zsmul, map_zsmul, map_zsmul, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, smul_smul, ← pow_add, ← pow_add]
  rw [LinearMap.flip_apply, LinearMap.flip_apply, homTensor_apply _ hr
    ((T'.obj Z₀.refl).parity_parity s) ((T'.obj Z₁.refl).parity_parity s), homParity_pow hC,
    LinearMap.smul_apply, map_zsmul, map_zsmul, D.pair_union _ s _ _ _ _ _ _ hj hB, pair_action,
    pair_action, LinearMap.smul_apply, map_zsmul, pair_action,
    T.glue_union B.isGluing_reflRight C.isGluing_reflRight E.isGluing_reflRight w
      (Map.isUnion_ofObject w.2.1) w (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)
      (Map.comp_onFamily_ofObject φ.outgoing_comp)
      (ψ.onFamily.comp_id.trans ψ.onFamily.id_comp.symm)
      (Map.comp_onFamily_ofObject ψ.outgoing_comp) s _ _ _ _ _ _ h hj,
    T'.glue_union B.isGluing_reflLeft C.isGluing_reflLeft E.isGluing_reflLeft
      (Map.isUnion_ofObject w.1) w w (Map.comp_onFamily_ofObject φ.incoming_comp)
      (φ.onFamily.comp_id.trans φ.onFamily.id_comp.symm)
      (Map.comp_onFamily_ofObject ψ.incoming_comp)
      (ψ.onFamily.comp_id.trans ψ.onFamily.id_comp.symm) s _ _ _ _ _ _ hr h', map_zsmul,
    map_zsmul, LinearMap.smul_apply, D.pair_union w s _ _ _ _ (p + j) (r + q) ?_ ?_]
  · simp only [zsmul_eq_mul, ← mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add]
    refine congrArg (· * _ * _) (neg_one_pow_congr (even_iff_even_of_cast_eq ?_))
    push_cast
    linear_combination -(p * q : ZMod 2) * CharTwo.two_eq_zero (R := ZMod 2)
  · rw [LocalSystem.Product.app_parity, hj, hx, map_zsmul, map_zsmul, LinearMap.smul_apply,
      smul_smul, ← pow_add]
  · rw [LocalSystem.Product.app_parity, hy, hr, map_zsmul, map_zsmul, LinearMap.smul_apply,
      smul_smul, ← pow_add]

/-- The linear maps between the spaces at the two ends are the tensor product of the two twists. -/
theorem bijective_action : Function.Bijective (TensorProduct.lift (D.action B s)) := by
  refine (Function.bijective_iff_existsUnique _).2 fun k => ?_
  have h (z : (T.obj B).fibre s ⊗[ℝ] (T'.obj B).fibre s) (u w) : TensorProduct.lift
      ((D.pair B s).compl₁₂ ((T.glue B.isGluing_reflRight).app s u)
        ((T'.glue B.isGluing_reflLeft).app s |>.flip w)) z =
      D.pair Y₁.refl s u (TensorProduct.lift (D.action B s) z w) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' => simp only [map_add, h, h', LinearMap.add_apply]
    | tmul x y => exact (D.pair_action B s u x y w).symm
  refine (existsUnique_congr fun z => ?_).1
    (D.existsUnique_pair_glue B s ((D.pair Y₁.refl s).compl₂ k))
  refine ⟨fun e => LinearMap.ext fun w => D.ext_pair fun u => (h z u w).symm.trans (e u w), ?_⟩
  rintro rfl u w
  exact h z u w

end Duality

end FlatTwist

end Supermanifold

end
