import Canon.Lemmas.Supergeometry.LocalBases
import Canon.Lemmas.Supergeometry.LocalSystem

/-!
# Maps and products of locally constant families

Locally constant maps and products of locally constant families of super vector spaces extend to the
sections of the families.

## Main definitions

* `Supermanifold.LocalSystem.Map f F G`: locally constant maps over a morphism `f`.
* `Supermanifold.LocalSystem.Map.onSections`: the pullback of sections.
* `Supermanifold.LocalSystem.Product F G H`: locally constant products.
* `Supermanifold.LocalSystem.Product.onSections`: the product of sections.
-/

open TopologicalSpace Set Filter Topology SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold.LocalSystem

open ModuleSheaf

variable {S T : Supermanifold.{u}} {f : Supermanifold.Hom T S} {F G H : LocalSystem S.space}
  {F' : LocalSystem T.space} {U V : Opens S.space}

theorem hasBases_sheaf (F : LocalSystem S.space) : F.sheaf.HasBases := fun s =>
  have ⟨N, n, _, hs, hv, hb⟩ := exists_flat_basis F s
  ⟨N, n, _, hs, F.locallyFree.isBasis fun _ h => bijective_linearCombination hv hb h⟩

/-- A locally constant family of lines is free on a nonzero section. -/
theorem isFreeOn_toSection {e : ∀ s : (⊤ : Opens S.space), F.fibre s.1} (he : F.IsFlat e)
    (h : ∀ s v, ∃! c : ℝ, c • e s = v) : F.sheaf.IsFreeOn he.toSection :=
  IsBasis.isFreeOn <| F.locallyFree.isBasis fun _ => bijective_linearCombination (fun _ => he)
    fun s => ⟨(Module.Basis.singleton (Fin 1) ℝ).map (.ofBijective
      (LinearMap.toSpanSingleton ℝ _ (e s)) ((Function.bijective_iff_existsUnique _).2 (h s))),
      fun i => by simp⟩

/-- A locally constant map over a morphism `f`, from a family on its target to one on its source. -/
structure Map (f : Supermanifold.Hom T S) (F : LocalSystem S.space) (F' : LocalSystem T.space) where
  /-- The map of the fibres. -/
  app : ∀ t, F.fibre (f t) →ₗ[ℝ] F'.fibre t
  app_parity : ∀ t v, app t (F.parity (f t) v) = F'.parity t (app t v)
  isFlat_app : ∀ t, ∀ᶠ t' in 𝓝 t, ∀ v,
    app t' (F.transport (f t) (f t') v) = F'.transport t t' (app t v)

namespace Map

variable (φ : Map f F F')

/-- The pullback of sections over an open set. -/
def pullback (U : Opens S.space) :
    F.sections U →+ F'.sections (Opens.comap f.toContinuousMap U) where
  toFun x := ⟨fun t => tensorMap (f.stalkMap t.1) (φ.app t.1) (x.1 ⟨f t.1, t.2⟩), fun t => by
    obtain ⟨W, hW, τ, hs, h⟩ := exists_rep x t.2 (Eventually.of_forall fun _ => trivial)
    obtain ⟨O, ht, hO⟩ := exists_opens (φ.isFlat_app t.1)
    refine ⟨Opens.comap f.toContinuousMap W ⊓ O, tensorMap (T.restrict inf_le_left) .id
      (tensorMap (f.pullback W) (φ.app t.1) τ), ⟨hs, ht⟩, fun t' ht' _ => ?_⟩
    refine (congrArg (tensorMap _ _) (h (f t') ht'.1).2).trans ?_
    rw [tensorMap_germ_restrict, tensorMap_tensorMap, tensorMap_tensorMap]
    exact congrArg (tensorMap _ · τ) (LinearMap.ext (hO t' ht'.2))⟩
  map_zero' := Subtype.ext (funext fun t => map_zero _)
  map_add' x y := Subtype.ext (funext fun t => map_add _ _ _)

theorem pullback_smul (a : S.functions U) (x : F.sections U) :
    φ.pullback U (a • x) = f.pullback U a • φ.pullback U x :=
  Subtype.ext (funext fun _ => tensorMap_smul _ _ _ _)

/-- The pullback of sections. -/
def onSections : Cohomomorphism f F.sheaf F'.sheaf where
  app := φ.pullback
  continuous := F.hasBases_sheaf.continuous_semilinear (W := F'.sheaf) φ.pullback (fun _ _ => rfl)
    fun _ => φ.pullback_smul
  natural _ _ := rfl
  app_smul _ := φ.pullback_smul
  app_parity _ _ := Subtype.ext (funext fun t => tensorMap_parity _ (φ.app_parity t.1) _)

variable {φ} in
theorem isFlat {v : ∀ s : U, F.fibre s.1} (hv : F.IsFlat v) :
    F'.IsFlat fun t : Opens.comap f.toContinuousMap U => φ.app t.1 (v ⟨f t.1, t.2⟩) := fun t => by
  filter_upwards [φ.isFlat_app t.1, f.toContinuousMap.continuous.continuousAt.eventually
    (hv ⟨f t.1, t.2⟩)] with t' h h' ht'
  exact (h _).symm.trans (congrArg (φ.app t') (h' ht'))

theorem pullback_toSection {v : ∀ s : U, F.fibre s.1} (hv : F.IsFlat v) :
    φ.pullback U hv.toSection = (φ.isFlat hv).toSection :=
  Subtype.ext (funext fun t => by
    change tensorMap (f.stalkMap t.1) (φ.app t.1) (1 ⊗ₜ _) = 1 ⊗ₜ _
    rw [tensorMap_tmul, map_one])

variable {φ} in
/-- A locally constant map that is bijective on the fibres is a pullback. -/
theorem isPullback_onSections (hφ : ∀ t, Function.Bijective (φ.app t)) :
    φ.onSections.IsPullback := by
  refine Cohomomorphism.isPullback_of_frames _ fun t => ?_
  obtain ⟨N, n, v, hs, hv, hb⟩ := exists_flat_basis F (f t)
  refine ⟨N, Fin n, inferInstance, _, hs, F.locallyFree.isBasis fun _ h =>
    bijective_linearCombination hv hb h, ?_⟩
  refine (congrArg F'.sheaf.IsBasis (funext fun i => (φ.pullback_toSection (hv i)).symm)).mp
    (F'.locallyFree.isBasis fun _ h => bijective_linearCombination (fun i => φ.isFlat (hv i))
      (fun t => ?_) h)
  obtain ⟨b, hb⟩ := hb ⟨f t.1, t.2⟩
  exact ⟨b.map (.ofBijective (φ.app t.1) (hφ t.1)), fun i =>
    (b.map_apply _ _).trans (congrArg (φ.app t.1) (hb i))⟩

end Map

/-- A locally constant product of vectors in two families with values in a third one. -/
structure Product (F G H : LocalSystem S.space) where
  /-- The product in the fibres. -/
  app : ∀ s, F.fibre s →ₗ[ℝ] G.fibre s →ₗ[ℝ] H.fibre s
  app_parity : ∀ s v w, H.parity s (app s v w) = app s (F.parity s v) (G.parity s w)
  isFlat_app : ∀ s, ∀ᶠ s' in 𝓝 s, ∀ v w,
    app s' (F.transport s s' v) (G.transport s s' w) = H.transport s s' (app s v w)

namespace Product

variable (β : Product F G H)

/-- The product of sections over an open set. -/
def mul (U : Opens S.space) : F.sections U →ₗ[ℝ] G.sections U →ₗ[ℝ] H.sections U :=
  LinearMap.mk₂ ℝ (fun x y => ⟨fun s => tensorMul _ (F.parity s.1) (β.app s.1) (x.1 s) (y.1 s),
      fun s => by
        obtain ⟨W, hW, τ, hs, h⟩ := exists_rep x s.2
          ((F.transport_parity s.1).and (β.isFlat_app s.1))
        obtain ⟨W', hW', τ', hs', h'⟩ := exists_rep y s.2 (.of_forall fun _ => trivial)
        refine ⟨W ⊓ W', tensorMul _ (F.parity s.1) (β.app s.1)
          (tensorMap (S.restrict inf_le_left) .id τ) (tensorMap (S.restrict inf_le_right) .id τ'),
          ⟨hs, hs'⟩, fun t ht _ => ?_⟩
        rw [tensorMap_tensorMul (P' := F.parity t) (β' := β.app t) (germ ht)
          (h := G.transport s.1 t) (h t ht.1).1.1 fun v w => ((h t ht.1).1.2 v w).symm,
          tensorMap_germ_restrict, tensorMap_germ_restrict, ← (h t ht.1).2, ← (h' t ht.2).2]⟩)
    (fun x x' y => Subtype.ext (funext fun s => LinearMap.map_add₂ _ _ _ _))
    (fun c x y => Subtype.ext (funext fun s => LinearMap.map_smul₂ _ _ _ _))
    (fun x y y' => Subtype.ext (funext fun s => map_add _ _ _))
    (fun c x y => Subtype.ext (funext fun s =>
      map_smul (tensorMul _ (F.parity s.1) (β.app s.1) (x.1 s)) c (y.1 s)))

theorem mul_smul_left (a : S.functions U) (x : F.sections U) (y : G.sections U) :
    β.mul U (a • x) y = a • β.mul U x y :=
  Subtype.ext (funext fun _ => tensorMul_smul_left _ _ _)

theorem mul_smul_right (a : S.functions U) (x : F.sections U) (y : G.sections U) :
    β.mul U x (a • y) = evenPart a • β.mul U x y +
      oddComponent a • β.mul U (F.sectionParity U x) y :=
  Subtype.ext (funext fun s => by
    refine (tensorMul_smul_right (F.parity_parity s.1) (G.parity_parity s.1) (germ s.2 a)
      _ _).trans ?_
    rw [← map_evenPart, ← map_oddComponent]
    rfl)

/-- The product of sections. -/
def onSections : Bilinear F.sheaf G.sheaf H.sheaf where
  app := β.mul
  continuous := F.hasBases_sheaf.continuous_bilinear (W := H.sheaf) G.hasBases_sheaf β.mul
    (fun _ _ _ => rfl) (fun _ => β.mul_smul_left) fun _ => β.mul_smul_right
  natural _ _ _ := rfl
  app_smul_left _ := β.mul_smul_left
  app_smul_right _ := β.mul_smul_right
  app_parity _ _ _ := Subtype.ext (funext fun s =>
    parity_tensorMul (F.parity_parity s.1) (G.parity_parity s.1) (β.app_parity s.1) _ _)

variable {β} in
theorem isFlat {v : ∀ s : U, F.fibre s.1} {w : ∀ s : U, G.fibre s.1} (hv : F.IsFlat v)
    (hw : G.IsFlat w) : H.IsFlat fun s : U => β.app s.1 (v s) (w s) := fun s => by
  filter_upwards [β.isFlat_app s.1, hv s, hw s] with t h h' h'' ht
  rw [← h, h' ht, h'' ht]

theorem mul_toSection {v : ∀ s : U, F.fibre s.1} {w : ∀ s : U, G.fibre s.1} (hv : F.IsFlat v)
    (hw : G.IsFlat w) : β.mul U hv.toSection hw.toSection = (β.isFlat hv hw).toSection :=
  Subtype.ext (funext fun s => by
    change tensorMul _ (F.parity s.1) (β.app s.1) (1 ⊗ₜ _) (1 ⊗ₜ _) = 1 ⊗ₜ _
    rw [tensorMul_tmul_one])

end Product

section Laws

namespace Map

theorem pullback_eq_self {φ : Map (.id S) F F} (h : ∀ s v, φ.app s v = v) (x : F.sections U) :
    φ.pullback U x = x :=
  Subtype.ext (funext fun s => tensorMap_eq_self (Hom.stalkMap_id s.1) (h s.1) _)

theorem pullback_pullback {R : Supermanifold.{u}} {g : Supermanifold.Hom R T}
    {F'' : LocalSystem R.space} {φ : Map f F F'} {ψ : Map g F' F''} {χ : Map (f.comp g) F F''}
    (h : ∀ r v, χ.app r v = ψ.app r (φ.app (g r) v)) (x : F.sections U) :
    χ.pullback U x = ψ.pullback _ (φ.pullback U x) :=
  Subtype.ext (funext fun r => by
    refine Eq.trans ?_ (tensorMap_tensorMap _ _ _ _ _).symm
    exact congrArg₂ (tensorMap · · _) (Hom.stalkMap_comp f g r.1) (LinearMap.ext (h r.1)))

theorem pullback_eq_parity {φ : Map (parityHom S) F F} (h : ∀ s v, φ.app s v = F.parity s v)
    (x : F.sections U) : φ.pullback U x = F.sectionParity U x :=
  Subtype.ext (funext fun s => LinearMap.congr_fun (congrArg₂ TensorProduct.map
    (LinearMap.ext (stalkMap_parityHom s.1)) (LinearMap.ext (h s.1))) _)

theorem pullback_mul {G' H' : LocalSystem T.space} {φ : Map f H H'} {φ₁ : Map f F F'}
    {φ₂ : Map f G G'} {β : Product F G H} {β' : Product F' G' H'}
    (h : ∀ t v w, φ.app t (β.app (f t) v w) = β'.app t (φ₁.app t v) (φ₂.app t w))
    (x : F.sections U) (y : G.sections U) :
    φ.pullback U (β.mul U x y) = β'.mul _ (φ₁.pullback U x) (φ₂.pullback U y) :=
  Subtype.ext (funext fun t => tensorMap_tensorMul _ (φ₁.app_parity t.1) (h t.1) _ _)

end Map

namespace Product

theorem mul_assoc {F₁ F₂ F₃ F₁₂ F₂₃ F : LocalSystem S.space} {a : Product F₁ F₂ F₁₂}
    {b : Product F₁₂ F₃ F} {c : Product F₂ F₃ F₂₃} {d : Product F₁ F₂₃ F}
    (h : ∀ s v w u, b.app s (a.app s v w) u = d.app s v (c.app s w u)) (x : F₁.sections U)
    (y : F₂.sections U) (z : F₃.sections U) :
    b.mul U (a.mul U x y) z = d.mul U x (c.mul U y z) :=
  Subtype.ext (funext fun s => tensorMul_assoc (F₁.parity_parity s.1) (F₂.parity_parity s.1)
    (F₃.parity_parity s.1) (a.app_parity s.1) (h s.1) _ _ _)

theorem mul_comm {β : Product F G H} {β' : Product G F H} (h : ∀ s v w p q,
      F.parity s v = (-1 : ℤ) ^ p • v → G.parity s w = (-1 : ℤ) ^ q • w →
        β.app s v w = (-1 : ℤ) ^ (p * q) • β'.app s w v) {x : F.sections U} {y : G.sections U}
    {p q : ℕ} (hx : F.sectionParity U x = (-1 : ℤ) ^ p • x)
    (hy : G.sectionParity U y = (-1 : ℤ) ^ q • y) :
    β.mul U x y = (-1 : ℤ) ^ (p * q) • β'.mul U y x :=
  Subtype.ext (funext fun s => tensorMul_comm (F.parity_parity s.1) (G.parity_parity s.1) (h s.1)
    (congrFun (congrArg Subtype.val hx) s) (congrFun (congrArg Subtype.val hy) s))

theorem mul_mul_mul_comm {F₁ F₂ G₁ G₂ D₁ D₂ D : LocalSystem S.space} {k : Product D₂ D₁ D}
    {w₁ : Product F₁ G₁ D₁} {w₂ : Product F₂ G₂ D₂} {w : Product F G D} {g : Product F₂ F₁ F}
    {g' : Product G₂ G₁ G} (h : ∀ s u₁ v₁ u₂ v₂ p q, F₁.parity s u₁ = (-1 : ℤ) ^ p • u₁ →
      G₂.parity s v₂ = (-1 : ℤ) ^ q • v₂ → k.app s (w₂.app s u₂ v₂) (w₁.app s u₁ v₁) =
        (-1 : ℤ) ^ (p * q) • w.app s (g.app s u₂ u₁) (g'.app s v₂ v₁)) {x₁ : F₁.sections U}
    {y₂ : G₂.sections U} {p q : ℕ} (hx : F₁.sectionParity U x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : G₂.sectionParity U y₂ = (-1 : ℤ) ^ q • y₂) (y₁ : G₁.sections U) (x₂ : F₂.sections U) :
    k.mul U (w₂.mul U x₂ y₂) (w₁.mul U x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • w.mul U (g.mul U x₂ x₁) (g'.mul U y₂ y₁) :=
  Subtype.ext (funext fun s => tensorMul_mul_mul_comm (F₁.parity_parity s.1) (F₂.parity_parity s.1)
    (G₁.parity_parity s.1) (G₂.parity_parity s.1) (w₂.app_parity s.1) (g.app_parity s.1) (h s.1)
    (congrFun (congrArg Subtype.val hx) s) (congrFun (congrArg Subtype.val hy) s) _ _)

theorem one_mul {β : Product G F F} {e : ∀ s : U, G.fibre s.1} (he : G.IsFlat e)
    (hp : ∀ s : U, G.parity s.1 (e s) = e s) (h : ∀ (s : U) v, β.app s.1 (e s) v = v)
    (x : F.sections U) : β.mul U he.toSection x = x :=
  Subtype.ext (funext fun s => (one_tensorMul (hp s) _).trans (tensorMap_eq_self rfl (h s) _))

theorem mul_one {β : Product F G F} {e : ∀ s : U, G.fibre s.1} (he : G.IsFlat e)
    (h : ∀ (s : U) v, β.app s.1 v (e s) = v) (x : F.sections U) : β.mul U x he.toSection = x :=
  Subtype.ext (funext fun s => (tensorMul_one _ _).trans (tensorMap_eq_self rfl (h s) _))

theorem pullback_one_mul {β : Product G F H} {φ : Map (.id S) H F} {e : ∀ s : U, G.fibre s.1}
    (he : G.IsFlat e) (hp : ∀ s : U, G.parity s.1 (e s) = e s)
    (h : ∀ (s : U) v, φ.app s.1 (β.app s.1 (e s) v) = v) (x : F.sections U) :
    φ.pullback U (β.mul U he.toSection x) = x :=
  Subtype.ext (funext fun s => (congrArg (tensorMap _ _) (one_tensorMul (hp s) _)).trans
    ((tensorMap_tensorMap _ _ _ _ _).trans (tensorMap_eq_self (Hom.stalkMap_id s.1) (h s) _)))

end Product

end Laws

end Supermanifold.LocalSystem

end
