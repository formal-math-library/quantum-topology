import Canon.Lemmas.Supergeometry.FlatMaps

/-!
# Tensor products of locally constant families

A locally constant product of super vector spaces is a tensor product of families if it is one in
the fibres.

## Main definitions

* `Supermanifold.LocalSystem.extend`: the locally constant sections near a point.

## Main results

* `Supermanifold.LocalSystem.Product.existsUnique_operator`: the universal property of a product is
  that of its values at the points.
-/

open TopologicalSpace Set Filter Topology SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold.LocalSystem

open ModuleSheaf

/-- Near the second point the transport from the first one is locally constant. -/
structure IsRegular {X : Type u} [TopologicalSpace X] (F : LocalSystem X) (x y : X) : Prop where
  bijective : Function.Bijective (F.transport x y)
  parity : ∀ v, F.transport x y (F.parity x v) = F.parity y (F.transport x y v)
  transport : ∀ᶠ z in 𝓝 y, ∀ v, F.transport y z (F.transport x y v) = F.transport x z v

theorem eventually_isRegular {X : Type u} [TopologicalSpace X] (F : LocalSystem X) (x : X) :
    ∀ᶠ y in 𝓝 x, F.IsRegular x y := by
  filter_upwards [F.bijective_transport x, F.transport_parity x, F.transport_transport x]
    with y h h' h''
  exact ⟨h, h', h''⟩

variable {S : Supermanifold.{u}} {F G H : LocalSystem S.space} {U V : Opens S.space} {s : S.space}

theorem isFlat_transport (h : ∀ t ∈ U, F.IsRegular s t) (v : F.fibre s) :
    F.IsFlat fun t : U => F.transport s t.1 v :=
  fun t => (h t.1 t.2).transport.mono fun _ hz _ => hz v

/-- The locally constant section with a given value at a point. -/
def extend (h : ∀ t ∈ U, F.IsRegular s t) : F.fibre s →ₗ[ℝ] F.sheaf.sections U where
  toFun v := (isFlat_transport h v).toSection
  map_add' _ _ := Subtype.ext (funext fun _ =>
    (congrArg (1 ⊗ₜ ·) (map_add _ _ _)).trans (TensorProduct.tmul_add _ _ _))
  map_smul' _ _ := Subtype.ext (funext fun _ =>
    (congrArg (1 ⊗ₜ ·) (map_smul _ _ _)).trans (TensorProduct.tmul_smul _ _ _))

theorem parity_extend (h : ∀ t ∈ U, F.IsRegular s t) (v : F.fibre s) :
    F.sheaf.parity U (extend h v) = extend h (F.parity s v) :=
  Subtype.ext (funext fun t => by
    change tensorParity _ _ (1 ⊗ₜ F.transport s t.1 v) = 1 ⊗ₜ F.transport s t.1 (F.parity s v)
    rw [tensorParity_tmul, map_one, (h t.1 t.2).parity])

theorem isBasis_extend (h : ∀ t ∈ U, F.IsRegular s t) {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℝ (F.fibre s)) : F.sheaf.IsBasis fun i => extend h (b i) :=
  F.locallyFree.isBasis fun _ => bijective_linearCombination (fun i => isFlat_transport h (b i))
    fun t => ⟨b.map (.ofBijective _ (h t.1 t.2).bijective), fun _ => b.map_apply _ _⟩

namespace Product

variable (β : Product F G H)

/-- Near the second point the transport from the first one is locally constant and respects the
product. -/
structure IsRegular (s t : S.space) : Prop where
  left : F.IsRegular s t
  right : G.IsRegular s t
  target : H.IsRegular s t
  app : ∀ v w, β.app t (F.transport s t v) (G.transport s t w) = H.transport s t (β.app s v w)

theorem eventually_isRegular (s : S.space) : ∀ᶠ t in 𝓝 s, β.IsRegular s t := by
  filter_upwards [F.eventually_isRegular s, G.eventually_isRegular s, H.eventually_isRegular s,
    β.isFlat_app s] with t h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

variable {β}

theorem mul_extend (h : ∀ t ∈ U, β.IsRegular s t) (v : F.fibre s) (w : G.fibre s) :
    β.onSections.app U (extend (fun t ht => (h t ht).left) v)
        (extend (fun t ht => (h t ht).right) w) =
      extend (fun t ht => (h t ht).target) (β.app s v w) :=
  (β.mul_toSection (isFlat_transport (fun t ht => (h t ht).left) v)
    (isFlat_transport (fun t ht => (h t ht).right) w)).trans
    (Subtype.ext (funext fun t => congrArg (1 ⊗ₜ ·) ((h t.1 t.2).app v w)))

/-- The universal property of a locally constant product is that of its values at the points. -/
theorem existsUnique_operator (hβ : ∀ s, Submodule.span ℝ
      (range fun p : F.fibre s × G.fibre s => β.app s p.1 p.2) = ⊤) {W : ModuleSheaf S}
    (b : Bilinear F.sheaf G.sheaf W) (hb : ∀ s, ∃ (N : Opens S.space)
      (h : ∀ t ∈ N, β.IsRegular s t) (L : H.fibre s →ₗ[ℝ] W.sections N), s ∈ N ∧
        ∀ v w, L (β.app s v w) = b.app N (extend (fun t ht => (h t ht).left) v)
          (extend (fun t ht => (h t ht).right) w)) :
    ∃! L : Operator H.sheaf W, ∀ U x y, L.app U (β.onSections.app U x y) = b.app U x y := by
  let R := fun U => Submodule.span ℝ (range fun p : F.sheaf.sections U × G.sheaf.sections U =>
    (β.onSections.app U p.1 p.2, b.app U p.1 p.2))
  have hR : ∀ U (l : H.sheaf.sections U →ₗ[ℝ] W.sections U),
      (∀ x y, l (β.onSections.app U x y) = b.app U x y) → ∀ z z', (z, z') ∈ R U → l z = z' :=
    fun U l hl z z' hz => ((LinearMap.mem_graph_iff _ _).1 (Submodule.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      exact (LinearMap.mem_graph_iff _ _).2 (hl p.1 p.2).symm) hz)).symm
  have key := existsUnique_operator_of_frames (V := H.sheaf) (W := W) (fun U z z' => (z, z') ∈ R U)
    (fun {U U'} h z z' hz =>
      (Submodule.map_span_le ((H.sheaf.restrict h).prodMap (W.restrict h)) _ (R U)).2 (by
        rintro _ ⟨p, rfl⟩
        exact Submodule.subset_span ⟨(F.sheaf.restrict h p.1, G.sheaf.restrict h p.2),
          Prod.ext (β.onSections.natural h _ _) (b.natural h _ _)⟩) (Submodule.mem_map_of_mem hz))
    (fun {U} z z' hz =>
      (Submodule.map_span_le ((H.sheaf.parity U).prodMap (W.parity U)) _ (R U)).2 (by
        rintro _ ⟨p, rfl⟩
        exact Submodule.subset_span ⟨(F.sheaf.parity U p.1, G.sheaf.parity U p.2), Prod.ext
          (β.onSections.app_parity U _ _).symm (b.app_parity U _ _).symm⟩)
            (Submodule.mem_map_of_mem hz))
    fun s => ?_
  · obtain ⟨L, hL, hu⟩ := key
    exact ⟨L, fun U x y => hL _ _ _ (Submodule.subset_span ⟨(x, y), rfl⟩),
      fun L' hL' => hu L' fun U => hR U _ (hL' U)⟩
  obtain ⟨N, h, L, hs, hL⟩ := hb s
  let hF : ∀ t ∈ N, F.IsRegular s t := fun t ht => (h t ht).left
  let hG : ∀ t ∈ N, G.IsRegular s t := fun t ht => (h t ht).right
  let hH : ∀ t ∈ N, H.IsRegular s t := fun t ht => (h t ht).target
  let e := Module.finBasis ℝ (H.fibre s)
  have he := isBasis_extend hH e
  refine ⟨N, _, inferInstance, fun i => extend hH (e i), fun i => L (e i), hs, he, fun i => ?_,
    fun U hU a y hy => ?_⟩
  · refine (Submodule.map_span_le ((extend hH).prod L) _ (R N)).2 ?_
      (Submodule.mem_map_of_mem (hβ s ▸ Submodule.mem_top))
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(extend hF p.1, extend hG p.2),
      Prod.ext (mul_extend h p.1 p.2) (hL p.1 p.2).symm⟩
  · let l := he.lift (fun i => L (e i)) hU
    have hl : ∀ u, l (H.sheaf.restrict hU (extend hH u)) = W.restrict hU (L u) :=
      LinearMap.congr_fun (f := l.restrictScalars ℝ ∘ₗ H.sheaf.restrict hU ∘ₗ extend hH)
        (g := W.restrict hU ∘ₗ L) (e.ext fun i => he.lift_apply (fun i => L (e i)) hU i)
    have key : ∀ v w, l (β.onSections.app U (F.sheaf.restrict hU (extend hF v))
        (G.sheaf.restrict hU (extend hG w))) =
          b.app U (F.sheaf.restrict hU (extend hF v)) (G.sheaf.restrict hU (extend hG w)) := by
      intro v w
      rw [β.onSections.natural, b.natural, ← hL, ← hl]
      exact congrArg (fun z => l (H.sheaf.restrict hU z)) (mul_extend h v w)
    refine (hR U (l.restrictScalars ℝ) (fun x y => ?_) _ _ hy).symm.trans (he.lift_sum _ hU a)
    obtain ⟨c, rfl⟩ := (isBasis_extend hF (Module.finBasis ℝ _)).exists_eq_sum hU x
    obtain ⟨d, rfl⟩ := (isBasis_extend hG (Module.finBasis ℝ _)).exists_eq_sum hU y
    simp only [map_sum, LinearMap.sum_apply, Bilinear.app_smul_left, Bilinear.app_smul_right,
      LinearMap.restrictScalars_apply, map_smul, map_add, F.sheaf.parity_smul,
      ← F.sheaf.restrict_parity, parity_extend, key]

/-- A locally constant product is a tensor product if it is one in the fibres. -/
theorem isTensor_onSections (hβ : ∀ s, Function.Bijective (TensorProduct.lift (β.app s))) :
    β.onSections.IsTensor := fun W b => by
  refine existsUnique_operator (fun s => eq_top_iff.2 fun z _ => ?_) b fun s => ?_
  · obtain ⟨t, rfl⟩ := (hβ s).2 z
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero (TensorProduct.lift (β.app s))).symm ▸ Submodule.zero_mem _
    | add t t' ht ht' =>
      exact (map_add (TensorProduct.lift (β.app s)) t t').symm ▸
        Submodule.add_mem _ (ht trivial) (ht' trivial)
    | tmul v w => exact Submodule.subset_span ⟨(v, w), rfl⟩
  · obtain ⟨N, hs, h⟩ := exists_opens (β.eventually_isRegular s)
    let l := (b.app N).compl₁₂ (extend fun t ht => (h t ht).left)
      (extend fun t ht => (h t ht).right)
    refine ⟨N, h, TensorProduct.lift l ∘ₗ (LinearEquiv.ofBijective _ (hβ s)).symm.toLinearMap, hs,
      fun v w => (congrArg (TensorProduct.lift l) ((LinearEquiv.symm_apply_eq _).2
        (TensorProduct.lift.tmul v w).symm)).trans (TensorProduct.lift.tmul v w)⟩

/-- A locally constant product is a tensor product over an algebra if it is one in the fibres. -/
theorem isTensorOver_onSections {A : LocalSystem S.space} {r : Product F A F} {l : Product A G G}
    (h : ∀ s v a w, β.app s (r.app s v a) w = β.app s v (l.app s a w))
    (h' : ∀ s (W : Type u) [AddCommGroup W] [Module ℝ W]
      (b : F.fibre s →ₗ[ℝ] G.fibre s →ₗ[ℝ] W),
        (∀ v a w, b (r.app s v a) w = b v (l.app s a w)) →
          ∃! L : H.fibre s →ₗ[ℝ] W, ∀ v w, L (β.app s v w) = b v w) :
    β.onSections.IsTensorOver r.onSections l.onSections := by
  refine ⟨fun U x a y => mul_assoc h x a y, fun W b hb => existsUnique_operator (fun s => ?_) b
    fun s => ?_⟩
  · have h₀ := (h' s (H.fibre s ⧸ Submodule.span ℝ (range fun p : F.fibre s × G.fibre s =>
      β.app s p.1 p.2)) 0 fun _ _ _ => rfl).unique (y₁ := Submodule.mkQ _) (y₂ := 0)
        (fun v w => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(v, w), rfl⟩))
        fun _ _ => rfl
    exact (Submodule.ker_mkQ _).symm.trans (LinearMap.ker_eq_top.2 h₀)
  · obtain ⟨N, hs, hN⟩ := exists_opens ((β.eventually_isRegular s).and
      ((r.eventually_isRegular s).and (l.eventually_isRegular s)))
    have hβ : ∀ t ∈ N, β.IsRegular s t := fun t ht => (hN t ht).1
    have hr : ∀ t ∈ N, r.IsRegular s t := fun t ht => (hN t ht).2.1
    have hl : ∀ t ∈ N, l.IsRegular s t := fun t ht => (hN t ht).2.2
    obtain ⟨L, hL, -⟩ := h' s (W.sections N) ((b.app N).compl₁₂ (extend fun t ht => (hβ t ht).left)
      (extend fun t ht => (hβ t ht).right)) fun v a w =>
        ((congrArg (b.app N · _) (mul_extend hr v a).symm).trans (hb N _ _ _)).trans
          (congrArg (b.app N _) (mul_extend hl a w))
    exact ⟨N, hβ, L, hs, hL⟩

end Product

end Supermanifold.LocalSystem

end
