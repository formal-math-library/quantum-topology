import Canon.Lemmas.StatementNotions.VectorProduct.Extension

/-!
# Balanced functors that factor through the modules over an algebra

Let `B` be a balanced functor of a vector space and an object of `N` with values in the modules over
an algebra `H` that satisfies `StatementNotions.VectorProduct.IsGenerating`. Every balanced functor
that is cocontinuous in both variables is, on the objects `(k, n)`, the composite of `B` and a
cocontinuous functor on the modules.

* `StatementNotions.VectorProduct.IsGenerating.exists_factorisation`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open ComplementaryLemmas.ModuleFunctors

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k] {H : Type u} [Ring H] [Algebra k H]
  {L : Type (u + 1)} [Category.{u} L]

/-- Maps out of the value of a cocontinuous functor at a module agree as soon as they agree after
the images of all elements. -/
theorem hom_ext_of_element {G : ModuleCat.{u} H ⥤ L} [PreservesColimitsOfSize.{u, u} G]
    {M : ModuleCat.{u} H} {Z : L} {f g : G.obj M ⟶ Z}
    (h : ∀ v : ModuleCat.of H H ⟶ M, G.map v ≫ f = G.map v ≫ g) : f = g := by
  let π : (∐ fun _ : M => ModuleCat.of H H) ⟶ M := Sigma.desc fun v => element v
  have hπ : Epi π := (ModuleCat.epi_iff_surjective π).2 fun v =>
    ⟨(Sigma.ι (fun _ : M => ModuleCat.of H H) v).hom (1 : H),
      (congrArg (fun t => t.hom (1 : H)) (Sigma.ι_desc (f := fun _ : M => ModuleCat.of H H)
        (fun v => element v) v)).trans (by simp [element])⟩
  rw [← cancel_epi (G.map π)]
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit G _ _
    (coproductIsCoproduct fun _ : M => ModuleCat.of H H)) _ _ fun v => ?_
  change G.map (Sigma.ι _ v) ≫ G.map π ≫ f = G.map (Sigma.ι _ v) ≫ G.map π ≫ g
  rw [← G.map_comp_assoc, ← G.map_comp_assoc, Sigma.ι_desc, h]

/-- A finitely generated projective module has a dual basis. -/
theorem exists_dualBasis (M : ModuleCat.{u} H) [Module.Finite H M] [Module.Projective H M] :
    ∃ (n : ℕ) (a : Fin n → (M ⟶ ModuleCat.of H H)) (b : Fin n → (ModuleCat.of H H ⟶ M)),
      ∑ j, a j ≫ b j = 𝟙 M := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective H M
  refine ⟨n, fun j => ModuleCat.ofHom (LinearMap.proj j ∘ₗ g),
    fun j => ModuleCat.ofHom (f ∘ₗ LinearMap.single H (fun _ => H) j), ?_⟩
  ext v
  have h := LinearMap.congr_fun hfg v
  rw [LinearMap.comp_apply, ← Finset.univ_sum_single (g v), map_sum] at h
  simpa using h

variable [Preadditive L] [Linear k L] [HasColimitsOfSize.{u, u} L]

/-- A linear family of maps out of an object with an action of `H` is a map out of the tensor
product. -/
theorem exists_hom_of_linear {X : L} (ρ : H →ₐ[k] (End X)ᵐᵒᵖ) {M : ModuleCat.{u} H} {Y : L}
    (φ : (ModuleCat.of H H ⟶ M) → (X ⟶ Y)) (hφ : ∀ v w, φ (v + w) = φ v + φ w)
    (hφ' : ∀ (c : H) (v : ModuleCat.of H H ⟶ M),
      φ (element (M := ModuleCat.of H H) c ≫ v) = (ρ c).unop ≫ φ v) :
    ∃ f : (tensorFunctor ρ).obj M ⟶ Y, ∀ v : ModuleCat.of H H ⟶ M,
      (tensorFunctor ρ).map v ≫ f = (tensorRingIso ρ).hom ≫ φ v := by
  let φ' : M →ₗ[H] (homFunctor ρ).obj Y :=
    { toFun := fun v => homElement ρ (φ (element v))
      map_add' := fun v w => by
        rw [element_add, hφ]
        rfl
      map_smul' := fun c v => by
        rw [element_smul, hφ']
        rfl }
  refine ⟨((tensorAdjunction ρ).homEquiv M Y).symm
    (ConcreteCategory.ofHom (C := ModuleCat.{u} H) φ'), fun v => ?_⟩
  apply ((tensorAdjunction ρ).homEquiv _ _).injective
  rw [homEquiv_tensorRingIso, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    eq_element v, element_comp]
  rfl

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [MonoidalRightAction A (ModuleCat.{u} k)]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {B : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N (ModuleCat.{u} H)}
  {P : ObjectProperty N}

/-- **Factorisation**: on the objects `(k, n)` a cocontinuous balanced functor is the composite of
`B` and a cocontinuous functor on the modules, compatibly with the insertions. -/
theorem IsGenerating.exists_factorisation (h : IsGenerating B P)
    (hB : IsCocontinuousBilinear k B.functor)
    (F : TensorCat.BalancedFunctor k A (ModuleCat.{u} k) N L)
    (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : ModuleCat.{u} H ⥤ L) (α : atField B ⋙ G ≅ atField F), IsCocontinuousLinear k G ∧
      ∀ {a : A} (x : ModuleCat.of k k ⟶ ModuleCat.of k k ⊙ᵣ a) (n : N),
        G.map (insertion B x n) ≫ α.hom.app (a ⊙ₗ n) = α.hom.app n ≫ insertion F x n := by
  obtain ⟨E⟩ := h.nonempty_extension F
  let G := tensorFunctor E.ρ
  have hG : IsCocontinuousLinear k G := isCocontinuousLinear_tensorFunctor E.ρ
  have := hG.1
  have := hG.2.2
  choose f hf using fun n => exists_hom_of_linear E.ρ (M := (atField B).obj n) E.out E.out_add
    fun c v => E.out_element_comp c v
  let α : atField B ⋙ G ⟶ atField F :=
    { app := f
      naturality := fun n n' g => hom_ext_of_element (G := G) fun v => by
        rw [Functor.comp_map, ← G.map_comp_assoc, hf, E.out_comp_map, reassoc_of% (hf n)] }
  have hα {m : N} (hm : P m) : IsIso (α.app m) := by
    have := h.finite hm
    have := h.projective hm
    obtain ⟨d, a, b, hab⟩ := exists_dualBasis ((atField B).obj m)
    refine ⟨∑ j, E.into hm (a j) ≫ (tensorRingIso E.ρ).inv ≫ G.map (b j),
      hom_ext_of_element (G := G) fun v => ?_, ?_⟩
    · have e (j : Fin d) : G.map v ≫ f m ≫ E.into hm (a j) ≫ (tensorRingIso E.ρ).inv ≫
          G.map (b j) = G.map (v ≫ a j ≫ b j) := by
        rw [reassoc_of% (hf m), reassoc_of% (E.out_into hm),
          ← reassoc_of% (tensorFunctor_map_element E.ρ), Iso.hom_inv_id_assoc, ← eq_element,
          ← G.map_comp, Category.assoc]
      change G.map v ≫ f m ≫ _ = G.map v ≫ 𝟙 (G.obj _)
      rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_congr rfl fun j _ => e j,
        ← G.map_sum, ← Preadditive.comp_sum, hab, Category.comp_id, Category.comp_id]
    · have e (j : Fin d) : (E.into hm (a j) ≫ (tensorRingIso E.ρ).inv ≫ G.map (b j)) ≫ f m =
          (h.hasInnerHom hm m).lift F (a j ≫ b j) := by
        rw [Category.assoc, Category.assoc, hf, Iso.inv_hom_id_assoc, E.into_out]
      change _ ≫ f m = _
      rw [Preadditive.sum_comp, Finset.sum_congr rfl fun j _ => e j, ← map_sum, hab,
        HasInnerHom.lift_id]
  have hα' (n : N) : IsIso (α.app n) := by
    have := (hB.1 (ModuleCat.of k k)).2.2
    have := (hF.1 (ModuleCat.of k k)).2.2
    exact PrTensorLemmas.isIso_app_of_colimitsClosure α (fun m hm => hα hm)
      (by rw [h.colimitsClosure_eq_top]; trivial)
  have := NatIso.isIso_of_isIso_app α
  exact ⟨G, asIso α, hG, fun x n => hom_ext_of_element (G := G) fun v => by
    change G.map v ≫ G.map _ ≫ f _ = G.map v ≫ f n ≫ _
    rw [← G.map_comp_assoc, hf, E.out_comp_insertion, reassoc_of% (hf n)]⟩

end StatementNotions.VectorProduct
