/-
Generators of a Deligne tensor product coming from generators of its two factors.
-/
import Canon.Lemmas.TensorCat.Dual.RexDense

/-!
# Dense functors into a Deligne tensor product

If `U₁ : X₁ ⥤ M` and `U₂ : X₂ ⥤ N` are dense for right exact functors and `T` exhibits `P`
as a Deligne tensor product of the finite linear abelian categories `M` and `N`, then the
functor `(x₁, x₂) ↦ U₁ x₁ ⊠ U₂ x₂` from `X₁ × X₂` to `P` is dense for right exact functors
(`IsDeligneTensorProduct.isRexDense_prod_comp`). In particular the objects
`(m₁ ⊠ m₂) ⊠ n` generate an iterated Deligne tensor product
(`IsDeligneTensorProduct.isRexDense_left`, `IsDeligneTensorProduct.isRexDense_right`), so
that natural transformations and equations between them can be obtained and checked on
these objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v v₁ u₁ v₂ u₂

variable {k : Type w} [Field k]
variable {X₁ : Type u₁} [Category.{v₁} X₁] {X₂ : Type u₂} [Category.{v₂} X₂]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- If `U₁` and `U₂` are dense for right exact functors, then so is the functor
`(x₁, x₂) ↦ U₁ x₁ ⊠ U₂ x₂` into a Deligne tensor product of their targets. -/
theorem IsDeligneTensorProduct.isRexDense_prod_comp {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {U₁ : X₁ ⥤ M} {U₂ : X₂ ⥤ N} (hU₁ : IsRexDense k U₁)
    (hU₂ : IsRexDense k U₂) : IsRexDense k (U₁.prod U₂ ⋙ Functor.uncurry.obj T) := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨m, n, π, hπ⟩ := hT.exists_epi p
    obtain ⟨x₁, π₁, hπ₁⟩ := hU₁.1 m
    obtain ⟨x₂, π₂, hπ₂⟩ := hU₂.1 n
    have h₁ := (hT.isRightExactBilinear.2 (U₂.obj x₂)).preservesEpimorphisms
    have h₂ := (hT.isRightExactBilinear.1 m).preservesEpimorphisms
    have e₁ : Epi ((T.map π₁).app (U₂.obj x₂)) :=
      (inferInstance : Epi ((T.flip.obj (U₂.obj x₂)).map π₁))
    have e₂ : Epi ((T.obj m).map π₂) := inferInstance
    exact ⟨(x₁, x₂), (T.map π₁).app (U₂.obj x₂) ≫ (T.obj m).map π₂ ≫ π,
      epi_comp' e₁ (epi_comp' e₂ hπ)⟩
  · have hTF : IsRightExactBilinear k (T ⋙ (Functor.whiskeringRight N P L).obj F) :=
      ⟨fun m => (hT.isRightExactBilinear.1 m).comp hF,
        fun n => (hT.isRightExactBilinear.2 n).comp hF⟩
    have hTG : IsRightExactBilinear k (T ⋙ (Functor.whiskeringRight N P L).obj G) :=
      ⟨fun m => (hT.isRightExactBilinear.1 m).comp hG,
        fun n => (hT.isRightExactBilinear.2 n).comp hG⟩
    obtain ⟨γ', hγ'⟩ := hU₁.exists_natTrans₂ hU₂ ⟨inferInstance, rfl⟩ hTF hTG
      (fun x₁ x₂ => τ.app (x₁, x₂))
      (fun {x₁ y₁} f x₂ => by
        have := τ.naturality (Prod.mkHom f (𝟙 x₂))
        simpa using this)
      (fun x₁ {x₂ y₂} g => by
        have := τ.naturality (Prod.mkHom (𝟙 x₁) g)
        simpa using this)
    obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app ⟨inferInstance, rfl⟩ hF hG
      (fun m n => (γ'.app m).app n) (fun {m m' n n'} f g => by
        have h₁ := congrArg (fun t => t.app n) (γ'.naturality f)
        have h₂ := (γ'.app m').naturality g
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
          Functor.whiskeringRight_obj_map, NatTrans.comp_app, Functor.whiskerRight_app] at h₁ h₂
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁])
    exact ⟨γ, fun x => by rw [← hγ']; exact hγ _ _⟩

/-- The objects `U₁ x₁ ⊠ n` generate a Deligne tensor product, for a dense functor `U₁`. -/
theorem IsDeligneTensorProduct.isRexDense_left {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {U₁ : X₁ ⥤ M} (hU₁ : IsRexDense k U₁) :
    IsRexDense k (U₁.prod (𝟭 N) ⋙ Functor.uncurry.obj T) :=
  hT.isRexDense_prod_comp hU₁ (isRexDense_id k)

/-- The objects `m ⊠ U₂ x₂` generate a Deligne tensor product, for a dense functor `U₂`. -/
theorem IsDeligneTensorProduct.isRexDense_right {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {U₂ : X₂ ⥤ N} (hU₂ : IsRexDense k U₂) :
    IsRexDense k ((𝟭 M).prod U₂ ⋙ Functor.uncurry.obj T) :=
  hT.isRexDense_prod_comp (isRexDense_id k) hU₂

end TensorCat
