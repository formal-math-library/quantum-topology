import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfBalanced
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.ModuleCat
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# Morphisms between pure tensors with a compact factor

In a Deligne–Kelly product `F : M ⥤ N ⥤ P` with `N` the ind-completion of a finite semisimple
category, tensoring with a compact object `n` has a left inverse up to copowers: the functor
sending a pure tensor of `m'` and `n'` to the copower of `m'` by the morphisms `n ⟶ n'`. So each
morphism between pure tensors whose source has a compact right factor is a sum of pure tensors of
morphisms, and such a pure tensor of nonzero objects is nonzero.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.3.
-/

open CategoryTheory Limits MonoidalCategory Opposite

namespace Canon

universe v u u₁

variable {k : Type v} [Field k]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{v} M]
  [HasCoproducts.{v} M]
  {N : Type u₁} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [HasCoproducts.{v} N]

/-- The morphisms out of a compact object form a cocontinuous linear functor to vector spaces. -/
theorem IsIndFiniteSemisimple.isCocontinuousLinear_linearCoyoneda (n : N)
    [IsFinitelyPresentable.{v} n] :
    IsCocontinuousLinear k ((linearCoyoneda k N).obj (op n)) := by
  let _ := Copower.leftAction k N
  let adj := Copower.adjunction (k := k) n
  have hF := Copower.isCocontinuousLinear_mapLeft (k := k) n
  have := hF.additive
  have := hF.linear
  have := hF.preservesColimits
  have hc : IsCompactPreserving (MonoidalLeftAction.actionRight (ModuleCat.{v} k) n) :=
    fun V _ ↦ isFinitelyPresentable_actionObj (k := k) Copower.isCocontinuousLinear_mapRight V n
  exact ⟨adj.right_adjoint_additive,
    ⟨fun f r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Linear.comp_smul _ _ _ x r f)⟩,
    IsIndFiniteSemisimple.preservesColimits_rightAdjoint k
      (MonoidalLeftAction.actionRight (ModuleCat.{v} k) n) hc adj⟩

namespace IsDeligneKellyProduct

attribute [local instance] Copower.leftAction Copower.rightAction

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {F : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k F) (n : N) [IsFinitelyPresentable.{v} n]

/-- The copowers of `m'` by the morphisms `n ⟶ n'`. -/
noncomputable def homCopower : M ⥤ N ⥤ M where
  obj m := (linearCoyoneda k N).obj (op n) ⋙ MonoidalLeftAction.actionRight (ModuleCat.{v} k) m
  map f := Functor.whiskerLeft ((linearCoyoneda k N).obj (op n))
    { app := fun V ↦ Copower.mapRight V f
      naturality := fun V W g ↦ by
        change Copower.mapLeft g _ ≫ Copower.mapRight W f =
          Copower.mapRight V f ≫ Copower.mapLeft g _
        ext x
        simp }
  map_id m := by
    ext n'
    refine Copower.hom_ext fun x ↦ ?_
    change Copower.ι _ m x ≫ Copower.mapRight _ (𝟙 m) = Copower.ι _ m x ≫ 𝟙 _
    simp
  map_comp {m m' m''} f g := by
    ext n'
    refine Copower.hom_ext fun x ↦ ?_
    change Copower.ι _ m x ≫ Copower.mapRight _ (f ≫ g) =
      Copower.ι _ m x ≫ Copower.mapRight _ f ≫ Copower.mapRight _ g
    simp

omit [IsLocallyPresentable.{v} M] in
/-- The copowers by the morphisms out of a compact object are cocontinuous in each variable. -/
theorem isCocontinuousBilinear_homCopower :
    IsCocontinuousBilinear k (homCopower (k := k) (M := M) n) where
  cocontinuousLinear_left m :=
    (IsIndFiniteSemisimple.isCocontinuousLinear_linearCoyoneda n).comp
      (Copower.isCocontinuousLinear_mapLeft m)
  cocontinuousLinear_right n' :=
    Copower.isCocontinuousLinear_mapRight
      (((linearCoyoneda k N).obj (op n)).obj n')

variable {n}

section Evaluation

variable (hF : IsCocontinuousBilinear k F) {V W : ModuleCat.{v} k} {m m' : M} {b b' : N}

omit h [IsFinitelyPresentable.{v} n] [IsIndFiniteSemisimple k N] [IsLocallyPresentable.{v} M] in
/-- The morphism out of the pure tensor of a copower given by a linear map into morphisms of the
right factors. -/
noncomputable def evaluate (m : M) (φ : V →ₗ[k] (n ⟶ b)) :
    (F.obj (Copower.obj V m)).obj n ⟶ (F.obj m).obj b :=
  have := (hF.cocontinuousLinear_left m).additive
  have := (hF.cocontinuousLinear_left m).linear
  Copower.mapDesc (hF.cocontinuousLinear_right n) ((F.obj m).mapLinearMap k ∘ₗ φ)

omit [IsFinitelyPresentable.{v} n] [IsIndFiniteSemisimple k N] [IsLocallyPresentable.{v} M]
  [HasCoproducts.{v} N] in
/-- The evaluation at a vector is the pure tensor of its value. -/
theorem map_ι_evaluate (φ : V →ₗ[k] (n ⟶ b)) (x : V) :
    (F.map (Copower.ι V m x)).app n ≫ evaluate hF m φ = (F.obj m).map (φ x) :=
  Copower.map_ι_mapDesc (hF.cocontinuousLinear_right n) _ x

omit [IsFinitelyPresentable.{v} n] [IsIndFiniteSemisimple k N] [IsLocallyPresentable.{v} M]
  [HasCoproducts.{v} N] in
/-- The evaluation is natural in the right factor. -/
theorem evaluate_naturality_right (g : b ⟶ b') (f : V ⟶ W) (φ : W →ₗ[k] (n ⟶ b'))
    (ψ : V →ₗ[k] (n ⟶ b)) (hfg : ∀ x, φ (f.hom x) = ψ x ≫ g) :
    (F.map (Copower.mapLeft f m)).app n ≫ evaluate hF m φ =
      evaluate hF m ψ ≫ (F.obj m).map g := by
  refine Copower.map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ ?_
  change (F.map (Copower.ι V m x)).app n ≫ (F.map (Copower.mapLeft f m)).app n ≫ _ =
    (F.map (Copower.ι V m x)).app n ≫ _ ≫ _
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, Copower.ι_mapLeft, map_ι_evaluate,
    reassoc_of% map_ι_evaluate hF ψ x, hfg, Functor.map_comp]

omit [IsFinitelyPresentable.{v} n] [IsIndFiniteSemisimple k N] [IsLocallyPresentable.{v} M]
  [HasCoproducts.{v} N] in
/-- The evaluation is natural in the left factor. -/
theorem evaluate_naturality_left (g : m ⟶ m') (φ : V →ₗ[k] (n ⟶ b)) :
    (F.map (Copower.mapRight V g)).app n ≫ evaluate hF m' φ =
      evaluate hF m φ ≫ (F.map g).app b := by
  refine Copower.map_hom_ext (hF.cocontinuousLinear_right n) fun x ↦ ?_
  change (F.map (Copower.ι V m x)).app n ≫ (F.map (Copower.mapRight V g)).app n ≫ _ =
    (F.map (Copower.ι V m x)).app n ≫ _ ≫ _
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, Copower.ι_mapRight, F.map_comp,
    NatTrans.comp_app_assoc, map_ι_evaluate, reassoc_of% map_ι_evaluate hF φ x,
    (F.map g).naturality]

end Evaluation

include h in
/-- Each morphism from a pure tensor with a compact right factor to a pure tensor comes from a
morphism into the copower by the morphisms between the right factors. -/
theorem exists_eq_evaluate {m m' : M} {n' : N}
    (f : (F.obj m).obj n ⟶ (F.obj m').obj n') :
    ∃ g : m ⟶ Copower.obj (ModuleCat.of k (n ⟶ n')) m',
      f = (F.map g).app n ≫ evaluate h.isCocontinuousBilinear m' LinearMap.id := by
  have := h.isLocallyPresentable
  have hF := h.isCocontinuousBilinear
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor _ (isCocontinuousBilinear_homCopower (k := k) n)
  let ψ : homCopower (k := k) n ⋙ (Functor.whiskeringRight N M P).obj (F.flip.obj n) ⟶ F :=
    { app := fun a ↦
        { app := fun b ↦ evaluate hF a (V := ModuleCat.of k (n ⟶ b)) LinearMap.id
          naturality := fun b b' g ↦
            evaluate_naturality_right hF g (((linearCoyoneda k N).obj (op n)).map g) _ _
              fun _ ↦ rfl }
      naturality := fun a a' g ↦ by
        ext b
        exact evaluate_naturality_left hF g _ }
  obtain ⟨ε, hε⟩ := h.exists_natTrans (G := G ⋙ F.flip.obj n) (G' := 𝟭 P)
    (hG.comp (hF.cocontinuousLinear_right n)) ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.whiskerRight e.hom ((Functor.whiskeringRight N M P).obj (F.flip.obj n)) ≫ ψ)
  let e' (a : M) (b : N) :
      G.obj ((F.obj a).obj b) ⟶ Copower.obj (ModuleCat.of k (n ⟶ b)) a :=
    (e.hom.app a).app b
  have hε' : ∀ a b, ε.app ((F.obj a).obj b) = (F.map (e' a b)).app n ≫
      evaluate hF a (V := ModuleCat.of k (n ⟶ b)) LinearMap.id := hε
  let ι₀ : m ⟶ G.obj ((F.obj m).obj n) :=
    Copower.ι (ModuleCat.of k (n ⟶ n)) m (𝟙 n) ≫ (e.inv.app m).app n
  have hι : ι₀ ≫ e' m n = Copower.ι (ModuleCat.of k (n ⟶ n)) m (𝟙 n) :=
    (Category.assoc _ _ _).trans ((congrArg _ (congr_app (congr_app e.inv_hom_id m) n)).trans
      (Category.comp_id _))
  have h₀ : (F.map ι₀).app n ≫ ε.app ((F.obj m).obj n) = 𝟙 _ := by
    rw [hε', ← NatTrans.comp_app_assoc, ← F.map_comp, hι, map_ι_evaluate]
    exact (F.obj m).map_id n
  refine ⟨ι₀ ≫ G.map f ≫ e' m' n', ?_⟩
  have hf : (F.map (G.map f)).app n ≫ ε.app ((F.obj m').obj n') = ε.app _ ≫ f := ε.naturality f
  rw [hε'] at hf
  rw [F.map_comp, F.map_comp, NatTrans.comp_app, NatTrans.comp_app, Category.assoc,
    Category.assoc, hf, reassoc_of% h₀]

include h in
/-- Each morphism from a pure tensor with compact right factor to a pure tensor with compact right
factor is a sum of pure tensors of morphisms. -/
theorem exists_eq_sum {m m' : M} {n' : N} [IsFinitelyPresentable.{v} n']
    (f : (F.obj m).obj n ⟶ (F.obj m').obj n') :
    ∃ (r : ℕ) (a : Fin r → (m ⟶ m')) (b : Fin r → (n ⟶ n')),
      f = ∑ i, (F.map (a i)).app n ≫ (F.obj m').map (b i) := by
  have hF := h.isCocontinuousBilinear
  obtain ⟨g, hg⟩ := h.exists_eq_evaluate f
  have := IsIndFiniteSemisimple.finite_hom k n n'
  let V := ModuleCat.of k (n ⟶ n')
  let b := Module.finBasis k (n ⟶ n')
  let π (i) : Copower.obj V m' ⟶ m' :=
    Copower.desc (V := V) ((b.coord i).smulRight (𝟙 m'))
  have htot : ∑ i, π i ≫ Copower.ι V m' (b i) = 𝟙 _ := Copower.hom_ext fun x ↦ by
    simp only [Preadditive.comp_sum, π, Copower.ι_desc_assoc, LinearMap.smulRight_apply,
      Linear.smul_comp, Category.id_comp, Category.comp_id]
    rw [← Finset.sum_congr rfl fun i _ ↦ map_smul (Copower.ι V m') (b.coord i x) (b i), ← map_sum]
    exact congrArg _ (b.sum_repr x)
  refine ⟨_, fun i ↦ g ≫ π i, b, hg.trans ?_⟩
  have := (hF.cocontinuousLinear_right n).additive
  have hsum : g = ∑ i, (g ≫ π i) ≫ Copower.ι V m' (b i) := by
    simp only [Category.assoc, ← Preadditive.comp_sum, htot]
    exact (Category.comp_id g).symm
  have : (F.map g).app n = ∑ i, (F.map ((g ≫ π i) ≫ Copower.ι V m' (b i))).app n :=
    (congrArg (F.flip.obj n).map hsum).trans ((F.flip.obj n).map_sum _ _)
  rw [this, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [F.map_comp, NatTrans.comp_app, Category.assoc, map_ι_evaluate]
  rfl

include h in
/-- A pure tensor of a nonzero object and a nonzero compact object is nonzero. -/
theorem not_isZero_obj {m : M} (hm : ¬ IsZero m) (hn : ¬ IsZero n) :
    ¬ IsZero ((F.obj m).obj n) := fun hz ↦ by
  obtain ⟨G, hG, ⟨e⟩⟩ := h.exists_functor _ (isCocontinuousBilinear_homCopower (k := k) n)
  have := hG.additive
  have hi : Copower.ι (ModuleCat.of k (n ⟶ n)) m (𝟙 n) = 0 :=
    IsZero.eq_of_tgt ((G.map_isZero hz).of_iso ((e.app m).app n).symm) _ _
  have hid : (𝟙 n : n ⟶ n) ≠ 0 := fun h0 ↦ hn ((IsZero.iff_id_eq_zero n).2 h0)
  obtain ⟨φ, hφ⟩ := not_forall.1 fun h0 ↦ hid ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
  refine hm ((IsZero.iff_id_eq_zero m).2 ?_)
  have h1 := congrArg (· ≫ Copower.desc (V := ModuleCat.of k (n ⟶ n)) (φ.smulRight (𝟙 m))) hi
  have h2 : φ (𝟙 n) • 𝟙 m = 0 :=
    (Copower.ι_desc (V := ModuleCat.of k (n ⟶ n)) (φ.smulRight (𝟙 m)) (𝟙 n)).symm.trans
      (h1.trans zero_comp)
  exact (smul_eq_zero.1 h2).resolve_left hφ

end IsDeligneKellyProduct

end Canon
