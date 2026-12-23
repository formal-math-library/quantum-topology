/-
Categories of cocontinuous module functors are locally presentable when the module category has
enough compact projectives.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.Published5.HomTensor
import Canon.Lemmas.Published5.ModuleFunctorPointwise
import Canon.Published5.CocontinuousModuleFunctor.Bimodule

/-!
# Categories of module functors are presentable

Let `C` be a cp-rigid tensor category, let `M` be a `C`–`D`-bimodule category with enough compact
projectives and `N` a `C`–`E`-bimodule category.  For a compact projective object `d` of `M` and an
object `n` of `N` there is a free module functor `m ↦ Hom(d, m) ⊙ₗ n`.  These functors generate the
category `Fun_C(M, N)` of cocontinuous module functors, which is therefore locally presentable.

* `Published5.CocontinuousModuleFunctor.exists_free`: the free module functors.
* `Published5.CocontinuousModuleFunctor.isLocallyPresentable`: the category `Fun_C(M, N)` is locally
  presentable.
* `Published5.CocontinuousModuleFunctor.leftAction_isCocontinuousBilinear`,
  `Published5.CocontinuousModuleFunctor.rightAction_isCocontinuousBilinear`: the two outer actions
  on `Fun_C(M, N)` are linear and preserve small colimits in each variable.
* `Published5.CocontinuousModuleFunctor.eq_tensor_of_app`: a composite of two morphisms that move
  objects past a module functor, on components.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas Opposite

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E}

/-- For a compact projective object `d` of `M` and an object `n` of `N` there is a free module
functor `F`: the morphisms from `F` to a module functor `G` are the morphisms `n ⟶ G d`. -/
theorem exists_free (hC : IsCpRigid k C.carrier) {d : M.carrier} (hd : IsCompactProjective k d)
    (n : N.carrier) :
    ∃ (F : CocontinuousModuleFunctor M N) (x : n ⟶ F.functor.obj d),
      ∀ G : CocontinuousModuleFunctor M N,
        Function.Bijective fun η : F ⟶ G => x ≫ (natTrans η).app d := by
  obtain ⟨_, ι, G, hG, hgen⟩ := hC.hasEnoughCompactProjectives
  obtain ⟨R, adj, hR, _⟩ := exists_internalHom k hC.toIsPrTensor M.isLocallyPresentable
    M.leftAction_bilinear G hG hgen (fun i => hC.hasRightDual_of_isCompactProjective _ (hG i))
    (fun i => hC.hasLeftDual_of_isCompactProjective _ (hG i)) hd
  let F : CocontinuousModuleFunctor M N := @mk k _ C D E M N (homTensor R n)
    (homTensorLeftLinear adj n) (hR.comp k (N.leftAction_bilinear.2 n))
  refine ⟨F, homTensorUnit adj n, fun G => ⟨fun η θ h => natTrans_injective ?_, fun f => ?_⟩⟩
  · rw [eq_homTensorDesc adj (natTrans η) (isLeftModuleTransformation η),
      eq_homTensorDesc adj (natTrans θ) (isLeftModuleTransformation θ)]
    exact congrArg (homTensorDesc adj) h
  · have h := natTrans_homMk (F := F) (G := G) (homTensorDesc adj f)
      (isLeftModuleTransformation_homTensorDesc adj f)
    exact ⟨_, (congrArg (fun t => homTensorUnit adj n ≫ NatTrans.app t d) h).trans
      (homTensorUnit_homTensorDesc adj f)⟩

/-- A free module functor on a presentable object is presentable. -/
theorem isCardinalPresentable_of_free {κ : Cardinal.{u}} [Fact κ.IsRegular] {d : M.carrier}
    {n : N.carrier} [IsCardinalPresentable n κ] {F : CocontinuousModuleFunctor M N}
    (x : n ⟶ F.functor.obj d)
    (hx : ∀ G : CocontinuousModuleFunctor M N,
      Function.Bijective fun η : F ⟶ G => x ≫ (natTrans η).app d) :
    IsCardinalPresentable F κ := by
  have := (isCocontinuousLinear_evaluation M N d).2.2
  let e : coyoneda.obj (op F) ≅
      (forget M N ⋙ (evaluation M.carrier N.carrier).obj d) ⋙ coyoneda.obj (op n) :=
    NatIso.ofComponents (fun G => (Equiv.ofBijective _ (hx G)).toIso) fun {G H} θ => by
      ext η
      change x ≫ (natTrans (η ≫ θ)).app d = (x ≫ (natTrans η).app d) ≫ (natTrans θ).app d
      simp
  exact Functor.isCardinalAccessible_of_natIso e.symm κ

/-- Two natural transformations out of a functor that preserves small colimits agree on the objects
generated under colimits by objects on which they agree. -/
theorem app_eq_app_of_colimitsClosure {X Y : Type (u + 1)} [Category.{u} X] [Category.{u} Y]
    {F F' : X ⥤ Y} [PreservesColimitsOfSize.{u, u} F] {η θ : F ⟶ F'} {P : ObjectProperty X}
    (h : ∀ a, P a → η.app a = θ.app a) {a : X}
    (ha : P.colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) a) : η.app a = θ.app a := by
  induction ha with
  | of_mem a ha => exact h a ha
  | @of_isoClosure X Y e _ ih =>
    rw [← cancel_epi (F.map e.hom), η.naturality, θ.naturality, ih]
  | of_colimitPresentation p _ ih =>
    refine (isColimitOfPreserves F p.isColimit).hom_ext fun j => ?_
    have h := ih j =≫ F'.map (p.ι.app j)
    simpa using h

/-- The category `Fun_C(M, N)` is locally presentable if `C` is cp-rigid and `M` has enough compact
projectives. -/
theorem isLocallyPresentable (hC : IsCpRigid k C.carrier)
    (hM : HasEnoughCompactProjectives k M.carrier) :
    IsLocallyPresentable.{u} (CocontinuousModuleFunctor M N) := by
  obtain ⟨-, ι, G, hG, hgen⟩ := hM
  obtain ⟨κ, _, _⟩ := N.isLocallyPresentable.exists_cardinal
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator N.carrier κ
  have hP' := hP.isStrongGenerator
  have : HasColimitsOfSize.{u, u} (CocontinuousModuleFunctor M N) := ⟨fun J _ => ⟨fun K => by
    obtain ⟨t, ht⟩ := exists_pointwise_cocone K
    obtain ⟨ht'⟩ := nonempty_isColimit_of_pointwise t fun m => (ht m).some
    exact ⟨t, ht'⟩⟩⟩
  choose F x hx using fun p : ι × Subtype P =>
    exists_free (M := M) (N := N) hC (hG p.1) p.2.1
  refine ⟨κ, inferInstance, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ κ).2
    ⟨.ofObj F, inferInstance, ObjectProperty.isStrongGenerator_iff.2
      ⟨fun X Y f g h => ?_, fun X Y f _ h => ?_⟩, ?_⟩⟩
  · ext m
    have := X.isCocontinuousLinear.2.2
    refine app_eq_app_of_colimitsClosure ?_ (by rw [hgen]; trivial :
      (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) m)
    rintro _ ⟨i⟩
    refine hP'.isSeparating _ _ fun n hn y => ?_
    obtain ⟨η, rfl⟩ := (hx (i, ⟨n, hn⟩) X).2 y
    have h' := congrArg (fun t => (natTrans t).app (G i)) (h _ ⟨(i, ⟨n, hn⟩)⟩ η)
    simp only [natTrans_comp, NatTrans.comp_app] at h'
    simp only [Category.assoc, h']
  · have hi (i : ι) : IsIso ((natTrans f).app (G i)) := by
      have : Mono ((natTrans f).app (G i)) := (hP'.isSeparating.mono_iff _).2 fun n hn y z hyz => by
        obtain ⟨η, rfl⟩ := (hx (i, ⟨n, hn⟩) X).2 y
        obtain ⟨θ, rfl⟩ := (hx (i, ⟨n, hn⟩) X).2 z
        have : η ≫ f = θ ≫ f := (hx (i, ⟨n, hn⟩) Y).1 (by simpa using hyz)
        rw [(cancel_mono f).1 this]
      refine hP'.isIso_of_mono _ fun n hn z => ?_
      obtain ⟨θ, rfl⟩ := (hx (i, ⟨n, hn⟩) Y).2 z
      obtain ⟨η, rfl⟩ := h _ ⟨(i, ⟨n, hn⟩)⟩ θ
      exact ⟨x (i, ⟨n, hn⟩) ≫ (natTrans η).app (G i), by simp⟩
    have := X.isCocontinuousLinear.2.2
    have := Y.isCocontinuousLinear.2.2
    have (m : M.carrier) : IsIso ((natTrans f).app m) := by
      refine isIso_app_of_colimitsClosure (natTrans f) ?_ (by rw [hgen]; trivial :
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) m)
      rintro _ ⟨i⟩
      exact hi i
    have : IsIso (natTrans f) := NatIso.isIso_of_isIso_app _
    have e : f = (isoMk (asIso (natTrans f)) (isLeftModuleTransformation f)).hom :=
      natTrans_injective (natTrans_homMk _ _).symm
    rw [e]
    infer_instance
  · rintro _ ⟨p⟩
    have : IsCardinalPresentable p.2.1 κ := hP.le_isCardinalPresentable _ p.2.2
    exact isCardinalPresentable_of_free (x p) (hx p)

variable (M N) in
/-- The left action of `D` on `Fun_C(M, N)` is linear and preserves small colimits in each
variable. -/
theorem leftAction_isCocontinuousBilinear :
    IsCocontinuousBilinear k
      (MonoidalLeftAction.curriedAction D.carrier (CocontinuousModuleFunctor M N)) := by
  refine ⟨fun d => isCocontinuousLinear_of_evaluation _ fun m => ?_,
    fun F => isCocontinuousLinear_of_evaluation _ fun m => ?_⟩
  · let e : forget M N ⋙ (evaluation M.carrier N.carrier).obj (m ⊙ᵣ d) ≅
        (MonoidalLeftAction.curriedAction D.carrier (CocontinuousModuleFunctor M N)).obj d ⋙
          forget M N ⋙ (evaluation M.carrier N.carrier).obj m :=
      NatIso.ofComponents (fun F => Iso.refl _) fun {F G} η => (Category.comp_id _).trans
        ((natTrans_actionHomRight_app d m η).symm.trans (Category.id_comp _).symm)
    exact (isCocontinuousLinear_evaluation M N (m ⊙ᵣ d)).of_iso e
  · let e : (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m ⋙ F.functor ≅
        (MonoidalLeftAction.curriedAction D.carrier (CocontinuousModuleFunctor M N)).flip.obj F ⋙
          forget M N ⋙ (evaluation M.carrier N.carrier).obj m :=
      NatIso.ofComponents (fun d => Iso.refl _) fun {d d'} f => (Category.comp_id _).trans
        ((natTrans_actionHomLeft_app F m f).symm.trans (Category.id_comp _).symm)
    exact ((M.rightAction_bilinear.2 m).comp k F.isCocontinuousLinear).of_iso e

variable (M N) in
/-- The right action of `E` on `Fun_C(M, N)` is linear and preserves small colimits in each
variable. -/
theorem rightAction_isCocontinuousBilinear :
    IsCocontinuousBilinear k
      (MonoidalRightAction.curriedAction E.carrier (CocontinuousModuleFunctor M N)) := by
  refine ⟨fun e => isCocontinuousLinear_of_evaluation _ fun m => ?_,
    fun F => isCocontinuousLinear_of_evaluation _ fun m => ?_⟩
  · let i : (forget M N ⋙ (evaluation M.carrier N.carrier).obj m) ⋙
          (MonoidalRightAction.curriedAction E.carrier N.carrier).obj e ≅
        (MonoidalRightAction.curriedAction E.carrier (CocontinuousModuleFunctor M N)).obj e ⋙
          forget M N ⋙ (evaluation M.carrier N.carrier).obj m :=
      NatIso.ofComponents (fun F => Iso.refl _) fun {F G} η => (Category.comp_id _).trans
        ((natTrans_rightActionHomLeft_app e m η).symm.trans (Category.id_comp _).symm)
    exact ((isCocontinuousLinear_evaluation M N m).comp k (N.rightAction_bilinear.1 e)).of_iso i
  · let i : (MonoidalRightAction.curriedAction E.carrier N.carrier).flip.obj (F.functor.obj m) ≅
        (MonoidalRightAction.curriedAction E.carrier (CocontinuousModuleFunctor M N)).flip.obj F ⋙
          forget M N ⋙ (evaluation M.carrier N.carrier).obj m :=
      NatIso.ofComponents (fun e => Iso.refl _) fun {e e'} f => (Category.comp_id _).trans
        ((natTrans_rightActionHomRight_app F m f).symm.trans (Category.id_comp _).symm)
    exact (N.rightAction_bilinear.2 (F.functor.obj m)).of_iso i

/-- To write a morphism `s''` that moves an object past a module functor as a composite of two such
morphisms `s'` and `s`, it is enough to do so on components. -/
theorem eq_tensor_of_app {F : CocontinuousModuleFunctor M N} {d d' dd : D.carrier}
    {e e' ee : E.carrier}
    {s : d ⊙ₗ F ⟶ F ⊙ᵣ e} {s' : d' ⊙ₗ F ⟶ F ⊙ᵣ e'} {s'' : dd ⊙ₗ F ⟶ F ⊙ᵣ ee}
    {f : dd ⟶ d ⊗ d'} {g : e ⊗ e' ⟶ ee}
    (h : ∀ m, (natTrans s'').app m = F.functor.map (m ⊴ᵣ f) ≫ F.functor.map (αᵣ m d d').hom ≫
      (natTrans s').app (m ⊙ᵣ d) ≫ (natTrans s).app m ⊵ᵣ e' ≫ (αᵣ (F.functor.obj m) e e').inv ≫
        F.functor.obj m ⊴ᵣ g) :
    s'' = f ⊵ₗ F ≫ (αₗ d d' F).hom ≫ d ⊴ₗ s' ≫
      (TensorCat.BimoduleCategory.middleAssocIso d F e').inv ≫ s ⊵ᵣ e' ≫ (αᵣ F e e').inv ≫
        F ⊴ᵣ g := by
  ext m
  simp [h]

end CocontinuousModuleFunctor

end Published5
