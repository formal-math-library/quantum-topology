/-
Morphisms in a relative Deligne tensor product of finite module categories are morphisms
into actions of internal Homs.
-/
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHom
import Canon.TensorCat.RelativeDeligne.Sanity

/-!
# The morphism spaces of a relative Deligne tensor product

For a relative Deligne tensor product `T : M × N → P` of finite module categories over a finite
rigid category, `Hom (T (m, n), T (m', n'))` is `Hom (m, m' ⊙ᵣ [n, n'])`
(`TensorCat.IsRelativeDeligneProduct.bijective_homMap`).

A projective object `n` is completed to a projective separator, the product is compared with the
model at this separator, and the statement passes to the retract
(`TensorCat.IsRelativeDeligneProduct.bijective_homMap_of_projective`). Any other `n` is the cokernel
of a morphism of projective objects, and `[n, n']` is the kernel of the induced morphism of internal
Homs (`TensorCat.InternalHom.exists_isLimit_pre`). The action of a rigid category preserves this
kernel, because it is exact in the acting variable.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Kernel

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B]
  [Linear k B] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {p₁ p₀ n n' : N} (h₁ : InternalHom B p₁ n') (h₀ : InternalHom B p₀ n') (h : InternalHom B n n')
  {d : p₁ ⟶ p₀} {π : p₀ ⟶ n}

/-- If `n` is the cokernel of `p₁ ⟶ p₀`, then `[n, n']` is the kernel of `[p₀, n'] ⟶ [p₁, n']`. -/
theorem InternalHom.exists_isLimit_pre
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N)) (w : d ≫ π = 0)
    (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    ∃ w' : InternalHom.pre h₀ h π ≫ InternalHom.pre h₁ h₀ d = 0,
      Nonempty (IsLimit (KernelFork.ofι (InternalHom.pre h₀ h π) w')) := by
  have h0 (X Y : B) (p : N) : (0 : X ⟶ Y) ⊵ₗ p = 0 := by
    have := (hN.2 p).1
    exact ((MonoidalLeftAction.curriedAction B N).flip.obj p).map_zero _ _
  have w' : InternalHom.pre h₀ h π ≫ InternalHom.pre h₁ h₀ d = 0 := by
    rw [InternalHom.pre_pre]
    refine h₁.hom_ext_ev ?_
    have := (hN.1 h.obj).1
    rw [InternalHom.pre_ev, w, h0, zero_comp]
    exact (congrArg (· ≫ h.ev)
      (((MonoidalLeftAction.curriedAction B N).obj h.obj).map_zero p₁ n)).trans zero_comp
  have hex {Y : B} (f : Y ⟶ h₀.obj) (hf : f ≫ InternalHom.pre h₁ h₀ d = 0) :
      ∃! g : Y ⟶ h.obj, g ≫ InternalHom.pre h₀ h π = f := by
    have := (hN.1 Y).1
    have := (hN.1 Y).2.2
    have hF := CokernelCofork.mapIsColimit _ hπ ((MonoidalLeftAction.curriedAction B N).obj Y)
    have hepi : Epi (Y ⊴ₗ π) := Cofork.IsColimit.epi hF
    have hz : Y ⊴ₗ d ≫ f ⊵ₗ p₀ ≫ h₀.ev = 0 := by
      have := congrArg (fun t => t ⊵ₗ p₁ ≫ h₁.ev) hf
      simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, InternalHom.pre_ev, h0,
        zero_comp] at this
      rw [← this, MonoidalLeftAction.action_exchange_assoc]
    obtain ⟨l, hl⟩ : ∃ l : Y ⊙ₗ n ⟶ n', Y ⊴ₗ π ≫ l = f ⊵ₗ p₀ ≫ h₀.ev :=
      ⟨_, (CokernelCofork.IsColimit.desc' hF (f ⊵ₗ p₀ ≫ h₀.ev) hz).2⟩
    have hg (g : Y ⟶ h.obj) : (g ≫ InternalHom.pre h₀ h π) ⊵ₗ p₀ ≫ h₀.ev =
        Y ⊴ₗ π ≫ g ⊵ₗ n ≫ h.ev := by
      rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, InternalHom.pre_ev,
        MonoidalLeftAction.action_exchange_assoc]
    refine ⟨h.homEquiv Y l, h₀.hom_ext_ev ?_, fun g hg' => h.hom_ext_ev ?_⟩
    · rw [hg, InternalHom.homEquiv_actionHomLeft_comp_ev, hl]
    · rw [InternalHom.homEquiv_actionHomLeft_comp_ev, ← cancel_epi (Y ⊴ₗ π), ← hg, hg', hl]
  exact ⟨w', ⟨KernelFork.IsLimit.ofι _ _ (fun f hf => (hex f hf).choose)
    (fun f hf => (hex f hf).choose_spec.1) fun f hf g hg => (hex f hf).choose_spec.2 g hg⟩⟩

end Kernel

/-- The right action of a rigid abelian category, right exact in each variable, preserves finite
limits in the acting variable. -/
theorem preservesFiniteLimits_rightAction_flip_obj {k : Type w} [Field k] {B : Type u}
    [Category.{v} B] [MonoidalCategory B] [Abelian B] [Linear k B] [RigidCategory B] {M : Type u}
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction B M]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) (m : M) :
    PreservesFiniteLimits ((MonoidalRightAction.curriedAction B M).flip.obj m) := by
  have := (hM.2 m).1
  have := (hM.2 m).2.2
  have : ((MonoidalRightAction.curriedAction B M).flip.obj m).PreservesMonomorphisms := by
    refine ⟨fun f hf => mono_actionHomRight_of_epi f (fun z => ?_) (fun n _ _ g hg => ?_) m⟩
    · have := (tensorLeftAdjunction z zᘁ).rightAdjoint_preservesLimits
      have : (tensorLeft z).PreservesMonomorphisms :=
        preservesMonomorphisms_of_preservesLimitsOfShape (tensorLeft z)
      exact inferInstanceAs (Mono ((tensorLeft z).map f))
    · have := (hM.2 n).2.2
      exact inferInstanceAs
        (Epi (((MonoidalRightAction.curriedAction B M).flip.obj n).map g))
  exact preservesFiniteLimits_of_preservesMonomorphisms ⟨_, rfl⟩ ⟨_, rfl⟩ _

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (max u v)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- For projective `n` the map `Hom (m, m' ⊙ᵣ [n, n']) → Hom (T (m, n), T (m', n'))` is
bijective. -/
theorem IsRelativeDeligneProduct.bijective_homMap_of_projective [IsFiniteAbelian k B]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) (m m' : M) {n n' : N}
    (hn : Projective n) (h : InternalHom B n n') :
    Function.Bijective (T.homMap (m := m) (m' := m') h) := by
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  obtain ⟨r⟩ := hB
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  obtain ⟨q₀, hq₀, hq₀det⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := N))
    (IsFiniteAbelian.finite_simples (k := k) (C := N))
  have hq : IsSeparator (n ⊞ q₀) := isSeparator_of_projective_detecting _ fun X hX =>
    hq₀det X fun g => by simpa using biprod.inr ≫= hX (biprod.snd ≫ g)
  have hfinN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
  have hih : ∀ l : N, Nonempty (InternalHom B (n ⊞ q₀) l) := fun l =>
    nonempty_internalHom_of_isFiniteAbelian hfinN hN _ l
  let ih : ∀ l : N, InternalHom B (n ⊞ q₀) l := fun l => (hih l).some
  have hAL : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  have hΨa : (ihom ih).Additive := ihom_additive (k := k) ih
  have hΨl : (ihom ih).Linear k := ihom_linear ih
  have hΨ : IsRightExactLinear k (ihom ih) := ⟨hΨa, hΨl, preservesFiniteColimits_ihom ih⟩
  have h1 : Functor.Additive (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).1
  have h2 : Functor.Linear k (CompositeModel.monad M ih : M ⥤ M) := (hM.1 (ih _).obj).2.1
  have h3 : PreservesFiniteColimits (CompositeModel.monad M ih : M ⥤ M) :=
    (hM.1 (ih _).obj).2.2
  let iL := MonadAlgebra.linear k (CompositeModel.monad M ih)
  obtain ⟨e, he, ⟨φ⟩⟩ :=
    hT.exists_equivalence
      (CompositeModel.isRelativeDeligneProduct_balancedFunctor ih hM hΨ hq)
  exact T.bijective_homMap_of_retract biprod.inl biprod.fst biprod.inl_fst h (ih n')
    ((T.bijective_homMap_of_postcomp φ (ih n')).1
      (CompositeModel.bijective_homMap_balancedFunctor ih hM hΨ m m' n'))

/-- **Morphism spaces of a relative Deligne tensor product.** The map
`Hom (m, m' ⊙ᵣ [n, n']) → Hom (T (m, n), T (m', n'))` is bijective. -/
theorem IsRelativeDeligneProduct.bijective_homMap [IsFiniteAbelian k B] [IsFiniteAbelian k M]
    [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) (m m' : M) {n n' : N}
    (h : InternalHom B n n') :
    Function.Bijective (T.homMap (m := m) (m' := m') h) := by
  have hproj := fun (p : N) (hp : Projective p) (i : InternalHom B p n') =>
    hT.bijective_homMap_of_projective hB hM hN m m' hp i
  obtain ⟨aB, haB⟩ := IsLocallyFinite.abelian (k := k) (C := B)
  subst haB
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst haM
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haN
  obtain ⟨r⟩ := hB
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := N)
  have hih : ∀ l : N, Nonempty (InternalHom B l n') := fun l =>
    nonempty_internalHom_of_isFiniteAbelian (IsLocallyFinite.finite_hom (k := k)) hN l _
  -- a projective presentation of `n`
  let π := Projective.π n
  let ρ := Projective.π (kernel π)
  let d := ρ ≫ kernel.ι π
  have w : d ≫ π = 0 := by simp [d]
  have hρ : Epi ρ := Projective.π_epi _
  have hπ : IsColimit (CokernelCofork.ofπ π w) :=
    isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel π)) ρ rfl
  obtain ⟨h₀⟩ := hih (Projective.over n)
  obtain ⟨h₁⟩ := hih (Projective.over (kernel π))
  obtain ⟨w', ⟨hl⟩⟩ := InternalHom.exists_isLimit_pre h₁ h₀ h hN w hπ
  have := (hM.2 m').1
  have := preservesFiniteLimits_rightAction_flip_obj hM m'
  have hl' := KernelFork.mapIsLimit _ hl ((MonoidalRightAction.curriedAction B M).flip.obj m')
  have hmono : Mono (m' ⊴ᵣ InternalHom.pre h₀ h π) := Fork.IsLimit.mono hl'
  have := (T.isRightExactBilinear.1 m).1
  have := (T.isRightExactBilinear.1 m).2.2
  have hepi : Epi ((T.functor.obj m).map π) := inferInstance
  refine ⟨fun x y hxy => ?_, fun φ => ?_⟩
  · rw [← cancel_mono (m' ⊴ᵣ InternalHom.pre h₀ h π)]
    exact (hproj _ inferInstance h₀).1 (by rw [← T.map_comp_homMap, ← T.map_comp_homMap, hxy])
  · obtain ⟨z, hz⟩ := (hproj _ inferInstance h₀).2 ((T.functor.obj m).map π ≫ φ)
    have hz' : z ≫ m' ⊴ᵣ InternalHom.pre h₁ h₀ d = 0 := by
      refine (hproj _ inferInstance h₁).1 ?_
      have h0 : T.homMap (m := m) (m' := m') h₁ 0 = 0 := by
        have := (T.isRightExactBilinear.2 (Projective.over (kernel π))).1
        exact (congrArg (· ≫ _)
          ((T.functor.flip.obj (Projective.over (kernel π))).map_zero _ _)).trans zero_comp
      rw [← T.map_comp_homMap, hz, ← Functor.map_comp_assoc, w, Functor.map_zero, zero_comp, h0]
    obtain ⟨x, hx⟩ : ∃ x : m ⟶ m' ⊙ᵣ h.obj, x ≫ m' ⊴ᵣ InternalHom.pre h₀ h π = z :=
      ⟨_, (KernelFork.IsLimit.lift' hl' z hz').2⟩
    refine ⟨x, ?_⟩
    rw [← cancel_epi ((T.functor.obj m).map π), T.map_comp_homMap (h₁ := h₀), hx, hz]

end TensorCat
