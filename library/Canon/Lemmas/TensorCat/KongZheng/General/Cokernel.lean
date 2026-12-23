/-
Cokernels of transformations between bimodule functors.
-/
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.TensorCat.FinBimodEnd

/-!
# Cokernels of bimodule transformations

A transformation `f : F ⟶ G` of right exact functors has a cokernel `p : G ⟶ Q`, computed
objectwise, and `Q` is right exact. If `F` and `G` commute with actions that preserve cokernels, so
does `Q`: the lineators of `G` descend along the epimorphisms `p m`, and every law that they have to
satisfy can be checked after composition with these.

* `TensorCat.BimoduleCokernel.exists_cokernel`: a transformation of bimodule functors between finite
  bimodule categories has a cokernel, and it is a cokernel at every object.
-/

noncomputable section

namespace TensorCat.BimoduleCokernel

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Functors

variable {M N : Type*} [Category* M] [Category* N] [Preadditive N]

/-- `p` is objectwise a cokernel of `f`. -/
def IsPointwiseCokernel {F G Q : M ⥤ N} (f : F ⟶ G) (p : G ⟶ Q) : Prop :=
  ∀ m, ∃ w : f.app m ≫ p.app m = 0, Nonempty (IsColimit (CokernelCofork.ofπ (p.app m) w))

/-- The cokernels of the components of a natural transformation form a functor. -/
theorem exists_isPointwiseCokernel [HasCokernels N] {F G : M ⥤ N} (f : F ⟶ G) :
    ∃ (Q : M ⥤ N) (p : G ⟶ Q), IsPointwiseCokernel f p :=
  ⟨{ obj m := cokernel (f.app m)
     map g := cokernel.map _ _ (F.map g) (G.map g) (f.naturality g).symm },
   { app m := cokernel.π (f.app m) },
   fun m => ⟨cokernel.condition _, ⟨cokernelIsCokernel _⟩⟩⟩

variable {F G Q : M ⥤ N} {f : F ⟶ G} {p : G ⟶ Q}

namespace IsPointwiseCokernel

theorem epi_app (h : IsPointwiseCokernel f p) (m : M) : Epi (p.app m) := by
  obtain ⟨w, ⟨hc⟩⟩ := h m
  exact Cofork.IsColimit.epi hc

theorem exists_desc (h : IsPointwiseCokernel f p) {m : M} {X : N} (g : G.obj m ⟶ X)
    (hg : f.app m ≫ g = 0) : ∃ g' : Q.obj m ⟶ X, p.app m ≫ g' = g := by
  obtain ⟨w, ⟨hc⟩⟩ := h m
  exact ⟨hc.desc (CokernelCofork.ofπ g hg), hc.fac _ WalkingParallelPair.one⟩

/-- The objectwise cokernel of a transformation between right exact functors is right exact. -/
theorem preservesFiniteColimits (h : IsPointwiseCokernel f p) [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] : PreservesFiniteColimits Q := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  have hp := h.epi_app
  have hF := isColimitOfPreserves F hc
  have hG := isColimitOfPreserves G hc
  let i (j : J) : K.obj j ⟶ c.pt := c.ι.app j
  have key (s : Cocone (K ⋙ Q)) : ∃ g : Q.obj c.pt ⟶ s.pt, ∀ j, Q.map (i j) ≫ g = s.ι.app j := by
    let t : Cocone (K ⋙ G) := (Cocone.precompose (Functor.whiskerLeft K p)).obj s
    have ht (j : J) : G.map (i j) ≫ hG.desc t = p.app (K.obj j) ≫ s.ι.app j := hG.fac t j
    obtain ⟨g, hg⟩ := h.exists_desc (hG.desc t) (hF.hom_ext fun j => by
      obtain ⟨w, -⟩ := h (K.obj j)
      change F.map (i j) ≫ f.app c.pt ≫ hG.desc t = F.map (i j) ≫ 0
      rw [f.naturality_assoc, ht, reassoc_of% w, zero_comp, comp_zero])
    refine ⟨g, fun j => (cancel_epi (p.app (K.obj j))).1 ?_⟩
    rw [← p.naturality_assoc, hg, ht]
  choose g hg using key
  refine ⟨{ desc := g, fac := hg, uniq := fun s m hm => ?_ }⟩
  rw [← cancel_epi (p.app c.pt)]
  refine hG.hom_ext fun j => ?_
  change G.map (i j) ≫ p.app c.pt ≫ m = G.map (i j) ≫ p.app c.pt ≫ g s
  rw [p.naturality_assoc, p.naturality_assoc, hg]
  exact congrArg _ (hm j)

section Linear

variable [Preadditive M]

theorem additive (h : IsPointwiseCokernel f p) [G.Additive] : Q.Additive where
  map_add {m m'} g g' := by
    have := h.epi_app m
    rw [← cancel_epi (p.app m), Preadditive.comp_add]
    simp only [← NatTrans.naturality, G.map_add, Preadditive.add_comp]

theorem linear {k : Type*} [Semiring k] [Linear k M] [Linear k N] (h : IsPointwiseCokernel f p)
    [G.Linear k] : Q.Linear k where
  map_smul {m m'} g r := by
    have := h.epi_app m
    rw [← cancel_epi (p.app m), Linear.comp_smul]
    simp only [← NatTrans.naturality, G.map_smul, Linear.smul_comp]

end Linear

section LeftAction

open MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
  [MonoidalLeftAction C N] [∀ c : C, (actionLeft N c).PreservesZeroMorphisms]
  [∀ c : C, PreservesFiniteColimits (actionLeft N c)] [F.LeftLinear C] [G.LeftLinear C]

/-- The cokernel of a transformation that commutes with a left action is left linear. -/
theorem exists_leftLinear (h : IsPointwiseCokernel f p)
    (hf : ∀ (c : C) (m : M), δₗ F c m ≫ c ⊴ₗ f.app m = f.app (c ⊙ₗ m) ≫ δₗ G c m) :
    ∃ _ : Q.LeftLinear C,
      ∀ (c : C) (m : M), δₗ G c m ≫ c ⊴ₗ p.app m = p.app (c ⊙ₗ m) ≫ δₗ Q c m := by
  have hp := h.epi_app
  have hcp (c : C) (m : M) : Epi (c ⊴ₗ p.app m) :=
    inferInstanceAs (Epi ((actionLeft N c).map (p.app m)))
  have key (c : C) (m : M) : ∃ e : c ⊙ₗ Q.obj m ≅ Q.obj (c ⊙ₗ m),
      c ⊴ₗ p.app m ≫ e.hom = μₗ G c m ≫ p.app (c ⊙ₗ m) := by
    obtain ⟨w, ⟨hw⟩⟩ := h m
    obtain ⟨w', ⟨hw'⟩⟩ := h (c ⊙ₗ m)
    have hi : μₗ F c m ≫ f.app (c ⊙ₗ m) = c ⊴ₗ f.app m ≫ μₗ G c m := by
      rw [← cancel_epi (δₗ F c m), reassoc_of% (hf c m)]
      simp
    have hc := CokernelCofork.mapIsColimit _ hw (actionLeft N c)
    exact ⟨CokernelCofork.mapIsoOfIsColimit hc hw'
      (Arrow.isoMk (Functor.LeftLinear.μₗIso F c m) (Functor.LeftLinear.μₗIso G c m) hi),
      hc.fac _ WalkingParallelPair.one⟩
  choose e he using key
  refine ⟨leftLinearOfLaxLineator Q e (fun {c c'} g m => ?_) (fun c {m m'} g => ?_)
    (fun c c' m => ?_) (fun m => ?_), fun c m => ?_⟩
  · rw [← cancel_epi (c ⊴ₗ p.app m), reassoc_of% (he c m), ← p.naturality, action_exchange_assoc,
      he, μₗ_naturality_left_assoc]
  · rw [← cancel_epi (c ⊴ₗ p.app m), reassoc_of% (he c m), ← p.naturality,
      ← actionHomRight_comp_assoc, ← p.naturality, actionHomRight_comp_assoc, he,
      μₗ_naturality_right_assoc]
  · rw [← cancel_epi ((c ⊗ c') ⊴ₗ p.app m), reassoc_of% (he (c ⊗ c') m), ← p.naturality,
      μₗ_associativity_assoc, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp_assoc, he, actionHomRight_comp_assoc, he]
  · rw [← cancel_epi (𝟙_ C ⊴ₗ p.app m), reassoc_of% (he (𝟙_ C) m), ← p.naturality,
      ← μₗ_unitality_assoc, unit_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · change _ = p.app (c ⊙ₗ m) ≫ (e c m).inv
    rw [Iso.eq_comp_inv, Category.assoc, he, Functor.LeftLinear.δₗ_comp_μₗ_assoc]

end LeftAction

section RightAction

open MonoidalRightAction

variable {D : Type*} [Category* D] [MonoidalCategory D] [MonoidalRightAction D M]
  [MonoidalRightAction D N] [∀ d : D, (actionRight N d).PreservesZeroMorphisms]
  [∀ d : D, PreservesFiniteColimits (actionRight N d)] [F.RightLinear D] [G.RightLinear D]

/-- The cokernel of a transformation that commutes with a right action is right linear. -/
theorem exists_rightLinear (h : IsPointwiseCokernel f p)
    (hf : ∀ (m : M) (d : D), δᵣ F m d ≫ f.app m ⊵ᵣ d = f.app (m ⊙ᵣ d) ≫ δᵣ G m d) :
    ∃ _ : Q.RightLinear D,
      ∀ (m : M) (d : D), δᵣ G m d ≫ p.app m ⊵ᵣ d = p.app (m ⊙ᵣ d) ≫ δᵣ Q m d := by
  have hp := h.epi_app
  have hcp (m : M) (d : D) : Epi (p.app m ⊵ᵣ d) :=
    inferInstanceAs (Epi ((actionRight N d).map (p.app m)))
  have key (m : M) (d : D) : ∃ e : Q.obj m ⊙ᵣ d ≅ Q.obj (m ⊙ᵣ d),
      p.app m ⊵ᵣ d ≫ e.hom = μᵣ G m d ≫ p.app (m ⊙ᵣ d) := by
    obtain ⟨w, ⟨hw⟩⟩ := h m
    obtain ⟨w', ⟨hw'⟩⟩ := h (m ⊙ᵣ d)
    have hi : μᵣ F m d ≫ f.app (m ⊙ᵣ d) = f.app m ⊵ᵣ d ≫ μᵣ G m d := by
      rw [← cancel_epi (δᵣ F m d), reassoc_of% (hf m d)]
      simp
    have hc := CokernelCofork.mapIsColimit _ hw (actionRight N d)
    exact ⟨CokernelCofork.mapIsoOfIsColimit hc hw'
      (Arrow.isoMk (Functor.RightLinear.μᵣIso F m d) (Functor.RightLinear.μᵣIso G m d) hi),
      hc.fac _ WalkingParallelPair.one⟩
  choose e he using key
  refine ⟨rightLinearOfLaxLineator Q e (fun m {d d'} g => ?_) (fun {m m'} g d => ?_)
    (fun m d d' => ?_) (fun m => ?_), fun m d => ?_⟩
  · rw [← cancel_epi (p.app m ⊵ᵣ d), reassoc_of% (he m d), ← p.naturality, ← action_exchange_assoc,
      he, μᵣ_naturality_right_assoc]
  · rw [← cancel_epi (p.app m ⊵ᵣ d), reassoc_of% (he m d), ← p.naturality,
      ← comp_actionHomLeft_assoc, ← p.naturality, comp_actionHomLeft_assoc, he,
      μᵣ_naturality_left_assoc]
  · rw [← cancel_epi (p.app m ⊵ᵣ (d ⊗ d')), reassoc_of% (he m (d ⊗ d')), ← p.naturality,
      μᵣ_associativity_assoc, actionHomLeft_tensor_assoc, Iso.inv_hom_id_assoc,
      ← comp_actionHomLeft_assoc, he, comp_actionHomLeft_assoc, he]
  · rw [← cancel_epi (p.app m ⊵ᵣ 𝟙_ D), reassoc_of% (he m (𝟙_ D)), ← p.naturality,
      ← μᵣ_unitality_assoc, unit_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · change _ = p.app (m ⊙ᵣ d) ≫ (e m d).inv
    rw [Iso.eq_comp_inv, Category.assoc, he, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]

end RightAction

end IsPointwiseCokernel

end Functors

section Bimodules

open MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  {F G Q : M ⟶ N} {f : F ⟶ G} {p : G ⟶ Q}

/-- A transformation of bimodule functors that is objectwise a cokernel is a cokernel. -/
theorem exists_isColimit (h : IsPointwiseCokernel f.1 p.1) :
    ∃ w : f ≫ p = 0, Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  have hp := h.epi_app
  have : Epi p := ⟨fun a b hab => BimoduleFunctor.hom_ext (by
    ext m
    rw [← cancel_epi (p.1.app m)]
    exact congrArg (fun t => t.1.app m) hab)⟩
  have w : f ≫ p = 0 := BimoduleFunctor.hom_ext (by
    ext m
    exact (h m).fst)
  have key {X : M ⟶ N} (g : G ⟶ X) (hg : f ≫ g = 0) : ∃ g' : Q ⟶ X, p ≫ g' = g := by
    choose g' hg' using fun m => h.exists_desc (g.1.app m) (congrArg (fun t => t.1.app m) hg)
    refine ⟨⟨{ app := g', naturality := fun m m' t => ?_ }, fun c m => ?_, fun m d => ?_⟩,
      BimoduleFunctor.hom_ext (by
        ext m
        exact hg' m)⟩
    · rw [← cancel_epi (p.1.app m), ← p.1.naturality_assoc, hg', reassoc_of% (hg' m),
        g.1.naturality]
    · rw [← cancel_epi (p.1.app (c ⊙ₗ m)), ← reassoc_of% (p.2.1 c m),
        ← MonoidalLeftAction.actionHomRight_comp, hg', reassoc_of% (hg' (c ⊙ₗ m)), g.2.1 c m]
    · rw [← cancel_epi (p.1.app (m ⊙ᵣ d)), ← reassoc_of% (p.2.2 m d),
        ← MonoidalRightAction.comp_actionHomLeft, hg', reassoc_of% (hg' (m ⊙ᵣ d)), g.2.2 m d]
  exact ⟨w, ⟨CokernelCofork.IsColimit.ofπ' p w fun {X} g hg => ⟨(key g hg).choose,
    (key g hg).choose_spec⟩⟩⟩

/-- **Cokernels.** A transformation of bimodule functors between finite bimodule categories has a
cokernel, and this is a cokernel at every object. -/
theorem exists_cokernel {F G : M ⟶ N} (f : F ⟶ G) :
    ∃ (Q : M ⟶ N) (p : G ⟶ Q) (w : f ≫ p = 0), Nonempty (IsColimit (CokernelCofork.ofπ p w)) ∧
      ∀ m : M.carrier, ∃ w' : f.1.app m ≫ p.1.app m = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ (p.1.app m) w')) := by
  have := IsLocallyFinite.hasCokernels k N.carrier
  obtain ⟨Q, p, h⟩ := exists_isPointwiseCokernel f.1
  have hl (c : C.carrier) : PreservesFiniteColimits (actionLeft N.carrier c) :=
    (N.leftAction_bilinear.1 c).2.2
  have hr (d : D.carrier) : PreservesFiniteColimits (actionRight N.carrier d) :=
    (N.rightAction_bilinear.1 d).2.2
  obtain ⟨hF₁, hF₂, hF₃⟩ := F.isRightExactLinear
  obtain ⟨hG₁, hG₂, hG₃⟩ := G.isRightExactLinear
  have hp := h.epi_app
  obtain ⟨_, hpl⟩ := h.exists_leftLinear f.2.1
  obtain ⟨_, hpr⟩ := h.exists_rightLinear f.2.2
  let Q' : M ⟶ N :=
    { toFunctor := Q
      isRightExactLinear := ⟨h.additive, h.linear, h.preservesFiniteColimits⟩
      middle c m d := by
        have h₀ := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (p.app m) (𝟙 d)
        simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h₀
        rw [← cancel_epi (p.app ((c ⊙ₗ m) ⊙ᵣ d)), ← p.naturality_assoc,
          ← reassoc_of% (hpl c (m ⊙ᵣ d)), ← MonoidalLeftAction.actionHomRight_comp, ← hpr,
          MonoidalLeftAction.actionHomRight_comp, reassoc_of% (G.middle c m d),
          ← reassoc_of% (hpr (c ⊙ₗ m) d), ← MonoidalRightAction.comp_actionHomLeft_assoc, ← hpl,
          MonoidalRightAction.comp_actionHomLeft_assoc, h₀] }
  let p' : G ⟶ Q' := ⟨p, hpl, hpr⟩
  have h' : IsPointwiseCokernel f.1 p'.1 := h
  obtain ⟨w, hw⟩ := exists_isColimit h'
  exact ⟨Q', p', w, hw, h⟩

/-- Cokernels of bimodule functors exist. -/
instance hasCokernels : HasCokernels (M ⟶ N) where
  has_colimit f := by
    obtain ⟨Q, p, w, ⟨hc⟩, -⟩ := exists_cokernel f
    exact ⟨⟨_, hc⟩⟩

variable (M N) in
/-- The value of a bimodule functor at an object. -/
def eval (m : M.carrier) : (M ⟶ N) ⥤ N.carrier where
  obj F := F.toFunctor.obj m
  map η := η.1.app m

instance additive_eval (m : M.carrier) : (eval M N m).Additive where

instance linear_eval (m : M.carrier) : (eval M N m).Linear k where

/-- A cokernel of a transformation of bimodule functors is a cokernel at every object. -/
theorem isPointwiseCokernel {w : f ≫ p = 0} (h : IsColimit (CokernelCofork.ofπ p w)) :
    IsPointwiseCokernel f.1 p.1 := fun m => by
  obtain ⟨Q', p', w', ⟨hc⟩, h'⟩ := exists_cokernel f
  obtain ⟨w'', ⟨hm⟩⟩ := h' m
  let e : Q' ≅ Q := hc.coconePointUniqueUpToIso h
  have he : p' ≫ e.hom = p := hc.comp_coconePointUniqueUpToIso_hom h WalkingParallelPair.one
  exact ⟨congrArg (fun t => t.1.app m) w, ⟨hm.ofIsoColimit
    (Cofork.ext ((eval M N m).mapIso e) (congrArg (fun t => t.1.app m) he))⟩⟩

instance preservesColimit_eval (m : M.carrier) (f : F ⟶ G) :
    PreservesColimit (parallelPair f 0) (eval M N m) := by
  obtain ⟨w, ⟨hc⟩⟩ := isPointwiseCokernel (w := cokernel.condition f) (cokernelIsCokernel f) m
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
    ((CokernelCofork.isColimitMapCoconeEquiv _ (eval M N m)).2 hc)

end Bimodules

end TensorCat.BimoduleCokernel
