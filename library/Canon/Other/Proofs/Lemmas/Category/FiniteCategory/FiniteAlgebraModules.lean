import Canon.Other.Proofs.Category.Fusion.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated modules over a finite-dimensional algebra

Over a finite-dimensional algebra `A` the finitely generated modules form a finite linear
category: a simple module is a quotient of `A`, and an object of finite length has only finitely
many classes of simple quotients.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Proposition 2.2.3.
-/

open CategoryTheory Limits

namespace Canon

universe w v u

/-- An object with finitely generated lattice of subobjects in both directions has non-zero
morphisms to finitely many classes of simple objects only. -/
theorem finite_simpleClass_of_hom_ne_zero {C : Type u} [Category.{v} C] [Abelian C] (X : C)
    [IsArtinianObject X] [IsNoetherianObject X] :
    Set.Finite {s : SimpleClass C | ∃ f : X ⟶ s.rep, f ≠ 0} := by
  suffices h : ∀ K : Subobject X,
      Set.Finite {s : SimpleClass C | ∃ f : X ⟶ s.rep, f ≠ 0 ∧ K.arrow ≫ f = 0} by
    refine (h ⊥).subset fun s ⟨f, hf⟩ ↦ ⟨f, hf, ?_⟩
    rw [Subobject.bot_arrow, zero_comp]
  intro K
  induction K using WellFoundedGT.induction with
  | ind K ih =>
    by_cases hK : K = ⊤
    · subst hK
      refine Set.finite_empty.subset fun s ⟨f, hf, h0⟩ ↦ hf ?_
      rwa [← cancel_epi (⊤ : Subobject X).arrow, comp_zero]
    obtain ⟨L, hKL : K < L, hmin⟩ := wellFounded_lt.has_min {L : Subobject X | K < L}
      ⟨⊤, lt_top_iff_ne_top.2 hK⟩
    let i := K.ofLE L hKL.le
    let T := {s : SimpleClass C | ∃ g : (L : C) ⟶ s.rep, g ≠ 0 ∧ i ≫ g = 0}
    have hT : T.Subsingleton := by
      have key : ∀ (s : SimpleClass C) (g : (L : C) ⟶ s.rep), g ≠ 0 → i ≫ g = 0 →
          Nonempty (cokernel i ≅ s.rep) := fun s g hg hig ↦ by
        have : Epi g := epi_of_nonzero_to_simple hg
        let K' : Subobject X := Subobject.mk (kernel.ι g ≫ L.arrow)
        have hKK' : K ≤ K' := Subobject.le_mk_of_comm (kernel.lift g i hig) (by
          rw [kernel.lift_ι_assoc, Subobject.ofLE_arrow])
        have hK'L : K' ≤ L := Subobject.mk_le_of_comm (kernel.ι g) rfl
        have hne : K' ≠ L := fun e ↦ hg (by
          have hk : (kernel.ι g) ≫ g = 0 := kernel.condition g
          let j := Subobject.ofLE L K' e.ge ≫ (Subobject.underlyingIso _).hom
          have hj : j ≫ kernel.ι g = 𝟙 _ := by
            rw [← cancel_mono L.arrow, Category.assoc, Category.id_comp]
            simp [j, K']
          rw [← Category.id_comp g, ← hj, Category.assoc, hk, comp_zero])
        have e : K = K' := by
          by_contra hne'
          exact hmin K' (lt_of_le_of_ne hKK' hne') (lt_of_le_of_ne hK'L hne)
        let φ : kernel g ⟶ (K : C) :=
          (Subobject.underlyingIso (kernel.ι g ≫ L.arrow)).inv ≫ Subobject.ofLE K' K e.ge
        have hφ : φ ≫ i = kernel.ι g := by
          rw [← cancel_mono L.arrow, Category.assoc, Subobject.ofLE_arrow]
          simp [φ, K']
        have hc : IsColimit (CokernelCofork.ofπ g hig) :=
          CokernelCofork.IsColimit.ofπ' g hig fun {Z} a ha ↦
            ⟨(Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι g) (kernel.condition g))
              (kernelIsKernel g)).desc (CokernelCofork.ofπ a (by
                change kernel.ι g ≫ a = 0
                rw [← hφ, Category.assoc, ha, comp_zero])),
              (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι g) (kernel.condition g))
                (kernelIsKernel g)).fac _ WalkingParallelPair.one⟩
        exact ⟨(cokernelIsCokernel i).coconePointUniqueUpToIso hc⟩
      rintro s ⟨g, hg, hig⟩ t ⟨g', hg', hig'⟩
      obtain ⟨a⟩ := key s g hg hig
      obtain ⟨b⟩ := key t g' hg' hig'
      rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep t]
      exact SimpleClass.mk_eq_mk_iff.2 ⟨a.symm ≪≫ b⟩
    refine (hT.finite.union (ih L hKL)).subset fun s ⟨f, hf, hKf⟩ ↦ ?_
    by_cases hL : L.arrow ≫ f = 0
    · exact Or.inr ⟨f, hf, hL⟩
    · exact Or.inl ⟨_, hL, by rw [← Category.assoc, Subobject.ofLE_arrow, hKf]⟩

namespace FiniteAlgebraModules

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

include k in
/-- A finite-dimensional algebra is noetherian. -/
theorem isNoetherianRing : IsNoetherianRing A :=
  isNoetherian_of_tower k inferInstance

variable {k A}

open scoped ModuleCat in
/-- A finitely generated module is finite-dimensional. -/
theorem finite_obj (M : FGModuleCat.{w} A) : Module.Finite k M.obj :=
  Module.Finite.trans (R := k) A M.obj

variable (k A)

open scoped ModuleCat in
/-- Finitely generated modules over a finite-dimensional algebra form a finite category. -/
theorem isFiniteCategory [IsNoetherianRing A] : IsFiniteCategory k (FGModuleCat.{w} A) := by
  have hfin := fun M : FGModuleCat.{w} A ↦ finite_obj (k := k) M
  have hF : (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).PreservesMonomorphisms :=
    inferInstance
  have hmono : ∀ {V W : FGModuleCat.{w} A} (f : V ⟶ W) [Mono f],
      Function.Injective f.hom.hom := fun f _ ↦
    (ModuleCat.mono_iff_injective _).1
      ((forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).map_mono f)
  let d : ∀ {V : FGModuleCat.{w} A}, Subobject V → ℕ :=
    fun S ↦ Module.finrank k (S : FGModuleCat.{w} A).obj
  have hle : ∀ {V : FGModuleCat.{w} A} (S : Subobject V), d S ≤ Module.finrank k V.obj :=
    fun S ↦ LinearMap.finrank_le_finrank_of_injective
      (f := S.arrow.hom.hom.restrictScalars k) (hmono S.arrow)
  have hlt : ∀ {V : FGModuleCat.{w} A} {S T : Subobject V}, S < T → d S < d T := by
    intro V S T h
    let f := Subobject.ofLE S T h.le
    have hinj := hmono f
    refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective
      (f := f.hom.hom.restrictScalars k) hinj) fun he ↦ h.ne ?_
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.hom.hom.restrictScalars k) he).1 hinj
    have : IsIso f := (LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩).toFGModuleCatIso.isIso_hom
    exact Subobject.eq_of_comm (asIso f) (Subobject.ofLE_arrow h.le)
  have hart : ∀ V : FGModuleCat.{w} A, IsArtinianObject V := fun V ↦
    (isArtinianObject_iff_not_strictAnti V).2 fun f hf ↦
      not_strictAnti_of_wellFoundedLT _ (show StrictAnti fun n ↦ d (f n) from
        fun _ _ h ↦ hlt (hf h))
  have hnoe : ∀ V : FGModuleCat.{w} A, IsNoetherianObject V := fun V ↦
    (isNoetherianObject_iff_not_strictMono V).2 fun f hf ↦ by
      have hm : StrictMono fun n ↦ d (f n) := fun _ _ h ↦ hlt (hf h)
      have h₁ := hm.le_apply (x := Module.finrank k V.obj + 1)
      have h₂ := hle (f (Module.finrank k V.obj + 1))
      omega
  refine
    { finiteDimensional_hom := fun V W ↦ ?_
      hasFiniteLength := fun V ↦ ⟨hart V, hnoe V⟩
      enoughProjectives := ⟨fun V ↦ ?_⟩
      finite_simpleClass := ?_ }
  · exact Module.Finite.of_injective
      ({ toFun := fun f ↦ f.hom.hom.restrictScalars k
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (V ⟶ W) →ₗ[k] (V.obj →ₗ[k] W.obj))
      fun f g h ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦
        LinearMap.congr_fun h x))
  · obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A V.obj
    have : Projective (FGModuleCat.of A (Fin n → A)) := ⟨fun {E X} g e he ↦ by
      have := (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).map_epi e
      obtain ⟨l, hl⟩ := Module.projective_lifting_property e.hom.hom g.hom.hom
        ((ModuleCat.epi_iff_surjective _).1 this)
      exact ⟨FGModuleCat.ofHom l, ObjectProperty.hom_ext _ (ModuleCat.hom_ext hl)⟩⟩
    have : Epi (FGModuleCat.ofHom f : FGModuleCat.of A (Fin n → A) ⟶ V) :=
      (forget₂ (FGModuleCat.{w} A) (ModuleCat.{w} A)).epi_of_epi_map
        ((ModuleCat.epi_iff_surjective _).2 hf)
    exact ⟨{ p := _, projective := inferInstance, f := FGModuleCat.ofHom f }⟩
  · have := hart (FGModuleCat.of A A)
    have := hnoe (FGModuleCat.of A A)
    refine Set.finite_univ_iff.1 ((finite_simpleClass_of_hom_ne_zero
      (FGModuleCat.of A A)).subset fun s _ ↦ ?_)
    obtain ⟨x, hx⟩ : ∃ x : s.rep.obj, x ≠ 0 := by
      by_contra! h
      exact id_nonzero s.rep (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h)))
    refine ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton A s.rep.obj x), fun h ↦ hx ?_⟩
    have h1 := congrArg (fun f : FGModuleCat.of A A ⟶ s.rep ↦ f.hom.hom (1 : A)) h
    exact (one_smul A x).symm.trans h1

end FiniteAlgebraModules

end Canon
