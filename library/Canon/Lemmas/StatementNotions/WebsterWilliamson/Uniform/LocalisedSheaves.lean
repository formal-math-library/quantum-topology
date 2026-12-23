import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NullSystems
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Sheaves in the derived category of `ℓ`-adic sheaves

The transition maps between members of a fixed distance are isomorphisms of `ℓ`-adic sheaves. There
are no maps of negative degree between `ℓ`-adic sheaves.

## Main results

* `WebsterWilliamson.isIso_map_of_prop`: maps whose kernel and cokernel a localisation kills.
* `WebsterWilliamson.eq_zero_of_neg`: there are no maps of negative degree between sheaves.
-/

open CategoryTheory Limits Pretriangulated DerivedCategory Opposite

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A short exact sequence gives a distinguished triangle of bounded below complexes. -/
theorem exists_singleFunctor_distinguished {T : ShortComplex A} (hT : T.ShortExact) :
    ∃ h, Triangle.mk ((Plus.singleFunctor A 0).map T.f) ((Plus.singleFunctor A 0).map T.g) h ∈
      distTriang (Plus A) := by
  let i := (Plus.ι.commShiftIso (1 : ℤ)).app ((Plus.singleFunctor A 0).obj T.X₁)
  let δ : Plus.ι.obj ((Plus.singleFunctor A 0).obj T.X₃) ⟶ _ := hT.singleδ
  refine ⟨Plus.ι.preimage (δ ≫ i.inv), isomorphic_distinguished _
    hT.singleTriangle_distinguished _ (Triangle.isoMk _ _ (.refl _) (.refl _) (.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : Plus.ι.map (Plus.ι.preimage (δ ≫ i.inv)) ≫ i.hom = δ :=
      (congrArg (· ≫ i.hom) (Plus.ι.map_preimage _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (δ ≫ ·) i.inv_hom_id).trans (Category.comp_id _)))
    exact (congrArg (_ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
      ((Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

variable {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero]

theorem cohomologyProperty_singleFunctor {V : A} (hV : P V) :
    cohomologyProperty P ((Plus.singleFunctor A 0).obj V) :=
  prop_homologyFunctor_obj le_rfl
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hV))

/-- The localisation at the complexes with cohomology in `P` inverts the maps of objects with kernel
and cokernel in `P`. -/
theorem isIso_map_of_prop {D : Type*} [Category* D] (Q : Plus A ⥤ D)
    [Q.IsLocalization (cohomologyProperty P).trW] {V W : A} {f : V ⟶ W} (h : P (kernel f))
    (h' : P (cokernel f)) : IsIso (Q.map ((Plus.singleFunctor A 0).map f)) := by
  have hQ := Localization.inverts Q (cohomologyProperty P).trW
  let T := ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
    (by simp [← cancel_mono (Abelian.image.ι f)])
  let φ : T ⟶ .mk (kernel.ι f) f (kernel.condition f) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι f }
  have h₁ : T.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel f)
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := inferInstanceAs (Epi (Abelian.factorThruImage f)) }
  have h₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact :=
    { exact := ShortComplex.exact_kernel (cokernel.π f) }
  obtain ⟨_, h₁⟩ := exists_singleFunctor_distinguished h₁
  obtain ⟨_, h₂⟩ := exists_singleFunctor_distinguished h₂
  have := hQ _ (ObjectProperty.trW.mk' _ h₁ (cohomologyProperty_singleFunctor h))
  have := hQ _ (ObjectProperty.trW.mk _ h₂ (cohomologyProperty_singleFunctor h'))
  rw [← Abelian.image.fac f, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' ‹_› ‹_›

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V W : WeilSystem S F R} {r : ℕ}

theorem nullSystem_kernel_transitionMap :
    nullSystem S F R (kernel ((transitionMap S F R r).app V)) := ⟨r, fun m ↦ by
  let τ := (transitionMap S F R r).app V
  let G (m : ℕ) := forgetSystem S F R ⋙ (evaluation _ _).obj (op m)
  have h (m : ℕ) : (G m).map (kernel.ι τ) ≫ V.obj.a.map (homOfLE (m.le_add_right r)).op = 0 :=
    ((G m).map_comp (kernel.ι τ) τ).symm.trans
      ((congrArg (G m).map (kernel.condition τ)).trans ((G m).map_zero _ _))
  have : Mono ((G m).map (kernel.ι τ)) := inferInstance
  exact (cancel_mono ((G m).map (kernel.ι τ))).1
    (((kernel.ι τ).hom.f.naturality _).trans ((h (m + r)).trans zero_comp.symm))⟩

theorem nullSystem_cokernel_transitionMap :
    nullSystem S F R (cokernel ((transitionMap S F R r).app V)) := ⟨r, fun m ↦ by
  let τ := (transitionMap S F R r).app V
  let G (m : ℕ) := forgetSystem S F R ⋙ (evaluation _ _).obj (op m)
  have h : V.obj.a.map (homOfLE (m.le_add_right r)).op ≫ (G m).map (cokernel.π τ) = 0 :=
    ((G m).map_comp τ (cokernel.π τ)).symm.trans
      ((congrArg (G m).map (cokernel.condition τ)).trans ((G m).map_zero _ _))
  have : Epi ((forgetSystem S F R).map (cokernel.π τ)) := inferInstance
  have : Epi ((G (m + r)).map (cokernel.π τ)) := (NatTrans.epi_iff_epi_app _).1 this _
  exact (cancel_epi ((G (m + r)).map (cokernel.π τ))).1
    (((cokernel.π τ).hom.f.naturality _).symm.trans (h.trans comp_zero.symm))⟩

variable (V r) in
/-- The transition maps between members of a fixed distance are isomorphisms of `ℓ`-adic sheaves. -/
instance isIso_map_transitionMap : IsIso ((AdicComplex.of S F R).map
    ((Plus.singleFunctor _ 0).map ((transitionMap S F R r).app V))) :=
  isIso_map_of_prop _ nullSystem_kernel_transitionMap nullSystem_cokernel_transitionMap

/-- After the composition with a transition map, the maps from a sheaf to an `ℓ`-adic complex are
maps in the derived category of projective systems. -/
theorem exists_map_eq_transitionMap_comp {K : Plus (WeilSystem S F R)}
    (g : (AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj V) ⟶
      (AdicComplex.of S F R).obj K) :
    ∃ (r : ℕ) (f : (Plus.singleFunctor _ 0).obj ((laterMembers S F R r).obj V) ⟶ K),
      (AdicComplex.of S F R).map f = (AdicComplex.of S F R).map
        ((Plus.singleFunctor _ 0).map ((transitionMap S F R r).app V)) ≫ g :=
  exists_map_eq_map_comp (AdicComplex.of S F R) (P := cohomologyProperty (nullSystem S F R))
    (fun _ f hN ↦ exists_transitionMap_comp_eq_zero hN f) g

/-- There are no maps of negative degree between sheaves. -/
theorem eq_zero_of_neg {j : ℤ} (hj : j < 0)
    (g : (AdicComplex.of S F R).obj ((Plus.singleFunctor _ 0).obj V) ⟶
      (AdicComplex.of S F R).obj (((Plus.singleFunctor _ 0).obj W)⟦j⟧)) : g = 0 := by
  let t : Triangulated.TStructure (Plus (WeilSystem S F R)) := Plus.TStructure.t
  obtain ⟨r, f, hf⟩ := exists_map_eq_transitionMap_comp g
  have := t.isGE_shift ((Plus.singleFunctor _ 0).obj W) 0 j (-j) (by lia)
  rw [t.zero f 0 (-j) (by lia), Functor.map_zero] at hf
  exact (cancel_epi _).1 (hf.symm.trans comp_zero.symm)

end WebsterWilliamson
