import Canon.Lemmas.Supplements.WebsterWilliamson.Reductions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleResolutions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.FractionSheaf

/-!
# A resolution of the constant `ℓ`-adic sheaf

Let `O` be the ring of integers of an extension `E` of the field of `ℓ`-adic numbers. The torsion of
a Weil sheaf of `O`-modules is a system of modules. The constant `ℓ`-adic sheaf is the torsion of
the constant sheaf with values in `E / O`. An injective resolution of this sheaf gives a resolution
of the constant `ℓ`-adic sheaf, the members of which have no extensions of systems of flat modules.

## Main definitions

* `WebsterWilliamson.Adic.torsionModule S F E`: the torsion of a Weil sheaf.
* `WebsterWilliamson.Adic.torsionComplex S F E K`: the torsion of a complex of Weil sheaves.

## Main results

* `WebsterWilliamson.Adic.extAcyclic_torsionModule`: extensions of systems of flat modules.
* `WebsterWilliamson.Adic.nonempty_torsionComplex_iso`: the resolution.
-/

open CategoryTheory DerivedCategory Limits Opposite Supplements FurtherNotions.WebsterWilliamson

universe w

noncomputable section

namespace WebsterWilliamson

section Abelian

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

theorem hasRoots_of_map (G : C ⥤ D) [G.Additive] [G.Faithful] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {c i j : ℕ} {V : C} (hV : c ^ (i + j) • 𝟙 V = 0)
    (h : HasRoots c i j (G.obj V)) : HasRoots c i j V := by
  have e (n : ℕ) : n • 𝟙 (G.obj V) = G.map (n • 𝟙 V) := by rw [G.map_nsmul, G.map_id]
  obtain ⟨w, h⟩ := (hasRoots_iff_exact (by rw [e, hV, G.map_zero])).1 h
  refine (hasRoots_iff_exact hV).2 ⟨by
    rw [Preadditive.comp_nsmul, Category.comp_id, smul_smul, ← pow_add, hV],
    (ShortComplex.exact_map_iff_of_faithful _ G).1 ?_⟩
  simp only [e] at h
  exact h

/-- The image of a bounded below complex under an additive functor. This definition fixes the zero
morphisms, so that terms with this complex are easy to compare. -/
def imageComplex (T : C ⥤ D) [T.Additive] (K : CochainComplex.Plus C) : CochainComplex.Plus D :=
  T.mapCochainComplexPlus.obj K

/-- The image of a resolution by acyclic objects is a resolution of the image. -/
theorem nonempty_imageComplex_iso {T : C ⥤ D} [T.Additive] [PreservesFiniteLimits T]
    {P : ObjectProperty C} (h : T.IsAcyclicClass P) [HasDerivedCategory D] {X : C} (hX : P X)
    {K : CochainComplex.Plus C} (hK : ∀ n, P (K.obj.X n))
    (i : (CochainComplex.singleFunctor C 0).obj X ⟶ K.obj) [QuasiIso i] :
    Nonempty (Plus.Q.obj (imageComplex T K) ≅ (Plus.singleFunctor D 0).obj (T.obj X)) := by
  obtain ⟨a, ha⟩ := K.property
  have hi := h.quasiIso_map i 0 a (fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact h.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).symm hX
    · exact h.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)) hK
  exact ⟨Plus.ι.preimageIso ((asIso (Q.map ((T.mapHomologicalComplex _).map i))).symm ≪≫
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).app X) ≪≫
      (singleFunctorIsoCompQ D 0).symm.app _ ≪≫ (Plus.singleFunctorιIso D 0).symm.app _)⟩

end Abelian

namespace Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The torsion of a Weil sheaf, as a projective system. -/
def torsionTower : WeilModule S F (IntegerRing E) ⥤ Towers.System (reducedSheaf S F E) :=
  ObjectProperty.lift _ (torsionSystem ℓ) fun M m ↦ (cancel_mono ((torsionι ℓ m).app M)).1
    ((Preadditive.nsmul_comp _ _ _).trans ((congrArg (ℓ ^ m.unop • ·) (Category.id_comp _)).trans
      ((pow_smul_torsionι m.unop M).trans zero_comp.symm)))

instance : (torsionTower S F E).Additive where
  map_add := ObjectProperty.hom_ext _ (torsionSystem ℓ).map_add

instance : PreservesFiniteLimits (torsionTower S F E) :=
  preservesFiniteLimits_lift _ _ _

/-- The torsion of a Weil sheaf as a system of modules: its `m`-th member consists of the sections
that `ℓ ^ m` kills. -/
def torsionModule : WeilModule S F (IntegerRing E) ⥤ ModuleSystem S F E :=
  torsionTower S F E ⋙ (moduleSystemEquivalence S F E).inverse

instance : (moduleSystemEquivalence S F E).inverse.Additive :=
  (moduleSystemEquivalence S F E).toAdjunction.right_adjoint_additive

instance : (torsionModule S F E).Additive :=
  inferInstanceAs (torsionTower S F E ⋙ (moduleSystemEquivalence S F E).inverse).Additive

instance : PreservesFiniteLimits (torsionModule S F E) :=
  comp_preservesFiniteLimits _ _

theorem isAcyclicClass_torsionModule : (torsionModule S F E).IsAcyclicClass
    fun M : WeilModule S F (IntegerRing E) ↦ Epi (ℓ • 𝟙 M) :=
  have h := isAcyclicClass_torsionSystem (C := WeilModule S F (IntegerRing E)) (c := ℓ)
    (WeilModule.exists_epi_mono_smul_id fun x hx ↦
      (mul_eq_zero.1 ((nsmul_eq_mul ℓ x).symm.trans hx)).resolve_left (natCast_ne_zero E))
  { h with
    epi_map {T} hT h' := by
      have h₁ : Epi ((ObjectProperty.ι _).map ((torsionTower S F E).map T.g)) := h.epi_map hT h'
      have : Epi ((torsionTower S F E).map T.g) := (ObjectProperty.ι _).epi_of_epi_map h₁
      exact inferInstanceAs (Epi ((moduleSystemEquivalence S F E).inverse.map
        ((torsionTower S F E).map T.g))) }

/-- The torsion of an injective object has no extensions of systems of flat modules. -/
theorem extAcyclic_torsionModule [HasExt.{w} (ModuleSystem S F E)]
    (I : WeilModule S F (IntegerRing E)) [Injective I] :
    extAcyclic (flatModule S F E) ((torsionModule S F E).obj I) :=
  extAcyclic_of_splits exists_epi_flatModule flatModule_kernel fun {T} hT h e ↦ by
    let Φ := (moduleSystemEquivalence S F E).functor ⋙ ObjectProperty.ι _
    have hT' : (T.map Φ).ShortExact := hT.map_of_exact Φ
    have hΦ (V : ModuleSystem S F E) (m : ℕ) : ℓ ^ m • 𝟙 ((Φ.obj V).obj (op m)) = 0 :=
      ((moduleSystemEquivalence S F E).functor.obj V).property (op m)
    obtain ⟨r, hr⟩ := exists_retraction_torsionSystem hT' (c := ℓ) (I := I)
      (fun m ↦ hasRoots_of_map (WeilModule.forget S F _) (add_comm m 1 ▸ hΦ T.X₃ (m + 1)) (h m))
      (hΦ T.X₂)
      (Φ.mapIso e ≪≫ (ObjectProperty.ι _).mapIso ((moduleSystemEquivalence S F E).counitIso.app _))
    exact ⟨Φ.preimage r, Φ.map_injective ((Φ.map_comp _ _).trans
      ((congrArg _ (Φ.map_preimage r)).trans (hr.trans (Φ.map_id _).symm)))⟩

theorem epi_smul_id_fractionSheaf : Epi (ℓ • 𝟙 (fractionSheaf S F E)) := by
  obtain ⟨w, h⟩ := shortExact_fractionι S F E 1
  simpa using h.epi_g

/-- The constant sheaf is the torsion of the sheaf `E / O`. -/
theorem nonempty_constantSheaf_iso_torsionModule :
    Nonempty (constantSheaf S F E ≅ (torsionModule S F E).obj (fractionSheaf S F E)) :=
  (nonempty_constantSheaf_iso_torsionSystem S F E).map fun e ↦
    (moduleSystemEquivalence S F E).unitIso.app _ ≪≫
      (moduleSystemEquivalence S F E).inverse.mapIso ((ObjectProperty.ι _).preimageIso e)

/-- The torsion of a bounded below complex of Weil sheaves. -/
def torsionComplex (K : CochainComplex.Plus (WeilModule S F (IntegerRing E))) :
    CochainComplex.Plus (ModuleSystem S F E) :=
  imageComplex (C := WeilModule S F (IntegerRing E)) (D := ModuleSystem S F E)
    (torsionModule S F E) K

/-- The torsion of an injective resolution of the sheaf `E / O` is a resolution of the constant
sheaf. -/
theorem nonempty_torsionComplex_iso {K : CochainComplex.Plus (WeilModule S F (IntegerRing E))}
    (hK : ∀ n, Injective (K.obj.X n))
    {i : (CochainComplex.singleFunctor _ 0).obj (fractionSheaf S F E) ⟶ K.obj} (hi : QuasiIso i) :
    Nonempty (Plus.Q.obj (torsionComplex S F E K) ≅
      (Plus.singleFunctor _ 0).obj (constantSheaf S F E)) := by
  obtain ⟨e⟩ := nonempty_constantSheaf_iso_torsionModule S F E
  have h := isAcyclicClass_torsionModule S F E
  obtain ⟨e'⟩ := nonempty_imageComplex_iso (C := WeilModule S F (IntegerRing E))
    (D := ModuleSystem S F E) h (epi_smul_id_fractionSheaf S F E)
    (fun n ↦ have := hK n; h.of_injective (K.obj.X n)) i
  exact ⟨e' ≪≫ (Plus.singleFunctor _ 0).mapIso e.symm⟩

end Adic

end WebsterWilliamson
