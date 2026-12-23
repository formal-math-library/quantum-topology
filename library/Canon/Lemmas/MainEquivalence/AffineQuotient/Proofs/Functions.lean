import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DiscreteFunctions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FunctionModules
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SheafFromModules
import Canon.Lemmas.SatakeTheory.Unique.Proofs.ClassifyingSheaves

/-!
# Functions on quotient stacks

Let `f : Z ⟶ BG` be the quotient stack of `Spec R` by an affine group `G`, over the classifying
stack.  The pushforward of the structure sheaf of `Z` is the sheaf of the representation of `G` on
the functions on `Spec R`.

## Main results

* `MainEquivalence.IsAffineQuotient.hasComoduleValues`: the modules at the trivial torsors.
* `MainEquivalence.IsAffineQuotient.exists_functions`: the pushforward.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

section Rings

variable {A : Type u} [CommRing A] {C C' D : Type*} [Category* C] [Category* C'] [Category* D]

/-- Isomorphisms followed by identifications. -/
theorem trans_eqToIso_hom_comp {X Y Y' Y'' : C} (r : X ≅ Y) (h : Y = Y') (h' : Y' = Y'')
    (h'' : Y = Y'') : (r ≪≫ eqToIso h).hom ≫ eqToHom h' = (r ≪≫ eqToIso h'').hom := by
  subst h h'
  exact Category.comp_id _

/-- Transformations that identify algebras, after an identification. -/
theorem exists_eqToHom_comp_ring {F G K : C ⥤ RingModule A} (e : F = G) {φ : G ⟶ K} {p : C}
    (h : ∃ h, (φ.app p).ring = eqToHom h) : ∃ h, ((eqToHom e ≫ φ).app p).ring = eqToHom h := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

/-- The same along functors. -/
theorem exists_eqToHom_comp_whiskerLeft_ring {F : C ⥤ RingModule A} {L : C ⥤ C'} {M : C' ⥤ D}
    {G K : D ⥤ RingModule A} (e : F = (L ⋙ M) ⋙ G) {φ : G ⟶ K}
    (h : ∀ d, ∃ h, (φ.app d).ring = eqToHom h) (p : C) :
    ∃ h, ((eqToHom e ≫ Functor.whiskerLeft (L ⋙ M) φ : F ⟶ L ⋙ M ⋙ K).app p).ring = eqToHom h :=
  exists_eqToHom_comp_ring e (h (M.obj (L.obj p)))

/-- Algebras over fields are flat. -/
theorem flat_of_field {K S : Type*} [Field K] [CommRing S] (φ : K →+* S) : φ.Flat :=
  let _ := φ.toAlgebra
  RingHom.flat_algebraMap_iff.2 Module.Flat.of_free

end Rings

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

section Values

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J']
  {σ : nerve J' ⟶ (dgPoints Z : SSet.{u + 1})}

/-- Maps out of pullbacks of sheaves identify the algebras of the values. -/
theorem exists_nerveValuesOver_ring {f : Z ⟶ Y} {N : StableHomotopy (isStableCategory_qcoh Y)}
    {W : StableHomotopy (isStableCategory_qcoh Z)} {T : J' ⥤ J}
    {s : nerve J ⟶ (dgPoints Y : SSet.{u + 1})} (hσ : σ ≫ dgPointsMap f = nerveMap T ≫ s)
    (θ : (hoPull f).obj N ⟶ W) (p : J') :
    ∃ h, ((nerveValuesOver θ hσ).app p).ring = eqToHom h := by
  have h₁ : valuesOver θ =
      eqToHom (sheafValues_obj_pullback f N).symm ≫ (sheafValues Z).map θ := rfl
  have h₂ : nerveValuesOver θ hσ = (eqToHom (nerveModules_comp hσ N.as.as) ≫ Functor.whiskerLeft
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map σ)) (valuesOver θ) :
        _ ⟶ nerveModules W.as.as σ) := rfl
  rw [h₂]
  refine exists_eqToHom_comp_whiskerLeft_ring _ (fun d => ?_) p
  rw [h₁]
  refine exists_eqToHom_comp_ring _ ?_
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective d
  exact (hasUnit_unitValue v).exists_ring_map θ

variable (σ) in
/-- The values of one along a diagram of dg points. -/
theorem exists_unitValues :
    ∃ e : ∀ p, ((nerveModules (unitObject Z).as.as σ).obj p).module,
      (∀ {p q} (φ : p ⟶ q), ((nerveModules (unitObject Z).as.as σ).map φ).map (e p) = e q) ∧
      ∀ p, Function.Bijective fun r : ((nerveModules (unitObject Z).as.as σ).obj p).ring =>
        r • e p :=
  ⟨fun p => unitValue (σ.app _ (nerveEquiv.symm p)),
    fun φ => sheafValues_map_unitValue ((nerve.edgeMk φ).map σ),
    fun p => (hasUnit_unitValue (σ.app _ (nerveEquiv.symm p))).bijective_smul⟩

end Values

variable {H R : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k H R} {f : Z ⟶ Y} {N : StableHomotopy (isStableCategory_qcoh Y)}
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Y : SSet.{u + 1})}

attribute [local instance] DivisionRing.toRatAlgebra

/-- These identifications are those with the algebras of the diagram. -/
theorem nerveModulesRing_comp_nerveValuesOver {W : StableHomotopy (isStableCategory_qcoh Z)}
    (hs : s ≫ dgPoints.algebra Y = nerveMap (toBase k H) ≫ resolvedPoints k)
    {σ : nerve (affineAction c).QuotientPoint ⟶ (dgPoints Z : SSet.{u + 1})}
    (hσ' : σ ≫ dgPoints.algebra Z =
      nerveMap (ActedFunctor.QuotientPoint.forget _) ≫ resolvedPoints k)
    (hσ : σ ≫ dgPointsMap f = nerveMap (affineAction c).torsorFunctor ≫ s)
    (θ : (hoPull f).obj N ⟶ W) (p : (affineAction c).QuotientPoint) :
    (nerveModulesRing N.as.as hs ((affineAction c).torsorFunctor.obj p)).hom ≫
      ((nerveValuesOver θ hσ).app p).ring = (nerveModulesRing W.as.as hσ' p).hom := by
  obtain ⟨h, hh⟩ := exists_nerveValuesOver_ring hσ θ p
  exact (congrArg (_ ≫ ·) hh).trans (trans_eqToIso_hom_comp (resolvedRing k p.base) _ h _)

variable [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ Y.obj}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}

/-- **The functions on a quotient stack at the trivial torsors**: the pushforward of the structure
sheaf has the modules of the representation on functions. -/
theorem IsAffineQuotient.hasComoduleValues (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
    (θ : (hoPull f).obj N ⟶ unitObject Z)
    (hθ : ∀ M, Function.Bijective fun φ : M ⟶ N => (hoPull f).map φ ≫ θ) :
    HasComoduleValues (functionComodule c) (nerveModules N.as.as s) := by
  obtain ⟨σ, hσ, hσ', hb⟩ := h.exists_bijective_valueAlong hη hs
  obtain ⟨e, he, he'⟩ := exists_unitValues σ
  have hb' := (congrArg Function.Bijective (funext fun n =>
    valueAlong_apply θ hσ (toTautologicalTorsor c) n)).mp (hb θ hθ)
  exact hasComoduleValues_of_bijective (fun f => nerveModulesRing_naturality N.as.as hs.1 f)
    (fun f => nerveModulesRing_naturality (unitObject Z).as.as hσ'.1 f)
    (nerveModulesRing_comp_nerveValuesOver hs.1 hσ'.1 hσ θ) he he'
    (fun f => isSemilinearBaseChange_nerveModules N.as.as hs.1 f
      (flat_of_field (K := k) ((toBase k H).map f).hom.toRingHom)) hb'

/-- **The functions on a quotient stack**, over the classifying stack, are the representation on
functions: its sheaf is the pushforward of the structure sheaf. -/
theorem IsAffineQuotient.exists_functions (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) {E : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationClass η (inDegreeZero (functionComodule c)) (sheafClass E)) :
    ∃ α : (sheafPullback f).obj (hoObj E) ⟶ Tori.unitSheaf Z,
      ∀ M, Function.Bijective fun φ : M ⟶ hoObj E => (sheafPullback f).map φ ≫ α := by
  have := quasicategory_dgAlgebra k
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (toBase k H)) (x := η.left) (Over.w η)
  obtain ⟨-, -, -, X', Y', a, f', p, -, -, -, hp, hsq, w, -⟩ := h.exists_fibreSquare hη hs
  obtain ⟨N, θ, hθ, -⟩ := LanglandsTheory.exists_couniversal_pushed (h.hasPointwisePushforward hη) hp
    hsq w (Tori.unitSheaf Z)
  obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
  have hN := isRepresentationClass_of_values hη hs (h.hasComoduleValues hη hs θ hθ)
    fun q hq => h.homologyVanishes_functions hη hs hθ hq
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (hE.unique hη hN)
  refine ⟨(sheafPullback f).map i.hom ≫ θ, fun M => ?_⟩
  exact (congrArg Function.Bijective (funext fun φ => (congrArg (· ≫ θ)
    ((sheafPullback f).map_comp φ i.hom)).trans (Category.assoc _ _ _))).mp
      ((hθ M).comp i.homToEquiv.bijective)

end MainEquivalence

end
