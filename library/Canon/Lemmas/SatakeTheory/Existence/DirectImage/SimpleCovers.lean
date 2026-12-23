import Canon.Lemmas.ClassicalLanglands.DModule.IsoAway
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitOpen
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyExchange
import Canon.Lemmas.SatakeCategory.SimpleIso

/-!
# Simple D-modules and open covers

A quasi-coherent D-module is simple when it is zero or simple on each member of an open cover and
does not vanish where two members meet on which it does not vanish. Simple modules that agree on
an open subscheme where they are not zero are isomorphic. So a module is determined by what it is on
the members of such a cover.

## Main results

* `SatakeTheory.isSimpleDModule_of_restrictDModules_cover`
* `SatakeTheory.nonempty_iso_of_restrictDModules_iso`
* `SatakeTheory.nonempty_iso_of_restrictDModules_cover`
-/

noncomputable section

universe t u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake Opposite

open scoped ZeroObject

namespace SatakeTheory

section Cover

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {ι : Type t}
  {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (j i).left]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A module isomorphic to a simple one is simple. -/
theorem isSimpleDModule_of_iso (e : M ≅ N) (hM : IsSimpleDModule M) : IsSimpleDModule N := by
  obtain ⟨hq, _⟩ := hM
  have hN := (isQuasicoherentDModule X).prop_of_iso e hq
  exact ⟨hN, Simple.of_iso ((isQuasicoherentDModule X).isoMk (X := ⟨N, hN⟩) (Y := ⟨M, hq⟩) e.symm)⟩

/-- The restriction of a module vanishes where the module does. -/
theorem isZeroOn_of_iso_restrictDModules {U : Over (Spec (CommRingCat.of k))} {j : U ⟶ X}
    [IsOpenImmersion j.left] {K : SheafOfModules.{u} (differentialOperatorSheaf U)}
    (φ : (restrictDModules j).obj M ≅ K) {W : X.left.Opens} (h : IsZeroOn M W) :
    IsZeroOn K (j.left ⁻¹ᵁ W) :=
  fun O hO => subsingleton_of_forall_eq 0 fun s => by
    have hs : φ.hom.val.app (op O) (φ.inv.val.app (op O) s) = s :=
      congr(($(φ.inv_hom_id)).val.app (op O) s)
    have := h (j.left ''ᵁ O) ((j.left.image_mono hO).trans (j.left.image_preimage_le W))
    rw [← hs, show φ.inv.val.app (op O) s = 0 from
      @Subsingleton.elim (dSections M (j.left ''ᵁ O)) this _ _]
    exact map_zero (φ.hom.val.app (op O)).hom

/-- Modules that agree on an open subscheme vanish on the same opens inside it. -/
theorem isZeroOn_of_restrictDModules_iso {U : Over (Spec (CommRingCat.of k))} {j : U ⟶ X}
    [IsOpenImmersion j.left] (φ : (restrictDModules j).obj M ≅ (restrictDModules j).obj N)
    {W : X.left.Opens} (hW : W ≤ j.left.opensRange) (h : IsZeroOn N W) : IsZeroOn M W :=
  fun O hO => subsingleton_of_forall_eq 0 fun s => by
    obtain ⟨O', rfl⟩ : ∃ O', O = j.left ''ᵁ O' := ⟨j.left ⁻¹ᵁ O, by
      rw [j.left.image_preimage_eq_opensRange_inf, inf_eq_right.2 (hO.trans hW)]⟩
    have hs : φ.inv.val.app (op O') (φ.hom.val.app (op O') s) = s :=
      congr(($(φ.hom_inv_id)).val.app (op O') s)
    have := h _ hO
    rw [← hs, show φ.hom.val.app (op O') s = 0 from
      @Subsingleton.elim (dSections N (j.left ''ᵁ O')) this _ _]
    exact map_zero (φ.inv.val.app (op O')).hom

/-- **Simplicity is local**, if the module does not vanish where members of the cover meet. -/
theorem isSimpleDModule_of_restrictDModules_cover (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    (hM : isQuasicoherentDModule X M)
    (hs : ∀ i, ¬ IsZero ((restrictDModules (j i)).obj M) →
      IsSimpleDModule ((restrictDModules (j i)).obj M))
    (hm : ∀ i i', ¬ IsZero ((restrictDModules (j i)).obj M) →
      ¬ IsZero ((restrictDModules (j i')).obj M) →
        ¬ IsZeroOn M ((j i).left.opensRange ⊓ (j i').left.opensRange))
    (hne : ∃ i, ¬ IsZero ((restrictDModules (j i)).obj M)) : IsSimpleDModule M := by
  obtain ⟨i₀, h₀⟩ := hne
  refine ⟨hM, ⟨fun {K} f _ => ⟨fun _ h => h₀ ?_, fun hf => ?_⟩⟩⟩
  · refine (restrictDModules (j i₀)).map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
    exact congrArg (·.hom) ((IsIso.inv_hom_id f).symm.trans
      ((congrArg (inv f ≫ ·) h).trans comp_zero))
  have : Mono f.hom := inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map f))
  have hi (i) (hK : ¬ IsZero ((restrictDModules (j i)).obj K.obj)) :
      IsIso ((restrictDModules (j i)).map f.hom) := by
    have hne : (restrictDModules (j i)).map f.hom ≠ 0 := fun h =>
      hK (IsZero.of_mono_eq_zero _ h)
    obtain ⟨hq, _⟩ := hs i fun h => hne (h.eq_of_tgt _ _)
    let g : (⟨_, isQuasicoherentDModule_restrictDModules (j i) K.property⟩ : DModule (V i)) ⟶
        ⟨_, hq⟩ := ObjectProperty.homMk ((restrictDModules (j i)).map f.hom)
    have : Mono ((isQuasicoherentDModule (V i)).ι.map g) :=
      inferInstanceAs (Mono ((restrictDModules (j i)).map f.hom))
    have : Mono g := (isQuasicoherentDModule (V i)).ι.mono_of_mono_map this
    have : IsIso g := isIso_of_mono_of_nonzero fun h => hne congr(($h).hom)
    exact inferInstanceAs (IsIso ((isQuasicoherentDModule (V i)).ι.map g))
  have hz {K L : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : K ⟶ L) {i}
      (hK : IsZero ((restrictDModules (j i)).obj K))
      (hL : IsZero ((restrictDModules (j i)).obj L)) :
      IsIso ((restrictDModules (j i)).map g) := by
    rw [hK.eq_of_src ((restrictDModules (j i)).map g) (hK.iso hL).hom]
    infer_instance
  obtain ⟨i₁, h₁⟩ : ∃ i, ¬ IsZero ((restrictDModules (j i)).obj K.obj) := by
    by_contra! h
    have : IsIso (0 : K.obj ⟶ 0) := isIso_of_restrictDModules_cover j hcov _ fun i =>
      hz _ (h i) ((restrictDModules (j i)).map_isZero (isZero_zero _))
    exact hf (ObjectProperty.hom_ext _
      (((isZero_zero _).of_iso (asIso (0 : K.obj ⟶ 0))).eq_of_src _ _))
  suffices h : IsIso f.hom by
    have : IsIso ((isQuasicoherentDModule X).ι.map f) := h
    exact isIso_of_fully_faithful (isQuasicoherentDModule X).ι f
  refine isIso_of_restrictDModules_cover j hcov f.hom fun i => ?_
  by_contra hn
  have hK : IsZero ((restrictDModules (j i)).obj K.obj) := by
    by_contra hK
    exact hn (hi i hK)
  have := hi i₁ h₁
  refine hm i i₁ (fun h => hn (hz _ hK h)) (fun h => h₁ (h.of_iso (asIso
    ((restrictDModules (j i₁)).map f.hom)))) fun W hW => subsingleton_of_forall_eq 0 fun s => ?_
  obtain ⟨W', rfl⟩ : ∃ W', W = (j i₁).left ''ᵁ W' := ⟨(j i₁).left ⁻¹ᵁ W, by
    rw [(j i₁).left.image_preimage_eq_opensRange_inf, inf_eq_right.2 (hW.trans inf_le_right)]⟩
  let g := (restrictDModules (j i₁)).map f.hom
  have hg : g.val.app (op W') ((inv g).val.app (op W') s) = s :=
    congr(($(IsIso.inv_hom_id g)).val.app (op W') s)
  rw [← hg, (isZero_restrictDModules_iff (j i) K.obj).1 hK _ (hW.trans inf_le_left)
    ((inv g).val.app (op W') s)]
  exact map_zero (f.hom.val.app (op ((j i₁).left ''ᵁ W'))).hom

end Cover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Simple modules that agree on an open subscheme are isomorphic**, if they do not vanish
there. -/
theorem nonempty_iso_of_restrictDModules_iso {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X)
    [IsOpenImmersion j.left] (hM : IsSimpleDModule M) (hN : IsSimpleDModule N)
    (h : ¬ IsZero ((restrictDModules j).obj M))
    (φ : (restrictDModules j).obj M ≅ (restrictDModules j).obj N) : Nonempty (M ≅ N) := by
  obtain ⟨hMq, _⟩ := hM
  obtain ⟨hNq, _⟩ := hN
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) j.left.opensRange
  have := isIso_overFunctor_map_unit j rfl M
  have := isIso_overFunctor_map_unit j rfl N
  obtain ⟨e⟩ := nonempty_iso_of_over_iso (A := ⟨M, hMq⟩) (B := ⟨N, hNq⟩)
    (fun U hU => isCompact_inf_of_smooth hU j.left.opensRange)
    (fun hz => h ((isZero_restrictDModules_iff j M).2 fun U hU s => by
      have := (SheafOfModules.isZero_over_iff M).1 hz U hU
      exact Subsingleton.elim _ _))
    (asIso (F.map ((restrictDModulesAdjunction j).unit.app M)) ≪≫
      F.mapIso ((pushforwardDModules j).mapIso φ) ≪≫
        (asIso (F.map ((restrictDModulesAdjunction j).unit.app N))).symm)
  exact ⟨(isQuasicoherentDModule X).ι.mapIso e⟩

variable {ι : Type t} {V : ι → Over (Spec (CommRingCat.of k))} (j : ∀ i, V i ⟶ X)
  [∀ i, IsOpenImmersion (j i).left]

/-- **A module that is simple or zero on the members of a cover is determined by what it is
there**, if it does not vanish where members of the cover meet. -/
theorem nonempty_iso_of_restrictDModules_cover (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    (hs : ∀ i, ¬ IsZero ((restrictDModules (j i)).obj M) →
      IsSimpleDModule ((restrictDModules (j i)).obj M))
    (hm : ∀ i i', ¬ IsZero ((restrictDModules (j i)).obj M) →
      ¬ IsZero ((restrictDModules (j i')).obj M) →
        ¬ IsZeroOn M ((j i).left.opensRange ⊓ (j i').left.opensRange))
    (hne : ∃ i, ¬ IsZero ((restrictDModules (j i)).obj M))
    (e : ∀ i, Nonempty ((restrictDModules (j i)).obj M ≅ (restrictDModules (j i)).obj N)) :
    IsSimpleDModule M ∧ Nonempty (M ≅ N) := by
  have h := isSimpleDModule_of_restrictDModules_cover j hcov hM hs hm hne
  have hz (i) : IsZero ((restrictDModules (j i)).obj N) ↔ IsZero ((restrictDModules (j i)).obj M) :=
    ⟨fun h => h.of_iso (e i).some, fun h => h.of_iso (e i).some.symm⟩
  obtain ⟨i, hi⟩ := hne
  refine ⟨h, nonempty_iso_of_restrictDModules_iso (j i) h
    (isSimpleDModule_of_restrictDModules_cover j hcov hN (fun i hi => ?_) (fun i i' hi hi' h => ?_)
      ⟨i, (hz i).not.2 hi⟩) hi (e i).some⟩
  · exact isSimpleDModule_of_iso (e i).some (hs i ((hz i).not.1 hi))
  · refine hm i i' ((hz i).not.1 hi) ((hz i').not.1 hi') ?_
    exact isZeroOn_of_restrictDModules_iso (e i).some inf_le_left h

end SatakeTheory

end
