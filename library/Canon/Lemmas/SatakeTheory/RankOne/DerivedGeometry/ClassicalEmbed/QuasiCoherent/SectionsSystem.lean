import Canon.Lemmas.Algebra.Homology.SemifreeResolutionMap
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineSystem

/-!
# The systems of sections and of their semifree resolutions

A complex of modules on a scheme gives a system of complexes on the intersections of affine
opens, its sections, and the semifree resolutions of these form a system mapping to it by
levelwise quasi-isomorphisms, both functorially.

## Main definitions and results

* `AlgebraicGeometry.sectionsSystem`, `AlgebraicGeometry.resolutionSystem`: the systems;
* `AlgebraicGeometry.resolutionSystemπ`, with `quasiIso_resolutionSystemπ`: the comparison.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup

universe u

open CategoryTheory Opposite CochainComplex

noncomputable section

namespace SatakeTheory.RankOne.CochainComplex.SemifreeResolution

open _root_.CochainComplex.SemifreeResolution

variable {R R' R'' : Type u} [Ring R] [Ring R'] [Ring R'']
  {L : CochainComplex (ModuleCat.{u} R) ℤ} {L' : CochainComplex (ModuleCat.{u} R') ℤ}
  {L'' : CochainComplex (ModuleCat.{u} R'') ℤ}

/-- The induced maps of resolutions depend only on the maps of complexes. -/
lemma map_congr {φ φ' : R →+* R'} (hφ : φ = φ') (f : ∀ n, L.X n →ₛₗ[φ] L'.X n)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x))
    (f' : ∀ n, L.X n →ₛₗ[φ'] L'.X n)
    (hf' : ∀ n x, f' (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f' n x))
    (h : ∀ n x, f n x = f' n x) (n : ℤ) (x : Gen L n →₀ R) :
    map φ f hf n x = map φ' f' hf' n x := by
  subst hφ
  obtain rfl : f = f' := funext fun n ↦ LinearMap.ext (h n)
  rfl

/-- Induced maps of resolutions compose, for any composite of the maps of complexes. -/
lemma map_map_eq {φ : R →+* R'} {ψ : R' →+* R''} {χ : R →+* R''} (hχ : χ = ψ.comp φ)
    (f : ∀ n, L.X n →ₛₗ[φ] L'.X n)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x))
    (g : ∀ n, L'.X n →ₛₗ[ψ] L''.X n)
    (hg : ∀ n x, g (n + 1) (L'.d n (n + 1) x) = L''.d n (n + 1) (g n x))
    (e : ∀ n, L.X n →ₛₗ[χ] L''.X n)
    (he : ∀ n x, e (n + 1) (L.d n (n + 1) x) = L''.d n (n + 1) (e n x))
    (h : ∀ n x, g n (f n x) = e n x) (n : ℤ) (x : Gen L n →₀ R) :
    map ψ g hg n (map φ f hf n x) = map χ e he n x := by
  subst hχ
  exact map_comp φ f hf ψ g hg e he h n x

/-- A semilinear map of complexes induces one of resolutions that commutes with all
differentials. -/
lemma map_complex_d (φ : R →+* R') (f : ∀ n, L.X n →ₛₗ[φ] L'.X n)
    (hf : ∀ n x, f (n + 1) (L.d n (n + 1) x) = L'.d n (n + 1) (f n x)) (n m : ℤ)
    (x : Gen L n →₀ R) :
    map φ f hf m ((complex L).d n m x) = (complex L').d n m (map φ f hf n x) := by
  by_cases h : n + 1 = m
  · subst h
    rw [complex_d, complex_d]
    exact (dTot_map φ f hf n x).symm
  · rw [(complex L).shape n m h, (complex L').shape n m h]
    exact map_zero _

end SatakeTheory.RankOne.CochainComplex.SemifreeResolution

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {X : Scheme.{u}}

/-- Restriction of the sections of a complex, as semilinear maps. -/
def sectionsRestrict (K : CochainComplex X.Modules ℤ) {U V : X.Opens} (h : V ≤ U) (n : ℤ) :
    (Scheme.sectionsComplex K U).X n →ₛₗ[(X.presheaf.map (homOfLE h).op).hom]
      (Scheme.sectionsComplex K V).X n where
  toFun x := (K.X n).res h x
  map_add' x y := map_add _ x y
  map_smul' r x := res_smul h r x

lemma sectionsRestrict_d (K : CochainComplex X.Modules ℤ) {U V : X.Opens} (h : V ≤ U) (n m : ℤ)
    (x : (Scheme.sectionsComplex K U).X n) :
    sectionsRestrict K h m ((Scheme.sectionsComplex K U).d n m x) =
      (Scheme.sectionsComplex K V).d n m (sectionsRestrict K h n x) :=
  res_app (K.d n m) h x

/-- The map of sections of a map of complexes, with its linear components. -/
abbrev sectionsMap {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) (U : X.Opens) :
    Scheme.sectionsComplex K U ⟶ Scheme.sectionsComplex L U :=
  ((openModuleSections U).mapHomologicalComplex _).map φ

variable {ι : Type u} (U : ι → X.Opens)

/-- The system of sections of a complex on the intersections. -/
def sectionsSystem : CochainComplex X.Modules ℤ ⥤ AffineSystem U where
  obj K :=
    { obj := fun s ↦ Scheme.sectionsComplex K (s.1.inf U)
      map := fun h n ↦ sectionsRestrict K (inf_le_inf_of_le h) n
      map_d := fun _ n m x ↦ sectionsRestrict_d K _ n m x
      map_id := fun _ _ x ↦ res_self x
      map_comp := fun h h' n x ↦ (res_res (inf_le_inf_of_le h) (inf_le_inf_of_le h') x).symm }
  map φ := ⟨fun s ↦ sectionsMap φ (s.1.inf U), fun h n x ↦ (res_app (φ.f n) _ x).symm⟩

/-- The system of semifree resolutions of the sections of a complex on the intersections. -/
def resolutionSystemObj (K : CochainComplex X.Modules ℤ) : AffineSystem U where
  obj s := SemifreeResolution.complex (Scheme.sectionsComplex K (s.1.inf U))
  map {_ _} h n := SemifreeResolution.map _ (sectionsRestrict K (inf_le_inf_of_le h))
    (fun n x ↦ sectionsRestrict_d K _ n (n + 1) x) n
  map_d _ n m x := CochainComplex.SemifreeResolution.map_complex_d _ _ _ n m x
  map_id _ n x :=
    (CochainComplex.SemifreeResolution.map_congr
      (congrArg CommRingCat.Hom.hom (X.presheaf.map_id _))
      _ _ (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl) (fun _ y ↦ res_self y) n x).trans
      (SemifreeResolution.map_id _ _ (fun _ _ ↦ rfl) n x)
  map_comp {_ _ _} h h' n x :=
    (CochainComplex.SemifreeResolution.map_map_eq
      (congrArg CommRingCat.Hom.hom (X.presheaf.map_comp
        (homOfLE (inf_le_inf_of_le (U := U) h)).op (homOfLE (inf_le_inf_of_le (U := U) h')).op))
      _ _ _ _ _ _ (fun _ y ↦ res_res (inf_le_inf_of_le h) (inf_le_inf_of_le h') y) n x).symm

/-- The map of semifree resolutions of sections of a map of complexes. -/
def resolutionMap {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) (V : X.Opens) :
    SemifreeResolution.complex (Scheme.sectionsComplex K V) ⟶
      SemifreeResolution.complex (Scheme.sectionsComplex L V) where
  f n := ModuleCat.ofHom (SemifreeResolution.map (RingHom.id Γ(X, V))
    (fun n ↦ ((sectionsMap φ V).f n).hom)
    (fun n x ↦ congr($((sectionsMap φ V).comm n (n + 1)) x).symm) n)
  comm' n m _ := by
    ext x
    exact (CochainComplex.SemifreeResolution.map_complex_d _ _ _ n m x).symm

/-- The system of semifree resolutions, as a functor. -/
def resolutionSystem : CochainComplex X.Modules ℤ ⥤ AffineSystem U where
  obj := resolutionSystemObj U
  map {K L} φ := ⟨fun s ↦ resolutionMap φ (s.1.inf U), fun {s t} h n x ↦ by
    let e (m : ℤ) : (Scheme.sectionsComplex K (s.1.inf U)).X m
        →ₛₗ[(X.presheaf.map (homOfLE (inf_le_inf_of_le (U := U) h)).op).hom]
        (Scheme.sectionsComplex L (t.1.inf U)).X m :=
      ((sectionsMap φ (t.1.inf U)).f m).hom.comp (sectionsRestrict K (inf_le_inf_of_le h) m)
    have he (m : ℤ) (y : (Scheme.sectionsComplex K (s.1.inf U)).X m) :
        e (m + 1) ((Scheme.sectionsComplex K (s.1.inf U)).d m (m + 1) y) =
          (Scheme.sectionsComplex L (t.1.inf U)).d m (m + 1) (e m y) :=
      (congrArg ((sectionsMap φ (t.1.inf U)).f (m + 1)) (sectionsRestrict_d K _ m (m + 1) y)).trans
        (congr($((sectionsMap φ (t.1.inf U)).comm m (m + 1)) _)).symm
    refine (CochainComplex.SemifreeResolution.map_map_eq (RingHom.id_comp _).symm _ _ _ _ e he
      (fun _ _ ↦ rfl) n x).trans ?_
    exact (CochainComplex.SemifreeResolution.map_map_eq (RingHom.comp_id _).symm _ _ _ _ e he
      (fun m y ↦ res_app (φ.f m) _ y) n x).symm⟩
  map_id K := AffineSystem.Hom.ext (funext fun s ↦ HomologicalComplex.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      SemifreeResolution.map_id _ _ (fun _ _ ↦ rfl) n x))
  map_comp {K L M} φ ψ := AffineSystem.Hom.ext (funext fun s ↦
    HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (CochainComplex.SemifreeResolution.map_map_eq (RingHom.id_comp _).symm _ _ _ _ _ _
        (fun _ _ ↦ rfl) n x).symm))

/-- The resolutions map to the sections. -/
def resolutionSystemπ : resolutionSystem U ⟶ sectionsSystem U where
  app K := ⟨fun s ↦ SemifreeResolution.π (Scheme.sectionsComplex K (s.1.inf U)), fun _ n x ↦
    SemifreeResolution.fTot_map _ _ _ n x⟩
  naturality _ _ _ := AffineSystem.Hom.ext (funext fun _ ↦ HomologicalComplex.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ SemifreeResolution.fTot_map _ _ _ n x))

/-- The resolutions are quasi-isomorphic to the sections. -/
theorem quasiIso_resolutionSystemπ (K : CochainComplex X.Modules ℤ)
    (s : {s : Finset ι // s.Nonempty}) : QuasiIso (((resolutionSystemπ U).app K).app s) :=
  SemifreeResolution.quasiIso_π _

/-- The resolutions are K-flat. -/
theorem isKFlat_resolutionSystem (K : CochainComplex X.Modules ℤ)
    (s : {s : Finset ι // s.Nonempty}) : ((resolutionSystem U).obj K).obj s |>.IsKFlat :=
  have := SemifreeResolution.isKProjective_complex (Scheme.sectionsComplex K (s.1.inf U))
  isKFlat_of_isKProjective (SemifreeResolution.complex (Scheme.sectionsComplex K (s.1.inf U)))

end SatakeTheory.RankOne.AlgebraicGeometry
