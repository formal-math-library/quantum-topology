import Canon.Lemmas.LanglandsStatement.RankOne.TimesGmFrames
import Canon.MainEquivalence.LinePrestack

/-!
# The free point of the prestack of lines

Over each algebra the prestack of lines has the free module of rank one.  Its automorphisms are the
units, and every invertible module is free over the localisations at suitable elements.

## Main results

* `LanglandsStatement.freeLine`: the free module over each algebra.
* `LanglandsStatement.autFreeLineEquiv`: its automorphisms.
* `LanglandsStatement.exists_smooth_reach_freeLine`: it reaches every point.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral AlgebraicGeometry
  LanglandsStatement.RankOne

noncomputable section

namespace LanglandsStatement

namespace LinePoint

variable {k : Type u} [CommRing k]

variable (R : CommAlgCat.{u} k)

/-- The free module of rank one. -/
def free : LinePoint k :=
  ⟨R, ModuleCat.of R R, inferInstanceAs (Module.Invertible R R)⟩

variable {R} in
/-- An endomorphism of the free module as a function. -/
def value (g : free R ⟶ free R) : R → R :=
  Hom.map g

variable {R} in
/-- The values of an endomorphism of the free module over the identity. -/
theorem value_eq_mul {g : free R ⟶ free R} (hg : (forget k).map g = 𝟙 R) (x : R) :
    value g x = x * value g 1 := by
  refine (congrArg (value g) (mul_one x).symm).trans
    ((Hom.map g).map_smulₛₗ (x : R) (1 : R) |>.trans ?_)
  exact congrArg (fun f : R ⟶ R => f.hom x * value g 1) hg

/-- A unit as an automorphism of the free module. -/
def unitHom (r : Rˣ) : {g : free R ⟶ free R // (forget k).map g = 𝟙 R} :=
  ⟨{ base := 𝟙 R
     map :=
      { toFun := fun x : R => x * (r : R)
        map_add' := fun x y : R => add_mul x y (r : R)
        map_smul' := fun s x : R => mul_assoc s x (r : R) }
     span_range := top_unique fun (x : R) _ => Submodule.subset_span
      ⟨(x * (r⁻¹ : Rˣ) : R), r.inv_mul_cancel_right x⟩ }, rfl⟩

/-- The automorphisms of the free module are the units. -/
theorem bijective_unitHom : Function.Bijective (unitHom R) := by
  refine ⟨fun r s h => Units.ext ?_, fun ⟨g, hg⟩ => ?_⟩
  · exact (one_mul (r : R)).symm.trans ((congrArg (fun g : {g : free R ⟶ free R //
      (forget k).map g = 𝟙 R} => value g.1 1) h).trans (one_mul (s : R)))
  · have h : (1 : R) ∈ Ideal.span {value g 1} := by
      have h₁ : Submodule.span R (Set.range (value g)) ≤ Ideal.span {value g 1} :=
        Submodule.span_le.2 (by
          rintro _ ⟨x, rfl⟩
          exact Ideal.mem_span_singleton'.2 ⟨x, (value_eq_mul hg x).symm⟩)
      exact h₁ ((Hom.span_range g).ge trivial)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨⟨value g 1, y, (mul_comm _ _).trans hy, hy⟩,
      Subtype.ext (Hom.ext_apply hg.symm fun x => (value_eq_mul hg x).symm)⟩

/-- The units of a ring are the automorphisms of its free module. -/
def unitEquiv : {g : free R ⟶ free R // (forget k).map g = 𝟙 R} ≃ Rˣ :=
  (Equiv.ofBijective _ (bijective_unitHom R)).symm

/-- The automorphism of a unit has that unit. -/
theorem unitEquiv_unitHom (r : Rˣ) : unitEquiv R (unitHom R r) = r :=
  (Equiv.ofBijective _ (bijective_unitHom R)).symm_apply_apply r

/-- The unit of an automorphism is its value at one. -/
theorem coe_unitEquiv (g : {g : free R ⟶ free R // (forget k).map g = 𝟙 R}) :
    (unitEquiv R g : R) = value g.1 1 := by
  obtain ⟨r, rfl⟩ := (bijective_unitHom R).2 g
  exact (congrArg Units.val (unitEquiv_unitHom R r)).trans (one_mul (r : R)).symm

variable {R} in
/-- The units of the automorphisms are natural. -/
theorem unitEquiv_natural {S : CommAlgCat.{u} k} {f : free R ⟶ free S}
    (hf : ∀ x : R, (show S from Hom.map f x) = (Hom.base f).hom x)
    (g : {g : free R ⟶ free R // (forget k).map g = 𝟙 R})
    (g' : {g : free S ⟶ free S // (forget k).map g = 𝟙 S}) (h : f ≫ g'.1 = g.1 ≫ f) :
    unitEquiv S g' = Units.map (Hom.base f).hom.toRingHom.toMonoidHom (unitEquiv R g) := by
  refine Units.ext ((coe_unitEquiv S g').trans ?_)
  refine Eq.trans ?_ (congrArg (Hom.base f).hom (coe_unitEquiv R g).symm)
  refine Eq.trans (congrArg (value g'.1) ?_) ((congrArg (fun j : free R ⟶ free S =>
    (show S from Hom.map j (1 : R))) h).trans (hf _))
  exact ((hf 1).trans (map_one (Hom.base f).hom)).symm

variable {R} in
/-- The map from the free module given by a frame. -/
def frameHom {M : LinePoint k} (e : M.module ≃ₗ[M.base] M.base) : free M.base ⟶ M where
  base := 𝟙 M.base
  map := { e.symm.toLinearMap with map_smul' := e.symm.map_smul }
  span_range := top_unique fun y _ => Submodule.subset_span ⟨e y, e.symm_apply_apply y⟩

/-- Every invertible module becomes free over localisations at elements off a given prime. -/
theorem exists_away_free (M : LinePoint k) (p : PrimeSpectrum M.base) :
    ∃ (N : LinePoint k) (m : M ⟶ N), Nonempty (free N.base ⟶ N) ∧
      m.base.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap m.base.hom.toRingHom) := by
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization M.base M.module
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ s, t ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (top_unique (hs.ge.trans (Ideal.span_le.2 h)))
  let N : LinePoint k := ⟨CommAlgCat.of k (Localization.Away t),
    ModuleCat.of _ (LocalizedModule.Away t M.module),
    inferInstanceAs (Module.Invertible (Localization.Away t) (LocalizedModule.Away t M.module))⟩
  let m : M ⟶ N :=
    { base := CommAlgCat.ofHom (IsScalarTower.toAlgHom k M.base (Localization.Away t))
      map :=
        { toFun := LocalizedModule.mkLinearMap (.powers t) M.module
          map_add' := map_add _
          map_smul' := fun r x => (map_smul _ r x).trans
            (algebraMap_smul (Localization.Away t) r _).symm }
      span_range := top_unique fun y _ => by
        induction y using LocalizedModule.induction_on with
        | h x r =>
          have h : LocalizedModule.mk x r = Localization.mk (1 : M.base) r •
              LocalizedModule.mkLinearMap (.powers t) M.module x := by
            rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
          rw [h]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩) }
  have := hfree t ht
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := Localization.Away t)
    (M := LocalizedModule.Away t M.module)).1 this
  exact ⟨N, m, ⟨frameHom (M := N) e⟩, (show (algebraMap M.base (Localization.Away t)).Smooth from
      RingHom.Smooth.holdsForLocalizationAway (Localization.Away t) t),
    (PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).ge htp⟩

end LinePoint

variable (k : CommRingCat.{u})

/-- The free module of rank one over each algebra. -/
def freeLine : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory :=
  (StackLine.trivial (ClassicalPrestack.base k)).toLines

variable {k}

/-- The automorphisms of the free module are the points of the multiplicative group. -/
def autFreeLineEquiv (R : (ClassicalPrestack.base k).obj) :
    {g : (freeLine k).obj R ⟶ (freeLine k).obj R // (linePrestack k).p.map g = 𝟙 _} ≃
      ((Scheme.schemePoints k).obj (gmSpec k)).obj ((ClassicalPrestack.base k).p.obj R) :=
  (LinePoint.unitEquiv R).trans (gmPointsEquiv R).symm

/-- The units of the automorphisms of the free module are natural. -/
theorem autFreeLineEquiv_natural {R S : (ClassicalPrestack.base k).obj} (f : R ⟶ S)
    (g : (freeLine k).obj R ⟶ (freeLine k).obj R) (hg : (linePrestack k).p.map g = 𝟙 _)
    (g' : (freeLine k).obj S ⟶ (freeLine k).obj S) (hg' : (linePrestack k).p.map g' = 𝟙 _)
    (h : (freeLine k).map f ≫ g' = g ≫ (freeLine k).map f) :
    autFreeLineEquiv S ⟨g', hg'⟩ = ((Scheme.schemePoints k).obj (gmSpec k)).map
      ((ClassicalPrestack.base k).p.map f) (autFreeLineEquiv R ⟨g, hg⟩) := by
  refine (gmPointsEquiv S).injective (((gmPointsEquiv S).apply_symm_apply _).trans ?_)
  refine Eq.trans (LinePoint.unitEquiv_natural (f := (freeLine k).map f) (fun _ => rfl) ⟨g, hg⟩
    ⟨g', hg'⟩ h) ?_
  refine Eq.trans ?_ (gmPointsEquiv_map _ _).symm
  exact congrArg _ ((gmPointsEquiv R).apply_symm_apply _).symm

/-- Every invertible module receives, over localisations, a morphism from the free one. -/
theorem exists_smooth_reach_freeLine (x : (linePrestack k).obj)
    (p : PrimeSpectrum ((linePrestack k).p.obj x)) :
    ∃ (R : (ClassicalPrestack.base k).obj) (b : (linePrestack k).obj) (m : x ⟶ b),
      Nonempty ((freeLine k).obj R ⟶ b) ∧ ((linePrestack k).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((linePrestack k).p.map m).hom.toRingHom) := by
  obtain ⟨b, m, h, hm, hp⟩ := LinePoint.exists_away_free x p
  exact ⟨b.base, b, m, h, hm, hp⟩

end LanglandsStatement

end
