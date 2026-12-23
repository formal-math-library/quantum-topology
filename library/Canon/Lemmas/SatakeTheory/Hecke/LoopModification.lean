import Canon.ClassicalLanglands.GraphsComplement
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.LineWitness
import Canon.Lemmas.SatakeTheory.Chains.LoopClasses

/-!
# Modifications of the trivial torsor

For `j : U ⟶ Y` an element of the group over `U` translates the restriction to `U` of the trivial
torsor on `Y`.  Two such translations are intertwined by maps of trivial torsors exactly when the
elements lie in one double coset of the elements over `Y`.  Off the origin of the affine line the
coordinate is not in the double coset of the unit of `𝔾_m`.

## Main definitions

* `SatakeTheory.offTranslation j g`: the translation by `g`.

## Main results

* `SatakeTheory.offTranslation_comm_iff`: intertwined translations and double cosets.
* `SatakeTheory.exists_offCoordinate`: an element over the punctured line that is in no double
  coset of elements over the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands

open scoped MonObj

namespace SatakeTheory

section Translation

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {U Y U' Y' : Over (Spec (CommRingCat.of k))}

/-- The trivial torsor on `U`, translated by `g`, as the restriction of that on `Y`. -/
def trivialRestriction (j : U ⟶ Y) (g : U ⟶ G) :
    SchemeTorsor.trivial G U ≅ (SchemeTorsor.trivial G Y).pullback j :=
  ((SchemeTorsor.MapOver.ofPullback (SchemeTorsor.trivial G Y) j).lift (translateMap j g) (𝟙 U)
    (Category.id_comp j)).toIso rfl

theorem trivialRestriction_hom_fst (j : U ⟶ Y) (g : U ⟶ G) :
    (trivialRestriction j g).hom.hom ≫ (SchemeTorsor.trivial G Y).pullbackFst j =
      (translateMap j g).hom :=
  SchemeTorsor.MapOver.lift_hom_fst _ _ _ (Category.id_comp j)

/-- Left translation by `g` of the restriction to `U` of the trivial torsor on `Y`. -/
def offTranslation (j : U ⟶ Y) (g : U ⟶ G) :
    (SchemeTorsor.trivial G Y).pullback j ≅ (SchemeTorsor.trivial G Y).pullback j :=
  (trivialRestriction j 1).symm ≪≫ trivialRestriction j g

theorem trivialRestriction_offTranslation (j : U ⟶ Y) (g : U ⟶ G) :
    (trivialRestriction j 1).hom.hom ≫ (offTranslation j g).hom.hom ≫
        (SchemeTorsor.trivial G Y).pullbackFst j = (translateMap j g).hom := by
  have h := congrArg (fun f => f.hom ≫ (SchemeTorsor.trivial G Y).pullbackFst j)
    ((trivialRestriction (G := G) j 1).hom_inv_id_assoc (trivialRestriction j g).hom)
  exact (Category.assoc _ _ _).symm.trans (h.trans (trivialRestriction_hom_fst j g))

/-- **Maps of trivial torsors over a map of bases intertwine two translations exactly when their
elements lie in one double coset.** -/
theorem offTranslation_comm_iff {j : U ⟶ Y} {j' : U' ⟶ Y'} {f : Y' ⟶ Y} {r : U' ⟶ U}
    (w : r ≫ j = j' ≫ f) (g : U ⟶ G) (g' : U' ⟶ G) (a b : Y' ⟶ G) :
    (offTranslation j' g').hom.hom ≫ (SchemeTorsor.trivial G Y').pullbackFst j' ≫
          (translateMap f b).hom =
        ((translateMap f a).restrict r w).hom ≫ (offTranslation j g).hom.hom ≫
          (SchemeTorsor.trivial G Y).pullbackFst j ↔
      (j' ≫ b) * g' = (r ≫ g) * (j' ≫ a) := by
  have hr : (trivialRestriction j' 1).hom.hom ≫ ((translateMap f a).restrict r w).hom =
      (translateMap r (j' ≫ a)).hom ≫ (trivialRestriction j 1).hom.hom := by
    refine ((SchemeTorsor.trivial G Y).isPullback_pullbackFst j).hom_ext ?_ ?_
    · rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_fst, Category.assoc,
        trivialRestriction_hom_fst, ← Category.assoc, trivialRestriction_hom_fst,
        translateMap_comp_eq_iff w, MonObj.comp_one, one_mul, mul_one]
    · rw [Category.assoc, SchemeTorsor.MapOver.restrict_hom_proj, Category.assoc,
        SchemeTorsor.Hom.hom_proj, SchemeTorsor.Hom.hom_proj_assoc]
      exact (translateMap r (j' ≫ a)).isPullback.w.symm
  have : IsIso (trivialRestriction (G := G) j' 1).hom.hom :=
    ⟨(trivialRestriction j' 1).inv.hom,
      congrArg SchemeTorsor.Hom.hom (trivialRestriction j' 1).hom_inv_id,
      congrArg SchemeTorsor.Hom.hom (trivialRestriction j' 1).inv_hom_id⟩
  rw [← cancel_epi (trivialRestriction (G := G) j' 1).hom.hom, reassoc_of% hr,
    trivialRestriction_offTranslation]
  rw [← Category.assoc (offTranslation j' g').hom.hom, ← Category.assoc,
    trivialRestriction_offTranslation]
  exact translateMap_comp_eq_iff w g' b _ g

end Translation

section Line

open BeilinsonDrinfeldLineWitness BeilinsonDrinfeld

/-- The origin of the affine line, as a tuple with one member. -/
abbrev lineOriginTuple : PUnit.{1} → (point ⟶ line) :=
  fun _ => evalPoint 0

theorem graphsComplementOpens_lineOriginTuple :
    graphsComplementOpens lineOriginTuple = offGraphs originTuple := by
  rw [offGraphs, show coord originTuple = lineOriginTuple from funext fun _ => coord_tuple _ _]
  congr!

/-- The punctured line maps to the complement of the graph of the origin. -/
theorem exists_puncture_lift : ∃ l : mult ⟶ graphsComplement lineOriginTuple,
    l ≫ graphsComplementι lineOriginTuple = puncture ≫ atPoint line := by
  have h : Set.range (puncture ≫ atPoint line).left ⊆
      Set.range (graphsComplementι lineOriginTuple).left := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨_, graphsComplementOpens_lineOriginTuple ▸ mem_offGraphs_originTuple.2 ⟨z, ?_⟩⟩, rfl⟩
    exact (congrArg (fun g : mult ⟶ line => g.left z)
      (show (puncture ≫ atPoint line) ≫ fst line point = puncture by simp [atPoint])).symm
  exact ⟨Over.homMk (IsOpenImmersion.lift _ _ h)
    ((IsOpenImmersion.lift_fac_assoc _ _ h _).trans (Over.w _)),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h)⟩

/-- **Off the origin of the affine line the coordinate is an element of `𝔾_m` that is in no double
coset of elements over the line.** -/
theorem exists_offCoordinate : ∃ t : graphsComplement lineOriginTuple ⟶ mult,
    ∀ a b : line ⊗ point ⟶ mult,
      (graphsComplementι lineOriginTuple ≫ b) * t ≠ graphsComplementι lineOriginTuple ≫ a := by
  have h : Set.range ((graphsComplementι lineOriginTuple).left ≫ (fst line point).left) ⊆
      Set.range puncture.left := by
    rintro _ ⟨z, rfl⟩
    exact mem_offGraphs_originTuple.1 (graphsComplementOpens_lineOriginTuple ▸ z.2)
  let t : graphsComplement lineOriginTuple ⟶ mult := Over.homMk (IsOpenImmersion.lift _ _ h) (by
    rw [← Over.w puncture, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w, Over.w])
  have ht : t ≫ puncture = graphsComplementι lineOriginTuple ≫ fst line point :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h)
  refine ⟨t, fun a b hab => inv_mult_ne_id ?_⟩
  obtain ⟨l, hl⟩ := exists_puncture_lift
  have : Mono puncture.left := inferInstance
  have : Mono puncture := Over.mono_of_mono_left _
  have hlt : l ≫ t = 𝟙 mult := by
    rw [← cancel_mono puncture, Category.assoc, ht, reassoc_of% hl, Category.id_comp]
    simp [atPoint]
  obtain ⟨p, hp⟩ := exists_eq_toUnit_comp (atPoint line ≫ (b⁻¹ * a))
  have hid : 𝟙 mult = toUnit mult ≫ p := by
    have h1 := l ≫= (eq_inv_mul_of_mul_eq hab)
    rw [hlt, ← GrpObj.comp_inv, ← MonObj.comp_mul, reassoc_of% hl, hp] at h1
    simpa [← Category.assoc, toUnit_unique (puncture ≫ toUnit line) (toUnit mult)] using h1
  have hp1 : p = 1 := by
    have h2 := (1 : 𝟙_ _ ⟶ mult) ≫= hid
    simpa [← Category.assoc, toUnit_unique ((1 : 𝟙_ _ ⟶ mult) ≫ toUnit mult) (𝟙 _)] using h2.symm
  rw [hid, hp1, MonObj.comp_one, inv_one]

end Line

end SatakeTheory

end
