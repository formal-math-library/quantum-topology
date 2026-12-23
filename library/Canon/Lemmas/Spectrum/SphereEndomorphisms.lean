import Canon.AlgebraicTopology.Spectrum.StableHomotopyCategory
import Canon.Lemmas.Spectrum.SphereMaps
import Canon.Lemmas.StableHomotopy.LocalizationTools

/-!
# The endomorphisms of the sphere spectrum

The morphisms from the sphere spectrum to a spectrum `Z` in the stable homotopy category are the
homotopy classes of maps, and the endomorphisms of the sphere spectrum are the integers, with
composition as multiplication.

## Main results

* `CoordinateFree.sphereSpectrum.bijective_map_toStableHomotopyCategory`
* `CoordinateFree.sphereSpectrum.degree`: the degree of a map.
* `CoordinateFree.sphereSpectrum.nonempty_end_mulEquiv`: the endomorphisms are the integers.
-/

universe u v

open CategoryTheory OnePoint Topology Module
open scoped unitInterval Topology.Homotopy
open DeltaGeneratedQuillen (piMap loopMap piMap_comp piMap_id piMap_zpow)
open CoordinateFree.Spectrum (toHomotopyCategory toStableHomotopyCategory weakEquivalenceClasses
  IsWeakEquivalence HomotopyCategory StableHomotopyCategory)

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The homotopy groups of a level, on the homotopy category of spectra. -/
def Spectrum.levelPi {A : IndexingSet U} (V : A) (k : ℕ) :
    HomotopyCategory.{u, v} A ⥤ Type v :=
  CategoryTheory.Quotient.lift _
    { obj := fun X => π_ k (X.obj.space V) (X.obj.base V)
      map := fun f => TypeCat.ofHom (piMap (f.hom.map V) (f.hom.map_base V) k)
      map_id := fun X => by
        ext c
        exact congrFun (piMap_id _ rfl k) c
      map_comp := fun f g => by
        ext c
        exact (congrFun (piMap_comp (f.hom.map V) (g.hom.map V) (f.hom.map_base V)
          (g.hom.map_base V) ((f ≫ g).hom.map_base V) k) c).symm }
    fun X Y f g ⟨H⟩ => by
      ext c
      induction c using Quotient.inductionOn with
      | h p =>
        exact GenLoop.homotopyClass_eq_iff.2 ⟨{
          toFun := fun q => H.map V (q.1, p q.2)
          continuous_toFun :=
            (H.map V).continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
          map_zero_left := fun y => H.map_zero V (p y)
          map_one_left := fun y => H.map_one V (p y)
          prop' := fun t y hy => (congrArg (fun x => H.map V (t, x)) (p.2 y hy)).trans
            ((H.map_base V t).trans ((congrArg (f.hom.map V) (p.2 y hy)).trans
              (f.hom.map_base V)).symm) }⟩

theorem Spectrum.isInvertedBy_levelPi {A : IndexingSet U} (V : A) (k : ℕ) :
    (weakEquivalenceClasses.{u, v} A).IsInvertedBy (levelPi V k) := fun X Y f hf => by
  obtain ⟨hf⟩ := hf
  rename_i X Y f
  refine (isIso_iff_bijective _).2 ?_
  have key (y : Y.obj.space V) (h : f.hom.map V (X.obj.base V) = y) :
      Function.Bijective (piMap (f.hom.map V) h k) := by
    subst h
    exact hf V k _
  exact key _ (f.hom.map_base V)

namespace sphereSpectrum

variable {V : (IndexingSet.univ : IndexingSet U)} {d : ℕ} {ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞}

variable (U) in
/-- A universe has a sphere of positive dimension. -/
theorem exists_isCollapse [IsUniverse U] :
    ∃ (V : (IndexingSet.univ : IndexingSet U)) (d : ℕ) (ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞),
      GenLoop.IsCollapse ℓ := by
  obtain ⟨V, hV⟩ := IndexingSet.exists_lt (zeroLevel U)
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ V.1 = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hV.ne (Submodule.finrank_eq_zero.1 h).symm
  obtain ⟨ℓ, hℓ, -⟩ := GenLoop.exists_isCollapse_onePoint hd
  exact ⟨V, d, ℓ, hℓ⟩

/-- The morphisms from the sphere spectrum to `Z` in the stable homotopy category are the homotopy
classes of maps. -/
theorem bijective_map_toStableHomotopyCategory [IsUniverse U]
    (Z : HomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)) :
    Function.Bijective fun f : (toHomotopyCategory _).obj (sphereSpectrum IndexingSet.univ) ⟶ Z =>
      (toStableHomotopyCategory _).map f := by
  obtain ⟨V, d, ℓ, hℓ⟩ := exists_isCollapse U
  let W := weakEquivalenceClasses.{u, u} (IndexingSet.univ : IndexingSet U)
  let F₀ := Spectrum.levelPi.{u, u} V (d + 1)
  let F := Localization.Construction.lift F₀ (Spectrum.isInvertedBy_levelPi V (d + 1))
  let S := (toHomotopyCategory _).obj (sphereSpectrum (IndexingSet.univ : IndexingSet U))
  have hF {X Y : HomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)} (f : X ⟶ Y)
      (x : F₀.obj X) : F.map (W.Q.map f) x = F₀.map f x := by
    have h := Functor.congr_hom (Localization.Construction.fac F₀
      (Spectrum.isInvertedBy_levelPi V (d + 1))) f
    exact congrArg (fun g : F₀.obj X ⟶ F₀.obj Y => g x)
      (h.trans ((Category.id_comp _).trans (Category.comp_id _)))
  have hex (X : HomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)) (x : F₀.obj X) :
      ∃ f : S ⟶ X, F₀.map f (unitClass ℓ) = x := by
    obtain ⟨f, hf⟩ := exists_piMap_eq (Z := X.as) hℓ x
    exact ⟨(toHomotopyCategory _).map f, hf⟩
  have hinj {X : HomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)} {f g : S ⟶ X}
      (h : F₀.map f (unitClass ℓ) = F₀.map g (unitClass ℓ)) : f = g := by
    obtain ⟨f, rfl⟩ := Quot.exists_rep f
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    exact CategoryTheory.Quotient.sound _ ((homotopic_iff_piMap_eq hℓ f g).2 h)
  choose c hc using hex
  have hθ : Function.Bijective fun x : F₀.obj Z => W.Q.map (c Z x) :=
    Localization.Construction.bijective_of_corepresents W F S (unitClass ℓ)
      (fun X x => W.Q.map (c X x))
      (fun X Y f x => (W.Q.map_comp _ _).symm.trans (congrArg W.Q.map (hinj
        ((F₀.map_comp_apply (c X x) f _).trans ((congrArg (F₀.map f) (hc X x)).trans
          ((hF f x).symm.trans (hc Y _).symm))))))
      ((congrArg W.Q.map (hinj ((hc S _).trans (F₀.map_id_apply _ _).symm))).trans (W.Q.map_id S))
      (fun X x => (hF (c X x) _).trans (hc X x)) Z
  have hf (f : S ⟶ Z) : c Z (F₀.map f (unitClass ℓ)) = f := hinj (hc Z _)
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · rw [← hf f, ← hf g]
    exact congrArg (c Z) (hθ.injective ((congrArg W.Q.map (hf f)).trans
      (h.trans (congrArg W.Q.map (hf g)).symm)))
  · obtain ⟨x, hx⟩ := hθ.surjective φ
    exact ⟨c Z x, hx⟩

variable [IsUniverse U]

/-- The degree of a map from the sphere spectrum to itself. -/
def degree (hℓ : GenLoop.IsCollapse ℓ)
    (f : sphereSpectrum (IndexingSet.univ : IndexingSet U) ⟶ sphereSpectrum IndexingSet.univ) : ℤ :=
  (Equiv.ofBijective _ (bijective_zpow_sphereUnit V hℓ)).symm
    (piMap (f.hom.map V) (f.hom.map_base V) (d + 1) (unitClass ℓ))

variable (hℓ : GenLoop.IsCollapse ℓ)
  (f g : sphereSpectrum (IndexingSet.univ : IndexingSet U) ⟶ sphereSpectrum IndexingSet.univ)

theorem unitClass_zpow_degree :
    unitClass ℓ ^ degree hℓ f =
      piMap (f.hom.map V) (f.hom.map_base V) (d + 1) (unitClass ℓ) :=
  (Equiv.ofBijective _ (bijective_zpow_sphereUnit V hℓ)).apply_symm_apply _

variable {f} in
theorem degree_eq_iff {n : ℤ} : degree hℓ f = n ↔
    piMap (f.hom.map V) (f.hom.map_base V) (d + 1) (unitClass ℓ) = unitClass ℓ ^ n := by
  rw [← unitClass_zpow_degree hℓ]
  exact (bijective_zpow_sphereUnit V hℓ).injective.eq_iff.symm

/-- Maps are homotopic when they have the same degree. -/
theorem degree_eq_degree_iff :
    degree hℓ f = degree hℓ g ↔ Spectrum.homotopic IndexingSet.univ f g := by
  rw [degree_eq_iff, unitClass_zpow_degree, homotopic_iff_piMap_eq hℓ]

theorem degree_id : degree hℓ (𝟙 (sphereSpectrum (IndexingSet.univ : IndexingSet U))) = 1 := by
  rw [degree_eq_iff, zpow_one]
  exact congrFun (piMap_id _ rfl (d + 1)) _

theorem degree_comp : degree hℓ (f ≫ g) = degree hℓ f * degree hℓ g := by
  rw [degree_eq_iff, mul_comm, zpow_mul, unitClass_zpow_degree]
  refine (congrFun (piMap_comp (f.hom.map V) (g.hom.map V) (f.hom.map_base V) (g.hom.map_base V)
    ((f ≫ g).hom.map_base V) (d + 1)) _).symm.trans ?_
  exact (congrArg (piMap (g.hom.map V) _ (d + 1)) (unitClass_zpow_degree hℓ f).symm).trans
    (piMap_zpow (g.hom.map V) _ d _ _)

theorem exists_degree_eq (n : ℤ) : ∃ f, degree hℓ f = n := by
  obtain ⟨f, hf⟩ := exists_piMap_eq hℓ (unitClass ℓ ^ n)
  exact ⟨f, (degree_eq_iff hℓ).2 hf⟩

/-- **The endomorphisms of the sphere spectrum** in the stable homotopy category are the integers,
with composition as multiplication. -/
theorem nonempty_end_mulEquiv :
    Nonempty (ℤ ≃* End ((toHomotopyCategory _ ⋙ toStableHomotopyCategory _).obj
      (sphereSpectrum (IndexingSet.univ : IndexingSet U)))) := by
  obtain ⟨V, d, ℓ, hℓ⟩ := exists_isCollapse U
  let F := toHomotopyCategory.{u, u} (IndexingSet.univ : IndexingSet U)
  choose f hf using exists_degree_eq hℓ
  have hF {g g' : sphereSpectrum (IndexingSet.univ : IndexingSet U) ⟶ sphereSpectrum _} :
      F.map g = F.map g' ↔ degree hℓ g = degree hℓ g' := by
    refine ⟨fun h => ?_, fun h =>
      CategoryTheory.Quotient.sound _ ((degree_eq_degree_iff hℓ g g').1 h)⟩
    rw [degree_eq_iff, unitClass_zpow_degree]
    exact congrArg (fun q => (Spectrum.levelPi.{u, u} V (d + 1)).map q (unitClass ℓ)) h
  have hS := bijective_map_toStableHomotopyCategory
    (F.obj (sphereSpectrum (IndexingSet.univ : IndexingSet U)))
  refine ⟨.mk' (.ofBijective (fun n => (toStableHomotopyCategory _).map (F.map (f n)))
    ⟨fun n m h => ?_, fun φ => ?_⟩) fun n m => ?_⟩
  · rw [← hf n, ← hf m]
    exact hF.1 (hS.injective h)
  · obtain ⟨g, rfl⟩ := hS.surjective φ
    obtain ⟨g, rfl⟩ := Quot.exists_rep g
    exact ⟨degree hℓ g, congrArg (toStableHomotopyCategory _).map (hF.2 (hf _))⟩
  · refine (congrArg (toStableHomotopyCategory _).map ((hF.2 ?_).trans
      (F.map_comp (f m) (f n)))).trans ((toStableHomotopyCategory _).map_comp _ _)
    rw [degree_comp, hf, hf, hf, mul_comm]

end sphereSpectrum

end CoordinateFree

end
