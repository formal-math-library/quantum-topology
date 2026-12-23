import Canon.Lemmas.MainEquivalence.Koszul.Cochains

/-!
# Maps of Koszul complexes on cochains

A map of modules that respects commuting endomorphisms acts on the cohomology of the Koszul complex.
On cochains it acts on the values.

## Main definitions and results

* `Koszul.cohomologyMap`: the map of the cohomology of the cochains.
* `Koszul.homologyEquiv_homologyMap`: homology and cochains are natural.
-/

noncomputable section

open CategoryTheory

universe u v

namespace Koszul

variable {n : ℕ} {A : Type u} [CommRing A] {N N' : ModuleCat.{v} A} {f : Fin n → (N ⟶ N)}
  {f' : Fin n → (N' ⟶ N')} (h : ∀ i j, f i ≫ f j = f j ≫ f i)
  (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) {m l : ℤ} (hl : m + n = l)

include hl in
/-- The coordinates of a cycle. -/
theorem coordinates_iCycles_mem (z : (CochainComplex.koszulComplex n f h).cycles m) :
    coordinates f h m ((CochainComplex.koszulComplex n f h).iCycles m z) ∈
      cocycles (fun i => (f i).hom) l :=
  mem_cocycles.2 ⟨(coordinates_d f h rfl _).symm.trans
    ((congrArg _ (ConcreteCategory.congr_hom (HomologicalComplex.iCycles_d _ _ _) z)).trans
      (map_zero _)), fun _ ht => coordinates_eq_zero f h m _ (hl ▸ ht)⟩

/-- The class of a cycle. -/
theorem homologyEquiv_homologyπ (z : (CochainComplex.koszulComplex n f h).cycles m) :
    homologyEquiv f h hl ((CochainComplex.koszulComplex n f h).homologyπ m z) =
      Submodule.Quotient.mk ⟨_, coordinates_iCycles_mem h hl z⟩ := by
  let K := CochainComplex.koszulComplex n f h
  let S := K.sc' (m - 1) m (m + 1)
  let c := (K.cyclesIsoSc' (m - 1) m (m + 1) (by simp) (by simp)).hom ≫ S.moduleCatCyclesIso.hom
  have h1 : K.homologyπ m ≫ (K.homologyIsoSc' (m - 1) m (m + 1) (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso).hom = c ≫ S.moduleCatLeftHomologyData.π := by
    simp [c, S]
  have h2 : c ≫ S.moduleCatLeftHomologyData.i = K.iCycles m := by
    simp [c, S]
    rfl
  have h3 : (K.homologyIsoSc' (m - 1) m (m + 1) (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso).toLinearEquiv (K.homologyπ m z) = Submodule.Quotient.mk (c z) :=
    ConcreteCategory.congr_hom h1 z
  have h4 {H K₁ K₂ Q : Type v} [AddCommGroup H] [AddCommGroup K₁] [AddCommGroup K₂]
      [AddCommGroup Q] [Module A H] [Module A K₁] [Module A K₂] [Module A Q] {e : H ≃ₗ[A] K₁}
      {a : K₁ ≃ₗ[A] K₂} {b : K₂ ≃ₗ[A] Q} {x y} (hx : e x = y) : (e ≪≫ₗ a ≪≫ₗ b) x = b (a y) :=
    congrArg (fun y => b (a y)) hx
  refine (h4 h3).trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  exact congrArg (coordinates f h m) (ConcreteCategory.congr_hom h2 z)

/-- Maps of modules that respect endomorphisms, on cohomology. -/
def cohomologyMap {R M M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] {g : Fin n → Module.End R M} {g' : Fin n → Module.End R M'} (φ : M →ₗ[R] M')
    (hφ : ∀ i x, φ (g i x) = g' i (φ x)) (l : ℤ) : Cohomology g l →ₗ[R] Cohomology g' l :=
  Submodule.mapQ _ _ ((φ.compLeft _).restrict fun a ha => ⟨(compLeft_deriv hφ a).symm.trans
    ((congrArg _ ha.1).trans (map_zero _)), (compLeft_component φ l a).symm.trans
      (congrArg _ ha.2)⟩) (by
    rintro a ⟨c, hc⟩
    exact ⟨φ.compLeft _ c, (compLeft_deriv hφ c).symm.trans (congrArg _ hc)⟩)

/-- **Homology and cochains are natural.** -/
theorem homologyEquiv_homologyMap (a : N ⟶ N') (ha : ∀ i, f i ≫ a = a ≫ f' i)
    (x : (CochainComplex.koszulComplex n f h).homology m) :
    homologyEquiv f' h' hl
        (HomologicalComplex.homologyMap (CochainComplex.koszulMap h h' a ha) m x) =
      cohomologyMap a.hom (fun i => ConcreteCategory.congr_hom (ha i)) l
        (homologyEquiv f h hl x) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (inferInstance : Epi
    ((CochainComplex.koszulComplex n f h).homologyπ m)) x
  have h1 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (CochainComplex.koszulMap h h' a ha) m) z
  refine (congrArg (homologyEquiv f' h' hl) h1).trans ?_
  refine (homologyEquiv_homologyπ h' hl _).trans ?_
  rw [homologyEquiv_homologyπ h hl z]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun t => ?_))
  have h2 := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (CochainComplex.koszulMap h h' a ha) m) z
  refine (congrFun (congrArg (coordinates f' h' m) h2) t).trans ?_
  exact ConcreteCategory.congr_hom (CochainComplex.koszulMap_proj n f f' h h' a ha m t) _

end Koszul

end
