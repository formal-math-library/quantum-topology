import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Grassmannian
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.Model
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.GenericLifts
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SmoothRoots
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes
import Canon.Lemmas.SatakeTheory.Values.RationalPoints

/-!
# Generic lifts to the Grassmannian

Isomorphisms of points of the Beilinson–Drinfeld Grassmannian over a field come from isomorphisms
over subalgebras, up to the sign of the root.  So points over domains lift generically or not at all
along the map of the Grassmannians of a map of groups.

## Main results

* `MainEquivalence.exists_chainHom_of_injective`: maps of chains descend along injective maps.
* `MainEquivalence.exists_smooth_grassmannianHom`: maps of roots exist smooth locally.
* `MainEquivalence.liftsGenerically_grassmannianRoots`: morphisms to the Grassmannian.
* `MainEquivalence.liftsGenerically_grassmannianMap`, `liftsGenerically_grassmannianFibreMap`: the
  maps of Grassmannians along a map of groups.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  FactorisationOperation

namespace MainEquivalence

variable {k : Type u} [Field k]

section Grassmannian

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {n : ℕ}

omit [IsAlgClosed k] in
/-- Composites of maps of chains that respect the trivialisations respect them. -/
theorem respectsFrames_comp {A B C : RootedGrassmannianPoint k H X n}
    {f : ChainPoint.Hom A.point.chain B.point.chain}
    {g : ChainPoint.Hom B.point.chain C.point.chain}
    {hf : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)}
    {hg : g.operation = eqToHom (B.operation_eq.trans C.operation_eq.symm)}
    (h₁ : FrameMaps.RespectsFrames f hf) (h₂ : FrameMaps.RespectsFrames g hg)
    {h : ChainPoint.Hom A.point.chain C.point.chain} (e : h = f.comp g) :
    ∃ hh : h.operation = eqToHom (A.operation_eq.trans C.operation_eq.symm),
      FrameMaps.RespectsFrames h hh := by
  subst e
  refine ⟨(congrArg₂ (· ≫ ·) hf hg).trans (eqToHom_trans _ _), ?_⟩
  refine (congrArg (C.frame ≫ ·) (ChainPoint.pushTorsor_comp f g
    (start_le_lift A.isHecke B.isHecke A.not_precedes _)
    (start_le_lift B.isHecke C.isHecke B.not_precedes _) _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.frame) ?_)
  exact ChainPoint.functionsTestHom_comp _ _ _ rfl

/-- **Maps of chains that respect the trivialisations descend along injective maps**, from a point
whose end bundle has a section. -/
theorem exists_chainHom_of_injective {A B C : RootedGrassmannianPoint k H X n}
    (s : ChainMoves.Disc A.point.chain (FrameMaps.endAround A) ⟶
      (A.point.chain.torsor (FrameMaps.endAround A)).tot)
    (hs : s ≫ (A.point.chain.torsor (FrameMaps.endAround A)).proj = 𝟙 _) (χ : A ⟶ C) (ψ : B ⟶ C)
    (hψ : Function.Injective ψ.hom.chain.map.hom)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : g ≫ ψ.hom.chain.map = χ.hom.chain.map) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain, f.map = g ∧
      ∃ ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm),
        FrameMaps.RespectsFrames f ho := by
  have hp (i : Label B.point.chain.operation) : B.point.chain.points i =
      testHom g ≫ A.point.chain.points
        (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := by
    obtain ⟨i, -, rfl⟩ := (UnitLocus.le_lift_eqToHom _ ψ.operation_eq B.isHecke
      C.isHecke).2.2.2 (Set.mem_univ i)
    refine eq_of_testHom_comp_eq_of_injective ψ.hom.chain.map hψ
      ((ψ.hom.chain.points_eq i).symm.trans ((χ.hom.chain.points_eq i).trans ?_))
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, hg, ← labelMap_comp, ψ.operation_eq,
      χ.operation_eq, eqToHom_trans]
  obtain ⟨T, hT⟩ := FrameMaps.exists_finset_exists_chainHom A B g hp s hs
  have h₁ := hT A C (𝟙 A : A ⟶ A).hom.chain (𝟙 A : A ⟶ A).operation_eq
    (FrameMaps.respectsFrames_hom (𝟙 A)) ψ.hom.chain ψ.operation_eq (FrameMaps.respectsFrames_hom ψ)
    χ.hom.chain.map (hg.trans (Category.id_comp _).symm)
  have h₂ := hT A B (𝟙 A : A ⟶ A).hom.chain (𝟙 A : A ⟶ A).operation_eq
    (FrameMaps.respectsFrames_hom (𝟙 A)) (𝟙 B : B ⟶ B).hom.chain (𝟙 B : B ⟶ B).operation_eq
    (FrameMaps.respectsFrames_hom (𝟙 B)) g ((Category.comp_id g).trans (Category.id_comp g).symm)
  exact h₂.2 fun t ht => hψ ((h₁.1 ⟨χ.hom.chain, rfl, χ.operation_eq,
    FrameMaps.respectsFrames_hom χ⟩ t ht).trans (map_zero _).symm)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {E : ClassicalPrestack k} (Φ : E.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X n).toBasedCategory)

include hH in
/-- **Maps of points with roots exist smooth locally** over maps of chains that respect the
trivialisations. -/
theorem exists_smooth_grassmannianHom {a : (grassmannianGerbe k H X n).obj} {c : E.obj}
    (f : ChainPoint.Hom a.obj.point.chain (Φ.obj c).obj.point.chain)
    (ho : f.operation = eqToHom (a.obj.operation_eq.trans (Φ.obj c).obj.operation_eq.symm))
    (hf : FrameMaps.RespectsFrames f ho) (p : PrimeSpectrum (E.p.obj c)) :
    ∃ (z : E.obj) (m : c ⟶ z) (l : a ⟶ Φ.obj z),
      (grassmannianGerbe k H X n).p.map l = f.map ≫ (grassmannianGerbe k H X n).p.map (Φ.map m) ∧
        (E.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (E.p.map m).hom.toRingHom) := by
  have hs (b : (grassmannianGerbe k H X n).obj) :
      Subsingleton (RootSet b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact SatakeTheory.LocalHecke.subsingleton_rootSet fun a _ b _ =>
      Subsingleton.elim (α := Fin 1) a b
  have := hs a
  obtain ⟨z, m, l, hl, hm, hp⟩ := SatakeTheory.exists_smooth_rootMap hH
    (Φ.toFunctor ⋙ RootedGrassmannianPoint.toRooted k H X n) (eqToIso Φ.w.symm)
    (fun z => Grassmannian.nonempty_rootSet (Φ.obj z).obj) (fun z => hs _) c p (A := a.obj.point) f
  obtain ⟨h₁, h₂⟩ := respectsFrames_comp hf (FrameMaps.respectsFrames_hom (Φ.map m).hom) hl
  exact ⟨z, m, ObjectProperty.homMk ⟨l, h₁, h₂⟩, congrArg ChainPoint.Hom.map hl, hm, hp⟩

include hH in
/-- **Points over domains lift generically or not at all** along morphisms to the Grassmannian from
prestacks whose points over fields have models of finite type. -/
theorem liftsGenerically_grassmannianRoots (hE : ∀ y : E.obj, IsField (E.p.obj y) →
    ∃ (c x : E.obj) (φ : c ⟶ x) (_ : y ⟶ x), Algebra.FiniteType k (E.p.obj c) ∧
      IsField (E.p.obj x) ∧ Function.Injective (E.p.map φ).hom) : LiftsGenerically Φ := by
  refine liftsGenerically_of_exists_smooth Φ hE fun a hd hf => ?_
  obtain ⟨a', μ, hd', hf', hμ, -, s, hs⟩ := exists_cover_with_section a hd hf
  refine ⟨a', μ, hd', hf', hμ, fun c x φ χ g hφ hg p => ?_⟩
  obtain ⟨f, rfl, ho, hfr⟩ := exists_chainHom_of_injective s hs χ.hom (Φ.map φ).hom hφ g hg
  exact exists_smooth_grassmannianHom hH Φ f ho hfr p

end Grassmannian

variable {H₁ H₂ : Type u} [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)

include hH₁

/-- **Points of the Grassmannian lift generically or not at all** along a map of groups. -/
theorem liftsGenerically_grassmannianMap (n : ℕ) :
    LiftsGenerically (grassmannianMap (X := X) hφ n hH₂) :=
  liftsGenerically_grassmannianRoots hH₂ _ (exists_model_grassmannianRoots hH₁)

/-- **Points of the affine Grassmannian lift generically or not at all** along a map of groups. -/
theorem liftsGenerically_grassmannianFibreMap (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    LiftsGenerically (grassmannianFibreMap hφ hH₂ x) := fun a hd hf hfin => by
  refine (liftsGenerically_grassmannianRoots hH₂ ((grassmannianFibreMap hφ hH₂ x).comp
    (grassmannianGerbeAt.inclusion x)) (exists_model_grassmannianFibre hH₁ x) a.obj hd hf
    (SatakeTheory.hasFiniteRationalFibres_obj (grassmannianGerbeAt.inclusion x) (fun _ _ _ h => h.map
      (RootedGrassmannianPoint.IsAt x).fullyFaithfulι.preimageIso) hfin)).imp
    (fun h b φ hb hφ e he => ⟨fun ν => (h b.obj φ.hom hb hφ e he).false ν.hom⟩) ?_
  rintro ⟨c, n, h⟩
  exact ⟨c, ObjectProperty.homMk n, h⟩

end MainEquivalence
