import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.LanglandsTheory.RepresentationObject.TripleEdges
import Canon.Lemmas.MainEquivalence.Reducible.HorizontalIdeals
import Canon.MainEquivalence.LeviLevel

/-!
# Local systems with values in an open part

Let `Z` be a prestack with an open part `U`, the complement of the zeros of a family of ideals.  On
an integral scheme `X` of finite type over an algebraically closed field a local system with values
in `Z` whose value at one point lies in `U` has all its values in `U`: the local systems with values
in `U` are the fibre product of those with values in `Z` and of `U`.

## Main results

* `SatakeTheory.MainEquivalence.PointIdeals.isPullback_localSystemsMap`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry
  LanglandsStatement LanglandsTheory.TripleEdges SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence.PointIdeals

/-- A vertex of the triples over a simplicial set comes from the triples over a vertex. -/
theorem exists_comp_triplesMap_eq {S K : SSet.{u}} (N : Over S) (σ : K ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom) :
    ∃ (t : Δ[0] ⟶ K)
      (w : Δ[0] ⟶ pullback (pullback.snd (t ≫ σ) (arrowSource S) ≫ arrowTarget S) N.hom),
      w ≫ triplesMap N t σ = v := by
  let t := v ≫ pullback.fst _ _ ≫ pullback.fst σ (arrowSource S)
  have h : 𝟙 _ ≫ t ≫ σ = (v ≫ pullback.fst _ _ ≫ pullback.snd σ (arrowSource S)) ≫
      arrowSource S := by
    simp only [t, Category.id_comp, Category.assoc, pullback.condition]
  refine ⟨t, pullback.lift (pullback.lift (𝟙 _) _ h) (v ≫ pullback.snd _ _) ?_,
    pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_⟩
  · rw [pullback.lift_snd_assoc]
    simp only [Category.assoc, ← pullback.condition]
  · simp only [triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact Category.id_comp _
  · simp only [triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      pullback.lift_snd]
  · simp only [triplesMap, Category.assoc, pullback.lift_snd]

/-- A point of a left fibration with the constant arrow is pushed forward along every arrow. -/
theorem exists_edge_constantTriple {S : SSet.{u}} {N : Over S} (hN : SSet.leftFibrations N.hom)
    {s : (Δ[0] : SSet.{u}) ⟶ S} {z : (Δ[0] : SSet.{u}) ⟶ N.left} (hz : z ≫ N.hom = s)
    (v : (Δ[0] : SSet.{u}) ⟶ pullback (pullback.snd s (arrowSource S) ≫ arrowTarget S) N.hom) :
    ∃ w : (Δ[0] : SSet.{u}) ⟶ pullback (pullback.snd s (arrowSource S) ≫ arrowTarget S) N.hom,
      Nonempty (SSet.Edge (SSet.yonedaEquiv (pullback.lift (𝟙 _) z
        ((Category.id_comp s).trans hz.symm) ≫ constantTriple N s)) (SSet.yonedaEquiv w)) ∧
      w ≫ pullback.fst _ _ = v ≫ pullback.fst _ _ := by
  obtain ⟨a, ha, y, hy, rfl⟩ := exists_tripleVertex_eq N s v
  let ε : SSet.Edge (S.δ 1 (SSet.yonedaEquiv a)) (S.δ 0 (SSet.yonedaEquiv a)) :=
    SSet.Edge.mk (SSet.yonedaEquiv a) rfl rfl
  obtain ⟨_, d, -, hd⟩ := SSet.leftFibrations.exists_edge_lift (q := N.hom) hN
    (SSet.yonedaEquiv z) (ε.ofEq (by
      rw [← yonedaEquiv_δ_comp, ha, ← hz, SSet.yonedaEquiv_comp]) rfl)
  let e : Δ[1] ⟶ N.left := SSet.yonedaEquiv.symm d.edge
  have he : e ≫ N.hom = a := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hd]
    rfl)
  have he₁ : SSet.stdSimplex.δ 1 ≫ e = z := SSet.yonedaEquiv.injective (by
    rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, d.src_eq])
  let t : Δ[2] ⟶ S := SSet.stdSimplex.σ 0 ≫ a
  have h₀ : SSet.stdSimplex.δ 0 ≫ t = a :=
    CosimplicialObject.δ_comp_σ_self_assoc SSet.stdSimplex (i := (0 : Fin 2)) a
  have h₁ : SSet.stdSimplex.δ 1 ≫ t = a :=
    CosimplicialObject.δ_comp_σ_succ_assoc SSet.stdSimplex (i := (0 : Fin 2)) a
  have h₂ : SSet.stdSimplex.δ 2 ≫ t = SSet.stdSimplex.isTerminalObj₀.from _ ≫ s := by
    rw [← ha, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by
      fin_cases i <;> rfl))
  have hs : ∀ i : Fin 2, SSet.stdSimplex.δ i ≫ SSet.stdSimplex.δ 2 ≫ t = s := fun i => by
    rw [h₂, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
      Category.id_comp]
  have hy' : (SSet.stdSimplex.δ 0 ≫ e) ≫ N.hom = SSet.stdSimplex.δ 0 ≫ a := by
    rw [Category.assoc, he]
  let c := triangleEdge N s t (by rw [h₁, ha]) e (he.trans h₀.symm)
  refine ⟨tripleVertex N s a ha _ hy', ⟨SSet.Edge.mk (SSet.yonedaEquiv c) ?_ ?_⟩, ?_⟩
  · rw [← yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv ((δ_one_triangleEdge rfl (hs 1) z he₁
      (hz.trans (hs 0).symm)).trans (constantTriple_eq N z hz _ h₂ (hs 1) _))
  · rw [← yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv (δ_zero_triangleEdge h₁ ha _ rfl hy')
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsIntegral X.left] [LocallyOfFiniteType X.hom] {Z : Prestack k}
  {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hJ : ∀ ⦃v w : Z.points _⦋0⦌⦄ (e : SSet.Edge v w),
    (J v).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J w)
include hJ

/-- A local system that misses a closed part at one point of `X` misses it everywhere. -/
theorem ideal_eq_top_of_constantTriple {s : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (m : (arrowsOut (schemeDeRham X).obj).obj (Over.mk s) ⟶ Z.obj)
    {z : (Δ[0] : SSet.{u + 1}) ⟶ (schemeDeRham X).obj.left}
    (hz : z ≫ (schemeDeRham X).obj.hom = s)
    (h : J (m.left.app (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift (𝟙 _) z
      ((Category.id_comp s).trans hz.symm) ≫ constantTriple (schemeDeRham X).obj s))) = ⊤)
    (v : (Δ[0] : SSet.{u + 1}) ⟶ ((arrowsOut (schemeDeRham X).obj).obj (Over.mk s)).left) :
    J (m.left.app (op ⦋0⦌) (SSet.yonedaEquiv v)) = ⊤ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨w, ⟨e⟩, hw⟩ := exists_edge_constantTriple (schemeDeRham X).property hz v
  have key : J (m.left.app (op ⦋0⦌) (SSet.yonedaEquiv w)) = ⊤ := by
    rw [← hJ (e.map m.left), h, Ideal.map_top]
  obtain ⟨s, rfl⟩ : ∃ s₀, s = SSet.const s₀ := ⟨SSet.yonedaEquiv s,
    (SSet.yonedaEquiv.symm_apply_apply s).symm.trans (SSet.yonedaEquiv_symm_zero _)⟩
  refine ideal_eq_top_of_eq_top (IsPullback.of_hasPullback (LeftLocalization.sliceEnd s)
    (schemeDeRham X).obj.hom) (LeftLocalization.leftFibrations_sliceEnd s) (p := m.left ≫ Z.proj)
    (pullback.condition.trans (Over.w m).symm) (J := fun v => J (m.left.app _ v))
    (fun _ _ e => hJ (e.map m.left)) ?_ key
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  exact congrArg SSet.yonedaEquiv hw

omit [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom] hJ in
/-- The value at a point of a simplex of local systems. -/
theorem evaluationAt_app (x : Prestack.point k ⟶ schemeDeRham X) {n : SimplexCategoryᵒᵖ}
    (σ : MappingSimplex (schemeDeRham X).obj Z.obj n) :
    (Prestack.Hom.points (evaluationAt x Z)).app n σ =
      mappingFibration.evalSimplex σ (σ.base ≫ x.hom.left)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w x.hom)).trans
          (Category.comp_id _))) := by
  let L := (LanglandsStatement.localSystems X Z).obj
  let τ : L.left.obj n := σ
  let l : L.left ⟶ pullback L.hom (schemeDeRham X).obj.hom :=
    pullback.lift (𝟙 L.left) (L.hom ≫ x.hom.left) ((Category.id_comp _).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w x.hom)).trans
        (Category.comp_id _))).symm)
  have h₁ : l ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have h₂ : l ≫ pullback.snd _ _ = L.hom ≫ x.hom.left := pullback.lift_snd _ _ _
  refine mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom (l.app n τ)) ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) τ
  · refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) τ).trans
      (SSet.yonedaEquiv_comp σ.base x.hom.left).symm

omit [IsAlgClosed k] [IsIntegral X.left] [LocallyOfFiniteType X.hom] hJ in
/-- The value at a point of a face of a simplex of local systems. -/
theorem evaluationAt_restrict (x : Prestack.point k ⟶ schemeDeRham X) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (σ : MappingSimplex (schemeDeRham X).obj Z.obj n) :
    (Prestack.Hom.points (evaluationAt x Z)).app m (σ.restrict θ) =
      Z.points.map θ ((Prestack.Hom.points (evaluationAt x Z)).app n σ) := by
  have e := ConcreteCategory.congr_hom ((Prestack.Hom.points (evaluationAt x Z)).naturality θ) σ
  exact e

/-- A simplex of local systems whose value at `x` misses a closed part misses it everywhere. -/
theorem ideal_eq_top_of_evaluationAt (x : Prestack.point k ⟶ schemeDeRham X)
    {n : SimplexCategoryᵒᵖ} (σ : MappingSimplex (schemeDeRham X).obj Z.obj n)
    (h : ∀ θ : n ⟶ op ⦋0⦌, J (Z.points.map θ
      ((Prestack.Hom.points (evaluationAt x Z)).app n σ)) = ⊤)
    (v : ((arrowsOut (schemeDeRham X).obj).obj (Over.mk σ.base)).left _⦋0⦌) :
    J (σ.map.left.app (op ⦋0⦌) v) = ⊤ := by
  obtain ⟨t, w, hw⟩ :=
    exists_comp_triplesMap_eq (schemeDeRham X).obj σ.base (SSet.yonedaEquiv.symm v)
  obtain ⟨θ, rfl⟩ : ∃ θ : n ⟶ op ⦋0⦌, t = SSet.stdSimplex.map θ.unop :=
    ⟨(SSet.stdSimplex.objEquiv (SSet.yonedaEquiv t)).op, SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)).symm⟩
  obtain rfl : (SSet.yonedaEquiv (w ≫ triplesMap (schemeDeRham X).obj _ σ.base)) = v := by
    rw [hw, Equiv.apply_symm_apply]
  have hz : ((σ.restrict θ).base ≫ x.hom.left) ≫ (schemeDeRham X).obj.hom =
      (σ.restrict θ).base :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w x.hom)).trans (Category.comp_id _))
  have e : mappingFibration.evalSimplex (σ.restrict θ) _ hz =
      Z.points.map θ ((Prestack.Hom.points (evaluationAt x Z)).app n σ) :=
    (evaluationAt_app x (σ.restrict θ)).symm.trans (evaluationAt_restrict x θ σ)
  have key := ideal_eq_top_of_constantTriple hJ (σ.restrict θ).map hz
    (Eq.mp (congrArg (fun y => J y = ⊤) (e.symm.trans ((congrArg SSet.yonedaEquiv
      (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _)))) (h θ)) w
  have e' : σ.map.left.app (op ⦋0⦌)
      (SSet.yonedaEquiv (w ≫ triplesMap (schemeDeRham X).obj _ σ.base)) =
        (σ.restrict θ).map.left.app (op ⦋0⦌) (SSet.yonedaEquiv w) :=
    congrArg (σ.map.left.app (op ⦋0⦌)) (SSet.yonedaEquiv_comp _ _)
  rw [e']
  exact key

/-- **Horizontal sections do not jump.**  For an open part of a prestack, the complement of the
zeros of a family of ideals, a local system on an integral scheme has all its values in it as soon
as it has one of them in it. -/
theorem isPullback_localSystemsMap {P : Set (Z.points _⦋0⦌)}
    (hP : ∀ y z, SSet.Edge y z → y ∈ P → z ∈ P) (hPJ : ∀ z, z ∈ P ↔ J z = ⊤)
    (x : Prestack.point k ⟶ schemeDeRham X) :
    IsPullback (Prestack.Hom.points (localSystemsMap X (Prestack.subprestackMap Z hP)))
      (Prestack.Hom.points (evaluationAt x (Prestack.subprestack Z hP)))
      (Prestack.Hom.points (evaluationAt x Z))
      (Prestack.Hom.points (Prestack.subprestackMap Z hP)) := by
  have hc := MainEquivalence.localSystemsMap_comp_evaluationAt x (Prestack.subprestackMap Z hP)
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun f => (Prestack.Hom.points f).app n) hc, ?_, ?_⟩
  · rintro ⟨b, f⟩ ⟨b', f'⟩ ⟨h, -⟩
    obtain rfl : b = b' := congrArg Sigma.fst h
    have h' : f ≫ (Prestack.subprestackMap Z hP).hom = f' ≫ (Prestack.subprestackMap Z hP).hom :=
      eq_of_heq (Sigma.mk.inj h).2
    have : Mono (Prestack.subprestackMap Z hP).hom.left :=
      inferInstanceAs (Mono (InfinityCat.fullSubcomplex Z.points P).ι)
    exact congrArg _ (Over.OverMorphism.ext ((cancel_mono (Prestack.subprestackMap Z hP).hom.left).1
      (congrArg CommaMorphism.left h')))
  · intro σ y h
    have hσ : ∀ v, (MappingSimplex.map σ).left.app (op ⦋0⦌) v ∈ P := fun v =>
      (hPJ _).2 (ideal_eq_top_of_evaluationAt hJ x σ (fun θ => (hPJ _).1 (by
        rw [h]
        exact (vertex_mem_fullSubcomplex_iff _).1
          ((Prestack.subprestack Z hP).points.map θ y).2)) v)
    have hr := range_le_fullSubcomplex (MappingSimplex.map σ).left hσ
    let τ : MappingSimplex (schemeDeRham X).obj (Prestack.subprestack Z hP).obj n :=
      ⟨MappingSimplex.base σ, Over.homMk (SSet.Subcomplex.lift (MappingSimplex.map σ).left hr)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.proj)
          (SSet.Subcomplex.lift_ι _ hr)).trans (Over.w (MappingSimplex.map σ))))⟩
    have hτ :
        (Prestack.Hom.points (localSystemsMap X (Prestack.subprestackMap Z hP))).app n τ = σ :=
      congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (SSet.Subcomplex.lift_ι _ hr))
    have e := ConcreteCategory.congr_hom (congrArg (fun f => (Prestack.Hom.points f).app n) hc) τ
    exact ⟨τ, hτ, Subtype.ext (e.symm.trans
      ((congrArg ((Prestack.Hom.points (evaluationAt x Z)).app n) hτ).trans h))⟩

end SatakeTheory.MainEquivalence.PointIdeals

end
