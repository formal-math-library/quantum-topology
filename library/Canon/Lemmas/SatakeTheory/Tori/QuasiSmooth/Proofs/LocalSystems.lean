import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Cell
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.LanglandsTheory.IndCohNilp.Proofs.SmoothPointQuasiSmooth
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackAtlas
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.TorusInduction
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.ProductAtlas
import Canon.Lemmas.StatementNotions.RankOneTransform.Proofs.PerfectLocalSystems

/-!
# Quasi-smooth atlases of the local systems of a torus

The stack of a smooth scheme, the derived point with the algebra `k ⊕ k[1]` and the classifying
stack of `𝔾ₘ` have smooth atlases whose algebras stay quasi-smooth in coproducts with quasi-smooth
ones.  So do the local systems of rank one, their product, and those of every torus.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 10.1.

## Main results

* `SatakeTheory.Tori.isPerfectArtinStack_hasQuasiSmoothAtlas_localSystems`: the local systems of a
  torus.
* `SatakeTheory.Tori.isPerfectArtinStack_localSystems`: they form a perfect Artin stack.
* `SatakeTheory.Tori.HasQuasiSmoothAtlas.finiteType_isQuasiSmooth`: the affines smooth over a
  prestack with such an atlas are quasi-smooth.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.CellExtension

section

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- Equivalences keep such atlases. -/
theorem HasQuasiSmoothAtlas.map_of_isEquivalence (h : HasQuasiSmoothAtlas X) (f : X ⟶ Y)
    (hf : InfinityCat.IsEquivalence (Hom.points f)) : HasQuasiSmoothAtlas Y :=
  let ⟨ι, v, hv, hk⟩ := h
  ⟨ι, _, hv.map_of_isEquivalence f hf, fun i => (hk i).of_iso
    (eqToIso (congrArg (fun φ => hoObj (φ.app _ (v i))) (Hom.points_proj f)))⟩

/-- A corepresented prestack has such an atlas when its algebra keeps quasi-smoothness. -/
theorem hasQuasiSmoothAtlas_of_isStronglyInitial {s : X.points _⦋0⦌} (hs : IsStronglyInitial s)
    (hk : KeepsQuasiSmooth (hoObj (X.proj.app _ s))) : HasQuasiSmoothAtlas X := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  refine ⟨PUnit, fun _ => s, ⟨fun _ => isSmoothPoint_of_isHomInitial X hs.isHomInitial,
    fun y P => ⟨PUnit.unit, y, Edge.id y, (hs.nonempty_edge y).some, ?_⟩⟩, fun _ => hk⟩
  rw [show pointMap (animatedAlgebras.piZero k) X.proj (Edge.id y) = 𝟙 _ from
    (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)]
  exact ⟨P, rfl⟩

end

open AlgebraicGeometry LanglandsStatement LanglandsSpectral CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k]

variable (k) in
/-- The discrete ground ring is initial. -/
theorem isStronglyInitial_discreteVertex_ground :
    IsStronglyInitial (discreteVertex (CommAlgCat.of k k)) :=
  Eq.mpr (congrArg IsStronglyInitial (congrArg
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
    (isStronglyInitial_ofAlgebraFunctor_ground k)

variable [CharZero k]

/-- A discrete smooth algebra keeps quasi-smoothness. -/
theorem keepsQuasiSmooth_discreteVertex (R : CommAlgCat.{u} k) [Algebra.Smooth k R] :
    KeepsQuasiSmooth (hoObj (discreteVertex R)) :=
  keepsQuasiSmooth_of_isSmooth (isEquivalence_toAnimated k)
    (isStronglyInitial_discreteVertex_ground k)
    (discreteEdge (CommAlgCat.ofHom (Algebra.ofId k R)))
    (isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 inferInstance))

/-- The algebra `k ⊕ k[1]` keeps quasi-smoothness. -/
theorem keepsQuasiSmooth_resolvedPoint :
    KeepsQuasiSmooth (hoObj (resolvedPoint (squareZeroShift k k k 1))) := by
  let G := groundAlgebra k
  have h₀ : (0 : G.obj.carrier) ∈ G.obj.deg 0 := zero_mem _
  let E := oneCell (B := G) h₀ (map_zero _)
  have hd : E.total.obj.d (oneCellGen h₀ (map_zero _)) = 0 :=
    (d_oneCellGen h₀ (map_zero _)).trans (map_zero _)
  let j := oddClassMap (oneCellGen h₀ (map_zero _)) (oneCellGen_mem h₀ (map_zero _)) hd
  have hj : Function.Bijective j.hom.toAlgHom := by
    have h := (oneCell_isOddCell h₀ (map_zero _)).bijective
    have hc : ∀ r : k, E.incl.hom.toAlgHom (show G.obj.carrier from r) = algebraMap k _ r :=
      E.incl.hom.toAlgHom.commutes
    refine (show ⇑j.hom.toAlgHom = (fun p : G.obj.carrier × G.obj.carrier =>
      E.incl.hom.toAlgHom p.1 + oneCellGen h₀ (map_zero _) * E.incl.hom.toAlgHom p.2) ∘
        fun x : TrivSqZeroExt k k => (x.fst, x.snd) from funext fun x => ?_) ▸
          h.comp ⟨fun x y hxy => TrivSqZeroExt.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy),
            fun p => ⟨p, rfl⟩⟩
    refine (oddClassMap_apply _ _ hd x).trans (congrArg₂ (· + ·) (hc _).symm ?_)
    exact (Algebra.smul_def _ _).trans ((Algebra.commutes _ _).trans
      (congrArg (oneCellGen h₀ (map_zero _) * ·) (hc _).symm))
  have hjb : IsHomologyBijective j := by
    refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
    · obtain ⟨a, rfl⟩ := hj.2 y
      exact ⟨a, 0, hj.1 ((j.hom.map_d a).trans (hy.trans (map_zero _).symm)), by simp⟩
    · obtain ⟨c, rfl⟩ := hj.2 b
      exact ⟨c, hj.1 ((j.hom.map_d c).trans hb)⟩
  have hq := (isHomologyBijective_resolutionProj
    (squareZeroShift_connective k k k zero_le_one)).trans hjb
  have := (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
    (hq.isInvertibleEdge (X := resolvedAlgebra _) (Y := semifreeTotal (B := groundSemifree k) E))
    (toAnimated k))
  exact (keepsQuasiSmooth_of_closed (isEquivalence_toAnimated k) E (fun _ => rfl)
    fun _ => hd).of_iso (@asIso _ _ _ _ _ this)

/-- The classifying stack of a smooth group has such an atlas: the trivial torsor. -/
theorem hasQuasiSmoothAtlas_of_isClassifyingStack {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) : HasQuasiSmoothAtlas Z := by
  refine ⟨PUnit, fun _ => η.left.app _ (trivialTorsor k H),
    ⟨fun _ => isSmoothPoint_trivialTorsor hη, fun y P => ?_⟩, fun _ => ?_⟩
  · obtain ⟨y', e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor (isEquivalence_toAnimated k) hη y
    refine ⟨PUnit.unit, y', e, d, ?_⟩
    have h := ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso (e.map Z.proj)).2 he.2.2)
    exact ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2 P
  · exact (keepsQuasiSmooth_discreteVertex (CommAlgCat.of k k)).of_iso (eqToIso (congrArg hoObj
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)))))

/-- **The affines smooth over a prestack with such an atlas are quasi-smooth**, with `H₀` of finite
type. -/
theorem HasQuasiSmoothAtlas.finiteType_isQuasiSmooth {Y : Prestack k} (hY : HasQuasiSmoothAtlas Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Algebra.FiniteType k (algebraOf ((smoothPoints.algebra Y).app _ y)).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  obtain ⟨ι, v, hv, hk⟩ := hY
  refine LanglandsTheory.KoszulCharts.finiteType_isQuasiSmooth_of_isSmoothPoint hT hv (fun i => ?_)
    (isSmoothPoint_of_mem_smoothPoints y)
  obtain ⟨A, ⟨c⟩, hA⟩ := (hk i).isQuasiSmoothClass
  obtain ⟨x, j, hj⟩ := (isEquivalence_dgPoints_fst hT Y).exists_invertible_edge_to (v i)
  have hx : Y.proj.app _ ((dgPoints.point Y).app _ x) =
      (toAnimated k).app _ (algebraVertex (algebraOf ((dgPoints.algebra Y).app _ x))) :=
    x.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm)
  have := (isInvertibleEdge_iff_isIso_class (j.map Y.proj)).1 (hj.map Y.proj)
  exact ⟨x, j, hj, finiteType_isQuasiSmooth_of_iso hT
    (c.symm ≪≫ (asIso (edgeClass (j.map Y.proj))).symm ≪≫ eqToIso (congrArg SSet.hoObj hx)) hA⟩

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- **Local systems of rank one form a perfect Artin stack with a quasi-smooth atlas.** -/
theorem isPerfectArtinStack_hasQuasiSmoothAtlas_rankOne {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) :
    IsPerfectArtinStack (localSystems X Z) ∧ HasQuasiSmoothAtlas (localSystems X Z) := by
  obtain ⟨S, W, O, θ, Ψ, ⟨_, _, _⟩, ⟨hθ, hcl⟩, ⟨hO, c, hc⟩, hΨ⟩ :=
    FurtherTheory.exists_localSystems_multiplicative_split X hζ
  obtain ⟨x, _, hx⟩ := exists_discrete_isSmoothAtlas_schemeStack hθ hcl
  have hx' : HasQuasiSmoothAtlas W := ⟨_, _, hx, fun _ =>
    (keepsQuasiSmooth_discreteVertex x.R).of_iso (eqToIso (congrArg hoObj x.over))⟩
  exact ⟨(isPerfectArtinStack_prod (isPerfectArtinStack_prod
      (isPerfectArtinStack_of_schemeOnClassicalPoints hθ hcl) hO)
        (isPerfectArtinStack_of_isClassifyingStack hζ)).map_of_isEquivalence Ψ hΨ,
    ((hx'.prod (hasQuasiSmoothAtlas_of_isStronglyInitial hc (keepsQuasiSmooth_resolvedPoint.of_iso
      (eqToIso (congrArg hoObj (hom_app_fst c)))))).prod
        (hasQuasiSmoothAtlas_of_isClassifyingStack hζ)).map_of_isEquivalence Ψ hΨ⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- **Local systems for a torus form a perfect Artin stack with a quasi-smooth atlas.** -/
theorem isPerfectArtinStack_hasQuasiSmoothAtlas_localSystems (hη : IsClassifyingStack k H η)
    {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    IsPerfectArtinStack (localSystems X BG) ∧ HasQuasiSmoothAtlas (localSystems X BG) :=
  let ⟨_, _, _, hζ, _⟩ :=
    exists_classifyingStack_point k (AddMonoidAlgebra k ℤ) (isEquivalence_toAnimated k)
  localSystems_torus_induction X
    (P := fun Y => IsPerfectArtinStack Y ∧ HasQuasiSmoothAtlas Y)
    ⟨isPerfectArtinStack_pointPrestack k, hasQuasiSmoothAtlas_of_isStronglyInitial
      (isStronglyInitial_discreteVertex_ground k)
        (keepsQuasiSmooth_discreteVertex (CommAlgCat.of k k))⟩
    (fun h h' => ⟨isPerfectArtinStack_prod h.1 h'.1, h.2.prod h'.2⟩)
    (fun f hf h => ⟨h.1.map_of_isEquivalence f hf, h.2.map_of_isEquivalence f hf⟩) hζ
    (isPerfectArtinStack_hasQuasiSmoothAtlas_rankOne X hζ) hη e

/-- **Local systems for a torus form a perfect Artin stack.** -/
theorem isPerfectArtinStack_localSystems (hη : IsClassifyingStack k H η) {r : ℕ}
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) : IsPerfectArtinStack (localSystems X BG) :=
  (isPerfectArtinStack_hasQuasiSmoothAtlas_localSystems X hη e).1

end SatakeTheory.Tori

end
