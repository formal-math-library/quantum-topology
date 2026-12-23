import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.Manifold.Link.MeridianClasses
import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClosedCochainLoops
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# Linking numbers as integral cocycles

On the complement of a link in the three-sphere each component has an integral one-cocycle whose
value on a smooth loop in space is the linking number with the component. Together they identify
the first homology of the complement with the free group on the components.

## Main definitions

* `Canon.Link.linkingCocycle`
* `Canon.Link.linkingEquiv`

## Main results

* `Canon.Link.evalChain_linkingCocycle_boundary`
* `Canon.Link.linkingCocycle_pathSimplex_eq_linkingNumber`
* `Canon.Link.linkingEquiv_cycleClass`
-/

noncomputable section

open CategoryTheory Set
open scoped unitInterval Real Manifold

namespace Canon.Link

variable (L : Link)

local instance : PathConnectedSpace ↥(L.sphereImage)ᶜ := L.pathConnectedSpace_compl_sphereImage

/-- The base point at infinity. -/
def farPoint : ↥(L.sphereImage)ᶜ := ⟨SphereThree.northPole, L.northPole_notMem_sphereImage⟩

/-- The angles of the components on the abelianised group at a point. -/
def abelianAngles (x : ↥(L.sphereImage)ᶜ) :
    AbelianizedFundamentalGroup ↥(L.sphereImage)ᶜ x →+ (Fin L.numComponents → ℤ) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (L.angleHom x))

/-- On the class of a based loop these are its angles. -/
theorem abelianAngles_abelianizedClass (x : ↥(L.sphereImage)ᶜ)
    (γ : FundamentalGroup ↥(L.sphereImage)ᶜ x) :
    L.abelianAngles x (abelianizedClass γ) = (L.angleHom x γ).toAdd := rfl

/-- The angles of a chain whose edges are closed up at the base point. -/
def chainAngles :
    singularChains ↥(L.sphereImage)ᶜ 1 →+ (Fin L.numComponents → ℤ) :=
  (L.abelianAngles L.farPoint).comp (Hurewicz.fromChains L.farPoint).hom.toAddMonoidHom

/-- The cocycle of a component: the turns of its solid angle along an edge closed up at the base
point. -/
def linkingCocycle (i : Fin L.numComponents) (s : SingularSimplex ↥(L.sphereImage)ᶜ 1) : ℤ :=
  L.chainAngles s.toChain i

/-- Evaluated on a chain the cocycles give its angles. -/
theorem evalChain_linkingCocycle (i : Fin L.numComponents)
    (z : singularChains ↥(L.sphereImage)ᶜ 1) :
    evalChain (L.linkingCocycle i) z = L.chainAngles z i :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (g := (Pi.evalAddMonoidHom (fun _ : Fin L.numComponents => ℤ) i).comp L.chainAngles)
    fun s => evalChain_toChain _ s) z

/-- The cocycles vanish on boundaries. -/
theorem evalChain_linkingCocycle_boundary (i : Fin L.numComponents)
    (w : singularChains ↥(L.sphereImage)ᶜ 2) :
    evalChain (L.linkingCocycle i) (singularBoundary _ 1 w) = 0 := by
  rw [evalChain_linkingCocycle]
  show L.abelianAngles L.farPoint ((Hurewicz.fromChains L.farPoint).hom
    (((singularChainComplex ↥(L.sphereImage)ᶜ).d 2 1).hom w)) i = 0
  rw [show (Hurewicz.fromChains L.farPoint).hom
      (((singularChainComplex ↥(L.sphereImage)ᶜ).d 2 1).hom w) = 0 from
    congrArg (fun g => g.hom w) (Hurewicz.d_fromChains L.farPoint), map_zero]
  rfl

variable {a b c : ↥(L.sphereImage)ᶜ}

/-- The value on a path is the angle of the path closed up at the base point. -/
theorem linkingCocycle_pathSimplex (i : Fin L.numComponents) (p : Path a b) :
    L.linkingCocycle i (Hurewicz.pathSimplex p) =
      L.abelianAngles L.farPoint (Hurewicz.closeUp L.farPoint (Path.Homotopic.Quotient.mk p))
        i := by
  have e : (Hurewicz.pathSimplex p).comp
      (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))) =
        p.toContinuousMap := by
    ext1 t
    simp [Hurewicz.pathSimplex]
  show L.abelianAngles L.farPoint ((Hurewicz.fromChains L.farPoint).hom
    (Hurewicz.chain (Hurewicz.pathSimplex p))) i = _
  rw [Hurewicz.fromChains_chain, e, Hurewicz.closeUpMap_path]

/-- The cocycles add up along concatenations. -/
theorem linkingCocycle_trans (i : Fin L.numComponents) (p : Path a b) (q : Path b c) :
    L.linkingCocycle i (Hurewicz.pathSimplex (p.trans q)) =
      L.linkingCocycle i (Hurewicz.pathSimplex p) + L.linkingCocycle i (Hurewicz.pathSimplex q) := by
  rw [linkingCocycle_pathSimplex, linkingCocycle_pathSimplex, linkingCocycle_pathSimplex,
    Path.Homotopic.Quotient.mk_trans, Hurewicz.closeUp_trans, map_add, Pi.add_apply]

/-- The cocycles depend only on the class of a path relative to its ends. -/
theorem linkingCocycle_homotopic (i : Fin L.numComponents) {p q : Path a b} (h : p.Homotopic q) :
    L.linkingCocycle i (Hurewicz.pathSimplex p) = L.linkingCocycle i (Hurewicz.pathSimplex q) := by
  rw [linkingCocycle_pathSimplex, linkingCocycle_pathSimplex, Path.Homotopic.Quotient.eq.2 h]

/-- The cocycles vanish on constant paths. -/
theorem linkingCocycle_refl (i : Fin L.numComponents) (a : ↥(L.sphereImage)ᶜ) :
    L.linkingCocycle i (Hurewicz.pathSimplex (Path.refl a)) = 0 := by
  have h := L.linkingCocycle_trans i (Path.refl a) (Path.refl a)
  rw [L.linkingCocycle_homotopic i ⟨Path.Homotopy.reflTrans (Path.refl a)⟩] at h
  omega

/-- A path run backwards has the opposite value. -/
theorem linkingCocycle_symm (i : Fin L.numComponents) (p : Path a b) :
    L.linkingCocycle i (Hurewicz.pathSimplex p.symm) =
      -L.linkingCocycle i (Hurewicz.pathSimplex p) := by
  have h := L.linkingCocycle_trans i p p.symm
  rw [← L.linkingCocycle_homotopic i ⟨Path.Homotopy.reflTransSymm p⟩, linkingCocycle_refl] at h
  omega

/-- On a loop the cocycle is the angle of the loop at its own point. -/
theorem linkingCocycle_loop (i : Fin L.numComponents) (p : Path a a) :
    L.linkingCocycle i (Hurewicz.pathSimplex p) =
      (L.angleHom a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd i := by
  have c := PathConnectedSpace.somePath L.farPoint a
  have h : L.linkingCocycle i (Hurewicz.pathSimplex ((c.trans p).trans c.symm)) =
      L.linkingCocycle i (Hurewicz.pathSimplex p) := by
    rw [linkingCocycle_trans, linkingCocycle_trans, linkingCocycle_symm]
    omega
  rw [← h, linkingCocycle_pathSimplex, Hurewicz.closeUp_loop, abelianAngles_abelianizedClass,
    angleHom_trans_conj]

/-- On a smooth loop in space the cocycle is the linking number with the component. -/
theorem linkingCocycle_pathSimplex_eq_linkingNumber (i : Fin L.numComponents) (p : Path a b)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : AreDisjointLoops δ (L.curve i))
    (hp : ∀ t : I, (p t : SphereThree) = toSphereThree (δ t)) :
    L.linkingCocycle i (Hurewicz.pathSimplex p) = Canon.linkingNumber hδ := by
  obtain rfl : a = b := Subtype.ext <| by
    have h0 := hp 0
    have h1 := hp 1
    rw [p.source] at h0
    rw [p.target] at h1
    rw [h0, h1]
    simpa using (congrArg toSphereThree (hδ.periodic_left 0)).symm
  have hoff : ∀ t, δ t ∈ L.complement := fun t hm => by
    rw [show δ t = δ (Int.fract t) by
      simpa only [Int.fract, mul_one] using
        (Function.Periodic.sub_int_mul_eq hδ.periodic_left (x := t) ⌊t⌋).symm] at hm
    exact (p ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).2
      ((hp _).symm ▸ mem_image_of_mem toSphereThree hm)
  have hdis : ∀ j, AreDisjointLoops δ (L.curve j) := fun j =>
    ⟨hδ.contDiff_left, (L.smooth j).of_le (by simp), hδ.periodic_left, L.periodic j,
      fun s t e => hoff s (mem_iUnion.2 ⟨j, t, e.symm⟩)⟩
  let z : ↥L.complement := ⟨δ 0, hoff 0⟩
  obtain rfl : L.complementMap z = a := Subtype.ext <| by
    show toSphereThree (δ 0) = _
    rw [← p.source, hp]
    rfl
  let l : Path z z :=
    { toFun := fun t => ⟨δ t, hoff t⟩
      continuous_toFun := (hδ.contDiff_left.continuous.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa [z] using hδ.periodic_left 0) }
  obtain rfl : l.map L.complementMap.continuous = p :=
    Path.ext (funext fun t => Subtype.ext (hp t).symm)
  rw [linkingCocycle_loop]
  exact L.isLinkingHom_angleHom z δ hdis l (fun _ => rfl) i

/-- The same for an edge given as a map of the interval. -/
theorem linkingCocycle_eq_linkingNumber (i : Fin L.numComponents)
    (γ : C(I, ↥(L.sphereImage)ᶜ)) {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : AreDisjointLoops δ (L.curve i)) (hγ : ∀ t, (γ t : SphereThree) = toSphereThree (δ t)) :
    L.linkingCocycle i (Canon.pathSimplex γ) = Canon.linkingNumber hδ :=
  L.linkingCocycle_pathSimplex_eq_linkingNumber i (⟨γ, rfl, rfl⟩ : Path (γ 0) (γ 1)) hδ hγ

/-- The angles are injective on the abelianised group at a point of space. -/
theorem bijective_abelianAngles (x : ↥L.complement) :
    Function.Bijective (L.abelianAngles (L.complementMap x)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun v => ?_⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.toMul
    obtain rfl : abelianizedClass g = u := congrArg Additive.ofMul hg
    obtain ⟨γ, -, p, -, rfl⟩ := L.exists_contDiff_loop_class x g
    obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x
      (Abelianization.of.comp (FundamentalGroup.map L.complementMap x))
    rw [abelianAngles_abelianizedClass] at hu
    refine congrArg Additive.ofMul ((hk _).trans (Finset.prod_eq_one fun j _ => ?_))
    exact (congrArg (k j ^ ·) (congrFun hu j)).trans (zpow_zero _)
  · obtain ⟨g, hg⟩ := L.exists_angleHom_eq x v
    exact ⟨abelianizedClass (FundamentalGroup.map L.complementMap x g), hg⟩

/-- The angles identify the abelianised group at the far point with the free group. -/
theorem bijective_abelianAngles_farPoint : Function.Bijective (L.abelianAngles L.farPoint) := by
  obtain ⟨x⟩ := L.isPathConnected_complement.nonempty.to_subtype
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (L.complementMap x) L.farPoint)
  let E := MulEquiv.toAdditive e.abelianizationCongr
  have h : ∀ u, L.abelianAngles L.farPoint (E u) = L.abelianAngles (L.complementMap x) u := by
    intro u
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.toMul
    obtain rfl : abelianizedClass g = u := congrArg Additive.ofMul hg
    exact congrArg Multiplicative.toAdd (L.angleHom_conj _ g)
  have := (L.bijective_abelianAngles x).comp E.symm.bijective
  convert this using 1
  funext u
  rw [Function.comp_apply, ← h, AddEquiv.apply_symm_apply]

/-- Linking with the components identifies the first homology of the complement with the free
group on them. -/
def linkingEquiv : singularHomology 1 ↥(L.sphereImage)ᶜ ≃+ (Fin L.numComponents → ℤ) :=
  (Hurewicz.hurewiczIso L.farPoint).toLinearEquiv.toAddEquiv.symm.trans
    (AddEquiv.ofBijective _ L.bijective_abelianAngles_farPoint)

/-- The linking vector of the class of a cycle consists of the values of the cocycles. -/
theorem linkingEquiv_cycleClass (i : Fin L.numComponents)
    (z : singularCycles ↥(L.sphereImage)ᶜ 0) :
    L.linkingEquiv (cycleClass _ 0 z) i = evalChain (L.linkingCocycle i) z.1 := by
  rw [evalChain_linkingCocycle]
  show L.abelianAngles L.farPoint ((Hurewicz.fromOpcyclesHom L.farPoint).hom
    (EulerChain.homologyClassHom (cycleClass _ 0 z))) i = _
  rw [EulerChain.homologyClassHom_cycleClass]
  exact congrArg (fun u => L.abelianAngles L.farPoint u i)
    (congrArg (fun g => g.hom z.1) ((singularChainComplex _).p_descOpcycles
      (Hurewicz.fromChains L.farPoint) 2 (ComplexShape.prev_eq' _ rfl)
      (Hurewicz.d_fromChains L.farPoint)))

/-- A cycle on which every cocycle vanishes is a boundary. -/
theorem exists_boundary_eq_of_linkingCocycle_eq_zero (z : singularCycles ↥(L.sphereImage)ᶜ 0)
    (hz : ∀ i, evalChain (L.linkingCocycle i) z.1 = 0) :
    ∃ w, singularBoundary _ 1 w = z.1 :=
  (cycleClass_eq_zero_iff z).1 (L.linkingEquiv.injective (funext fun i => by
    rw [linkingEquiv_cycleClass, hz, map_zero, Pi.zero_apply]))

/-- The linking vector of the class of a smooth loop consists of the linking numbers. -/
theorem linkingEquiv_loopHomologyClass (i : Fin L.numComponents) (γ : C(Circle, ↥L.complement))
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : AreDisjointLoops δ (L.curve i))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = δ t) :
    L.linkingEquiv (loopHomologyClass (L.complementMap.comp γ)) i = Canon.linkingNumber hδ := by
  let l : Path (γ 1) (γ 1) := circlePath.map γ.continuous
  show L.abelianAngles L.farPoint ((Hurewicz.fromOpcyclesHom L.farPoint).hom
    (EulerChain.homologyClassHom (loopHomologyClass (L.complementMap.comp γ)))) i = _
  have h : EulerChain.homologyClassHom (loopHomologyClass (L.complementMap.comp γ)) =
      Hurewicz.class' (Hurewicz.pathSimplex (l.map L.complementMap.continuous)) := by
    show EulerChain.homologyClassHom (hurewiczHom _ _) = _
    rw [EulerSpider.homologyClassHom_hurewiczHom, Hurewicz.toOpcycles_abelianizedClass]
    rfl
  rw [h, Hurewicz.fromOpcyclesHom_class']
  exact L.linkingCocycle_pathSimplex_eq_linkingNumber i (l.map L.complementMap.continuous) hδ
    fun t => congrArg toSphereThree (hγ t)

/-- A positive meridian of a component is sent to the unit vector of that component. -/
theorem linkingEquiv_meridian {j : Fin L.numComponents} {μ : C(Circle, ↥L.complement)}
    (hμ : IsMeridianLoop (standardOrientation 3) L.image (L.curve j) univ μ) :
    L.linkingEquiv (loopHomologyClass (L.complementMap.comp μ)) = Pi.single j 1 := by
  funext i
  have hd := L.areDisjointLoops_of_isMeridianLoop hμ i
  rw [L.linkingEquiv_loopHomologyClass i μ hd fun _ => rfl, linkingNumber_isMeridianLoop hμ i hd,
    Pi.single_apply]

end Canon.Link

end
