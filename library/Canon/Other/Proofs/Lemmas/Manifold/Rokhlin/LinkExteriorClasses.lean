import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClosedCochainLoops

/-!
# One-classes of a surgery off further components

Let a manifold be given by surgery on a framed link and let further components, with tubes that
give their framings, extend it to a link `G`. On the complement of the further components in the
manifold a closed real one-cochain is, on loops coming from space, the combination of the linking
numbers with the components of `G` by numbers `d`, with `G d` zero on the first link; its values
on the meridians and the longitudes of the further components are the entries of `d` and of
`G d`, and every such `d` occurs.

## Main results

* `Canon.SpatialFramedLink.IsTubedExtension.exists_values`
* `Canon.SpatialFramedLink.IsTubedExtension.exists_closed`
-/

noncomputable section

open Set Filter Function Topology Matrix
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree
open Link (tubeCover onSolidTorus onSolidTorus_tubeCover continuous_onSolidTorus)
open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The loop `γ` as one edge. -/
def circleEdge {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) : SingularSimplex X 1 :=
  γ.comp ⟨fun t => Circle.exp (2 * π * t 1), Circle.exp.continuous.comp
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The edge of a loop is the simplex of any path along it. -/
theorem circleEdge_eq_pathSimplex {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) {a b : X}
    (p : Path a b) (h : ∀ t : unitInterval, γ (Circle.exp (2 * π * t)) = p t) :
    circleEdge γ = Hurewicz.pathSimplex p :=
  ContinuousMap.ext fun s => h ⟨s.1 1, mem_Icc_of_mem_stdSimplex s.2 1⟩

namespace Link

/-- A loop in space off a link, as a based loop in the complement conjugated to the base point,
has the linking numbers as angles. -/
theorem exists_conj_loop (G : Link) {γ : ℝ → V} (hγc : Continuous γ) (hγp : Periodic γ 1)
    (hγ : ∀ l, AreDisjointLoops γ (G.curve l)) (x : ↥G.complement) :
    ∃ (z : ↥G.complement) (c : Path x z) (lC : Path z z),
      (∀ t : unitInterval, (lC t : V) = γ t) ∧
      ∀ l, (G.angleHom (G.complementMap x) (FundamentalGroup.map G.complementMap x
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((c.trans lC).trans c.symm))))).toAdd l =
        Canon.linkingNumber (hγ l) := by
  have := isPathConnected_iff_pathConnectedSpace.1 G.isPathConnected_complement
  have hoff : ∀ t, γ t ∈ G.complement := fun t hm => by
    obtain ⟨j, s, e⟩ := mem_iUnion.1 hm
    exact (hγ j).apply_ne t s e.symm
  let z : ↥G.complement := ⟨γ 0, hoff 0⟩
  let lC : Path z z :=
    { toFun := fun t => ⟨γ t, hoff t⟩
      continuous_toFun := (hγc.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa [z] using hγp 0) }
  refine ⟨z, PathConnectedSpace.somePath x z, lC, fun t => rfl, fun l => ?_⟩
  show (G.angleHom _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((((PathConnectedSpace.somePath x z).trans lC).trans
      (PathConnectedSpace.somePath x z).symm).map G.complementMap.continuous)))).toAdd l = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, angleHom_trans_conj]
  exact G.isLinkingHom_angleHom z γ hγ lC (fun t => rfl) l

/-- A closed cochain of a space to which the complement of a link maps is, on the loops coming
from it, one combination of the linking numbers with the components. -/
theorem exists_eq_sum_linkingNumber_of_isClosedOn (G : Link) {X : Type} [TopologicalSpace X]
    (J : C(↥G.complement, X)) {u : SingularSimplex X 1 → ℝ} (hu : IsClosedOn u univ) :
    ∃ d : Fin G.numComponents → ℝ, ∀ (γ : ℝ → V) (hγ : ∀ l, AreDisjointLoops γ (G.curve l)),
      Continuous γ → Periodic γ 1 → ∀ p : C(Circle, X),
        (∀ t h, p (Circle.exp (2 * π * t)) = J ⟨γ t, h⟩) →
          u (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  have := isPathConnected_iff_pathConnectedSpace.1 G.isPathConnected_complement
  obtain ⟨x⟩ : Nonempty ↥G.complement := inferInstance
  obtain ⟨Q, hQ⟩ := hu.exists_loopHom (J x)
  obtain ⟨k, hk⟩ := G.exists_eq_prod_zpow_angleHom x (Q.comp (FundamentalGroup.map J x))
  refine ⟨fun l => (k l).toAdd, fun γ hγ hγc hγp p hp => ?_⟩
  obtain ⟨z, c, lC, hlC, hang⟩ := G.exists_conj_loop hγc hγp hγ x
  have he : circleEdge p = Hurewicz.pathSimplex (lC.map J.continuous) :=
    circleEdge_eq_pathSimplex p _ fun t =>
      (hp t (hlC t ▸ (lC t).2)).trans (congrArg J (Subtype.ext (hlC t).symm))
  rw [he, ← hu.apply_trans_symm (c.map J.continuous) (lC.map J.continuous), ← hQ,
    Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  refine (congrArg Multiplicative.toAdd (hk (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((c.trans lC).trans c.symm))))).trans ?_
  simp only [toAdd_prod, toAdd_zpow, zsmul_eq_mul, hang]

end Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- Maps into space off a link that a surgery gluing carries to the tubes of a framed link are
themselves the tubes of a framed link. -/
theorem Link.IsSurgeryGluing.isFramedLinkTubes_of_comp {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} {ι : Type*} {T : ι → Circle × ℂ → V}
    (g : L.IsSurgeryGluing o τ ψ σ) (hoff : ∀ j p, T j p ∉ L.image)
    (hT : IsFramedLinkTubes o fun j p => ψ (toSphereThree (T j p))) :
    IsFramedLinkTubes (standardOrientation 3) T := by
  have := g.t2Space
  obtain ⟨φ, hφψ, hφ⟩ := g.exists_exteriorInverse
  set W : Set M := (tubeCores σ)ᶜ ∩ {ψ northPole}ᶜ
  have hsph : ∀ x ∉ L.image, toSphereThree x ∉ L.sphereImage := fun x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  have hψW : ∀ x ∉ L.image, ψ (toSphereThree x) ∈ W := fun x hx => by
    have hmem : toSphereThree x ∈ L.sphereImageᶜ := hsph x hx
    refine ⟨?_, fun e' => toSphereThree_ne_northPole x
      (g.exterior_injective hmem L.northPole_notMem_sphereImage e')⟩
    rw [← g.isSurgeryExchange.image_compl, g.tubes.tubeCores_toSphereThree]
    exact mem_image_of_mem ψ hmem
  have hne : ∀ y ∈ W, φ y ≠ northPole := fun y hy e' =>
    hy.2 (by rw [← (hφ _ hy.1).2.1, e']; rfl)
  have hinj : InjOn (ofSphereThree ∘ φ) W := fun x hx y hy e' => by
    rw [← (hφ _ hx.1).2.1, ← (hφ _ hy.1).2.1, ← toSphereThree_ofSphereThree (hne x hx),
      ← toSphereThree_ofSphereThree (hne y hy)]
    exact congrArg (fun v => ψ (toSphereThree v)) e'
  have hback : ∀ j, (ofSphereThree ∘ φ) ∘ (fun p => ψ (toSphereThree (T j p))) = T j := fun j =>
    funext fun p => by
      show ofSphereThree (φ _) = _
      rw [hφψ _ (hsph _ (hoff j p)), ofSphereThree_toSphereThree]
  refine ⟨fun j => ?_, fun i j hij => disjoint_left.2 ?_, hT.finite⟩
  · have h := (hT.tube j).comp_of_subset (J := 𝓡 3) (o₁ := standardOrientation 3)
      (U := W) (ψ := ofSphereThree ∘ φ)
      (range_subset_iff.2 fun p => hψW _ (hoff j p)) hinj
      (fun y hy => (hφ _ hy.1).2.2.1.comp _ _
        (isLocalDiffeomorphAt_ofSphereThree (hne y hy)).1)
      fun y hy => (isLocalDiffeomorphAt_ofSphereThree (hne y hy)).2.comp (f := φ)
        (hφ _ hy.1).2.2.2
        ((isLocalDiffeomorphAt_ofSphereThree (hne y hy)).1.mdifferentiableAt (by simp))
        ((hφ _ hy.1).2.2.1.mdifferentiableAt (by simp))
    rwa [hback] at h
  · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    exact disjoint_left.1 (hT.disjoint hij) (mem_range_self p)
      ⟨q, congrArg (fun v => ψ (toSphereThree v)) e⟩

namespace SpatialFramedLink

variable {F G : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {k : ℕ} {T : Fin k → Circle × ℂ → V}
  {e : Fin F.numComponents ↪ Fin G.numComponents} {π' : Fin k → Fin G.numComponents}

/-- The link `G` consists of `F`, numbered by `e`, and of the cores of the tubes `T` off `F`,
numbered by `π'`, whose pushoffs give their framing numbers. -/
structure IsTubedExtension (F G : SpatialFramedLink) (e : Fin F.numComponents ↪ Fin G.numComponents)
    (π' : Fin k → Fin G.numComponents) (T : Fin k → Circle × ℂ → V) : Prop where
  /-- `G` extends `F`. -/
  isExtension : F.IsExtension G e
  /-- Different tubes belong to different components. -/
  injective : Injective π'
  /-- Every component is one of `F` or the core of a tube, and not both. -/
  cover : ∀ l, (∃ i, e i = l) ↔ ¬ ∃ j, π' j = l
  /-- The tubes miss `F`. -/
  off : ∀ j p, T j p ∉ F.toLink.image
  /-- The cores of the tubes are the further components. -/
  core : ∀ j t, G.curve (π' j) t = T j (Circle.exp (2 * π * t), 0)
  /-- The pushoffs of the cores have the framing numbers. -/
  framing : ∀ j, ∃ h : AreDisjointLoops (G.curve (π' j))
      (fun t => T j (Circle.exp (2 * π * t), 1)), Canon.linkingNumber h = G.framingNumber (π' j)

/-- The further components in the sphere. -/
def furtherCores (G : SpatialFramedLink) (π' : Fin k → Fin G.numComponents) : Set SphereThree :=
  toSphereThree '' ⋃ j, range (G.curve (π' j))

/-- The further components form a closed set. -/
theorem isClosed_furtherCores (G : SpatialFramedLink) (π' : Fin k → Fin G.numComponents) :
    IsClosed (furtherCores G π') :=
  ((isCompact_iUnion fun j => (G.periodic (π' j)).compact_of_continuous one_ne_zero
    (G.smooth _).continuous).image continuous_toSphereThree).isClosed

namespace IsTubedExtension

/-- The components of the first link are not further ones. -/
theorem ne (h : IsTubedExtension F G e π' T) (i : Fin F.numComponents) (j : Fin k) :
    e i ≠ π' j := fun hij => (h.cover (e i)).1 ⟨i, rfl⟩ ⟨j, hij.symm⟩

/-- The image of the whole link is that of the first one and the further components. -/
theorem sphereImage_eq (h : IsTubedExtension F G e π' T) :
    G.toLink.sphereImage = F.toLink.sphereImage ∪ furtherCores G π' := by
  rw [Link.sphereImage, Link.sphereImage, furtherCores, ← image_union]
  congr 1
  ext x
  simp only [Link.image, mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨l, t, rfl⟩
    by_cases hl : ∃ j, π' j = l
    · obtain ⟨j, rfl⟩ := hl; exact Or.inr ⟨j, t, rfl⟩
    · obtain ⟨i, rfl⟩ := (h.cover l).2 hl
      exact Or.inl ⟨i, t, (congrFun (h.isExtension i).1 t).symm⟩
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨e i, t, congrFun (h.isExtension i).1 t⟩
    · exact ⟨π' j, t, rfl⟩

/-- The further components miss the first link. -/
theorem disjoint_furtherCores (h : IsTubedExtension F G e π' T) :
    Disjoint (furtherCores G π') F.toLink.sphereImage := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  exact h.off j _ (h.core j t ▸ toSphereThree_injective hyx ▸ hy)

omit [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] in
/-- The cores of the tubes in the manifold are the images of the further components. -/
theorem iUnion_coreCircle (h : IsTubedExtension F G e π' T) (ψ : SphereThree → M) :
    (⋃ j, coreCircle fun p => ψ (toSphereThree (T j p))) = ψ '' furtherCores G π' := by
  rw [furtherCores, image_image, image_iUnion]
  refine iUnion_congr fun j => ?_
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, mem_range_self (Complex.arg z / (2 * π)), by
      rw [h.core]; exact congrArg (fun q => ψ (toSphereThree (T j q))) (Link.tubeCover_arg z 0)⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Circle.exp (2 * π * t), by rw [h.core]⟩

/-- A thin longitude of `F` links the components of `G` as the linking matrix says. -/
theorem eventually_longitude (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (i : Fin F.numComponents) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ l, ∃ hd : AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (G.curve l),
      Canon.linkingNumber hd = G.linkingMatrix (e i) l := by
  refine eventually_all.2 fun l => ?_
  by_cases hl : ∃ i', e i' = l
  · obtain ⟨i', rfl⟩ := hl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd : AreDisjointLoops (F.curve i') fun t => τ i (t, (r : ℂ)) :=
      { contDiff_left := (F.smooth i').of_le (by simp)
        contDiff_right := ((hτ.1.smooth i).comp
          (contDiff_id.prodMk contDiff_const)).of_le (by simp)
        periodic_left := F.periodic i'
        periodic_right := fun t => hτ.1.periodic i t _
        apply_ne := fun s t e => hr.ne' (Complex.ofReal_eq_zero.1
          (hτ.1.eq_imp i i' _ _ (e.symm.trans (hτ.1.core i' s).symm)).2.1) }
    simp only [(h.isExtension i').1]
    exact ⟨hd.symm, by
      rw [linkingNumber_comm hd, linkingNumber_longitude_of_pos hτ i i' hr hd,
        h.isExtension.linkingMatrix_eq]⟩
  · obtain ⟨j, rfl⟩ := not_not.1 (mt (h.cover l).2 hl)
    have hδ : ∀ i', AreDisjointLoops (G.curve (π' j)) (F.curve i') := fun i' => by
      rw [← (h.isExtension i').1]
      exact G.toLink.areDisjointLoops (h.ne i' j).symm
    filter_upwards [eventually_linkingNumber_longitude hτ.1 hδ i] with r ⟨hd, hlk⟩
    refine ⟨hd.symm, ?_⟩
    rw [linkingNumber_comm hd, hlk,
      show G.linkingMatrix (e i) (π' j) = G.toLink.linkingNumber (h.ne i j) from dif_neg _,
      Link.linkingNumber, ← linkingNumber_comm (G.toLink.areDisjointLoops (h.ne i j))]
    simp only [Canon.linkingNumber, (h.isExtension i).1]

/-- A tube misses the components other than its core. -/
theorem apply_ne_curve (h : IsTubedExtension F G e π' T)
    (hT : IsFramedLinkTubes (standardOrientation 3) T) (j : Fin k) {l : Fin G.numComponents}
    (hl : l ≠ π' j) (p : Circle × ℂ) (s : ℝ) : T j p ≠ G.curve l s := by
  intro he
  by_cases hl' : ∃ i, e i = l
  · obtain ⟨i, rfl⟩ := hl'
    exact h.off j p (he ▸ mem_iUnion.2 ⟨i, s, (congrFun (h.isExtension i).1 s).symm⟩)
  · obtain ⟨i, rfl⟩ := not_not.1 (mt (h.cover l).2 hl')
    rw [h.core] at he
    exact disjoint_left.1 (hT.disjoint fun hji : j = i => hl (hji ▸ rfl))
      (mem_range_self p) ⟨_, he.symm⟩

/-- A meridian of a further component links it once and the other components not at all. -/
theorem exists_meridian_linkingNumber (h : IsTubedExtension F G e π' T)
    (hT : IsFramedLinkTubes (standardOrientation 3) T) (j : Fin k) :
    Continuous (fun t => T j (1, unitPoint t)) ∧
      ∃ hd : ∀ l, AreDisjointLoops (fun t => T j (1, unitPoint t)) (G.curve l),
        ∀ l, Canon.linkingNumber (hd l) = if l = π' j then 1 else 0 := by
  have hsys := hT.isTubeSystem_tubeCover
  have hop := hsys.isOpenTubeFamily
  have hc : ∀ z : ℂ, tubeCover (0, z) = (1, z) := fun z => by simp [tubeCover]
  have hf : ContDiff ℝ ∞ (uncurry fun r t : ℝ => T j (tubeCover (0, (r : ℂ) * unitPoint t))) :=
    (hop.smooth j).comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_unitPoint.comp contDiff_snd)))
  have hmiss := fun l hl p s => h.apply_ne_curve hT j (l := l) hl p s
  have hcd : ∀ r : ℝ, ContDiff ℝ 1 fun t => T j (tubeCover (0, (r : ℂ) * unitPoint t)) :=
    fun r => (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hp : ∀ r : ℝ, Periodic (fun t => T j (tubeCover (0, (r : ℂ) * unitPoint t))) 1 :=
    fun r t => by simp only [unitPoint_add_one]
  have h1 : (fun t => T j (1, unitPoint t)) =
      fun t => T j (tubeCover (0, ((1 : ℝ) : ℂ) * unitPoint t)) := by simp [hc]
  have hd : ∀ l, AreDisjointLoops (fun t => T j (1, unitPoint t)) (G.curve l) := fun l =>
    { contDiff_left := h1 ▸ hcd 1
      contDiff_right := (G.smooth l).of_le (by simp)
      periodic_left := h1 ▸ hp 1
      periodic_right := G.periodic l
      apply_ne := fun s t he => by
        rcases eq_or_ne l (π' j) with rfl | hl
        · rw [h.core] at he
          exact Circle.coe_ne_zero _
            (congrArg Prod.snd ((hT.tube j).isOpenEmbedding.injective he))
        · exact hmiss l hl _ t he }
  refine ⟨(hd (π' j)).contDiff_left.continuous, hd, fun l => ?_⟩
  split_ifs with hl
  · subst hl
    have e₁ : (fun t => T j (tubeCover (0, unitPoint t))) = fun t => T j (1, unitPoint t) := by
      simp [hc]
    have e₂ : hsys.coreLink.curve j = G.curve (π' j) := funext fun t => (h.core j t).symm
    have := hop.linkingNumber_tubeMeridian_of_positive
      (hT.preservesOrientationAt_tubeCover j 0) (hop.areDisjointLoops_tubeMeridian j j)
    refine Eq.trans ?_ (this.trans (if_pos rfl))
    simp only [Canon.linkingNumber, Function.comp_apply]
    exact congrArg round (congrArg₂ gaussLinkingIntegral e₁.symm e₂.symm)
  · refine linkingNumber_eq_of_eq_intCast _ ?_
    have hdr : ∀ r : ℝ, AreDisjointLoops (fun t => T j (tubeCover (0, (r : ℂ) * unitPoint t)))
        (G.curve l) := fun r =>
      { contDiff_left := hcd r
        contDiff_right := (G.smooth l).of_le (by simp)
        periodic_left := hp r
        periodic_right := G.periodic l
        apply_ne := fun s t => hmiss l hl _ t }
    have key := gaussLinkingIntegral_eq_of_homotopy
      (Γ := fun (r : ℝ) t => T j (tubeCover (0, (r : ℂ) * unitPoint t))) (Δ := fun _ => G.curve l)
      hf.continuous (contDiff_deriv_snd hf).continuous
      ((G.smooth l).continuous.comp continuous_snd)
      (((G.smooth l).continuous_deriv (by simp)).comp continuous_snd) hdr 1 0
    rw [h1, key]
    simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- A longitude of a further component links the components as the linking matrix says. -/
theorem exists_longitude_linkingNumber (h : IsTubedExtension F G e π' T)
    (hT : IsFramedLinkTubes (standardOrientation 3) T) (j : Fin k) :
    Continuous (fun t : ℝ => T j (Circle.exp (2 * π * t), 1)) ∧
      ∃ hd : ∀ l, AreDisjointLoops (fun t => T j (Circle.exp (2 * π * t), 1)) (G.curve l),
        ∀ l, Canon.linkingNumber (hd l) = G.linkingMatrix (π' j) l := by
  obtain ⟨hf₀, hlk⟩ := h.framing j
  have hop := hT.isTubeSystem_tubeCover.isOpenTubeFamily
  have hf : ContDiff ℝ ∞ (uncurry fun r t : ℝ => T j (tubeCover (t, (r : ℂ)))) :=
    (hop.smooth j).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hmiss := fun l hl p s => h.apply_ne_curve hT j (l := l) hl p s
  have hd : ∀ l, AreDisjointLoops (fun t => T j (Circle.exp (2 * π * t), 1)) (G.curve l) :=
    fun l => by
      rcases eq_or_ne l (π' j) with rfl | hl
      · exact hf₀.symm
      · exact ⟨hf₀.contDiff_right, (G.smooth l).of_le (by simp), hf₀.periodic_right,
          G.periodic l, fun s t => hmiss l hl _ t⟩
  refine ⟨hf₀.contDiff_right.continuous, hd, fun l => ?_⟩
  rcases eq_or_ne l (π' j) with rfl | hl
  · rw [show G.linkingMatrix (π' j) (π' j) = G.framingNumber (π' j) from dif_pos rfl, ← hlk,
      ← linkingNumber_comm hf₀]
  · rw [show G.linkingMatrix (π' j) l = G.toLink.linkingNumber hl.symm from dif_neg _]
    refine linkingNumber_eq_of_eq_intCast _ ?_
    have hdr : ∀ r : ℝ, AreDisjointLoops (fun t => T j (tubeCover (t, (r : ℂ)))) (G.curve l) :=
      fun r =>
      { contDiff_left := (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
        contDiff_right := (G.smooth l).of_le (by simp)
        periodic_left := fun t => hop.periodic j t _
        periodic_right := G.periodic l
        apply_ne := fun s t => hmiss l hl _ t }
    have key := gaussLinkingIntegral_eq_of_homotopy
      (Γ := fun (r : ℝ) t => T j (tubeCover (t, (r : ℂ))))
      (Δ := fun _ => G.curve l) hf.continuous (contDiff_deriv_snd hf).continuous
      ((G.smooth l).continuous.comp continuous_snd)
      (((G.smooth l).continuous_deriv (by simp)).comp continuous_snd) hdr 1 0
    rw [show (fun t => T j (tubeCover (t, ((0 : ℝ) : ℂ)))) = G.curve (π' j) from funext fun t => by
      simp [h.core, tubeCover]] at key
    simp only [tubeCover, Complex.ofReal_one] at key
    rw [key]
    exact (linkingNumber_cast (G.toLink.areDisjointLoops hl.symm)).symm

/-- Thin discs of the new solid tori miss the further components. -/
theorem eventually_disc_notMem (h : IsTubedExtension F G e π' T)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (i : Fin F.numComponents) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (a : Circle) (w : ℂ), ‖w‖ ≤ r →
      onSolidTorus (σ i) (a, w) ∈ (ψ '' furtherCores G π')ᶜ := by
  have := g.t2Space
  have hZF : furtherCores G π' ⊆ F.toLink.sphereImageᶜ := fun z hz hz' =>
    disjoint_left.1 h.disjoint_furtherCores hz hz'
  have hX : IsOpen (ψ '' furtherCores G π')ᶜ :=
    ((isClosed_furtherCores G π').isCompact.image_of_continuousOn fun z hz =>
      (g.exterior_localDiffeomorph z (hZF hz)).contMDiffAt.continuousAt.continuousWithinAt
      ).isClosed.isOpen_compl
  have hc : Continuous (onSolidTorus (σ i)) := continuous_onSolidTorus (g.solid_periodic i)
    (continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt)
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ∀ a ∈ (univ : Set Circle),
      onSolidTorus (σ i) (a, w) ∈ (ψ '' furtherCores G π')ᶜ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    refine ((hc.comp continuous_swap).continuousAt (x := ((0 : ℂ), a))).eventually_mem
      (hX.mem_nhds fun ⟨z, hz, he⟩ => g.core_notMem i _ ⟨z, hZF hz, he⟩)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr a w hw
  exact hb (by rw [dist_zero_right]; exact hw.trans_lt hr.2) a (mem_univ a)

/-- On the complement of the further components a closed cochain combines linking numbers by
numbers that the linking matrix carries to zero on the first link. -/
theorem exists_eq_sum (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {Y : Set M} (hY : Y = ψ '' furtherCores G π') {u : SingularSimplex ↥Yᶜ 1 → ℝ}
    (hu : IsClosedOn u univ) :
    ∃ d : Fin G.numComponents → ℝ,
      (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) ∧
      ∀ (γ : ℝ → V) (hγ : ∀ l, AreDisjointLoops γ (G.curve l)), Continuous γ → Periodic γ 1 →
        ∀ p : C(Circle, ↥Yᶜ),
          (∀ t : ℝ, (p (Circle.exp (2 * π * t)) : M) = ψ (toSphereThree (γ t))) →
            u (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  subst hY
  let incl : C(↥(G.toLink.sphereImage)ᶜ, ↥(F.toLink.sphereImage ∪ furtherCores G π')ᶜ) :=
    ⟨fun q => ⟨q.1, fun hq => q.2 (h.sphereImage_eq.ge hq)⟩,
      continuous_subtype_val.subtype_mk _⟩
  obtain ⟨d, hd⟩ := G.toLink.exists_eq_sum_linkingNumber_of_isClosedOn
    ((g.offSetMap h.disjoint_furtherCores).comp (incl.comp G.toLink.complementMap)) hu
  have hval : ∀ (γ : ℝ → V) (hγ : ∀ l, AreDisjointLoops γ (G.curve l)), Continuous γ →
      Periodic γ 1 → ∀ p : C(Circle, ↥(ψ '' furtherCores G π')ᶜ),
        (∀ t : ℝ, (p (Circle.exp (2 * π * t)) : M) = ψ (toSphereThree (γ t))) →
          u (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l :=
    fun γ hγ hc hp p he => hd γ hγ hc hp p fun t ht => Subtype.ext (he t)
  refine ⟨d, fun i => ?_, hval⟩
  obtain ⟨r, ⟨hr, hdisc⟩, hlong⟩ := (((eventually_mem_set.2 self_mem_nhdsWithin).and
    (h.eventually_disc_notMem g i)).and (h.eventually_longitude hτ i)).exists
  replace hr : 0 < r := hr
  choose hdd hlk using hlong
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let ι : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun w => ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hσc : Continuous (onSolidTorus (σ i)) := continuous_onSolidTorus (g.solid_periodic i)
    (continuous_iff_continuousAt.2 fun p =>
      (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt)
  let f : C(Metric.closedBall (0 : ℂ) 1, ↥(ψ '' furtherCores G π')ᶜ) :=
    ⟨fun w => ⟨onSolidTorus (σ i) (1, (r : ℂ) * w), hdisc 1 _ (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.2))⟩,
      (hσc.comp (by fun_prop)).subtype_mk _⟩
  have h0 : u (circleEdge (f.comp ι)) = 0 :=
    (congrArg u (circleEdge_eq_pathSimplex _ ((circlePath.map ι.continuous).map f.continuous)
      fun t => rfl)).trans (hu.apply_map_eq_zero f _)
  rw [hval _ hdd (hdd (e i)).contDiff_left.continuous (hdd (e i)).periodic_left (f.comp ι)
    fun t => by
      show onSolidTorus (σ i) (1, (r : ℂ) * (Circle.exp (2 * π * t) : ℂ)) = _
      rw [g.onSolidTorus_eq i 1 (Circle.exp (2 * π * t)) hr, Circle.coe_one, mul_one]
      exact congrArg (fun p => ψ (toSphereThree p))
        (onSolidTorus_tubeCover (g.tubes.periodic i) (t, (r : ℂ)))] at h0
  simp only [hlk] at h0
  simpa [mulVec, dotProduct] using h0

/-- The complement of the further components in the manifold is path connected. -/
theorem pathConnectedSpace_compl (h : IsTubedExtension F G e π' T)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) :
    PathConnectedSpace ↥(ψ '' furtherCores G π')ᶜ := by
  have := G.toLink.pathConnectedSpace_compl_sphereImage
  let J : C(↥(G.toLink.sphereImage)ᶜ, ↥(ψ '' furtherCores G π')ᶜ) :=
    (g.offSetMap h.disjoint_furtherCores).comp
      ⟨fun q => ⟨q.1, fun hq => q.2 (h.sphereImage_eq.ge hq)⟩,
        continuous_subtype_val.subtype_mk _⟩
  obtain ⟨q₀⟩ : Nonempty ↥(G.toLink.sphereImage)ᶜ := inferInstance
  have himg : ∀ x : ↥(ψ '' furtherCores G π')ᶜ, 
      (x : M) ∈ ψ '' F.toLink.sphereImageᶜ → Joined (J q₀) x := by
    rintro x ⟨q, hq, hqx⟩
    have hq' : q ∉ G.toLink.sphereImage := fun hm => by
      rcases h.sphereImage_eq.le hm with hm | hm
      · exact hq hm
      · exact x.2 ⟨q, hm, hqx⟩
    rw [show x = J ⟨q, hq'⟩ from Subtype.ext hqx.symm]
    exact ⟨(PathConnectedSpace.somePath q₀ ⟨q, hq'⟩).map J.continuous⟩
  have hall : ∀ x, Joined (J q₀) x := fun x => by
    rcases g.cover x with hx | ⟨i, t, hit⟩
    · exact himg x hx
    obtain ⟨r, hr, hdisc⟩ := ((eventually_mem_set.2 self_mem_nhdsWithin).and
      (h.eventually_disc_notMem g i)).exists
    replace hr : 0 < r := hr
    have hσc : Continuous (onSolidTorus (σ i)) := continuous_onSolidTorus (g.solid_periodic i)
      (continuous_iff_continuousAt.2 fun p =>
        (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt)
    let a : Circle := Circle.exp (2 * π * t)
    let f : C(unitInterval, ↥(ψ '' furtherCores G π')ᶜ) :=
      ⟨fun s => ⟨onSolidTorus (σ i) (a, ((r * s : ℝ) : ℂ)), hdisc a _ (by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr.le s.2.1)]
        exact mul_le_of_le_one_right hr.le s.2.2)⟩, (hσc.comp (by fun_prop)).subtype_mk _⟩
    have h0 : f 0 = x := Subtype.ext (by
      show onSolidTorus (σ i) (a, ((r * (0 : unitInterval) : ℝ) : ℂ)) = _
      simpa [hit, Link.tubeCover] using onSolidTorus_tubeCover (g.solid_periodic i) (t, (0 : ℂ)))
    refine (himg (f 1) ?_).trans ⟨(⟨f, h0, rfl⟩ : Path x (f 1)).symm⟩
    refine (g.cover (f 1)).resolve_right fun ⟨j, t', hjt⟩ => hr.ne' ?_
    have := (g.onSolidTorus_injective ((onSolidTorus_tubeCover (g.solid_periodic j)
      (t', (0 : ℂ))).trans hjt)).2.2
    simpa [Link.tubeCover, eq_comm] using this
  exact ⟨⟨J q₀⟩, fun x y => (hall x).symm.trans (hall y)⟩

/-- Numbers that the linking matrix carries to zero on the first link combine linking numbers to
the values of a closed cochain. -/
theorem exists_closed_sum (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {Y : Set M} (hY : Y = ψ '' furtherCores G π') {d : Fin G.numComponents → ℝ}
    (hd : ∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) :
    ∃ u : SingularSimplex ↥Yᶜ 1 → ℝ, IsClosedOn u univ ∧
      ∀ (γ : ℝ → V) (hγ : ∀ l, AreDisjointLoops γ (G.curve l)), Continuous γ → Periodic γ 1 →
        ∀ p : C(Circle, ↥Yᶜ),
          (∀ t : ℝ, (p (Circle.exp (2 * π * t)) : M) = ψ (toSphereThree (γ t))) →
            u (circleEdge p) = ∑ l, (Canon.linkingNumber (hγ l) : ℝ) * d l := by
  subst hY
  have := G.toLink.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 G.toLink.isPathConnected_complement
  have := h.pathConnectedSpace_compl g
  let incl : C(↥(G.toLink.sphereImage)ᶜ, ↥(F.toLink.sphereImage ∪ furtherCores G π')ᶜ) :=
    ⟨fun q => ⟨q.1, fun hq => q.2 (h.sphereImage_eq.ge hq)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let back : C(↥(F.toLink.sphereImage ∪ furtherCores G π')ᶜ, ↥(G.toLink.sphereImage)ᶜ) :=
    ⟨fun q => ⟨q.1, fun hq => q.2 (h.sphereImage_eq.le hq)⟩, continuous_subtype_val.subtype_mk _⟩
  have : PathConnectedSpace ↥(F.toLink.sphereImage ∪ furtherCores G π')ᶜ :=
    Surjective.pathConnectedSpace (f := incl) (fun q => ⟨back q, rfl⟩) incl.continuous
  obtain ⟨x⟩ : Nonempty ↥G.toLink.complement := inferInstance
  let u₀ := incl (G.toLink.complementMap x)
  let L : (Fin G.numComponents → ℤ) →+ ℝ :=
    AddMonoidHom.mk' (fun v => ∑ l, (v l : ℝ) * d l) fun a b => by
      simp [add_mul, Finset.sum_add_distrib]
  let Q : FundamentalGroup ↥(F.toLink.sphereImage ∪ furtherCores G π')ᶜ u₀ →* Multiplicative ℝ :=
    (AddMonoidHom.toMultiplicative L).comp
      ((G.toLink.angleHom (back u₀)).comp (FundamentalGroup.map back u₀))
  obtain ⟨-, χ, hχ⟩ := g.exists_hom_offSet (isClosed_furtherCores G π') h.disjoint_furtherCores
    u₀ Q fun i => by
      filter_upwards [h.eventually_longitude hτ i] with r hr y c l hl
      choose hdd hlk using hr
      refine Multiplicative.toAdd.injective ?_
      show L (G.toLink.angleHom (back u₀) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((c.trans l).trans c.symm).map back.continuous)))).toAdd = 0
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, angleHom_trans_conj,
        funext (G.toLink.angleHom_loop hdd (l.map back.continuous) hl)]
      simpa [L, hlk, mulVec, dotProduct] using hd i
  obtain ⟨u, hu, huv⟩ := exists_isClosedOn_eq_loopHom (g.offSetMap h.disjoint_furtherCores u₀) χ
  refine ⟨u, hu, fun γ hγ hc hp p he => ?_⟩
  obtain ⟨z, c, lC, hlC, hang⟩ := G.toLink.exists_conj_loop hc hp hγ x
  let J : C(↥G.toLink.complement, ↥(ψ '' furtherCores G π')ᶜ) :=
    (g.offSetMap h.disjoint_furtherCores).comp (incl.comp G.toLink.complementMap)
  rw [circleEdge_eq_pathSimplex p (lC.map J.continuous) fun t => Subtype.ext
      ((he t).trans (congrArg (fun v => ψ (toSphereThree v)) (hlC t).symm)),
    ← hu.apply_trans_symm (c.map J.continuous) (lC.map J.continuous), Path.map_symm,
    ← Path.map_trans, ← Path.map_trans]
  refine (huv _).trans ?_
  refine (congrArg Multiplicative.toAdd (hχ (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (((c.trans lC).trans c.symm).map
      (incl.comp G.toLink.complementMap).continuous))))).trans ?_
  simp only [← hang]
  rfl

end IsTubedExtension

/-- The components of `F` and the cores of tubes off it, framed by the longitudes, make a tubed
extension; this is the form in which `exists_extension_gluing` supplies the link `G`. -/
theorem isTubedExtension_of_equiv (hT : IsFramedLinkTubes (standardOrientation 3) T)
    (x : Fin F.numComponents ⊕ Fin k ≃ Fin G.numComponents)
    (hext : F.IsExtension G (Embedding.inl.trans x.toEmbedding))
    (hoff : ∀ j, Disjoint (range (T j)) F.toLink.image)
    (hcore : ∀ j, G.curve (x (.inr j)) = fun t => T j (tubeCover (t, 0)))
    (hframe : ∀ j (h : AreDisjointLoops (fun t => T j (tubeCover (t, 0)))
      fun t => T j (tubeCover (t, 1))), G.framingNumber (x (.inr j)) = Canon.linkingNumber h) :
    IsTubedExtension F G (Embedding.inl.trans x.toEmbedding) (x ∘ Sum.inr) T where
  isExtension := hext
  injective := x.injective.comp Sum.inr_injective
  cover l := by
    obtain ⟨i | j, rfl⟩ := x.surjective l <;> simp
  off j p := disjoint_left.1 (hoff j) (mem_range_self p)
  core j t := congrFun (hcore j) t
  framing j := by
    have hsys : IsTubeSystem fun i => T i ∘ tubeCover :=
      isTubeSystem_comp_tubeCover (fun i => (hT.tube i).isLocalDiffeomorph)
        (fun i => (hT.tube i).isOpenEmbedding.injective) fun i l p q e => by
          by_contra hne
          exact disjoint_left.1 (hT.disjoint hne) (mem_range_self p) ⟨q, e.symm⟩
    have hd := hsys.isOpenTubeFamily.areDisjointLoops j one_ne_zero
    simp only [Complex.ofReal_one] at hd
    show ∃ h : AreDisjointLoops (G.curve (x (.inr j))) (fun t => T j (tubeCover (t, 1))),
      Canon.linkingNumber h = G.framingNumber (x (.inr j))
    have hd' : AreDisjointLoops (G.curve (x (.inr j))) fun t => T j (tubeCover (t, 1)) := by
      rw [hcore j]; exact hd
    exact ⟨hd', (by simp only [hcore j] : Canon.linkingNumber hd' = Canon.linkingNumber _).trans
      (hframe j hd).symm⟩

variable {N : ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → N.carrier}

/-- A closed cochain of the complement of the further components takes on their meridians and
longitudes the entries of numbers `d` and of the linking matrix applied to `d`, which vanishes on
the first link. -/
theorem IsTubedExtension.exists_values (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing N.orientation τ ψ σ)
    (hT : IsFramedLinkTubes N.orientation fun j p => ψ (toSphereThree (T j p)))
    (μ lam : Fin k → C(Circle, ↥(⋃ j, coreCircle fun p => ψ (toSphereThree (T j p)))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = ψ (toSphereThree (T j (1, (z : ℂ)))))
    (hlam : ∀ j z, (lam j z : N.carrier) = ψ (toSphereThree (T j (z, 1))))
    {u : SingularSimplex ↥(⋃ j, coreCircle fun p => ψ (toSphereThree (T j p)))ᶜ 1 → ℝ}
    (hu : IsClosedOn u univ) :
    ∃ d : Fin G.numComponents → ℝ,
      (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) ∧
        ∀ j, u (circleEdge (μ j)) = d (π' j) ∧
          u (circleEdge (lam j)) =
            ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (π' j) := by
  obtain ⟨d, hd, hval⟩ := h.exists_eq_sum hτ g (h.iUnion_coreCircle ψ) hu
  have hTs := g.isFramedLinkTubes_of_comp h.off hT
  refine ⟨d, hd, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨hc, hdd, hlk⟩ := h.exists_meridian_linkingNumber hTs j
    rw [hval _ hdd hc (hdd (π' j)).periodic_left (μ j) fun t => hμ j _]
    simp [hlk]
  · obtain ⟨hc, hdd, hlk⟩ := h.exists_longitude_linkingNumber hTs j
    rw [hval _ hdd hc (hdd (π' j)).periodic_left (lam j) fun t => hlam j _]
    simp [hlk, mulVec, dotProduct]

/-- Numbers that the linking matrix carries to zero on the first link are the values on the
meridians of a closed cochain of the complement of the further components. -/
theorem IsTubedExtension.exists_closed (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing N.orientation τ ψ σ)
    (hT : IsFramedLinkTubes N.orientation fun j p => ψ (toSphereThree (T j p)))
    (μ : Fin k → C(Circle, ↥(⋃ j, coreCircle fun p => ψ (toSphereThree (T j p)))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = ψ (toSphereThree (T j (1, (z : ℂ)))))
    {d : Fin G.numComponents → ℝ}
    (hd : ∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) :
    ∃ u : SingularSimplex ↥(⋃ j, coreCircle fun p => ψ (toSphereThree (T j p)))ᶜ 1 → ℝ,
      IsClosedOn u univ ∧ ∀ j, u (circleEdge (μ j)) = d (π' j) := by
  obtain ⟨u, hu, hval⟩ := h.exists_closed_sum hτ g (h.iUnion_coreCircle ψ) hd
  refine ⟨u, hu, fun j => ?_⟩
  obtain ⟨hc, hdd, hlk⟩ :=
    h.exists_meridian_linkingNumber (g.isFramedLinkTubes_of_comp h.off hT) j
  rw [hval _ hdd hc (hdd (π' j)).periodic_left (μ j) fun t => hμ j _]
  simp [hlk]

end SpatialFramedLink

end Canon
