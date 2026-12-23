/-
Isotopic graphs in a closed manifold have the same surgery invariants.
-/
import Canon.Homfly.GraphBasis.Proofs.Closed.Reading
import Canon.Homfly.GraphBasis.Proofs.Closed.Unique
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FamilyIsotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# The surgery invariant of isotopic graphs

Let a ribbon graph in a closed connected manifold move by isotopy.  For a short time it stays among
the points that come from the exterior of one surgery link in space, so the motion can be seen in
space beside the link, where the value of the graph with the link is an invariant of isotopy.  Hence
the surgery invariant of the graph does not change.

## Main results

* `ReshetikhinTuraev.exists_isIsotopic_union`: a family of graphs seen in space.
* `ReshetikhinTuraev.exists_gluing_mapsTo`: surgery about a graph.
* `ReshetikhinTuraev.isGraphInvariant_iff_of_isotopic`: isotopic graphs have the same invariants.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace ReshetikhinTuraev

universe w x v u v' u'

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {f : EuclideanSpace ℝ (Fin 3) → N}
  {W : Opens (EuclideanSpace ℝ (Fin 3))} {χ : ℝ × ℝ × ℝ → N} {U : Set (ℝ × ℝ × ℝ)}

omit [IsManifold (𝓡 3) ∞ N] in
/-- **An embedding read in space.**  Let `f` be an injective local diffeomorphism of the open set
`W` of space.  An embedding of an open set is, where it has values in `f(W)`, the composite of `f`
and an embedding into `W`. -/
theorem exists_isEmbeddingOn_opens [Nonempty W]
    (hf : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f W)
    (hχ : IsEmbeddingOn (𝓡 3) χ U) :
    ∃ χ' : ℝ × ℝ × ℝ → W, IsEmbeddingOn (𝓡 3) χ' (U ∩ χ ⁻¹' (f '' W)) ∧
      ∀ p ∈ U ∩ χ ⁻¹' (f '' W), f (χ' p) = χ p := by
  classical
  set q : N → EuclideanSpace ℝ (Fin 3) := invFunOn f W
  have hV : IsOpen (f '' W) := Manifold.isOpen_image_of_isLocalDiffeomorphAt W.isOpen hf
  have hU₁ : IsOpen (U ∩ χ ⁻¹' (f '' W)) :=
    hχ.smooth.continuousOn.isOpen_inter_preimage hχ.isOpen hV
  let χ' : ℝ × ℝ × ℝ → W := fun p =>
    if h : q (χ p) ∈ W then ⟨q (χ p), h⟩ else Classical.arbitrary W
  have hval : ∀ p ∈ U ∩ χ ⁻¹' (f '' W), (χ' p : EuclideanSpace ℝ (Fin 3)) = q (χ p) :=
    fun p hp => congrArg Subtype.val (dif_pos (invFunOn_mem hp.2))
  have hfχ : ∀ p ∈ U ∩ χ ⁻¹' (f '' W), f (χ' p) = χ p := fun p hp =>
    (congrArg f (hval p hp)).trans (invFunOn_eq hp.2)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ' (U ∩ χ ⁻¹' (f '' W)) := fun p hp => by
    refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
    have hq : ContMDiffAt (𝓡 3) (𝓡 3) ∞ q (χ p) := by
      obtain ⟨x, hx, e⟩ := hp.2
      exact e ▸ (Manifold.isLocalDiffeomorphAt_invFunOn W.isOpen hinj hx (hf x hx)).contMDiffAt
    exact (hq.comp_contMDiffWithinAt p ((hχ.smooth p hp.1).mono inter_subset_left)).congr hval
      (hval p hp)
  refine ⟨χ', ⟨hU₁, hsm, fun p hp p' hp' e => hχ.injOn hp.1 hp'.1 ?_, fun p hp => ?_⟩, hfχ⟩
  · rw [← hfχ p hp, ← hfχ p' hp', e]
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) χ' p :=
      (hsm.contMDiffAt (hU₁.mem_nhds hp)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (f ∘ (Subtype.val : W → _)) (χ' p) :=
      ((hf _ (χ' p).2).mdifferentiableAt (by simp)).comp (χ' p)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    have he : (f ∘ (Subtype.val : W → _)) ∘ χ' =ᶠ[𝓝 p] χ :=
      Filter.eventually_of_mem (hU₁.mem_nhds hp) hfχ
    have h := hχ.immersed p hp.1
    rw [← he.mfderiv_eq, mfderiv_comp p hfd hd] at h
    exact Injective.of_comp h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph) in
/-- **A diagram pulled back to space.**  An embedded diagram inside the image of the open set `W`
of space under a map `f` that is an injective local diffeomorphism there is carried by `f` from the
same diagram embedded in `W`. -/
theorem isCarriedBy_map_embedded {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (R : D.Realisation) (Λ : D.graph.Labelling κ Coupon)
    (hf : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hχ : IsEmbeddingOn (𝓡 3) χ U) (hU : D.support ⊆ U)
    {χ' : ℝ × ℝ × ℝ → W} {U' : Set (ℝ × ℝ × ℝ)} (hχ' : IsEmbeddingOn (𝓡 3) χ' U')
    (hU' : D.support ⊆ U') (he : ∀ p ∈ U', f (χ' p) = χ p) :
    EmbeddedRibbonGraph.IsCarriedBy f
      ((R.embedded Λ hχ' hU' D.not_isFree_empty).map contMDiff_subtype_val
        Subtype.val_injective (Canon.injective_mfderiv_opens_val_of_isManifold W)).1
      (R.embedded Λ hχ hU D.not_isFree_empty).1 := by
  have hfd : ∀ x : W, MDifferentiableAt (𝓡 3) (𝓡 3) f x := fun x =>
    (hf x x.2).mdifferentiableAt (by simp)
  have hvd : ∀ x : W, MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : W → _) x := fun x =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hχd : ∀ p ∈ U', MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) χ' p := fun p hp =>
    (hχ'.smooth.contMDiffAt (hχ'.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have key : ∀ b : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), b.proj ∈ U' →
      tangentMap (𝓡 3) (𝓡 3) f (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → _)
        (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) χ' b)) = tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) χ b := by
    intro b hb
    rw [← tangentMap_comp_at b (hvd _) (hχd _ hb)]
    refine (tangentMap_comp_at b (hfd _) ((hvd _).comp _ (hχd _ hb))).symm.trans ?_
    have h : f ∘ (Subtype.val : W → _) ∘ χ' =ᶠ[𝓝 b.proj] χ :=
      Filter.eventually_of_mem (hχ'.isOpen.mem_nhds hb) he
    exact Bundle.TotalSpace.ext h.self_of_nhds
      (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq b.2))
  refine .of_tangentMap_eq (.refl _) (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i t => ?_) (fun i t ht => ?_) fun c q hq => ?_
  · exact key _ (hU' (D.strand_mem_support_or _ (Or.inl (Diagram.Realisation.loopIndex D i).2)))
  · exact key _ (hU' (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht))))
  · have hq' : q ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    show f (R.coupon hχ' hU' c q).1 = R.coupon hχ hU c q
    rw [R.coupon_eq hχ' hU' c hq', R.coupon_eq hχ hU c hq']
    exact he _ (hU' (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ ((bijOn_shear
      (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hq')⟩)))

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph) in
/-- **A family pulled back to space.**  The ends of a family of diagrams inside the image of the
open set `W` of space under a map `f` that is an injective local diffeomorphism there are carried by
`f` from graphs in `W`, and these graphs are isotopic beside every graph off `W`. -/
theorem exists_isIsotopic_union [Nonempty W]
    (hf : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f W)
    (hχ : IsEmbeddingOn (𝓡 3) χ U)
    (G : Diagram.Family (Boundary.empty : Boundary C) Boundary.empty univ)
    (Λ : G.graph.Labelling κ Coupon)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, (G.diagram s (mem_univ s)).support ⊆ U)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo χ (G.diagram s (mem_univ s)).support (f '' W)) :
    ∃ (R₀ : (G.diagram 0 (mem_univ 0)).Realisation) (R₁ : (G.diagram 1 (mem_univ 1)).Realisation)
      (S₀ S₁ : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      EmbeddedRibbonGraph.IsCarriedBy f S₀.1 (R₀.embedded Λ hχ
        (hG 0 (left_mem_Icc.2 zero_le_one)) (Diagram.not_isFree_empty _)).1 ∧
      EmbeddedRibbonGraph.IsCarriedBy f S₁.1 (R₁.embedded Λ hχ
        (hG 1 (right_mem_Icc.2 zero_le_one)) (Diagram.not_isFree_empty _)).1 ∧
      S₀.1.image ⊆ W ∧ S₁.1.image ⊆ W ∧
      ∀ (K : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        Disjoint K.1.image W → ∀ (h₀ : Disjoint K.1.image S₀.1.image)
          (h₁ : Disjoint K.1.image S₁.1.image), (K.union S₀ h₀).IsIsotopic (K.union S₁ h₁) := by
  obtain ⟨χ', hχ', he⟩ := exists_isEmbeddingOn_opens hf hinj hχ
  have hG' : ∀ s ∈ Icc (0 : ℝ) 1,
      (G.diagram s (mem_univ s)).support ⊆ U ∩ χ ⁻¹' (f '' W) := fun s hs p hp =>
    ⟨hG s hs hp, hW s hs hp⟩
  obtain ⟨R₀, R₁, hstep⟩ :=
    Published2.Links.RibbonGraph.exists_isotopyStep_of_support_subset G Λ hχ' hG'
  have hval : ∀ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) W,
      (S.map contMDiff_subtype_val Subtype.val_injective
        (Canon.injective_mfderiv_opens_val_of_isManifold W)).1.image ⊆ W := fun S => by
    rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  refine ⟨R₀, R₁, _, _,
    isCarriedBy_map_embedded R₀ Λ hf hχ _ hχ' (hG' 0 (left_mem_Icc.2 zero_le_one)) he,
    isCarriedBy_map_embedded R₁ Λ hf hχ _ hχ' (hG' 1 (right_mem_Icc.2 zero_le_one)) he,
    hval _, hval _, fun K hK h₀ h₁ => ?_⟩
  have hK' : Disjoint K.1.image (range (Subtype.val : W → EuclideanSpace ℝ (Fin 3))) := by
    rwa [Subtype.range_val]
  exact (Relation.EqvGen.rel _ _ (.of_hasPieces
    (EmbeddedRibbonGraph.hasPieces_union_comm _ _ h₀))).trans _ _ _
    ((Relation.EqvGen.rel _ _ (hstep.map_union contMDiff_subtype_val Subtype.val_injective
      (Canon.injective_mfderiv_opens_val_of_isManifold W) K hK')).trans _ _ _
      (Relation.EqvGen.rel _ _ (.of_hasPieces
        (EmbeddedRibbonGraph.hasPieces_union_comm _ _ h₁.symm))))

/-- **Surgery about a drawing.**  A closed connected manifold is the result of surgery on a framed
link in space such that a given drawing lies among the points that come from the exterior of the
link in space. -/
theorem exists_gluing_mapsTo {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    (P : InManifold.Drawing C M.orientation) :
    ∃ (L : Canon.SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Canon.SphereThree → M.carrier) (σ : Fin L.numComponents → ℝ × ℂ → M.carrier),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
        L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ ∧
        MapsTo P.chart P.diagram.support ((ψ ∘ Canon.toSphereThree) '' L.toLink.imageᶜ) := by
  obtain ⟨m, L, Tb, φ, Λ, κ, h⟩ := CGP.exists_isSurgeryPresentation P.graph
  obtain ⟨τ, σ, hτ, hg⟩ := h.exists_gluing
  refine ⟨Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1, τ, φ, σ, hτ, hg, fun p hp => ?_⟩
  have hp' : P.chart p ∈ h.drawing.graph.support := by
    rw [h.drawing_graph, P.support_graph]
    exact mem_image_of_mem _ hp
  rw [h.drawing.support_graph] at hp'
  obtain ⟨q, hq, e⟩ := hp'
  refine ⟨Skein.ofCoords3 q, fun hL => disjoint_left.1 h.disjoint_image_rest hL
    (mem_image_of_mem _ hq), ?_⟩
  rw [← e]
  show φ (Canon.toSphereThree (Skein.ofCoords3 q)) = φ (CGP.sphereChart q)
  rw [CGP.sphereChart_eq_stereoInv, Knot.toSphereThree_eq_stereoInv]

/-- At times near a time at which a family of diagrams lies in an open set it lies there. -/
theorem eventually_support_subset {A B : Boundary C} (F : Diagram.Family A B univ) {t₀ : ℝ}
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (h : (F.diagram t₀ (mem_univ t₀)).support ⊆ O) :
    ∀ᶠ t in 𝓝 t₀, (F.diagram t (mem_univ t)).support ⊆ O := by
  have hs : ∀ r, Continuous (F.strand r) := fun r =>
    (contDiffOn_univ.1 (by simpa using F.strand_contDiffOn r)).continuous
  have hp : ∀ c, Continuous (F.plaque c) := fun c =>
    (contDiffOn_univ.1 (by simpa using F.plaque_contDiffOn c)).continuous
  have h₁ : ∀ r, ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (t, s) ∈ O := fun r =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs' =>
      (hs r).continuousAt.eventually (hO.mem_nhds
        (h (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs'⟩))))
  have h₂ : ∀ c, ∀ᶠ t in 𝓝 t₀, ∀ q ∈ unitSquare, F.plaque c (t, q) ∈ O := fun c =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq =>
      (hp c).continuousAt.eventually (hO.mem_nhds
        (h (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))))
  filter_upwards [Filter.eventually_all.2 h₁, Filter.eventually_all.2 h₂] with t ht ht'
  rintro p (hp | hp)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact ht r s hs
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact ht' c q hq

/-- The part of a family of diagrams between two times. -/
def _root_.RibbonGraphB.Diagram.Family.segment {A B : Boundary C} (F : Diagram.Family A B univ)
    (a b : ℝ) : Diagram.Family A B univ where
  graph := F.graph
  colouring := F.colouring
  strand r p := F.strand r (a + p.1 * (b - a), p.2)
  framing r p := F.framing r (a + p.1 * (b - a), p.2)
  plaque c p := F.plaque c (a + p.1 * (b - a), p.2)
  strand_contDiffOn r := (F.strand_contDiffOn r).comp (by fun_prop) fun _ _ => by simp
  framing_contDiffOn r := (F.framing_contDiffOn r).comp (by fun_prop) fun _ _ => by simp
  plaque_contDiffOn c := (F.plaque_contDiffOn c).comp (by fun_prop) fun _ _ => by simp
  exists_diagram t _ := F.exists_diagram (a + t * (b - a)) (mem_univ _)

/-- The drawing with another diagram in the domain of its chart. -/
def _root_.RibbonGraphB.InManifold.Drawing.redraw {o : Manifold.Orientation (𝓡 3) N}
    (P : InManifold.Drawing C o) (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (h : D.support ⊆ P.nhd) : InManifold.Drawing C o :=
  ⟨(D, P.1.2), P.2.1, h, P.2.2.2⟩

section Value

variable {k : Type w} [Field k] {V : Type u} [Category.{v} V] [Abelian V] [Linear k V]
  [MonoidalCategory V] [MonoidalPreadditive V] [MonoidalLinear k V] [RigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V] [Canon.IsModularCategory k V]
  [Fintype (Canon.SimpleClass V)] [∀ s : Canon.SimpleClass V, Canon.HasScalarEnd_o k s.rep] {D : k}
  {M : Type x} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

open Canon.RibbonValue in
/-- **A family off the surgery link keeps the invariant.**  Let surgery on a framed link in space
give a model of `M`.  If a family of diagrams in a chart of `M` stays among the points that come
from the exterior of the link in space, the graphs at its ends have the same invariants. -/
theorem eq_of_family (X : Canon.ClosedOrientedManifold 3) (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e) (L : Canon.SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → X.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ) (P : InManifold.Drawing V o)
    (G : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty univ)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, (G.diagram s (mem_univ s)).support ⊆ P.nhd)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (e.symm ∘ P.chart) (G.diagram s (mem_univ s)).support
      ((ψ ∘ Canon.toSphereThree) '' L.toLink.imageᶜ)) {z z' : k}
    (hz : IsGraphInvariant k (TensorCat.otherTwist V) D
      (P.redraw (G.diagram 0 (mem_univ 0)) (hG 0 (left_mem_Icc.2 zero_le_one))).graph 0 z)
    (hz' : IsGraphInvariant k (TensorCat.otherTwist V) D
      (P.redraw (G.diagram 1 (mem_univ 1)) (hG 1 (right_mem_Icc.2 zero_le_one))).graph 0 z') :
    z = z' := by
  have hL : L.toFramedLink.image = L.toLink.image := L.toFramedLink_image_eq
  let W : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨L.toLink.imageᶜ, L.toLink.isCompact_image.isClosed.isOpen_compl⟩
  have : Nonempty W := by
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 L.toLink.isCompact_image.ne_univ
    exact ⟨x, hx⟩
  obtain ⟨R₀, R₁, S₀, S₁, hc₀, hc₁, hS₀, hS₁, hiso⟩ := exists_isIsotopic_union
    (W := W) (f := ψ ∘ Canon.toSphereThree)
    (fun x hx => hg.isLocalDiffeomorphAt_comp_toSphereThree hx) hg.injOn_comp_toSphereThree
    (P.isEmbeddingOn_comp e.symm) G (G.diagram 0 (mem_univ 0)).colourLabelling hG hW
  have hd : ∀ S : Canon.Skein.RibbonLevel.ClosedGraph V, S.1.image ⊆ W →
      Disjoint L.toFramedLink.image S.1.image := fun S hS => by
    rw [hL]
    exact disjoint_right.2 fun x hx => hS hx
  rw [SkeinStructure.GraphBasis.eq_valueWithLoops_of_reading hz X e he _ rfl R₀ L S₀ (hd _ hS₀)
      hτ hg hc₀,
    SkeinStructure.GraphBasis.eq_valueWithLoops_of_reading hz' X e he _ rfl R₁ L S₁ (hd _ hS₁)
      hτ hg hc₁, valueWithLoops_of_disjoint (hd _ hS₀), valueWithLoops_of_disjoint (hd _ hS₁)]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => congrArg _ (value_eq_of_isIsotopic
    (hiso _ ?_ _ _)))
  rw [Canon.FramedLink.image_toRibbonGraph, hL]
  exact disjoint_compl_right

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {T T' : InManifold V M.orientation} {z z' : k}

open SkeinStructure (IsGraphInvariant.isModular IsGraphInvariant.isSimpleObject
  IsGraphInvariant.sq_eq)
open RibbonSkein.EmbeddedRibbonGraph in
/-- **A deformation inside one drawing keeps the invariant.** -/
theorem eq_of_isDrawnIsotopy (h : IsDrawnIsotopy T T')
    (hz : IsGraphInvariant k (TensorCat.otherTwist V) D T 0 z)
    (hz' : IsGraphInvariant k (TensorCat.otherTwist V) D T' 0 z') : z = z' := by
  obtain ⟨P, P', F, hn, hc, h0, h1, hs, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  set E := F.extendTime with hEdef
  have hE : ∀ t, (E.diagram t (mem_univ t)).support ⊆ P.nhd := fun t =>
    hs (Real.smoothTransition t) ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  choose ζ hζ using fun t => SkeinStructure.GraphBasis.exists_isGraphInvariant
    (IsGraphInvariant.isModular hz) (IsGraphInvariant.isSimpleObject hz)
    (IsGraphInvariant.sq_eq hz) (P.redraw (E.diagram t (mem_univ t)) (hE t)).graph
  have hgraph : ∀ {D D' : Diagram (Boundary.empty : Boundary V) Boundary.empty}
      {h : D.support ⊆ P.nhd} {h' : D'.support ⊆ P.nhd}, D = D' →
      (P.redraw D h).graph = (P.redraw D' h').graph := by
    rintro _ _ _ _ rfl
    rfl
  have hloc : IsLocallyConstant ζ := (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => by
    obtain ⟨L, τ, ψ, σ, hτ, hg, hW⟩ := exists_gluing_mapsTo
      (P.redraw (E.diagram t₀ (mem_univ t₀)) (hE t₀))
    have hV : IsOpen ((ψ ∘ Canon.toSphereThree) '' L.toLink.imageᶜ) :=
      Manifold.isOpen_image_of_isLocalDiffeomorphAt L.toLink.isCompact_image.isClosed.isOpen_compl
        fun x hx => hg.isLocalDiffeomorphAt_comp_toSphereThree hx
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_support_subset E
      (P.contMDiffOn_chart.continuousOn.isOpen_inter_preimage P.isOpen_nhd hV)
      fun p hp => ⟨hE t₀ hp, hW hp⟩)
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((E.segment t₀ t).diagram s (mem_univ s)).support ⊆
        P.nhd ∩ P.chart ⁻¹' ((ψ ∘ Canon.toSphereThree) '' L.toLink.imageᶜ) := fun s hs =>
      hball (t₀ + s * (t - t₀)) (by
        have := convex_ball t₀ δ (Metric.mem_ball_self hδ) ht (sub_nonneg.2 hs.2) hs.1 (by ring)
        convert this using 1
        simp only [smul_eq_mul]
        ring)
    refine (eq_of_family M.toOther (Diffeomorph.refl (𝓡 3) M.carrier ∞) ?_ L hτ hg P
      (E.segment t₀ t) (fun s hs p hp => (hseg s hs hp).1) (fun s hs p hp => (hseg s hs hp).2)
      (D := D) (z := ζ t₀) (z' := ζ t) ?_ ?_).symm
    · exact (Manifold.Orientation.preserves_toOther_iff ..).2 fun p =>
        M.orientation.preservesAt_id p
    · refine (hgraph ?_).symm ▸ hζ t₀
      exact ((E.segment t₀ t).eq_diagram (mem_univ 0) (by
        simp [Diagram.Family.shape_diagram, Diagram.Family.shapeAt, Diagram.Family.segment])).symm
    · refine (hgraph ?_).symm ▸ hζ t
      exact ((E.segment t₀ t).eq_diagram (mem_univ 1) (by
        simp [Diagram.Family.shape_diagram, Diagram.Family.shapeAt, Diagram.Family.segment])).symm
  have hshape : ∀ {u v : ℝ}, Real.smoothTransition u = v → F.shapeAt v = E.shapeAt u := by
    rintro u _ rfl
    rfl
  have e0 : (P.redraw (E.diagram 0 (mem_univ 0)) (hE 0)).graph = P.graph :=
    hgraph (h' := P.support_subset_nhd) (E.eq_diagram (mem_univ 0)
      (h0 ▸ hshape Real.smoothTransition.zero)).symm
  have e1 : (P.redraw (E.diagram 1 (mem_univ 1)) (hE 1)).graph = P'.graph := by
    refine (hgraph (h' := hn ▸ P'.support_subset_nhd) (E.eq_diagram (mem_univ 1)
      (h1 ▸ hshape Real.smoothTransition.one)).symm).trans ?_
    exact congrArg InManifold.Drawing.graph
      (Subtype.ext (Prod.ext rfl (Prod.ext hn.symm hc.symm)))
  exact (SkeinStructure.GraphBasis.isGraphInvariant_unique hz (e0 ▸ hζ 0)).trans
    ((hloc.apply_eq_of_preconnectedSpace 0 1).trans
      (SkeinStructure.GraphBasis.isGraphInvariant_unique (e1 ▸ hζ 1) hz'))

end Value

section Isotopic

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {T T' : InManifold C M.orientation} {z : k}

open SkeinStructure (IsGraphInvariant.isModular IsGraphInvariant.isSimpleObject
  IsGraphInvariant.sq_eq)
open RibbonSkein.EmbeddedRibbonGraph SkeinStructure.GraphBasis in
/-- **Isotopic graphs have the same invariants.** -/
theorem isGraphInvariant_iff_of_isotopic (h : Isotopic T T') :
    IsGraphInvariant k θ D T 0 z ↔ IsGraphInvariant k θ D T' 0 z := by
  have key : ∀ {T T' : InManifold C M.orientation} {z : k},
      ((∃ Φ, IsAmbientIsotopy Φ T T') ∨ IsDrawnIsotopy T T') → IsGraphInvariant k θ D T 0 z →
        IsGraphInvariant k θ D T' 0 z := by
    rintro T T' z (⟨Φ, hΦ, h0, hdiff, hT⟩ | h) hz
    · choose e he using hdiff
      obtain rfl : (fun t => ⇑(e t)) = Φ := funext he
      have ho := M.orientation.preserves_of_diffeomorph_family e hΦ (Diffeomorph.ext h0) 1
      have := isGraphInvariant_mapDiffeomorph hz (e 1) ho
      rwa [show T.mapDiffeomorph (e 1) ho = T' from
        InManifold.ext_figure (Prod.ext hT.1.symm hT.2.symm)] at this
    · have hmod := IsGraphInvariant.isModular hz
      obtain ⟨z', hz'⟩ := exists_isGraphInvariant hmod (IsGraphInvariant.isSimpleObject hz)
        (IsGraphInvariant.sq_eq hz) T'
      suffices z = z' by rwa [this]
      have hF : TensorCat.IsFusion k C := hmod.1.1
      obtain ⟨a, rfl⟩ := hF.abelian
      have := hF.monoidalPreadditiveB
      have : MonoidalLinear k C := hF.monoidalLinear
      obtain ⟨rigid⟩ := hF.rigid
      let : RigidCategory C :=
        { toRightRigidCategory := ‹RightRigidCategory C›
          toLeftRigidCategory := rigid.toLeftRigidCategory }
      let := TensorCat.toOtherRibbonCategory θ hmod.1.2
      have : Canon.IsModularCategory k C := hmod.toOtherModular k
      have : Finite (Canon.SimpleClass C) :=
        Canon.IsMultifusionCategory.finite_simpleClass (k := k)
      let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
      have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
        TensorCat.hasScalarEnd_other k (IsGraphInvariant.isSimpleObject hz s.rep inferInstance)
      have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
      rw [← htw] at hz hz'
      exact eq_of_isDrawnIsotopy h hz hz'
  induction h with
  | rel T T' h =>
    refine ⟨key h, fun hz' => ?_⟩
    obtain ⟨z₁, hz₁⟩ := exists_isGraphInvariant (IsGraphInvariant.isModular hz')
      (IsGraphInvariant.isSimpleObject hz') (IsGraphInvariant.sq_eq hz') T
    obtain rfl := hasUniqueInvariant (IsGraphInvariant.isModular hz') M T' z z₁ hz' (key h hz₁)
    exact hz₁
  | refl => exact .rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Isotopic

end ReshetikhinTuraev
