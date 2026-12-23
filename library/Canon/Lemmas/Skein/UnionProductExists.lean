/-
Existence and uniqueness of the product of disjoint union on the skein module at `A = -1`.
-/
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.ClopenPiece
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.UnionProduct

/-!
# Existence and uniqueness of the product of disjoint union at `A = -1`

In an oriented 3-manifold, exactly one bilinear map on the skein module over `ℂ` at `A = -1`
sends the classes of two disjoint framed links to the class of their union.  It is unique, and
commutative, associative and unital, because framed links can be moved apart at `A = -1`.

For its existence, the value on two framed links is the class of the union of two disjoint links
with homotopic cores.  That this respects a skein relation is checked over the connected
component of the coordinate ball of the relation: there the skein module is isomorphic to the
skein algebra of the fundamental group by a map which turns unions into products, and the parts
of the links outside this component are spectators.

## Main statements

* `Skein.SkeinModule.bilinear_ext_of_disjoint`: bilinear maps which agree on disjoint links are
  equal at `A = -1`.
* `Skein.SkeinModule.existsUnique_bilinear_union`: existence and uniqueness of the product.
* `Skein.SkeinModule.bilinear_union_laws`: its laws.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
  (hE : Module.finrank ℝ E = 3)

omit [IsManifold I ∞ M] [T2Space M] in
variable (I) in
include I in
/-- The connected component of a point, as a connected clopen set. -/
private theorem exists_connected_clopen [FiniteDimensional ℝ E] (p : M) :
    ∃ U : TopologicalSpace.Opens M, IsClosed (U : Set M) ∧ ConnectedSpace U ∧ p ∈ U := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  exact ⟨⟨connectedComponent p, isOpen_connectedComponent⟩, isClosed_connectedComponent,
    Subtype.connectedSpace isConnected_connectedComponent, mem_connectedComponent⟩

include hE

/-- At `A = -1`, two bilinear maps on the skein module of an oriented 3-manifold which agree on
the classes of disjoint framed links are equal. -/
theorem bilinear_ext_of_disjoint {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N]
    [Module R N] {μ μ' : SkeinModule o R (-1) →ₗ[R] SkeinModule o R (-1) →ₗ[R] N}
    (h : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      μ (mk o R (-1) L) (mk o R (-1) L') = μ' (mk o R (-1) L) (mk o R (-1) L')) :
    μ = μ' := by
  refine hom_ext o R (-1) fun L => hom_ext o R (-1) fun L' => ?_
  obtain ⟨L₁, L₂, L'', h₁, h₂, hd, hu⟩ := exists_mk_eq_mk_disjoint o hE R L L'
  rw [← h₁, ← h₂]
  exact h L₁ L₂ L'' hd hu

/-- A connected oriented 3-manifold has a bilinear product of disjoint union, read off from the
skein algebra of its fundamental group. -/
theorem exists_bilinear_union_of_connectedSpace [ConnectedSpace M] :
    ∃ μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (mk o ℂ (-1) L) (mk o ℂ (-1) L') = mk o ℂ (-1) L'' := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  have he2 := (isUnionAlgebra_of_forall_eq_prod x (fun γ => -CharacterVariety.GroupSkeinAlgebra.of ℂ γ) he).2
  simp only [LinearEquiv.coe_coe] at he2
  exact ⟨((LinearMap.mul ℂ _).compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap,
    fun L L' L'' hd hu => by simp [← he2 L L' L'' hd hu]⟩

open Classical in
/-- The class of the union of two disjoint framed links with cores homotopic to those of `L` and
`L'`; it does not depend on their choice. -/
private def unionClass (L L' : FramedLink I M) : SkeinModule o ℂ (-1) :=
  mk o ℂ (-1) (FramedLink.exists_hasHomotopicCores_disjoint hE L L').choose_spec.choose_spec.choose

/-- The value of `unionClass` on any two disjoint links with homotopic cores. -/
private theorem unionClass_eq {L L' L₁ L₂ L'' : FramedLink I M} (h₁ : L.HasHomotopicCores L₁)
    (h₂ : L'.HasHomotopicCores L₂) (hd : Disjoint (L₁ : Set M) (L₂ : Set M))
    (hu : (L'' : Set M) = (L₁ : Set M) ∪ (L₂ : Set M)) :
    unionClass o hE L L' = mk o ℂ (-1) L'' := by
  obtain ⟨k₁, k₂, hkd, hku⟩ :=
    (FramedLink.exists_hasHomotopicCores_disjoint hE L L').choose_spec.choose_spec.choose_spec
  exact ((k₁.symm.trans h₁).union (k₂.symm.trans h₂) hkd hku hd hu).mk_eq o hE ℂ

private theorem unionClass_congr {L₁ L₂ : FramedLink I M} (h : L₁.HasHomotopicCores L₂)
    (X : FramedLink I M) : unionClass o hE L₁ X = unionClass o hE L₂ X := by
  obtain ⟨K, K', K'', hK, hK', hd, hu⟩ := FramedLink.exists_hasHomotopicCores_disjoint hE L₂ X
  rw [unionClass_eq o hE (h.trans hK) hK' hd hu, unionClass_eq o hE hK hK' hd hu]

private theorem unionClass_comm (L L' : FramedLink I M) :
    unionClass o hE L L' = unionClass o hE L' L := by
  obtain ⟨K, K', K'', hK, hK', hd, hu⟩ := FramedLink.exists_hasHomotopicCores_disjoint hE L L'
  rw [unionClass_eq o hE hK hK' hd hu,
    unionClass_eq o hE hK' hK hd.symm (hu.trans (union_comm _ _))]

/-- Over a connected clopen piece `U`, with the part outside `U` fixed, `unionClass` depends
linearly on the class of the part in `U`. -/
private theorem exists_linearMap_unionClass (Lp X : FramedLink I M) {U : TopologicalSpace.Opens M}
    (hU : IsClosed (U : Set M)) [ConnectedSpace U] :
    ∃ Θ : SkeinModule (o.restrictOpens U) ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ (L : FramedLink I M) (K : FramedLink I U), (L : Set M) \ U = (Lp : Set M) \ U →
        (K : Set U) = Subtype.val ⁻¹' (L : Set M) →
        Θ (mk (o.restrictOpens U) ℂ (-1) K) = unionClass o hE L X := by
  obtain ⟨μ, hμ⟩ := exists_bilinear_union_of_connectedSpace (o.restrictOpens U) hE
  let V : TopologicalSpace.Opens M := ⟨(U : Set M)ᶜ, hU.isOpen_compl⟩
  have hV : IsClosed (V : Set M) := U.isOpen.isClosed_compl
  -- the parts of the second link, and those of `Lp` outside `U`
  obtain ⟨XU, hXU⟩ := X.exists_coe_eq_preimage_val hU
  obtain ⟨XV, hXV⟩ := X.exists_coe_eq_preimage_val hV
  obtain ⟨PV, hPV⟩ := Lp.exists_coe_eq_preimage_val hV
  obtain ⟨Y₁, Y₂, Y, hY₁, hY₂, hYd, hYu⟩ := FramedLink.exists_hasHomotopicCores_disjoint hE PV XV
  obtain ⟨S, hS⟩ := Y.exists_coe_eq_image_val
  have hdS : Disjoint (range (Subtype.val : U → M)) (S : Set M) := by
    rw [hS, Subtype.range_coe, disjoint_left]
    rintro x hx ⟨y, -, rfl⟩
    exact y.2 hx
  refine ⟨unionRight (o.restrictOpens U) o ℂ (-1) Subtype.val S ∘ₗ
    μ.flip (mk (o.restrictOpens U) ℂ (-1) XU), fun L K hL hK => ?_⟩
  obtain ⟨X₁, X₂, X'', hX₁, hX₂, hXd, hXu⟩ :=
    FramedLink.exists_hasHomotopicCores_disjoint hE K XU
  rw [LinearMap.comp_apply, LinearMap.flip_apply, hX₁.mk_eq (o.restrictOpens U) hE ℂ,
    hX₂.mk_eq (o.restrictOpens U) hE ℂ, hμ X₁ X₂ X'' hXd hXu]
  -- the links in `M`
  obtain ⟨A, hA⟩ := X₁.exists_coe_eq_image_val
  obtain ⟨A', hA'⟩ := Y₁.exists_coe_eq_image_val
  obtain ⟨B, hB⟩ := X₂.exists_coe_eq_image_val
  obtain ⟨B', hB'⟩ := Y₂.exists_coe_eq_image_val
  obtain ⟨KM, hKM⟩ := K.exists_coe_eq_image_val
  obtain ⟨PM, hPM⟩ := PV.exists_coe_eq_image_val
  obtain ⟨XM, hXM⟩ := XU.exists_coe_eq_image_val
  obtain ⟨XN, hXN⟩ := XV.exists_coe_eq_image_val
  have hout : ∀ {S₁ : Set U} {S₂ : Set V},
      Disjoint (Subtype.val '' S₁ : Set M) (Subtype.val '' S₂) := by
    intro S₁ S₂
    rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact y.2 (by rw [hy]; exact x.2)
  have hLu : (L : Set M) = (KM : Set M) ∪ (PM : Set M) := by
    have hV' : (L : Set M) ∩ V = (Lp : Set M) ∩ V := hL
    rw [hKM, hPM, hK, hPV, image_preimage_eq_inter_range, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype, Subtype.range_coe_subtype]
    change (L : Set M) = (L : Set M) ∩ U ∪ (Lp : Set M) ∩ V
    rw [← hV']
    exact (inter_union_compl _ _).symm
  have hXu' : (X : Set M) = (XM : Set M) ∪ (XN : Set M) := by
    rw [hXM, hXN, hXU, hXV, image_preimage_eq_inter_range, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype, Subtype.range_coe_subtype]
    exact (inter_union_compl _ _).symm
  have hAA : Disjoint (A : Set M) (A' : Set M) := by rw [hA, hA']; exact hout
  have hBB : Disjoint (B : Set M) (B' : Set M) := by rw [hB, hB']; exact hout
  have hW₁ := FramedLink.coe_union hAA
  have hW₂ := FramedLink.coe_union hBB
  have h₁ : L.HasHomotopicCores (A.union A') :=
    (hX₁.subtype_val hKM hA).union (hY₁.subtype_val hPM hA')
      (by rw [hKM, hPM]; exact hout) hLu hAA hW₁
  have h₂ : X.HasHomotopicCores (B.union B') :=
    (hX₂.subtype_val hXM hB).union (hY₂.subtype_val hXN hB')
      (by rw [hXM, hXN]; exact hout) hXu' hBB hW₂
  have hd : Disjoint ((A.union A' : FramedLink I M) : Set M) (B.union B' : FramedLink I M) := by
    rw [hW₁, hW₂, hA, hA', hB, hB', disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨(disjoint_image_iff Subtype.val_injective).2 hXd, hout⟩,
      hout.symm, (disjoint_image_iff Subtype.val_injective).2 hYd⟩
  rw [unionClass_eq o hE h₁ h₂ hd (FramedLink.coe_union hd)]
  refine unionRight_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves U) hdS ?_
  rw [FramedLink.coe_union hd, hW₁, hW₂, hA, hA', hB, hB', hS, hXu, hYu, image_union, image_union]
  exact union_union_union_comm _ _ _ _

/-- In an oriented 3-manifold some bilinear map on the skein module over `ℂ` at `A = -1` sends
the classes of two disjoint framed links to the class of their union. -/
theorem exists_bilinear_union_neg_one :
    ∃ μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (mk o ℂ (-1) L) (mk o ℂ (-1) L') = mk o ℂ (-1) L'' := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have T : ∀ X : FramedLink I M, ∃ T : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ L, T (mk o ℂ (-1) L) = unionClass o hE L X := by
    intro X
    refine ⟨lift o ℂ (-1) (fun L => unionClass o hE L X)
      (fun L L' h => unionClass_congr o hE (.of_isotopic h) X) (fun Lp L0 Li h => ?_)
      (fun L L' h => ?_), fun L => lift_mk _ _ _ _ _ _ _ _⟩
    · obtain ⟨p, hp⟩ := h.preimage_val
      obtain ⟨U, hU, hUc, hpU⟩ := exists_connected_clopen I p
      obtain ⟨htriple, h0, hi⟩ := hp U hU hpU
      obtain ⟨Θ, hΘ⟩ := exists_linearMap_unionClass o hE Lp X hU
      obtain ⟨Kp, hKp⟩ := Lp.exists_coe_eq_preimage_val hU
      obtain ⟨K0, hK0⟩ := L0.exists_coe_eq_preimage_val hU
      obtain ⟨Ki, hKi⟩ := Li.exists_coe_eq_preimage_val hU
      rw [← hΘ Lp Kp rfl hKp, ← hΘ L0 K0 h0 hK0, ← hΘ Li Ki hi hKi,
        mk_skeinTriple (o.restrictOpens U) ℂ (-1) (htriple Kp K0 Ki hKp hK0 hKi), map_add,
        map_smul, map_smul]
    · obtain ⟨p, hp⟩ := h.preimage_val
      obtain ⟨U, hU, hUc, hpU⟩ := exists_connected_clopen I p
      obtain ⟨htriv, h'⟩ := hp U hU hpU
      obtain ⟨Θ, hΘ⟩ := exists_linearMap_unionClass o hE L X hU
      obtain ⟨K, hK⟩ := L.exists_coe_eq_preimage_val hU
      obtain ⟨K', hK'⟩ := L'.exists_coe_eq_preimage_val hU
      rw [← hΘ L K rfl hK, ← hΘ L' K' h' hK',
        mk_trivialUnion (o.restrictOpens U) ℂ (-1) (htriv K K' hK hK'), map_neg, map_smul]
  choose T hT using T
  have hval : ∀ L X, T X (mk o ℂ (-1) L) = T L (mk o ℂ (-1) X) := fun L X => by
    rw [hT, hT, unionClass_comm]
  refine ⟨lift o ℂ (-1) T (fun X X' h => hom_ext o ℂ (-1) fun L => ?_)
    (fun Xp X0 Xi h => hom_ext o ℂ (-1) fun L => ?_)
    (fun X X' h => hom_ext o ℂ (-1) fun L => ?_), fun L L' L'' hd hu => ?_⟩
  · rw [hval L X, hval L X', mk_eq_of_isotopic o ℂ (-1) h]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hval L Xp, hval L X0,
      hval L Xi,
      mk_skeinTriple o ℂ (-1) h, map_add, map_smul, map_smul]
  · rw [LinearMap.neg_apply, LinearMap.smul_apply, hval L X', hval L X, mk_trivialUnion o ℂ (-1) h,
      map_neg, map_smul]
  · rw [lift_mk, hT, unionClass_comm]
    exact unionClass_eq o hE (.refl L) (.refl L') hd hu

/-- Exactly one bilinear map on the skein module over `ℂ` at `A = -1` of an oriented 3-manifold
sends the classes of two disjoint framed links to the class of their union. -/
theorem existsUnique_bilinear_union :
    ∃! μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (mk o ℂ (-1) L) (mk o ℂ (-1) L') = mk o ℂ (-1) L'' := by
  obtain ⟨μ, hμ⟩ := exists_bilinear_union_neg_one o hE
  refine ⟨μ, hμ, fun μ' hμ' => bilinear_ext_of_disjoint o hE fun L L' L'' hd hu => ?_⟩
  rw [hμ L L' L'' hd hu, hμ' L L' L'' hd hu]

/-- The product of disjoint union is commutative and associative, and the class of the empty
link is its unit. -/
theorem bilinear_union_laws
    {μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1)}
    (hμ : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
      μ (mk o ℂ (-1) L) (mk o ℂ (-1) L') = mk o ℂ (-1) L'') :
    (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      ∀ x, μ (mk o ℂ (-1) ∅) x = x := by
  have hcomm : μ = μ.flip := bilinear_ext_of_disjoint o hE fun L L' L'' hd hu => by
    rw [LinearMap.flip_apply, hμ L L' L'' hd hu,
      hμ L' L L'' hd.symm (hu.trans (union_comm _ _))]
  refine ⟨fun x y => LinearMap.congr_fun₂ hcomm x y, ?_, ?_⟩
  · have hlinks : ∀ L L' L'' : FramedLink I M,
        μ (μ (mk o ℂ (-1) L) (mk o ℂ (-1) L')) (mk o ℂ (-1) L'') =
          μ (mk o ℂ (-1) L) (μ (mk o ℂ (-1) L') (mk o ℂ (-1) L'')) := by
      intro L L' L''
      obtain ⟨K₁, K₂, W, h₁, h₂, hd, hu⟩ :=
        FramedLink.exists_hasHomotopicCores_disjoint hE L L'
      obtain ⟨W', K₃, Z, hW, h₃, hd', hu'⟩ :=
        FramedLink.exists_hasHomotopicCores_disjoint hE W L''
      obtain ⟨A, B, hA, hB, hAB, huAB⟩ := hW.exists_parts hd hu
      rw [(h₁.trans hA).mk_eq o hE ℂ, (h₂.trans hB).mk_eq o hE ℂ, h₃.mk_eq o hE ℂ,
        hμ A B W' hAB huAB, hμ W' K₃ Z hd' hu']
      have hd2 : Disjoint (A : Set M) K₃ ∧ Disjoint (B : Set M) K₃ := by
        rwa [huAB, disjoint_union_left] at hd'
      have hBK := FramedLink.coe_union hd2.2
      rw [hμ B K₃ _ hd2.2 hBK]
      refine (hμ A _ Z ?_ ?_).symm
      · rw [hBK, disjoint_union_right]
        exact ⟨hAB, hd2.1⟩
      · rw [hBK, hu', huAB, union_assoc]
    have h₁ : ∀ (L L' : FramedLink I M) z,
        μ (μ (mk o ℂ (-1) L) (mk o ℂ (-1) L')) z = μ (mk o ℂ (-1) L) (μ (mk o ℂ (-1) L') z) :=
      fun L L' => LinearMap.congr_fun (hom_ext o ℂ (-1)
        (g' := μ (mk o ℂ (-1) L) ∘ₗ μ (mk o ℂ (-1) L')) (hlinks L L'))
    have h₂ : ∀ (L : FramedLink I M) y z,
        μ (μ (mk o ℂ (-1) L) y) z = μ (mk o ℂ (-1) L) (μ y z) :=
      fun L y z => LinearMap.congr_fun (hom_ext o ℂ (-1)
        (g := μ.flip z ∘ₗ μ (mk o ℂ (-1) L)) (g' := μ (mk o ℂ (-1) L) ∘ₗ μ.flip z)
        fun L' => h₁ L L' z) y
    exact fun x y z => LinearMap.congr_fun (hom_ext o ℂ (-1)
      (g := μ.flip z ∘ₗ μ.flip y) (g' := μ.flip (μ y z)) fun L => h₂ L y z) x
  · refine fun x => LinearMap.congr_fun (?_ : μ (mk o ℂ (-1) ∅) = LinearMap.id) x
    refine hom_ext o ℂ (-1) fun L => hμ ∅ L L ?_ ?_
    · rw [FramedLink.coe_empty]
      exact empty_disjoint _
    · rw [FramedLink.coe_empty, empty_union]

end Skein.SkeinModule
