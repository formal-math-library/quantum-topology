/-
A bordered piece with a Seifert fibred interior is Seifert fibred.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Lemmas.NormalSurfaces.TorusFamily.AbsorbProduct
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Canon.Lemmas.Topology.PathAvoidBall
import Canon.Manifold3.GeometricDecomposition.Proofs.SeifertCore
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# A bordered piece with a fibred interior

If the interior of a bordered piece is Seifert fibred, so is the piece.  An end torus that is
compressible would confine the pushed manifold, and with it a torus injective on fundamental
groups, to a solid torus or a cell; so it is incompressible, its projection along the collar makes
the boundary component behind it a torus whose group commutes with its own, and it is parallel to
that component.  The manifold is thus homeomorphic to the part that the end tori bound, which the
fibres and product half collars fibre.

Route: in place of the classification of open Seifert fibred spaces, end tori over a compact part
of the space of fibres and parallelism of incompressible tori to the boundary.

## Main results

* `Manifold3.SeifertInterior.nonempty_seifertFibration`
* `Manifold3.SeifertInterior.nonempty_seifertFibration_of_compl`
-/

open Set Function Topology
open scoped unitInterval Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsBorderedPiece IsInnerTorus IsParallelBy)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace Manifold3.SeifertInterior

/-- No map of the torus to the circle is injective on fundamental groups. -/
theorem not_injective_map_torus_circle (g : C(Circle × Circle, Circle)) (p : Circle × Circle) :
    ¬ Injective (FundamentalGroup.map g p) := fun h => by
  have : IsCyclic (FundamentalGroup Circle (g p)) :=
    isCyclic_of_surjective (Circle.fundamentalGroupEquiv (g p)).symm.toMonoidHom
      (Circle.fundamentalGroupEquiv (g p)).symm.surjective
  let T : FundamentalGroup (Circle × Circle) p ≃* Multiplicative (ℤ × ℤ) :=
    (FundamentalGroup.torusEquiv p.1 p.2).trans (MulEquiv.prodMultiplicative ℤ ℤ).symm
  have : IsCyclic (FundamentalGroup (Circle × Circle) p) := isCyclic_of_injective _ h
  obtain ⟨v, hv⟩ := (isCyclic_of_surjective T.toMonoidHom T.surjective).exists_generator
  obtain ⟨a, ha⟩ := hv (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
  obtain ⟨b, hb⟩ := hv (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))
  obtain ⟨ha1, ha2⟩ := Prod.ext_iff.1 (congrArg Multiplicative.toAdd ha)
  obtain ⟨hb1, hb2⟩ := Prod.ext_iff.1 (congrArg Multiplicative.toAdd hb)
  simp only [toAdd_zpow, toAdd_ofAdd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha1 ha2 hb1 hb2
  have h1 : v.toAdd.2 = 0 := (mul_eq_zero.1 ha2).resolve_left fun h => by simp [h] at ha1
  simp [h1] at hb2

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

omit [CompactSpace X] in
/-- The complement of the image of a compact set with connected complement under an open
embedding is connected. -/
theorem isPreconnected_compl_image {P : Type*} [TopologicalSpace P] [Nonempty P] {G : P → X}
    (hG : IsOpenEmbedding G) {C : Set P} (hC : IsCompact C) (hCc : IsPreconnected Cᶜ) :
    IsPreconnected (G '' C)ᶜ := by
  have hZ : IsOpen (G '' C)ᶜ := (hC.image hG.continuous).isClosed.isOpen_compl
  have hGC : G '' Cᶜ ⊆ (G '' C)ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    exact hq (hG.injective he ▸ hq')
  intro u v hu hv huv hnu hnv
  by_contra hno
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
  suffices key : ∀ u v : Set X, IsOpen u → IsOpen v → (G '' C)ᶜ ⊆ u ∪ v →
      (∀ x, x ∉ (G '' C)ᶜ ∩ (u ∩ v)) → G '' Cᶜ ⊆ u → (G '' C)ᶜ ∩ v = ∅ by
    rcases (hCc.image G hG.continuous.continuousOn).subset_or_subset (hZ.inter hu) (hZ.inter hv)
      (disjoint_left.2 fun x hx hx' => hno x ⟨hx.1, hx.2, hx'.2⟩)
      (fun x hx => (huv (hGC hx)).imp (fun h => ⟨hGC hx, h⟩) fun h => ⟨hGC hx, h⟩) with h | h
    · exact hnv.ne_empty (key u v hu hv huv hno fun x hx => (h hx).2)
    · exact hnu.ne_empty (key v u hv hu (union_comm u v ▸ huv)
        (fun x hx => hno x ⟨hx.1, hx.2.2, hx.2.1⟩) fun x hx => (h hx).2)
  intro u v hu hv huv hno hGu
  have hcl : IsClopen ((G '' C)ᶜ ∩ v) := by
    refine ⟨⟨?_⟩, hZ.inter hv⟩
    have : ((G '' C)ᶜ ∩ v)ᶜ = (G '' C)ᶜ ∩ u ∪ range G := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ G '' C
        · exact .inr (image_subset_range _ _ h)
        · exact .inl ⟨h, (huv h).resolve_right fun hv => hx ⟨h, hv⟩⟩
      · rintro (⟨hx, hxu⟩ | ⟨q, rfl⟩) hxv
        · exact hno x ⟨hx, hxu, hxv.2⟩
        · exact hno _ ⟨hxv.1, hGu ⟨q, fun hq => hxv.1 ⟨q, hq, rfl⟩, rfl⟩, hxv.2⟩
    rw [this]
    exact (hZ.inter hu).union hG.isOpen_range
  rcases isClopen_iff.1 hcl with h | h
  · exact h
  · obtain ⟨q⟩ := (inferInstance : Nonempty P)
    have hq : G q ∈ (G '' C)ᶜ ∩ v := h ▸ mem_univ _
    exact absurd ⟨hq.1, hGu ⟨q, fun hqC => hq.1 ⟨q, hqC, rfl⟩, rfl⟩, hq.2⟩ (hno _)

section End

variable (hX : IsBorderedPiece X) (K : Canon.CollarPush 3 X) {d : (Circle × Circle) × ℝ → X}
  (hd : IsOpenEmbedding d) (hdi : range d ⊆ Canon.manifoldInterior 3 X) {A Ω : Set X}
  (hA : IsOpen A) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hdis : Disjoint A Ω)
  (hun : A ∪ Ω = (range fun k => d (k, 0))ᶜ)
  (hside : ∀ k s, (0 < s → d (k, s) ∈ Ω) ∧ (s < 0 → d (k, s) ∈ A))
  (hKA : range (K.push (1 / 4)) ⊆ A) (hbd : (Ω ∩ Canon.manifoldBoundary 3 X).Nonempty)

include hX hA hΩ hdis hun hKA hbd in
omit [ConnectedSpace X] in
/-- The middle lies in no compact part of an open set of the interior that has a connected
complement there and maps to the circle injectively on fundamental groups. -/
theorem false_of_middle_subset [ConnectedSpace X] {P : Type} [TopologicalSpace P] [Nonempty P]
    {G : P → X} (hG : IsOpenEmbedding G) (hGi : range G ⊆ Canon.manifoldInterior 3 X) {C : Set P}
    (hC : IsCompact C) (hCc : IsPreconnected Cᶜ) (h : C(P, Circle))
    (hh : ∀ q, Injective (FundamentalGroup.map h q))
    (ht : (range fun k => d (k, 0)) ⊆ G '' C) : False := by
  have hZ := isPreconnected_compl_image hG hC hCc
  obtain ⟨g, hgΩ, hgb⟩ := hbd
  have hg : g ∈ (G '' C)ᶜ := fun hg => hgb (hGi (image_subset_range _ _ hg))
  have hZΩ : (G '' C)ᶜ ⊆ Ω := hZ.subset_right_of_subset_union hA hΩ hdis
    (fun x hx => hun.ge fun hxt => hx (ht hxt)) ⟨g, hg, hgΩ⟩
  have hKG : range (K.push (1 / 4)) ⊆ range G := fun x hx => image_subset_range _ _
    (not_not.1 fun hx' => disjoint_left.1 hdis (hKA hx) (hZΩ hx'))
  obtain ⟨j, -, -, hji⟩ := hX.exists_torus
  obtain ⟨ψ, -, hψv, hψh⟩ :=
    NormalSurfaces.TorusFamily.exists_pushIn K (s := 1 / 4) (by norm_num) (by norm_num)
  choose f hf using fun k => hKG (mem_range_self (j k))
  let f' : C(Circle × Circle, P) := ⟨f, hG.isInducing.continuous_iff.2
    (((K.continuous_push.comp (Continuous.prodMk_right (1 / 4 : ℝ))).comp j.continuous).congr
      fun k => (hf k).symm)⟩
  have hGf : (⟨G, hG.continuous⟩ : C(P, X)).comp f' =
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldInterior 3 X, X)).comp ψ).comp j :=
    ContinuousMap.ext fun k => (hf k).trans (hψv _).symm
  have hfi : Injective (FundamentalGroup.map f' (1, 1)) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := (⟨G, hG.continuous⟩ : C(P, X))) <| by
      rw [hGf]
      refine Canon.fundamentalGroup_map_injective_of_homotopic ?_ (hji (1, 1))
      have := ContinuousMap.Homotopic.comp hψh (ContinuousMap.Homotopic.refl j)
      rwa [ContinuousMap.id_comp] at this
  refine not_injective_map_torus_circle (h.comp f') (1, 1) fun u v huv => hfi (hh _ ?_)
  rwa [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at huv

include hX hd hdi hA hΩ hdis hun hKA hbd in
/-- The middle is injective on fundamental groups. -/
theorem injective_middle (k₀ : Circle × Circle) :
    Injective (FundamentalGroup.map
      (⟨fun k => d (k, 0), hd.continuous.comp (by fun_prop)⟩ : C(Circle × Circle, X)) k₀) := by
  classical
  have := hX.isIrreducible.1.secondCountable
  obtain ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ := cs
  let U : Set X := Canon.manifoldInterior 3 X
  have hv : IsOpenEmbedding (Subtype.val : U → X) :=
    Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  let vM : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let e : Canon.Torus × ℝ → U := fun p => ⟨d p, hdi (mem_range_self p)⟩
  have he : IsOpenEmbedding e := .of_comp _ hv hd
  let i₀ : C(Circle × Circle, U) := ⟨fun k => e (k, 0), he.continuous.comp (by fun_prop)⟩
  -- the interior is injective in the manifold
  obtain ⟨ψ, -, hψv, -⟩ :=
    NormalSurfaces.TorusFamily.exists_pushIn K (s := 1 / 4) (by norm_num) (by norm_num)
  have hGm : ∀ z : I × U, K.push ((z.1 : ℝ) * (1 / 4)) z.2 ∈ U := fun z => by
    rcases z.1.2.1.lt_or_eq with h | h
    · exact not_not.1 (K.push_notMem_boundary (mul_pos h (by norm_num))
        ((mul_le_of_le_one_left (by norm_num) z.1.2.2).trans (by norm_num)) _)
    · rw [← h, zero_mul, K.push_zero]; exact z.2.2
  have hvi : ∀ y : U, Injective (FundamentalGroup.map vM y) := fun y => by
    refine Canon.fundamentalGroup_map_injective_of_comp (g := ψ) ?_
    refine Canon.fundamentalGroup_map_injective_of_homotopic (f := ContinuousMap.id U) ⟨?_⟩
      (Canon.fundamentalGroup_map_id_injective y)
    exact
      { toFun := fun z => ⟨K.push ((z.1 : ℝ) * (1 / 4)) z.2, hGm z⟩
        continuous_toFun := (K.continuous_push.comp (by fun_prop : Continuous
          fun z : I × U => (((z.1 : ℝ) * (1 / 4)), (z.2 : X)))).subtype_mk hGm
        map_zero_left := fun z => Subtype.ext (by simp [K.push_zero])
        map_one_left := fun z => Subtype.ext (by simp [vM, hψv]) }
  by_contra hnot
  have hnot' : ¬ Injective (FundamentalGroup.map i₀ k₀) := fun h => hnot fun u v huv => by
    refine h (hvi _ ?_)
    rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
    exact huv
  have hmid : ∀ F : Set U, (range fun k => e (k, 0)) ⊆ F →
      (range fun k => d (k, 0)) ⊆ Subtype.val '' F := fun F hF => by
    rintro _ ⟨k, rfl⟩
    exact ⟨e (k, 0), hF (mem_range_self k), rfl⟩
  have : ConnectedSpace Circle := Circle.connectedSpace
  rcases NormalSurfaces.CompressedTorus.exists_tube_or_ball
    hX.isIrreducible.isIrreducible_manifoldInterior.toManifold3 he k₀ hnot' with
    ⟨coord, hcoord, hcoordb⟩ | ⟨b, hb, hbT⟩
  · obtain ⟨G, hG, hcoordG⟩ := id hcoord
    let c : C(Circle, Circle × ℂ) := ⟨fun z => (z, 0), by fun_prop⟩
    refine false_of_middle_subset hX K hA hΩ hdis hun hKA hbd (hv.comp hG)
      (range_subset_iff.2 fun z => (G z).2) (C := univ ×ˢ Metric.closedBall (0 : ℂ) 1)
      (isCompact_univ.prod (isCompact_closedBall _ _)) ?_ ⟨Prod.fst, continuous_fst⟩
      (fun q => Canon.fundamentalGroup_map_injective_of_comp (g := c) <|
        Canon.fundamentalGroup_map_injective_of_homotopic (f := ContinuousMap.id (Circle × ℂ))
          ⟨{ toFun := fun z => (z.2.1, (1 - ((z.1 : ℝ) : ℂ)) * z.2.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => by simp
             map_one_left := fun z => by simp [c] }⟩
          (Canon.fundamentalGroup_map_id_injective q)) ?_
    · rw [compl_prod_eq_union, compl_univ, empty_prod, empty_union]
      exact isPreconnected_univ.prod ((isPathConnected_compl_closedBall
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
        zero_le_one).isConnected.isPreconnected)
    · rw [image_comp]
      refine hmid _ fun y hy => ?_
      obtain ⟨s, -, hs⟩ := hcoordb.superset hy
      exact ⟨(s.1, (s.2 : ℂ)), ⟨trivial, s.2.2⟩, (hcoordG s).symm.trans hs⟩
  · refine false_of_middle_subset hX K hA hΩ hdis hun hKA hbd (hv.comp hb)
      (range_subset_iff.2 fun z => (b z).2) (C := Metric.closedBall 0 1) (isCompact_closedBall _ _)
      (isPathConnected_compl_closedBall
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        zero_le_one).isConnected.isPreconnected (ContinuousMap.const _ 1)
      (fun q => injective_of_subsingleton _) ?_
    rw [image_comp]
    exact hmid _ hbT

include hX hd hdi hA hΩ hΩc hdis hun hside hKA hbd in
/-- **The far side is a product** that starts at the middle. -/
theorem exists_product_end (hKd : Disjoint (range (K.push (1 / 4))) (range d)) :
    ∃ Φ : (Circle × Circle) × I → X, Continuous Φ ∧ Injective Φ ∧
      (∀ k, Φ (k, 0) = d (k, 0)) ∧ range Φ = Ω ∪ range fun k => d (k, 0) := by
  classical
  let : ConnectedSpace Circle := Circle.connectedSpace
  have hM := hX.isIrreducible.1
  let t : C(Circle × Circle, X) := ⟨fun k => d (k, 0), hd.continuous.comp (by fun_prop)⟩
  have hinj := injective_middle hX K hd hdi hA hΩ hdis hun hKA hbd
  let Z : Set X := Ω ∪ range t
  have hZl : Z ⊆ K.collar '' {p | (p.2 : ℝ) < 1 / 4} := fun x hx => by
    rw [← not_not (a := x ∈ K.collar '' _), ← mem_compl_iff,
      ← NormalSurfaces.TorusFamily.range_push K (by norm_num) (by norm_num)]
    intro hxK
    rcases hx with h | ⟨k, rfl⟩
    · exact disjoint_left.1 hdis (hKA hxK) h
    · exact disjoint_left.1 hKd hxK (mem_range_self _)
  -- along the collar the closed far side goes to the boundary
  let e := K.isOpenEmbedding.isEmbedding.toHomeomorph
  let q : C(Z, Canon.manifoldBoundary 3 X × Ico (0 : ℝ) 1) :=
    ⟨fun z => e.symm ⟨z, image_subset_range _ _ (hZl z.2)⟩,
      e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hq : ∀ z, K.collar (q z) = z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨z, _⟩)
  let tZ : C(Circle × Circle, Z) := ⟨fun k => ⟨t k, .inr (mem_range_self k)⟩, by fun_prop⟩
  let b : C(Circle × Circle, Canon.manifoldBoundary 3 X) := ⟨fun k => (q (tZ k)).1, by fun_prop⟩
  have hr : ∀ z : I × (Circle × Circle),
      (1 - (z.1 : ℝ)) * ((q (tZ z.2)).2 : ℝ) ∈ Ico (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (by linarith [z.1.2.2]) (q _).2.2.1,
      (mul_le_of_le_one_left (q _).2.2.1 (by linarith [z.1.2.1])).trans_lt (q _).2.2.2⟩
  let ι₀ : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let H : ContinuousMap.Homotopy t (ι₀.comp b) :=
    { toFun := fun z => K.collar ((q (tZ z.2)).1, ⟨_, hr z⟩)
      continuous_toFun := K.isOpenEmbedding.continuous.comp (by fun_prop)
      map_zero_left := fun k => by
        refine Eq.trans ?_ (hq (tZ k))
        exact congrArg K.collar (Prod.ext rfl (Subtype.ext (by simp)))
      map_one_left := fun k => by
        refine Eq.trans ?_ (K.collar_zero (b k))
        exact congrArg K.collar (Prod.ext rfl (Subtype.ext (by simp))) }
  let p₀ : Circle × Circle := (1, 1)
  obtain ⟨⟨τ⟩, hab, hι₀⟩ := NormalSurfaces.TorusUniqueness.exists_torus_of_injective_map
    hX.isOrientableManifold b p₀ rfl
    (Canon.fundamentalGroup_map_injective_of_homotopic ⟨H⟩ (hinj p₀))
  set F : Set X := range t with hFdef
  have hF : IsInnerTorus F := ⟨⟨d, hd, hdi, rfl⟩,
    Canon.isPi1Injective_range (hd.isEmbedding.comp (isEmbedding_prodMkLeft 0))
      fun a l hl => Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ _).1
        (hinj a) _ (Path.Homotopic.Quotient.eq.2 hl))⟩
  let eF : Circle × Circle ≃ₜ F :=
    (hd.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
  let ιF : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨W, hW⟩ := hX.exists_isParallelBy_of_commute hF (eF p₀) (b p₀) τ hι₀ (H.evalAt p₀)
    fun u hu v hv => by
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨u, rfl⟩ := (Canon.fundamentalGroup_map_bijective_of_homeomorph eF p₀).2 u
      obtain ⟨v, rfl⟩ := hv
      have hu' : fundamentalGroupMulEquivOfPath (H.evalAt p₀)
          (FundamentalGroup.map ιF (eF p₀)
            (FundamentalGroup.map (eF : C(Circle × Circle, F)) p₀ u)) =
          FundamentalGroup.map ι₀ (b p₀) (FundamentalGroup.map b p₀ u) :=
        (congrArg _ (Canon.fundamentalGroup_map_comp_apply ιF
          (eF : C(Circle × Circle, F)) p₀ u).symm).trans
          ((FundamentalGroup.map_eq_mulEquivOfPath_evalAt H p₀ u).symm.trans
            (Canon.fundamentalGroup_map_comp_apply ι₀ b p₀ u))
      exact hu' ▸ (hab (FundamentalGroup.map b p₀ u) v).map (FundamentalGroup.map ι₀ (b p₀))
  obtain ⟨Φ, hΦ, hΦW, hΦ0, hΦ1⟩ := hW
  -- the second end lies on the far side
  obtain ⟨g, hgΩ, hgb⟩ := hbd
  have hZc : IsPreconnected Z := by
    refine hΩc.subset_closure subset_union_left (union_subset subset_closure ?_)
    rintro _ ⟨k, rfl⟩
    exact mem_closure_of_tendsto (((hd.continuous.comp (by fun_prop : Continuous
      fun s : ℝ => (k, s))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_nhdsWithin_of_forall fun s hs => (hside k s).1 hs)
  have hgG : g ∈ connectedComponentIn (Canon.manifoldBoundary 3 X) (b p₀) := by
    have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.1 hZc
    let zg : Z := ⟨g, .inl hgΩ⟩
    have hg : ((q zg).1 : X) = g := by
      have h0 : ((q zg).2 : ℝ) = 0 := K.eq_zero_of_mem _ ((hq zg).symm ▸ hgb)
      rw [← K.collar_zero (q zg).1]
      refine Eq.trans (congrArg K.collar ?_) (hq zg)
      exact Prod.ext rfl (Subtype.ext h0.symm)
    exact (isPreconnected_range (continuous_subtype_val.comp (continuous_fst.comp q.continuous))
      ).subset_connectedComponentIn ⟨tZ p₀, rfl⟩ (range_subset_iff.2 fun z => (q z).1.2) ⟨zg, hg⟩
  let S : Set X := Φ '' (univ ×ˢ Ioc 0 1)
  have hΦt : ∀ k s, Φ (k, s) ∈ range t → s = 0 := fun k s h => by
    obtain ⟨k', hk'⟩ := hΦ0.ge h
    exact (Prod.ext_iff.1 (hΦ.injective hk')).2.symm
  have hS : IsPreconnected S :=
    (isPreconnected_univ.prod isPreconnected_Ioc).image _ hΦ.continuous.continuousOn
  obtain ⟨k₁, hk₁⟩ := hΦ1.ge hgG
  have hSΩ : S ⊆ Ω := hS.subset_right_of_subset_union hA hΩ hdis (fun x hx => hun.ge fun hxt => by
      obtain ⟨⟨k, s⟩, ⟨-, hs⟩, rfl⟩ := hx
      exact hs.1.ne' (hΦt k s hxt))
    ⟨g, ⟨(k₁, 1), ⟨trivial, zero_lt_one, le_rfl⟩, hk₁⟩, hgΩ⟩
  have hrange : range Φ = Ω ∪ range t := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨k, s⟩, rfl⟩
      rcases s.2.1.eq_or_lt with h | h
      · obtain rfl : s = 0 := Subtype.ext h.symm
        exact .inr (hΦ0.le (mem_range_self k))
      · exact .inl (hSΩ ⟨(k, s), ⟨trivial, h, s.2.2⟩, rfl⟩)
    · refine fun x hx => interior_subset (hΩc.subset_left_of_subset_union isOpen_interior
        (isCompact_range hΦ.continuous).isClosed.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) (fun y hy => ?_)
        ⟨g, hgΩ, ?_⟩ hx)
      · by_cases hyΦ : y ∈ range Φ
        · left
          obtain ⟨⟨k, s⟩, rfl⟩ := hyΦ
          have hs0 : s ≠ 0 := fun h => hun.le (.inr hy) (hΦ0.le ⟨k, by rw [h]⟩)
          by_cases hs1 : s = 1
          · subst hs1
            exact mem_interior_iff_mem_nhds.2
              (NormalSurfaces.TorusFamily.range_mem_nhds_boundary_end hΦ hM (fun k => by
                obtain ⟨k', hk'⟩ := hΦ0.le (mem_range_self k)
                exact hk' ▸ hdi (mem_range_self _)) hΦ1 k)
          · exact interior_maximal (image_subset_range _ _)
              (NormalSurfaces.TorusFamily.isOpen_product_off_ends hΦ hM).1
              ⟨(k, s), ⟨hs0, hs1⟩, rfl⟩
        · exact .inr hyΦ
      · exact hk₁ ▸ mem_interior_iff_mem_nhds.2
          (NormalSurfaces.TorusFamily.range_mem_nhds_boundary_end hΦ hM (fun k => by
            obtain ⟨k', hk'⟩ := hΦ0.le (mem_range_self k)
            exact hk' ▸ hdi (mem_range_self _)) hΦ1 k₁)
    · rintro x hx
      obtain ⟨k, rfl⟩ := hΦ0.ge hx
      exact mem_range_self _
  let e₀ : Circle × Circle ≃ₜ F :=
    (hΦ.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph.trans (Homeomorph.setCongr hΦ0)
  let coord : Circle × Circle ≃ₜ Circle × Circle := eF.trans e₀.symm
  refine ⟨fun z => Φ (coord z.1, z.2), hΦ.continuous.comp (by fun_prop),
    hΦ.injective.comp (coord.injective.prodMap injective_id), fun k => ?_, ?_⟩
  · exact congrArg Subtype.val (e₀.apply_symm_apply (eF k))
  · rw [show (fun z : (Circle × Circle) × I => Φ (coord z.1, z.2)) = Φ ∘ Prod.map coord id from rfl,
      (coord.surjective.prodMap surjective_id).range_comp, hrange]
    rfl

end End

/-- A space with disc neighbourhoods times a discrete one has disc neighbourhoods. -/
theorem hasDiscNhds_discrete_prod {ι F : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace F] (hF : HasDiscNhds F) : HasDiscNhds (ι × F) := fun x => by
  obtain ⟨g, hg, hgx⟩ := hF x.2
  refine ⟨fun z => (x.1, g z), (isEmbedding_prodMkRight x.1).comp hg, ?_⟩
  refine Filter.mem_of_superset (prod_mem_nhds (isOpen_discrete {x.1} |>.mem_nhds rfl) hgx) ?_
  rintro ⟨i, y⟩ ⟨rfl : i = x.1, z, rfl⟩
  exact ⟨z, rfl⟩

/-- **A bordered piece with a Seifert fibred interior is Seifert fibred.** -/
theorem nonempty_seifertFibration (hX : IsBorderedPiece X) (hXo : IsOrientableManifold X)
    (S : SeifertFibration (Canon.manifoldInterior 3 X)) : Nonempty (SeifertFibration X) := by
  classical
  let : ConnectedSpace Circle := Circle.connectedSpace
  obtain ⟨K⟩ := hX.isIrreducible.1.nonempty_collarPush
  obtain ⟨ι, hι, d, A, Ω, hd, hdi, hfib, hA, hΩ, hΩc, hdis, hun, hside, hKA, hKd, hbd, hpair,
    hcov⟩ := exists_endTori K S
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  choose Φ hΦc hΦi hΦ0 hΦr using fun i => exists_product_end hX K (hd i) (hdi i) (hA i) (hΩ i)
    (hΩc i) (hdis i) (hun i) (hside i) (hKA i) (hbd i) (hKd i)
  let D : (ι × (Circle × Circle)) × ℝ → X := fun p => d p.1.1 (p.1.2, p.2)
  let Ψ : (ι × (Circle × Circle)) × I → X := fun p => Φ p.1.1 (p.1.2, p.2)
  have hmemΨ : ∀ i k s, Φ i (k, s) ∈ Ω i ∪ range (d i) := fun i k s =>
    ((hΦr i).le (mem_range_self (k, s))).imp id fun ⟨k', hk'⟩ => ⟨_, hk'⟩
  have hsame : ∀ {i j x}, x ∈ Ω i ∪ range (d i) → x ∈ Ω j ∪ range (d j) → i = j :=
    fun {i j x} hi hj => by_contra fun h => disjoint_left.1 (hpair h) hi hj
  have hDc : Continuous D := (continuous_prod_of_discrete_left
    (f := fun q : ι × ((Circle × Circle) × ℝ) => d q.1 q.2)).2 (fun i => (hd i).continuous)
      |>.comp (by fun_prop : Continuous fun p : (ι × (Circle × Circle)) × ℝ => (p.1.1, p.1.2, p.2))
  have hD : IsOpenEmbedding D := by
    refine .of_continuous_injective_isOpenMap hDc ?_ ?_
    · rintro ⟨⟨i, k⟩, s⟩ ⟨⟨j, k'⟩, s'⟩ h
      obtain rfl : i = j := hsame (.inr (mem_range_self (k, s))) (.inr ⟨_, h.symm⟩)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hd i).injective h)
      exact Prod.ext (Prod.ext rfl h1) h2
    · intro V hV
      have : D '' V = ⋃ i, d i '' ((fun q => ((i, q.1), q.2)) ⁻¹' V) := by
        ext x
        simp only [mem_image, mem_iUnion, mem_preimage]
        exact ⟨fun ⟨⟨⟨i, k⟩, s⟩, hp, hx⟩ => ⟨i, (k, s), hp, hx⟩,
          fun ⟨i, q, hq, hx⟩ => ⟨((i, q.1), q.2), hq, hx⟩⟩
      rw [this]
      exact isOpen_iUnion fun i => (hd i).isOpenMap _ (hV.preimage (by fun_prop))
  -- the part that the tori one level back bound
  let Q : Set X := (⋃ i, Ω i ∪ d i '' {p | -1 < p.2})ᶜ
  have hQc : IsCompact Q := (isClosed_compl_iff.2 (isOpen_iUnion fun i => (hΩ i).union
    ((hd i).isOpenMap _ (isOpen_lt continuous_const continuous_snd)))).isCompact
  have hmem : ∀ i k s, d i (k, s) ∈ Q ↔ s ≤ -1 := fun i k s => by
    refine ⟨fun h => not_lt.1 fun hs => h (mem_iUnion.2 ⟨i, .inr ⟨(k, s), hs, rfl⟩⟩),
      fun hs h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain rfl : j = i := hsame (hj.imp id fun ⟨q, _, hq⟩ => ⟨q, hq⟩) (.inr (mem_range_self _))
    rcases hj with hj | ⟨q, hq, he⟩
    · exact disjoint_left.1 (hdis j) ((hside j k s).2 (by linarith)) hj
    · rw [(hd j).injective he] at hq
      exact absurd hq (not_lt.2 hs)
  have hΨc : Continuous Ψ := (continuous_prod_of_discrete_left
    (f := fun q : ι × ((Circle × Circle) × I) => Φ q.1 q.2)).2 (fun i => hΦc i)
      |>.comp (by fun_prop : Continuous
        fun p : (ι × (Circle × Circle)) × I => (p.1.1, p.1.2, p.2))
  obtain ⟨g⟩ := NormalSurfaces.TorusFamily.exists_homeomorph_absorbed_product hQc hD (Ψ := Ψ) hΨc
    (fun ⟨⟨i, k⟩, s⟩ ⟨⟨j, k'⟩, s'⟩ h => by
      obtain rfl : i = j := hsame (hmemΨ i k s)
        ((show Φ i (k, s) = Φ j (k', s') from h).symm ▸ hmemΨ j k' s')
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦi i h)
      exact Prod.ext (Prod.ext rfl h1) h2)
    (fun k => hΦ0 k.1 k.2)
    (fun ⟨⟨i, k⟩, s⟩ ⟨⟨⟨j, k'⟩, r⟩, hr⟩ => by
      obtain rfl : j = i := hsame (hmemΨ j k' r) (.inr ⟨_, hr.symm⟩)
      refine not_lt.1 fun hs => ?_
      rcases (hΦr j).le (mem_range_self (k', r)) with h | ⟨k'', hk''⟩
      · exact disjoint_left.1 (hdis j) ((hside j k s).2 hs)
          ((show Φ j (k', r) = d j (k, s) from hr) ▸ h)
      · exact hs.ne ((Prod.ext_iff.1 ((hd j).injective (hk''.trans hr))).2.symm))
    (disjoint_left.2 fun x hx ⟨⟨⟨i, k⟩, s⟩, he⟩ => by
      subst he
      rcases (hΦr i).le (mem_range_self (k, s)) with h | ⟨k', hk'⟩
      · exact hx (mem_iUnion.2 ⟨i, .inl h⟩)
      · exact hx (mem_iUnion.2 ⟨i, .inr ⟨(k', 0), by norm_num, hk'⟩⟩))
    (fun p _ => hmem p.1.1 p.1.2 p.2) (fun k => (hmem k.1 k.2 _).2 (by norm_num))
  have hall : Q ∪ D '' {p | p.2 ∈ Icc (-1 : ℝ) 0} ∪ range Ψ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ Q
    · exact .inl (.inl hx)
    obtain ⟨i, h | ⟨⟨k, s⟩, hs, rfl⟩⟩ := mem_iUnion.1 (not_not.1 hx)
    · obtain ⟨⟨k, s⟩, hk⟩ := (hΦr i).ge (.inl h)
      exact .inr ⟨((i, k), s), hk⟩
    · rcases le_or_gt s 0 with h0 | h0
      · exact .inl (.inr ⟨((i, k), s), ⟨hs.le, h0⟩, rfl⟩)
      · obtain ⟨⟨k', s'⟩, hk⟩ := (hΦr i).ge (.inl ((hside i k s).1 h0))
        exact .inr ⟨((i, k'), s'), hk⟩
  let eQ : X ≃ₜ Q := ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr hall.symm)).trans g
  have hQo : IsOrientableManifold Q := hXo.of_homeomorph eQ
  have hQU : Q ⊆ Canon.manifoldInterior 3 X := fun x hx => not_not.1 fun hb => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hb)
    exact hx (mem_iUnion.2 ⟨i, .inl hi⟩)
  suffices h : Nonempty (SeifertFibration Q) from h.map fun F => F.map eQ.symm
  -- the fibres off the end levels
  let O : Set X := (range Ψ ∪ D '' {p | p.2 ∈ Icc (-1 : ℝ) 0})ᶜ
  have hOo : IsOpen O := by
    have : Finite ι := hι
    have hband : {p : (ι × (Circle × Circle)) × ℝ | p.2 ∈ Icc (-1 : ℝ) 0} =
        univ ×ˢ Icc (-1 : ℝ) 0 := by ext p; simp
    exact ((isCompact_range hΨc).union
      ((hband ▸ isCompact_univ.prod isCompact_Icc).image hDc)).isClosed.isOpen_compl
  have hOQ : O ⊆ Q := fun x hx =>
    ((hall.ge (mem_univ x)).resolve_right fun h => hx (.inl h)).resolve_right fun h => hx (.inr h)
  have hmemO : ∀ i k s, d i (k, s) ∈ O ↔ s < -1 := fun i k s => by
    refine ⟨fun h => ((hmem i k s).1 (hOQ h)).lt_of_ne fun h' =>
      h (.inr ⟨((i, k), s), ⟨h'.ge, by linarith⟩, rfl⟩), fun hs h => ?_⟩
    rcases h with ⟨⟨⟨j, k'⟩, r⟩, hr⟩ | ⟨p, hp, hpe⟩
    · obtain rfl : j = i := hsame ((show Φ j (k', r) = d i (k, s) from hr) ▸ hmemΨ j k' r)
        (.inr (mem_range_self _))
      rcases (hΦr j).le ⟨(k', r), hr⟩ with h | ⟨k'', hk''⟩
      · exact disjoint_left.1 (hdis j) ((hside j k s).2 (by linarith)) h
      · exact absurd (Prod.ext_iff.1 ((hd j).injective hk'')).2 (by simp; linarith)
    · have := congrArg Prod.snd (hD.injective (show D p = D ((i, k), s) from hpe))
      rw [mem_ofPred_eq, this] at hp
      linarith [hp.1]
  have hlevel : ∀ i p (y z : Canon.manifoldInterior 3 X), (y : X) = d i p → S.fibres.r y z →
      ∃ k, (z : X) = d i (k, p.2) := fun i p y z hy h =>
    let ⟨v, hv⟩ := (hfib i p y z hy).1 h
    ⟨_, hv⟩
  have hOsat : ∀ y z : Canon.manifoldInterior 3 X, S.fibres.r y z → (z : X) ∉ O → (y : X) ∉ O := by
    intro y z hyz hz hy
    rcases not_not.1 hz with ⟨⟨⟨i, k⟩, r⟩, hr⟩ | ⟨⟨⟨i, k⟩, s⟩, hs, he⟩
    · rcases (hΦr i).le ⟨(k, r), hr⟩ with h | ⟨k', hk'⟩
      · have hc : IsPreconnected (Subtype.val '' {w | S.fibres.r w z}) :=
          (S.isConnected_fibre z).isPreconnected.image _ continuous_subtype_val.continuousOn
        have hoff : Subtype.val '' {w | S.fibres.r w z} ⊆ A i ∪ Ω i := by
          rintro _ ⟨w, hw, rfl⟩
          refine (hun i).ge fun ⟨k', hk'⟩ => ?_
          obtain ⟨k'', hk''⟩ := hlevel i (k', 0) w z hk'.symm hw
          exact (hun i).le (.inr h) ⟨k'', hk''.symm⟩
        have hmeet : (Subtype.val '' {w | S.fibres.r w z} ∩ Ω i).Nonempty :=
          ⟨z, ⟨z, S.fibres.refl z, rfl⟩, h⟩
        have hyΩ : (y : X) ∈ Ω i :=
          hc.subset_right_of_subset_union (hA i) (hΩ i) (hdis i) hoff hmeet ⟨y, hyz, rfl⟩
        exact hy (.inl (let ⟨⟨k, s⟩, hk⟩ := (hΦr i).ge (.inl hyΩ); ⟨((i, k), s), hk⟩))
      · obtain ⟨k'', hk''⟩ := hlevel i (k', 0) z y hk'.symm (S.fibres.symm hyz)
        exact absurd (hk'' ▸ hy :) fun h => by linarith [(hmemO i k'' 0).1 h]
    · obtain ⟨k', hk'⟩ := hlevel i (k, s) z y he.symm (S.fibres.symm hyz)
      exact absurd (hk' ▸ hy :) fun h => by linarith [(hmemO i k' s).1 h, hs.1]
  let SO := S.restrict (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtype_val)
    fun a ha b hab => not_not.1 fun hb => hOsat a b hab hb ha
  let AQ : Set Q := Subtype.val ⁻¹' O
  let eA : ↥(Subtype.val ⁻¹' O : Set (Canon.manifoldInterior 3 X)) ≃ₜ AQ :=
    { toFun := fun z => ⟨⟨z.1.1, hOQ z.2⟩, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, hQU z.1.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- the half collars
  let J : Set ℝ := Ioc (-2) (-1)
  let coord : (ι × (Circle × J)) × Circle → (ι × (Circle × Circle)) × ℝ :=
    fun q => ((q.1.1, (q.1.2.1, q.2)), (q.1.2.2 : ℝ))
  have hcoord : IsEmbedding coord := by
    let coord' : (ι × (Circle × J)) × Circle ≃ₜ (ι × (Circle × Circle)) × J :=
      { toFun := fun q => ((q.1.1, (q.1.2.1, q.2)), q.1.2.2)
        invFun := fun q => ((q.1.1, (q.1.2.1, q.2)), q.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp coord'.isEmbedding
  let f : (ι × (Circle × J)) × Circle → Q := fun q =>
    ⟨D (coord q), (hmem _ _ _).2 q.1.2.2.2.2⟩
  have hf : IsEmbedding f := .of_comp ((hDc.comp hcoord.continuous).subtype_mk _)
    continuous_subtype_val (hD.isEmbedding.comp hcoord)
  have hfr : IsOpen (range f) := by
    have : range f = Subtype.val ⁻¹' (D '' {p | -2 < p.2}) := by
      ext y
      refine ⟨?_, fun ⟨⟨⟨i, ⟨u, v⟩⟩, s⟩, hs, he⟩ => ?_⟩
      · rintro ⟨q, rfl⟩
        exact ⟨coord q, q.1.2.2.2.1, rfl⟩
      · exact ⟨((i, (u, ⟨s, hs, (hmem i (u, v) s).1 (he ▸ y.2 :)⟩)), v), Subtype.ext he⟩
    rw [this]
    exact (hD.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).preimage
      continuous_subtype_val
  let eB : (ι × (Circle × J)) × Circle ≃ₜ range f := hf.toHomeomorph
  have hJ : HasDiscNhds (ι × (Circle × J)) :=
    hasDiscNhds_discrete_prod (hasDiscNhds_circle_prod_of_ordConnected ordConnected_Ioc
      fun x hx => by
        by_cases h : x = -1
        · exact ⟨-(3 / 2), ⟨by norm_num, by norm_num⟩, by rw [h]; norm_num⟩
        · exact ⟨-1, ⟨by norm_num, le_rfl⟩, Ne.symm h⟩)
  let SB := (SeifertFibration.prodCircle hJ
    ((hQo.of_isOpen hfr).of_homeomorph eB.symm)).map eB
  have hB : ∀ a b : range f,
      SB.fibres.r a b ↔ (eB.symm a).1 = (eB.symm b).1 := fun a b => Iff.rfl
  have hval : ∀ a : range f, ((a : Q) : X) = D (coord (eB.symm a)) := fun a =>
    congrArg (fun z : range f => ((z : Q) : X)) (eB.apply_symm_apply a).symm
  have hfibB : ∀ (a b : range f) (ha : ((a : Q) : X) ∈ Canon.manifoldInterior 3 X)
      (hb : ((b : Q) : X) ∈ Canon.manifoldInterior 3 X),
      S.fibres.r ⟨_, ha⟩ ⟨_, hb⟩ ↔ SB.fibres.r a b := fun a b ha hb => by
    rw [hB, hfib (eB.symm a).1.1 (((eB.symm a).1.2.1, (eB.symm a).2), (eB.symm a).1.2.2)
      ⟨_, ha⟩ ⟨_, hb⟩ (hval a)]
    simp only [hval b]
    refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ⟨(eB.symm b).2, by rw [h]⟩⟩
    have := hD.injective (show D (coord (eB.symm b)) =
      D (((eB.symm a).1.1, ((eB.symm a).1.2.1, v)), ((eB.symm a).1.2.2 : ℝ)) from hv)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    exact Prod.ext h3.symm (Prod.ext (Prod.ext_iff.1 h4).1.symm (Subtype.ext h2.symm))
  obtain ⟨F, -, -⟩ := NormalSurfaces.TorusFamily.exists_seifertFibration_openUnion (Y := Q) hQo
    (A := AQ) (B := range f) (hOo.preimage continuous_subtype_val) hfr
    (eq_univ_of_forall fun y => by
      by_cases hy : (y : X) ∈ O
      · exact .inl hy
      rcases not_not.1 hy with ⟨⟨⟨i, k⟩, r⟩, hr⟩ | ⟨⟨⟨i, ⟨u, v⟩⟩, s⟩, hs, he⟩
      · rcases (hΦr i).le ⟨(k, r), hr⟩ with h | ⟨k', hk'⟩
        · exact absurd y.2 fun hQ => hQ (mem_iUnion.2 ⟨i, .inl h⟩)
        · exact absurd y.2 fun hQ => hQ (mem_iUnion.2 ⟨i, .inr ⟨_, by norm_num, hk'⟩⟩)
      · have hs' : s ≤ -1 := (hmem i (u, v) s).1 (he ▸ y.2 :)
        exact .inr ⟨((i, (u, ⟨s, by linarith [hs.1], hs'⟩)), v), Subtype.ext he⟩)
    (SO.map eA) SB
    (fun x y x' y' hx hy => by
      obtain ⟨x, hx0⟩ := x
      obtain ⟨y, hy0⟩ := y
      obtain rfl : x = x' := hx
      obtain rfl : y = y' := hy
      exact hfibB x' y' (hQU (x' : Q).2) (hQU (y' : Q).2))
    (fun a b ha h => by
      obtain ⟨⟨⟨i, ⟨u, w⟩⟩, v⟩, hq⟩ := ha
      obtain ⟨v', hv'⟩ := (hfib i ((u, v), w) ⟨_, hQU a.1.2⟩ ⟨_, hQU b.1.2⟩
        (congrArg Subtype.val hq).symm).1 h
      exact ⟨((i, (u, w)), v'), Subtype.ext hv'.symm⟩)
    (fun a b ha h => by
      have h' : S.fibres.r ⟨_, hQU a.1.2⟩ ⟨_, hQU b.1.2⟩ := (hfibB a b _ _).2 h
      exact not_not.1 fun hb => hOsat _ _ h' hb ha)
  exact ⟨F⟩

/-- A bordered piece that is Seifert fibred off a closed part of its boundary is Seifert
fibred. -/
theorem nonempty_seifertFibration_of_compl (hX : IsBorderedPiece X) {E : Set X}
    (hE : IsClosed E) (hEb : E ⊆ Canon.manifoldBoundary 3 X) (S : SeifertFibration ↥Eᶜ) :
    Nonempty (SeifertFibration X) := by
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have hiff : ∀ z : ↥Eᶜ, z ∈ TopManifold.boundary 3 ↥Eᶜ ↔
      (z : X) ∈ Canon.manifoldBoundary 3 X := fun z => by
    rw [← hbe]
    exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding
      hE.isOpen_compl.isOpenEmbedding_subtypeVal z).symm
  let A : Set ↥Eᶜ := Subtype.val ⁻¹' Canon.manifoldBoundary 3 X
  let e : ↥Aᶜ ≃ₜ Canon.manifoldInterior 3 X :=
    { toFun := fun z => ⟨z.1.1, not_not.1 z.2⟩
      invFun := fun z => ⟨⟨z.1, fun h => hEb h z.2⟩, fun h => h z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hXo : IsOrientableManifold X := by
    have := hX.isOrientableManifold.1.secondCountable
    obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
      (TopManifold.IsTopologicalManifold.ofOther hX.isIrreducible.1)
    let := cs
    have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
    exact ⟨inferInstance, inferInstance, cs, this,
      Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX.isOrientableManifold⟩
  exact nonempty_seifertFibration hX hXo ((S.restrictCompl A
    (Canon.isClosed_manifoldBoundary.preimage continuous_subtype_val) fun a ha b hab =>
      (hiff b).1 (S.mem_boundary_of_rel ((hiff a).2 ha) (S.fibres.symm hab))).map e)

end Manifold3.SeifertInterior
