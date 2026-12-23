/-
The classes of a surface, of the surface glued at two points and of the pinched surface.
-/
import Canon.Lemmas.AlgebraicTopology.LocalPotential
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Periods
import Canon.Lemmas.SingularCohomology.VanishUnion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Classes along the pinching

A surface and the surface glued at two of its points map to the space in which the two points are
one.  Every class of the surface comes from this space, and a class of this space which dies on
the glued surface dies on the surface.  So the subgroup glued from the span of independent
classes has for a basis their lifts and finitely many classes which die on the surface and do
not depend on the subgroup.

## Main results

* `FarTopology.ConformalBlocks.exists_map_pinchMap_eq`: the lifts.
* `FarTopology.ConformalBlocks.map_pinchMap_eq_zero_of_map_collapse_eq_zero`.
* `FarTopology.ConformalBlocks.exists_basis_glued`: the bases of glued subgroups.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Filter SingularSimplex SingularCochain
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The first integral cohomology of a space has no torsion. -/
theorem isTorsionFree_singularCohomologyB_one (X : Type) [TopologicalSpace X] :
    Module.IsTorsionFree ℤ (singularCohomologyB ℤ X ℤ 1) := by
  refine .of_smul_eq_zero fun m c h => or_iff_not_imp_left.2 fun hm => ?_
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ X ℤ _ fun x γ => ?_
  have e := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ) h
  rw [map_smul, map_zero, smul_eq_zero] at e
  exact e.resolve_left hm

section Discs

variable {X : Type} [TopologicalSpace X]

/-- Every neighbourhood of a point of a surface holds an open plane centred at it. -/
theorem exists_isOpenEmbedding_plane [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ ι : EuclideanSpace ℝ (Fin 2) → X,
      Topology.IsOpenEmbedding ι ∧ ι 0 = x ∧ range ι ⊆ U := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hU) (e x)
    ⟨e.map_source hxe, by rwa [mem_preimage, e.left_inv hxe]⟩
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hsrc : φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hmem : ∀ v, φ v ∈ e.target ∩ e.symm ⁻¹' U := fun v => hsub <| by
    rw [← OpenPartialHomeomorph.univBall_target (e x) hr]
    exact φ.map_source (hsrc ▸ mem_univ v)
  refine ⟨(φ.trans e.symm : OpenPartialHomeomorph _ X),
    (φ.trans e.symm).isOpenEmbedding ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hsrc, univ_inter]
    exact eq_univ_of_forall fun v => (hmem v).1
  · simp [φ, e.left_inv hxe]
  · rintro _ ⟨v, rfl⟩
    exact (hmem v).2

/-- A plane without its centre is path connected. -/
theorem isPathConnected_range_diff {ι : EuclideanSpace ℝ (Fin 2) → X}
    (hι : Topology.IsOpenEmbedding ι) : IsPathConnected (range ι \ {ι 0}) := by
  rw [← image_univ, ← image_singleton, ← image_sdiff hι.injective, ← compl_eq_univ_sdiff]
  refine (isPathConnected_compl_singleton_of_one_lt_rank ?_ 0).image hι.continuous
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A cocycle has a potential on a plane. -/
theorem exists_potential_plane {φ : singularCochain X ℤ 1} (hφ : φ ∈ oneCocycles X ℤ)
    {ι : EuclideanSpace ℝ (Fin 2) → X} (hι : Topology.IsOpenEmbedding ι) :
    ∃ f : X → ℤ, ∀ (a b : X) (γ : Path a b), (∀ t, γ t ∈ range ι) →
      φ (ofPath γ) = f b - f a := by
  have : SimplyConnectedSpace (range ι) :=
    hι.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  refine exists_potential_of_forall_ofPath_eq_zero hφ fun x γ hγ => ?_
  have hx : x ∈ range ι := γ.source ▸ hγ 0
  let δ : Path (⟨x, hx⟩ : range ι) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h := (SimplyConnectedSpace.paths_homotopic δ (Path.refl _)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(range ι, X))
  have e : δ.map continuous_subtype_val = γ := Path.ext rfl
  exact (map_ofPath_eq_of_homotopic hφ (e ▸ h)).trans (map_ofPath_refl hφ x)

end Discs

/-- Two potentials of a cocycle differ by a constant on a path-connected set. -/
theorem potential_sub_eq {X : Type} [TopologicalSpace X] {φ : singularCochain X ℤ 1} {W : Set X}
    (hW : IsPathConnected W) {f f' : X → ℤ}
    (hf : ∀ (a b : X) (γ : Path a b), (∀ t, γ t ∈ W) → φ (ofPath γ) = f b - f a)
    (hf' : ∀ (a b : X) (γ : Path a b), (∀ t, γ t ∈ W) → φ (ofPath γ) = f' b - f' a)
    {x y : X} (hx : x ∈ W) (hy : y ∈ W) : f' y - f y = f' x - f x := by
  have hj := hW.joinedIn x hx y hy
  have h := (hf _ _ hj.somePath hj.somePath_mem).symm.trans (hf' _ _ hj.somePath hj.somePath_mem)
  linarith

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Every class of the surface comes from the pinched surface.** -/
theorem exists_map_pinchMap_eq (hpq : p ≠ q) (a : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    ∃ b, singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b = a := by
  classical
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier) with hn
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hα : (α : singularCochain S.surface.carrier ℤ 1) ∈ oneCocycles _ ℤ :=
    (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ _ _).le α.2)
  let τX : PathTransport S.surface.carrier (Multiplicative ℤ) :=
    { toFun := fun γ => Multiplicative.ofAdd ((α : singularCochain _ ℤ 1) (ofPath γ))
      map_trans := fun γ γ' => by rw [map_ofPath_trans hα, ofAdd_add]
      map_homotopic := fun h => congrArg _ (map_ofPath_eq_of_homotopic hα h) }
  have hne : (p : S.surface.carrier) ≠ q := fun h => hpq (Subtype.ext h)
  obtain ⟨Up, Uq, hUp, hUq, hpU, hqU, hdisj⟩ := t2_separation hne
  obtain ⟨ip, hip, hip0, hipU⟩ := exists_isOpenEmbedding_plane hUp hpU
  obtain ⟨iq, hiq, hiq0, hiqU⟩ := exists_isOpenEmbedding_plane hUq hqU
  obtain ⟨fp, hfp⟩ := exists_potential_plane hα hip
  obtain ⟨fq, hfq⟩ := exists_potential_plane hα hiq
  have hpD : (p : S.surface.carrier) ∈ range ip := ⟨0, hip0⟩
  have hqD : (q : S.surface.carrier) ∈ range iq := ⟨0, hiq0⟩
  have hdisj' : Disjoint (range ip) (range iq) := hdisj.mono hipU hiqU
  set D := range ip ∪ range iq with hD
  have hDo : IsOpen D := hip.isOpen_range.union hiq.isOpen_range
  let f₀ : S.surface.carrier → ℤ := fun x => if x ∈ range ip then fp x - fp p else fq x - fq q
  have hf₀ : ∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ D) →
      (α : singularCochain _ ℤ 1) (ofPath γ) = f₀ y - f₀ x := by
    intro x y γ hγ
    have hsub : range γ ⊆ range ip ∪ range iq := by
      rintro _ ⟨t, rfl⟩
      exact hγ t
    by_cases hx : x ∈ range ip
    · have h := (isPreconnected_range γ.continuous).subset_left_of_subset_union hip.isOpen_range
        hiq.isOpen_range hdisj' hsub ⟨x, ⟨0, γ.source⟩, hx⟩
      simp only [f₀, if_pos hx, if_pos (h ⟨1, γ.target⟩)]
      rw [hfp x y γ fun t => h (mem_range_self t)]
      ring
    · have hxq : x ∈ range iq := (hsub ⟨0, γ.source⟩).resolve_left hx
      have h := (isPreconnected_range γ.continuous).subset_right_of_subset_union hip.isOpen_range
        hiq.isOpen_range hdisj' hsub ⟨x, ⟨0, γ.source⟩, hxq⟩
      have hy : y ∉ range ip := disjoint_right.1 hdisj' (h ⟨1, γ.target⟩)
      simp only [f₀, if_neg hx, if_neg hy]
      rw [hfq x y γ fun t => h (mem_range_self t)]
      ring
  let A := {Uf : Set S.surface.carrier × (S.surface.carrier → ℤ) // IsOpen Uf.1 ∧
    (Uf.1 ⊆ {(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ) ∧
    ∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ Uf.1) →
      (α : singularCochain _ ℤ 1) (ofPath γ) = Uf.2 y - Uf.2 x}
  let V : Option A → Set (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) := fun i =>
    i.elim (n '' D) fun a => n '' a.1.1
  let u : Option A → Pinch (p : S.surface.carrier) (q : S.surface.carrier) → Multiplicative ℤ :=
    fun i z => i.elim (Multiplicative.ofAdd (f₀ (Quotient.out z)))
      fun a => Multiplicative.ofAdd (a.1.2 (Quotient.out z))
  have hVo : ∀ i, IsOpen (V i) := by
    rintro (_ | a)
    · exact isOpen_image_pinchMap hDo (iff_of_true (Or.inl hpD) (Or.inr hqD))
    · exact isOpen_image_pinchMap a.2.1 (iff_of_false (fun h => a.2.2.1 h (mem_insert _ _))
        fun h => a.2.2.1 h (mem_insert_of_mem _ rfl))
  have hplane : ∀ x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _),
      ∃ b : A, x ∈ b.1.1 := fun x hx => by
    obtain ⟨i, hi, hi0, hiU⟩ :=
      exists_isOpenEmbedding_plane (Set.toFinite _).isClosed.isOpen_compl hx
    obtain ⟨f, hf⟩ := exists_potential_plane hα hi
    exact ⟨⟨(range i, f), hi.isOpen_range, hiU, hf⟩, ⟨0, hi0⟩⟩
  have hsep : ∀ {y z : S.surface.carrier},
      y ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set _) → n z = n y → z = y := by
    intro y z hy he
    rcases (pinchMap_eq_iff _ _ z y).1 he with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, absurd (mem_insert_of_mem _ rfl) hy, absurd (mem_insert _ _) hy]
  have hout₀ : ∀ y ∈ D, f₀ (Quotient.out (n y)) = f₀ y := by
    intro y _
    have hfp0 : f₀ p = 0 := by simp only [f₀, if_pos hpD, sub_self]
    have hfq0 : f₀ q = 0 := by
      simp only [f₀, if_neg (disjoint_right.1 hdisj' hqD), sub_self]
    rcases (pinchMap_eq_iff _ _ (Quotient.out (n y)) y).1 (Quotient.out_eq _) with
      h | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [h]
    · rw [h, hfp0, hfq0]
    · rw [h, hfp0, hfq0]
  have hcov : ∀ z, ∃ i, z ∈ V i := fun z => by
    obtain ⟨x, rfl⟩ : ∃ x, n x = z := Quotient.exists_rep z
    by_cases hx : x ∈ D
    · exact ⟨none, x, hx, rfl⟩
    · obtain ⟨b, hb⟩ := hplane x fun h => hx <| by
        rcases h with rfl | h
        exacts [Or.inl hpD, Or.inr (mem_singleton_iff.1 h ▸ hqD)]
      exact ⟨some b, x, hb, rfl⟩
  have key : ∀ {U U' : Set S.surface.carrier} {f f' : S.surface.carrier → ℤ},
      IsOpen U → IsOpen U' →
      (∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ U) →
        (α : singularCochain _ ℤ 1) (ofPath γ) = f y - f x) →
      (∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ U') →
        (α : singularCochain _ ℤ 1) (ofPath γ) = f' y - f' x) →
      ∀ y ∈ (U ∩ U') \ {(p : S.surface.carrier), (q : S.surface.carrier)}, ∀ᶠ z in 𝓝 (n y),
        f' (Quotient.out z) - f (Quotient.out z) = f' y - f y := by
    intro U U' f f' hU hU' hf hf' y hy
    obtain ⟨i, hi, hi0, hiW⟩ :=
      exists_isOpenEmbedding_plane ((hU.inter hU').sdiff (Set.toFinite _).isClosed) hy
    have ho : IsOpen (n '' range i) := isOpen_image_pinchMap hi.isOpen_range
      (iff_of_false (fun h => (hiW h).2 (mem_insert _ _))
        fun h => (hiW h).2 (mem_insert_of_mem _ rfl))
    filter_upwards [ho.mem_nhds ⟨y, ⟨0, hi0⟩, rfl⟩] with z hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hsep (hiW hx).2 (Quotient.out_eq _)]
    exact potential_sub_eq (isPathConnected_range hi.continuous)
      (fun a b γ hγ => hf a b γ fun t => (hiW (hγ t)).1.1)
      (fun a b γ hγ => hf' a b γ fun t => (hiW (hγ t)).1.2) ⟨0, hi0⟩ hx
  have : CompactSpace (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) :=
    Quotient.compactSpace
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn V hVo hcov u (by
    have hmul : ∀ r s r' s' : ℤ, r - s = r' - s' →
        Multiplicative.ofAdd r * (Multiplicative.ofAdd s)⁻¹ =
          Multiplicative.ofAdd r' * (Multiplicative.ofAdd s')⁻¹ := fun r s r' s' h => by
      rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ← sub_eq_add_neg,
        ← sub_eq_add_neg, h]
    rintro (_ | a) (_ | b) z ⟨⟨x, hx, rfl⟩, hz'⟩
    · exact Eventually.of_forall fun _ => (mul_inv_cancel _).trans (mul_inv_cancel _).symm
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : x = y := hsep (b.2.2.1 hy) he.symm
      filter_upwards [key hDo b.2.1 hf₀ b.2.2.2 x ⟨⟨hx, hy⟩, b.2.2.1 hy⟩] with z hz
      refine hmul _ _ _ _ (hz.trans ?_)
      rw [hsep (b.2.2.1 hy) (Quotient.out_eq _)]
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : y = x := hsep (a.2.2.1 hx) he
      filter_upwards [key a.2.1 hDo a.2.2.2 hf₀ y ⟨⟨hx, hy⟩, a.2.2.1 hx⟩] with z hz
      refine hmul _ _ _ _ (hz.trans ?_)
      rw [hsep (a.2.2.1 hx) (Quotient.out_eq _)]
    · obtain ⟨y, hy, he⟩ := hz'
      obtain rfl : y = x := hsep (a.2.2.1 hx) he
      filter_upwards [key a.2.1 b.2.1 a.2.2.2 b.2.2.2 y ⟨⟨hx, hy⟩, a.2.2.1 hx⟩] with z hz
      refine hmul _ _ _ _ (hz.trans ?_)
      rw [hsep (a.2.2.1 hx) (Quotient.out_eq _)])
  have hof : ∀ {U : Set S.surface.carrier} {f : S.surface.carrier → ℤ},
      (∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ U) →
        (α : singularCochain _ ℤ 1) (ofPath γ) = f y - f x) →
      τX.IsPotentialOn U fun x => Multiplicative.ofAdd (f x) := fun {U f} h x y γ hγ => by
    show Multiplicative.ofAdd _ = _
    rw [h x y γ hγ, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  have hτX : τX = τ.comap n := by
    refine PathTransport.eq_of_forall_isPotentialOn
      (U := fun i : Option A => i.elim D fun a => a.1.1)
      (u := fun i => i.elim (fun x => Multiplicative.ofAdd (f₀ x))
        fun a x => Multiplicative.ofAdd (a.1.2 x)) ?_ ?_ ?_ ?_
    · rintro (_ | a)
      exacts [hDo, a.2.1]
    · intro x
      by_cases hx : x ∈ D
      · exact ⟨none, hx⟩
      · obtain ⟨b, hb⟩ := hplane x fun h => hx <| by
          rcases h with rfl | h
          exacts [Or.inl hpD, Or.inr (mem_singleton_iff.1 h ▸ hqD)]
        exact ⟨some b, hb⟩
    · rintro (_ | a)
      exacts [hof hf₀, hof a.2.2.2]
    · rintro (_ | a) x y γ hγ
      · refine (hτ none (γ.map n.continuous) fun t => mem_image_of_mem n (hγ t)).trans ?_
        simp only [u, Option.elim_none, hout₀ _ (γ.source ▸ hγ 0 : x ∈ D),
          hout₀ _ (γ.target ▸ hγ 1 : y ∈ D)]
      · refine (hτ (some a) (γ.map n.continuous) fun t => mem_image_of_mem n (hγ t)).trans ?_
        simp only [u, Option.elim_some,
          hsep (a.2.2.1 (γ.source ▸ hγ 0 : x ∈ a.1.1)) (Quotient.out_eq (n x)),
          hsep (a.2.2.1 (γ.target ▸ hγ 1 : y ∈ a.1.1)) (Quotient.out_eq (n y))]
  let β : singularCocyclesB ℤ (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1 :=
    ⟨fun e => (τ.edgeValue e 0 1).toAdd, mem_singularCocycles_iff.2 <| funext fun e => by
      rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
      simp only [PathTransport.edgeValue_δ, Pi.zero_apply]
      simp [Fin.succAbove, ← τ.edgeValue_mul e 0 1 2]⟩
  have hβ : ∀ {x y : Pinch (p : S.surface.carrier) (q : S.surface.carrier)} (γ : Path x y),
      (β : singularCochain _ ℤ 1) (ofPath γ) = (τ.toFun γ).toAdd := by
    intro x y γ
    refine congrArg Multiplicative.toAdd (τ.toFun_congr _ _ fun t => ?_)
    change SingularSimplex.toMap (ofPath γ) (stdVertexPath 0 1 t) = _
    rw [toMap_ofPath]
    refine congrArg γ (Subtype.ext ?_)
    have e : (![0, 1] : Fin 2 → Fin 2) = id := funext fun i => by fin_cases i <;> rfl
    change (stdSimplex.map ![0, 1] (stdSimplexHomeomorphUnitInterval.symm t)).1 1 = _
    rw [e, stdSimplex.map_id_apply]
    exact congrArg Subtype.val (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
  refine ⟨Submodule.Quotient.mk β, sub_eq_zero.1
    (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_)⟩
  refine ((singularCohomologyB.evalLoop ℤ ℤ γ).map_sub _ _).trans (sub_eq_zero.2 ?_)
  refine (singularCohomologyB.evalLoop_map n γ (Submodule.Quotient.mk β)).trans ?_
  change (β : singularCochain _ ℤ 1) (ofPath (γ.map n.continuous)) =
    (α : singularCochain _ ℤ 1) (ofPath γ)
  rw [hβ]
  exact congrArg Multiplicative.toAdd
    (congrArg (fun T : PathTransport S.surface.carrier (Multiplicative ℤ) => T.toFun γ) hτX).symm

/-- **A class of the pinched surface which dies on the glued surface dies on the surface.** -/
theorem map_pinchMap_eq_zero_of_map_collapse_eq_zero (G : S.Glueing p q g S')
    {b : singularCohomologyB ℤ (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1}
    (h : singularCohomologyB.map ℤ ℤ 1
        (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
          C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b = 0) :
    singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b = 0 := by
  classical
  set n := pinchMap (p : S.surface.carrier) (q : S.surface.carrier) with hn
  set k : C(S'.surface.carrier, Pinch (p : S.surface.carrier) (q : S.surface.carrier)) :=
    ⟨fun y => n (G.collapse y), G.continuous_pinch⟩ with hk
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  set φ' := singularCocycleMap ℤ ℤ 1 k β with hφ'
  have hφ'c : (φ' : singularCochain S'.surface.carrier ℤ 1) ∈ oneCocycles _ ℤ :=
    (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ _ _).le φ'.2)
  obtain ⟨F, hF⟩ := exists_potential_of_forall_ofPath_eq_zero hφ'c (U := univ) fun x γ _ => by
    have e := congrArg (singularCohomologyB.evalLoop ℤ ℤ γ) h
    rw [map_zero] at e
    exact e
  set φ := singularCocycleMap ℤ ℤ 1 n β with hφ
  have hφc : (φ : singularCochain S.surface.carrier ℤ 1) ∈ oneCocycles _ ℤ :=
    (mem_oneCocyclesSubmodule ℤ).1 ((singularCocycles_one_eq ℤ _ _).le φ.2)
  set W : Set S.surface.carrier := {(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ with hW
  let ρ : S.surface.carrier → S'.surface.carrier := fun x =>
    if hx : x ∈ W then (G.bijOn_collapse.surjOn hx).choose else G.seam (S.ray p)
  have hρ : ∀ {x}, x ∈ W → ρ x ∉ range G.seam ∧ G.collapse (ρ x) = x := fun {x} hx => by
    simp only [ρ, dif_pos hx]
    exact (G.bijOn_collapse.surjOn hx).choose_spec
  have hρc : ∀ x ∈ W, ContinuousAt ρ x := fun x hx => by
    obtain ⟨hz, hc⟩ := hρ hx
    obtain ⟨L, hL, -⟩ := G.preservesAt_collapse (ρ x) hz
    have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) G.collapse (ρ x)) := by
      have e : ⇑(mfderiv (𝓡 2) (𝓡 2) G.collapse (ρ x)) = ⇑L := funext fun v => (hL v).symm
      rw [e]
      exact L.bijective
    obtain ⟨i, hi1, hi2, hi3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (G.contMDiffAt_collapse hz) hbij
    rw [hc] at hi1 hi2 hi3
    refine hi2.continuousAt.congr ?_
    filter_upwards [hi3, (Set.toFinite _).isClosed.isOpen_compl.mem_nhds hx,
      hi2.continuousAt.preimage_mem_nhds
        (G.isClosed_range_seam.isOpen_compl.mem_nhds (show i x ∈ (range G.seam)ᶜ by rwa [hi1]))]
      with y hy hyW hyo
    exact G.bijOn_collapse.injOn hyo (hρ hyW).1 (hy.trans (hρ hyW).2.symm)
  have hF₀ : ∀ (x y : S.surface.carrier) (γ : Path x y), (∀ t, γ t ∈ W) →
      (φ : singularCochain _ ℤ 1) (ofPath γ) = F (ρ y) - F (ρ x) := by
    intro x y γ hγ
    let δ : Path (ρ x) (ρ y) :=
      { toFun := fun t => ρ (γ t)
        continuous_toFun := continuous_iff_continuousAt.2 fun t =>
          (hρc _ (hγ t)).comp γ.continuous.continuousAt
        source' := congrArg ρ γ.source
        target' := congrArg ρ γ.target }
    refine Eq.trans ?_ (hF _ _ δ fun _ => mem_univ _)
    show singularCochainMap ℤ ℤ 1 n _ (ofPath γ) = singularCochainMap ℤ ℤ 1 k _ (ofPath δ)
    rw [singularCochainMap_apply, singularCochainMap_apply, toSSet_map_ofPath, toSSet_map_ofPath]
    have hx : x ∈ W := γ.source ▸ hγ 0
    have hy : y ∈ W := γ.target ▸ hγ 1
    have ex : n x = k (ρ x) := congrArg n (hρ hx).2.symm
    have ey : n y = k (ρ y) := congrArg n (hρ hy).2.symm
    have e : γ.map n.continuous = (δ.map k.continuous).cast ex ey :=
      Path.ext (funext fun t => congrArg n (hρ (hγ t)).2.symm)
    rw [← ofPath_cast (δ.map k.continuous) ex ey, ← e]
  have hne : (p : S.surface.carrier) ≠ q := fun e => G.isGlueingMap.1 (Subtype.ext e)
  obtain ⟨Up, Uq, hUp, hUq, hpU, hqU, hdisj⟩ := t2_separation hne
  obtain ⟨ip, hip, hip0, hipU⟩ := exists_isOpenEmbedding_plane hUp hpU
  obtain ⟨iq, hiq, hiq0, hiqU⟩ := exists_isOpenEmbedding_plane hUq hqU
  obtain ⟨fp, hfp⟩ := exists_potential_plane hφc hip
  obtain ⟨fq, hfq⟩ := exists_potential_plane hφc hiq
  have hqip : (q : S.surface.carrier) ∉ range ip := fun h => disjoint_left.1 hdisj (hipU h) hqU
  have hpiq : (p : S.surface.carrier) ∉ range iq := fun h => disjoint_left.1 hdisj hpU (hiqU h)
  have hpD : (p : S.surface.carrier) ∈ range ip := ⟨0, hip0⟩
  have hqD : (q : S.surface.carrier) ∈ range iq := ⟨0, hiq0⟩
  have hconst : ∀ {i : EuclideanSpace ℝ (Fin 2) → S.surface.carrier} {f : S.surface.carrier → ℤ},
      Topology.IsOpenEmbedding i → (∀ (a b : S.surface.carrier) (γ : Path a b),
        (∀ t, γ t ∈ range i) → (φ : singularCochain _ ℤ 1) (ofPath γ) = f b - f a) →
      range i \ {i 0} ⊆ W → ∃ c, ∀ x ∈ range i \ {i 0}, F (ρ x) = f x + c := by
    intro i f hi hf hsub
    have hPC := isPathConnected_range_diff hi
    obtain ⟨x₀, hx₀⟩ := hPC.nonempty
    refine ⟨F (ρ x₀) - f x₀, fun x hx => ?_⟩
    have := potential_sub_eq hPC (fun a b γ hγ => hf a b γ fun t => (hγ t).1)
      (f' := fun z => F (ρ z)) (fun a b γ hγ => hF₀ a b γ fun t => hsub (hγ t)) hx₀ hx
    linarith
  obtain ⟨cp, hcp⟩ := hconst hip hfp fun x hx hm => by
    rcases hm with rfl | hm
    exacts [hx.2 hip0.symm, hqip (mem_singleton_iff.1 hm ▸ hx.1)]
  obtain ⟨cq, hcq⟩ := hconst hiq hfq fun x hx hm => by
    rcases hm with rfl | hm
    exacts [hpiq hx.1, hx.2 ((mem_singleton_iff.1 hm).trans hiq0.symm)]
  let P : S.surface.carrier → ℤ := fun x =>
    if x = p then fp p + cp else if x = q then fq q + cq else F (ρ x)
  have hPW : ∀ x ∈ W, P x = F (ρ x) := fun x hx => by
    simp only [P, if_neg fun e : x = p => hx (e ▸ mem_insert _ _),
      if_neg fun e : x = q => hx (e ▸ mem_insert_of_mem _ rfl)]
  have hPp : ∀ x ∈ range ip, P x = fp x + cp := fun x hx => by
    by_cases hxp : x = p
    · simp only [P, hxp, if_true]
    · have hxq : x ≠ q := fun e => hqip (e ▸ hx)
      simp only [P, if_neg hxp, if_neg hxq]
      exact hcp x ⟨hx, fun e => hxp (e.trans hip0)⟩
  have hPq : ∀ x ∈ range iq, P x = fq x + cq := fun x hx => by
    by_cases hxq : x = q
    · simp only [P, hxq, if_neg hne.symm, if_true]
    · have hxp : x ≠ p := fun e => hpiq (e ▸ hx)
      simp only [P, if_neg hxp, if_neg hxq]
      exact hcq x ⟨hx, fun e => hxq (e.trans hiq0)⟩
  refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ _ ℤ _ fun x γ => ?_
  refine (map_ofPath_eq_sub_of_local hφc P (fun z => ?_) γ).trans (sub_self _)
  by_cases hz : z ∈ W
  · refine ⟨W, (Set.toFinite _).isClosed.isOpen_compl.mem_nhds hz, fun a c δ hδ => ?_⟩
    rw [hF₀ a c δ hδ, hPW c (δ.target ▸ hδ 1), hPW a (δ.source ▸ hδ 0)]
  · rcases not_not.1 hz with rfl | hz'
    · refine ⟨range ip, hip.isOpen_range.mem_nhds hpD, fun a c δ hδ => ?_⟩
      rw [hfp a c δ hδ, hPp c (δ.target ▸ hδ 1), hPp a (δ.source ▸ hδ 0)]
      ring
    · rw [mem_singleton_iff.1 hz']
      refine ⟨range iq, hiq.isOpen_range.mem_nhds hqD, fun a c δ hδ => ?_⟩
      rw [hfq a c δ hδ, hPq c (δ.target ▸ hδ 1), hPq a (δ.source ▸ hδ 0)]
      ring

/-- **The subgroups glued from all the subgroups share the classes which die on the surface**:
for finitely many such classes, lifts of independent classes and these classes give a basis of
the glued subgroup. -/
theorem exists_basis_glued (G : S.Glueing p q g S') :
    ∃ (k : ℕ) (s : Fin k → singularCohomologyB ℤ
        (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1),
      (∀ l, singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) (s l) = 0) ∧
      ∀ {n : ℕ} {a : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}
        (α : Fin n → singularCohomologyB ℤ
          (Pinch (p : S.surface.carrier) (q : S.surface.carrier)) ℤ 1),
        LinearIndependent ℤ a →
        (∀ i, singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) (α i) = a i) →
        LinearIndependent ℤ (fun i => singularCohomologyB.map ℤ ℤ 1
            (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
              C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) (Sum.elim α s i)) ∧
          Submodule.span ℤ (range fun i => singularCohomologyB.map ℤ ℤ 1
            (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
              C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) (Sum.elim α s i)) =
          ((Submodule.span ℤ (range a)).comap
              (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q))).map
            (singularCohomologyB.map ℤ ℤ 1
              (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
                C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))) := by
  classical
  set N := singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) (q : S.surface.carrier))
  set Q := singularCohomologyB.map ℤ ℤ 1
    (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
      C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))
  have := S'.finite_singularCohomologyB_one
  have := isTorsionFree_singularCohomologyB_one S'.surface.carrier
  let K : Submodule ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1) := (LinearMap.ker N).map Q
  obtain ⟨r, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := K)
  have hmem : ∀ l, ∃ x, x ∈ LinearMap.ker N ∧ Q x = (B l : singularCohomologyB ℤ _ ℤ 1) :=
    fun l => Submodule.mem_map.1 (B l).2
  choose s hs hsQ using hmem
  refine ⟨r, s, hs, fun {n a} α ha hα => ⟨?_, le_antisymm ?_ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    set x := ∑ i, c (Sum.inl i) • α i + ∑ l, c (Sum.inr l) • s l with hx
    have hQx : Q x = 0 := by
      rw [← hc]
      simp only [x, map_add, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · exact (map_zsmul Q _ _).trans (int_smul_eq_zsmul _ _ _).symm
      · exact (map_zsmul Q _ _).trans (int_smul_eq_zsmul _ _ _).symm
    have hNx := map_pinchMap_eq_zero_of_map_collapse_eq_zero G hQx
    have hs0 : ∀ l, N (s l) = 0 := hs
    change N x = 0 at hNx
    have h1 : ∀ i, c (Sum.inl i) = 0 := by
      refine Fintype.linearIndependent_iff.1 ha (fun i => c (Sum.inl i)) ?_
      have h0 : N (∑ l, c (Sum.inr l) • s l) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun l _ => (map_zsmul N _ _).trans (by rw [hs0 l]; exact zsmul_zero _)
      rw [← hNx, map_add N, h0, add_zero, map_sum]
      exact Finset.sum_congr rfl fun i _ => (int_smul_eq_zsmul _ _ _).trans
        ((congrArg _ (hα i).symm).trans (map_zsmul N _ _).symm)
    have h2 : ∀ l, c (Sum.inr l) = 0 := by
      refine Fintype.linearIndependent_iff.1 B.linearIndependent _ (Subtype.ext ?_)
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hc]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans (Eq.trans (zero_add _).symm
        (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_).symm rfl))
      · rw [hsQ]
        rfl
      · rw [h1 i]
        exact zero_smul ℤ _
    exact fun i => i.casesOn h1 h2
  · rw [Submodule.span_le]
    rintro _ ⟨i | l, rfl⟩
    · exact ⟨α i, show N (α i) ∈ Submodule.span ℤ (range a) from
        (hα i).symm ▸ Submodule.subset_span (mem_range_self i), rfl⟩
    · exact ⟨s l, show N (s l) ∈ Submodule.span ℤ (range a) from
        (show N (s l) = 0 from hs l).symm ▸ Submodule.zero_mem _, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (show N x ∈ _ from hx)
    set y := x - ∑ i, c i • α i with hy
    have hyK : N y = 0 := by
      simp only [y, map_sub, map_sum, map_zsmul, hα]
      exact sub_eq_zero.2 hc.symm
    have hQy : Q y ∈ Submodule.span ℤ (range fun i => Q (Sum.elim α s i)) := by
      have h := Submodule.mem_map_of_mem (f := K.subtype)
        (B.mem_span ⟨Q y, Submodule.mem_map_of_mem hyK⟩)
      rw [Submodule.map_span, ← range_comp] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨l, rfl⟩
      exact ⟨Sum.inr l, hsQ l⟩
    have hQx : Q x = Q y + ∑ i, c i • Q (α i) := by
      simp only [y, map_sub, map_sum, map_zsmul, sub_add_cancel]
    rw [hQx]
    exact Submodule.add_mem _ hQy (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl i, rfl⟩))

end FarTopology.ConformalBlocks

end
