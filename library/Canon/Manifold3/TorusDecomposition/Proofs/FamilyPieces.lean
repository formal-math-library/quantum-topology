/-
The pieces of a 3-manifold cut along a finite family of incompressible tori.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Manifold3.TorusDecomposition.Proofs.BorderedPiece
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Manifold3.TorusDecomposition.Proofs.Collar
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.PieceManifold
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.CollaredComplement

/-!
# The pieces of a family of incompressible tori

A finite family of disjoint incompressible tori with a collar in the interior cuts the manifold
into pieces that are injective on fundamental groups.  In an irreducible orientable manifold they are
bordered pieces, and toral pieces where they meet only tori of its boundary.

## Main results

* `NormalSurfaces.TorusUniqueness.isBorderedPiece_piece`
* `NormalSurfaces.TorusUniqueness.isToralPiece_piece`
* `NormalSurfaces.TorusUniqueness.isPi1Injective_piece`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {X : Type*} [TopologicalSpace X]

/-- A relatively clopen part holds the components of its points. -/
theorem connectedComponentIn_eq_of_isClopen {A L : Set X} (hLA : L ⊆ A)
    (hL : IsClopen (Subtype.val ⁻¹' L : Set A)) {y : X} (hy : y ∈ L) :
    connectedComponentIn A y = connectedComponentIn L y := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono y hLA)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hLA hy)) ?_
  rw [connectedComponentIn_eq_image (hLA hy)]
  rintro _ ⟨z, hz, rfl⟩
  exact hL.connectedComponent_subset (show (⟨y, hLA hy⟩ : A) ∈ Subtype.val ⁻¹' L from hy) hz

/-- A set is injective on fundamental groups when it is covered by relatively clopen parts that
are. -/
theorem isPi1Injective_of_forall_isClopen {A : Set X}
    (h : ∀ y ∈ A, ∃ L ⊆ A, IsClopen (Subtype.val ⁻¹' L : Set A) ∧ y ∈ L ∧ Canon.IsPi1Injective L) :
    Canon.IsPi1Injective A := by
  intro y
  obtain ⟨L, hLA, hL, hy, hinj⟩ := h y y.2
  let L' : Set A := Subtype.val ⁻¹' L
  let ψ : C(L', L) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
  let ψ' : C(L, L') := ⟨fun z => ⟨⟨z.1, hLA z.2⟩, z.2⟩, by fun_prop⟩
  have hb := Canon.bijective_map_val_of_connectedComponent_subset (L := L') (x := y) hy
    (hL.connectedComponent_subset hy)
  intro a b hab
  obtain ⟨a, rfl⟩ := hb.2 a
  obtain ⟨b, rfl⟩ := hb.2 b
  have hψ : Injective (FundamentalGroup.map ψ ⟨y, hy⟩) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := ψ')
      (Canon.fundamentalGroup_map_id_injective _)
  refine congrArg _ (hψ (hinj ⟨y, hy⟩ ?_))
  have e := fun a => (Canon.fundamentalGroup_map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)) ψ ⟨y, hy⟩ a).symm.trans
    (Canon.fundamentalGroup_map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(L', A)) ⟨y, hy⟩ a)
  exact (e a).trans (hab.trans (e b).symm)

/-- A torus that is injective on fundamental groups lies in no ball. -/
theorem not_range_subset_ball {g : C(Circle × Circle, X)}
    (hg : ∀ p, Injective (FundamentalGroup.map g p))
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hf : IsEmbedding f) :
    ¬ range g ⊆ range f := by
  intro hgf
  choose v hv using fun p => hgf (mem_range_self p)
  let v' : C(Circle × Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨v, hf.continuous_iff.2 (g.continuous.congr fun p => (hv p).symm)⟩
  have : SimplyConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have hvi : Injective (FundamentalGroup.map v' ((1 : Circle), (1 : Circle))) := by
    refine Canon.fundamentalGroup_map_injective_of_comp (g := ⟨f, hf.continuous⟩) ?_
    rw [show (⟨f, hf.continuous⟩ : C(_, X)).comp v' = g from ContinuousMap.ext hv]
    exact hg _
  have hsub1 : Subsingleton (FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle))) :=
    hvi.subsingleton
  have := (FundamentalGroup.torusEquiv 1 1).symm.injective.subsingleton
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) 1)
    fun h1 => one_ne_zero (α := ℤ) (congrArg (fun q => Multiplicative.toAdd q.1) h1)

/-- A relatively clopen part of a set that is injective on fundamental groups is injective. -/
theorem isPi1Injective_inter_of_isClopen {A P : Set X} (hA : Canon.IsPi1Injective A)
    (hP : IsClopen (Subtype.val ⁻¹' P : Set A)) : Canon.IsPi1Injective (A ∩ P) := by
  intro z
  let i : C(↥(A ∩ P), A) := ⟨fun w => ⟨w.1, w.2.1⟩, by fun_prop⟩
  let L : Set A := Subtype.val ⁻¹' P
  let k : C(↥(A ∩ P), L) := ⟨fun w => ⟨⟨w.1, w.2.1⟩, w.2.2⟩, by fun_prop⟩
  let k' : C(L, ↥(A ∩ P)) := ⟨fun w => ⟨w.1.1, w.1.2, w.2⟩, by fun_prop⟩
  have hk : Injective (FundamentalGroup.map k z) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := k')
      (Canon.fundamentalGroup_map_id_injective _)
  have hval := (Canon.bijective_map_val_of_connectedComponent_subset (L := L) (x := i z) z.2.2
    (hP.connectedComponent_subset z.2.2)).1
  intro a b hab
  refine hk (hval (hA (i z) ?_))
  have e := fun q => (Canon.fundamentalGroup_map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(L, A)).comp k) z q).symm
  exact ((congrArg _ (Canon.fundamentalGroup_map_comp_apply _ k z a).symm).trans (e a)).trans
    (hab.trans ((congrArg _ (Canon.fundamentalGroup_map_comp_apply _ k z b).symm).trans
      (e b)).symm)

/-- The components of the part of a set in a subspace are those of the intersection. -/
theorem image_connectedComponentIn_preimage {A P : Set X} {y : P} (hy : (y : X) ∈ A) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' A : Set P) y =
      connectedComponentIn (A ∩ P) y := by
  have hyA : y ∈ (Subtype.val ⁻¹' A : Set P) := hy
  refine Subset.antisymm ?_ fun w hw => ?_
  · refine (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hyA).trans
      (connectedComponentIn_mono _ ?_)
    rw [Subtype.image_preimage_coe, inter_comm]
  let K : Set P := Subtype.val ⁻¹' connectedComponentIn (A ∩ P) (y : X)
  have hK : IsPreconnected K := IsInducing.subtypeVal.isPreconnected_image.1 (by
    rw [Subtype.image_preimage_coe, inter_eq_right.2
      ((connectedComponentIn_subset _ _).trans inter_subset_right)]
    exact isPreconnected_connectedComponentIn)
  exact ⟨⟨w, (connectedComponentIn_subset _ _ hw).2⟩, hK.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hy, y.2⟩) (fun v hv => (connectedComponentIn_subset _ _ hv).1) hw,
    rfl⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] {𝒰 : Set (Set M)} {T : Set M}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- An incompressible torus is the image of a torus map that is injective on fundamental groups. -/
theorem exists_map_of_isIncompressibleTorus
    (h : Manifold3.IsIncompressibleTorus (𝓡∂ 3) T) :
    ∃ j : C(Circle × Circle, M), IsEmbedding j ∧ range j = T ∧
      ∀ p, Injective (FundamentalGroup.map j p) := by
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph h
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)).comp (e : C(_, _)),
    IsEmbedding.subtypeVal.comp e.isEmbedding, ?_, fun p => ?_⟩
  · show range (Subtype.val ∘ e) = T
    rw [e.surjective.range_comp, Subtype.range_coe]
  · intro a b hab
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at hab
    exact FundamentalGroup.map_injective_of_leftInverse (e : C(_, _)) (e.symm : C(_, _))
      e.symm_apply_apply p (TorusFamily.isPi1Injective h _ hab)

omit [CompactSpace M] in
/-- A piece beside a collar of a compact set that is injective on fundamental groups is injective
too: it is a retract up to homotopy of the complement of the set, which is. -/
theorem isPi1Injective_piece_of_collar {S : Set M} (hS : IsCompact S)
    (hSinj : Canon.IsPi1Injective S) {c : ↥S × ℝ → M} (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (x : M) :
    Canon.IsPi1Injective (connectedComponentIn (cutSet c) x) := by
  classical
  have hcl := isClosed_band hS hc
  have hcompl : ∀ y : ↥Sᶜ, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Sᶜ, M)) y) :=
    Canon.injective_map_compl_of_collar hS.isClosed
      (fun y O hO => Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
        (n := 3).exists_simplyConnected_nhds_of_isOpenEmbedding IsOpenEmbedding.id y O hO)
      hSinj isOpen_univ (fun _ => trivial) (fun _ _ _ _ => trivial)
      (k := fun p => c p.1) (hc.comp isOpen_univ.isOpenEmbedding_subtypeVal) h0
  -- the retraction onto the cut manifold
  let out : ℝ → ℝ := fun t => t / min 1 |t|
  have hout : ∀ t, t ≠ 0 → out t ∉ Ioo (-1 : ℝ) 1 := fun t ht h => by
    refine absurd (abs_lt.2 h) (not_lt.2 ?_)
    rcases le_or_gt 1 |t| with h1 | h1
    · simpa [out, min_eq_left h1] using h1
    · simp [out, min_eq_right h1.le, abs_div, div_self (abs_ne_zero.2 ht)]
  have hfix : ∀ t, 1 ≤ |t| → out t = t := fun t h1 => by simp [out, min_eq_left h1]
  let r : M → M := Function.extend c (fun p => c (p.1, out p.2)) id
  have hron : ∀ p, r (c p) = c (p.1, out p.2) := fun p => hc.injective.extend_apply _ _ p
  have hne : ∀ p : ↥(S) × ℝ, c p ∈ Sᶜ → p.2 ≠ 0 := fun p hp h => hp (by
    rw [show p = (p.1, 0) from Prod.ext rfl h, h0]
    exact p.1.2)
  have hroff : ∀ y, y ∉ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} → r y = y := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨p, rfl⟩ := hyc
      rw [hron, hfix p.2 (not_lt.1 fun h => hy ⟨p, abs_lt.1 h, rfl⟩)]
    · exact Function.extend_apply' _ _ y hyc
  have hmem : ∀ y : ↥Sᶜ, r y ∈ cutSet c := fun y => by
    by_cases hy : (y : M) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
    · obtain ⟨p, hp, hpy⟩ := hy
      rw [← hpy, hron]
      rintro ⟨q, hq, hqe⟩
      rw [hc.injective hqe] at hq
      exact hout p.2 (hne p (hpy ▸ y.2)) hq
    · exact (hroff y hy).symm ▸ hy
  have hrc : ∀ y : ↥Sᶜ, ContinuousAt r y := fun y => by
    by_cases hy : (y : M) ∈ range c
    · obtain ⟨p, hp⟩ := hy
      rw [← hp]
      refine hc.continuousAt_iff.1 ?_
      rw [show r ∘ c = fun p => c (p.1, out p.2) from funext hron]
      refine hc.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
      refine continuousAt_snd.div (continuousAt_const.min continuousAt_snd.abs) ?_
      have := abs_pos.2 (hne p (hp ▸ y.2))
      positivity
    · exact continuousAt_id.congr (Filter.eventually_of_mem
        (hcl.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)) fun z hz =>
          (hroff z fun ⟨q, hq, e⟩ => hz ⟨q, Ioo_subset_Icc_self hq, e⟩).symm)
  let ρ : C(↥Sᶜ, cutSet c) := ⟨fun y => ⟨r y, hmem y⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.2 fun y => (hrc y).comp continuous_subtype_val.continuousAt⟩
  intro z
  let P := connectedComponentIn (cutSet c) x
  let L : Set (cutSet c) := Subtype.val ⁻¹' P
  have hPZ : P ⊆ cutSet c := connectedComponentIn_subset _ _
  have hZS : cutSet c ⊆ Sᶜ := fun y hy hyS =>
    hy ⟨(⟨y, hyS⟩, 0), by norm_num, h0 _⟩
  let i : C(cutSet c, ↥Sᶜ) := ⟨inclusion hZS, continuous_inclusion hZS⟩
  let k : C(P, L) := ⟨fun w => ⟨⟨w.1, hPZ w.2⟩, w.2⟩, by fun_prop⟩
  let k' : C(L, P) := ⟨fun w => ⟨w.1.1, w.2⟩, by fun_prop⟩
  have hk : Injective (FundamentalGroup.map k z) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := k')
      (Canon.fundamentalGroup_map_id_injective _)
  have hi : Injective (FundamentalGroup.map i (k z).1) := by
    refine Canon.fundamentalGroup_map_injective_of_comp (g := ρ) ?_
    rw [show ρ.comp i = ContinuousMap.id _ from
      ContinuousMap.ext fun w => Subtype.ext (hroff w w.2)]
    exact Canon.fundamentalGroup_map_id_injective _
  have hval := (Canon.bijective_map_val_of_connectedComponent_subset (L := L) (x := (k z).1) z.2
    (fun w hw => by
      show (w : M) ∈ P
      rw [show P = connectedComponentIn (cutSet c) z.1 from connectedComponentIn_eq z.2,
        connectedComponentIn_eq_image (hPZ z.2)]
      exact ⟨w, hw, rfl⟩)).1
  have e := fun q => Canon.fundamentalGroup_map_comp_apply
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Sᶜ, M))
    (i.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(L, cutSet c)).comp k)) z q
  intro a b hab
  have h1 := hcompl _ ((e a).symm.trans (hab.trans (e b)))
  have e2 := fun q => Canon.fundamentalGroup_map_comp_apply i
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(L, cutSet c)).comp k) z q
  have h2 := hi ((e2 a).symm.trans (h1.trans (e2 b)))
  have e3 := fun q => Canon.fundamentalGroup_map_comp_apply
    (⟨Subtype.val, continuous_subtype_val⟩ : C(L, cutSet c)) k z q
  exact hk (hval ((e3 a).symm.trans (h2.trans (e3 b))))

section Band

variable (hfin : 𝒰.Finite) (hd : 𝒰.PairwiseDisjoint id)
  (hinc : ∀ F ∈ 𝒰, Manifold3.IsIncompressibleTorus (𝓡∂ 3) F)
  {c : ↥(⋃₀ 𝒰) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
  (hint : range c ⊆ (𝓡∂ 3).interior M)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
include hint in
/-- The collar of the tori misses the boundary. -/
theorem notMem_boundary_band (q : ↥(⋃₀ 𝒰) × ℝ) : c q ∉ (𝓡∂ 3).boundary M := fun hq => by
  have := hint (mem_range_self q)
  rw [← ModelWithCorners.compl_boundary] at this
  exact this hq

omit [SecondCountableTopology M] [CompactSpace M] in
include hfin hd hinc hc h0 hint in
/-- Each point of the ends of the band is on a torus that is relatively clopen among the ends and
the boundary and injective on fundamental groups. -/
theorem exists_end_torus : ∀ z ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}, ∃ g : C(Circle × Circle, M),
    IsEmbedding g ∧ z ∈ range g ∧ range g ⊆ c '' {p | p.2 = 1 ∨ p.2 = -1} ∧
      IsClopen (Subtype.val ⁻¹' range g :
        Set ↥(c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M)) ∧
      ∀ p, Injective (FundamentalGroup.map g p) := by
  set E := c '' {p : ↥(⋃₀ 𝒰) × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  set A := E ∪ (𝓡∂ 3).boundary M
  have hrangeB := notMem_boundary_band hint
  rintro _ ⟨⟨⟨s, T, hT, hsT⟩, σ⟩, hσ, rfl⟩
  obtain ⟨j, hje, hjr, hji⟩ := exists_map_of_isIncompressibleTorus (hinc T hT)
  let j' : C(Circle × Circle, ↥(⋃₀ 𝒰)) :=
    ⟨fun p => ⟨j p, T, hT, hjr ▸ mem_range_self p⟩, j.continuous.subtype_mk _⟩
  have hj'e : IsEmbedding j' :=
    .of_comp j'.continuous continuous_subtype_val (hje : IsEmbedding j)
  let g : C(Circle × Circle, M) :=
    ⟨fun p => c (j' p, σ), hc.continuous.comp (j'.continuous.prodMk continuous_const)⟩
  have hge : IsEmbedding g := hc.isEmbedding.comp ((isEmbedding_prodMkLeft σ).comp hj'e)
  have hgE : range g ⊆ E := range_subset_iff.2 fun p => ⟨(j' p, σ), hσ, rfl⟩
  refine ⟨g, hge, ?_, hgE, ?_, fun p => ?_⟩
  · obtain ⟨p, hp⟩ : s ∈ range j := hjr ▸ hsT
    exact ⟨p, congrArg (fun a => c (a, σ)) (Subtype.ext hp)⟩
  · refine ⟨(isCompact_range g.continuous).isClosed.preimage continuous_subtype_val, ?_⟩
    let O : Set M := c '' {q | (q.1 : M) ∈ T ∧ 0 < σ * q.2}
    have hO : IsOpen O := hc.isOpenMap _
      (((TorusFamily.isOpen_preimage_of_mem hfin hd hinc hT).preimage continuous_fst).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd)))
    convert hO.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(j' p, σ), ⟨hjr ▸ mem_range_self p, ?_⟩, rfl⟩
      show 0 < σ * σ
      rcases hσ with hσ | hσ <;> simp only at hσ <;> subst hσ <;> norm_num
    · rintro ⟨⟨u, t⟩, ⟨huT, ht⟩, hut⟩
      have hut' : c (u, t) = y := hut
      rcases hy with ⟨⟨u', t'⟩, ht', he⟩ | hy
      · obtain ⟨hu, rfl⟩ := Prod.mk.inj (hc.injective (he.trans hut'.symm))
        obtain ⟨p, hp⟩ : (u : M) ∈ range j := hjr ▸ huT
        refine ⟨p, ?_⟩
        show c (j' p, σ) = y
        rw [← hut', show j' p = u from Subtype.ext hp]
        have ht0 : 0 < σ * t' := ht
        rcases hσ with hσ | hσ <;> rcases ht' with ht' | ht' <;> simp only at hσ ht' <;>
          subst hσ <;> subst ht' <;> first | rfl | exact absurd ht0 (by norm_num)
      · exact absurd (hut' ▸ hy) (hrangeB _)
  · refine Canon.fundamentalGroup_map_injective_of_homotopic ?_ (hji p)
    exact ⟨{
      toFun := fun q => c (j' q.2, σ * q.1)
      continuous_toFun := hc.continuous.comp (by fun_prop)
      map_zero_left := fun q => by simp [h0, j']
      map_one_left := fun q => by simp [g] }⟩


omit [CompactSpace M] in
include hfin hd hinc hc h0 in
/-- A piece of a family of incompressible tori is injective on fundamental groups in the
manifold. -/
theorem isPi1Injective_piece (x : M) :
    Canon.IsPi1Injective (connectedComponentIn (cutSet c) x) := by
  have hS : IsCompact (⋃₀ 𝒰) := hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have hSinj : Canon.IsPi1Injective (⋃₀ 𝒰) := isPi1Injective_of_forall_isClopen
    fun y ⟨T, hT, hyT⟩ => ⟨T, subset_sUnion_of_mem hT,
      ⟨(TorusFamily.isCompact (hinc T hT)).isClosed.preimage continuous_subtype_val,
        TorusFamily.isOpen_preimage_of_mem hfin hd hinc hT⟩, hyT,
      TorusFamily.isPi1Injective (hinc T hT)⟩
  exact isPi1Injective_piece_of_collar hS hSinj hc h0 x

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
include hc hint in
/-- The ends of the band and the boundary lie in the cut manifold. -/
theorem ends_union_boundary_subset :
    c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M ⊆
      (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
  rintro y (⟨p, hp, rfl⟩ | hy) ⟨q, hq, hqe⟩
  · rw [hc.injective hqe] at hq
    rcases hp with hp | hp <;> rw [mem_ofPred_eq, hp] at hq
    exacts [lt_irrefl _ hq.2, lt_irrefl _ hq.1]
  · exact notMem_boundary_band hint q (hqe ▸ hy)

omit [SecondCountableTopology M] [CompactSpace M] in
include hfin hinc hc hint in
/-- The boundary is relatively clopen among the ends of the band and the boundary. -/
theorem isClopen_boundary_ends : IsClopen (Subtype.val ⁻¹' (𝓡∂ 3).boundary M :
    Set ↥(c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M)) := by
  refine ⟨(Canon.manifoldBoundary_eq_boundary (n := 3) (M := M) ▸
    Canon.isClosed_manifoldBoundary).preimage continuous_subtype_val, ?_⟩
  have hS : IsCompact (⋃₀ 𝒰) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  convert ((isClosed_ends hS hc).isOpen_compl).preimage
    (continuous_subtype_val (p := (· ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M))) using 1
  ext ⟨y, hy⟩
  refine ⟨fun hb hye => ?_, fun hye => hy.resolve_left hye⟩
  obtain ⟨q, -, rfl⟩ := hye
  exact notMem_boundary_band hint q hb

variable [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]

include hfin hd hinc hc h0 hint in
/-- The ends of the band and the boundary together are injective on fundamental groups. -/
theorem isPi1Injective_ends_union_boundary (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (hne : 𝒰.Nonempty) :
    Canon.IsPi1Injective (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) := by
  obtain ⟨T₀, hT₀⟩ := hne
  have hbdM : ∀ y ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) y ≃ₜ Circle × Circle) := by
    rw [Canon.manifoldBoundary_eq_boundary]
    exact hbd
  obtain ⟨j₀, -, -, hj₀⟩ := exists_map_of_isIncompressibleTorus (hinc T₀ hT₀)
  have hinjM : Canon.IsPi1Injective ((𝓡∂ 3).boundary M) := by
    rw [← Canon.manifoldBoundary_eq_boundary]
    exact isPi1Injective_manifoldBoundary hirr hbdM j₀ hj₀
  refine isPi1Injective_of_forall_isClopen fun y hy => ?_
  rcases hy with hy | hy
  · obtain ⟨g, hge, hyg, hgE, hgc, hgi⟩ := exists_end_torus hfin hd hinc hc h0 hint y hy
    refine ⟨range g, hgE.trans subset_union_left, hgc, hyg, ?_⟩
    exact Canon.isPi1Injective_range hge fun a l hl => Path.Homotopic.Quotient.eq.1
      ((Canon.fundamentalGroup_map_injective_iff g a).1 (hgi a) _
        (Path.Homotopic.Quotient.eq.2 hl))
  · exact ⟨_, subset_union_right, isClopen_boundary_ends hfin hinc hc hint, hy, hinjM⟩

include hfin hd hinc hc h0 hint in
/-- **The pieces of a family of incompressible tori** in an irreducible orientable manifold are
bordered pieces. -/
theorem isBorderedPiece_piece (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hne : 𝒰.Nonempty) {x : M} (hx : x ∈ cutSet c) :
    IsBorderedPiece ↥(connectedComponentIn (cutSet c) x) := by
  classical
  have hS : IsCompact (⋃₀ 𝒰) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hMt)
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM
  have hsurf := manifoldInterior_sUnion_tori hfin hd hinc
  obtain ⟨T₀, hT₀⟩ := hne
  set Z := (c '' {p : ↥(⋃₀ 𝒰) × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hZ
  set E := c '' {p : ↥(⋃₀ 𝒰) × ℝ | p.2 = 1 ∨ p.2 = -1} with hE
  set P := connectedComponentIn Z x
  have hcopy := exists_end_torus hfin hd hinc hc h0 hint
  have hball : ∀ z ∈ E, ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f →
      ¬ connectedComponentIn E z ⊆ range f := fun z hz f hf hsub => by
    obtain ⟨g, -, hzg, hgE, -, hgi⟩ := hcopy z hz
    exact not_range_subset_ball hgi hf
      (((isPreconnected_range g.continuous).subset_connectedComponentIn hzg hgE).trans hsub)
  have hPc : IsClosed P := isClosed_piece hc hx
  have hbP : Canon.manifoldBoundary 3 P = Subtype.val ⁻¹' (E ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hS hc hx
  obtain ⟨y, hyE⟩ : ∃ y : P, (y : M) ∈ E := by
    by_contra hE0
    push Not at hE0
    have huniv : P = univ := IsClopen.eq_univ ⟨hPc, isOpen_iff_mem_nhds.2 fun z hz =>
      mem_nhds_piece hS hc hx hz (hE0 ⟨z, hz⟩)⟩ ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨s, hs⟩ := (TorusFamily.isConnected (hinc T₀ hT₀)).nonempty
    exact connectedComponentIn_subset Z x
      (huniv ▸ mem_univ (c (⟨s, T₀, hT₀, hs⟩, 0)) : c (⟨s, T₀, hT₀, hs⟩, 0) ∈ P)
      ⟨(⟨s, T₀, hT₀, hs⟩, 0), by norm_num, rfl⟩
  refine
    { compactSpace := isCompact_iff_compactSpace.1 hPc.isCompact
      connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
      isOrientableManifold := isOrientableManifold_piece hS hc hx hsurf hor
      isIrreducible := isIrreducible_piece hS hc hx hsurf hirr' hball
      exists_torus := ?_ }
  obtain ⟨g, hge, hyg, hgE, -, hgi⟩ := hcopy y hyE
  have hgP : range g ⊆ P := by
    show range g ⊆ connectedComponentIn Z x
    rw [connectedComponentIn_eq y.2]
    exact (isPreconnected_range g.continuous).subset_connectedComponentIn hyg
      (hgE.trans (subset_union_left.trans (ends_union_boundary_subset hc hint)))
  let j : C(Circle × Circle, P) :=
    ⟨fun p => ⟨g p, hgP (mem_range_self p)⟩, g.continuous.subtype_mk _⟩
  exact ⟨j, .of_comp j.continuous continuous_subtype_val (hge : IsEmbedding g),
    fun p => hbP.superset (.inl (hgE (mem_range_self p))),
    fun p => Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M))) (hgi p)⟩

omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] [CompactSpace M] in
include hfin hinc hc hint in
/-- A component of the boundary of a piece is one of the ends of the band and the boundary of the
manifold. -/
theorem image_component_piece {x : M} (hx : x ∈ cutSet c)
    (y : Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x)) :
    Subtype.val '' connectedComponentIn
        (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x)) y.1 =
      connectedComponentIn (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) y.1.1 := by
  suffices h : ∀ z : ↥(connectedComponentIn (cutSet c) x), z ∈ Canon.manifoldBoundary 3 _ →
      Subtype.val '' connectedComponentIn
          (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x)) z =
        connectedComponentIn (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) z.1 from
    h y.1 y.2
  clear y
  intro y hy
  have hS : IsCompact (⋃₀ 𝒰) :=
    hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  let A := c '' {p : ↥(⋃₀ 𝒰) × ℝ | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M
  have hbP : Canon.manifoldBoundary 3 (connectedComponentIn (cutSet c) x) =
      Subtype.val ⁻¹' A := manifoldBoundary_piece hS hc hx
  have hPA : IsClopen (Subtype.val ⁻¹' (connectedComponentIn (cutSet c) x) : Set A) := by
    refine ⟨(isClosed_piece hc hx).preimage continuous_subtype_val, ?_⟩
    obtain ⟨O, hO, hOP⟩ := exists_isOpen_inter_cut hS hc hx
    convert hO.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext z
    show (z : M) ∈ connectedComponentIn (cutSet c) x ↔ _
    rw [show connectedComponentIn (cutSet c) x = O ∩ cutSet c from hOP.symm]
    exact ⟨And.left, fun hz => ⟨hz, ends_union_boundary_subset hc hint z.2⟩⟩
  have hAP : IsClopen (Subtype.val ⁻¹' (A ∩ (connectedComponentIn (cutSet c) x)) : Set A) := by
    simpa [preimage_inter] using hPA
  have hyA : (y : M) ∈ A := hbP.subset hy
  rw [hbP, image_connectedComponentIn_preimage hyA]
  exact (connectedComponentIn_eq_of_isClopen inter_subset_left hAP ⟨hyA, y.2⟩).symm

omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] [CompactSpace M] in
include hfin hd hinc hc h0 hint in
/-- A component of the boundary of a piece at an end of the band is a torus. -/
theorem nonempty_torus_component_end {x : M} (hx : x ∈ cutSet c)
    (y : Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x))
    (hy : (y.1 : M) ∈ c '' {p | p.2 = 1 ∨ p.2 = -1}) :
    Nonempty (connectedComponentIn
      (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x)) y.1 ≃ₜ Circle × Circle) := by
  obtain ⟨g, hge, hyg, hgE, hgc, -⟩ := exists_end_torus hfin hd hinc hc h0 hint y.1.1 hy
  refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr ?_).trans
    hge.toHomeomorph.symm)⟩
  rw [image_component_piece hfin hinc hc hint hx,
    connectedComponentIn_eq_of_isClopen (hgE.trans subset_union_left) hgc hyg,
    (isPreconnected_range g.continuous).connectedComponentIn hyg]

omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] [CompactSpace M] in
include hfin hinc hc hint in
/-- A component of the boundary of the manifold in a piece is a component of its boundary. -/
theorem nonempty_homeomorph_component_boundary {x : M} (hx : x ∈ cutSet c)
    (y : Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x))
    (hy : (y.1 : M) ∈ (𝓡∂ 3).boundary M) :
    Nonempty (connectedComponentIn
      (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x)) y.1 ≃ₜ
        connectedComponentIn ((𝓡∂ 3).boundary M) (y.1 : M)) := by
  refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_)⟩
  rw [image_component_piece hfin hinc hc hint hx,
    connectedComponentIn_eq_of_isClopen subset_union_right
      (isClopen_boundary_ends hfin hinc hc hint) hy]

omit [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M] [CompactSpace M] in
include hfin hinc hc hint in
/-- The boundary of the manifold consists of tori where it meets a toral piece. -/
theorem nonempty_torus_of_mem_piece {x : M} (hx : x ∈ cutSet c)
    (hP : IsToralPiece ↥(connectedComponentIn (cutSet c) x)) {y : M}
    (hy : y ∈ connectedComponentIn (cutSet c) x) (hyb : y ∈ (𝓡∂ 3).boundary M) :
    Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) y) ≃ₜ Circle × Circle) := by
  have hyP : (⟨y, hy⟩ : ↥(connectedComponentIn (cutSet c) x)) ∈
      Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) x) := by
    rw [manifoldBoundary_piece (hfin.isCompact_sUnion fun T hT =>
      TorusFamily.isCompact (hinc T hT)) hc hx]
    exact .inr hyb
  obtain ⟨e⟩ := nonempty_homeomorph_component_boundary hfin hinc hc hint hx ⟨_, hyP⟩ hyb
  obtain ⟨τ⟩ := hP.nonempty_torus _ hyP
  exact ⟨e.symm.trans τ⟩

include hfin hd hinc hc h0 hint in
/-- A piece that meets only tori of the boundary of the manifold is a toral piece. -/
theorem isToralPiece_piece_of_forall (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hne : 𝒰.Nonempty) {x : M} (hx : x ∈ cutSet c)
    (hbd : ∀ y ∈ connectedComponentIn (cutSet c) x, y ∈ (𝓡∂ 3).boundary M →
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) y) ≃ₜ Circle × Circle)) :
    IsToralPiece ↥(connectedComponentIn (cutSet c) x) := by
  refine (isBorderedPiece_piece hfin hd hinc hc h0 hint hM hirr hne hx).isToralPiece
    fun y hy => ?_
  rcases (manifoldBoundary_piece (hfin.isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (hinc T hT)) hc hx).subset hy with hyE | hyb
  · exact nonempty_torus_component_end hfin hd hinc hc h0 hint hx ⟨y, hy⟩ hyE
  · obtain ⟨e⟩ := nonempty_homeomorph_component_boundary hfin hinc hc hint hx ⟨y, hy⟩ hyb
    obtain ⟨τ⟩ := hbd y y.2 hyb
    exact ⟨e.trans τ⟩

include hfin hd hinc hc h0 hint in
/-- In a manifold with toral boundary the pieces are toral pieces. -/
theorem isToralPiece_piece (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (hne : 𝒰.Nonempty) {x : M} (hx : x ∈ cutSet c) :
    IsToralPiece ↥(connectedComponentIn (cutSet c) x) :=
  isToralPiece_piece_of_forall hfin hd hinc hc h0 hint hM hirr hne hx fun y _ hy => hbd y hy

end Band

end NormalSurfaces.TorusUniqueness
