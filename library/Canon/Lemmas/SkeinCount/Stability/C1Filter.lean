/-
Lemmas only: convergence in the first derivatives, and the curves near a given one.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Closeness in the first derivatives

`SkeinsOnBranes.c1Filter I J u R` is the filter of the maps whose differentials are close to that
of `u` on compact sets of tangent vectors over the region `R`.  In a space of curves, a property
eventual in this filter holds of all curves near a given one, reparametrised
(`SkeinsOnBranes.HasCurveTopology.eventually_exists_reparam`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  [IsManifold J 1 Z]

variable (I J) in
/-- The maps close to `u` in the first derivatives over the region `R`: for a compact set of
tangent vectors over `R` and an open set containing the graph of the differential of `u` on it,
those whose differentials have their graphs there in the set. -/
def c1Filter (u : Y → Z) (R : Set Y) : Filter (Y → Z) :=
  ⨅ p ∈ {p : Set (TangentBundle I Y) × Set (TangentBundle I Y × TangentBundle J Z) |
      IsCompact p.1 ∧ (∀ v ∈ p.1, v.proj ∈ R) ∧ IsOpen p.2 ∧
        ∀ v ∈ p.1, (v, tangentMap I J u v) ∈ p.2},
    𝓟 {h | ∀ v ∈ p.1, (v, tangentMap I J h v) ∈ p.2}

/-- Closeness over a compact set of vectors is eventual. -/
theorem eventually_c1Filter_tangentMap_mem {u : Y → Z} {R : Set Y}
    {K : Set (TangentBundle I Y)} (hK : IsCompact K) (hKR : ∀ v ∈ K, v.proj ∈ R)
    {N : Set (TangentBundle I Y × TangentBundle J Z)} (hN : IsOpen N)
    (hu : ∀ v ∈ K, (v, tangentMap I J u v) ∈ N) :
    ∀ᶠ h in c1Filter I J u R, ∀ v ∈ K, (v, tangentMap I J h v) ∈ N :=
  mem_iInf_of_mem (K, N) (mem_iInf_of_mem ⟨hK, hKR, hN, hu⟩ (mem_principal_self _))

/-- The differential of a map which is continuously differentiable is covered, on a compact set
of vectors, by finitely many compact sets with open sets of values, each product lying in a given
neighbourhood of the graph. -/
theorem exists_finset_boxes [LocallyCompactSpace F] [LocallyCompactSpace Y] {u : Y → Z}
    (hu : ContMDiff I J 1 u) {K : Set (TangentBundle I Y)} (hK : IsCompact K)
    {N : Set (TangentBundle I Y × TangentBundle J Z)} (hN : IsOpen N)
    (hKN : ∀ v ∈ K, (v, tangentMap I J u v) ∈ N) :
    ∃ L : Finset (Set (TangentBundle I Y) × Set (TangentBundle J Z)),
      (∀ b ∈ L, IsCompact b.1 ∧ IsOpen b.2 ∧ tangentMap I J u '' b.1 ⊆ b.2) ∧
      ∀ v ∈ K, ∃ b ∈ L, v ∈ b.1 ∧ b.1 ×ˢ b.2 ⊆ N := by
  classical
  have hcont := hu.continuous_tangentMap (le_refl 1)
  have key : ∀ v ∈ K, ∃ b : Set (TangentBundle I Y) × Set (TangentBundle J Z),
      IsCompact b.1 ∧ b.1 ∈ 𝓝 v ∧ IsOpen b.2 ∧ tangentMap I J u '' b.1 ⊆ b.2 ∧
        b.1 ×ˢ b.2 ⊆ N := by
    intro v hv
    obtain ⟨A, O, hA, hO, hvA, hvO, hAO⟩ :=
      isOpen_prod_iff.1 hN v (tangentMap I J u v) (hKN v hv)
    let e := trivializationAt F (TangentSpace I) v.proj
    have hve : v ∈ e.source :=
      e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt' v.proj)
    have hG : IsOpen (e.source ∩ A ∩ tangentMap I J u ⁻¹' O) :=
      (e.open_source.inter hA).inter (hO.preimage hcont)
    have himg : e '' (e.source ∩ A ∩ tangentMap I J u ⁻¹' O) ∈ 𝓝 (e v) :=
      (e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hG fun w hw => hw.1.1).mem_nhds
        ⟨v, ⟨⟨hve, hvA⟩, hvO⟩, rfl⟩
    obtain ⟨C, hC, hCsub, hCc⟩ := local_compact_nhds himg
    have hCt : C ⊆ e.target := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hCsub hz
      exact e.map_source hw.1.1
    have hsub : e.toOpenPartialHomeomorph.symm '' C ⊆
        e.source ∩ A ∩ tangentMap I J u ⁻¹' O := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hCsub hz
      rw [show e.toOpenPartialHomeomorph.symm (e w) = w from e.toOpenPartialHomeomorph.left_inv
        hw.1.1]
      exact hw
    refine ⟨(e.toOpenPartialHomeomorph.symm '' C, O),
      hCc.image_of_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.mono hCt), ?_, hO,
      image_subset_iff.2 fun w hw => (hsub hw).2,
      fun p hp => hAO ⟨(hsub hp.1).1.2, hp.2⟩⟩
    filter_upwards [e.open_source.mem_nhds hve,
      (e.toOpenPartialHomeomorph.continuousAt hve).preimage_mem_nhds hC] with w hw hwC
    exact ⟨e w, hwC, e.toOpenPartialHomeomorph.left_inv hw⟩
  choose! b hb using key
  obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover (fun v => (b v).1) fun v hv => (hb v hv).2.1
  refine ⟨t.image b, fun c hc => ?_, fun v hv => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(hb w (htK w hw)).1, (hb w (htK w hw)).2.2.1, (hb w (htK w hw)).2.2.2.1⟩
  · obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 (htcov hv)
    exact ⟨b w, Finset.mem_image_of_mem b hw, hvw, (hb w (htK w hw)).2.2.2.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Ω : Type*} [TopologicalSpace Ω] {curve : Ω → NodalMap E X}

/-- **Nearby curves in the first derivatives, with values.**  In a space of curves, let `U` be
open around the nodes of `c₀`, and let `K` be compact with image in the open set `W`.  A property
which holds of the maps close to `c₀` in the first derivatives over the part outside `U` holds of
every curve near `c₀` after a reparametrisation over an open set containing that part, which also
sends the points of `K` there into `W`; the rest of such a curve lies in `U`. -/
theorem HasCurveTopology.eventually_exists_reparam_mapsTo (h : HasCurveTopology curve) (c₀ : Ω)
    {U : Set X} (hU : IsOpen U)
    (hnodes : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ U)
    {K : Set (curve c₀).carrier} (hK₀ : IsCompact K) {W : Set X} (hW : IsOpen W)
    (hKW : MapsTo (curve c₀).toFun K W)
    {P : ((curve c₀).carrier → X) → Prop}
    (hP : ∀ᶠ f in c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun ((curve c₀).toFun ⁻¹' Uᶜ), P f) :
    ∀ᶠ c in 𝓝 c₀, (curve c).smoothedEuler = (curve c₀).smoothedEuler ∧
      ∃ (V : Set (curve c₀).carrier) (ψ : (curve c₀).carrier → (curve c).carrier),
        IsOpen V ∧ (curve c₀).toFun ⁻¹' Uᶜ ⊆ V ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V ∧ InjOn ψ V ∧
        (∀ p ∈ V, (curve c₀).orientation.PreservesAt (curve c).orientation ψ p ∧
          (p ∈ (𝓡∂ 2).boundary (curve c₀).carrier ↔ ψ p ∈ (𝓡∂ 2).boundary (curve c).carrier)) ∧
        P ((curve c).toFun ∘ ψ) ∧
        MapsTo ((curve c).toFun ∘ ψ) (K ∩ V) W ∧
        (curve c).toFun '' (ψ '' V)ᶜ ⊆ U := by
  classical
  obtain ⟨t, ht, S, hS, hPS⟩ := mem_iInf.1 hP
  have : Fintype t := ht.fintype
  have hcover : ∀ i : t, ∃ L : Finset (Set (TangentBundle (𝓡∂ 2) (curve c₀).carrier) ×
      Set (TangentBundle 𝓘(ℝ, E) X)),
      (∀ b ∈ L, IsCompact b.1 ∧ IsOpen b.2 ∧
        tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun '' b.1 ⊆ b.2) ∧
      ∀ f : (curve c₀).carrier → X,
        (∀ b ∈ L, ∀ v ∈ b.1, v.proj ∈ (curve c₀).toFun ⁻¹' Uᶜ →
          tangentMap (𝓡∂ 2) 𝓘(ℝ, E) f v ∈ b.2) → f ∈ S i := by
    intro i
    by_cases hi : IsCompact i.1.1 ∧ (∀ v ∈ i.1.1, v.proj ∈ (curve c₀).toFun ⁻¹' Uᶜ) ∧
        IsOpen i.1.2 ∧ ∀ v ∈ i.1.1, (v, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun v) ∈ i.1.2
    · obtain ⟨hK, hKR, hN, hKN⟩ := hi
      obtain ⟨L, hL, hLc⟩ := exists_finset_boxes
        ((curve c₀).contMDiff_toFun.of_le (by simp)) hK hN hKN
      refine ⟨L, hL, fun f hf => ?_⟩
      have hmem := hS i
      simp only [mem_ofPred_eq] at hmem
      rw [iInf_pos ⟨hK, hKR, hN, hKN⟩, mem_principal] at hmem
      refine hmem fun v hv => ?_
      obtain ⟨b, hb, hvb, hbN⟩ := hLc v hv
      exact hbN ⟨hvb, hf b hb v hvb (hKR v hv)⟩
    · refine ⟨∅, fun b hb => absurd hb (Finset.notMem_empty b), fun f _ => ?_⟩
      have hmem := hS i
      simp only [mem_ofPred_eq] at hmem
      rw [iInf_neg hi, mem_top] at hmem
      rw [hmem]
      trivial
  choose L hL hLS using hcover
  let σ : (curve c₀).carrier → TangentBundle (𝓡∂ 2) (curve c₀).carrier := fun p => ⟨p, 0⟩
  let L' := insert (σ '' K, Bundle.TotalSpace.proj ⁻¹' W) (Finset.univ.biUnion L)
  have hL' : ∀ b ∈ L', IsCompact b.1 ∧ IsOpen b.2 ∧
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun '' b.1 ⊆ b.2 := fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · refine ⟨hK₀.image (Bundle.Trivialization.continuous_zeroSection ℝ),
        hW.preimage (FiberBundle.continuous_proj E _), ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hKW hp
    · obtain ⟨i, -, hbi⟩ := Finset.mem_biUnion.1 hb
      exact hL i b hbi
  let g : Fin L'.card → Set (TangentBundle (𝓡∂ 2) (curve c₀).carrier) ×
      Set (TangentBundle 𝓘(ℝ, E) X) := fun j => (L'.equivFin.symm j).1
  filter_upwards [h.2 c₀ U hU hnodes L'.card (fun j => (g j).1) (fun j => (g j).2)
    (fun j => hL' _ (L'.equivFin.symm j).2), (h.1.eventually_eq c₀)] with c hc hχ
  obtain ⟨V, ψ, hV, hsub, hψ, hinj, hp, hO, hrest⟩ := hc
  refine ⟨hχ, V, ψ, hV, hsub, hψ, hinj, hp, ?_, fun p hpK => ?_, hrest⟩
  rotate_left
  · have := hO (L'.equivFin ⟨_, Finset.mem_insert_self _ _⟩) (σ p)
    simp only [g, Equiv.symm_apply_apply] at this
    exact this ⟨p, hpK.1, rfl⟩ hpK.2
  have hall : (curve c).toFun ∘ ψ ∈ ⋂ i, S i := mem_iInter.2 fun i => hLS i _ fun b hb v hv hR => by
    have := hO (L'.equivFin ⟨b, Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hb⟩)⟩) v
    simp only [g, Equiv.symm_apply_apply] at this
    exact this hv (hsub hR)
  rw [← hPS] at hall
  exact hall

/-- **Nearby curves in the first derivatives.**  In a space of curves, let `U` be open around the
nodes of `c₀`.  A property which holds of the maps close to `c₀` in the first derivatives over
the part outside `U` holds of every curve near `c₀` after a reparametrisation over an open set
containing that part, and the rest of such a curve lies in `U`. -/
theorem HasCurveTopology.eventually_exists_reparam (h : HasCurveTopology curve) (c₀ : Ω)
    {U : Set X} (hU : IsOpen U)
    (hnodes : ∀ p q, s(p, q) ∈ (curve c₀).nodes → (curve c₀).toFun p ∈ U)
    {P : ((curve c₀).carrier → X) → Prop}
    (hP : ∀ᶠ f in c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (curve c₀).toFun ((curve c₀).toFun ⁻¹' Uᶜ), P f) :
    ∀ᶠ c in 𝓝 c₀, (curve c).smoothedEuler = (curve c₀).smoothedEuler ∧
      ∃ (V : Set (curve c₀).carrier) (ψ : (curve c₀).carrier → (curve c).carrier),
        IsOpen V ∧ (curve c₀).toFun ⁻¹' Uᶜ ⊆ V ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V ∧ InjOn ψ V ∧
        (∀ p ∈ V, (curve c₀).orientation.PreservesAt (curve c).orientation ψ p ∧
          (p ∈ (𝓡∂ 2).boundary (curve c₀).carrier ↔ ψ p ∈ (𝓡∂ 2).boundary (curve c).carrier)) ∧
        P ((curve c).toFun ∘ ψ) ∧
        (curve c).toFun '' (ψ '' V)ᶜ ⊆ U := by
  filter_upwards [h.eventually_exists_reparam_mapsTo c₀ hU hnodes isCompact_empty isOpen_univ
    (fun _ _ => trivial) hP] with c ⟨hχ, V, ψ, hV, hsub, hψ, hinj, hp, hPc, _, hrest⟩
  exact ⟨hχ, V, ψ, hV, hsub, hψ, hinj, hp, hPc, hrest⟩

end SkeinsOnBranes

end
