import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OpenPiece

/-!
# Pulling ribbon graphs back along open embeddings

A ribbon graph inside the image of an open set on which a map is an injective local diffeomorphism
is carried from a graph inside that set, and from one only, up to being carried by the identity.
Graphs carried onto one graph are carried onto one another by the map between their surroundings.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_isCarriedBy_of_injOn`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.of_comp`
* `Canon.EmbeddedRibbonGraph.isCarriedBy_id_of_injOn`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map that takes pieces to pieces, framings to framings, carries the one graph onto the
other. -/
theorem IsCarriedBy.of_tangentMap_eq {f : M → N} (eL : Fin T.numLoops ≃ Fin T'.numLoops)
    (eE : Fin T.numEdges ≃ Fin T'.numEdges) (eC : Fin T.numCoupons ≃ Fin T'.numCoupons)
    (hLc : ∀ i, T'.loopColour (eL i) = T.loopColour i)
    (hEc : ∀ i, T'.edgeColour (eE i) = T.edgeColour i) (hCl : ∀ c, T'.label (eC c) = T.label c)
    (hL : ∀ i t, tangentMap I J f (T.loop i t) = T'.loop (eL i) t)
    (hE : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, tangentMap I J f (T.edge i t) = T'.edge (eE i) t)
    (hC : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon (eC c) p) :
    IsCarriedBy f T T' := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  have hvec : ∀ {p : TangentBundle I M} {q : TangentBundle J N}, tangentMap I J f p = q →
      (differential I J f p.proj p.2 : E') = q.2 := fun h => by subst h; rfl
  refine ⟨eL, eE, eC, hLc, hEc, hCl,
    fun c => ⟨id, contDiff_id, bijOn_id _, fun _ _ => rfl, hC c⟩, fun i => ?_, fun i => ?_⟩
  · refine ⟨CircleReparam.id, fun p => T'.loop (eL i) p.2, ⟨fun t _ => ?_,
      ((T'.isFramedLinkBand.smooth (eL i)).comp hsnd).contMDiffOn, fun u _ t _ => ⟨rfl, ?_⟩,
      fun t _ => ⟨(hvec (hL i t)).symm, rfl⟩, fun u _ t h => h.elim⟩,
      fun u t => T'.isFramedLinkBand.periodic (eL i) t⟩
    · exact congrArg (fun q => q.proj) (hL i t)
    · show LinearIndependent ℝ (M := E')
        ![mfderivWithin 𝓘(ℝ) J (fun v => (T'.loop (eL i) v).proj) univ t (1 : ℝ), _]
      rw [mfderivWithin_univ]
      exact T'.isFramedLinkBand.independent (eL i) t
  · exact ⟨IntervalReparam.id, fun p => T'.edge (eE i) p.2,
      fun t ht => congrArg (fun q => q.proj) (hE i t ht),
      (T'.smooth_edge (eE i)).comp hsnd.contMDiffOn fun p hp => hp.2,
      fun u _ t ht => ⟨rfl, T'.independent_edge (eE i) t ht⟩,
      fun t ht => ⟨(hvec (hE i t ht)).symm, rfl⟩,
      fun u _ t _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Being carried depends only on the map near the graph. -/
theorem IsCarriedBy.congr {f f' : M → N} (h : IsCarriedBy f T T')
    (he : ∀ x ∈ T.image, f' =ᶠ[𝓝 x] f) : IsCarriedBy f' T T' := by
  have hs : ∀ (e : T.Strand) (e' : T'.Strand) (ρ : ℝ → ℝ) (S : Set ℝ)
      (F : ℝ × ℝ → TangentBundle J N),
      CarriesStrand f T T' e e' ρ S F → CarriesStrand f' T T' e e' ρ S F := by
    rintro e e' ρ S F ⟨hc, hs, hi, hb, ha⟩
    have hm : ∀ t ∈ T.domain e, T.curve e t ∈ T.image := fun t ht =>
      .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
    refine ⟨fun t ht => (he _ (hm t ht)).self_of_nhds.trans (hc t ht), hs, hi,
      fun t ht => ⟨(hb t ht).1.trans ?_, (hb t ht).2⟩, ha⟩
    exact (DFunLike.congr_fun (he _ (hm t ht)).mfderiv_eq _).symm
  obtain ⟨eL, eE, eC, h₁, h₂, h₃, hc, hl, hE⟩ := h
  refine ⟨eL, eE, eC, h₁, h₂, h₃, fun c => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨ρ, hρ, hb, hf, hp⟩ := hc c
    exact ⟨ρ, hρ, hb, hf, fun p hq =>
      (he _ (.inr (mem_iUnion.2 ⟨c, p, hq, rfl⟩))).self_of_nhds.trans (hp p hq)⟩
  · obtain ⟨ρ, F, H, hper⟩ := hl i
    exact ⟨ρ, F, hs _ _ _ _ _ H, hper⟩
  · obtain ⟨ρ, F, H⟩ := hE i
    exact ⟨ρ, F, hs _ _ _ _ _ H⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A graph inside the image of an open set, under a map that is an injective local
diffeomorphism there, is carried from a graph inside that set with as many free ends. -/
theorem exists_isCarriedBy_of_injOn {f : M → N} {V : Set M} (hV : IsOpen V) (hinj : InjOn f V)
    (hf : ∀ x ∈ V, IsLocalDiffeomorphAt I J ∞ f x)
    (T' : EmbeddedRibbonGraph κ Coupon J N) (h : T'.image ⊆ f '' V) :
    ∃ T : EmbeddedRibbonGraph κ Coupon I M,
      T.numEnds = T'.numEnds ∧ T.image ⊆ V ∧ IsCarriedBy f T T' := by
  have hW : IsOpen (f '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    have hl := hf x hx
    refine mem_of_superset (Filter.inter_mem
      (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
      (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
        (show hl.localInverse (f x) ∈ V by
          rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hx)))) ?_
    rintro y ⟨hy, hy'⟩
    exact ⟨_, hy', hl.localInverse_right_inv hy⟩
  let W : TopologicalSpace.Opens N := ⟨f '' V, hW⟩
  choose i hi using fun w : W => w.2
  have hfi : f ∘ i = Subtype.val := funext fun w => (hi w).2
  have hival : ∀ w : W, i w ∈ V := fun w => (hi w).1
  have his : ContMDiff J I ∞ i := fun w => by
    have hl := hf _ (hival w)
    have hw : hl.localInverse w.1 = i w := by
      rw [← (hi w).2]; exact hl.localInverse_left_inv hl.localInverse_mem_target
    have hg : ContMDiffAt J I ∞ (fun v : W => hl.localInverse v.1) w :=
      (((hi w).2 ▸ hl.localInverse_contMDiffAt :
        ContMDiffAt J I ∞ hl.localInverse w.1)).comp w contMDiff_subtype_val.contMDiffAt
    refine hg.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ v : W in 𝓝 w, v.1 ∈ hl.localInverse.source ∧ hl.localInverse v.1 ∈ V :=
      (continuous_subtype_val.continuousAt.eventually (hl.localInverse.open_source.mem_nhds
        ((hi w).2 ▸ hl.localInverse_mem_source))).and
        (hg.continuousAt.eventually (hV.mem_nhds
          (show hl.localInverse w.1 ∈ V by rw [hw]; exact hival w)))
    filter_upwards [h1] with v hv
    exact hinj (hival v) hv.2 ((hi v).2.trans (hl.localInverse_right_inv hv.1).symm)
  have hiinj : Injective i := fun v w e => Subtype.ext
    ((hi v).2.symm.trans ((congrArg f e).trans (hi w).2))
  have hid : ∀ w, MDifferentiableAt J I i w := fun w => his.mdifferentiableAt (by simp)
  have hfd : ∀ w, MDifferentiableAt I J f (i w) := fun w =>
    (hf _ (hival w)).mdifferentiableAt (by simp)
  have himm : ∀ w, Injective (mfderiv J I i w) := fun w => by
    have e := mfderiv_comp w (hfd w) (hid w)
    rw [hfi] at e
    intro a b hab
    refine injective_mfderiv_opens_val_of_isManifold W w ?_
    rw [e]
    exact congrArg (mfderiv I J f (i w)) hab
  obtain ⟨T₁, hn, eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩ := T'.exists_map_val W h
  have htm : ∀ p : TangentBundle J W,
      tangentMap I J f (tangentMap J I i p) = tangentMap J J (Subtype.val : W → N) p := fun p => by
    rw [← tangentMap_comp_at p (hfd _) (hid _), hfi]
  refine ⟨T₁.map his hiinj himm, hn, ?_,
    .of_tangentMap_eq eL.symm eE.symm eC.symm (fun j => ?_) (fun j => ?_) (fun c => ?_)
      (fun j t => ?_) (fun j t ht => ?_) fun c p hp => ?_⟩
  · rw [T₁.image_map]
    rintro _ ⟨w, -, rfl⟩
    exact hival w
  · obtain ⟨j, rfl⟩ := eL.surjective j
    exact (congrArg T'.loopColour (eL.symm_apply_apply j)).trans (hLc j).symm
  · obtain ⟨j, rfl⟩ := eE.surjective j
    exact (congrArg T'.edgeColour (eE.symm_apply_apply j)).trans (hEc j).symm
  · obtain ⟨c, rfl⟩ := eC.surjective c
    exact (congrArg T'.label (eC.symm_apply_apply c)).trans (hCl c).symm
  · obtain ⟨j, rfl⟩ := eL.surjective j
    exact ((htm _).trans (hL j t)).trans
      (congrArg (T'.loop · t) (eL.symm_apply_apply j)).symm
  · obtain ⟨j, rfl⟩ := eE.surjective j
    exact ((htm _).trans (hE j t ht)).trans
      (congrArg (T'.edge · t) (eE.symm_apply_apply j)).symm
  · obtain ⟨c, rfl⟩ := eC.surjective c
    exact ((congrFun hfi _).trans (hC c p hp)).trans
      (congrArg (T'.coupon · p) (eC.symm_apply_apply c)).symm

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
  {S : EmbeddedRibbonGraph κ Coupon K P}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E''] in
/-- If `g` carries `S` and `f`, an injective local diffeomorphism of `V`, carries `T` onto one
graph, then a map `F` into `V` with `f ∘ F = g` near `S` carries `S` onto `T`. -/
theorem IsCarriedBy.of_comp [Nonempty M] {f : M → N} {V : Set M} (hV : IsOpen V)
    (hinj : InjOn f V) (hf : ∀ x ∈ V, IsLocalDiffeomorphAt I J ∞ f x) (hTV : T.image ⊆ V)
    {g : P → N} {F : P → M}
    (hF : ∀ x ∈ S.image, MDifferentiableAt K I F x ∧ ∀ᶠ z in 𝓝 x, F z ∈ V ∧ f (F z) = g z)
    (h₁ : IsCarriedBy g S T') (h₂ : IsCarriedBy f T T') : IsCarriedBy F S T := by
  set q : N → M := invFunOn f V
  have hqf : ∀ x ∈ V, q (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hq : ∀ x ∈ V, f '' V ∈ 𝓝 (f x) ∧ ContMDiffAt J I ∞ q (f x) := fun x hx => by
    have hl := hf x hx
    have hN : hl.localInverse.source ∩ hl.localInverse ⁻¹' V ∈ 𝓝 (f x) :=
      Filter.inter_mem (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
        (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
          (show hl.localInverse (f x) ∈ V by
            rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hx)))
    refine ⟨mem_of_superset hN fun y hy => ⟨_, hy.2, hl.localInverse_right_inv hy.1⟩,
      hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [hN] with y hy
    exact (congrArg q (hl.localInverse_right_inv hy.1).symm).trans (hqf _ hy.2)
  have hW : IsOpen (f '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (hq x hx).1
  have hqs : ContMDiffOn J I ∞ q (f '' V) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hq x hx).2.contMDiffWithinAt
  have hT' : T'.image ⊆ f '' V := h₂.image_eq.symm.subset.trans (image_mono hTV)
  have hqi : ∀ y ∈ T'.image, Injective (differential J I q y) := fun y hy a b hab => by
    obtain ⟨x, hx, rfl⟩ := hT' hy
    have hfq : f ∘ q =ᶠ[𝓝 (f x)] id := eventually_of_mem (hW.mem_nhds ⟨x, hx, rfl⟩)
      fun _ hz => invFunOn_eq hz
    have e := mfderiv_comp (f x) (show MDifferentiableAt I J f (q (f x)) by
      rw [hqf x hx]; exact (hf x hx).mdifferentiableAt (by simp))
      ((hq x hx).2.mdifferentiableAt (by simp))
    rw [hfq.mfderiv_eq, mfderiv_id] at e
    exact (DFunLike.congr_fun e a).trans
      ((congrArg (mfderiv I J f (q (f x))) hab).trans (DFunLike.congr_fun e b).symm)
  refine (h₁.trans_of_contMDiffOn (fun x hx => ?_) hW hT' hqs hqi
    (h₂.symm_of_leftInverse hW hT' hqs hqi fun x hx =>
      ⟨(hf x (hTV hx)).mdifferentiableAt (by simp),
        eventually_of_mem (hV.mem_nhds (hTV hx)) hqf⟩)).congr fun x hx => ?_
  · obtain ⟨hFd, hev⟩ := hF x hx
    exact (((hf _ hev.self_of_nhds.1).mdifferentiableAt (by simp)).comp x hFd).congr_of_eventuallyEq
      (hev.mono fun z hz => hz.2.symm)
  · exact (hF x hx).2.mono fun z hz => ((congrArg q hz.2).symm.trans (hqf _ hz.1)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Two graphs inside an open set that an injective local diffeomorphism of it carries to one
graph are carried onto each other by the identity. -/
theorem isCarriedBy_id_of_injOn [Nonempty M] {f : M → N} {V : Set M} (hV : IsOpen V)
    (hinj : InjOn f V) (hf : ∀ x ∈ V, IsLocalDiffeomorphAt I J ∞ f x)
    {T₁ T₂ : EmbeddedRibbonGraph κ Coupon I M} (h₁V : T₁.image ⊆ V) (h₂V : T₂.image ⊆ V)
    (h₁ : IsCarriedBy f T₁ T') (h₂ : IsCarriedBy f T₂ T') : IsCarriedBy id T₁ T₂ :=
  IsCarriedBy.of_comp hV hinj hf h₂V (fun _ hx => ⟨mdifferentiableAt_id,
    eventually_of_mem (hV.mem_nhds (h₁V hx)) fun _ hz => ⟨hz, rfl⟩⟩) h₁ h₂

end Canon.EmbeddedRibbonGraph

end
