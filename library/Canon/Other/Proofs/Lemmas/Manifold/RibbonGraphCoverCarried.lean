import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Numbering
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Ribbon graphs covering the same points are carried onto one another

What a ribbon graph covers does not see the numbering of its pieces, and determines the graph up to
numbering and increasing changes of parameter. So a graph that covers along an injective immersion
what a second one covers is carried onto it.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_map`, `Canon.EmbeddedRibbonGraph.couponsAlong_map`
* `Canon.EmbeddedRibbonGraph.HasPieces.strandsAlong_eq`
* `Canon.EmbeddedRibbonGraph.isCarriedBy_id_of_ofGraph_eq`
* `Canon.EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The image of a graph covers along a map what the graph covers along the composite. -/
theorem strandsAlong_map (T : EmbeddedRibbonGraph κ Coupon I M) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    {g : N → P} (hg : ∀ x, MDifferentiableAt J K g (f x)) :
    (T.map hf hinj himm).strandsAlong K g univ = T.strandsAlong K (g ∘ f) univ := by
  have key : ∀ e, ∀ t ∈ T.domain e, (((T.map hf hinj himm).strandColour e,
      ⟨g ((T.map hf hinj himm).curve e t), differential J K g ((T.map hf hinj himm).curve e t)
        ((T.map hf hinj himm).band e t).2⟩,
      (fun a : ℝ ↦ a • differential J K g ((T.map hf hinj himm).curve e t)
        ((T.map hf hinj himm).velocity e t)) '' Ioi 0) : κ × TangentBundle K P × Set E'') =
      (T.strandColour e,
        ⟨(g ∘ f) (T.curve e t), differential I K (g ∘ f) (T.curve e t) (T.band e t).2⟩,
        (fun a : ℝ ↦ a • differential I K (g ∘ f) (T.curve e t) (T.velocity e t)) '' Ioi 0) := by
    intro e t ht
    have hd : ∀ v, (differential I K (g ∘ f) (T.curve e t) v : E'') =
        differential J K g (f (T.curve e t)) (mfderiv I J f (T.curve e t) v) := fun v ↦
      DFunLike.congr_fun (mfderiv_comp (T.curve e t) (hg _) (hf.mdifferentiable (by simp) _)) v
    rw [T.curve_map hf hinj himm, T.band_map hf hinj himm, T.velocity_map hf hinj himm e ht]
    refine Prod.ext (by rcases e with i | i <;> rfl) (Prod.ext ?_ ?_)
    · exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd _).symm)
    · exact congrArg (fun v : E'' ↦ (fun a : ℝ ↦ a • v) '' Ioi 0) (hd _).symm
  have hdom : ∀ e, (T.map hf hinj himm).domain e = T.domain e := fun e ↦ by
    rcases e with i | i <;> rfl
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, hdom e ▸ ht, trivial, key e t (hdom e ▸ ht)⟩
  · rintro ⟨e, t, ht, -, rfl⟩
    exact ⟨e, t, (hdom e).symm ▸ ht, trivial, (key e t ht).symm⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [TopologicalSpace P] [ChartedSpace H'' P] in
/-- The image of a graph has along a map the coupons that the graph has along the composite. -/
theorem couponsAlong_map (T : EmbeddedRibbonGraph κ Coupon I M) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    (g : N → P) : (T.map hf hinj himm).couponsAlong g = T.couponsAlong (g ∘ f) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Graphs with the same pieces cover the same along every map. -/
theorem HasPieces.strandsAlong_eq {S T : EmbeddedRibbonGraph κ Coupon I M}
    (h : S.HasPieces T T.loop T.edge T.coupon) (f : M → P) (U : Set M) :
    S.strandsAlong K f U = T.strandsAlong K f U := by
  suffices key : ∀ {S T : EmbeddedRibbonGraph κ Coupon I M},
      S.HasPieces T T.loop T.edge T.coupon → T.strandsAlong K f U ⊆ S.strandsAlong K f U from
    (key h.symm).antisymm (key h)
  clear! S T
  intro S T h
  obtain ⟨eL, eE, eC, hl, he, -, hL, hE, -⟩ := h
  have hb : ∀ e : T.Strand, ∀ t ∈ T.domain e, S.band (Sum.map eL eE e) t = T.band e t := by
    rintro (i | i) t ht
    exacts [hL i t, hE i t ht]
  have hd : ∀ e : T.Strand, S.domain (Sum.map eL eE e) = T.domain e := by rintro (i | i) <;> rfl
  have hc : ∀ e : T.Strand, S.strandColour (Sum.map eL eE e) = T.strandColour e := by
    rintro (i | i)
    exacts [hl i, he i]
  rintro q ⟨e, t, ht, hU, rfl⟩
  have hcur : ∀ u ∈ T.domain e, S.curve (Sum.map eL eE e) u = T.curve e u := fun u hu ↦
    congrArg Bundle.TotalSpace.proj (hb e u hu)
  have hv : (S.velocity (Sum.map eL eE e) t : E) = T.velocity e t := by
    show (mfderivWithin 𝓘(ℝ) I (S.curve (Sum.map eL eE e)) (S.domain (Sum.map eL eE e)) t
      (1 : ℝ) : E) = mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) t (1 : ℝ)
    rw [hd e]
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (mfderivWithin_congr hcur (hcur t ht))
  refine ⟨Sum.map eL eE e, t, (hd e).symm ▸ ht, (hcur t ht).symm ▸ hU, ?_⟩
  rw [hc e, hcur t ht, hb e t ht, hv]

omit [FiniteDimensional ℝ E] [TopologicalSpace P] [ChartedSpace H'' P] in
/-- Graphs with the same pieces have the same coupons along every map. -/
theorem HasPieces.couponsAlong_eq {S T : EmbeddedRibbonGraph κ Coupon I M}
    (h : S.HasPieces T T.loop T.edge T.coupon) (f : M → P) :
    S.couponsAlong f = T.couponsAlong f := by
  obtain ⟨eL, eE, eC, -, -, hc, -, -, hC⟩ := h
  refine (eC.surjective.range_comp _).symm.trans (congrArg range (funext fun c ↦ ?_))
  exact Prod.ext (hc c) (funext fun p ↦ congrArg f (hC c p p.2))

variable {T T' : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- Graphs that cover the same have one picture. -/
theorem ofGraph_eq_of_strandsAlong_eq (hs : T.strandsAlong I id univ = T'.strandsAlong I id univ)
    (hc : T.couponsAlong id = T'.couponsAlong id) :
    Skein.RibbonPicture.ofGraph T = Skein.RibbonPicture.ofGraph T' := by
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  refine Prod.ext ?_ ?_
  · suffices key : ∀ {A B : EmbeddedRibbonGraph κ Coupon I M},
        A.strandsAlong I id univ = B.strandsAlong I id univ →
          (Skein.RibbonPicture.ofGraph A).ribbons ⊆ (Skein.RibbonPicture.ofGraph B).ribbons from
      (key hs).antisymm (key hs.symm)
    intro A B hs
    rintro _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨e', t', ht', -, hq⟩ := hs.subset ⟨e, t, ht, trivial, rfl⟩
    simp only [hid, id_eq, Prod.mk.injEq] at hq
    obtain ⟨hcol, hband, hray⟩ := hq
    obtain ⟨a, ha, hav⟩ := hray.subset ⟨r, hr, rfl⟩
    refine ⟨e', t', ht', a, ha, Prod.ext ?_ (Prod.ext ?_ hcol)⟩
    · have hp : A.curve e t = B.curve e' t' :=
        (congrArg (fun q : TangentBundle I M ↦ q.proj) hband :)
      refine Bundle.TotalSpace.ext hp (heq_of_eq (((hid (A.curve e t) _).symm.trans
        (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) hband)).trans (hid (B.curve e' t') _)))
    · exact Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj hband :) (heq_of_eq hav.symm)
  · have hswap := congrArg (Set.image Prod.swap) hc
    rw [couponsAlong, couponsAlong, ← range_comp, ← range_comp] at hswap
    exact hswap

omit [FiniteDimensional ℝ E] in
/-- Graphs with one picture are carried onto one another by the identity. -/
theorem isCarriedBy_id_of_ofGraph_eq [T2Space M]
    (hpic : Skein.RibbonPicture.ofGraph T = Skein.RibbonPicture.ofGraph T') :
    IsCarriedBy id T T' := by
  have hlie := coresLie_of_ofGraph_eq hpic
  have hlie' := coresLie_of_ofGraph_eq hpic.symm
  obtain ⟨eL, eE, eC, φ, ψ, hLc, hEc, hCl, hφ, hψ, hLb, hEb, hCp⟩ :=
    exists_parameters_of_ofGraph_eq hpic hlie'.loop_ne_edge_zero
      hlie.loop_ne_edge_zero
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  refine ⟨eL, eE, eC, hLc, hEc, hCl,
    fun c ↦ ⟨id, contDiff_id, bijOn_id _, fun _ _ ↦ rfl, fun p hp ↦ (hCp c p hp).symm⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · let ρ : CircleReparam := ⟨φ i, (hφ i).1, (hφ i).2.2, (hφ i).2.1⟩
    refine ⟨ρ, fun p ↦ T'.loop (eL i) (φ i p.2), ⟨fun t _ ↦ ?_, ?_, fun u _ t _ ↦ ⟨rfl, ?_⟩,
      fun t _ ↦ ⟨?_, rfl⟩, fun u _ t h ↦ h.elim⟩, fun u t ↦ ?_⟩
    · exact congrArg (fun q ↦ q.proj) (hLb i t).symm
    · exact ((T'.isFramedLinkBand.smooth (eL i)).comp
        ((contMDiff_iff_contDiff.2 (hφ i).1).comp hsnd)).contMDiffOn
    · show LinearIndependent ℝ (M := E)
        ![mfderivWithin 𝓘(ℝ) I (fun v ↦ (T'.loop (eL i) v).proj) univ (φ i t) (1 : ℝ), _]
      rw [mfderivWithin_univ]
      exact T'.isFramedLinkBand.independent (eL i) (φ i t)
    · exact (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (hLb i t)).trans (hid _ _).symm
    · show T'.loop (eL i) (φ i (t + 1)) = _
      rw [(hφ i).2.1, T'.isFramedLinkBand.periodic]
  · obtain ⟨hψs, ⟨hψ0, hψ1⟩, hψd⟩ := hψ i
    obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_contDiff_eqOn_Icc zero_lt_one hψs
    have hΨd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv Ψ t := fun t ht ↦ by
      have hu := uniqueDiffOn_Icc zero_lt_one t ht
      rw [← (hΨ.differentiable (by simp) t).derivWithin hu, derivWithin_congr hΨeq (hΨeq ht)]
      exact hψd t ht
    obtain ⟨F, hF, hFd, hFs, hFeq⟩ := exists_extension_deriv_pos isOpen_univ zero_le_one
      (subset_univ _) hΨ.contDiffOn hΨd
    have hFψ : ∀ t ∈ Icc (0 : ℝ) 1, F t = ψ i t := fun t ht ↦ (hFeq ht).trans (hΨeq ht)
    let ρ : IntervalReparam :=
      ⟨F, hF, hFd, (hFψ 0 (left_mem_Icc.2 zero_le_one)).trans hψ0,
        (hFψ 1 (right_mem_Icc.2 zero_le_one)).trans hψ1, hFs⟩
    have hFb : ∀ t ∈ Icc (0 : ℝ) 1, T'.edge (eE i) (F t) = T.edge i t := fun t ht ↦ by
      rw [hFψ t ht]
      exact hEb i t ht
    have hFI : MapsTo F (Icc 0 1) (Icc 0 1) := fun t ht ↦ ρ.mem_Icc ht
    refine ⟨ρ, fun p ↦ T'.edge (eE i) (F p.2), fun t ht ↦ ?_, ?_, fun u _ t ht ↦ ⟨rfl, ?_⟩,
      fun t ht ↦ ⟨?_, rfl⟩, fun u _ t _ ↦ ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩
    · exact congrArg (fun q ↦ q.proj) (hFb t ht).symm
    · exact (T'.smooth_edge (eE i)).comp
        ((contMDiff_iff_contDiff.2 hF).comp hsnd).contMDiffOn fun p hp ↦ hFI hp.2
    · exact T'.independent_edge (eE i) (F t) (hFI ht)
    · exact (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (hFb t ht)).trans (hid _ _).symm

omit [FiniteDimensional ℝ E] in
/-- Graphs that cover the same are carried onto one another by the identity. -/
theorem isCarriedBy_id_of_strandsAlong_eq [T2Space M]
    (hs : T.strandsAlong I id univ = T'.strandsAlong I id univ)
    (hc : T.couponsAlong id = T'.couponsAlong id) : IsCarriedBy id T T' :=
  isCarriedBy_id_of_ofGraph_eq (ofGraph_eq_of_strandsAlong_eq hs hc)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A graph that covers, along an injective immersion, what a second one covers is carried onto
it. -/
theorem isCarriedBy_of_strandsAlong_eq [T2Space N] {S : EmbeddedRibbonGraph κ Coupon I M}
    {S' : EmbeddedRibbonGraph κ Coupon J N} {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (hs : S.strandsAlong J f univ = S'.strandsAlong J id univ)
    (hc : S.couponsAlong f = S'.couponsAlong id) : IsCarriedBy f S S' := by
  have h₁ : IsCarriedBy f S (S.map hf hinj himm) :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  have h₂ : IsCarriedBy id (S.map hf hinj himm) S' :=
    isCarriedBy_id_of_strandsAlong_eq (T := S.map hf hinj himm)
      ((S.strandsAlong_map hf hinj himm fun _ ↦ mdifferentiableAt_id).trans hs) hc
  have hid : ∀ (y : N) (w : E'), (differential J J id y w : E') = w := fun y w ↦ by
    rw [differential, mfderiv_id]
    rfl
  exact IsCarriedBy.trans (g := id) hf contMDiff_id
    (fun y a b h ↦ (hid y a).symm.trans (h.trans (hid y b))) h₁ h₂

end Canon.EmbeddedRibbonGraph

end
