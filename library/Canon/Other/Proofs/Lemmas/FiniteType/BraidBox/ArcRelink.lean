import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.CkMonotone

/-!
# Arcs in the place of straight strands

Where a link meets the image of a box in straight strands, disjoint embedded arcs in the box that
are straight above and below it may take their place; they need not be graphs over the height. A
family of such arcs moves the link by an isotopy. Where the arcs meet the image of a smaller box
in straight strands, other strands put into that box give again arcs in the larger one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ}

/-- Disjoint immersed arcs in the box, straight above and below it. -/
structure IsArcs (P : Fin m → ℝ → V) : Prop where
  contDiff : ∀ p, ContDiff ℝ ∞ (P p)
  straight : ∀ p, ∀ t ∉ Ioo (0 : ℝ) 1, P p t = strand ([] : BraidWord m) p t
  mem : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, P p t ∈ box m
  injective : ∀ p q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, P p s = P q t → p = q ∧ s = t
  deriv_ne_zero : ∀ p t, deriv (P p) t ≠ 0

/-- Strands are arcs. -/
theorem IsStrands.isArcs {P : Fin m → ℝ → V} (hP : IsStrands P) : IsArcs P where
  contDiff := hP.contDiff
  straight := hP.straight
  mem := hP.mem
  injective p q s hs t _ he := by
    obtain rfl : s = t := by rw [← hP.height p s, ← hP.height q t, he]
    exact ⟨hP.injective p q s hs he, rfl⟩
  deriv_ne_zero p t h0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((hP.contDiff p).differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero] at h
    have h1 : HasDerivAt (fun s => P p s 2) (1 : ℝ) t := by
      simpa only [hP.height] using hasDerivAt_id' t
    exact one_ne_zero (h1.unique (by simpa [Function.comp_def] using h))

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {e : V → M} {L : ProperLink J M c a}

namespace SeesBraidIn

variable (h : SeesBraidIn e ([] : BraidWord m) L)

include h

/-- Substituting arcs keeps a velocity from vanishing. -/
theorem mfderivWithin_relink_arc_ne_zero {P : Fin m → ℝ → V} (hP : IsArcs P) {γ : ℝ → M}
    {S : Set ℝ} {t₀ : ℝ} (hu : UniqueMDiffWithinAt 𝓘(ℝ) S t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S t₀) (hmem : MapsTo γ S L.image) (ht₀ : t₀ ∈ S)
    (hne : mfderivWithin 𝓘(ℝ) J γ S t₀ (1 : ℝ) ≠ 0) :
    mfderivWithin 𝓘(ℝ) J (fun t => relink e (strand ([] : BraidWord m)) P (γ t)) S t₀ (1 : ℝ)
      ≠ 0 := by
  rcases h.inside_or_outside (hmem ht₀) with ⟨p, z₀, hz₀, hx⟩ | hx
  swap
  · have hev : (fun t => relink e (strand ([] : BraidWord m)) P (γ t)) =ᶠ[𝓝[S] t₀] γ :=
      (hγ.continuousWithinAt.eventually_mem (h.isClosed_image_box.isOpen_compl.mem_nhds hx)).mono
        fun t ht => relink_of_notMem _ ht
    rw [hev.mfderivWithin_eq (relink_of_notMem _ hx), relink_of_notMem _ hx]
    exact hne
  have hinv : ∀ v, Function.invFun e (e v) = v :=
    Function.leftInverse_invFun h.isOpenEmbedding.injective
  set y : ℝ → V := fun t => Function.invFun e (γ t) with hy
  have hy0 : y t₀ = strand ([] : BraidWord m) p z₀ := by simp [hy, hx, hinv]
  have hyd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡 3) y S t₀ :=
    ((hx.symm ▸ h.contMDiffAt_invFun (strand ([] : BraidWord m) p z₀) :
      ContMDiffAt J (𝓡 3) ∞ (Function.invFun e) (γ t₀)).mdifferentiableAt
        (by simp)).comp_mdifferentiableWithinAt t₀ hγ
  have hyd' : DifferentiableWithinAt ℝ y S t₀ := hyd.differentiableWithinAt
  set U : Set V := {v | |v 0 - ((p : ℝ) + 1)| < 1 / 2 ∧ |v 1| < 1}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun v : V => |v 0 - ((p : ℝ) + 1)|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun v : V => |v 1|) (by fun_prop) continuous_const)
  have hmemU : ∀ᶠ t in 𝓝[S] t₀, γ t ∈ e '' U :=
    hγ.continuousWithinAt.eventually_mem (hx.symm ▸ (h.isOpenEmbedding.isOpenMap.image_mem_nhds
      (hU.mem_nhds (by norm_num [U, strand_nil]))))
  have hloc : ∀ᶠ t in 𝓝[S] t₀, γ t = e (y t) ∧ (y t 2 ∈ Ioo (0 : ℝ) 1 →
      y t = strand ([] : BraidWord m) p (y t 2)) ∧
      relink e (strand ([] : BraidWord m)) P (γ t) =
        e (y t + (P p (y t 2) - strand ([] : BraidWord m) p (y t 2))) := by
    filter_upwards [hmemU, self_mem_nhdsWithin] with t ⟨v, ⟨hv0, hv1⟩, hvt⟩ htS
    have hyv : y t = v := by simp [hy, ← hvt, hinv]
    rw [abs_lt] at hv0 hv1
    by_cases hb : v ∈ box m
    · obtain ⟨_, hu', huv⟩ := h.inter_box.subset ⟨hmem htS, hvt ▸ mem_image_of_mem e hb⟩
      obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hu'
      obtain rfl := h.isOpenEmbedding.injective (huv.trans hvt.symm)
      obtain rfl : q = p := by
        simp only [strand_nil] at hv0
        simp at hv0
        rcases lt_trichotomy (q : ℕ) p with hl | hl | hl
        · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hl
          linarith
        · exact Fin.ext hl
        · have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hl
          linarith
      rw [hyv, ← hvt, h.relink_strand P q hz]
      refine ⟨rfl, fun _ => by rw [strand_two], ?_⟩
      simp [strand_two]
    · have hz : v 2 ∉ Ioo (0 : ℝ) 1 := fun hz => hb ⟨⟨?_, ?_⟩, ⟨hv1.1.le, hv1.2.le⟩,
        Ioo_subset_Icc_self hz⟩
      · rw [hyv, ← hvt, relink_of_notMem _ fun ⟨u, hu', hue⟩ =>
          hb (h.isOpenEmbedding.injective hue ▸ hu')]
        exact ⟨rfl, fun hz' => absurd hz' hz, by rw [hP.straight p _ hz, sub_self, add_zero]⟩
      · have := (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)
        linarith
      · have : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
        linarith
  set y₂ : ℝ → ℝ := fun t => y t 2 with hy₂
  have hy₂d : HasDerivWithinAt y₂ (derivWithin y S t₀ 2) S t₀ := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      |>.comp_hasDerivWithinAt t₀ hyd'.hasDerivWithinAt
  have hz₂ : y₂ t₀ = z₀ := by simp [hy₂, hy0, strand_two]
  set φ : ℝ → V := fun z => P p z - strand ([] : BraidWord m) p z with hφ
  have hφd : HasDerivAt φ (deriv (P p) z₀ - EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z₀ := by
    refine ((hP.contDiff p).differentiable (by simp) z₀).hasDerivAt.sub ?_
    have e₁ : strand ([] : BraidWord m) p =
        fun z => !₂[(p : ℝ) + 1, 0, 0] + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext z
      ext j
      fin_cases j <;> simp [strand_nil]
    rw [e₁]
    simpa using ((hasDerivAt_id' z₀).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add !₂[(p : ℝ) + 1, 0, 0]
  set g : ℝ → V := fun t => y t + φ (y₂ t) with hg
  have hgd : HasDerivWithinAt g (derivWithin y S t₀ + derivWithin y S t₀ 2 •
      (deriv (P p) z₀ - EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) S t₀ :=
    hyd'.hasDerivWithinAt.add (hφd.scomp_hasDerivWithinAt_of_eq t₀ hy₂d hz₂.symm)
  have hvel : ∀ f : ℝ → V, DifferentiableWithinAt ℝ f S t₀ →
      mfderivWithin 𝓘(ℝ) J (fun t => e (f t)) S t₀ (1 : ℝ) =
        mfderiv (𝓡 3) J e (f t₀) (derivWithin f S t₀) := fun f hf => by
    rw [show (fun t => e (f t)) = e ∘ f from rfl, mfderiv_comp_mfderivWithin t₀
      (h.contMDiff.mdifferentiableAt (by simp)) hf.mdifferentiableWithinAt hu,
      mfderivWithin_eq_fderivWithin]
    exact congrArg (fun v : V => mfderiv (𝓡 3) J e (f t₀) v)
      (fderivWithin_derivWithin (𝕜 := ℝ) (f := f) (s := S) (x := t₀))
  have hevγ : γ =ᶠ[𝓝[S] t₀] fun t => e (y t) := hloc.mono fun t ht => ht.1
  have hevR : (fun t => relink e (strand ([] : BraidWord m)) P (γ t)) =ᶠ[𝓝[S] t₀]
      fun t => e (g t) := hloc.mono fun t ht => ht.2.2
  have hdy : derivWithin y S t₀ ≠ 0 := fun h0 => by
    apply hne
    rw [hevγ.mfderivWithin_eq (hevγ.self_of_nhdsWithin ht₀)]
    exact ((hvel y hyd').trans (congrArg (mfderiv (𝓡 3) J e (y t₀)) h0)).trans (map_zero _)
  rw [hevR.mfderivWithin_eq (hevR.self_of_nhdsWithin ht₀)]
  intro h0
  have h1 : derivWithin g S t₀ = (0 : V) := (h.bijective (g t₀)).injective
    (((hvel g hgd.differentiableWithinAt).symm.trans h0).trans (map_zero _).symm)
  have hU' : UniqueDiffWithinAt ℝ S t₀ := hu.uniqueDiffWithinAt
  rw [hgd.derivWithin hU'] at h1
  by_cases hz : z₀ ∈ Ioo (0 : ℝ) 1
  · -- near an inner point the link runs along the straight strand
    have hin : ∀ᶠ t in 𝓝[S] t₀, y₂ t ∈ Ioo (0 : ℝ) 1 :=
      hy₂d.continuousWithinAt.eventually_mem (hz₂.symm ▸ isOpen_Ioo.mem_nhds hz)
    have hyeq : y =ᶠ[𝓝[S] t₀] fun t => !₂[(p : ℝ) + 1, 0, 0] +
        y₂ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      filter_upwards [hloc, hin] with t ht hti
      rw [ht.2.1 hti]
      ext j
      fin_cases j <;> simp [strand_nil, hy₂]
    have hv : derivWithin y S t₀ =
        derivWithin y S t₀ 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      conv_lhs => rw [hyeq.derivWithin_eq (hyeq.self_of_nhdsWithin ht₀)]
      exact ((hy₂d.smul_const _).const_add _).derivWithin hU'
    rw [smul_sub, ← add_sub_assoc, add_comm, add_sub_assoc, sub_eq_zero.2 hv, add_zero,
      smul_eq_zero] at h1
    exact h1.elim (fun e0 => hdy (by rw [hv, e0, zero_smul])) (hP.deriv_ne_zero p z₀)
  · -- at an end the arcs leave the box straight
    have hd0 : deriv (P p) z₀ - EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 := by
      obtain rfl | rfl : z₀ = 0 ∨ z₀ = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hz
        exact hz.imp (fun hz => le_antisymm hz hz₀.1) fun hz => le_antisymm hz₀.2 hz
      · have hzero : HasDerivWithinAt φ 0 (Iic 0) 0 :=
          (hasDerivWithinAt_const _ _ (0 : V)).congr
            (fun z hz => by simp [hφ, hP.straight p z fun hm => (not_lt.2 hz) hm.1])
            (by simp [hφ, hP.straight p 0 (by simp)])
        exact (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _ hφd.hasDerivWithinAt hzero
      · have hzero : HasDerivWithinAt φ 0 (Ici 1) 1 :=
          (hasDerivWithinAt_const _ _ (0 : V)).congr
            (fun z hz => by simp [hφ, hP.straight p z fun hm => (not_lt.2 hz) hm.2])
            (by simp [hφ, hP.straight p 1 (by simp)])
        exact (uniqueDiffOn_Ici 1 1 self_mem_Ici).eq_deriv _ hφd.hasDerivWithinAt hzero
    rw [hd0, smul_zero, add_zero] at h1
    exact hdy h1

/-- Substituting arcs gives a link. -/
theorem isProperLinkFamily_relink_arcs {P : Fin m → ℝ → V} (hP : IsArcs P) :
    IsProperLinkFamily J (fun i t => relink e (strand ([] : BraidWord m)) P (L.circle i t))
      (fun i t => relink e (strand ([] : BraidWord m)) P (L.arc i t)) := by
  set ρ := relink e (strand ([] : BraidWord m)) P with hρ
  have hL := L.isProperLinkFamily
  have hin : ∀ {x : M}, x ∈ L.image → x ∈ e '' box m →
      ∃ p z, z ∈ Icc (0 : ℝ) 1 ∧ x = e (strand [] p z) := fun hx hb =>
    (h.inside_or_outside hx).resolve_right fun hn => hn hb
  have hinj : ∀ {x y : M}, x ∈ L.image → y ∈ L.image → ρ x = ρ y → x = y := by
    intro x y hx hy hxy
    rcases h.inside_or_outside hx with ⟨p, u, hu, rfl⟩ | hx' <;>
      rcases h.inside_or_outside hy with ⟨q, z, hz, rfl⟩ | hy'
    · rw [hρ, h.relink_strand P p hu, h.relink_strand P q hz] at hxy
      obtain ⟨rfl, rfl⟩ := hP.injective p q u hu z hz (h.isOpenEmbedding.injective hxy)
      rfl
    · rw [hρ, h.relink_strand P p hu, relink_of_notMem P hy'] at hxy
      exact absurd ⟨_, hP.mem p u hu, hxy⟩ hy'
    · rw [hρ, h.relink_strand P q hz, relink_of_notMem P hx'] at hxy
      exact absurd ⟨_, hP.mem q z hz, hxy.symm⟩ hx'
    · rwa [hρ, relink_of_notMem P hx', relink_of_notMem P hy'] at hxy
  have hsm : ∀ (γ : ℝ → M) (S : Set ℝ), ContMDiffOn 𝓘(ℝ) J ∞ γ S → MapsTo γ S L.image →
      ContMDiffOn 𝓘(ℝ) J ∞ (fun t => ρ (γ t)) S := fun γ S hγ hmem =>
    (h.contMDiffOn_relink (P := fun _ => P) (fun p => (hP.contDiff p).comp contDiff_snd)
      (fun _ => hP.straight) hγ hmem).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  refine
    { toIsProperImmersionFamily :=
        ⟨fun i => contMDiffOn_univ.1 (hsm _ _ (hL.circle_smooth i).contMDiffOn
          fun t _ => circle_mem_image L i t),
        fun i t => congrArg ρ (hL.circle_periodic i t),
        fun i t => ?_,
        fun i t => ?_,
        fun i => hsm _ _ (hL.arc_smooth i) fun t ht => arc_mem_image L i ht,
        fun i t ht => h.mfderivWithin_relink_arc_ne_zero hP
          ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
          (((hL.arc_smooth i) t ht).mdifferentiableWithinAt (by simp))
          (fun s hs => arc_mem_image L i hs) ht (hL.arc_velocity i t ht),
        fun i t ht => ?_,
        fun i t ht => ?_⟩
      circle_injective := fun i j s t hst => hL.circle_injective i j s t
        (hinj (circle_mem_image L i s) (circle_mem_image L j t) hst)
      arc_injective := fun i j s hs t ht hst => hL.arc_injective i j s hs t ht
        (hinj (arc_mem_image L i hs) (arc_mem_image L j ht) hst)
      disjoint := fun i j s t ht hst => hL.disjoint i j s t ht
        (hinj (circle_mem_image L i s) (arc_mem_image L j ht) hst) }
  · have := h.mfderivWithin_relink_arc_ne_zero hP (uniqueMDiffWithinAt_univ _)
      (((hL.circle_smooth i) t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (fun s _ => circle_mem_image L i s) (mem_univ t)
      (by rw [mfderivWithin_univ]; exact hL.circle_velocity i t)
    rwa [mfderivWithin_univ] at this
  · rw [J.isInteriorPoint_iff_not_isBoundaryPoint,
      h.isBoundaryPoint_relink_iff P (circle_mem_image L i t),
      ← J.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hL.circle_interior i t
  · rw [h.isBoundaryPoint_relink_iff P (arc_mem_image L i ht)]
    exact hL.arc_boundary i t ht
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hout : L.arc i t ∈ (e '' box m)ᶜ := fun ⟨y, _, hy⟩ =>
      (J.isBoundaryPoint_iff_not_isInteriorPoint _).1
        ((hL.arc_boundary i t hI).2 (by rcases ht with rfl | rfl <;> simp))
        (hy ▸ h.isInteriorPoint y)
    have hev : (fun s => ρ (L.arc i s)) =ᶠ[𝓝[Icc 0 1] t] L.arc i :=
      (((hL.arc_smooth i).continuousOn t hI).eventually_mem
        (h.isClosed_image_box.isOpen_compl.mem_nhds hout)).mono fun s hs => relink_of_notMem P hs
    show ¬IsTangentToBoundary J (ρ (L.arc i t))
      (mfderivWithin 𝓘(ℝ) J (fun s => ρ (L.arc i s)) (Icc 0 1) t (1 : ℝ))
    rw [hev.mfderivWithin_eq (relink_of_notMem P hout), hρ, relink_of_notMem P hout]
    exact hL.arc_transverse i t ht

/-- The link with arcs in the box. -/
def arcsLink {P : Fin m → ℝ → V} (hP : IsArcs P) : ProperLink J M c a :=
  ⟨_, _, h.isProperLinkFamily_relink_arcs hP⟩

open Classical in
/-- The class of the link with arcs in the box. -/
def arcsClass (P : Fin m → ℝ → V) : ProperLinkType J M c a :=
  if hP : IsArcs P then (h.arcsLink hP).type else L.type

lemma arcsClass_eq {P : Fin m → ℝ → V} (hP : IsArcs P) :
    h.arcsClass P = (h.arcsLink hP).type := dif_pos hP

lemma arcsClass_strands {P : Fin m → ℝ → V} (hP : IsStrands P) :
    h.arcsClass P = h.relinkClass P := by
  rw [h.arcsClass_eq hP.isArcs, h.relinkClass_eq hP]
  rfl

/-- A family of arcs moves the link by an isotopy. -/
theorem arcsClass_family {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs (P s))
    (hout : ∀ s p, ∀ t ∉ Ioo (0 : ℝ) 1, P s p t = strand ([] : BraidWord m) p t) :
    h.arcsClass (P 0) = h.arcsClass (P 1) := by
  rw [h.arcsClass_eq (hs 0 (by simp)), h.arcsClass_eq (hs 1 (by simp))]
  refine Quot.eqvGen_sound (.rel _ _ ?_)
  set σ := Real.smoothTransition
  have hmem : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hQ : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P (σ x.1) p x.2 := fun p =>
    (hP p).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hL := L.isProperLinkFamily
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ =>
      relink e (strand ([] : BraidWord m)) (P (σ q.1)) (L.circle i q.2) := fun i => by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact h.contMDiffOn_relink (P := fun s => P (σ s)) hQ (fun s => hout _)
      (hL.circle_smooth i).contMDiffOn fun t _ => circle_mem_image L i t
  have hend : ∀ i u, ∀ t ∈ ({0, 1} : Set ℝ),
      relink e (strand ([] : BraidWord m)) (P (σ u)) (L.arc i t) =
        relink e (strand ([] : BraidWord m)) (P 0) (L.arc i t) := by
    intro i u t ht
    have hb : J.IsBoundaryPoint (L.arc i t) := by
      rcases ht with rfl | rfl
      · exact (hL.arc_boundary i 0 (by simp)).2 (Or.inl rfl)
      · exact (hL.arc_boundary i 1 (by simp)).2 (Or.inr rfl)
    rw [h.relink_of_isBoundaryPoint _ hb, h.relink_of_isBoundaryPoint _ hb]
  refine .rel _ _ ⟨fun i q => relink e (strand ([] : BraidWord m)) (P (σ q.1)) (L.circle i q.2),
    fun i q => relink e (strand ([] : BraidWord m)) (P (σ q.1)) (L.arc i q.2), hc,
    fun i => h.contMDiffOn_relink (P := fun s => P (σ s)) hQ (fun s => hout _)
      (hL.arc_smooth i) fun t ht => arc_mem_image L i ht,
    fun u => h.isProperLinkFamily_relink_arcs (hs _ (hmem u)),
    fun i u => ⟨hend i u 0 (by simp), hend i u 1 (by simp)⟩, fun i t => ?_, fun i t _ => ?_⟩
  all_goals simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
  all_goals exact ⟨rfl, rfl⟩

/-- Arcs that meet the image of a smaller box in straight strands give a link that sees straight
strands in that box. -/
theorem seesBraidIn_arcsLink {P : Fin m → ℝ → V} (hP : IsArcs P) {Φ : V → V}
    (hΦ : Topology.IsOpenEmbedding Φ) (hΦs : ContDiff ℝ ∞ Φ)
    (hΦd : ∀ x, Bijective (fderiv ℝ Φ x)) (hsub : Φ '' box n ⊆ box m)
    (hin : (⋃ p, P p '' Icc 0 1) ∩ Φ '' box n = Φ '' geometricBraid ([] : BraidWord n)) :
    SeesBraidIn (e ∘ Φ) ([] : BraidWord n) (h.arcsLink hP) where
  isOpenEmbedding := h.isOpenEmbedding.comp hΦ
  contMDiff := h.contMDiff.comp hΦs.contMDiff
  bijective x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
      (hΦs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h.bijective (Φ x)).comp (hΦd x)
  isPure := by simp [BraidGroup.ofWord]
  inter_box := by
    have himg : (h.arcsLink hP).image = relink e (strand ([] : BraidWord m)) P '' L.image := by
      simp only [ProperLink.image, arcsLink, image_union, image_iUnion, range_comp', image_image]
    rw [himg, image_comp, image_comp, ← hin]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨r, hr, rfl⟩, y, hy, hye⟩
      rcases h.inside_or_outside hr with ⟨p, z, hz, rfl⟩ | hr'
      · rw [h.relink_strand P p hz] at hye ⊢
        exact ⟨_, ⟨mem_iUnion.2 ⟨p, z, hz, rfl⟩,
          (h.isOpenEmbedding.injective hye) ▸ hy⟩, rfl⟩
      · rw [relink_of_notMem _ hr'] at hye
        exact absurd ⟨y, hsub hy, hye⟩ hr'
    · rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact ⟨⟨_, (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1,
        h.relink_strand P p hz⟩, mem_image_of_mem e hyb⟩

/-- Strands put into the smaller box of arcs give the class of the arcs changed there. -/
theorem arcsClass_insert {P Q : Fin m → ℝ → V} (hP : IsArcs P) (hQ : IsArcs Q) {Φ : V → V}
    (hsub : Φ '' box n ⊆ box m) (h' : SeesBraidIn (e ∘ Φ) ([] : BraidWord n) (h.arcsLink hP))
    {S : Fin n → ℝ → V} (hS : IsStrands S)
    (hPQ : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, (P p t ∉ Φ '' box n ∧ Q p t = P p t) ∨
      ∃ q, ∃ z ∈ Icc (0 : ℝ) 1,
        P p t = Φ (strand ([] : BraidWord n) q z) ∧ Q p t = Φ (S q z)) :
    h'.relinkClass S = h.arcsClass Q := by
  have key : ∀ x ∈ L.image, relink (e ∘ Φ) (strand ([] : BraidWord n)) S
      (relink e (strand ([] : BraidWord m)) P x) = relink e (strand ([] : BraidWord m)) Q x := by
    intro x hx
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx'
    · rw [h.relink_strand P p hz, h.relink_strand Q p hz]
      rcases hPQ p z hz with ⟨hout, he⟩ | ⟨q, u, hu, hPu, hQu⟩
      · rw [relink_of_notMem _ (by
          rw [image_comp]
          rintro ⟨y, hy, hye⟩
          exact hout (h.isOpenEmbedding.injective hye ▸ hy)), he]
      · rw [hPu, hQu]
        exact h'.relink_strand S q hu
    · rw [relink_of_notMem P hx', relink_of_notMem Q hx']
      refine relink_of_notMem _ ?_
      rw [image_comp]
      exact fun hc => hx' (image_mono hsub hc)
  rw [h'.relinkClass_eq hS, h.arcsClass_eq hQ]
  refine Quot.eqvGen_sound (.rel _ _ (ProperLink.isIsotopic_of_range_eq (fun i => ⟨?_, ?_⟩)
    fun i => ⟨?_, ?_, ?_⟩))
  · exact congrArg range (funext fun t => key _ (circle_mem_image L i t))
  · refine ⟨0, 0, key _ (circle_mem_image L i 0), ?_⟩
    show SameRay ℝ (curveVelocity J (fun t => relink (e ∘ Φ) (strand ([] : BraidWord n)) S
      (relink e (strand ([] : BraidWord m)) P (L.circle i t))) 0 : V)
      (curveVelocity J (fun t => relink e (strand ([] : BraidWord m)) Q (L.circle i t)) 0)
    rw [funext fun t => key _ (circle_mem_image L i t)]
    exact SameRay.rfl
  · exact image_congr fun t ht => key _ (arc_mem_image L i ht)
  · exact key _ (arc_mem_image L i (by simp))
  · exact key _ (arc_mem_image L i (by simp))

end SeesBraidIn

end Canon.BraidWord
