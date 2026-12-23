import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.FramingEnds
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Carrying glued ribbon graphs by their halves

Two ribbon graphs are each covered by two halves, which meet only at ends of arcs. A smooth
injective immersion that restricts on the halves to maps carrying the halves carries the whole
graphs: near the common ends the deformations of the framing are taken linear, so they agree.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.of_halves`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace H' A'] [IsManifold J ∞ A']

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The cores of a graph pushed along a continuous map form a closed set. -/
lemma isClosed_cores [T2Space M] (G : EmbeddedRibbonGraph κ Coupon I A) {j : A → M}
    (hj : Continuous j) :
    IsClosed {x : M | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x} := by
  have h : {x : M | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x} =
      ⋃ a, (fun s ↦ j (G.curve a s)) '' Icc 0 1 := by
    ext x
    refine ⟨fun ⟨a, s, hs, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · refine mem_iUnion.2 ⟨a, ?_⟩
      rcases a with i | i
      · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hx ▸ ?_⟩
        have := congrArg Bundle.TotalSpace.proj (G.band_inl_add_int i (Int.fract s) ⌊s⌋)
        rw [Int.fract_add_floor] at this
        exact congrArg j this.symm
      · exact ⟨s, hs, hx⟩
    · obtain ⟨a, s, hs, hx⟩ := mem_iUnion.1 hx
      exact ⟨a, s, by rcases a with i | i; exacts [mem_univ _, hs], hx⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun a ↦ (isCompact_Icc.image_of_continuousOn ?_).isClosed
  refine hj.comp_continuousOn ((G.contMDiffOn_curve a).continuousOn.mono ?_)
  rcases a with i | i
  exacts [subset_univ _, subset_rfl]

omit [FiniteDimensional ℝ E] in
/-- A graph covering what a half covers has there the same colour, framing and direction. -/
lemma exists_of_strandsAlong_subset {G : EmbeddedRibbonGraph κ Coupon I A}
    {T : EmbeddedRibbonGraph κ Coupon I M} {j : A → M}
    (h : G.strandsAlong I j univ ⊆ T.strandsAlong I id univ) {a : G.Strand} {s : ℝ}
    (hs : s ∈ G.domain a) :
    ∃ e t, t ∈ T.domain e ∧ T.curve e t = j (G.curve a s) ∧
      T.strandColour e = G.strandColour a ∧
      ((T.band e t).2 : E) = differential I I j (G.curve a s) (G.band a s).2 ∧
      ∃ r : ℝ, 0 < r ∧
        (T.velocity e t : E) = r • (differential I I j (G.curve a s) (G.velocity a s) : E) := by
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  obtain ⟨e, t, ht, -, hq⟩ := h ⟨a, s, hs, mem_univ _, rfl⟩
  simp only [hid, id_eq, Prod.mk.injEq] at hq
  obtain ⟨hcol, hband, hray⟩ := hq
  refine ⟨e, t, ht, (congrArg (fun q : TangentBundle I M ↦ q.proj) hband.symm :), hcol.symm,
    ((congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) hband).trans
      (hid (T.curve e t) (T.band e t).2)).symm, ?_⟩
  obtain ⟨r, hr, hrv⟩ := hray.symm.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  exact ⟨r, hr, ((one_smul ℝ _).symm.trans hrv.symm)⟩

omit [FiniteDimensional ℝ E] in
/-- The cores of a half pushed into a graph covering what the half covers lie in that graph. -/
lemma coresLie_map_of_strandsAlong_subset {G : EmbeddedRibbonGraph κ Coupon I A}
    {T : EmbeddedRibbonGraph κ Coupon I M} {j : A → M} (hj : ContMDiff I I ∞ j) (hji : Injective j)
    (hjd : ∀ a, Injective (differential I I j a))
    (h : G.strandsAlong I j univ ⊆ T.strandsAlong I id univ) :
    CoresLie (G.map hj hji hjd) T := fun a s hs ↦ by
  have hs' : s ∈ G.domain a := by rcases a with i | i <;> exact hs
  obtain ⟨e, t, ht, hc, hcl, -, r, hr, hv⟩ := exists_of_strandsAlong_subset h hs'
  refine ⟨e, t, ht, hc.trans (G.curve_map hj hji hjd a s).symm, hcl.trans ?_, r⁻¹,
    inv_pos.2 hr, ?_⟩
  · rcases a with k | k <;> rfl
  · rw [hv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact G.velocity_map hj hji hjd a hs'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The changes of parameter and deformations of a carried graph, with those of arcs linear near
the ends. -/
lemma IsCarriedBy.exists_strandDeformation {g : A → A'} {G : EmbeddedRibbonGraph κ Coupon I A}
    {G' : EmbeddedRibbonGraph κ Coupon J A'} [FiniteDimensional ℝ E'] (hc : IsCarriedBy g G G')
    (a : G.Strand) :
    ∃ (a' : G'.Strand) (h : ℝ → ℝ) (F : ℝ × ℝ → TangentBundle J A') (S : Set ℝ),
      CarriesStrand g G G' a a' h S F ∧ G'.strandColour a' = G.strandColour a ∧
      Differentiable ℝ h ∧ (∀ t, 0 < deriv h t) ∧ MapsTo h (G.domain a) (G'.domain a') ∧
      (∀ i, a = Sum.inl i → ∀ u t, F (u, t + 1) = F (u, t)) ∧
      ∀ i, a = Sum.inr i → S = {0, 1} ∧ ∀ b ∈ ({0, 1} : Set ℝ),
        ∀ᶠ t in 𝓝[Icc 0 1] b, ∀ u ∈ Icc (0 : ℝ) 1,
          F (u, t) = lineBetween (F (0, t)) (F (1, t)) u := by
  obtain ⟨eL, eE, eC, hLc, hEc, -, -, hL, hE⟩ := hc
  rcases a with i | i
  · obtain ⟨h, F, hF, hper⟩ := hL i
    exact ⟨Sum.inl (eL i), h.toFun, F, ∅, hF, hLc i, h.differentiable, h.deriv_pos,
      fun t _ ↦ mem_univ _, fun _ _ ↦ hper, fun _ hi ↦ (Sum.inl_ne_inr hi).elim⟩
  · obtain ⟨h, F, hF⟩ := hE i
    obtain ⟨F', hF', hlin⟩ := hF.exists_linearNearEnds h
    exact ⟨Sum.inr (eE i), h.toFun, F', {0, 1}, hF', hEc i, h.smooth.differentiable (by simp),
      h.deriv_pos, fun t ht ↦ h.mem_Icc ht, fun _ hi ↦ (Sum.inr_ne_inl hi).elim,
      fun _ _ ↦ ⟨rfl, hlin⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Every point of a carried graph comes from a point of the graph. -/
lemma IsCarriedBy.exists_preimage {g : A → A'} {G : EmbeddedRibbonGraph κ Coupon I A}
    {G' : EmbeddedRibbonGraph κ Coupon J A'} (hc : IsCarriedBy g G G') (a' : G'.Strand) {s' : ℝ}
    (hs' : s' ∈ G'.domain a') : ∃ a s, s ∈ G.domain a ∧ g (G.curve a s) = G'.curve a' s' := by
  obtain ⟨eL, eE, eC, -, -, -, -, hL, hE⟩ := hc
  rcases a' with i | i
  · obtain ⟨h, F, hF, -⟩ := hL (eL.symm i)
    obtain ⟨s, rfl⟩ := h.surjective s'
    exact ⟨Sum.inl (eL.symm i), s, mem_univ _, (hF.1 s (mem_univ _)).trans
      (congrArg (fun k ↦ G'.curve (Sum.inl k) (h.toFun s)) (eL.apply_symm_apply i))⟩
  · obtain ⟨h, F, hF⟩ := hE (eE.symm i)
    obtain ⟨s, rfl⟩ := h.surjective s'
    have hmono : StrictMono h.toFun := strictMono_of_deriv_pos h.deriv_pos
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨hmono.le_iff_le.1 (h.map_zero.le.trans hs'.1), hmono.le_iff_le.1 (hs'.2.trans h.map_one.ge)⟩
    exact ⟨Sum.inr (eE.symm i), s, hs, (hF.1 s hs).trans
      (congrArg (fun k ↦ G'.curve (Sum.inr k) (h.toFun s)) (eE.apply_symm_apply i))⟩

omit [FiniteDimensional ℝ E] in
/-- On the cores of one half the deformations of the framing push forward to one field on the
points of the whole graph, linear near the ends of the half's arcs. -/
lemma IsCarriedBy.exists_pushed_deformation [T2Space M] {j : A → M} {j' : A' → N} {g : A → A'}
    {f : M → N} {G : EmbeddedRibbonGraph κ Coupon I A} {G' : EmbeddedRibbonGraph κ Coupon J A'}
    {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
    (hj : ContMDiff I I ∞ j) (hji : Injective j) (hjd : ∀ a, Injective (differential I I j a))
    (hj' : ContMDiff J J ∞ j') (hjd' : ∀ a, Injective (differential J J j' a))
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g) (hcomm : ∀ a, f (j a) = j' (g a))
    (hG : G.strandsAlong I j univ ⊆ T.strandsAlong I id univ)
    (hG' : G'.strandsAlong J j' univ ⊆ T'.strandsAlong J id univ) (hc : IsCarriedBy g G G') :
    ∃ Ω : ℝ → M → TangentBundle J N,
      (∀ e t, t ∈ T.domain e → T.curve e t ∈ {x : M | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x} →
        (∃ e' t', t' ∈ T'.domain e' ∧ T'.curve e' t' = f (T.curve e t) ∧
          T'.strandColour e' = T.strandColour e ∧ ∃ r : ℝ, 0 < r ∧
            (differential I J f (T.curve e t) (T.velocity e t) : E') = r • T'.velocity e' t') ∧
        (∀ u ∈ Icc (0 : ℝ) 1, (Ω u (T.curve e t)).proj = f (T.curve e t) ∧ LinearIndependent ℝ
          ![(differential I J f (T.curve e t) (T.velocity e t) : E'),
            ((Ω u (T.curve e t)).2 : E')]) ∧
        ((Ω 0 (T.curve e t)).2 : E') = differential I J f (T.curve e t) (T.band e t).2 ∧
        (∀ e' t', t' ∈ T'.domain e' → T'.curve e' t' = f (T.curve e t) →
          ((Ω 1 (T.curve e t)).2 : E') = (T'.band e' t').2) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞
          (fun p : ℝ × ℝ ↦ Ω p.1 (T.curve e p.2))
          (Icc 0 1 ×ˢ (T.domain e ∩ T.curve e ⁻¹'
            {x : M | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x})) (u, t)) ∧
        ∀ i, e = Sum.inr i → (t = 0 ∨ t = 1) → ∀ u ∈ Icc (0 : ℝ) 1,
          ∃ c : ℝ, 0 < c ∧ ((Ω u (T.curve e t)).2 : E') = c • ((Ω 0 (T.curve e t)).2 : E')) ∧
      ∀ i, ∀ b ∈ ({0, 1} : Set ℝ), ∀ᶠ x in 𝓝 (j (G.curve (Sum.inr i) b)),
        (∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x) →
          ∀ u ∈ Icc (0 : ℝ) 1, Ω u x = lineBetween (Ω 0 x) (Ω 1 x) u := by
  classical
  choose σ h Fs Sf hF hcolσ hdh hposh hmh hperF hends using hc.exists_strandDeformation
  set Q := G.map hj hji hjd
  have hdomQ : ∀ a, Q.domain a = G.domain a := fun a ↦ by rcases a with i | i <;> rfl
  have hcurQ : ∀ a s, Q.curve a s = j (G.curve a s) := fun a s ↦ G.curve_map hj hji hjd a s
  -- the value of a deformation depends on the point alone
  have hwd : ∀ a a₁ s s₁, s ∈ G.domain a → s₁ ∈ G.domain a₁ → G.curve a s = G.curve a₁ s₁ →
      ∀ u, Fs a (u, s) = Fs a₁ (u, s₁) := fun a a₁ s s₁ hs hs₁ hp u ↦ by
    obtain ⟨rfl, k, rfl, hk, -⟩ := G.exists_shift_of_curve_eq hs hs₁ hp
    rcases a with i | i
    · have hp : Periodic (fun s ↦ Fs (Sum.inl i) (u, s)) 1 := fun s ↦ hperF _ i rfl u s
      simpa using ((hp.int_mul k) s).symm
    · simp [hk i rfl]
  let Ω : ℝ → M → TangentBundle J N := fun u x ↦
    if hx : ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x then
      tangentMap J J j' (Fs hx.choose (u, hx.choose_spec.choose))
    else ⟨f x, 0⟩
  have hΩ : ∀ a s, s ∈ G.domain a → ∀ u,
      Ω u (j (G.curve a s)) = tangentMap J J j' (Fs a (u, s)) := fun a s hs u ↦ by
    have hx : ∃ a' s', s' ∈ G.domain a' ∧ j (G.curve a' s') = j (G.curve a s) := ⟨a, s, hs, rfl⟩
    show (if hx : _ then _ else _) = _
    rw [dif_pos hx]
    exact congrArg _ (hwd _ _ _ _ hx.choose_spec.choose_spec.1 hs
      (hji hx.choose_spec.choose_spec.2) u)
  have hchain : ∀ (a : A) (v : E), (differential I J f (j a) (differential I I j a v) : E') =
      differential J J j' (g a) (differential I J g a v) := fun a v ↦ by
    have e₁ : mfderiv I J (f ∘ j) a v = mfderiv I J (j' ∘ g) a v := by
      rw [show f ∘ j = j' ∘ g from funext hcomm]
    rw [mfderiv_comp a (hf.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) _),
      mfderiv_comp a (hj'.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _)] at e₁
    exact e₁
  have hpar : ∀ a s, s ∈ G.domain a → ∃ (L : M → ℝ) (U : Set M), IsOpen U ∧
      j (G.curve a s) ∈ U ∧ ContMDiffOn I 𝓘(ℝ) ∞ L U ∧ L (j (G.curve a s)) = s ∧
      ∀ a₁ s₁, s₁ ∈ G.domain a₁ → j (G.curve a₁ s₁) ∈ U → a₁ = a ∧
        L (j (G.curve a₁ s₁)) ∈ G.domain a ∧
        j (G.curve a (L (j (G.curve a₁ s₁)))) = j (G.curve a₁ s₁) := by
    intro a s hs
    have hsQ : s ∈ Q.domain a := (hdomQ a).symm ▸ hs
    obtain ⟨L, U, hU, hxU, hL, hLc, honly⟩ := Q.exists_localParameter a hsQ
    have hLs : L (Q.curve a s) = s := hLc.self_of_nhdsWithin hsQ
    refine ⟨L, U, hU, Eq.subst (motive := (· ∈ U)) (hcurQ a s) hxU, hL,
      (congrArg L (hcurQ a s)).symm.trans hLs, fun a₁ s₁ hs₁ hU₁ ↦ ?_⟩
    obtain ⟨he, hd, hb⟩ := honly a₁ s₁ ((hdomQ a₁).symm ▸ hs₁)
      (Eq.subst (motive := (· ∈ U)) (hcurQ a₁ s₁).symm hU₁)
    have hl : L (Q.curve a₁ s₁) = L (j (G.curve a₁ s₁)) := congrArg L (hcurQ a₁ s₁)
    refine ⟨he, hdomQ a ▸ hl ▸ hd, ?_⟩
    exact (congrArg (fun z ↦ j (G.curve a z)) hl.symm).trans ((hcurQ a _).symm.trans
      ((congrArg Bundle.TotalSpace.proj hb).trans (hcurQ a₁ s₁)))
  refine ⟨Ω, fun e t ht ⟨a, s, hs, hx⟩ ↦ ?_, fun i b hb ↦ ?_⟩
  · obtain ⟨e₁, t₁, ht₁, hc₁, hcl₁, hb₁, r, hr, hv₁⟩ := exists_of_strandsAlong_subset hG hs
    have hsame : T.curve e t = T.curve e₁ t₁ := hx.symm.trans hc₁.symm
    obtain ⟨rfl, -⟩ := T.exists_shift_of_curve_eq ht ht₁ hsame
    have hband : ((T.band e t).2 : E) = differential I I j (G.curve a s) (G.band a s).2 :=
      (congrArg (fun p : TangentBundle I M ↦ (p.2 : E))
        (T.band_eq_of_curve_eq ht ht₁ hsame)).trans hb₁
    have hvel : (T.velocity e t : E) =
        r • (differential I I j (G.curve a s) (G.velocity a s) : E) :=
      (T.velocity_eq_of_curve_eq ht ht₁ hsame).trans hv₁
    obtain ⟨e', t', ht', hc', hcl', hb', r', hr', hv'⟩ :=
      exists_of_strandsAlong_subset hG' (hmh a hs)
    set y := G'.curve (σ a) (h a s) with hy
    have hgy : g (G.curve a s) = y := (hF a).1 s hs
    have hfy : f (T.curve e t) = j' y := by rw [← hx, hcomm, hgy]
    have hpr : ∀ u ∈ Icc (0 : ℝ) 1, (Fs a (u, s)).proj = y := fun u hu ↦
      ((hF a).2.2.1 u hu s hs).1
    have hsnd : ∀ u ∈ Icc (0 : ℝ) 1, ((Ω u (T.curve e t)).2 : E') =
        differential J J j' y ((Fs a (u, s)).2 : E') := fun u hu ↦ by
      rw [← hx, hΩ a s hs]
      show (mfderiv J J j' (Fs a (u, s)).proj (Fs a (u, s)).2 : E') = _
      rw [hpr u hu]
      rfl
    let D : E' →L[ℝ] E' := differential J J j' y
    let Df : E →L[ℝ] E' := differential I J f (T.curve e t)
    let Dj : E →L[ℝ] E := differential I I j (G.curve a s)
    let Dg : E →L[ℝ] E' := differential I J g (G.curve a s)
    have hch : ∀ v : E, Df (Dj v) = D (Dg v) := fun v ↦
      (congrArg (fun z ↦ (differential I J f z : E →L[ℝ] E') (Dj v)) hx.symm).trans
        ((hchain (G.curve a s) v).trans
          (congrArg (fun z ↦ (differential J J j' z : E' →L[ℝ] E') (Dg v)) hgy))
    -- the velocity pushed forward
    have hdv : (differential I J f (T.curve e t) (T.velocity e t) : E') =
        (r * deriv (h a) s / r') • T'.velocity e' t' := by
      have e₁ : Dg (G.velocity a s) = deriv (h a) s • G'.velocity (σ a) (h a s) :=
        velocity_eq_smul (hdh a) (hmh a) (fun t ht ↦ (hF a).1 t ht) hs
          (hg.mdifferentiable (by simp) _)
      have e₃ : (T'.velocity e' t' : E') = r' • D (G'.velocity (σ a) (h a s)) := hv'
      show Df (T.velocity e t) = _
      rw [show (T.velocity e t : E) = r • Dj (G.velocity a s) from hvel, map_smul, hch, e₁,
        map_smul, e₃, smul_smul, smul_smul, div_mul_cancel₀ _ hr'.ne']
    have hrr : 0 < r * deriv (h a) s / r' := div_pos (mul_pos hr (hposh a s)) hr'
    refine ⟨⟨e', t', ht', hc'.trans hfy.symm, hcl'.trans ((hcolσ a).trans (hcl₁.symm)), _, hrr,
      hdv⟩, fun u hu ↦ ⟨?_, ?_⟩, ?_, fun e₂ t₂ ht₂ hc₂ ↦ ?_, fun u hu ↦ ?_, fun i hi hend u hu ↦ ?_⟩
    · rw [← hx, hΩ a s hs, hcomm]
      show j' (Fs a (u, s)).proj = _
      rw [hpr u hu, hgy]
    · rw [hsnd u hu, hdv]
      have hi := linearIndependent_differential (v' := T'.velocity e' t') (c := r'⁻¹)
        (hjd' y) (by rw [hv', smul_smul, inv_mul_cancel₀ hr'.ne', one_smul])
        ((hF a).2.2.1 u hu s hs).2
      refine LinearIndependent.pair_iff.2 fun p q hpq ↦ ?_
      obtain ⟨hp, hq⟩ := LinearIndependent.pair_iff.1 hi (p * (r * deriv (h a) s / r')) q
        (by rw [mul_smul]; exact hpq)
      exact ⟨(mul_eq_zero.1 hp).resolve_right hrr.ne', hq⟩
    · refine ((hsnd 0 (left_mem_Icc.2 zero_le_one)).trans
        (congrArg D ((hF a).2.2.2.1 s hs).1)).trans ((hch _).symm.trans ?_)
      exact (congrArg Df hband).symm
    · rw [hsnd 1 (right_mem_Icc.2 zero_le_one), ((hF a).2.2.2.1 s hs).2, ← hb']
      exact congrArg (fun p : TangentBundle J N ↦ (p.2 : E'))
        (T'.band_eq_of_curve_eq ht' ht₂ (hc'.trans (hfy.symm.trans hc₂.symm)))
    · obtain ⟨L, U, hU, hxU, hL, hLs, honly⟩ := hpar a s hs
      rw [hx] at hxU hLs
      set S := {x : M | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x}
      set D' := Icc (0 : ℝ) 1 ×ˢ (T.domain e ∩ T.curve e ⁻¹' S)
      have hloc : ∀ x ∈ U, x ∈ S → L x ∈ G.domain a ∧ j (G.curve a (L x)) = x := by
        rintro x hxU' ⟨a₁, s₁, hs₁, rfl⟩
        exact (honly a₁ s₁ hs₁ hxU').2
      have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ T.curve e p.2) D' (u, t) :=
        ContinuousWithinAt.comp (g := T.curve e) (f := Prod.snd) (t := T.domain e)
          ((T.contMDiffOn_curve e).continuousOn t ht) continuousWithinAt_snd fun p hp ↦ hp.2.1
      have hpre : (fun p : ℝ × ℝ ↦ T.curve e p.2) ⁻¹' U ∈ 𝓝[D'] (u, t) :=
        hcont.preimage_mem_nhdsWithin (hU.mem_nhds hxU)
      have hmain : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞
          (fun p : ℝ × ℝ ↦ tangentMap J J j' (Fs a (p.1, L (T.curve e p.2))))
          (D' ∩ (fun p : ℝ × ℝ ↦ T.curve e p.2) ⁻¹' U) (u, t) := by
        refine ((hj'.contMDiff_tangentMap le_rfl) _).comp_contMDiffWithinAt _ ?_
        have hsnd' : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ L (T.curve e p.2))
            (D' ∩ (fun p : ℝ × ℝ ↦ T.curve e p.2) ⁻¹' U) (u, t) :=
          (hL.contMDiffAt (hU.mem_nhds hxU)).comp_contMDiffWithinAt (u, t)
            (ContMDiffWithinAt.comp (g := T.curve e) (f := Prod.snd) (t := T.domain e) (u, t)
              (T.contMDiffOn_curve e t ht)
              ((contDiff_snd.contMDiff) _).contMDiffWithinAt fun p hp ↦ hp.1.2.1)
        exact ContMDiffWithinAt.comp (g := Fs a) (f := fun p : ℝ × ℝ ↦ (p.1, L (T.curve e p.2)))
          (u, t) ((hF a).2.1 (u, L (T.curve e t)) ⟨hu, hLs.symm ▸ hs⟩)
          (((contDiff_fst.contMDiff) _).contMDiffWithinAt.prodMk_space hsnd')
          fun p hp ↦ ⟨hp.1.1, (hloc _ hp.2 hp.1.2.2).1⟩
      refine (hmain.congr (fun p hp ↦ ?_) ?_).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hpre)
      · obtain ⟨hdom, hpL⟩ := hloc _ hp.2 hp.1.2.2
        rw [← hΩ a _ hdom, hpL]
      · show Ω u (T.curve e t) = tangentMap J J j' (Fs a (u, L (T.curve e t)))
        rw [hLs, ← hx, hΩ a s hs]
    · subst hi
      have hbfin : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
        rcases hend with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
      obtain ⟨b, rfl⟩ := hbfin
      have hQT : CoresLie Q T := coresLie_map_of_strandsAlong_subset hj hji hjd hG
      obtain ⟨k, rfl, hs01⟩ := hQT.exists_end (i := i) (b := b) (e := a) (t := s)
        ((hdomQ a).symm ▸ hs) ((hcurQ a s).trans hx)
      obtain ⟨hS, -⟩ := hends (Sum.inr k) k rfl
      obtain ⟨c, hcpos, hcv⟩ := (hF (Sum.inr k)).2.2.2.2 u hu s (hS ▸ hs01)
      exact ⟨c, hcpos, (hsnd u hu).trans ((congrArg D hcv).trans ((map_smul D c _).trans
        (congrArg (c • ·) (hsnd 0 (left_mem_Icc.2 zero_le_one)).symm)))⟩
  · obtain ⟨-, hlin⟩ := hends _ i rfl
    have hbD : b ∈ Icc (0 : ℝ) 1 := by
      rcases hb with rfl | rfl <;> norm_num
    obtain ⟨L, U, hU, hxU, hL, hLb, honly⟩ := hpar (Sum.inr i) b hbD
    have hev := eventually_nhdsWithin_iff.1 (hlin b hb)
    rw [← hLb] at hev
    filter_upwards [hU.mem_nhds hxU,
      ((hL.contMDiffAt (hU.mem_nhds hxU)).continuousAt.eventually hev)] with x hxU' hlx hxS u hu
    obtain ⟨a₁, s₁, hs₁, rfl⟩ := hxS
    obtain ⟨rfl, hdom, hbQ⟩ := honly a₁ s₁ hs₁ hxU'
    set l := L (j (G.curve (Sum.inr i) s₁))
    have hl : l ∈ Icc (0 : ℝ) 1 := hdom
    have hlp : j (G.curve (Sum.inr i) s₁) = j (G.curve (Sum.inr i) l) := hbQ.symm
    rw [hlp, hΩ _ _ hl, hΩ _ _ hl, hΩ _ _ hl, hlx hl u hu]
    have hP := ((hF (Sum.inr i)).2.2.1 1 (right_mem_Icc.2 zero_le_one) l hl).1.trans
      ((hF (Sum.inr i)).2.2.1 0 (left_mem_Icc.2 zero_le_one) l hl).1.symm
    let A₀ := Fs (Sum.inr i) (0, l)
    let B₀ := Fs (Sum.inr i) (1, l)
    let D : E' →L[ℝ] E' := differential J J j' A₀.proj
    have hline : (show E' from (lineBetween A₀ B₀ u).2) =
        (1 - u) • (show E' from A₀.2) + u • (show E' from B₀.2) := lineBetween_snd _ _ _
    have hpush : D (show E' from (lineBetween A₀ B₀ u).2) =
        (1 - u) • D (show E' from A₀.2) +
          u • (differential J J j' B₀.proj : E' →L[ℝ] E') (show E' from B₀.2) := by
      rw [hline, map_add, map_smul, map_smul]
      congr 2
      exact congrArg (fun z ↦ (differential J J j' z : E' →L[ℝ] E') (show E' from B₀.2)) hP.symm
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (hpush.trans
      (lineBetween_snd (tangentMap J J j' A₀) (tangentMap J J j' B₀) u).symm))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A coupon that comes from a carried half goes to a coupon that comes from the image half. -/
lemma IsCarriedBy.exists_coupon {j : A → M} {j' : A' → N} {g : A → A'} {f : M → N}
    {G : EmbeddedRibbonGraph κ Coupon I A} {G' : EmbeddedRibbonGraph κ Coupon J A'}
    {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
    (hc : IsCarriedBy g G G') (hcomm : ∀ a, f (j a) = j' (g a))
    (hsub : G'.couponsAlong j' ⊆ T'.couponsAlong id) {c : Fin T.numCoupons}
    (hmem : (T.label c, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦ id (T.coupon c p)) ∈
      G.couponsAlong j) :
    ∃ c', T'.label c' = T.label c ∧ ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
      BijOn ρ (Icc (0 : ℝ × ℝ) 1) (Icc (0 : ℝ × ℝ) 1) ∧
      EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪ range (T.label c).portPoint) ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon c' (ρ p) := by
  obtain ⟨c₁, hq⟩ := hmem
  obtain ⟨-, -, eC, -, -, hl, hρ, -, -⟩ := hc
  obtain ⟨c', hq'⟩ := hsub ⟨eC c₁, rfl⟩
  obtain ⟨ρ, hρs, hρb, hρi, hρp⟩ := hρ c₁
  simp only [Prod.mk.injEq] at hq hq'
  refine ⟨c', (hq'.1.trans (hl c₁)).trans hq.1, ρ, hρs, hρb, hq.1 ▸ hρi, fun p hp ↦ ?_⟩
  have e₁ := congrFun hq.2 ⟨p, hp⟩
  have e₂ := congrFun hq'.2 ⟨ρ p, hρb.mapsTo hp⟩
  simp only [id_eq] at e₁ e₂
  rw [← e₁, hcomm, hρp p hp, e₂]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A coupon that comes from the image half meets the image of one that comes from the half. -/
lemma IsCarriedBy.exists_coupon_preimage {j : A → M} {j' : A' → N} {g : A → A'} {f : M → N}
    {G : EmbeddedRibbonGraph κ Coupon I A} {G' : EmbeddedRibbonGraph κ Coupon J A'}
    {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
    (hc : IsCarriedBy g G G') (hcomm : ∀ a, f (j a) = j' (g a))
    (hsub : G.couponsAlong j ⊆ T.couponsAlong id) {c' : Fin T'.numCoupons}
    (hmem : (T'.label c', fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦ id (T'.coupon c' p)) ∈
      G'.couponsAlong j') :
    ∃ c, f (T.coupon c 0) ∈ T'.coupon c' '' Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨c₂, hq⟩ := hmem
  obtain ⟨-, -, eC, -, -, -, hρ, -, -⟩ := hc
  obtain ⟨c, hqc⟩ := hsub ⟨eC.symm c₂, rfl⟩
  obtain ⟨ρ, -, hρb, -, hρp⟩ := hρ (eC.symm c₂)
  rw [eC.apply_symm_apply] at hρp
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e₁ := congrFun (congrArg Prod.snd hqc) ⟨0, h0⟩
  have e₂ := congrFun (congrArg Prod.snd hq) ⟨ρ 0, hρb.mapsTo h0⟩
  simp only [id_eq] at e₁ e₂
  exact ⟨c, ρ 0, hρb.mapsTo h0, by rw [← e₂, ← hρp 0 h0, ← hcomm, e₁]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Coupons of two graphs matched up to parameter are matched one to one. -/
lemma exists_couponEquiv {f : M → N} (hf : Injective f) {T : EmbeddedRibbonGraph κ Coupon I M}
    {T' : EmbeddedRibbonGraph κ Coupon J N}
    (h₁ : ∀ c, ∃ c', T'.label c' = T.label c ∧ ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
      BijOn ρ (Icc (0 : ℝ × ℝ) 1) (Icc (0 : ℝ × ℝ) 1) ∧
      EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪ range (T.label c).portPoint) ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon c' (ρ p))
    (h₂ : ∀ c', ∃ c, f (T.coupon c 0) ∈ T'.coupon c' '' Icc (0 : ℝ × ℝ) 1) :
    ∃ eC : Fin T.numCoupons ≃ Fin T'.numCoupons, (∀ c, T'.label (eC c) = T.label c) ∧
      ∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
        BijOn ρ (Icc (0 : ℝ × ℝ) 1) (Icc (0 : ℝ × ℝ) 1) ∧
        EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪ range (T.label c).portPoint) ∧
        ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon (eC c) (ρ p) := by
  choose φ hl hρ using h₁
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hinj : Injective φ := fun c d hcd ↦ by
    obtain ⟨ρ, -, hb, -, hc⟩ := hρ c
    obtain ⟨ρ', -, hb', -, hd⟩ := hρ d
    obtain ⟨q, hq, hq'⟩ := hb'.surjOn (hb.mapsTo h0)
    have := hd q hq
    rw [hq', ← hcd, ← hc 0 h0] at this
    exact (congrArg Prod.fst (T.injOn_coupon (x₁ := (c, (0 : ℝ × ℝ))) (x₂ := (d, q)) h0 hq
      (hf this.symm)))
  have hsurj : Surjective φ := fun c' ↦ by
    obtain ⟨c, q, hq, hc⟩ := h₂ c'
    obtain ⟨ρ, -, hb, -, hd⟩ := hρ c
    exact ⟨c, congrArg Prod.fst (T'.injOn_coupon (x₁ := (φ c, ρ 0)) (x₂ := (c', q))
      (hb.mapsTo h0) hq ((hd 0 h0).symm.trans hc.symm))⟩
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hl, hρ⟩

variable {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace H' B'] [IsManifold J ∞ B']

omit [FiniteDimensional ℝ E] in
/-- A smooth injective immersion whose restrictions to two halves carry the graphs there carries
the graphs that are the unions of the halves, which meet only at ends of arcs. -/
theorem IsCarriedBy.of_halves [T2Space M] [T2Space N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hfi : Injective f) (hfd : ∀ x, Injective (mfderiv I J f x))
    {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}
    {G : EmbeddedRibbonGraph κ Coupon I A} {G' : EmbeddedRibbonGraph κ Coupon J A'}
    {K : EmbeddedRibbonGraph κ Coupon I B} {K' : EmbeddedRibbonGraph κ Coupon J B'}
    {j : A → M} (hj : ContMDiff I I ∞ j) (hji : Injective j)
    (hjd : ∀ a, Injective (differential I I j a))
    {j' : A' → N} (hj' : ContMDiff J J ∞ j') (hjd' : ∀ a, Injective (differential J J j' a))
    {k : B → M} (hk : ContMDiff I I ∞ k) (hki : Injective k)
    (hkd : ∀ b, Injective (differential I I k b))
    {k' : B' → N} (hk' : ContMDiff J J ∞ k') (hkd' : ∀ b, Injective (differential J J k' b))
    {g : A → A'} (hg : ContMDiff I J ∞ g) (hgj : ∀ a, f (j a) = j' (g a))
    {g' : B → B'} (hg' : ContMDiff I J ∞ g') (hgk : ∀ b, f (k b) = k' (g' b))
    (hT : T.strandsAlong I id univ = G.strandsAlong I j univ ∪ K.strandsAlong I k univ)
    (hT' : T'.strandsAlong J id univ = G'.strandsAlong J j' univ ∪ K'.strandsAlong J k' univ)
    (hTc : T.couponsAlong id = G.couponsAlong j ∪ K.couponsAlong k)
    (hTc' : T'.couponsAlong id = G'.couponsAlong j' ∪ K'.couponsAlong k')
    (hseam : ∀ a s b r, s ∈ G.domain a → r ∈ K.domain b → j (G.curve a s) = k (K.curve b r) →
      (∃ i, a = Sum.inr i ∧ (s = 0 ∨ s = 1)) ∧ ∃ i, b = Sum.inr i ∧ (r = 0 ∨ r = 1))
    (hcG : IsCarriedBy g G G') (hcK : IsCarriedBy g' K K') : IsCarriedBy f T T' := by
  classical
  set S₁ : Set M := {x | ∃ a s, s ∈ G.domain a ∧ j (G.curve a s) = x}
  set S₂ : Set M := {x | ∃ a s, s ∈ K.domain a ∧ k (K.curve a s) = x}
  obtain ⟨Ω₁, hΩ₁, hlin₁⟩ := hcG.exists_pushed_deformation hj hji hjd hj' hjd' hf hg hgj
    (hT ▸ subset_union_left) (hT' ▸ subset_union_left)
  obtain ⟨Ω₂, hΩ₂, hlin₂⟩ := hcK.exists_pushed_deformation hk hki hkd hk' hkd' hf hg' hgk
    (hT ▸ subset_union_right) (hT' ▸ subset_union_right)
  have hcov : ∀ e t, t ∈ T.domain e → T.curve e t ∈ S₁ ∨ T.curve e t ∈ S₂ := fun e t ht ↦ by
    rcases hT.subset ⟨e, t, ht, mem_univ _, rfl⟩ with ⟨a, s, hs, -, hq⟩ | ⟨a, s, hs, -, hq⟩
    exacts [Or.inl ⟨a, s, hs, (congrArg (fun q ↦ q.2.1.proj) hq).symm⟩,
      Or.inr ⟨a, s, hs, (congrArg (fun q ↦ q.2.1.proj) hq).symm⟩]
  let Ω : ℝ → M → TangentBundle J N := fun u x ↦ if x ∈ S₁ then Ω₁ u x else Ω₂ u x
  have hΩ1 : ∀ x ∈ S₁, ∀ u, Ω u x = Ω₁ u x := fun x hx u ↦ if_pos hx
  have hΩ2 : ∀ x ∉ S₁, ∀ u, Ω u x = Ω₂ u x := fun x hx u ↦ if_neg hx
  have hprops : ∀ e t, t ∈ T.domain e →
      (∃ e' t', t' ∈ T'.domain e' ∧ T'.curve e' t' = f (T.curve e t) ∧
        T'.strandColour e' = T.strandColour e ∧ ∃ r : ℝ, 0 < r ∧
          (differential I J f (T.curve e t) (T.velocity e t) : E') = r • T'.velocity e' t') ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (Ω u (T.curve e t)).proj = f (T.curve e t) ∧ LinearIndependent ℝ
        ![(differential I J f (T.curve e t) (T.velocity e t) : E'),
          ((Ω u (T.curve e t)).2 : E')]) ∧
      ((Ω 0 (T.curve e t)).2 : E') = differential I J f (T.curve e t) (T.band e t).2 ∧
      (∀ e' t', t' ∈ T'.domain e' → T'.curve e' t' = f (T.curve e t) →
        ((Ω 1 (T.curve e t)).2 : E') = (T'.band e' t').2) ∧
      ∀ i, e = Sum.inr i → (t = 0 ∨ t = 1) → ∀ u ∈ Icc (0 : ℝ) 1,
        ∃ c : ℝ, 0 < c ∧ ((Ω u (T.curve e t)).2 : E') = c • ((Ω 0 (T.curve e t)).2 : E') := by
    intro e t ht
    by_cases hx : T.curve e t ∈ S₁
    · obtain ⟨P₁, P₂, P₃, P₄, -, P₅⟩ := hΩ₁ e t ht hx
      have h := fun u ↦ (hΩ1 _ hx u).symm
      exact ⟨P₁, fun u hu ↦ h u ▸ P₂ u hu, h 0 ▸ P₃, h 1 ▸ P₄,
        fun i hi hb u hu ↦ h u ▸ h 0 ▸ P₅ i hi hb u hu⟩
    · obtain ⟨P₁, P₂, P₃, P₄, -, P₅⟩ := hΩ₂ e t ht ((hcov e t ht).resolve_left hx)
      have h := fun u ↦ (hΩ2 _ hx u).symm
      exact ⟨P₁, fun u hu ↦ h u ▸ P₂ u hu, h 0 ▸ P₃, h 1 ▸ P₄,
        fun i hi hb u hu ↦ h u ▸ h 0 ▸ P₅ i hi hb u hu⟩
  have hsm : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (fun p : ℝ × ℝ ↦ Ω p.1 (T.curve e p.2))
      (Icc 0 1 ×ˢ T.domain e) := by
    rintro e ⟨u, t⟩ ⟨hu, ht⟩
    set x₀ := T.curve e t
    have hcont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ T.curve e p.2) (Icc 0 1 ×ˢ T.domain e)
        (u, t) :=
      ContinuousWithinAt.comp (g := T.curve e) (f := Prod.snd) (t := T.domain e)
        ((T.contMDiffOn_curve e).continuousOn t ht) continuousWithinAt_snd fun p hp ↦ hp.2
    have key : ∀ (S : Set M) (Ω' : ℝ → M → TangentBundle J N) (W : Set M), W ∈ 𝓝 x₀ →
        (∀ x ∈ W, (∃ e t, t ∈ T.domain e ∧ T.curve e t = x) →
          x ∈ S ∧ ∀ v, Ω v x = Ω' v x) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (fun p : ℝ × ℝ ↦ Ω' p.1 (T.curve e p.2))
          (Icc 0 1 ×ˢ (T.domain e ∩ T.curve e ⁻¹' S)) (u, t) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (fun p : ℝ × ℝ ↦ Ω p.1 (T.curve e p.2))
          (Icc 0 1 ×ˢ T.domain e) (u, t) := fun S Ω' W hW hSW hs ↦ by
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin
        (s := (Icc 0 1 ×ˢ T.domain e) ∩ (fun p : ℝ × ℝ ↦ T.curve e p.2) ⁻¹' W) ?_
        (inter_mem self_mem_nhdsWithin (hcont.preimage_mem_nhdsWithin hW))
      exact (hs.mono fun p hp ↦ ⟨hp.1.1, hp.1.2, (hSW _ hp.2 ⟨e, p.2, hp.1.2, rfl⟩).1⟩).congr
        (fun p hp ↦ (hSW _ hp.2 ⟨e, p.2, hp.1.2, rfl⟩).2 p.1)
        ((hSW _ (mem_of_mem_nhds hW) ⟨e, t, ht, rfl⟩).2 u)
    have hcl₁ : IsClosed S₁ := G.isClosed_cores hj.continuous
    have hcl₂ : IsClosed S₂ := K.isClosed_cores hk.continuous
    by_cases h₁ : x₀ ∈ S₁
    swap
    · have h₂ := (hcov e t ht).resolve_left h₁
      refine key S₂ Ω₂ S₁ᶜ (hcl₁.isOpen_compl.mem_nhds h₁)
        (fun x hx ⟨e₁, t₁, ht₁, h'⟩ ↦ ⟨?_, fun v ↦ hΩ2 x hx v⟩) ((hΩ₂ e t ht h₂).2.2.2.2.1 u hu)
      exact h' ▸ (hcov e₁ t₁ ht₁).resolve_left (h'.symm ▸ hx)
    by_cases h₂ : x₀ ∈ S₂
    swap
    · have hS : ∀ x ∈ S₂ᶜ, (∃ e t, t ∈ T.domain e ∧ T.curve e t = x) → x ∈ S₁ :=
        fun x hx ⟨e₁, t₁, ht₁, h'⟩ ↦ h' ▸ (hcov e₁ t₁ ht₁).resolve_right (h'.symm ▸ hx)
      exact key S₁ Ω₁ S₂ᶜ (hcl₂.isOpen_compl.mem_nhds h₂)
        (fun x hx hx' ↦ ⟨hS x hx hx', fun v ↦ hΩ1 x (hS x hx hx') v⟩)
        ((hΩ₁ e t ht h₁).2.2.2.2.1 u hu)
    obtain ⟨a, s, hs, hax⟩ := h₁
    obtain ⟨b, r, hr, hbx⟩ := h₂
    obtain ⟨⟨i, rfl, hs01⟩, i', rfl, hr01⟩ := hseam a s b r hs hr (hax.trans hbx.symm)
    have hev : ∀ᶠ x in 𝓝 x₀, (x ∈ S₁ ∨ x ∈ S₂) →
        ∀ v ∈ Icc (0 : ℝ) 1, Ω v x = lineBetween (Ω 0 x) (Ω 1 x) v := by
      filter_upwards [hax ▸ hlin₁ i s hs01, hbx ▸ hlin₂ i' r hr01] with x hl₁ hl₂ hx v hv
      by_cases hx₁ : x ∈ S₁
      · simp only [hΩ1 x hx₁]
        exact hl₁ hx₁ v hv
      · simp only [hΩ2 x hx₁]
        exact hl₂ (hx.resolve_left hx₁) v hv
    obtain ⟨e', t', ht', hc', -⟩ := (hprops e t ht).1
    obtain ⟨L, U, hU, hxU, hL, -, honly⟩ := T'.exists_localParameter e' ht'
    rw [hc'] at hxU
    set W := {x | (x ∈ S₁ ∨ x ∈ S₂) →
      ∀ v ∈ Icc (0 : ℝ) 1, Ω v x = lineBetween (Ω 0 x) (Ω 1 x) v} ∩ f ⁻¹' U
    set D := (Icc 0 1 ×ˢ T.domain e) ∩ (fun p : ℝ × ℝ ↦ T.curve e p.2) ⁻¹' W
    refine ContMDiffWithinAt.mono_of_mem_nhdsWithin (s := D) ?_
      (inter_mem self_mem_nhdsWithin (hcont.preimage_mem_nhdsWithin
        (inter_mem hev (hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)))))
    have h0 : ∀ p ∈ D, Ω 0 (T.curve e p.2) = tangentMap I J f (T.band e p.2) := fun p hp ↦
      Bundle.TotalSpace.ext ((hprops e p.2 hp.1.2).2.1 0 (left_mem_Icc.2 zero_le_one)).1
        (heq_of_eq (hprops e p.2 hp.1.2).2.2.1)
    have h1 : ∀ p ∈ D, L (f (T.curve e p.2)) ∈ T'.domain e' ∧
        Ω 1 (T.curve e p.2) = T'.band e' (L (f (T.curve e p.2))) := fun p hp ↦ by
      obtain ⟨e₁, t₁, ht₁, hc₁, -⟩ := (hprops e p.2 hp.1.2).1
      have hm := honly e₁ t₁ ht₁ (show T'.curve e₁ t₁ ∈ U from hc₁ ▸ hp.2.2)
      rw [hc₁] at hm
      obtain ⟨rfl, hdom, hb⟩ := hm
      refine ⟨hdom, hb ▸ Bundle.TotalSpace.ext ?_ (heq_of_eq
        ((hprops e p.2 hp.1.2).2.2.2.1 e₁ t₁ ht₁ hc₁))⟩
      exact ((hprops e p.2 hp.1.2).2.1 1 (right_mem_Icc.2 zero_le_one)).1.trans hc₁.symm
    have hmem : ((u, t) : ℝ × ℝ) ∈ D :=
      ⟨⟨hu, ht⟩, hev.self_of_nhds, show f x₀ ∈ U from hxU⟩
    have hcurve : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun p : ℝ × ℝ ↦ L (f (T.curve e p.2))) D (u, t) :=
      ((hL.contMDiffAt (hU.mem_nhds hxU)).comp_contMDiffWithinAt (u, t)
        ((hf _).comp_contMDiffWithinAt (u, t) (ContMDiffWithinAt.comp (g := T.curve e)
          (f := Prod.snd) (t := T.domain e) (u, t) (T.contMDiffOn_curve e t ht)
          ((contDiff_snd.contMDiff) _).contMDiffWithinAt fun p hp ↦ hp.1.2)))
    refine (contMDiffWithinAt_lineBetween
      (((hf.contMDiff_tangentMap le_rfl) _).comp_contMDiffWithinAt
        (u, t) ((T.contMDiffOn_band e t ht).comp (u, t)
          ((contDiff_snd.contMDiff) _).contMDiffWithinAt fun p hp ↦ hp.1.2))
      ((T'.contMDiffOn_band e' _ (h1 _ hmem).1).comp (u, t) hcurve fun p hp ↦ (h1 p hp).1)
      ((contDiff_fst.contMDiff) _).contMDiffWithinAt hmem fun p hp ↦ ?_).congr (fun p hp ↦ ?_) ?_
    · have := ((hprops e p.2 hp.1.2).2.1 1 (right_mem_Icc.2 zero_le_one)).1
      rw [(h1 p hp).2] at this
      exact this
    · rw [hp.2.1 (hcov e p.2 hp.1.2) p.1 hp.1.1, h0 p hp, (h1 p hp).2]
      rfl
    · rw [hmem.2.1 (hcov e t ht) u hu, h0 _ hmem, (h1 _ hmem).2]
      rfl
  have hcp := fun c ↦ (hTc.subset ⟨c, rfl⟩).elim
    (hcG.exists_coupon hgj (hTc' ▸ subset_union_left))
    (hcK.exists_coupon hgk (hTc' ▸ subset_union_right))
  have hcp' := fun c' ↦ (hTc'.subset ⟨c', rfl⟩).elim
    (hcG.exists_coupon_preimage hgj (hTc ▸ subset_union_left))
    (hcK.exists_coupon_preimage hgk (hTc ▸ subset_union_right))
  obtain ⟨eC, hCl, hC⟩ := exists_couponEquiv hfi hcp hcp'
  refine .of_cores hf hfi hfd (fun e t ht ↦ (hprops e t ht).1) (fun e' t' ht' ↦ ?_) eC hCl hC
    (fun e p ↦ Ω p.1 (T.curve e p.2)) hsm (fun e u hu t ht ↦ (hprops e t ht).2.1 u hu)
    (fun e t ht ↦ (hprops e t ht).2.2.1) (fun e t ht ↦ (hprops e t ht).2.2.2.1)
    (fun i u hu b hb ↦ (hprops _ b ?_).2.2.2.2 i rfl hb u hu) fun i u t ↦ ?_
  · have hp := hT'.subset ⟨e', t', ht', mem_univ _, rfl⟩
    rcases hp with ⟨a, s, hs, -, hq⟩ | ⟨a, s, hs, -, hq⟩
    · obtain ⟨a₁, s₁, hs₁, h₁⟩ := hcG.exists_preimage a hs
      obtain ⟨e, t, ht, hc, -⟩ := exists_of_strandsAlong_subset
        (T := T) (j := j) (hT ▸ subset_union_left) hs₁
      exact ⟨e, t, ht, by rw [hc, hgj, h₁]; exact (congrArg (fun q ↦ q.2.1.proj) hq).symm⟩
    · obtain ⟨a₁, s₁, hs₁, h₁⟩ := hcK.exists_preimage a hs
      obtain ⟨e, t, ht, hc, -⟩ := exists_of_strandsAlong_subset
        (T := T) (j := k) (hT ▸ subset_union_right) hs₁
      exact ⟨e, t, ht, by rw [hc, hgk, h₁]; exact (congrArg (fun q ↦ q.2.1.proj) hq).symm⟩
  · rcases hb with rfl | rfl
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one]
  · show Ω u (T.curve (Sum.inl i) (t + 1)) = Ω u (T.curve (Sum.inl i) t)
    rw [show T.curve (Sum.inl i) (t + 1) = T.curve (Sum.inl i) t from
      congrArg Bundle.TotalSpace.proj (T.isFramedLinkBand.periodic i t)]

end Canon.EmbeddedRibbonGraph

end
