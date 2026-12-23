/-
The isotopy step: bands framed over a marked diagram follow an isotopy of the diagram.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.ReparamBands
import Canon.Lemmas.Skein.SignedHeight.Shadow
import Canon.Lemmas.Skein.SignedHeight.Exists
import Canon.Lemmas.Diagram.MarkedRealization.Exists
import Canon.Lemmas.Diagram.MarkedRealization.BandType
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Diagram.MarkedMoves
import Canon.Diagram.MarkedSymmetry

/-!
# The isotopy step

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over a
surface `F`.  An isotopy of the surface which carries a marked diagram `D` onto a marked diagram
`D'` is covered by an ambient isotopy of `M` which carries any family of bands framed over `D`
to a family of bands framed over `D'`.

The diffeomorphisms `ψ t` of the surface are lifted to `M` over a neighbourhood of the track of
the shadow of the bands, by the flat lifts of `Canon/Lemmas/Skein/SignedHeight/FlatLift.lean`:
the lift of `ψ t` keeps the height of a point over the surface, up to the sign of the
differential of `ψ t`.  The lifts are defined near the bands only, so the ambient isotopy is
the one which the isotopy extension theorem gives for the moving family of the lifted bands,
which are first made thin and run through by the changes of parameter of the isotopy.  The
diagram at the end is a marked shadow of the lifted cores, so the cores are those of a family
of bands which realises it, and the types of the bands are read off their shadows.

* `Diagram.MarkedDiagram.IsRealizationBand.sameType_of_transport`: the types of the bands over
  a diagram and over its image under a diffeomorphism of the surface are the same.
* `Diagram.MarkedDiagram.exists_framedOver_of_transport`: the bands follow a smooth family of
  diffeomorphisms of the surface.
* `Diagram.MarkedDiagram.exists_framedOver_of_isotopicVia`: the isotopy step.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  [IsManifold J ∞ F] {n n' : ℕ} {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **The types of the bands follow an isotopy of the diagram.**  Let the families of bands `b`
and `b₂` realise the marked diagrams `D` and `D₂`, where the curves of `D₂` are the images under
a diffeomorphism `Φ` of the surface of the curves of `D` run through by changes of parameter of
the circles.  Then the `i`-th bands of `b` and `b₂` are both annuli or both Möbius bands. -/
theorem IsRealizationBand.sameType_of_transport {D D₂ : MarkedDiagram J F n}
    {b b₂ : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b)
    (hb₂ : IsRealizationBand D₂ o p b₂) (hp : ContMDiff I J ∞ p)
    (hE' : Module.finrank ℝ E' = 2) (Φ : F ≃ₘ⟮J, J⟯ F) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) (hD₂ : ∀ i t, D₂ i t = Φ (D i (φ i t))) :
    SameType b b₂ := by
  intro i
  set P : ℝ × ℝ → F := fun x => Φ (p (b i (φ i x.1, x.2))) with hP
  set P' : ℝ × ℝ → F := fun x => p (b₂ i x) with hP'
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun x => p (b i x) := hp.comp (hb.1.1 i)
  have hfφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => p (b i (φ i q.1, q.2)) :=
    hf.comp (contMDiff_iff_contDiff.2 (((hφ i).1.comp contDiff_fst).prodMk contDiff_snd))
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P := Φ.contMDiff.comp hfφ
  have hsm' : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P' := hp.comp (hb₂.1.1 i)
  have himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)) := by
    intro s
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J
        (fun q : ℝ × ℝ => (fun x => p (b i x)) (φ i q.1, q.2)) (s, 0)) :=
      Skein.injective_mfderiv_comp_reparam ((hφ i).1.differentiable (by simp) s)
        ((hφ i).2.2 s).ne' (hb.2.2.1 i _ 0 (by simp))
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0) =
        (mfderiv J J Φ (p (b i (φ i s, 0)))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => p (b i (φ i q.1, q.2))) (s, 0)) :=
      mfderiv_comp (s, 0) (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hfφ (s, 0)).mdifferentiableAt (by simp))
    rw [hcomp]
    have hinj : Function.Injective (mfderiv J J Φ (p (b i (φ i s, 0)))) := by
      rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
    exact hinj.comp h1
  have himm' : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0)) := fun s =>
    hb₂.2.2.1 i s 0 (by simp)
  have hcov : ∀ s, (∀ᶠ s' in 𝓝 s, P' (s', 0) = P (s', 0)) ∨
      (P (s, 0) ∈ (∅ : Set F) ∧ P' (s, 0) ∈ (∅ : Set F)) := fun s =>
    Or.inl (Filter.Eventually.of_forall fun s' => by
      show p (b₂ i (s', 0)) = Φ (p (b i (φ i s', 0)))
      rw [hb₂.2.1, hb.2.1, hD₂])
  have key : ∀ ε ε' : ℝ, ε = 1 ∨ ε = -1 → ε' = 1 ∨ ε' = -1 →
      (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, ε * u)) →
      (∀ s u, b₂ i (s + 2 * Real.pi, u) = b₂ i (s, ε' * u)) → ε = ε' := fun ε ε' hε hε' h h' =>
    MarkedRealization.eq_of_shift_of_eventuallyEq_or_mem hE' hsm hsm' hε hε'
      (fun s u => by
        show Φ (p (b i (φ i (s + 2 * Real.pi), u))) = Φ (p (b i (φ i s, ε * u)))
        rw [(hφ i).2.1, h])
      (fun s u => congrArg p (h' s u)) himm himm' isOpen_empty
      (φ := fun _ => 0) (fun _ hy => hy.elim) (fun _ hy => hy.elim) hcov
  rcases hb.1.2.1 i with h | h <;> rcases hb₂.1.2.1 i with h' | h'
  · exact ⟨fun _ => h', fun _ => h⟩
  · have h1 := key 1 (-1) (Or.inl rfl) (Or.inr rfl) (fun s u => by rw [one_mul]; exact h s u)
      (fun s u => by rw [neg_one_mul]; exact h' s u)
    norm_num at h1
  · have h1 := key (-1) 1 (Or.inr rfl) (Or.inl rfl) (fun s u => by rw [neg_one_mul]; exact h s u)
      (fun s u => by rw [one_mul]; exact h' s u)
    norm_num at h1
  · exact ⟨fun hper => absurd hper (hb.1.not_periodic_of_antiperiodic h),
      fun hper => absurd hper (hb₂.1.not_periodic_of_antiperiodic h')⟩

/-- **Moving the bands along an isotopy of the diagram.**  Let `M` be an oriented three-manifold
which is a smooth `I`-bundle with zero section over a Hausdorff surface `F`, and let the family
of bands `g` be framed over the marked diagram `D`.  Let `D₂` be the image of `D` at the end of
a smooth family `ψ t` of diffeomorphisms of the surface starting at the identity, its curves run
through by changes of parameter `φ i` of the circles, with the marks carried along.  Then a
compactly supported diffeotopy of `M` carries `g` to a family of bands framed over `D₂`. -/
theorem exists_framedOver_of_transport [T2Space F] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M)
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D D₂ : MarkedDiagram J F n}
    {ψ : ℝ → F ≃ₘ⟮J, J⟯ F} (hψ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × F => ψ q.1 q.2)
    (hψ0 : ψ 0 = Diffeomorph.refl J F ∞) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) (hD₂ : ∀ i t, D₂ i t = ψ 1 (D i (φ i t)))
    (hA : ∀ i t, D₂.IsAhead i t ↔ D.IsAhead i (φ i t)) {g : Fin n → ℝ × ℝ → M}
    (hg : FramedOver D o p g) : ∃ g', FramedOver D₂ o p g' ∧ BandCarries I g g' := by
  obtain ⟨hgb, b, hb, hcore, hty⟩ := hg
  have hp : ContMDiff I J ∞ p := hps.contMDiff_proj
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- a squared height over the track of the shadow of the bands
  set K₀ : Set F := p '' Skein.bandSet g with hK₀
  have hK₀c : IsCompact K₀ := by
    refine IsCompact.image ?_ hp.continuous
    rw [Skein.bandSet_eq_iUnion]
    exact isCompact_iUnion fun i => hgb.isCompact_band i
  set K : Set F := (fun q : ℝ × F => ψ q.1 q.2) '' (Icc (-1 : ℝ) 2 ×ˢ K₀) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod hK₀c).image hψ.continuous
  have hSint : ∀ x ∈ Skein.bandSet g, I.IsInteriorPoint x := by
    rintro _ ⟨i, s, u, hu, rfl⟩
    exact hgb.2.2.2.2 i s u (abs_le.1 hu)
  have hKint : ∀ y ∈ K, J.IsInteriorPoint y := by
    rintro _ ⟨⟨t, y⟩, ⟨-, x, hx, rfl⟩, rfl⟩
    exact (((ψ t).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (hps.isInteriorPoint_proj (hSint x hx))
  obtain ⟨W, Q, hKW, hQ, -⟩ := Skein.SignedHeight.exists_isSqHeight hE hE' o hps hKc hKint
  have hSW : ∀ x ∈ Skein.bandSet g, ∀ t ∈ Icc (-1 : ℝ) 2, ψ t (p x) ∈ W := fun x hx t ht =>
    hKW ⟨(t, p x), ⟨ht, x, hx, rfl⟩, rfl⟩
  have hSW0 : ∀ x ∈ Skein.bandSet g, p x ∈ W := fun x hx => by
    have h1 := hSW x hx 0 (by norm_num)
    rwa [hψ0] at h1
  -- the times are clamped into a compact interval, the widths into the bands
  obtain ⟨κ₁, hκ₁, hκ₁1, hκ₁b⟩ := Skein.exists_contDiff_stripClamp (η := 1) one_pos
  set τ : ℝ → ℝ := fun t => (1 + κ₁ (2 * t - 1)) / 2 with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    (contDiff_const.add (hκ₁.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const
      2
  have hτ01 : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by
    show (1 + κ₁ (2 * t - 1)) / 2 = t
    rw [hκ₁1 _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    ring
  have hτI : ∀ t, τ t ∈ Icc (-1 : ℝ) 2 := fun t => by
    have h1 := abs_lt.1 (hκ₁b (2 * t - 1))
    constructor
    · show -1 ≤ (1 + κ₁ (2 * t - 1)) / 2
      linarith [h1.1]
    · show (1 + κ₁ (2 * t - 1)) / 2 ≤ 2
      linarith [h1.2]
  obtain ⟨κ, hκ, hκ1, hκb, hκodd⟩ := Skein.exists_contDiff_oddClamp (η := 1) one_pos
  have hκ0 : κ 0 = 0 := hκ1 0 (by simp)
  have hmem : ∀ i s u, g i (s, 1 / 2 * κ u) ∈ Skein.bandSet g := fun i s u => by
    refine ⟨i, s, 1 / 2 * κ u, ?_, rfl⟩
    have h1 := abs_lt.1 (hκb u)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  -- the flat lifts of the diffeomorphisms of the surface
  have hψτ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × F => ψ (τ q.1) q.2 :=
    hψ.comp ((hτs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  set Θ : ℝ → M → M := fun t => Skein.SignedHeight.flatLift J o p Q (ψ (τ t)) with hΘ
  have hΘsm : ∀ t, ∀ x ∈ Skein.bandSet g,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Θ q.1 q.2) (t, x) := fun t x hx =>
    hQ.contMDiffAt_flatLift (fun t => ψ (τ t)) hψτ (hSint x hx) (hSW0 x hx)
      (hSW x hx _ (hτI t))
  have hΘsm' : ∀ t, ∀ x ∈ Skein.bandSet g, ContMDiffAt I I ∞ (Θ t) x := fun t x hx =>
    hQ.contMDiffAt_flatLift_diffeomorph (ψ (τ t)) (hSint x hx) (hSW0 x hx) (hSW x hx _ (hτI t))
  have hΘinj : ∀ t, InjOn (Θ t) (Skein.bandSet g) := fun t x hx y hy hxy => by
    rw [← hQ.flatLift_symm_flatLift (ψ (τ t)) (hSint x hx) (hSW0 x hx) (hSW x hx _ (hτI t)),
      ← hQ.flatLift_symm_flatLift (ψ (τ t)) (hSint y hy) (hSW0 y hy) (hSW y hy _ (hτI t))]
    exact congrArg _ hxy
  have hΘimm : ∀ t, ∀ x ∈ Skein.bandSet g, Function.Injective (mfderiv I I (Θ t) x) :=
    fun t x hx => Skein.injective_mfderiv_of_preservesAt
      (hQ.preservesAt_flatLift (ψ (τ t)) (hSint x hx) (hSW0 x hx) (hSW x hx _ (hτI t)))
  have hΘint : ∀ t, ∀ x ∈ Skein.bandSet g, I.IsInteriorPoint (Θ t x) := fun t x hx =>
    hQ.isInteriorPoint_flatLift (ψ (τ t)).contMDiff.contMDiffAt (hSint x hx) (hSW0 x hx)
      (hSW x hx _ (hτI t))
  have hΘ0 : ∀ x ∈ Skein.bandSet g, Θ 0 x = x := fun x hx => by
    show Skein.SignedHeight.flatLift J o p Q (ψ (τ 0)) x = x
    rw [hτ01 0 (by simp), hψ0]
    exact hQ.flatLift_id (hSint x hx) (hSW0 x hx)
  have hΘ1 : Θ 1 = Skein.SignedHeight.flatLift J o p Q (ψ 1) := by
    show Skein.SignedHeight.flatLift J o p Q (ψ (τ 1)) = _
    rw [hτ01 1 (by simp)]
  -- the moving family of bands
  have hrep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, IsCircleReparam fun s => s + t * (φ i s - s) := by
    intro t ht i
    refine ⟨contDiff_id.add (contDiff_const.mul ((hφ i).1.sub contDiff_id)), fun s => ?_,
      fun s => ?_⟩
    · show s + 2 * Real.pi + t * (φ i (s + 2 * Real.pi) - (s + 2 * Real.pi)) =
        s + t * (φ i s - s) + 2 * Real.pi
      rw [(hφ i).2.1]
      ring
    · have hd : HasDerivAt (fun s => s + t * (φ i s - s)) (1 + t * (deriv (φ i) s - 1)) s :=
        (hasDerivAt_id s).add
          ((((hφ i).1.differentiable (by simp) s).hasDerivAt.sub (hasDerivAt_id s)).const_mul t)
      rw [hd.deriv]
      have hpos := (hφ i).2.2 s
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · linarith
      · have := mul_nonneg ht.1 hpos.le
        nlinarith
  set G : ℝ → Fin n → ℝ × ℝ → M := fun t i q =>
    Θ t (g i (q.1 + t * (φ i q.1 - q.1), 1 / 2 * κ q.2)) with hG
  have hGsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G x.1 i x.2 := by
    intro i x
    have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
        (x.2.1 + x.1 * (φ i x.2.1 - x.2.1), 1 / 2 * κ x.2.2) :=
      (contDiff_snd.fst.add (contDiff_fst.mul (((hφ i).1.comp contDiff_snd.fst).sub
        contDiff_snd.fst))).prodMk (contDiff_const.mul (hκ.comp contDiff_snd.snd))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞ fun x : ℝ × ℝ × ℝ =>
        (x.1, g i (x.2.1 + x.1 * (φ i x.2.1 - x.2.1), 1 / 2 * κ x.2.2)) :=
      contDiff_fst.contMDiff.prodMk ((hgb.1 i).comp h1.contMDiff)
    exact (hΘsm x.1 _ (hmem i _ x.2.2)).comp x (h2 x)
  have hGband : ∀ t ∈ Icc (0 : ℝ) 1, Skein.IsTwistedBandFamily I (G t) := fun t ht =>
    ((hgb.thinBand (w := 1 / 2) (by norm_num) (by norm_num)).comp_reparam (hrep t ht) hκ hκ1
      hκodd).map_of_injOn (fun i q => hmem i _ q.2) (hΘsm' t) (hΘinj t) (hΘimm t) (hΘint t)
  have hcarry := Skein.isotopyCarries_family hE hGsm hGband
  -- the bands at the end
  set g' : Fin n → ℝ × ℝ → M := fun i q =>
    Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i q.1, 1 / 2 * κ q.2)) with hg'
  have hG1 : G 1 = g' := by
    funext i q
    show Θ 1 (g i (q.1 + 1 * (φ i q.1 - q.1), 1 / 2 * κ q.2)) = _
    rw [hΘ1, one_mul, add_sub_cancel]
  have hg'band : Skein.IsTwistedBandFamily I g' := hG1 ▸ hGband 1 (by simp)
  have hBC : BandCarries I g g' := by
    have hset : strips n = {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1} := by
      ext x
      exact abs_le.symm
    show Skein.IsotopyCarries I (strips n) (fun x => g x.1 x.2) (fun x => g' x.1 x.2)
    rw [hset]
    refine (Skein.isotopyCarries_thinBand hE hgb (w := 1 / 2) (by norm_num) (by norm_num)).trans
      ((hcarry.congr_left fun x hx => ?_).congr_right fun x _ => ?_)
    · show Θ 0 (g x.1 (x.2.1 + 0 * (φ x.1 x.2.1 - x.2.1), 1 / 2 * κ x.2.2)) =
        g x.1 (x.2.1, 1 / 2 * x.2.2)
      rw [hΘ0 _ (hmem _ _ _), zero_mul, add_zero, hκ1 _ hx]
    · rw [hG1]
  -- the cores at the end and their marked shadow
  have hcoreS : ∀ i u, g i (u, 0) ∈ Skein.bandSet g := fun i u => ⟨i, u, 0, by simp, rfl⟩
  have hcinj : ∀ i j u t, g i (φ i u, 0) = g j (φ j t, 0) → SameParam i j u t := by
    intro i j u t h
    obtain ⟨rfl, k, hk, -⟩ := hgb.eq_and_exists_int_of_apply_eq (by simp) (by simp) h
    exact (sameParam_reparam_iff hφ).1 ⟨rfl, -k, by rw [hk]; push_cast; ring⟩
  obtain ⟨D₀, hD₀, hA₀⟩ := D.exists_transport (Diffeomorph.refl J F ∞) hφ
  have hD₀' : ∀ i t, D₀ i t = D i (φ i t) := hD₀
  have hsh₀ : D₀.IsMarkedShadow o p fun i t => g i (φ i t, 0) := by
    have h1 := hb.isMarkedShadow.comp_reparam hps.isSectioned hφ hD₀' hA₀
    have h2 : (fun i t => b i (φ i t, 0)) = fun i t => g i (φ i t, 0) := by
      funext i t
      rw [hcore]
    rwa [h2] at h1
  have hD₀W : ∀ i u, D₀ i u ∈ W := fun i u => by
    rw [hD₀', ← hb.2.1, ← hcore]
    exact hSW0 _ (hcoreS i _)
  have hD₀W₂ : ∀ i u, ψ 1 (D₀ i u) ∈ W := fun i u => by
    rw [hD₀', ← hb.2.1, ← hcore]
    exact hSW _ (hcoreS i _) 1 (by norm_num)
  have hsh : D₂.IsMarkedShadow o p fun i u =>
      Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i u, 0)) :=
    hQ.isMarkedShadow_flatLift (ψ 1) hsh₀
      (fun i => (hgb.1 i).comp (contMDiff_iff_contDiff.2 ((hφ i).1.prodMk contDiff_const)))
      (fun i u => hSint _ (hcoreS i _)) hcinj hD₀W hD₀W₂
      (fun i u => by rw [hD₂, hD₀']) (fun i u => (hA i u).trans (hA₀ i u).symm)
  have hcper : ∀ i u, g i (u + 2 * Real.pi, 0) = g i (u, 0) := fun i u => by
    rcases hgb.2.1 i with h | h
    · exact h u 0
    · rw [h u 0, neg_zero]
  obtain ⟨b₂, hb₂, hb₂c⟩ := hsh.exists_isRealizationBand hE hE' hps
    (fun i u => (hΘ1 ▸ hΘsm' 1 _ (hcoreS i _)).comp u (((hgb.1 i).comp
      (contMDiff_iff_contDiff.2 ((hφ i).1.prodMk contDiff_const))) u))
    (fun i u => by
      show Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i (u + 2 * Real.pi), 0)) = _
      rw [(hφ i).2.1, hcper])
    (fun i u => hΘ1 ▸ hΘint 1 _ (hcoreS i _))
    (fun i j u t h => hcinj i j u t ((hΘ1 ▸ hΘinj 1) (hcoreS i _) (hcoreS j _) h))
  -- the types of the bands
  have hty₁ : SameType g g' := by
    refine sameType_of_imp hgb hg'band (fun i h s u => ?_) fun i h s u => ?_
    · show Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i (s + 2 * Real.pi), 1 / 2 * κ u)) =
        Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i s, 1 / 2 * κ u))
      rw [(hφ i).2.1, h]
    · show Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i (s + 2 * Real.pi), 1 / 2 * κ u)) =
        Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i s, 1 / 2 * κ (-u)))
      rw [(hφ i).2.1, h, hκodd, mul_neg]
  refine ⟨g', ⟨hg'band, b₂, hb₂, fun i u => ?_,
    (hty₁.symm.trans hty).trans (hb.sameType_of_transport hb₂ hp hE' (ψ 1) hφ hD₂)⟩, hBC⟩
  show Skein.SignedHeight.flatLift J o p Q (ψ 1) (g i (φ i u, 1 / 2 * κ 0)) = b₂ i (u, 0)
  rw [hb₂c, hκ0, mul_zero]

/-- **The isotopy step.**  Let `M` be an oriented three-manifold which is a smooth `I`-bundle
with zero section over a Hausdorff surface `F`.  If an isotopy of the surface carries the marked
diagram `D` onto the marked diagram `D'`, matching the components by `e`, then every family of
bands framed over `D` is carried by a compactly supported diffeotopy of `M` to a family of bands
framed over `D'` renumbered by `e`, with some of its components reversed. -/
theorem exists_framedOver_of_isotopicVia [T2Space F] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M)
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D')
    {g : Fin n → ℝ × ℝ → M} (hg : FramedOver D o p g) :
    ∃ (ε : Fin n → Bool) (g' : Fin n → ℝ × ℝ → M),
      FramedOver ((D'.reindex e).reorient ε) o p g' ∧ BandCarries I g g' := by
  obtain ⟨ε, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hA⟩ := h
  exact ⟨ε, exists_framedOver_of_transport hE hE' o hps hψ hψ0 hφ
    (fun i t => (congrFun hψ1 (i, t)).symm) hA hg⟩

end Diagram.MarkedDiagram
