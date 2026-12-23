/-
The joined propagator at the diagonal of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSides
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideExtension

/-!
# The germ of the joined propagator at the seam diagonal

Let the propagators of two pieces be near the seam image charges up to smooth forms.  Near the
pairs of equal seam points the joined propagator is on each side the charge less the image at the
absolute heights up to a form smooth across the seam; from the first piece to the second it is zero,
and so is that difference; in the other direction the image is minus the charge.

## Main results

* `QuantisationTheory.BVBFV.meanPullback_imageMap_imageMap`: the image of both points.
* `QuantisationTheory.BVBFV.exists_joinedGerm`: the germ.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (angularPullback)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W)
  (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)

include hW heW hr hrW in
/-- The mean of the image map with itself is minus the mean of the immersion with itself. -/
theorem meanPullback_imageMap_imageMap {W' : Set P.M} (hW' : W' ⊆ W)
    (hinv : ∀ y ∈ W', ∀ (u : EuclideanSpace ℝ (Fin N))
      (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)),
      A.angular (r y, u) (fun i => (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y (v i).1, (v i).2)) =
        A.angular (y, u) v ∧
      A.angular (y, normalReflection ν u) (fun i => ((v i).1, normalReflection ν (v i).2)) =
        -A.angular (y, u) v)
    {q : P.M × P.M} (h1 : q.1 ∈ W') (h2 : q.2 ∈ W') :
    meanPullback A (fun x => es x - t x • ν) (fun x => es x - t x • ν) q =
      -meanPullback A A.e A.e q := by
  have hrd : ∀ y ∈ W', MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r y := fun y hy =>
    (hr.contMDiffAt (hW.isOpen.mem_nhds (hW' hy))).mdifferentiableAt (by simp)
  have key : ∀ p : P.M × P.M, p.1 ∈ W' → p.2 ∈ W' →
      ∀ v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map r r) (angularPullback A A.e A.e) p v =
        1 * angularPullback A (fun x => es x - t x • ν) (fun x => es x - t x • ν) p v := by
    intro p hp1 hp2 v
    have hd := A.contMDiff_e.mdifferentiable (by simp)
    have hi := (contMDiff_imageMap hW).mdifferentiable (by simp)
    rw [one_mul]
    refine (pullback_prodMap_apply (hrd _ hp1) (hrd _ hp2) _ v).trans ?_
    rw [angularPullback_apply A (hd _) (hd _), angularPullback_apply A (hi _) (hi _),
      ← immersion_comp_reflection_eq_imageMap heW hrW (hW' hp1),
      ← immersion_comp_reflection_eq_imageMap heW hrW (hW' hp2)]
    simp only [mvfderiv_imageMap hW heW hr hrW (hW' hp1),
      mvfderiv_imageMap hW heW hr hrW (hW' hp2)]
    exact (hinv _ hp2 _ (fun i => ((v i).2,
      mvfderiv (𝓡∂ (n + 1)) A.e (r p.1)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r p.1 (v i).1) -
        mvfderiv (𝓡∂ (n + 1)) A.e (r p.2)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r p.2 (v i).2)))).1
  have e1 := pullback_prodMap_meanPullback A (hrd _ h1) (hrd _ h2) (key q h1 h2)
    (key q.swap h2 h1)
  have e2 := pullback_prodMap_meanPullback A (hrd _ h1) (hrd _ h2)
    (pullback_angularPullback_reflect_both hW heW hr hrW hW' hinv (hW' h1) h2)
    (pullback_angularPullback_reflect_both hW heW hr hrW hW' hinv (q := q.swap) (hW' h2) h1)
  rw [e1, one_smul, neg_one_smul] at e2
  exact e2

variable (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm n} {γ₁ : P₁.PairForm n} {γ₂ : P₂.PairForm n}

include hW heW hr hrW in
/-- **The germ of the joined propagator at the seam diagonal.** -/
theorem exists_joinedGerm (hs : ∀ x, A.s x = 0) (hgr : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    (hsW : range G.seam ⊆ W) (ht0 : ∀ x ∈ W, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x))
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hγ₁ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ₁)
    (hγ₂ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ₂)
    (hg₁ : ∀ s, ∀ᶠ q in 𝓝 (P₁.incl (G.seam₁ s), P₁.incl (G.seam₁ s)), gf₁.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl))
        (meanPullback A A.e A.e - Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ₁ q)
    (hg₂ : ∀ s, ∀ᶠ q in 𝓝 (P₂.incl (G.seam₂ s), P₂.incl (G.seam₂ s)), gf₂.propagator q =
      Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr))
        (meanPullback A A.e A.e - Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ₂ q)
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) :
    ∃ (O : Set (P.M × P.M)) (D₁ D₂ : P.PairForm n), IsOpen O ∧
      (∀ s, (G.seam s, G.seam s) ∈ O) ∧ O ⊆ W ×ˢ W ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D₁ ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D₂ ∧
      ∀ q ∈ O, q.1 ≠ q.2 →
        ((0 < t q.1 ∧ 0 < t q.2 → eta q = meanPullback A A.e A.e q -
            meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) q + D₁ q) ∧
          (t q.1 < 0 ∧ t q.2 < 0 → eta q = meanPullback A A.e A.e q -
            meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) q + D₂ q) ∧
          (0 < t q.1 ∧ t q.2 < 0 → eta q = 0 ∧ meanPullback A A.e A.e q =
            meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) q) ∧
          (t q.1 < 0 ∧ 0 < t q.2 → meanPullback A (fun y => es y + |t y| • ν)
            (fun y => es y - |t y| • ν) q = -meanPullback A A.e A.e q)) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set f₁ : P₁.M → P.M := G.fold ∘ Sum.inl
  set f₂ : P₂.M → P.M := G.fold ∘ Sum.inr
  have hfix : ∀ z ∈ range G.seam, r z = z := fun z hz =>
    (ht0 z (hsW hz)).2 ((ht0 z (hsW hz)).1.2 hz)
  obtain ⟨U₀, hU₀, hsU₀, -, -, hgerm⟩ := exists_reflectedGerm hW heW hr hrW hs hgr hsW hfix
  obtain ⟨U₁, hU₁, hsU₁, hU₁W, -, hinv⟩ :=
    exists_angular_invariant hW heW hr hrW hs hgr hsW hfix
  obtain ⟨-, ⟨-, hemb, -, -⟩, -, -, -, ⟨hπ, -, -, -⟩, ⟨-, -, hpre, -⟩, -⟩ := G.isCutAlong
  have hf₁ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f₁ := hπ.comp ContMDiff.inl
  have hf₂ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f₂ := hπ.comp ContMDiff.inr
  have hfib₁ : ∀ s x, f₁ x = f₁ (seamPointFst G s) → x = seamPointFst G s := fun s x hx => by
    have hx' : G.fold (Sum.inl x) = G.seam s := hx.trans (fold_seamPointFst G s)
    rcases hpre.subset (show Sum.inl x ∈ G.fold ⁻¹' range G.seam from ⟨s, hx'.symm⟩) with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain rfl : x = seamPointFst G u := (Sum.inl_injective hu).symm
      rw [hemb.injective ((fold_seamPointFst G u).symm.trans hx')]
    · exact absurd hu Sum.inr_ne_inl
  have hfib₂ : ∀ s x, f₂ x = f₂ (seamPointSnd G s) → x = seamPointSnd G s := fun s x hx => by
    have hx' : G.fold (Sum.inr x) = G.seam s := hx.trans (fold_seamPointSnd G s)
    rcases hpre.subset (show Sum.inr x ∈ G.fold ⁻¹' range G.seam from ⟨s, hx'.symm⟩) with
      ⟨u, hu⟩ | ⟨u, hu⟩
    · exact absurd hu Sum.inl_ne_inr
    · obtain rfl : x = seamPointSnd G u := (Sum.inr_injective hu).symm
      rw [hemb.injective ((fold_seamPointSnd G u).symm.trans hx')]
  obtain ⟨O₁, E₁, hO₁, hsO₁, hE₁, hEγ₁⟩ := exists_sideExtension (f := f₁) (a := seamPointFst G)
    (contMDiff_seamPointFst G).continuous hf₁ (fun s => bijective_foldTangentFst G _) hfib₁ hγ₁
  obtain ⟨O₂, E₂, hO₂, hsO₂, hE₂, hEγ₂⟩ := exists_sideExtension (f := f₂) (a := seamPointSnd G)
    (contMDiff_seamPointSnd G).continuous hf₂ (fun s => bijective_foldTangentSnd G _) hfib₂ hγ₂
  set m : P.PairForm n := meanPullback A A.e A.e
  -- the pairs near the diagonal of the seam
  set good : Set (P.M × P.M) := {q | (q.1 ∈ W ∧ q.2 ∈ W) ∧ (q.1 ∈ U₀ ∧ q.2 ∈ U₀) ∧
    (q.1 ∈ U₁ ∧ q.2 ∈ U₁) ∧ (q ∈ O₁ ∧ q ∈ O₂) ∧
    (((q.1 ∈ range f₁ ↔ 0 ≤ t q.1) ∧ (q.1 ∈ range f₂ ↔ t q.1 ≤ 0)) ∧
      (q.2 ∈ range f₁ ↔ 0 ≤ t q.2) ∧ (q.2 ∈ range f₂ ↔ t q.2 ≤ 0)) ∧
    (∀ p, Prod.map f₁ f₁ p = q → gf₁.propagator p = Manifold.pullback II II (Prod.map f₁ f₁)
      (m - Manifold.pullback II II (Prod.map id r) m) p - γ₁ p) ∧
    ∀ p, Prod.map f₂ f₂ p = q → gf₂.propagator p = Manifold.pullback II II (Prod.map f₂ f₂)
      (m - Manifold.pullback II II (Prod.map r id) m) p - γ₂ p}
  have hdiag : ∀ s, (G.seam s, G.seam s) ∈ interior good := fun s => by
    have hz : G.seam s ∈ range G.seam := ⟨s, rfl⟩
    have hnhds : ∀ {V : Set P.M}, IsOpen V → G.seam s ∈ V →
        ∀ᶠ q in 𝓝 (G.seam s, G.seam s), q.1 ∈ V ∧ q.2 ∈ V := fun hV hsV =>
      (hV.prod hV).mem_nhds ⟨hsV, hsV⟩
    have hfibre : ∀ {Q : PolarisedManifold n} {f : Q.M → P.M} {a : Q.M}, Continuous f →
        (∀ x, f x = G.seam s → x = a) → ∀ {p : Q.M × Q.M → Prop},
        (∀ᶠ q in 𝓝 (a, a), p q) →
        ∀ᶠ q in 𝓝 (G.seam s, G.seam s), ∀ q', Prod.map f f q' = q → p q' := by
      intro Q f a hf hfib p hp
      refine ((hf.prodMap hf).isClosedMap.eventually_nhds_fiber (G.seam s, G.seam s) (p := p)
        fun q hq => ?_).mono fun q h q' hq' => h q' hq'
      obtain rfl : q = (a, a) := Prod.ext (hfib _ (congrArg Prod.fst hq))
        (hfib _ (congrArg Prod.snd hq))
      exact hp
    have hside := eventually_mem_range_fold G hW hsW ht0 hpos hneg s
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hnhds hW.isOpen (hsW hz), hnhds hU₀ (hsU₀ hz), hnhds hU₁ (hsU₁ hz),
      hO₁.mem_nhds ((fold_seamPointFst G s) ▸ hsO₁ s),
      hO₂.mem_nhds ((fold_seamPointSnd G s) ▸ hsO₂ s),
      (continuousAt_fst (p := (G.seam s, G.seam s))).eventually hside,
      (continuousAt_snd (p := (G.seam s, G.seam s))).eventually hside,
      hfibre hf₁.continuous
        (fun x hx => hfib₁ s x (hx.trans (fold_seamPointFst G s).symm)) (hg₁ s),
      hfibre hf₂.continuous
        (fun x hx => hfib₂ s x (hx.trans (fold_seamPointSnd G s).symm)) (hg₂ s)]
      with q a b c d e f g h i
    exact ⟨a, b, c, ⟨d, e⟩, ⟨f, g⟩, h, i⟩
  refine ⟨interior good, (-1 : ℝ) • E₁, (-1 : ℝ) • E₂, isOpen_interior, hdiag,
    fun q hq => (interior_subset hq).1,
    (hE₁.mono fun q hq => (interior_subset hq).2.2.2.1.1).smul (-1),
    (hE₂.mono fun q hq => (interior_subset hq).2.2.2.1.2).smul (-1), fun q hq hne => ?_⟩
  obtain ⟨⟨hW1, hW2⟩, ⟨hU01, hU02⟩, ⟨hU11, hU12⟩, ⟨hqO₁, hqO₂⟩, ⟨hside1, hside2⟩, hp₁, hp₂⟩ :=
    interior_subset hq
  set pl : P.M → EuclideanSpace ℝ (Fin N) := fun y => es y + |t y| • ν
  set mi : P.M → EuclideanSpace ℝ (Fin N) := fun y => es y - |t y| • ν
  set im : P.M → EuclideanSpace ℝ (Fin N) := fun y => es y - t y • ν
  have htc := hW.contMDiff_height.continuous
  have hplus : ∀ x ∈ W, 0 < t x → A.e =ᶠ[𝓝 x] pl ∧ im =ᶠ[𝓝 x] mi := fun x hx h =>
    ⟨eventually_of_mem ((hW.isOpen.inter (isOpen_lt continuous_const htc)).mem_nhds ⟨hx, h⟩)
      fun y hy => by simp only [pl, abs_of_pos (show 0 < t y from hy.2), heW y hy.1],
    eventually_of_mem ((isOpen_lt continuous_const htc).mem_nhds h)
      fun y hy => by simp only [im, mi, abs_of_pos (show 0 < t y from hy)]⟩
  have hminus : ∀ x ∈ W, t x < 0 → A.e =ᶠ[𝓝 x] mi ∧ im =ᶠ[𝓝 x] pl := fun x hx h =>
    ⟨eventually_of_mem ((hW.isOpen.inter (isOpen_lt htc continuous_const)).mem_nhds ⟨hx, h⟩)
      fun y hy => by
        simp only [mi, abs_of_neg (show t y < 0 from hy.2), heW y hy.1, neg_smul, sub_neg_eq_add],
    eventually_of_mem ((isOpen_lt htc continuous_const).mem_nhds h)
      fun y hy => by
        simp only [im, pl, abs_of_neg (show t y < 0 from hy), neg_smul, sub_eq_add_neg]⟩
  have hoff : ∀ x ∈ W, t x ≠ 0 → x ∉ range G.seam := fun x hx h h' => h ((ht0 x hx).1.2 h')
  have hpre₁ : ∀ x ∈ W, 0 < t x → (x ∈ range f₁ ↔ 0 ≤ t x) →
      ∃ y, y ∉ range (seamPointFst G) ∧ G.fold (Sum.inl y) = x := fun x hx h hiff => by
    obtain ⟨y, rfl⟩ := hiff.2 h.le
    exact ⟨y, fun ⟨s, hs⟩ => hoff _ hx h.ne' ⟨s, by
      rw [← hs]; exact (fold_seamPointFst G s).symm⟩, rfl⟩
  have hpre₂ : ∀ x ∈ W, t x < 0 → (x ∈ range f₂ ↔ t x ≤ 0) →
      ∃ y, y ∉ range (seamPointSnd G) ∧ G.fold (Sum.inr y) = x := fun x hx h hiff => by
    obtain ⟨y, rfl⟩ := hiff.2 h.le
    exact ⟨y, fun ⟨s, hs⟩ => hoff _ hx h.ne ⟨s, by
      rw [← hs]; exact (fold_seamPointSnd G s).symm⟩, rfl⟩
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨x, hx, e1⟩ := hpre₁ _ hW1 h1 hside1.1
    obtain ⟨y, hy, e2⟩ := hpre₁ _ hW2 h2 hside2.1
    have hq' : q = (G.fold (Sum.inl x), G.fold (Sum.inl y)) := Prod.ext e1.symm e2.symm
    have key := eq_of_pullback_prodMap (f := f₁) (g := f₁) (p := (x, y)) (η := eta)
      (η' := m - Manifold.pullback II II (Prod.map id r) m - E₁)
      (isLocalDiffeomorphAt_fold_inl G hx) (isLocalDiffeomorphAt_fold_inl G hy) (by
        rw [hJ.pullback_eta_fst hx hy]
        refine (hp₁ (x, y) hq'.symm).trans ?_
        rw [← hEγ₁ (x, y) (by rw [show Prod.map f₁ f₁ (x, y) = q from hq'.symm]; exact hqO₁)]
        exact (congrFun (Manifold.pullback_sub _ _ _) (x, y)).symm)
    refine (hq'.symm ▸ key :).trans ?_
    rw [← meanPullback_congr A (hplus _ hW1 h1).1 (hplus _ hW2 h2).2,
      ← (hgerm q hU01 hU02).2.1]
    simp only [m, Pi.sub_apply, Pi.smul_apply, neg_one_smul,
      sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    rfl
  · obtain ⟨x, hx, e1⟩ := hpre₂ _ hW1 h1 hside1.2
    obtain ⟨y, hy, e2⟩ := hpre₂ _ hW2 h2 hside2.2
    have hq' : q = (G.fold (Sum.inr x), G.fold (Sum.inr y)) := Prod.ext e1.symm e2.symm
    have key := eq_of_pullback_prodMap (f := f₂) (g := f₂) (p := (x, y)) (η := eta)
      (η' := m - Manifold.pullback II II (Prod.map r id) m - E₂)
      (isLocalDiffeomorphAt_fold_inr G hx) (isLocalDiffeomorphAt_fold_inr G hy) (by
        rw [hJ.pullback_eta_snd hx hy]
        refine (hp₂ (x, y) hq'.symm).trans ?_
        rw [← hEγ₂ (x, y) (by rw [show Prod.map f₂ f₂ (x, y) = q from hq'.symm]; exact hqO₂)]
        exact (congrFun (Manifold.pullback_sub _ _ _) (x, y)).symm)
    refine (hq'.symm ▸ key :).trans ?_
    rw [← meanPullback_congr A (hminus _ hW1 h1).2 (hminus _ hW2 h2).1,
      ← (hgerm q hU01 hU02).1]
    simp only [m, Pi.sub_apply, Pi.smul_apply, neg_one_smul,
      sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    rfl
  · obtain ⟨x, hx, e1⟩ := hpre₁ _ hW1 h1 hside1.1
    obtain ⟨y, hy, e2⟩ := hpre₂ _ hW2 h2 hside2.2
    rw [show q = (G.fold (Sum.inl x), G.fold (Sum.inr y)) from Prod.ext e1.symm e2.symm]
    exact hJ.eta_opposite x y hx hy
  · exact meanPullback_congr A (hplus _ hW1 h1).1 (hminus _ hW2 h2).1
  · rw [← meanPullback_congr A (hminus _ hW1 h1).2 (hplus _ hW2 h2).2]
    exact meanPullback_imageMap_imageMap hW heW hr hrW hU₁W hinv hU11 hU12

end QuantisationTheory.BVBFV
