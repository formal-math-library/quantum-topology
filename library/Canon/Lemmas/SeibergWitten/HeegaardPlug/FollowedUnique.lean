/-
Lines that follow a holomorphic disc are the lines near its surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReversedUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines

/-!
# Lines that follow a disc are unique

For large perturbations there are solutions of the monopole equations near the surface of a
holomorphic disc. We consider other solutions that follow this disc, have the same ends and show the
same time on its clocks. We show that they are gauge transforms of the first ones.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_gaugeField`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] in
/-- The points of a generator are on the middle lines of the collars. -/
private theorem IsAligning.exists_forall_mem_points (hA : IsAligning F w A P ν ε δ δ₀)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ x' : Fin g ⊕ Fin g → ℝ, ∀ j, P j (x' j) ∈ points x := by
  have h1 (c : Fin g → Set S) (hc : x ∈ torus c) (i : Fin g) : ∃ p ∈ c i, p ∈ points x := by
    obtain ⟨p, hp, rfl⟩ := hc
    exact ⟨p i, hp i, mem_points_mk.2 ⟨i, rfl⟩⟩
  have h2 (j : Fin g ⊕ Fin g) : ∃ p ∈ range (Sum.elim a b j), p ∈ points x := by
    rcases j with i | i
    exacts [h1 _ hx.1 i, h1 _ hx.2 i]
  choose p hp hpx using h2
  choose z hz hzp using fun j => (hA.isCollar j).subset (hp j)
  refine ⟨fun j => (z j).re, fun j => ?_⟩
  rw [show ((z j).re : ℂ) = z j from Complex.ext rfl (hz j).symm, hzp]
  exact hpx j

variable (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include hD hF hw hA hd hd1 ht hpos hshort hqT

/-- **Lines that follow a disc** with the same clocks as the lines near its surface are gauge
transforms of these. -/
theorem exists_forall_gaugeField {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : J} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) (q x) (q y) u m)
    {Cl : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hCl : D.AreClocks Cl)
    (h0 : ∀ j, Nonempty (RegularDisc p a b (c.symm 0) (q j) (q j) (.const _ (q j)) 0)) {κ ℓ : ℝ}
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ' in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ' fun {n _ _ _ _} η N =>
        ∀ (K : ℝ) (v : (y : M) → TangentSpace (𝓡 3) y) (G : Fin 2 → ExactField o) (k : Fin 2 → ℕ)
          (δ₁ η₁ : ℝ) (R : N.RigidSurface K κ ℓ C₁ η (fun ζ => stripForm u (ζ.re, ζ.im)) v (G 0)
            (G 1) (q x) (k 0) (k 1) m δ₁ η₁), δ₁ ≤ 1 / 10 → η₁ ≤ 1 / 4 → R.HasClocks Cl →
          R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k 0)
            (fun _ => k 0) (fun _ => k 1) (fun _ => (F n).short.rotation 0) R.ends
            (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test →
          R.HasEnds (q y) → direction N.isFrame v = d →
          ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) M)) →
          HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
            (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, D.isWhitneyDisk⟩) ((k 1 : ℤ) - k 0) →
          ∀ x₁ x₂ z, R.AreLines (q y) ε₀ x₁ x₂ z →
          ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
            (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
            (∀ k x, f k x = -N.frame k x) → ∀ᶠ r in atTop,
          let v' x := ∑ k, d x k • f k x
          ∀ (E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ)
            (z' : Fin 2 → ℝ → MonopoleFloer.Field M) (left right : Fin 2 → MonopoleFloer.Field M),
            (∀ j, IsMovingLine hf v' (fun t => R.perturbation r (-t)) (left j) (right j) (z' j) ∧
              (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z' j) t) ^ 2 ≤ D₀ * r) ∧
              (∃ l l', l.label = (y, k 1) ∧ l'.label = (x, k 0) ∧ l.degree ≤ l'.degree + 1 ∧
                (∀ᶠ t in atBot, z' j t ∈ (F n).gradedSet d ε₀ r c₀ E q l) ∧
                ∀ᶠ t in atTop, z' j t ∈ (F n).gradedSet d ε₀ r c₀ E q l') ∧
              ∀ τ, (discMeans C₀ u τ, (F n).pageMeans hf v' fun t => z' j (t + τ)) ∈ V) →
            (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (left 0) = left 1) →
            (∃ γ ∈ gaugeGroup M, gaugeField hf v' γ (right 0) = right 1) →
            (∃ γ ∈ gaugeGroup M, ∀ t, z' 1 t = gaugeField hf v' γ (reverseField (z r) t)) →
            (∀ i, curvatureMean hf v' (fun t => R.weight i (-t)) (R.test i) (z' 0) =
              curvatureMean hf v' (fun t => R.weight i (-t)) (R.test i) (z' 1)) →
            ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField hf v' γ (z' 0 t) = z' 1 t := by
  obtain ⟨ε₁, hε₁, h4⟩ := exists_forall_hasZeroLimit hD hF hw hA hd hd1 hqT ht hpos hshort D hCl h0
    hκ hℓ C₁ C₀
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  obtain ⟨x', hx'⟩ := hA.exists_forall_mem_points (hqT x)
  filter_upwards [h4 ε₀ hε₀ hfine c₀ D₀ hc, hA.holds_exists_page_eq hF hD hw (hqT x) hx']
    with ρ h4 h5
  filter_upwards [h4, h5] with δ' ⟨V, hV, h4⟩ h5
  refine ⟨V, hV, (h4.and h5).mono
    fun {n l H μ B} η N _ ⟨h4, hl, hμ, hB, hε, hprod, hwind, _⟩ => ?_⟩
  intro K v G k δ₁ η₁ R hδ₁ hη₁ hRC hR hends hv hvs hk x₁ x₂ z hz f hf hfN
  have hv0 (y : M) : v y ≠ 0 := fun h => by simpa [← hv, direction, h] using hd1 y
  have hdir := (ExactField.direction_eq (G := N.toExactField) hd1).trans hv.symm
  have hopp := ExactField.areOpposite (G := N.toExactField) hfN d
  have hfr : (G 0).frame = N.frame :=
    (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  have hB' : H.radius 0 < B := by linarith [H.strictMono_radius.monotone (by linarith : 0 ≤ l + 1)]
  by_contra hcon
  obtain ⟨r, hr, hr', hbad⟩ := exists_strictMono_of_frequently (not_eventually.1 hcon)
  simp only [not_forall, exists_prop] at hbad
  choose E z' left right hz' hleft hright hzz' hmean hno using hbad
  choose γ hγ hzγ using hzz'
  choose γ' _ hline using fun i j => isMovingLine_reverseField hopp hdir (hz' i j).1
  simp only [neg_neg] at hline
  -- the lines read backwards
  obtain ⟨w, hw'⟩ : ∃ w : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M,
    ∀ j i, reverseField (z' i j) = w j i := ⟨_, fun _ _ => rfl⟩
  simp only [hw'] at hline
  have hwz (i : ℕ) (t : ℝ) : w 1 i t = gaugeField N.isFrame v (γ i) (z (r i) t) := by
    rw [← hw', reverseField_eq_gaugeField (he := hf) hopp hdir (hzγ i)]
  obtain ⟨κ', hκ'⟩ := R.isMovingField.exists_isMotion (e := f) (fun k x => by rw [hfN, hfr])
    (hA.isClosed n) fun _ => R.isGuided.form_eq_of_notMem R.isMovingField hB'
  have hwR (j : Fin 2) : R.IsFollowedBy ε₀ c₀ D₀ q C₀ V u (x, k 0) (y, k 1) r (w j) := by
    obtain ⟨E', Q, hQ, hQr, hQz⟩ := PlugField.exists_followDisc hd hd1 hf
      (fun i => hκ' _ (sq_nonneg (Real.log (r i)))) hr hr'
      (fun i => ⟨(hz' i j).1.smooth, fun t _ => (hz' i j).1.flow t⟩) (fun i => (hz' i j).2.1)
      (fun i => (hz' i j).2.2.1) (σ := 0) fun i τ => by simpa using (hz' i j).2.2.2 τ
    refine ⟨⟨E', Q, hv ▸ hQ, hQr, fun i => ?_⟩,
      fun i => ⟨(hline i j).smooth, fun t _ => (hline i j).flow t⟩, fun i s t hst => ?_⟩
    · simpa [hw'] using hQz i
    · rw [← hw', integral_timeDeriv_reverseField (he := hf) hopp]
      exact (hz' i j).2.1 _ _ (neg_le_neg hst)
  -- their zeros
  obtain ⟨E₀, hE₀⟩ := hz.exists_hasZeroLimit
  have hlim : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      HasZeroLimit N.isFrame v D₀ r (fun i => R.perturbation (r i)) σ (w 0) := by
    refine h4 K v G k δ₁ η₁ R hRC hv hk r w hwR (fun i j => ?_) fun σ hσ hσ0 => ⟨.of_forall fun i =>
      ⟨(hline i 1).smooth, (hline i 1).flow⟩, .of_forall fun i => integral_extendedSection_le
        N.isFrame (hline i 1).smooth ((hwR 1).integral_le i), fun δ hδ => ?_⟩
    · simp only [← hw', curvatureMean_reverseField_eq (he := hf) hopp hdir, hmean]
    · filter_upwards [(hE₀ σ hσ hσ0 r hr').eventually_isVacuumOff δ hδ] with i hi t y hy
      refine (hi t y hy).trans_eq ?_
      beta_reduce
      rw [hwz, gaugeField, norm_spinorSMul (direction_sq_add_sq_add_sq _ _ (hv0 y)) ((hγ i).2 y)]
  refine (hz.eventually_exists_gaugeField_reverse hδ₁ hη₁ hR hends hvs hv0 hD (hA.isClosed n) hprod
    hκ hℓ hμ hl ⟨hε.1, by linarith [hε.2]⟩ hB hwind ?_ (hD.exists_abs_im_le (by linarith [hε.2]) hμ
      D.isWhitneyDisk) ?_ ((hF.isFine_iff n).2 hfine) hfN hv rfl hr' (z' := fun j i => z' i j)
    (fun j i => (hz' i j).1) hleft hright (fun i => ⟨γ i, hγ i, hzγ i⟩) hmean fun σ hσ hσ0 => by
      simpa only [hw'] using hlim σ hσ hσ0).exists.elim hno
  · rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  · rintro p (rfl | rfl)
    exacts [hqT x, hqT y]

end SeibergWitten.HeegaardPlug
