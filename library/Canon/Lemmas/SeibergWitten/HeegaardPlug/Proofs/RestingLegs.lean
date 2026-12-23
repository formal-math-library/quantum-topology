/-
Paths of monopoles near a generator where nothing moves near its lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathNondegenerate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSurface

/-!
# Monopoles on resting legs

A resting leg is a path of exact fields that begins at a place of a slide, where nothing moves near
the lines of a generator. For large perturbations there is one monopole near the generator for each
of these fields, up to gauge. It is nondegenerate, and the monopoles form a continuous path.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole_leg`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **The path of monopoles near a generator** on a resting leg. The leg `D` begins at the place
`s₂` of a slide, and it rests near the calm points, moved by the slide. -/
theorem exists_holds_exists_monopole_leg : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x : E.spinGenerators s) (x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1.1) → ∀ j (S : ℝ → Slide),
    HoldsForFineFields F w A P ν ε δ fun {n d _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction →
      Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      -- the slide
      ∀ Θ K, N.IsSlide j (S d) Θ K → ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
      ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1.1 x' G s₁ → ∀ s₂ ∈ Icc (0 : ℝ) 1,
      -- the leg
      ∀ D : ℝ → ExactField (-o), IsMildPath D →
      ∀ μ₂, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (D t) L μ₂) →
      (D 0).frame = (K 0).frame → (D 0).field = (K s₂).field →
      (∀ᶠ y in 𝓝ˢ ((fun y => Θ s₂ ((Θ s₁).symm y)) '' N.calm x.1.1 x' j), ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ i, (D t).frame i y = (D 0).frame i y) ∧ (D t).field y = (D 0).field y) →
      ∀ᶠ r in atTop, ∀ k : ℕ, k < T → ∀ X : DataPath Y,
        (∀ t, X.frame t = fun i y => -(D t).frame i y) → X.direction = m →
        (∀ t ∈ Icc (0 : ℝ) 1, X.form t = r • (D t).field) →
        ∃ z : ℝ → MonopoleFloer.Field Y, (∀ t ∈ Icc (0 : ℝ) 1,
          z t ∈ (F n).labelSet m ε₁ r x.1.1 k ∧ (X.datum t).IsNondegenerate (z t) ∧
            ∀ z' ∈ (F n).labelSet m ε₁ r x.1.1 k, IsStationary (X.isLocalFrameOn t)
              (X.datum t).field (X.datum t).perturbation z' → ∃ γ ∈ gaugeGroup Y,
                gaugeField (X.isLocalFrameOn t) (X.datum t).field γ (z t) = z') ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, Tendsto (fun t' => fieldNorm (X.datum 0).frame i (z t' - z t))
            (𝓝[Icc 0 1] t) (𝓝 0) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₀, hε₀, hnear⟩ := exists_forall_energy_le_of_hasLabel hD hF hA.toIsShrinking hm hm1
  obtain ⟨ε₂, hε₂, hpath⟩ := exists_forall_exists_monopole_path hD hF hA.toIsShrinking hm hm1
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := AlignedField.SolvableSurface.exists_areLines (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, fun ε₁ hε₁ hfine x x' hx' j S => ?_⟩
  rw [lt_min_iff] at hε₁
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  have hsurf := (exists_solvableSurface_slide hD hF hcl hv hwind hA hw hx hx'
    (δ₁ := min δ₁ (1 / 10)) (η₁ := min η₁ (1 / 4)) (by positivity) (by positivity) j S).exists_scale
  have hn {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => p n :=
    .of_eventually (hp.mono fun n hn _ => hn)
  refine (hsurf.and ((hA.holds_exists_page_eq hF hD hw hx hx').and
    (hn ((hnear ε₁ hε₁.1 hfine).and (hpath ε₁ hε₁.2 hfine))))).mono fun {n d H μ B} η N _ h G G₀ Q
      hG hG₀ hQ hfit hQm hs Θ K hK μ₁ hKv s₁ hs₁ hKG s₂ hs₂ D hDm μ₂ hDv hDf hDF hcalm => ?_
  obtain ⟨⟨σ, hsurf⟩, ⟨hd, hμ, hB, hε, hFA, hH, -⟩, hnear, hpath⟩ := h
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  -- the spin-c structure
  let u₀ (y : Y) : TangentSpace (𝓡 3) y := G₀.vector (m y) y
  let u (y : Y) : TangentSpace (𝓡 3) y := (D 0).vector (m y) y
  have hdir₀ : direction N.isFrame u₀ = m := ExactField.direction_eq_of_frame_eq _ hG₀ hm1
  have hdir : direction (K 0).isFrame u = m := ExactField.direction_eq_of_frame_eq _ hDf hm1
  have hclass (t) (ht : SymmetricProductSpace.mk t = x.1.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
          (VectorFieldClass.mk u₀ (isRelativeVectorField_of_contMDiff (G₀.contMDiff_vector_comp hm)
            (G₀.vector_ne_zero hm1))) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hQ.exists_isGeneratorSpinClass hs x.2
    have h3 : (fun z => G₀.vector (Q.direction z) z) = u₀ := funext fun z => by rw [hQm]
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
    simp only [h3] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  have hT : {k : ℕ | (k : ℝ) < T}.Finite :=
    (finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2 hk
  refine (eventually_all_finite hT).2 fun k hk => ?_
  obtain ⟨Z, ζ, Γ, -, -, -, hΓ, κ, hκ, hsurf⟩ := hsurf u₀ (G₀.contMDiff_vector_comp hm)
    (G₀.vector_ne_zero hm1) (by rwa [hdir₀, ← hQm]) hclass G hG k hk Θ K hK hKv s₁ hs₁ hKG u
      (hdir.trans hdir₀.symm)
  obtain ⟨R, hR, hT, hzero, -⟩ := hsurf (fun _ => s₂) s₂ s₂ contDiff_const (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl) fun _ => ⟨hs₂, by simpa using hκ.le, by simpa using hκ.le⟩
  obtain ⟨-, s₀, hs₀, hRz⟩ := hzero s₂ fun _ => rfl
  replace hT := hT fun t => by simpa using hκ.le
  have hRG : R.field = fun _ => K s₂ := funext fun t => by
    rw [hR.field_eq, deriv_const, hΓ.eq_static]
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hfine' := (hF.isFine_iff n).2 hfine
  have hshort : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  have hKf := hK.frame_eq s₂
  have hlab (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s, (F n).IsLabelSection (K s₂)
      (direction (K 0).isFrame u) x.1.1 k s ∧
        R.still.IsEndSection R.unit R.length R.σ ς (K s₂).field s := by
    rcases hς with rfl | rfl
    exacts [hR.exists_isLabelSection (-1, K s₂) (.inl rfl),
      hR.exists_isLabelSection (1, K s₂) (.inr rfl)]
  have hlab' (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s, (F n).IsLabelSection (D 0) m x.1.1 k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς (D 0).field s := by
    obtain ⟨s, h1, h2⟩ := hlab ς hς
    exact ⟨s, hdir ▸ h1.congr (hDf.trans hKf.symm) hDF, hDF ▸ h2⟩
  -- the part where nothing moves
  obtain ⟨O, hO, hCO, hDO⟩ := eventually_nhdsSet_iff_exists.1 hcalm
  obtain ⟨hZO, hRO, hFO⟩ := hK.subset_of_image_calm_subset hμ hd hB hH hshort hR.surface_eq
    hR.exists_isRayChart hCO
  -- the solutions near the lines
  have hL := hlines R (min_le_left _ _) (min_le_left _ _) hR.nonempty_surface hR.surface_subset hw
    hμ hcore ((D 0).vector_ne_zero hm1) ((D 0).contMDiff_vector_comp hm) hfine' (G₁' := K s₂)
    (G₂' := K s₂) ⟨hKf, rfl⟩ ⟨hKf, rfl⟩ (by
    rintro p (rfl | rfl)
    exacts [⟨⟨_, _, hKv s₂ hs₂⟩, hx, hlab _ (.inl rfl)⟩,
      ⟨⟨_, _, hKv s₂ hs₂⟩, hx, hlab _ (.inr rfl)⟩])
  have hnd := AlignedField.SolvableSurface.eventually_isNondegenerate_datum hT hRG hs₀ hRz
    hR.surface_subset (min_le_right _ _) (min_le_right _ _) hR.isRigidSurface hD hcore hH hshort hx
    hDm hDv (hDf.trans hKf.symm) hDF hm hm1 rfl hlab' hO (fun t ht y hy => hDO y hy t ht) hZO hRO
    hFO hfine' hL fun W τ hW => by
      obtain ⟨C₀, hC₀⟩ := hnear D hDm μ₂ hDv W τ hW
      exact ⟨C₀, hC₀.mono fun r hr t ht z hz => hr t ht z hz x.1.1 hx k hk⟩
  -- the monopole at the beginning
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  choose W τ hW using fun t => (D t).exists_isVacuumData (n := fun _ => m)
    (hm.comp contMDiff_snd) fun _ => hm0
  obtain ⟨C₀, hC₀⟩ := hnear D hDm μ₂ hDv (fun t => W t 0) (fun t => τ t 0) fun t => (hW t).1 0
  obtain ⟨x₁, x₂, z, hz, -⟩ := hL (fun _ => 1) fun _ => one_pos
  have hstart := hz.eventually_exists_monopole hT hRG hs₀ hRz (min_le_right _ _) (min_le_right _ _)
    hR.isRigidSurface hD hcore hH hshort hx (hDv 0 h0) (hDf.trans hKf.symm) hDF
    (hDm.hasMildZeros 0 h0) hm hm1 rfl hlab' ((hW 0).1 0) hfine'
    ⟨C₀, hC₀.mono fun r hr x' h1 => hr 0 h0 x' h1 x.1.1 hx k hk⟩
  filter_upwards [hnd, hstart, hpath D hDm μ₂ hDv] with r h1 h2 h3 X hXf hXm hXr
  obtain ⟨z₀, hz₀, ⟨h4, h5⟩, h6⟩ := h2 X 0 (fun i y => by rw [hXf, ← hDf]) hXm
  have h7 : (fun _ => (r • (K s₂).field, 0)) = (X.datum 0).perturbation :=
    funext fun _ => Prod.ext (by rw [← hDF, ← hXr 0 h0]; rfl) rfl
  obtain ⟨z, -, h8⟩ := h3 X hXf hXm hXr x.1.1 hx k hk (h1 X hXf hXm hXr) z₀ hz₀
    (h7 ▸ h5.1.toIsStationary) fun z' hz' h8 => h6 z' hz' (h7 ▸ h8)
  exact ⟨z, h8⟩

end SeibergWitten.HeegaardPlug
