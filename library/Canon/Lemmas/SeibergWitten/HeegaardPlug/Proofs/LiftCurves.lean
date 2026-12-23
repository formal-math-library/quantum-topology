/-
The lifts of generators have reference curves.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlugCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscsAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFieldsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineEndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillNondegenerate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticPlugStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformStill
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticNear

/-!
# The reference curves of generators

The lines of a generator of a Heegaard diagram are a surface where nothing moves, and there are
monopoles near it. So each lift of a generator has a reference curve in the plug. Its bound is found
before the height of the barriers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isEndCurve`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open FloerAnalysis.TR SeibergWitten.VortexLine
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : HeegaardFloer.AnalyticDiagram o}
  {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

/-- **Reference curves exist** for each lift of a generator. Their bound is chosen before the
barriers. -/
theorem exists_holds_exists_isEndCurve (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {w : ℝ} (hw : 0 < w) {A : ℕ → Set Y}
    {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1) :
    ∃ k₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k₀ n { s with bound := K } = k₀ n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s η N => ∀ (G₀ : ExactField (-o))
        (Q : DataPath Y) (t : Manifold.VectorFieldClass (𝓡 3) Y), G₀.frame = N.frame →
        G₀.form = (F n).form → IsFieldPath Q G₀ → N.IsFitting Q.direction → Q.direction = m →
        x ∈ E.spinGenerators t → (Q.opposite.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) → ∀ k : ℕ, k < T →
          ∃ X, N.IsEndCurve Ω s (k₀ n s) Q.direction (N.liftEnd η x (x', k)) X := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hf : IsProfile (1 / 2) vortexProfile :=
    (exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  obtain ⟨t, hxt, htu⟩ := SpinClass.existsUnique_mem_spinGenerators E x
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1) = .const _ x.1 from rfl, ← hz] at D
  -- the lines, their curves and their monopoles
  obtain ⟨ε₁, hε₁, η₁, hη₁, hcurve⟩ := exists_holds_isWideCurve_const (L := L) hf hD
  obtain ⟨δ₂, hδ₂, η₂, hη₂, hline⟩ := AlignedField.SolvableSurface.exists_isStatic_isPlugStart
    (o := -o) (ι := E.inclusion) (L := L) hD hf
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hsurf⟩ := exists_uniformSurface_const hD hF hcl hv hwind hA hw D hx'
    hδ₂ (lt_min hη₂ hη₁)
  obtain ⟨b, hb, hcurve⟩ := hcurve hF hwind hw hA Ω D hx' hκ hℓ (C := C) (K := K)
  obtain ⟨E', hE', hlin⟩ := hA.exists_holds_isLinearClass hF hD hwind hw hf K
  have hends := hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ hx' hx'
    hm hm1
  obtain ⟨ε₃, hε₃, hnd⟩ := exists_holds_isNondegenerate_of_isStill (s := t) hE hD hz hF hcl ht hv
    hwind hm hm1 hw hA
  obtain ⟨ε₄, hε₄, hfine⟩ : ∃ ε₄ < ε₃, (F 0).IsFine ε₄ := by
    obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isFine (F 0) hD.isCurveFamily_lower
      hD.isCurveFamily_upper hD.crosses hD.disjoint_lower hD.closedBall_subset
    obtain ⟨ε₄, h2, h3⟩ := exists_between (lt_min hε₁ hε₃)
    exact ⟨ε₄, h3.trans_le (min_le_right _ _), h1 _ h2 (h3.trans_le (min_le_left _ _))⟩
  -- the bounds of the strip
  have hεδ (n : ℕ) : 0 < ε n * δ n := mul_pos (hA.pos_left n) (hA.pos_right n)
  let B (n : ℕ) {d : ℝ} (s : FineScale w d) : StripBounds :=
    { b n s with
      ℓ := ε n * δ n / 40
      exchange := max (4 * (b n s).K) (E' n s)
      ℓ_pos := by linarith [hεδ n] }
  let k₀ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℕ :=
    ⌈max (max (max (B n s).K (B n s).κ) (max (B n s).A (B n s).inner))
      (max (B n s).ends (B n s).exchange)⌉₊
  have hk₀ (n : ℕ) {d : ℝ} (s : FineScale w d) : (B n s).K ≤ k₀ n s ∧ (B n s).κ ≤ k₀ n s ∧
      (B n s).A ≤ k₀ n s ∧ (B n s).inner ≤ k₀ n s ∧ (B n s).ends ≤ k₀ n s ∧
      (B n s).exchange ≤ k₀ n s := by
    have h1 := Nat.le_ceil (max (max (max (B n s).K (B n s).κ) (max (B n s).A (B n s).inner))
      (max (B n s).ends (B n s).exchange))
    simp only [max_le_iff] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2.1, h1.1.2.2, h1.2.1, h1.2.2⟩
  have hsizes : HoldsWithScale F w A P ν ε δ fun {n d H μ B} s _ _ => (156 ≤ s.room ∧ 0 < s.bound ∧
      2 < d) ∧ (s.handle.IsRaised H s.left s.right ∧ 1 / 4 < s.handle.tubeWidth ∧
        s.right + s.room ≤ B) ∧ μ ≤ ε n * δ n / 10 := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH hw _ =>
      .of_forall fun n => ?_⟩
    filter_upwards [eventually_gt_atTop 0] with M hM
    refine .of_forall fun α H' hH' _ => ?_
    filter_upwards [eventually_ge_atTop (b₁ + l)] with B hB
    refine .of_forall fun η => ?_
    filter_upwards [Ioc_mem_nhdsGT (by linarith [hεδ n] : 0 < ε n * δ n / 10)] with μ hμ N _
    exact ⟨⟨hl, hM, by linarith⟩, ⟨hH', by linarith, hB⟩, hμ.2⟩
  refine ⟨k₀, fun n d s M => by simp only [k₀, B, hb, hE'],
    (((hcurve.and hsurf).and (hlin.and hsizes)).and (((hends.and
      (hA.holds_sizes hF hD hwind one_pos)).and (hnd ε₄ hε₄ hfine ⟨x, hxt⟩ x' hx')).and
        ((hA.holds_exists_page_eq hF hD hw hx hx').and (hA.holds_isStill hD hw (J := Unit)
          (x := fun _ => x.1) (fun _ => hx) (x' := fun _ => x') fun _ =>
            hx'))).holdsWithScale).mono ?_⟩
  rintro n d H μ B' s η N ⟨⟨⟨hcurve, hsurf⟩, hlin, ⟨hroom, hs0, hd⟩, ⟨hraised, hwidth, hright⟩, hμ⟩,
    ⟨⟨hends, -, -, -, -, -, -, -, hdisj⟩, hnd⟩, ⟨-, hμ0, hB', hεn, hpage, -, -⟩, G', hG'⟩ G₀ Q t'
    hG₀ hG₀' hQ hfit hQm hxt' hs k hk
  obtain rfl := htu t' hxt'
  have hG : N.IsStill η x' (N.stillField η x') := Classical.epsilon_spec ⟨_, hG' ()⟩
  change ∃ X, N.IsEndCurve Ω s (k₀ n s) Q.direction (N.stillField η x', x, k) X
  clear hG' G'
  generalize N.stillField η x' = G at hG
  rw [hQm]
  -- the surface
  have hus := G.contMDiff_vector_comp hm
  have hu0 := G.vector_ne_zero hm1
  have hdir : direction N.isFrame (fun y => G.vector (m y) y) = m :=
    ExactField.direction_eq_of_frame_eq _ hG.frame_eq hm1
  have hclass (p) (hp : SymmetricProductSpace.mk p = x.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ p)
          (VectorFieldClass.mk _ (isRelativeVectorField_of_contMDiff hus hu0)) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hQ.exists_isGeneratorSpinClass hs hxt'
    have h3 : (fun z => G₀.vector (Q.direction z) z) = fun y => G.vector (m y) y := by
      rw [hQm]
      simp only [ExactField.vector, hG₀, hG.frame_eq]
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ p).1 (h1.trans hp.symm)
    simp only [h3] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  obtain ⟨R, hRG, hRc, -, -, hR, hRu⟩ := hsurf hus hu0 (by rwa [hdir, ← hQm]) hclass G hG k hk
  have hRe := hends R hdir hG hG
  obtain ⟨_, G', _, ⟨hG1, hG2⟩, h1⟩ := hRe.exists_isVariant hx hx
  obtain ⟨⟨l, μ', hG3⟩, -, hG4⟩ := h1 _ (.inr rfl)
  -- the edge function
  have hlen := s.hasLongRay.add_le_tubeLength
  rw [← hraised.tubeLength_eq] at hlen
  have hcore := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  have hrad : H.radius 0 < H.radius (d + 1) := H.strictMono_radius (by linarith)
  obtain ⟨θ, hθ⟩ := N.exists_isEdgeFunction (x := (1 - 2 * ε n) * (ε n * δ n / 80))
    (r₁ := s.right + s.room / 4) (r₂ := s.right + s.room / 4 + 1) hD.lt hμ0 (hA.pos_right n)
    ⟨hεn.1, hεn.2.le⟩ (fun x hx hx2 => (hpage x hx hx2).1)
    (mul_pos (by linarith [hεn.2]) (by linarith [hεδ n])) (lt_add_one _)
    (by linarith [s.right_pos]) (by linarith) (by linarith)
  obtain ⟨θ, hθ, hθ1⟩ := hθ.exists_eventually_eq_one
  -- the monopoles and the curve
  obtain ⟨θ', p, ⟨O, hO, hθO, hOs⟩, hθ2, hθ3, hθ4, hp, hcurve⟩ := hcurve hθ R hRu (min_le_right _ _)
    hu0 hus (n₂ := 0) ⟨nofun, nofun⟩ nofun
  obtain ⟨x₁, D₁, hy, Λ₀, hΛ, ⟨r, hr⟩, -, hpΛ, hτ⟩ := hline R.toSolvable le_rfl (min_le_left _ _)
    hRG hR hRu.hasRoom hraised hroom hwidth hright (by linarith) hw hμ0 hεn.1
    (hdisj.mono_right subset_union_right) (by rwa [hdir, ← hQm]) (fun _ _ _ _ => rfl) hu0 hus
    ((hF.isFine_iff n).2 hfine) hG1 hG2 ⟨_, _, hG3⟩ hx hG4
    (p := fun l ε' S r K τ => p l ε' S r K τ ∧ τ ≤ 1 / 2048) (by
      filter_upwards [hp] with l hp
      filter_upwards [hp] with ε' hp
      filter_upwards [hp] with S hp
      filter_upwards [hp] with r hp K
      filter_upwards [hp K, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2048)] with τ hp hτ
      exact ⟨hp, hτ.2⟩)
  obtain ⟨Λ, hΛ, hr, hpΛ, hτ⟩ : ∃ Λ : R.toSolvable.LineStart vortexProfile
      (lineBound Y (E.genus + 1 - 1)) x₁ x₁ fun r _ => x₁ r, Λ.IsStatic ∧
        R.toSolvable.IsPlugStart s r Λ ∧ p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' ∧ Λ.τ' ≤ 1 / 2048 :=
    ⟨Λ₀.mono (pairBound_le_lineBound Y _ _), ⟨hΛ.section_eq, hΛ.foot_eq, hΛ.plane_eq, hΛ.pair_eq,
      hΛ.isNormalSection, hΛ.variation_eq⟩, hr, hpΛ, hτ⟩
  rw [hdir] at hy
  obtain ⟨d₁, hd₁, X, hXZ, -, hXS, -, -, ⟨G₁, K', ℓ', D', Z', hplan, -, ⟨hℓ', -⟩, hG₁, hGE, hXw,
    hset, hcar, hwide⟩, hcl⟩ := hcurve Λ hε₁ hpΛ
  obtain ⟨Z, hZB, hZ⟩ := N.exists_isStripSize (o := -o) s hroom hs0 hw hd (by linarith [hεn.2]) hμ0
    (B n s) rfl
  have hZℓ : Z.ℓ = ε n * δ n / 40 := hZ.ℓ_eq
  have hZK : Z.K = (b n s).K := (congrArg StripBounds.K hZB).trans rfl
  have hZE : Z.exchange = max (4 * (b n s).K) (E' n s) :=
    (congrArg StripBounds.exchange hZB).trans rfl
  have hZb : (b n s).κ ≤ Z.κ ∧ (b n s).A ≤ Z.A ∧ (b n s).inner ≤ Z.inner ∧
      (b n s).ends ≤ Z.ends := by
    rw [hZB]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨hclass', hXline⟩ := hcl hZ hZK.ge hZb.1 hZb.2.1 hZb.2.2.1 hZb.2.2.2
  have hrest := hset.isAtRest hRc (fun t => (hR t).1) (fun t => (hΛ.section_eq t).1)
    fun t y _ => hΛ.foot_eq t y
  have hstill : ∃ ξ h, N.IsStillCurve s G x.1 (Ω.restFrame (ε n * δ n) x) ξ h X := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hset
    exact ⟨_, _, hwide.isStillCurve hD hplan hrest hRG (fun j => congrFun hRc j) hG₁ (by linarith)
      ⟨by linarith [hεδ n], by linarith⟩ hGE hXZ⟩
  rw [← hZℓ] at hwide hℓ'
  rw [← hZK] at hwide
  have hXp := hset.isPlugCurve hd₁ hcar hplan hroom hraised (by linarith) hG₁ hZ hℓ'
    (by rw [hZK, hZE]; exact le_max_left _ _) hwide hXw hXline.isWide hO hθO hOs hθ1
    (hlin hZ (by rw [hZE]; exact le_max_right _ _) R hℓ hRu.hasRoom hθ (by linarith)
      ⟨O, hO, hθO, hOs⟩ hθ2 hθ3 hθ4 Λ hr.four_mul_lt)
  let Λ' := AlignedField.SolvableSurface.plugLine hRu.isPlugSurface hr hXp hclass' hXline
  have hΛ' : Λ'.IsStill := by
    have hmov (t : ℝ) : D'.moving t = D'.moving 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hset
      exact (congrFun hRG t).trans (congrFun hRG 0).symm
    exact {
      isStatic := by
        rw [hZ.c_eq]
        exact hwide.isStatic hD hrest ⟨hεn.1, hεn.2.le⟩ (by linarith) hXZ hGE
      region_eq := hXZ
      stripTerm_eq := hwide.stripTerm_eq (by linarith [hεn.2]) (by linarith [Z.ℓ_pos]) hmov
        hrest.curve_eq hZ.q_eq hZ.q'_eq hXline.isWide fun t ht r => by
          rw [hXS (t, r) ⟨ht, mem_univ _⟩, hXS (t, 0) ⟨ht, mem_univ _⟩]
      clock_eq := rfl
      column_eq := rfl
      field_eq := fun t => by
        change (R.field t).field = (R.field 0).field
        rw [hRG]
      pair_eq := fun ρ t => ⟨(hΛ.pair_eq ρ t).1, (hΛ.pair_eq ρ t).2.1⟩
      monopole_eq := fun _ _ => rfl }
  refine ⟨_, hΛ'.isEndCurve hD hm hm1 hG3 hG2 hG.frame_eq hG1 hZ (hZB ▸ hk₀ n s)
    (congrArg ExactField.field (congrFun hRG 0)) ?_ ((hF.isFine_iff n).2 hfine)
    (hy.mono fun r h => ⟨h.1.toIsStationary, h.2⟩) ?_ hXS hstill⟩
  · exact hΛ.isNearExplicit hτ (AlignedField.RigidSurface.perturbation_eq hRG)
  · filter_upwards [hnd G G₀ Q hG hG₀ hG₀' hQ hfit hQm hs, hy] with r h1 h2
    refine h1 k hk _ ?_ h2.2.1
    have h3 : ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}, G.frame = e →
        IsStationary he (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) (x₁ r) →
        IsStationary G.isFrame (fun y => G.vector (m y) y) (fun _ => (r • G.field, 0)) (x₁ r) := by
      rintro _ _ rfl h
      exact h
    exact h3 hG.frame_eq h2.1.toIsStationary

end SeibergWitten.HeegaardPlug
