/-
Linking numbers and straight tubes of some components of a drawn closed braid.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnTube
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Value

/-!
# Some components of a drawn closed braid as a surgery link

The components of a drawn closed braid through given slots, one for each of some cycles, are
nowhere vertical, have the linking numbers of the word, and have tubes whose real radii are short
vertical segments run linearly.

## Main results

* `ShortProofs.SurgeryHQFT.linearIndependent_linkStrand_drawn`: no velocity is vertical.
* `ShortProofs.SurgeryHQFT.linkingNumber_drawn`: the linking numbers.
* `ShortProofs.SurgeryHQFT.exists_straightDrawnTube`: the straight tube.
-/

open Set Braid Braid.ClosedBraid ReshetikhinTuraev FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- A drawn component turns about the axis: it is nowhere vertical. -/
theorem linearIndependent_linkStrand_drawn (hL : ∀ c t, L c t = drawnLoop w (f c) t) (i : Fin m)
    (s : ℝ) : LinearIndependent ℝ ![deriv (linkStrand L i) s, ((0 : ℝ), (0 : ℝ), (1 : ℝ))] := by
  have h := isBraided_drawn hL i (2 * π * s)
  rw [LinearIndependent.pair_iff, deriv_linkStrand]
  intro a b hab
  simp only [map_smul, Knot.coords3_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    mul_zero, mul_one, add_zero, Prod.mk_eq_zero] at hab
  obtain ⟨hx, hy, hz⟩ := hab
  obtain rfl : a = 0 := by
    by_contra ha
    have hπ : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [(mul_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left ha)).resolve_left hπ,
      (mul_eq_zero.1 ((mul_eq_zero.1 hy).resolve_left ha)).resolve_left hπ] at h
    simp at h
  exact ⟨rfl, by simpa using hz⟩

/-- **The linking number of two drawn components** is the entry of the linking matrix of the word;
the other components of the drawing need not be there. -/
theorem linkingNumber_drawn (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t) {a b : Fin m} (hab : a ≠ b) :
    L.linkingNumber a b = linkingMatrix w (Component.mk w (f a)) (Component.mk w (f b)) := by
  classical
  have hinj : Function.Injective fun c => Component.mk w (f c) := fun c c' h =>
    hf c c' (Quotient.exact h)
  -- all cycles, those of the given components through their slots
  let e := Fintype.equivFin (Component w)
  let out : Component w → Fin n := fun q => Quotient.out q
  let g : Fin (Fintype.card (Component w)) → Fin n := fun i =>
    Function.extend (fun c => Component.mk w (f c)) f out (e.symm i)
  have hmk : ∀ i, Component.mk w (g i) = e.symm i := fun i => by
    by_cases h : ∃ c, Component.mk w (f c) = e.symm i
    · obtain ⟨c, hc⟩ := h
      show Component.mk w (Function.extend _ f out (e.symm i)) = _
      rw [← hc, hinj.extend_apply]
    · show Component.mk w (Function.extend _ f out (e.symm i)) = _
      rw [Function.extend_apply' _ _ _ h]
      exact Quotient.out_eq _
  have hgc : ∀ c, g (e (Component.mk w (f c))) = f c := fun c => by
    show Function.extend _ f out _ = _
    rw [Equiv.symm_apply_apply, hinj.extend_apply]
  have hg : ∀ k : Fin n, ∃! i, (strandPerm w).SameCycle (g i) k := fun k => by
    refine ⟨e (Component.mk w k),
      Quotient.exact ((hmk _).trans (e.symm_apply_apply _)), fun i hi => ?_⟩
    exact e.symm_apply_eq.1 ((hmk i).symm.trans (Quotient.sound hi))
  have hc := isConfLoop_drawnPoint w
  let D := strandLink (strandPerm w) (fun k θ => pagePos n (drawnPoint w k θ)) g hg
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
    (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
    (fun θ k l h => hc.inj θ k l (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun k θ => hc.pos k θ)
  have hD : ∀ i t, D i t = drawnLoop w (g i) t := fun i t => rfl
  have hC := isClosedBraidFrom_closedBraid w g hg
  have hCb := IsClosedBraid.isBraided (w := w) (L := closedBraid w g hg) ⟨g, hC⟩
  have hiso : (upright D (isBraided_drawn hD)).IsotopicB (upright (closedBraid w g hg) hCb) :=
    upright_isotopic_of_confHomotopic
      (restHomotopic_drawnPoint w (S := ∅) fun _ => notMem_empty _).confHomotopic g hg D _ _ _
      hD fun i t => rfl
  have hne : e (Component.mk w (f a)) ≠ e (Component.mk w (f b)) := fun h =>
    hab (hinj (e.injective h))
  have hcomp : ∀ c, (⇑L) c = D (e (Component.mk w (f c))) := fun c => funext fun t => by
    rw [hD, hgc, hL]
  rw [Knot.Link.linkingNumber_of_ne _ hab, hcomp, hcomp]
  calc round (Knot.linkingIntegral (D (e (Component.mk w (f a))))
        (D (e (Component.mk w (f b)))) / (4 * π))
      = D.linkingNumber (e (Component.mk w (f a))) (e (Component.mk w (f b))) :=
        (Knot.Link.linkingNumber_of_ne _ hne).symm
    _ = (closedBraid w g hg).linkingNumber (e (Component.mk w (f a)))
          (e (Component.mk w (f b))) := hiso.toLink.linkingNumber_eq _ _
    _ = _ := by rw [linkingNumber_eq_linkingMatrix hC hne, hgc, hgc]

/-- **The straight tube of drawn components.** A surgery map along the blackboard framing agrees,
near every point of a compact set off the link, with one along a tube whose real radii are
vertical segments, as short as wanted, run linearly. -/
theorem exists_straightDrawnTube (hf : ∀ c c', (strandPerm w).SameCycle (f c) (f c') → c = c')
    (hL : ∀ c t, L c t = drawnLoop w (f c) t)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' ∞ X] {o : Manifold.Orientation I' X}
    {A : Knot.Tube L.toSphere} {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o σ)
    (hA : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKL : ∀ c t, L c t ∉ K)
    {b : ℝ} (hb : 0 < b) :
    ∃ (T : Knot.Tube L) (δ : ℝ)
      (σ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X), 0 < δ ∧ δ ≤ b ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T.toSphere 0 1 o σ₀ ∧
      (∀ c, (T.toSphere.corePair c).sphereLinkingNumber 0 1 =
        linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))) ∧
      (∀ c t, ∀ x ∈ Icc (0 : ℝ) 1,
        T c (t, (x : ℂ)) = L c t + (x * δ) • EuclideanSpace.single 2 1) ∧
      ∀ p ∈ K, σ₀ ∘ Knot.stereoInv =ᶠ[𝓝 p] σ ∘ Knot.stereoInv := by
  obtain ⟨K', hK'c, hKK', hK'L⟩ := exists_compact_between hK L.isClosed_carrier.isOpen_compl
    fun p hp h => by
      obtain ⟨c, t, rfl⟩ := L.mem_carrier.1 h
      exact hKL c t hp
  choose ρ hρ hρK using fun c => ThinTube.exists_pos_forall_mem
    (contDiff_pageDisc (L.contDiff c) (Function.minimalPeriod (strandPerm w) (f c) : ℝ)).continuous
    (pageDisc_add_two_pi (L.periodic c) (Function.minimalPeriod (strandPerm w) (f c)))
    hK'c.isClosed.isOpen_compl fun t => by
      rw [pageDisc_zero]
      exact fun h => hK'L h (L.apply_mem_carrier c t)
  choose ε₀ hε₀ hlk using exists_linkingIntegral_drawn_pushoff hf hL
  obtain ⟨r, hr, hrb, hrc⟩ : ∃ r > 0, r ≤ b ∧ ∀ c, r ≤ ρ c ∧ r ≤ ε₀ c := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin m) =>
      o.elim b fun c => min (ρ c) (ε₀ c)
    refine ⟨o.elim b fun c => min (ρ c) (ε₀ c), ?_, ho none, fun c => le_min_iff.1 (ho (some c))⟩
    cases o with
    | none => exact hb
    | some c => exact lt_min (hρ c) (hε₀ c)
  obtain ⟨T₀, ε, hε, hεr, hT₀o, hT₀lk, hT₀⟩ := exists_drawnTube hf hL hr
  set B := T₀.squash (fun _ => 1) fun _ => zero_le_one
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing hσ T₀.toSphere hT₀o
    (fun c => (hA c).trans (hT₀lk c).symm) B.toSphere fun _ _ => rfl
  -- a radial change makes the parallels linear
  obtain ⟨clamp, hcs, hcd, -, hcid, hcb, -, -⟩ :=
    Skein.KRel.exists_contDiff_monotone_clamp (δ := 2) two_pos
  set g : ℝ → ℝ := fun p => 1 / 4 / √(1 - clamp p / 8) with hg
  have hgp : ∀ p, 0 < 1 - clamp p / 8 := fun p => by linarith [(abs_le.1 (hcb p)).2]
  have hg0 : ∀ p, 0 < g p := fun p => div_pos (by norm_num) (Real.sqrt_pos.2 (hgp p))
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.div ((contDiff_const.sub (hcs.div_const 8)).sqrt fun p => (hgp p).ne')
      fun p => (Real.sqrt_pos.2 (hgp p)).ne'
  have hgm : Monotone g := fun p p' h => by
    refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (hgp p'))
      (Real.sqrt_le_sqrt ?_)
    linarith [monotone_of_deriv_nonneg (hcs.differentiable (by simp)) hcd h]
  obtain ⟨T, hT⟩ := exists_radialTube B hgs hg0 hgm
  have hline : ∀ c t, ∀ x ∈ Icc (0 : ℝ) 1,
      T c (t, (x : ℂ)) = L c t + (x * (ε / 4)) • EuclideanSpace.single 2 1 := by
    intro c t x hx
    have hd : 0 < 1 - x ^ 2 / 8 := by nlinarith [hx.1, hx.2]
    set y := x / 4 / √(1 - x ^ 2 / 8) with hy'
    have hy : radialScale g (x : ℂ) = (y : ℂ) := by
      rw [radialScale, Complex.normSq_ofReal, ← sq, hg]
      simp only [hcid (x ^ 2) (by rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2])]
      rw [Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      rw [hy']
      ring
    have e : T c (t, (x : ℂ)) = T₀ c (t, Knot.radialShrink 1 (radialScale g (x : ℂ))) := hT c _
    have hval : (tubeScale ε (y : ℂ) : ℂ) * (y : ℂ) = ((x * (ε / 4) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hd8 : 8 - x ^ 2 ≠ 0 := by linarith
      have hsd : √((8 - x ^ 2) / 8) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have h2 : 1 + 2 * y ^ 2 = (1 - x ^ 2 / 8)⁻¹ := by
        rw [hy', div_pow, Real.sq_sqrt hd.le]
        field_simp
        ring
      rw [tubeScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, h2, Real.sqrt_inv, inv_inv, hy']
      field_simp
    rw [e, hT₀, univBall_squash hε, hy, hval, pageDisc]
    congr 1
    ext i
    fin_cases i <;> simp [cyl]
  refine ⟨T, ε / 4, σ₀, by positivity, by linarith,
    isSurgeryMap_radial hσ₀ hgs hg0 hgm fun c x => congrArg Knot.stereoInv (hT c x),
    fun c => ?_, hline, fun p hp => ?_⟩
  · rw [show T.toSphere.corePair c = (T.corePair c).toSphere from Knot.Link.ext fun _ _ => rfl,
      Knot.Link.sphereLinkingNumber_toSphere]
    refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
    rw [← hlk c (ε / 4) (by positivity) (by linarith [(hrc c).2])]
    congr 1
    · funext t
      exact Knot.Tube.corePair_zero T c t
    · funext t
      show T c (t, ((1 : ℕ) : ℂ)) = L c t + (ε / 4) • EuclideanSpace.single 2 (1 : ℝ)
      rw [Nat.cast_one, ← Complex.ofReal_one, hline c t 1 ⟨zero_le_one, le_rfl⟩, one_mul]
  · filter_upwards [isOpen_interior.mem_nhds (hKK' hp)] with y hy
    refine hagree (Knot.stereoInv y) fun c z e => ?_
    obtain ⟨t, z⟩ := z
    have e' : T₀ c (t, z) = y := Knot.stereoInv_injective e
    have hn : ‖OpenPartialHomeomorph.univBall (0 : ℂ) ε z‖ < ρ c := by
      refine lt_of_lt_of_le ?_ (hεr.trans (hrc c).1)
      rw [← mem_ball_zero_iff, ← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
      exact (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source (by simp)
    refine hρK c t _ hn ?_
    rw [← hT₀ c (t, z), e']
    exact interior_subset hy

end ShortProofs.SurgeryHQFT

end
