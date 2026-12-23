/-
A relative framed link together with a trivial framed knot, in standard position over a surface.
-/
import Canon.Lemmas.Skein.Fibred.SkeinRelation
import Canon.Lemmas.Skein.RelFibred.LinkValue
import Canon.Lemmas.Skein.RelFibred.LoopValue
import Canon.Lemmas.Skein.RelFibred.ThinBack
import Canon.Lemmas.Skein.RelFibred.ZoneCompact
import Canon.Lemmas.Skein.RelFibred.ZoneFix
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box

/-!
# The trivial component of a relative framed link over a surface

Let `p : W → F` be smoothly fibred with a section over a surface with boundary, let the framed
points be in standard position, and let `L'` be the union of a relative framed link `L`, with a
parametrisation whose rectangles are collared, and a trivial framed knot.  Then `L'` is
parametrised by the bands of `L` and one more closed band, and for all small sizes there is a
smooth family of diffeomorphisms of `W`, starting at the identity and fixing the points over the
zone of the collars, whose end carries both parametrisations to positions with regular thin
germs in which the value of `L'` is `-(A² + A⁻²)` times the value of `L`.

The trivial knot is first brought over a free square of a fibre chart
(`Skein.Fibred.exists_diffeomorph_family_ball_position_of_arcs`), where it is the standard
loop; then both links are brought into general position by diffeomorphisms which fix the points
over this square (`Skein.RelFibred.exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm`),
and the values are compared by `Skein.RelFibred.IsValueOn.eq_neg_smul_of_loop`.  Since the value
of a relative link (`Skein.RelFibred.IsRelLinkValue`) is read in every such position of small
sizes, the value of `L'` is `-(A² + A⁻²)` times the value of `L`.

## Main results

* `Skein.Fibred.isRegularGermOver_of_loop`: a band germ with a standard loop is regular over
  every set over which no other centre line has a point.
* `Skein.RelFibred.exists_pos_forall_proj_thinGerm_notMem`: the centre lines of the thin germs
  of small width stay off a closed set which the centre lines of the link miss.
* `Skein.RelFibred.exists_diffeomorph_family_of_isRelTrivialUnion`: the position of a link and
  its union with a trivial knot in which the two values are compared.
* `Skein.RelFibred.IsRelLinkValue.eq_of_trivialUnion`: the value of the union of a relative link
  and a trivial knot is `-(A² + A⁻²)` times the value of the link.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

namespace Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A band germ with a standard loop is regular where only the loop is.**  Let one of the
germs of a band germ be, near its centre line, the standard flat annulus of a fibre chart.  Then
the band germ is regular over every subset of the surface over which no other centre line has a
point: the centre line of the loop is embedded in the base, and the loop is nowhere vertical. -/
theorem isRegularGermOver_of_loop {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {N : ℕ} {G : Fin N → ℝ × ℝ → M} (hG : IsBandGerm I G) (hψ : IsFibreChart o p e ψ)
    {l : Fin N} (hloop : ∀ s, ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), G l r = ψ (tiltedBand 0 r))
    {Q : Set F} (hfree : ∀ i s, p (G i (s, 0)) ∈ Q → i = l) : IsRegularGermOver o p G Q := by
  have hl : IsLoopGerm o p e ψ 0 (fun i : Fin 0 => i.elim0) (G l) :=
    ⟨hψ, hloop, fun i => i.elim0⟩
  have hsrc : ∀ s, p (G l (s, 0)) ∈ e.source := fun s => by
    rw [hl.proj_core]
    exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)
  -- the loop is nowhere vertical
  have htw : ∀ s, twistDet p e G l s ≠ 0 := by
    intro s
    have hev : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), G l r = ψ (tiltedBand 0 (id r.1, 1 * r.2)) := by
      filter_upwards [hloop s] with r hr
      rw [hr, one_mul]
      rfl
    have hd : DifferentiableAt ℝ (tiltedBand 0) (id s, 0) :=
      (contDiff_tiltedBand_apply 0).differentiable (by simp) _
    rw [hψ.twistDet_eq_of_eventually_eq (θ := id) hd differentiableAt_id hev]
    simp only [deriv_id, one_mul, id]
    exact planeDet_fderiv_tiltedBand_ne_zero s
  -- two points over the set with the same shadow are the same parameter point of the loop
  have hsame : ∀ (i j : Fin N) (s s' : ℝ), p (G i (s, 0)) ∈ Q →
      p (G i (s, 0)) = p (G j (s', 0)) → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' hQ hss
    obtain rfl := hfree i s hQ
    obtain rfl := hfree j s' (hss ▸ hQ)
    rw [hl.proj_core, hl.proj_core] at hss
    have hinj : Function.Injective e.symm := by
      have := e.symm.injOn
      rwa [e.symm_source, hψ.target_eq, injOn_univ] at this
    exact ⟨rfl, exists_int_of_shadowL_tiltedBand_zero_eq (hinj hss)⟩
  refine ⟨isRegularOver_of_exists_isFibreChart hG.isCoreSystem (fun i s hQ => ?_)
    (fun i j s s' hQ hss hne => absurd (hsame i j s s' hQ hss) hne)
    (fun i j k s s' s'' hQ hss _ => Or.inl (hsame i j s s' hQ hss)), ?_⟩
  · obtain rfl := hfree i s hQ
    refine ⟨e, ψ, hψ, hsrc s, fun h0 => ?_⟩
    apply htw s
    rw [twistDet, h0]
    simp [planeDet]
  · intro e' ψ' h' i s hQ hsrc' h0
    obtain rfl := hfree i s hQ
    have hint := hG.2.2.2.2 i s
    exact absurd (h'.twistDet_eq_zero_of_twistDet_eq_zero hψ hG.1 i
      (h'.mem_range _ hint hsrc') (hψ.mem_range _ hint (hsrc s)) h0) (htw s)

end Fibred

namespace RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {c : ℝ × ℝ → W}

/-! ### Thin germs -/

omit [TopologicalSpace W] [T2Space W] in
/-- The thin germ of the system with one more closed germ, at a germ of the given system. -/
theorem thinGerm_append_loopEmb (δ w : ℝ) (c : ℝ × ℝ → W) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (x : Fin (n + m)) :
    thinGerm δ w (Fin.append (fun _ : Fin 1 => c) b) a (loopEmb n m x) = thinGerm δ w b a x := by
  induction x using Fin.addCases with
  | left i => rw [loopEmb_castAdd, thinGerm_castAdd, thinGerm_castAdd, Fin.append_right]
  | right j => rw [loopEmb_natAdd, thinGerm_natAdd, thinGerm_natAdd]

omit [TopologicalSpace W] [T2Space W] in
/-- The thin germ of the system with one more closed germ, at the new germ. -/
theorem thinGerm_append_zero (δ w : ℝ) (c : ℝ × ℝ → W) (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) :
    thinGerm δ w (Fin.append (fun _ : Fin 1 => c) b) a (Fin.castAdd m (Fin.castAdd n 0)) = c := by
  rw [thinGerm_castAdd, Fin.append_left]

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The thin germs of small width stay off a closed set which the centre lines miss.**  If no
centre line of a parametrised relative framed link has a point over the closed subset `Q` of
the surface, then for all small widths no centre line of its thin germs has a point over
`Q`. -/
theorem exists_pos_forall_proj_thinGerm_notMem (h : IsRelLinkParam I univ ξ b a)
    (hpc : Continuous p) {Q : Set F} (hQ : IsClosed Q)
    (hfree : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∉ Q) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ δ w : ℝ, 0 < δ → δ < 1 / 2 → 0 < w → w ≤ w₀ → w ≤ δ / 4 →
      ∀ x σ, p (thinGerm δ w b a x (σ, 0)) ∉ Q := by
  -- near its centre line no rectangle has a point over `Q`
  have key : ∀ j : Fin m, ∃ η : ℝ, 0 < η ∧ ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |q.2| ≤ η →
      p (a j q) ∉ Q := by
    intro j
    have hcont : ContinuousOn (fun q : ℝ × ℝ => p (a j q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      hpc.comp_continuousOn (h.2.2.1 j).continuousOn
    set A : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩
      (fun q : ℝ × ℝ => p (a j q)) ⁻¹' Q with hAdef
    have hA : IsCompact A :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hQ)
        inter_subset_left
    rcases A.eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun q hq _ hqQ => ?_⟩
      have hqA : q ∈ A := ⟨hq, hqQ⟩
      rw [hem] at hqA
      exact hqA
    · obtain ⟨q₀, hq₀, hmin⟩ := hA.exists_isMinOn hne continuous_snd.abs.continuousOn
      have hpos : 0 < |q₀.2| := by
        refine abs_pos.2 fun h0 => ?_
        have hq₀Q : p (a j q₀) ∈ Q := hq₀.2
        have e0 : q₀ = (q₀.1, 0) := Prod.ext rfl h0
        rw [e0, ← relGerm_natAdd b a j] at hq₀Q
        exact hfree (Fin.natAdd n j) q₀.1 (by rw [window_eq_Icc (relPer_natAdd j)]; exact hq₀.1.1)
          hq₀Q
      refine ⟨|q₀.2| / 2, half_pos hpos, fun q hq hle hqQ => ?_⟩
      have hqA : q ∈ A := ⟨hq, hqQ⟩
      have := isMinOn_iff.1 hmin q hqA
      linarith
  choose η hη hηQ using key
  obtain ⟨w₀, hw₀, -, hw₀η⟩ := exists_pos_le_le_of_finite (f := fun j => η j / 2)
    (fun j => half_pos (hη j)) one_pos
  refine ⟨w₀, hw₀, fun δ w hδ hδ' hw hww₀ hwδ x σ => ?_⟩
  induction x using Fin.addCases with
  | left i =>
    rw [thinGerm_castAdd, ← relGerm_castAdd b a i]
    exact hfree (Fin.castAdd m i) σ (by rw [window_eq_univ (relPer_castAdd i)]; exact mem_univ _)
  | right j =>
    rw [thinGerm_natAdd]
    obtain ⟨h1, h2⟩ := Real.stadium_mem hδ hδ' hw hwδ (σ, 0)
    refine hηQ j _ ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by
      linarith [h2.2]⟩⟩ ?_
    have := hw₀η j
    exact abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-! ### The position -/

omit [TopologicalSpace W] [T2Space W] in
/-- A map applied to the closed germs with one more germ in front. -/
theorem append_comp_left (f : W → W) (c : ℝ × ℝ → W) (b : Fin n → ℝ × ℝ → W) :
    (fun i q => f (Fin.append (fun _ : Fin 1 => c) b i q)) =
      Fin.append (fun _ : Fin 1 => fun q => f (c q)) fun i q => f (b i q) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right]

/-- **A trivial union in standard position.**  Let `p : W → F` be smoothly fibred with a section
`s`, let the framed points be in standard position, and let `L'` be the union of the relative
framed link `L` and a trivial framed knot, where `L` is parametrised by `(b, a)` with collared
rectangles.  Then `L'` is parametrised by `(b, a)` with one more closed band `c` in front, and
there are a size `δ₁` and a width `w₁` such that for all sizes `δ ≤ δ₁` and widths `w ≤ w₁`,
`w ≤ δ / 4`, a smooth family `Ψ v` of diffeomorphisms of `W`, starting at the identity and fixing
every point over the zone of size `2 δ`, ends at a diffeomorphism which carries both
parametrisations to parametrisations with regular thin germs of size `δ` and width `w`, such
that there the value of the system with `c` is `-(A² + A⁻²)` times the value of the system
without it. -/
theorem exists_diffeomorph_family_of_isRelTrivialUnion (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {R : Type*} [CommRing R]
    (A : Rˣ) {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {L L' : Set W}
    (hU : Directed.IsRelTrivialUnion o univ ξ L L') (h : IsRelLinkParam I univ ξ b a) {δ₀ : ℝ}
    (hcol : IsCollared s χ δ₀ a) (hL : L = bandSet b ∪ arcSet a) :
    ∃ c : ℝ × ℝ → W, IsRelLinkParam I univ ξ (Fin.append (fun _ : Fin 1 => c) b) a ∧
      L' = bandSet (Fin.append (fun _ : Fin 1 => c) b) ∪ arcSet a ∧
      ∃ δ₁ w₁ : ℝ, 0 < δ₁ ∧ 0 < w₁ ∧ ∀ δ ∈ Ioc 0 δ₁, ∀ w ∈ Ioc 0 w₁, w ≤ δ / 4 →
        ∃ Ψ : ℝ → W ≃ₘ⟮I, I⟯ W,
          ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × W => Ψ q.1 q.2) ∧ (∀ y, Ψ 0 y = y) ∧
          (∀ v y, p y ∈ zone χ (2 * δ) → Ψ v y = y) ∧
          IsRegularGerm o p (thinGerm δ w (fun i q => Ψ 1 (b i q)) fun j q => Ψ 1 (a j q)) ∧
          IsRegularGerm o p (thinGerm δ w
            (fun i q => Ψ 1 (Fin.append (fun _ : Fin 1 => c) b i q)) fun j q => Ψ 1 (a j q)) ∧
          ∀ {Bd : Set F} {y y' : LoopSkein T R A Bd},
            IsValueOn R A T o p (relGerm (fun i q => Ψ 1 (b i q)) fun j q => Ψ 1 (a j q))
              (relPer n m) y →
            IsValueOn R A T o p (relGerm
              (fun i q => Ψ 1 (Fin.append (fun _ : Fin 1 => c) b i q)) fun j q => Ψ 1 (a j q))
              (relPer (1 + n) m) y' →
            y' = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • y := by
  obtain ⟨-, -, φ, hφ, -, hdisj, hL'⟩ := hU
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hba := h.isRelBandGerm hst hcol
  -- the band of the trivial knot: the standard flat annulus seen in the ball
  have ha : IsBandFamily I fun _ : Fin 1 => fun q => φ (tiltedBand 0 q) :=
    SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hSa : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hd : Disjoint (bandSet fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
      (bandSet b ∪ arcSet a) := by
    rw [hSa, ← hL]
    exact hdisj.mono_left (image_mono standardAnnulus_subset_standardBall)
  have h' : IsRelLinkParam I univ ξ
      (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) a :=
    h.append_bands ha (fun i s t _ => by rw [interior_univ]; exact mem_univ _) hd
  refine ⟨fun q => φ (tiltedBand 0 q), h', ?_, ?_⟩
  · rw [hL', hL, bandSet_append, hSa, union_assoc (φ '' standardAnnulus), union_comm]
  -- the centre lines of `L` miss the ball
  have hcoreL : ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1, relGerm b a x (σ, 0) ∈ L := by
    intro x σ hσ
    rw [hL]
    induction x using Fin.addCases with
    | left i =>
      rw [relGerm_castAdd]
      exact Or.inl (mem_bandSet b i (by simp))
    | right j =>
      rw [relGerm_natAdd]
      exact Or.inr ⟨j, σ, 0, hσ.1, hσ.2, by simp, rfl⟩
  -- the ball is brought over a free square of a fibre chart
  obtain ⟨Ξ, e, ψ, K, hΞ, hΞ0, hψ, hF1, hF2, hK, hKint, hKout⟩ :=
    exists_diffeomorph_family_ball_position_of_arcs hp.1 hφ
      (c := fun x σ => relGerm b a x (σ, 0))
      (fun x => by
        induction x using Fin.addCases with
        | left i =>
          simp only [relGerm_castAdd]
          exact ((h.1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn
        | right j =>
          simp only [relGerm_natAdd]
          exact (h.2.2.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
            fun σ hσ => ⟨hσ, by norm_num, by norm_num⟩)
      (fun x => hpc.comp_continuousOn ((hba.continuousOn_core x).mono (Icc_subset_window _ x)))
      (fun x σ hσ => hba.isInteriorPoint_relGerm (window_mem_nhds_iff.2 (Or.inr hσ)))
      (fun x σ hσ y hy hcy =>
        (Set.disjoint_left.mp hdisj (mem_image_of_mem φ hy) (hcy ▸ hcoreL x σ hσ)).elim)
  -- these diffeomorphisms fix the points over a small zone
  obtain ⟨δΞ, hδΞ, hδΞ₀, hKz⟩ := hst.exists_pos_disjoint_zone (hK.image hpc)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hps.isInteriorPoint_proj (hKint x hx)) hcol.1
  have hΞfix : ∀ u y, p y ∈ zone χ δΞ → Ξ u y = y := fun u y hy =>
    hKout u y fun hyK => Set.disjoint_left.1 hKz hy (mem_image_of_mem p hyK)
  have hfixK : ∀ x ∈ Kᶜ, Ξ 1 x = x := fun x hx => hKout 1 x hx
  have hbdK : I.boundary W ⊆ Kᶜ := fun x hx hxK =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKint x hxK) hx
  -- the two links after the first move
  have h₂ : IsRelLinkParam I univ ξ (fun i q => Ξ 1 (b i q)) fun j q => Ξ 1 (a j q) :=
    h.comp_of_fixing (Ξ 1) hfixK (by simp) hbdK
  have h₂' : IsRelLinkParam I univ ξ
      (Fin.append (fun _ : Fin 1 => fun q => Ξ 1 (φ (tiltedBand 0 q))) fun i q => Ξ 1 (b i q))
      fun j q => Ξ 1 (a j q) := by
    rw [← append_comp_left]
    exact h'.comp_of_fixing (Ξ 1) hfixK (by simp) hbdK
  have hcol₂ : IsCollared s χ δΞ fun j q => Ξ 1 (a j q) :=
    hcol.comp_of_fix hps.proj_section hδΞ hδΞ₀ (hΞfix 1)
  have hba₂ := h₂.isRelBandGerm hst hcol₂
  -- the centre lines of the first link are not over the open square of half side `27/10`
  have hfree₂ : ∀ x, ∀ σ ∈ window (relPer n m) x, p (Ξ 1 (relGerm b a x (σ, 0))) ∉
      e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10} := by
    rintro x σ hσ ⟨v, hv, hveq⟩
    obtain ⟨σ₀, hσ₀, hs⟩ := exists_mem_Icc_sameParam (relPer n m) x hσ
    have e0 : relGerm b a x (σ, 0) = relGerm b a x (σ₀, 0) := by
      have := hba.relGerm_add_of_sameParam hs 0 0
      simpa using this
    rw [e0] at hveq
    have hvt : v ∈ e.target := by rw [hψ.target_eq]; exact mem_univ _
    have hsrc : p (Ξ 1 (relGerm b a x (σ₀, 0))) ∈ e.source := by
      rw [← hveq]
      exact e.map_target hvt
    have e2 : relGerm (fun i q => Ξ 1 (b i q)) (fun j q => Ξ 1 (a j q)) x (σ₀, 0) =
        Ξ 1 (relGerm b a x (σ₀, 0)) := relGerm_comp_left (Ξ 1) b a x (σ₀, 0)
    have hwin := hba₂.window_mem_nhds_of_mem_source hps hst hψ (Icc_subset_window _ x hσ₀)
      (by rw [e2]; exact hsrc)
    have hint := hba₂.isInteriorPoint_relGerm hwin
    rw [e2] at hint
    obtain ⟨q, hq⟩ := hψ.mem_range _ hint hsrc
    have h2 : Reidemeister.shadowL q = v := by
      rw [← hψ.chart_proj q, hq, ← hveq, e.right_inv hvt]
    obtain ⟨y, hy, hcy⟩ := hF2 x σ₀ hσ₀ q hq.symm
      (by rw [← Reidemeister.shadowL_apply_zero, h2]; exact hv.1)
      (by rw [← Reidemeister.shadowL_apply_one, h2]; exact hv.2)
    exact Set.disjoint_left.mp hdisj (mem_image_of_mem φ fun k => (hy k).trans (by norm_num))
      (hcy ▸ hcoreL x σ₀ hσ₀)
  -- the three squares
  have hQ₀ : IsClosed (e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5}) :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hQ' : IsClosed (e.symm '' {v | |v 0| ≤ 53 / 20 ∧ |v 1| ≤ 53 / 20}) :=
    (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hW₀ : IsOpen (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) :=
    e.isOpen_image_symm_of_subset_target (isOpen_plane_box _)
      (by rw [hψ.target_eq]; exact subset_univ _)
  have hQW₀ : e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} ⊆
      e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} :=
    image_mono fun v hv => ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  have hW₀Q' : e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} ⊆
      e.symm '' {v | |v 0| ≤ 53 / 20 ∧ |v 1| ≤ 53 / 20} :=
    image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩
  -- thin germs of small width of the first link have no point over the middle square
  obtain ⟨w₀, hw₀, htube⟩ := exists_pos_forall_proj_thinGerm_notMem h₂ hpc hQ'
    (fun x σ hσ hmem => by
      rw [relGerm_comp_left] at hmem
      obtain ⟨v, hv, hveq⟩ := hmem
      exact hfree₂ x σ hσ
        ⟨v, ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩, hveq⟩)
  -- near its centre line the moved loop is the standard loop of the fibre chart
  have hloop₂ : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ),
      Ξ 1 (φ (tiltedBand 0 r)) = ψ (tiltedBand 0 r) ∧ ∀ k, |tiltedBand 0 r k| ≤ 2 := by
    intro σ
    have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 ((σ, 0) : ℝ × ℝ), |r.2| < 1 :=
      (continuous_snd.abs.continuousAt (x := ((σ, 0) : ℝ × ℝ))).eventually_lt continuousAt_const
        (by simp)
    filter_upwards [hev] with r hr
    have hmem : tiltedBand 0 r ∈ standardAnnulus := by
      rw [← bandSet_tiltedBand_zero]
      exact mem_bandSet (fun _ : Fin 1 => tiltedBand 0) 0 hr.le
    exact ⟨hF1 _ fun k => (abs_apply_le_two_of_mem_standardAnnulus hmem k).trans (by norm_num),
      abs_apply_le_two_of_mem_standardAnnulus hmem⟩
  -- general position of the two links, fixing the points over the small square
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hall⟩ :=
    exists_forall_sizes_diffeomorph_family_isRegularGerm_thinGerm hp hps hst (ι := Bool)
      (n := fun j => cond j n (1 + n)) (m := fun _ => m)
      (b := fun j => match j with
        | true => fun i q => Ξ 1 (b i q)
        | false => Fin.append (fun _ : Fin 1 => fun q => Ξ 1 (φ (tiltedBand 0 q)))
            fun i q => Ξ 1 (b i q))
      (a := fun _ j q => Ξ 1 (a j q)) (δ₀ := δΞ)
      (by
        rintro (_ | _)
        · exact h₂'
        · exact h₂)
      (fun _ => hcol₂) hQ₀ hW₀ hQW₀ (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim)
      (fun k => k.elim) (fun k => k.elim) fun k => k.elim
  have hδΞhalf : δΞ < 1 / 2 := hcol₂.2.1
  refine ⟨min δ₂ δΞ / 2, min w₂ w₀, half_pos (lt_min hδ₂ hδΞ), lt_min hw₂ hw₀,
    fun δ hδ w hw hwδ => ?_⟩
  have hδ₂' : 2 * δ ≤ δ₂ := by linarith [hδ.2, min_le_left δ₂ δΞ]
  have hδΞ' : 2 * δ ≤ δΞ := by linarith [hδ.2, min_le_right δ₂ δΞ]
  have hδhalf : δ < 1 / 2 := by linarith [hδ.1]
  have hww₀ : w ≤ w₀ := hw.2.trans (min_le_right _ _)
  -- over the middle square the thin germs are regular
  have hno : ∀ x σ, p (thinGerm δ w (fun i q => Ξ 1 (b i q)) (fun j q => Ξ 1 (a j q)) x (σ, 0)) ∉
      e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} := fun x σ hmem =>
    htube δ w hδ.1 hδhalf hw.1 hww₀ hwδ x σ (hW₀Q' hmem)
  have hregL : IsRegularGermOver o p
      (thinGerm δ w (fun i q => Ξ 1 (b i q)) fun j q => Ξ 1 (a j q))
      (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) :=
    ⟨⟨fun _ _ _ i σ hW => absurd hW (hno i σ), fun _ _ _ i _ σ _ hW => absurd hW (hno i σ),
      fun i _ _ σ _ _ hW => absurd hW (hno i σ)⟩, fun _ _ _ i σ hW => absurd hW (hno i σ)⟩
  have hregL' : IsRegularGermOver o p
      (thinGerm δ w (Fin.append (fun _ : Fin 1 => fun q => Ξ 1 (φ (tiltedBand 0 q)))
        fun i q => Ξ 1 (b i q)) fun j q => Ξ 1 (a j q))
      (e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20}) := by
    refine isRegularGermOver_of_loop (isBandGerm_thinGerm h₂' hδ.1 hδhalf hw.1 hwδ) hψ
      (l := Fin.castAdd m (Fin.castAdd n 0)) (fun σ => ?_) fun x σ hmem => ?_
    · filter_upwards [hloop₂ σ] with r hr
      rw [thinGerm_append_zero]
      exact hr.1
    · rcases eq_or_exists_loopEmb x with rfl | ⟨x₀, rfl⟩
      · rfl
      · rw [thinGerm_append_loopEmb] at hmem
        exact absurd hmem (hno x₀ σ)
  obtain ⟨Ψ, hΨ, hΨ0, hΨQ, -, -, hj⟩ := hall (fun _ => δ) (fun _ => w)
    (fun _ => ⟨hδ.1, by linarith⟩) (fun _ => ⟨hw.1, hw.2.trans (min_le_left _ _)⟩) (fun _ => hwδ)
    (by
      rintro (_ | _)
      · exact hregL'
      · exact hregL)
  have hδmem : δ ∈ Ioc 0 δ₂ := ⟨hδ.1, by linarith⟩
  -- the first link in its final position
  obtain ⟨-, -, r₃⟩ := hj true
  have r₃ : IsRegularGerm o p (thinGerm δ w (fun i q => Ψ 1 (Ξ 1 (b i q)))
      fun j q => Ψ 1 (Ξ 1 (a j q))) := r₃
  -- the second link in its final position
  obtain ⟨hp₃, hcc₃, r₃'⟩ := hj false
  have e₃ : (fun i q => Ψ 1 (Fin.append (fun _ : Fin 1 => fun q => Ξ 1 (φ (tiltedBand 0 q)))
      (fun i q => Ξ 1 (b i q)) i q)) =
        Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
          fun i q => Ψ 1 (Ξ 1 (b i q)) := append_comp_left (Ψ 1) _ _
  have hp₃ : IsRelLinkParam I univ ξ
      (Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
        fun i q => Ψ 1 (Ξ 1 (b i q))) fun j q => Ψ 1 (Ξ 1 (a j q)) := by
    rw [← e₃]
    exact hp₃
  have hcol₃ : IsCollared s χ δ fun j q => Ψ 1 (Ξ 1 (a j q)) := (hcc₃ δ hδmem).1
  have hclean₃ : IsClean p s χ δ
      (Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
        fun i q => Ψ 1 (Ξ 1 (b i q))) fun j q => Ψ 1 (Ξ 1 (a j q)) := by
    rw [← e₃]
    exact (hcc₃ δ hδmem).2
  have r₃' : IsRegularGerm o p (thinGerm δ w
      (Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
        fun i q => Ψ 1 (Ξ 1 (b i q))) fun j q => Ψ 1 (Ξ 1 (a j q))) := by
    rw [← e₃]
    exact r₃'
  have hba₃ := hp₃.isRelBandGerm hst hcol₃
  have hreg₃ := isRegularGermOn_of_isRegularGerm_thinGerm hp hps hst hw.1 hba₃ hclean₃ r₃'
  -- the loop is still standard, and the first link is still off the circle
  have hΨsq : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} → Ψ 1 x = x :=
    fun x hx => hΨQ 1 x (Or.inr hx)
  have hloop₃ : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ),
      Ψ 1 (Ξ 1 (φ (tiltedBand 0 r))) = ψ (tiltedBand 0 r) := by
    intro σ
    filter_upwards [hloop₂ σ] with r hr
    rw [hr.1]
    exact hψ.apply_eq_of_forall_apply_eq hΨsq ((hr.2 0).trans (by norm_num))
      ((hr.2 1).trans (by norm_num))
  have hfree₃ : ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm (fun i q => Ψ 1 (Ξ 1 (b i q))) (fun j q => Ψ 1 (Ξ 1 (a j q))) x (σ, 0)) ∉
        e.symm '' Metric.sphere 0 (3 / 2) := by
    rintro x σ hσ ⟨v, hv, hveq⟩
    have e4 : relGerm (fun i q => Ψ 1 (Ξ 1 (b i q))) (fun j q => Ψ 1 (Ξ 1 (a j q))) x (σ, 0) =
        Ψ 1 (Ξ 1 (relGerm b a x (σ, 0))) :=
      relGerm_comp_left (fun y => Ψ 1 (Ξ 1 y)) b a x (σ, 0)
    rw [e4] at hveq
    rw [mem_sphere_zero_iff_norm] at hv
    have h0 : |v 0| ≤ 3 / 2 := hv ▸ PiLp.norm_apply_le v 0
    have h1 : |v 1| ≤ 3 / 2 := hv ▸ PiLp.norm_apply_le v 1
    have hsq : p (Ψ 1 (Ξ 1 (relGerm b a x (σ, 0)))) ∈
        e.symm '' {v | |v 0| ≤ 13 / 5 ∧ |v 1| ≤ 13 / 5} :=
      ⟨v, ⟨h0.trans (by norm_num), h1.trans (by norm_num)⟩, hveq⟩
    have e5 : Ψ 1 (Ξ 1 (relGerm b a x (σ, 0))) = Ξ 1 (relGerm b a x (σ, 0)) :=
      eq_of_proj_mem (Θ := Ψ 1) (Ψ 1).injective hΨsq hsq
    rw [e5] at hveq
    exact hfree₂ x σ hσ ⟨v, ⟨lt_of_le_of_lt h0 (by norm_num), lt_of_le_of_lt h1 (by norm_num)⟩,
      hveq⟩
  -- the family of the two moves
  refine ⟨fun u => (Ξ u).trans (Ψ u), hΨ.comp (contMDiff_fst.prodMk hΞ), fun y => ?_,
    fun v y hy => ?_, r₃, ?_, fun {Bd y y'} hy hy' => ?_⟩
  · change Ψ 0 (Ξ 0 y) = y
    rw [hΞ0, hΨ0]
  · change Ψ v (Ξ v y) = y
    rw [hΞfix v y (zone_mono χ hδΞ' hy)]
    exact hΨQ v y (Or.inl (zone_mono χ hδ₂' hy))
  · have e₅ : (fun i q => Ψ 1 (Ξ 1 (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b
        i q))) = Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
          fun i q => Ψ 1 (Ξ 1 (b i q)) := append_comp_left (fun y => Ψ 1 (Ξ 1 y)) _ _
    change IsRegularGerm o p (thinGerm δ w (fun i q => Ψ 1 (Ξ 1 (Fin.append
      (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b i q))) fun j q => Ψ 1 (Ξ 1 (a j q)))
    rw [e₅]
    exact r₃'
  · have e₅ : (fun i q => Ψ 1 (Ξ 1 (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b
        i q))) = Fin.append (fun _ : Fin 1 => fun q => Ψ 1 (Ξ 1 (φ (tiltedBand 0 q))))
          fun i q => Ψ 1 (Ξ 1 (b i q)) := append_comp_left (fun y => Ψ 1 (Ξ 1 y)) _ _
    have hy₃ : IsValueOn R A T o p (relGerm (fun i q => Ψ 1 (Ξ 1 (b i q)))
        fun j q => Ψ 1 (Ξ 1 (a j q))) (relPer n m) y := hy
    have hy₃' : IsValueOn R A T o p (relGerm (fun i q => Ψ 1 (Ξ 1 (Fin.append
        (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b i q))) fun j q => Ψ 1 (Ξ 1 (a j q)))
        (relPer (1 + n) m) y' := hy'
    rw [e₅] at hy₃'
    exact IsValueOn.eq_neg_smul_of_loop hp hps hst hT hba₃ hreg₃.1 hψ hloop₃ hfree₃ hy₃ hy₃'

/-! ### The value of a trivial union -/

/-- **The value of a trivial union.**  Let `p : W → F` be smoothly fibred with a section `s`,
let the framed points be in standard position, and let `L'` be the union of a relative framed
link `L`, which has a parametrisation with collared rectangles, and a trivial framed knot.  Then
the value of `L'` is `-(A² + A⁻²)` times the value of `L`. -/
theorem IsRelLinkValue.eq_of_trivialUnion (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {R : Type*} [CommRing R]
    {A : Rˣ} {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (h : IsRelLinkParam I univ ξ b a) {δ₀ : ℝ} (hc : IsCollared s χ δ₀ a) {L' : Set W}
    (hU : Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) L') {Bd : Set F}
    {x x' : LoopSkein T R A Bd}
    (hx : IsRelLinkValue I R A T o p s ξ χ (bandSet b ∪ arcSet a) x)
    (hx' : IsRelLinkValue I R A T o p s ξ χ L' x') :
    x' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • x) := by
  obtain ⟨c, hpar, hL', δ₁, w₁, hδ₁, hw₁, hall⟩ :=
    exists_diffeomorph_family_of_isRelTrivialUnion hp hps hst A hT hU h hc rfl
  obtain ⟨δ₂, w₂, hδ₂, hw₂, hv⟩ := hx n m b a δ₀ h hc rfl
  obtain ⟨δ₃, w₃, hδ₃, hw₃, hv'⟩ := hx' (1 + n) m _ a δ₀ hpar hc hL'
  -- sizes below all the bounds
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min δ₁ (min δ₂ δ₃) := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = min (min w₁ (min w₂ w₃)) (δ / 4) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδ1 : δ ≤ δ₁ := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ δ₂ := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₃ := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hw : 0 < w := hwdef ▸ lt_min (lt_min hw₁ (lt_min hw₂ hw₃)) (by linarith)
  have hw1 : w ≤ w₁ := hwdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hw2 : w ≤ w₂ :=
    hwdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : w ≤ w₃ :=
    hwdef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwδ : w ≤ δ / 4 := hwdef ▸ min_le_right _ _
  -- a position in which both values are read
  obtain ⟨Ψ, hΨ, hΨ0, hΨfix, hreg, hreg', hval⟩ := hall δ ⟨hδ, hδ1⟩ w ⟨hw, hw1⟩ hwδ
  rw [hval (hv δ ⟨hδ, hδ2⟩ w ⟨hw, hw2⟩ hwδ Ψ hΨ hΨ0 hΨfix hreg)
    (hv' δ ⟨hδ, hδ3⟩ w ⟨hw, hw3⟩ hwδ Ψ hΨ hΨ0 hΨfix hreg'), neg_smul]

end RelFibred

end Skein
