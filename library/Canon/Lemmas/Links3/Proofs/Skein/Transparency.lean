import Canon.Lemmas.Links3.Proofs.Skein.FramedLinks
import Canon.Lemmas.Links3.Proofs.Skein.Threading
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Skein.InteriorModule
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CentralCurve
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.AvoidingBox
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreCrossing
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorMap
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Components
import Canon.Skein.TransparentPolynomial

/-!
# Transparent polynomials and passing through in a ball

`Canon.SkeinModule.CanPassThrough` says that a framed link may pass, inside a ball, through a knot
along which a polynomial is threaded.  The published `Skein.IsTransparent` says that a framed knot
may be moved by any isotopy through such a knot.  At the factor one the two conditions agree.

A link that passes in a ball does so with one component; the other components miss the ball and
are added to the skein afterwards.  Two isotopic knots are compared through a third one that is
disjoint from both.

## Main results

* `Published3.Links.canPassThrough_of_isTransparent`: transparency lets links pass.
* `Published3.Links.isTransparent_iff_canPassThrough`: the two conditions agree.
-/

open Set Function Polynomial Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon.SkeinModule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ξ : ℂˣ} {p : ℂ[X]}

/-- The band `b` runs along the framed knot `K`. -/
private def Along (b : ℝ × ℝ → M) (K : Canon.FramedLink I M) : Prop :=
  K.numComponents = 1 ∧ ∀ i t, ∃ c : ℝ, 0 < c ∧
    tangentMap 𝓘(ℝ, ℝ × ℝ) I b ⟨(t, 0), ((0 : ℝ), c)⟩ = K.band i t

/-- An isomorphism that respects threading takes a knot beside a threaded one to the threading
along their bands. -/
private theorem map_threadBeside {o : Manifold.Orientation I M}
    {Φ : Canon.SkeinModule o.toOther ℂ ξ ≃ₗ[ℂ] Skein.SkeinModule o ℂ ξ}
    (hΦ : ∀ (L : Canon.FramedLink I M) (b : Fin L.numComponents → ℝ × ℝ → M),
      IsThickenedBy L b → ∀ P : Fin L.numComponents → ℂ[X],
        Φ (threadEach o.toOther ξ L P) = Skein.threadFamily o ξ P b)
    {L K : Canon.FramedLink I M} (hd : Disjoint L.image K.image) {b₀ b₁ : ℝ × ℝ → M}
    (hb : Skein.IsBandFamily I ![b₀, b₁]) (hK : Along b₀ K) (hL : Along b₁ L) :
    Φ (threadBeside o.toOther ξ p L K hd) = Skein.threadFamily o ξ ![p, X] ![b₀, b₁] := by
  obtain ⟨n, l, hl⟩ := L
  obtain ⟨m, k, hk⟩ := K
  obtain ⟨rfl, hL⟩ := hL
  obtain ⟨rfl, hK⟩ := hK
  have hc : (Fin.append (fun _ => p) fun _ => X : Fin (1 + 1) → ℂ[X]) = ![p, X] := by
    funext i
    fin_cases i <;> rfl
  have ht : IsThickenedBy (Canon.FramedLink.union ⟨1, k, hk⟩ ⟨1, l, hl⟩ hd.symm) ![b₀, b₁] := by
    refine ⟨hb, fun i t => ?_⟩
    induction i using Fin.addCases with
    | left i =>
      obtain rfl := Subsingleton.elim i 0
      refine (hK 0 t).imp fun c hc => ⟨hc.1, hc.2.trans ?_⟩
      exact (congrFun (Fin.append_left k l 0) t).symm
    | right i =>
      obtain rfl := Subsingleton.elim i 0
      refine (hL 0 t).imp fun c hc => ⟨hc.1, hc.2.trans ?_⟩
      exact (congrFun (Fin.append_right k l 0) t).symm
  rw [← hc]
  exact (congrArg Φ (threadBeside_comm p _ _ hd.symm).symm).trans (hΦ _ _ ht _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A band along a knot thickens it. -/
private theorem Along.isThickening {b : ℝ × ℝ → M} {K : Canon.FramedLink I M} (h : Along b K)
    (hb : Skein.IsBandFamily I fun _ : Fin 1 => b) :
    IsThickening K (Skein.bandSet fun _ : Fin 1 => b) := by
  obtain ⟨n, k, hk⟩ := K
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, hb, rfl, h⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Two of three disjoint bands. -/
private theorem isBandFamily_pair {b : Fin 3 → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b)
    {i : Fin 3} (hi : i ≠ 0) : Skein.IsBandFamily I ![b 0, b i] := by
  have e : ![b 0, b i] = fun j => b (![0, i] j) := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  refine hb.reindex fun j j' hj => ?_
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd hj hi | exact absurd hj.symm hi

/-- Transparency for two disjoint isotopic knots. -/
private theorem threadBeside_eq_of_disjoint [SecondCountableTopology M]
    (h : Skein.IsTransparent ξ p) (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {L L' K : Canon.FramedLink I M}
    (hL : L.numComponents = 1) (hL' : L'.numComponents = 1) (hK : K.numComponents = 1)
    (hi : L.IsIsotopic L') (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image)
    (hdd : Disjoint L.image L'.image) :
    threadBeside o.toOther ξ p L K hd = threadBeside o.toOther ξ p L' K hd' := by
  obtain ⟨b, hb, h₀, h₁, h₂⟩ : ∃ b : Fin 3 → ℝ × ℝ → M, Skein.IsBandFamily I b ∧ Along (b 0) K ∧
      Along (b 1) L ∧ Along (b 2) L' := by
    obtain ⟨n, l, hl⟩ := L
    obtain ⟨n', l', hl'⟩ := L'
    obtain ⟨m, k, hk⟩ := K
    obtain rfl : n = 1 := hL
    obtain rfl : n' = 1 := hL'
    obtain rfl : m = 1 := hK
    have hu : Disjoint (Canon.FramedLink.union ⟨1, k, hk⟩ ⟨1, l, hl⟩ hd.symm).image
        (Canon.FramedLink.image ⟨1, l', hl'⟩) := by
      rw [Canon.FramedLink.image_union]
      exact hd'.symm.union_left hdd
    obtain ⟨-, b, hb, -, hJ⟩ := exists_isThickening
      ((Canon.FramedLink.union ⟨1, k, hk⟩ ⟨1, l, hl⟩ hd.symm).union ⟨1, l', hl'⟩ hu)
    refine ⟨b, hb, ⟨rfl, fun i t => ?_⟩, ⟨rfl, fun i t => ?_⟩, ⟨rfl, fun i t => ?_⟩⟩ <;>
      obtain rfl := Subsingleton.elim i 0
    · exact hJ (0 : Fin 3) t
    · exact hJ (1 : Fin 3) t
    · exact hJ (2 : Fin 3) t
  obtain ⟨Φ, -, hΦ⟩ := threadEach_eq_threadFamily o hE ℂ ξ
  have hb' : ∀ i, Skein.IsBandFamily I fun _ : Fin 1 => b i := fun i =>
    hb.reindex (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  refine Φ.injective ?_
  rw [map_threadBeside hΦ hd (isBandFamily_pair hb (i := 1) (by decide)) h₀ h₁,
    map_threadBeside hΦ hd' (isBandFamily_pair hb (i := 2) (by decide)) h₀ h₂]
  let L₀ : Fin 3 → Skein.FramedLink I M := fun i =>
    ⟨Skein.bandSet fun _ : Fin 1 => b i, _, _, hb' i, rfl⟩
  exact h E H I M o b (L₀ 1) (L₀ 2) hE hb rfl rfl
    (((isIsotopic_iff_isotopicB o hE).2.2 L L' (L₀ 1) (L₀ 2) (h₁.isThickening (hb' 1))
      (h₂.isThickening (hb' 2))).1 hi)

/-- Transparency for two isotopic knots. -/
private theorem threadBeside_eq_of_isTransparent [SecondCountableTopology M]
    (h : Skein.IsTransparent ξ p) (hE : finrank ℝ E = 3) (o : Canon.ManifoldOrientation I M)
    {L L' K : Canon.FramedLink I M} (hL : L.numComponents = 1) (hK : K.numComponents = 1)
    (hi : L.IsIsotopic L') (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K.image) :
    threadBeside o ξ p L K hd = threadBeside o ξ p L' K hd' := by
  obtain ⟨J, hJ, -, hJd⟩ := Canon.Skein.exists_isIsotopic_avoiding hE L ![K, L, L'] isOpen_univ
    (subset_univ _)
  have key := fun {N : Canon.FramedLink I M} hN hi hd hd' hdd =>
    threadBeside_eq_of_disjoint h hE (Manifold.Orientation.ofOther o) (L := J) (L' := N) (K := K)
      (hJ.numComponents_eq.symm.trans hL) hN hK hi hd hd' hdd
  rw [Manifold.Orientation.toOther_ofOther] at key
  exact (key hL (.symm _ _ hJ) (hJd 0) hd (hJd 1)).symm.trans
    (key (hi.numComponents_eq.symm.trans hL) (.trans _ _ _ (.symm _ _ hJ) hi) (hJd 0) hd' (hJd 2))

/-! ### Passing through in a ball -/

open Canon.SolidTorus Canon.Skein

/-- A strand over the first axis that is lowered in time below the centre of a ball. -/
private def strand (I : ModelWithCorners ℝ E H) (φ : EuclideanSpace ℝ (Fin 3) → M) (q : ℝ × ℝ) :
    TangentBundle I M :=
  tangentMap (𝓡 3) I φ
    ⟨levelPoint (q.2, (1 - 2 * Real.smoothTransition q.1) * bend (q.2 ^ 2)), vertical⟩

omit [I.Boundaryless] [T2Space M] in
/-- The lowered strand is a smooth family of arcs of the ball. -/
private theorem isArcFamily_strand {o : Canon.ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ) :
    Canon.IsArcFamily (φ '' modelBox) 1 (strand I φ) := by
  set h : ℝ × ℝ → ℝ := fun q => (1 - 2 * Real.smoothTransition q.1) * bend (q.2 ^ 2)
  have hs : ContDiff ℝ ∞ h :=
    (contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst))).mul
      (contDiff_bend.comp (contDiff_snd.pow 2))
  have hlt : ∀ q, |h q| < 1 := fun q => by
    rw [abs_mul, abs_of_nonneg (bend_nonneg _)]
    have h1 : |1 - 2 * Real.smoothTransition q.1| ≤ 1 :=
      abs_le.2 ⟨by linarith [Real.smoothTransition.le_one q.1],
        by linarith [Real.smoothTransition.nonneg q.1]⟩
    nlinarith [bend_le (q.2 ^ 2), bend_nonneg (q.2 ^ 2)]
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (strand I φ) :=
    (LineKink.contMDiff_framed hφ.2.1).comp
      ((contDiff_levelPoint.comp (contDiff_snd.prodMk hs)).prodMk contDiff_const).contMDiff
  refine ⟨hsm, fun s => ⟨fun x _ => isBandAt_levelPoint hφ.2.1
      (fun q => (hφ.bijective_mfderiv q).injective) (hs.comp (contDiff_const.prodMk contDiff_id)) x,
    (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
      (hsm.continuous.comp (Continuous.prodMk_right s)),
    fun x hx =>
      ⟨levelPoint (x, h (s, x)), levelPoint_mem_modelBox.2 ⟨abs_lt.2 hx, hlt (s, x)⟩, rfl⟩,
    ?_, ?_⟩, fun s x hx => ?_⟩
  · rintro x hx ⟨q, hq, e⟩
    rw [hφ.1.injective e, levelPoint_mem_modelBox] at hq
    exact hq.1.ne hx
  · exact fun x _ y _ e => congrArg Prod.fst (levelPoint_injective (hφ.1.injective e))
  · exact congrArg (fun y => LineKink.framed I φ (levelPoint (x, y), vertical)) <| by
      simp only [bend_eq_zero (show 1 / 4 ≤ x ^ 2 by nlinarith [sq_abs x]), mul_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A link consists of any one of its components and a link of the other ones. -/
private theorem exists_component_union (L : Canon.FramedLink I M) (i : Fin L.numComponents) :
    ∃ k R : Canon.FramedLink I M, k.numComponents = 1 ∧ k.support = range (L.band i) ∧
      Disjoint k.image R.image ∧ L.support = k.support ∪ R.support := by
  classical
  let κ := Fintype.equivFin {j // j ≠ i}
  refine ⟨⟨1, fun _ => L.band i,
      L.isFramedLinkBand.comp_injective (injective_of_subsingleton fun _ : Fin 1 => i)⟩,
    ⟨_, fun j => L.band (κ.symm j),
      L.isFramedLinkBand.comp_injective (Subtype.val_injective.comp κ.symm.injective)⟩,
    rfl, show (⋃ _ : Fin 1, range (L.band i)) = _ from iUnion_const _, disjoint_left.2 ?_, ?_⟩
  · rintro _ hx hy
    obtain ⟨_, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    obtain ⟨j, s, e⟩ := Canon.FramedLink.mem_image.1 hy
    exact (κ.symm j).2 (L.isFramedLinkBand.injective _ _ s t e).1
  · refine subset_antisymm (iUnion_subset fun j => ?_) (union_subset (iUnion_subset fun _ =>
      subset_iUnion (fun j => range (L.band j)) i) (iUnion_subset fun j =>
      subset_iUnion (fun j => range (L.band j)) _))
    by_cases hj : j = i
    · rw [hj]
      exact subset_union_of_subset_left (subset_iUnion (fun _ : Fin 1 => range (L.band i)) 0) _
    · refine subset_union_of_subset_right ?_ _
      refine Subset.trans ?_ (subset_iUnion (fun j => range (L.band (κ.symm j))) (κ ⟨j, hj⟩))
      rw [Equiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The colour of a union at one of its points is the colour of one of the two links there. -/
private theorem append_colour {L K : Canon.FramedLink I M} (hd : Disjoint L.image K.image)
    (P : Fin L.numComponents → ℂ[X]) (Q : Fin K.numComponents → ℂ[X])
    (i : Fin (L.numComponents + K.numComponents)) (t : ℝ) :
    (∃ j, Fin.append P Q i = P j ∧ (L.union K hd).curve i t = L.curve j t) ∨
      ∃ j, Fin.append P Q i = Q j ∧ (L.union K hd).curve i t = K.curve j t := by
  induction i using Fin.addCases with
  | left i =>
    exact .inl ⟨i, Fin.append_left .., congrArg (fun b : ℝ → TangentBundle I M => (b t).proj)
      (Fin.append_left L.band K.band i)⟩
  | right i =>
    exact .inr ⟨i, Fin.append_right .., congrArg (fun b : ℝ → TangentBundle I M => (b t).proj)
      (Fin.append_right L.band K.band i)⟩

/-- A knot beside a threaded one, with further components added that miss an open set around
both. -/
private theorem spectatorMap_threadBeside {o : Canon.ManifoldOrientation I M}
    {U : TopologicalSpace.Opens M} {R : Canon.FramedLink I M} (hU : Disjoint (U : Set M) R.image)
    {k K : Canon.FramedLink I U} (hd : Disjoint k.image K.image) {N K' : Canon.FramedLink I M}
    (hN : N.support = tangentMap I I (Subtype.val : U → M) '' k.support ∪ R.support)
    (hK : K'.support = tangentMap I I (Subtype.val : U → M) '' K.support)
    (hd' : Disjoint N.image K'.image) :
    spectatorMap o ξ hU (fun _ => X) (threadBeside (o.restrict U) ξ p k K hd) =
      threadBeside o ξ p N K' hd' := by
  refine (spectatorMap_threadEach hU (fun _ => X) (k.union K hd) _).trans
    (threadEach_eq_of_support_eq ?_ _ _ fun i j t e => ?_)
  · rw [Canon.FramedLink.support_union, Canon.FramedLink.support_union,
      Canon.FramedLink.support_map, Canon.FramedLink.support_union, image_union, hN, hK,
      union_right_comm]
  · -- the points of colour `X` lie on `N` and those of colour `p` on `K'`
    have hNi : N.image = Subtype.val '' k.image ∪ R.image := by
      simp only [Canon.FramedLink.image, hN, image_union, image_image]
      rfl
    have hKi : K'.image = Subtype.val '' K.image := by
      simp only [Canon.FramedLink.image, hK, image_image]
      rfl
    have hin : ∀ {P : Canon.FramedLink I U} c, P.curve c 0 ∈ P.image := fun c =>
      Canon.FramedLink.mem_image.2 ⟨c, 0, rfl⟩
    rcases append_colour hd' (fun _ => X) (fun _ => p) j t with ⟨b, hb, eb⟩ | ⟨b, hb, eb⟩ <;>
    rcases append_colour (disjoint_image_val hU (k.union K hd))
      (Fin.append (fun _ => X) fun _ => p) (fun _ => X) i 0 with ⟨a, ha, ea⟩ | ⟨a, ha, ea⟩
    · rcases append_colour hd (fun _ => X) (fun _ => p) a 0 with ⟨c, hc, ec⟩ | ⟨c, hc, ec⟩
      · exact ha.trans (hc.trans hb.symm)
      · refine absurd (hKi ▸ ⟨_, hin c, ?_⟩ : N.curve b t ∈ K'.image)
          (hd'.notMem_of_mem_left (Canon.FramedLink.mem_image.2 ⟨b, t, rfl⟩))
        exact (congrArg Subtype.val ec.symm).trans (ea.symm.trans (e.trans eb))
    · exact ha.trans hb.symm
    · rcases append_colour hd (fun _ => X) (fun _ => p) a 0 with ⟨c, hc, ec⟩ | ⟨c, hc, ec⟩
      · refine absurd (hNi ▸ .inl ⟨_, hin c, ?_⟩ : K'.curve b t ∈ N.image)
          (hd'.notMem_of_mem_right (Canon.FramedLink.mem_image.2 ⟨b, t, rfl⟩))
        exact (congrArg Subtype.val ec.symm).trans (ea.symm.trans (e.trans eb))
      · exact ha.trans (hc.trans hb.symm)
    · refine absurd (hNi ▸ .inr (ea.symm.trans (e.trans eb) ▸
        Canon.FramedLink.mem_image.2 ⟨a, 0, rfl⟩) : K'.curve b t ∈ N.image)
        (hd'.notMem_of_mem_right (Canon.FramedLink.mem_image.2 ⟨b, t, rfl⟩))

/-- **Transparent polynomials let links pass.**  A link may pass in a ball through a knot along
which a transparent polynomial is threaded. -/
theorem canPassThrough_of_isTransparent [SecondCountableTopology M] (h : Skein.IsTransparent ξ p)
    (hE : finrank ℝ E = 3) (o : Canon.ManifoldOrientation I M) : CanPassThrough o ξ p := by
  intro φ C L L' K hd hd' hK hφ hL hL' htop hcentre hbot
  rw [one_smul]
  -- the strands of the two links in the ball
  have hs0 : (fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, 1 * bend (x ^ 2)), vertical⟩) =
      fun x => strand I φ (0, x) := funext fun x =>
    congrArg (fun y => LineKink.framed I φ (levelPoint (x, y), vertical)) <| by simp
  have hs1 : (fun x => tangentMap (𝓡 3) I φ ⟨levelPoint (x, -1 * bend (x ^ 2)), vertical⟩) =
      fun x => strand I φ (1, x) := funext fun x =>
    congrArg (fun y => LineKink.framed I φ (levelPoint (x, y), vertical)) <| by
      simp only [Real.smoothTransition.one]; ring
  obtain ⟨hA, -, harc, -⟩ := holdsArc_of_agreesWith (σ := 1) hφ.1 (by norm_num)
    (by simpa [crossingModel] using hL) (by simpa using htop) hcentre
  obtain ⟨hA', -⟩ := holdsArc_of_agreesWith (σ := -1) hφ.1 (by norm_num)
    (by simpa [loweredModel] using hL') (by simpa using hbot) hcentre
  rw [hs0] at hA
  rw [hs1] at hA'
  -- the strand lies on one component `k` of the first link, and the others miss the ball
  obtain ⟨i, hi⟩ := Canon.FramedLink.exists_component_of_range_subset (L' := L)
    (γ := fun s => φ (levelPoint (max (-1) (min s 1), 1 * bend (max (-1) (min s 1) ^ 2))))
    (hφ.1.continuous.comp (contDiff_levelPoint.continuous.comp (by fun_prop)))
    (range_subset_iff.2 fun s => harc _ (abs_le.2 ⟨le_max_left _ _, by simp⟩))
  obtain ⟨k, R, hk, hks, hkR, hLR⟩ := exists_component_union L i
  have hstrand : ∀ x ∈ Ioo (-1 : ℝ) 1, strand I φ (0, x) ∈ k.support := fun x hx => by
    obtain ⟨j, t, e⟩ := hA.arc_mem hx
    obtain ⟨u, hu⟩ := hi ⟨x, rfl⟩
    rw [hks, ← e]
    refine ⟨t, congrFun (congrArg L.band ?_) t⟩
    refine (L.isFramedLinkBand.injective i j u t (hu.trans ?_)).1
    show φ (levelPoint (max (-1) (min x 1), 1 * bend (max (-1) (min x 1) ^ 2))) = (L.band j t).proj
    rw [e, min_eq_left hx.2.le, max_eq_right hx.1.le]
    exact congrArg Bundle.TotalSpace.proj (congrFun hs0 x)
  have hsplit : ∀ z ∈ R.support, z ∈ C \ K.support := fun z hz => by
    refine (hA.2.subset (hLR.superset (.inr hz))).resolve_right ?_
    rintro ⟨x, hx, rfl⟩
    exact hkR.notMem_of_mem_left (mem_image_of_mem _ (hstrand x hx)) (mem_image_of_mem _ hz)
  have hRbox : Disjoint R.image (φ '' modelBox) := hA.1.mono_left (image_mono hsplit)
  have hk0 : Canon.HoldsArc (φ '' modelBox) ((C \ K.support) \ R.support) 1
      (fun x => strand I φ (0, x)) k := by
    refine ⟨hA.1.mono_left (image_mono sdiff_subset), subset_antisymm (fun z hz => ?_)
      (union_subset (fun z hz => ?_) ?_)⟩
    · refine (hA.2.subset (hLR.superset (.inl hz))).imp_left fun hC => ⟨hC, fun hR => ?_⟩
      exact hkR.notMem_of_mem_left (mem_image_of_mem _ hz) (mem_image_of_mem _ hR)
    · exact (hLR.subset (hA.2.superset (.inl hz.1))).resolve_right hz.2
    · rintro _ ⟨x, hx, rfl⟩
      exact hstrand x hx
  -- lower it beside the other components
  obtain ⟨Φ, hΦ, hΦs⟩ := (isArcFamily_strand hφ).exists_isSmoothFamily hk0
  have hLR' : L'.support = (hΦ.member 1).support ∪ R.support := by
    rw [hA'.2, (hΦs 1).2, union_right_comm, sdiff_union_of_subset hsplit]
  let U : TopologicalSpace.Opens M := ⟨R.imageᶜ, R.isCompact_image.isClosed.isOpen_compl⟩
  have hU : Disjoint (U : Set M) R.image := disjoint_compl_left
  have hr : ∀ s, (hΦ.member s).image ⊆ U := fun s => by
    rintro _ ⟨z, hz, rfl⟩ hzR
    rcases (hΦs s).2.subset hz with hz | ⟨x, hx, rfl⟩
    · exact hkR.notMem_of_mem_left (mem_image_of_mem _ (hk0.2.superset (.inl hz))) hzR
    · exact hRbox.notMem_of_mem_left hzR (((isArcFamily_strand hφ).isArc s).mem x hx)
  have hko : k.support = (hΦ.member 0).support := hk0.2.trans (hΦs 0).2.symm
  obtain ⟨k₀, hk₀⟩ := (hΦ.member 0).exists_map_subtypeVal_eq U (hr 0)
  obtain ⟨k₁, hk₁⟩ := (hΦ.member 1).exists_map_subtypeVal_eq U (hr 1)
  obtain ⟨K₀, hK₀⟩ := K.exists_map_subtypeVal_eq U fun x hx hxR => hd.notMem_of_mem_right hx
    (image_mono (subset_union_right.trans hLR.superset) hxR)
  have hU' := o.isOrientationPreserving_restrict U
  replace hk₀ := hk₀ Subtype.val_injective hU'.injective_mfderiv
  replace hk₁ := hk₁ Subtype.val_injective hU'.injective_mfderiv
  replace hK₀ := hK₀ Subtype.val_injective hU'.injective_mfderiv
  have hsupp : ∀ {P : Canon.FramedLink I U} {Q : Canon.FramedLink I M},
      P.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hU'.injective_mfderiv = Q →
      Q.support = tangentMap I I (Subtype.val : U → M) '' P.support := by
    rintro P _ rfl
    exact P.support_map ..
  have hdis : ∀ {P : Canon.FramedLink I U} {Q N : Canon.FramedLink I M},
      P.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hU'.injective_mfderiv = Q →
      Q.support ⊆ N.support → Disjoint N.image K.image → Disjoint P.image K₀.image := by
    rintro P _ N rfl hPN hN
    rw [← disjoint_image_iff Subtype.val_injective,
      ← P.image_map contMDiff_subtype_val Subtype.val_injective hU'.injective_mfderiv,
      ← K₀.image_map contMDiff_subtype_val Subtype.val_injective hU'.injective_mfderiv, hK₀]
    exact hN.mono_left (image_mono hPN)
  have hk₀1 : k₀.numComponents = 1 := (congrArg Canon.FramedLink.numComponents hk₀).trans hk
  have hK₀1 : K₀.numComponents = 1 := (congrArg Canon.FramedLink.numComponents hK₀).trans hK
  have : Nonempty U := ⟨(k₀.band ⟨0, hk₀1 ▸ one_pos⟩ 0).proj⟩
  have hiso : k₀.IsIsotopic k₁ := Canon.FramedLink.isIsotopic_of_family_in_range
    contMDiff_subtype_val Subtype.val_injective (fun q => (hU' q).bijective) hΦ
    (fun i q => ⟨⟨_, hr q.1 ((hΦ.member q.1).proj_band_mem_image i q.2)⟩, rfl⟩)
    (hsupp hk₀).symm (hsupp hk₁).symm
  have h₀ := hdis hk₀ (hko ▸ subset_union_left.trans hLR.superset) hd
  have h₁ := hdis hk₁ (subset_union_left.trans hLR'.superset) hd'
  rw [← spectatorMap_threadBeside hU h₀ (hLR.trans (by rw [hko, hsupp hk₀])) (hsupp hK₀) hd,
    ← spectatorMap_threadBeside hU h₁ (hLR'.trans (by rw [hsupp hk₁])) (hsupp hK₀) hd',
    threadBeside_eq_of_isTransparent h hE (o.restrict U) hk₀1 hK₀1 hiso h₀ h₁]

/-- The reverse in a manifold over a model without boundary. -/
private theorem threadFamily_eq_of_canPassThrough [SecondCountableTopology M]
    (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M) (h : CanPassThrough o.toOther ξ p)
    {b : Fin 3 → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) {L₁ L₂ : Skein.FramedLink I M}
    (h₁ : (L₁ : Set M) = Skein.bandSet fun _ : Fin 1 => b 1)
    (h₂ : (L₂ : Set M) = Skein.bandSet fun _ : Fin 1 => b 2) (hi : L₁.IsotopicB L₂) :
    Skein.threadFamily o ξ ![p, X] ![b 0, b 1] = Skein.threadFamily o ξ ![p, X] ![b 0, b 2] := by
  obtain ⟨Φ, -, hΦ⟩ := threadEach_eq_threadFamily o hE ℂ ξ
  have hb' : ∀ i, Skein.IsBandFamily I fun _ : Fin 1 => b i := fun i =>
    hb.reindex (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  let K : Fin 3 → Canon.FramedLink I M := fun i => Canon.bandCoreLink (hb' i)
  have hK : ∀ i, Along (b i) (K i) := fun i => ⟨rfl, fun _ t => ⟨1, one_pos, rfl⟩⟩
  have hd : ∀ {i}, i ≠ 0 → Disjoint (K i).image (K 0).image := fun {i} hi =>
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨_, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
      obtain ⟨_, s, e⟩ := Canon.FramedLink.mem_image.1 hx'
      exact hi (hb.2.2.2.1 0 i s 0 t 0 (by simp) (by simp) e).1.symm
  have hiso : (K 1).IsIsotopic (K 2) := ((isIsotopic_iff_isotopicB o hE).2.2 _ _ L₁ L₂
    (h₁ ▸ (hK 1).isThickening (hb' 1)) (h₂ ▸ (hK 2).isThickening (hb' 2))).2 hi
  rw [← map_threadBeside hΦ (hd (i := 1) (by decide)) (isBandFamily_pair hb (by decide)) (hK 0)
      (hK 1),
    ← map_threadBeside hΦ (hd (i := 2) (by decide)) (isBandFamily_pair hb (by decide)) (hK 0)
      (hK 2),
    h.threadBeside_eq_of_isIsotopic hE hiso (K 0) rfl (hd (by decide)) (hd (by decide))]

/-- **Transparent polynomials.**  A complex polynomial `p` is transparent at `ξ` in the published
sense exactly when, in every oriented three-manifold over a model without boundary, a framed link
may pass in a ball through a knot along which `p` is threaded without changing the skein: the
condition `Canon.SkeinModule.CanPassThrough` with the factor one. -/
theorem isTransparent_iff_canPassThrough (ξ : ℂˣ) (p : ℂ[X]) :
    Skein.IsTransparent ξ p ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        [SecondCountableTopology M] (o : Canon.ManifoldOrientation I M),
        finrank ℝ E = 3 → CanPassThrough o ξ p := by
  refine ⟨fun h E _ _ _ H _ I _ M _ _ _ _ _ o hE => canPassThrough_of_isTransparent h hE o, ?_⟩
  intro h E _ _ H _ I M _ _ _ _ _ o b L₁ L₂ hE hb h₁ h₂ hi
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- the interior, charted over the vector space
  let U := Skein.interiorSubset I M
  have : BoundarylessManifold I U := Skein.boundarylessManifold_interiorSubset
  let e := Manifold.OverVectorSpace.diffeomorph I U ∞
  let oN := Manifold.OverVectorSpace.orientation (o.restrictOpens U)
  have he : (o.restrictOpens U).Preserves oN e := Manifold.OverVectorSpace.preserves_equiv _
  have : T2Space (Manifold.OverVectorSpace I U) := e.toHomeomorph.t2Space
  have : SecondCountableTopology (Manifold.OverVectorSpace I U) :=
    e.toHomeomorph.secondCountableTopology
  obtain ⟨b', hb', hbb⟩ := hb.exists_opens (U := U) fun i s t ht => hb.2.2.2.2 i s t ht
  have hL : ∀ i, Subtype.val '' Skein.bandSet (fun _ : Fin 1 => b' i) =
      Skein.bandSet fun _ : Fin 1 => b i := fun i =>
    Skein.image_val_bandSet fun _ s t ht => hbb i s t ht
  let K : Fin 3 → Skein.FramedLink I U := fun i => ⟨Skein.bandSet fun _ : Fin 1 => b' i, _, _,
    hb'.reindex (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _), rfl⟩
  have hK : (K 1).IsotopicB (K 2) := hi.of_interior_subset subset_rfl _ _ ((hL 1).trans h₁.symm)
    ((hL 2).trans h₂.symm)
  have hKe : ∀ i, (((K i).map e : Skein.FramedLink 𝓘(ℝ, E) (Manifold.OverVectorSpace I U)) :
      Set (Manifold.OverVectorSpace I U)) =
        Skein.bandSet fun _ : Fin 1 => fun q => e (b' i q) := fun i => by
    rw [Skein.FramedLink.coe_map e.contMDiff e.injective he]
    ext x
    constructor
    · rintro ⟨_, ⟨j, s, t, ht, rfl⟩, rfl⟩
      exact ⟨j, s, t, ht, rfl⟩
    · rintro ⟨j, s, t, ht, rfl⟩
      exact ⟨_, ⟨j, s, t, ht, rfl⟩, rfl⟩
  have hc := hb'.comp_of_preserves e.contMDiff e.injective he
  have key := threadFamily_eq_of_canPassThrough (p := p) (ξ := ξ) hE oN
    (h E E 𝓘(ℝ, E) (Manifold.OverVectorSpace I U) oN.toOther hE) hc (hKe 1) (hKe 2)
    (hK.map e.contMDiff e.injective he)
  -- and back
  have push : ∀ i ≠ 0, Skein.SkeinModule.map (o.restrictOpens U) o ℂ ξ Subtype.val
      (Skein.SkeinModule.map oN (o.restrictOpens U) ℂ ξ e.symm
        (Skein.threadFamily oN ξ ![p, X] ![fun q => e (b' 0 q), fun q => e (b' i q)])) =
      Skein.threadFamily o ξ ![p, X] ![b 0, b i] := fun i hi => by
    rw [Skein.SkeinModule.map_thread_comp e.symm.contMDiff e.symm.injective he.diffeomorph_symm _
        (isBandFamily_pair hc hi),
      Skein.SkeinModule.map_thread_comp contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U) _ ?_]
    · refine Skein.KCF.thread_congr_of_eqOn (fun j s t ht => ?_) _
      fin_cases j
      · exact (congrArg Subtype.val (e.symm_apply_apply _)).trans (hbb 0 s t ht)
      · exact (congrArg Subtype.val (e.symm_apply_apply _)).trans (hbb i s t ht)
    · exact (isBandFamily_pair hc hi).comp_of_preserves e.symm.contMDiff e.symm.injective
        he.diffeomorph_symm
  exact (push 1 (by decide)).symm.trans ((congrArg _ (congrArg _ key)).trans (push 2 (by decide)))

end Published3.Links
