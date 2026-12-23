/-
A compressing disc for a closed surface of positive genus in three-space.
-/
import Canon.Lemmas.Analysis.CircleReparametrisation
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Knot.LevelCircle
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold3.DiscPush
import Canon.Lemmas.Manifold3.EssentialLevel
import Canon.Lemmas.Manifold3.SurfaceDiscs
import Canon.Lemmas.Surface.DiscType

/-!
# A compressing disc of a closed surface of three-space

In Morse position a closed surface of positive genus has on some regular level a circle that bounds
no disc on the surface and whose cell in the level plane has no other such circle.  The circles in
the cell bound discs on the surface; one of these discs which contains the fewest of the circles
contains none, and the cell is pushed across it.  When no circle is left the cell has become a
compressing disc.

## Main results

* `Manifold3.IsMorsePosition.exists_isCompressingDisc`: the disc in Morse position.
* `Manifold3.IsSmoothSurface.exists_isCompressingDisc`: every closed surface of positive genus in
  three-space is compressible.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Jordan

/-- A Jordan curve on a Jordan curve is the whole curve. -/
theorem IsJordanCurve.eq_of_subset {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
    (h : K ⊆ J) : K = J := by
  by_contra hne
  obtain ⟨z, hzJ, hzK⟩ : ∃ z ∈ J, z ∉ K := by
    by_contra! hc
    exact hne (h.antisymm hc)
  obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
  obtain ⟨δ, hδ, hδi, rfl⟩ := hK
  have hin : ∀ {t : Set ℂ}, t ⊆ range γ → IsPreconnected (inside (range γ) ∪ t) := fun {t} ht =>
    (isConnected_inside_range hγ hγi).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (ht.trans ((frontier_inside_range hγ hγi).ge.trans
        frontier_subset_closure)))
  have hout : IsPreconnected (outside (range γ) ∪ {z}) :=
    (isConnected_outside_range hγ).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 (frontier_subset_closure
        ((frontier_outside_range hγ hγi).ge hzJ))))
  have hi : inside (range γ) ⊆ (range δ)ᶜ := fun y hy hyK =>
    (disjoint_inside _).le_bot ⟨hy, h hyK⟩
  have ho : outside (range γ) ⊆ (range δ)ᶜ := fun y hy hyK =>
    (disjoint_outside _).le_bot ⟨hy, h hyK⟩
  refine not_isPreconnected_compl_range hδ hδi (isPreconnected_of_forall z fun y hy => ?_)
  by_cases hyJ : y ∈ range γ
  · exact ⟨inside (range γ) ∪ {z, y}, union_subset hi (insert_subset_iff.2 ⟨hzK,
      singleton_subset_iff.2 hy⟩), Or.inr (mem_insert _ _), Or.inr (mem_insert_of_mem _ rfl),
      hin (insert_subset_iff.2 ⟨hzJ, singleton_subset_iff.2 hyJ⟩)⟩
  rcases mem_inside_or_mem_outside hyJ with hy' | hy'
  · exact ⟨inside (range γ) ∪ {z}, union_subset hi (singleton_subset_iff.2 hzK), Or.inr rfl,
      Or.inl hy', hin (singleton_subset_iff.2 hzJ)⟩
  · exact ⟨outside (range γ) ∪ {z}, union_subset ho (singleton_subset_iff.2 hzK), Or.inr rfl,
      Or.inl hy', hout⟩

end Jordan

namespace Manifold3

open Knot (levelPoint planeCoord complexPlaneInclL)

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}

/-- Maps agreeing on the unit circle have the same derivative along it. -/
theorem fderiv_tangent_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℂ → E}
    {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) (hf : DifferentiableAt ℝ f u)
    (hg : DifferentiableAt ℝ g u) (h : EqOn f g (sphere 0 1)) :
    fderiv ℝ f u (Complex.I * u) = fderiv ℝ g u (Complex.I * u) := by
  set e : ℝ → ℂ := fun s => u * Complex.exp ((s : ℂ) * Complex.I)
  have he0 : e 0 = u := by simp [e]
  have hed : HasDerivAt e (Complex.I * u) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul u
    simpa [e, mul_comm] using h
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hed he0.symm
  have h2 := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hed he0.symm
  have he : f ∘ e = g ∘ e := funext fun s => h (show e s ∈ sphere (0 : ℂ) 1 by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 hu,
      Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [he] at h1
  exact h1.unique h2

/-- The inclusion of the horizontal plane is injective. -/
theorem injective_complexPlaneInclL : Injective complexPlaneInclL := fun a b h => by
  have := congrArg Knot.complexPlaneProj h
  simpa [Knot.complexPlaneInclL_apply, Knot.complexPlaneIncl, Knot.complexPlaneProj,
    Complex.ext_iff] using this

/-- The derivative of a planar map put in a level plane. -/
theorem fderiv_levelPoint_comp {β : ℂ → ℂ} {u : ℂ} (hβ : DifferentiableAt ℝ β u) (v : ℂ) :
    fderiv ℝ (levelPoint c ∘ β) u v = complexPlaneInclL (fderiv ℝ β u v) := by
  rw [((Knot.hasFDerivAt_levelPoint c (β u)).comp u hβ.hasFDerivAt).fderiv]
  rfl

/-- At a regular point a disc of the surface and a disc of the level plane with the same rim are
transverse. -/
theorem fderiv_notMem_range {α : ℂ → EuclideanSpace ℝ (Fin 3)} {β : ℂ → ℂ} {u : ℂ}
    (hu : u ∈ sphere (0 : ℂ) 1) (hreg : IsHeightRegular S (α u)) (hα : ContDiffAt ℝ ∞ α u)
    (hαd : Injective (fderiv ℝ α u)) (hαS : ∀ᶠ w in 𝓝 u, α w ∈ S)
    (hβ : DifferentiableAt ℝ β u) (hβd : Injective (fderiv ℝ β u))
    (heq : EqOn α (levelPoint c ∘ β) (sphere 0 1)) :
    fderiv ℝ (levelPoint c ∘ β) u u ∉ range (fderiv ℝ α u) := by
  rintro ⟨w, hw⟩
  have hαd' := hα.differentiableAt (by simp)
  have ht : fderiv ℝ α u (Complex.I * u) = complexPlaneInclL (fderiv ℝ β u (Complex.I * u)) := by
    rw [← fderiv_levelPoint_comp (c := c) hβ]
    exact fderiv_tangent_eq hu hαd'
      (((Knot.hasFDerivAt_levelPoint c (β u)).comp u hβ.hasFDerivAt).differentiableAt) heq
  rw [fderiv_levelPoint_comp hβ] at hw
  set L := (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
    (fderiv ℝ α u)
  have hd : fderiv ℝ (fun z => α z 0) u = L :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp u
      hαd'.hasFDerivAt).fderiv
  refine hreg α u hα hαd hαS rfl ?_
  rw [hd]
  have h0 : ∀ a, complexPlaneInclL a 0 = 0 := fun a => by
    simp [Knot.complexPlaneInclL_apply, Knot.complexPlaneIncl]
  have hLw : L w = 0 := by simp [L, hw, h0]
  have hLt : L (Complex.I * u) = 0 := by simp [L, ht, h0]
  -- coordinates in the basis `u`, `I * u`
  have hco : ∀ z : ℂ, z = (z * (starRingEnd ℂ) u).re • u +
      (z * (starRingEnd ℂ) u).im • (Complex.I * u) := fun z => by
    have h1 : (starRingEnd ℂ) u * u = 1 := by
      rw [mul_comm, Complex.mul_conj', mem_sphere_zero_iff_norm.1 hu]
      simp
    calc z = z * (starRingEnd ℂ) u * u := by rw [mul_assoc, h1, mul_one]
      _ = _ := by
        conv_lhs => rw [← Complex.re_add_im (z * (starRingEnd ℂ) u)]
        simp only [Complex.real_smul]
        ring
  have ha : (w * (starRingEnd ℂ) u).re ≠ 0 := fun ha => by
    rw [hco w, ha, zero_smul, zero_add, map_smul, ht, ← map_smul, ← map_smul] at hw
    have h1 : (w * (starRingEnd ℂ) u).im • (Complex.I * u) = u :=
      hβd (injective_complexPlaneInclL hw)
    have h2 : (((w * (starRingEnd ℂ) u).im : ℂ) * Complex.I - 1) * u = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero, mul_assoc, ← Complex.real_smul]
      exact h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simpa using congrArg Complex.re h3
    · simp [h3] at hu
  have hLu : L u = 0 := by
    rw [hco w, map_add, map_smul, map_smul, hLt, smul_zero, add_zero, smul_eq_mul] at hLw
    exact (mul_eq_zero.1 hLw).resolve_left ha
  refine ContinuousLinearMap.ext fun z => ?_
  rw [hco z, map_add, map_smul, map_smul, hLu, hLt]
  simp

/-- `α` embeds the open set `O` around the closed unit disc onto an open part of `S`, and carries
the unit circle onto the plane set `K` put at height `c`. -/
structure IsLevelBoundDisc (S : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) (K : Set ℂ)
    (α : ℂ → EuclideanSpace ℝ (Fin 3)) (O : Set ℂ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen O
  /-- It contains the closed disc. -/
  closedBall_subset : closedBall 0 1 ⊆ O
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ α O
  /-- It is injective. -/
  injOn : InjOn α O
  /-- It is an immersion. -/
  injective_fderiv : ∀ z ∈ O, Injective (fderiv ℝ α z)
  /-- Images of open sets are open in the surface. -/
  exists_image_eq : ∀ W ⊆ O, IsOpen W → ∃ V, IsOpen V ∧ α '' W = V ∩ S
  /-- The rim. -/
  image_sphere : α '' sphere 0 1 = levelPoint c '' K

/-- Disc and domain go into the surface. -/
theorem IsLevelBoundDisc.mem {K : Set ℂ} {α : ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set ℂ}
    (h : IsLevelBoundDisc S c K α O) {z : ℂ} (hz : z ∈ O) : α z ∈ S := by
  obtain ⟨V, -, hV⟩ := h.exists_image_eq O subset_rfl h.isOpen
  exact (hV.subset (mem_image_of_mem α hz)).2

/-- The smooth circle `L` of the level lies in the open disc of `α` as soon as it meets the closed
disc and misses the rim; it is then the image of a Jordan curve of the open disc. -/
theorem IsLevelBoundDisc.exists_curve {K L : Set ℂ} {α : ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set ℂ}
    (h : IsLevelBoundDisc S c K α O) (hL : Jordan.IsJordanCurve L)
    (hLS : L ⊆ levelPoint c ⁻¹' S) (hd : Disjoint L K)
    (hmeet : (levelPoint c '' L ∩ α '' closedBall 0 1).Nonempty) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Injective γ ∧ range γ ⊆ ball 0 1 ∧
      α '' range γ = levelPoint c '' L := by
  obtain ⟨δ, hδ, hδi, rfl⟩ := hL
  have hcD : IsCompact (α '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (h.contDiffOn.continuousOn.mono h.closedBall_subset)
  obtain ⟨V, hV, hVb⟩ := h.exists_image_eq (ball 0 1)
    (ball_subset_closedBall.trans h.closedBall_subset) isOpen_ball
  have hne : ∀ ζ, levelPoint c (δ ζ) ∈ α '' closedBall 0 1 →
      levelPoint c (δ ζ) ∈ α '' ball 0 1 := by
    rintro ζ ⟨z, hz, hzζ⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact ⟨z, mem_ball_zero_iff.2 hlt, hzζ⟩
    · exfalso
      obtain ⟨k, hk, hkζ⟩ := h.image_sphere.subset ⟨z, mem_sphere_zero_iff_norm.2 heq, rfl⟩
      rw [hzζ] at hkζ
      exact hd.le_bot ⟨mem_range_self ζ, Knot.levelPoint_injective c hkζ ▸ hk⟩
  set A := (fun ζ => levelPoint c (δ ζ)) ⁻¹' (α '' closedBall 0 1)
  have hA : A = univ := by
    refine IsClopen.eq_univ ⟨hcD.isClosed.preimage ((Knot.continuous_levelPoint c).comp hδ), ?_⟩ ?_
    · rw [show A = (fun ζ => levelPoint c (δ ζ)) ⁻¹' V from Subset.antisymm
        (fun ζ hζ => (hVb.subset (hne ζ hζ)).1)
        (fun ζ hζ => image_mono ball_subset_closedBall
          (hVb.superset ⟨hζ, hLS (mem_range_self ζ)⟩))]
      exact hV.preimage ((Knot.continuous_levelPoint c).comp hδ)
    · obtain ⟨_, ⟨_, ⟨ζ, rfl⟩, rfl⟩, hp⟩ := hmeet
      exact ⟨ζ, hp⟩
  have hmem : ∀ ζ, levelPoint c (δ ζ) ∈ α '' ball 0 1 := fun ζ =>
    hne ζ (show ζ ∈ A from hA.symm ▸ mem_univ ζ)
  have hinv := Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1)
    (h.contDiffOn.continuousOn.mono h.closedBall_subset) (h.injOn.mono h.closedBall_subset)
  set γ : Circle → ℂ := fun ζ => invFunOn α (closedBall 0 1) (levelPoint c (δ ζ))
  have hγeq : ∀ ζ, α (γ ζ) = levelPoint c (δ ζ) := fun ζ =>
    invFunOn_eq (image_mono ball_subset_closedBall (hmem ζ))
  refine ⟨γ, hinv.comp_continuous ((Knot.continuous_levelPoint c).comp hδ)
    fun ζ => image_mono ball_subset_closedBall (hmem ζ),
    fun a b hab => hδi (Knot.levelPoint_injective c (by rw [← hγeq, ← hγeq, hab])), ?_, ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    obtain ⟨z, hz, hzζ⟩ := hmem ζ
    have hγz : γ ζ = z := h.injOn
      (h.closedBall_subset (invFunOn_mem (image_mono ball_subset_closedBall (hmem ζ))))
      (h.closedBall_subset (ball_subset_closedBall hz)) ((hγeq ζ).trans hzζ.symm)
    exact hγz ▸ hz
  · rw [← range_comp, ← range_comp]
    exact congrArg range (funext hγeq)

/-- A level circle that meets the closed disc of `α` but not its rim bounds a disc on the
surface. -/
theorem IsLevelBoundDisc.boundsDisk {K L : Set ℂ} {α : ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set ℂ}
    (h : IsLevelBoundDisc S c K α O) (hL : Jordan.IsJordanCurve L)
    (hLS : L ⊆ levelPoint c ⁻¹' S) (hd : Disjoint L K)
    (hmeet : (levelPoint c '' L ∩ α '' closedBall 0 1).Nonempty) :
    Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' (levelPoint c '' L)) := by
  obtain ⟨γ, hγ, hγi, hγb, himg⟩ := h.exists_curve hL hLS hd hmeet
  obtain ⟨e, he, hes, her⟩ := Jordan.exists_isEmbedding_closedBall hγ hγi
  have hcell : ∀ z, e z ∈ O := fun z => by
    rcases her.subset (mem_range_self z) with hz | hz
    · by_contra hzO
      have hzb : e z ∉ ball (0 : ℂ) 1 := fun hb =>
        hzO (h.closedBall_subset (ball_subset_closedBall hb))
      exact (Jordan.disjoint_inside_outside _).le_bot
        ⟨hz, Jordan.compl_ball_subset_outside (isCompact_range hγ) hγb hzb⟩
    · exact h.closedBall_subset (ball_subset_closedBall (hγb hz))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun z => ⟨α (e z), h.mem (hcell z)⟩, (Continuous.isClosedEmbedding
    ((h.contDiffOn.continuousOn.comp_continuous he.continuous hcell).subtype_mk _)
    fun a b hab => he.injective (h.injOn (hcell a) (hcell b)
      (congrArg Subtype.val hab))).isEmbedding, ?_⟩
  rw [← himg, ← hes]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, mem_image_of_mem e hz, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    exact ⟨z, hz, Subtype.ext hzx⟩

/-- A smaller disc: a regular level circle in the open disc of `α`, alone in an open set, bounds a
disc inside it which does not meet the circle in its open part. -/
theorem IsLevelBoundDisc.exists_smaller {K L : Set ℂ} {α : ℂ → EuclideanSpace ℝ (Fin 3)}
    {O : Set ℂ} (h : IsLevelBoundDisc S c K α O) (hL : Jordan.IsJordanCurve L)
    (hLS : L ⊆ levelPoint c ⁻¹' S) (hd : Disjoint L K)
    (hreg : ∀ z, levelPoint c z ∈ S → IsHeightRegular S (levelPoint c z))
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hLV : levelPoint c '' L ⊆ V)
    (honly : ∀ z, levelPoint c z ∈ S → levelPoint c z ∈ V → z ∈ L)
    (hmeet : (levelPoint c '' L ∩ α '' ball 0 1).Nonempty) :
    ∃ α' O', IsLevelBoundDisc S c L α' O' ∧ α' '' ball 0 1 ⊆ α '' ball 0 1 ∧
      Disjoint (levelPoint c '' L) (α' '' ball 0 1) := by
  obtain ⟨γ, hγ, hγi, hγb, himg⟩ := h.exists_curve hL hLS hd
    (hmeet.mono (inter_subset_inter_right _ (image_mono ball_subset_closedBall)))
  have hbO : ball (0 : ℂ) 1 ⊆ O := ball_subset_closedBall.trans h.closedBall_subset
  have hsm : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p := by
    intro p hp
    have hN : IsOpen (ball (0 : ℂ) 1 ∩ α ⁻¹' V) :=
      (h.contDiffOn.continuousOn.mono hbO).isOpen_inter_preimage isOpen_ball hV
    have hpz : ∀ {q}, q ∈ range γ → ∃ z ∈ L, levelPoint c z = α q := fun {q} hq =>
      himg.subset (mem_image_of_mem α hq)
    obtain ⟨z, hz, hzp⟩ := hpz hp
    refine ⟨ball 0 1 ∩ α ⁻¹' V, fun w => α w 0 - c, hN,
      ⟨hγb hp, hLV ⟨z, hz, hzp⟩⟩, ?_, ?_, ?_⟩
    · exact (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
        ).comp_contDiffOn (h.contDiffOn.mono (inter_subset_left.trans hbO))).sub contDiffOn_const
    · rw [fderiv_sub_const]
      have hr := hreg z (hLS hz)
      rw [hzp] at hr
      exact hr α p (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hbO (hγb hp))))
        (h.injective_fderiv p (hbO (hγb hp)))
        (eventually_of_mem (h.isOpen.mem_nhds (hbO (hγb hp))) fun w hw => h.mem hw) rfl
    · ext w
      constructor
      · rintro ⟨hw, hwN⟩
        obtain ⟨z', -, hz'⟩ := hpz hw
        refine ⟨show α w 0 - c = 0 from ?_, hwN⟩
        rw [← hz', Knot.levelPoint_apply_zero, sub_self]
      · rintro ⟨hw : α w 0 - c = 0, hwN⟩
        have hlp : levelPoint c (planeCoord (α w)) = α w := by
          rw [← show α w 0 = c by linarith]
          exact Knot.levelPoint_planeCoord _
        have hwS := h.mem (hbO hwN.1)
        have hwV : α w ∈ V := hwN.2
        rw [← hlp] at hwS hwV
        obtain ⟨q, hq, hqw⟩ := himg.superset ⟨_, honly _ hwS hwV, rfl⟩
        rw [hlp] at hqw
        exact ⟨h.injOn (hbO (hγb hq)) (hbO hwN.1) hqw ▸ hq, hwN⟩
  obtain ⟨β, Oβ, hβ, hOβ, hβO, hβi, hβd, hβs, hβb, hβc⟩ :=
    PlaneCurve.exists_smoothDisc hγ hγi hsm
  have hcell : Jordan.cell (range γ) ⊆ ball 0 1 := by
    rintro y (hy | hy)
    · by_contra hyb
      exact (Jordan.disjoint_inside_outside _).le_bot
        ⟨hy, Jordan.compl_ball_subset_outside (isCompact_range hγ) hγb hyb⟩
    · exact hγb hy
  set O' := Oβ ∩ β ⁻¹' ball 0 1
  have hO' : IsOpen O' := hOβ.inter (isOpen_ball.preimage hβ.continuous)
  have hmaps : MapsTo β O' O := fun w hw => hbO hw.2
  refine ⟨α ∘ β, O', ⟨hO', fun w hw => ⟨hβO hw, hcell (hβc.subset (mem_image_of_mem β hw))⟩,
    h.contDiffOn.comp hβ.contDiffOn hmaps, h.injOn.comp (hβi.mono inter_subset_left) hmaps,
    fun w hw => ?_, fun W hW hWo => ?_, ?_⟩, ?_, ?_⟩
  · rw [fderiv_comp w ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hmaps hw))).differentiableAt
      (by simp)) (hβ.differentiable (by simp) w)]
    exact (h.injective_fderiv _ (hmaps hw)).comp (hβd w hw.1)
  · rw [image_comp]
    refine h.exists_image_eq (β '' W) (image_subset_iff.2 fun w hw => hmaps (hW hw)) ?_
    exact Complex.isOpen_image_of_continuousOn_of_injOn hWo hβ.continuous.continuousOn
      (hβi.mono (hW.trans inter_subset_left))
  · rw [image_comp, hβs, himg]
  · rw [image_comp, hβb]
    exact image_mono ((Jordan.inside_subset_cell _).trans hcell)
  · rw [image_comp, hβb, ← himg]
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact (Jordan.disjoint_inside _).le_bot ⟨hb, h.injOn (hbO (hcell (Or.inl hb))) (hbO (hγb ha)) hba ▸ ha⟩

/-- A disc of the level plane can be parametrised to have the same rim as a disc of the surface
bounded by the same circle. -/
theorem IsLevelBoundDisc.exists_matching {K : Set ℂ} {α : ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set ℂ}
    (h : IsLevelBoundDisc S c K α O) {β₀ : ℂ → ℂ} {Oβ : Set ℂ} (hβ : ContDiff ℝ ∞ β₀)
    (hOβ : IsOpen Oβ) (hβO : closedBall 0 1 ⊆ Oβ) (hβi : InjOn β₀ Oβ)
    (hβd : ∀ z ∈ Oβ, Injective (fderiv ℝ β₀ z)) (hβs : β₀ '' sphere 0 1 = K) :
    ∃ β O', ContDiff ℝ ∞ β ∧ IsOpen O' ∧ closedBall 0 1 ⊆ O' ∧ InjOn β O' ∧
      (∀ z ∈ O', Injective (fderiv ℝ β z)) ∧ EqOn α (levelPoint c ∘ β) (sphere 0 1) ∧
      β '' closedBall 0 1 = Jordan.cell K := by
  obtain ⟨hopen, hinvs⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hOβ hβ.contDiffOn hβi
    fun x hx => ⟨hβd x hx,
      LinearMap.injective_iff_surjective (f := (fderiv ℝ β₀ x).toLinearMap).1 (hβd x hx)⟩
  set g := invFunOn β₀ Oβ
  have hg : ∀ z ∈ sphere (0 : ℂ) 1,
      levelPoint c (β₀ (g (planeCoord (α z)))) = α z ∧ g (planeCoord (α z)) ∈ sphere (0 : ℂ) 1 ∧
        planeCoord (α z) ∈ β₀ '' Oβ := by
    intro z hz
    obtain ⟨k, hk, hkz⟩ := h.image_sphere.subset (mem_image_of_mem α hz)
    obtain ⟨w, hw, rfl⟩ := hβs.superset hk
    rw [← hkz, Knot.planeCoord_levelPoint]
    have hwO := hβO (sphere_subset_closedBall hw)
    have : g (β₀ w) = w := hβi.leftInvOn_invFunOn hwO
    rw [this]
    exact ⟨rfl, hw, w, hwO, rfl⟩
  set γ : ℝ → ℂ := fun t => g (planeCoord (α (Complex.exp (t * Complex.I))))
  have hexp : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hed : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.I * Complex.exp (t * Complex.I)) t := fun t => by
    have h := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp)
    simpa [mul_comm] using h
  have hec : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hpc : ContDiff ℝ ∞ planeCoord := by
    rw [show planeCoord = Knot.complexPlaneProjL from
      funext fun p => (Knot.complexPlaneProjL_apply p).symm]
    exact Knot.complexPlaneProjL.contDiff
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := g) t (hinvs.contDiffAt (hopen.mem_nhds (hg _ (hexp t)).2.2))
      (hpc.contDiffAt.comp t ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds
        (h.closedBall_subset (sphere_subset_closedBall (hexp t))))).comp t hec.contDiffAt))
  have hrel : ∀ t : ℝ, levelPoint c (β₀ (γ t)) = α (Complex.exp (t * Complex.I)) :=
    fun t => (hg _ (hexp t)).1
  obtain ⟨hh, hhs, hhi, hhn, hhd, hhe, -⟩ := Complex.exists_reparametrisation hγs
    (fun t => mem_sphere_zero_iff_norm.1 (hg _ (hexp t)).2.1)
    (fun t => by
      simp only [γ]
      rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic])
    (fun s t hst => by
      have heq : α (Complex.exp (s * Complex.I)) = α (Complex.exp (t * Complex.I)) := by
        rw [← hrel, ← hrel, hst]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h.injOn
        (h.closedBall_subset (sphere_subset_closedBall (hexp s)))
        (h.closedBall_subset (sphere_subset_closedBall (hexp t))) heq)
      refine ⟨k, ?_⟩
      have h5 := congrArg Complex.im hk
      simp at h5
      linarith)
    fun t ht => by
      have h1 : HasDerivAt γ (deriv γ t) t := (hγs.differentiable (by simp) t).hasDerivAt
      have h2 := ((Knot.hasFDerivAt_levelPoint c (β₀ (γ t))).comp (γ t)
        (hβ.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t h1
      rw [ht, map_zero] at h2
      have h3 : HasDerivAt (fun s : ℝ => α (Complex.exp (s * Complex.I)))
          (fderiv ℝ α (Complex.exp (t * Complex.I))
            (Complex.I * Complex.exp (t * Complex.I))) t :=
        HasFDerivAt.comp_hasDerivAt (l := α) (𝕜 := ℝ) t
          ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.closedBall_subset
            (sphere_subset_closedBall (hexp t))))).differentiableAt (by simp)).hasFDerivAt (hed t)
      have h4 := h3.unique (h2.congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hrel s).symm))
      have h5 := h.injective_fderiv _ (h.closedBall_subset (sphere_subset_closedBall (hexp t)))
        (h4.trans (map_zero _).symm)
      simp at h5
  set β := β₀ ∘ hh
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, hh z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 ((hhn z).trans_le (mem_closedBall_zero_iff.1 hz))
  have hrim : EqOn α (levelPoint c ∘ β) (sphere 0 1) := fun u hu => by
    have hu' : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have h1 := Complex.norm_mul_exp_arg_mul_I u
      rwa [mem_sphere_zero_iff_norm.1 hu, Complex.ofReal_one, one_mul] at h1
    show α u = levelPoint c (β₀ (hh u))
    rw [← hu', hhe, hrel, hu']
  have hβc : ContinuousOn β (closedBall 0 1) := (hβ.continuous.comp hhs.continuous).continuousOn
  have hβ1 : InjOn β (closedBall 0 1) := fun a ha b hb hab =>
    hhi (hβi (hβO (hball a ha)) (hβO (hball b hb)) hab)
  have hK : β '' sphere 0 1 = K := by
    apply (Knot.levelPoint_injective c).image_injective
    rw [← image_comp, ← h.image_sphere]
    exact (hrim.image_eq).symm
  refine ⟨β, hh ⁻¹' Oβ, hβ.comp hhs, hOβ.preimage hhs.continuous, fun z hz => hβO (hball z hz),
    fun a ha b hb hab => hhi (hβi ha hb hab), fun z hz => ?_, hrim, ?_⟩
  · rw [fderiv_comp z (hβ.differentiable (by simp) _) (hhs.differentiable (by simp) z)]
    exact (hβd _ hz).comp (hhd z)
  · rw [Jordan.cell, ← hK, Jordan.inside_image_sphere hβc hβ1, ← image_union, ball_union_sphere]

variable {C : Finset (EuclideanSpace ℝ (Fin 3))}

/-- **A compressing disc in Morse position.** -/
theorem IsMorsePosition.exists_isCompressingDisc (hM : IsMorsePosition S C)
    (hS : IsSmoothSurface S) (hc : IsCompact S) {g : ℕ} (hg : 1 ≤ g)
    (hT : Surface.IsOfType ↥S g 0 0) : ∃ D, IsCompressingDisc S D := by
  classical
  obtain ⟨c, γ₀, hreg, hγ₀, hγ₀i, hγ₀S, -, hγ₀e⟩ := hM.exists_essential_circle hS hc hg hT
  set lp := levelPoint c
  set X := lp ⁻¹' S
  have hlpi : Injective lp := Knot.levelPoint_injective c
  have hlpc : Continuous lp := Knot.continuous_levelPoint c
  have hX : IsCompact X :=
    (hc.image Knot.continuous_planeCoord).of_isClosed_subset (hc.isClosed.preimage hlpc)
      fun z hz => ⟨_, hz, Knot.planeCoord_levelPoint c z⟩
  obtain ⟨𝒞, hfin, hU, hdis, h𝒞⟩ :=
    PlaneCurve.exists_circles hX fun z hz => (hreg z hz).isCurveAt hS hz
  have hJC : ∀ L ∈ 𝒞, Jordan.IsJordanCurve L := fun L hL => (h𝒞 L hL).1
  have hsub : ∀ L ∈ 𝒞, L ⊆ X := fun L hL => hU ▸ subset_sUnion_of_mem hL
  have hopen : ∀ L ∈ 𝒞, ∃ V, IsOpen V ∧ lp '' L ⊆ V ∧ ∀ z, lp z ∈ S → lp z ∈ V → z ∈ L := by
    intro L hL
    refine ⟨(lp '' ⋃₀ (𝒞 \ {L}))ᶜ, ?_, ?_, fun z hz hzV => ?_⟩
    · refine (IsCompact.isClosed ?_).isOpen_compl
      rw [sUnion_eq_biUnion]
      exact (hfin.sdiff.isCompact_biUnion fun M hM => (hJC M hM.1).isCompact).image hlpc
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, ⟨M, hM, hwM⟩, hwz⟩
      exact (hdis hM.1 hL hM.2).le_bot ⟨hlpi hwz ▸ hwM, hz⟩
    · obtain ⟨M, hM, hzM⟩ := hU.superset hz
      by_cases hML : M = L
      · exact hML ▸ hzM
      · exact absurd ⟨z, ⟨M, ⟨hM, hML⟩, hzM⟩, rfl⟩ hzV
  set ess : Set ℂ → Prop := fun L => ¬Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' (lp '' L))
  -- an innermost essential circle of the level
  obtain ⟨J, ⟨hJ, hJe⟩, hJmin⟩ : ∃ J ∈ {L ∈ 𝒞 | ess L}, ∀ L ∈ {L ∈ 𝒞 | ess L},
      Jordan.cell L ⊆ Jordan.cell J → Jordan.cell J ⊆ Jordan.cell L := by
    have hne : {L ∈ 𝒞 | ess L}.Nonempty := by
      obtain ⟨ζ⟩ := (inferInstance : Nonempty Circle)
      obtain ⟨L, hL, hζL⟩ := hU.superset (hγ₀S (mem_range_self ζ))
      refine ⟨L, hL, ?_⟩
      have : range γ₀ = L := by
        refine (hJC L hL).eq_of_subset ⟨γ₀, hγ₀, hγ₀i, rfl⟩ ?_
        obtain ⟨V, hV, hLV, honly⟩ := hopen L hL
        have hA : {ξ | γ₀ ξ ∈ L} = univ := by
          refine IsClopen.eq_univ ⟨((hJC L hL).isCompact.isClosed).preimage hγ₀, ?_⟩ ⟨ζ, hζL⟩
          rw [show {ξ | γ₀ ξ ∈ L} = (fun ξ => lp (γ₀ ξ)) ⁻¹' V from ext fun ξ =>
            ⟨fun hξ => hLV ⟨_, hξ, rfl⟩, fun hξ => honly _ (hγ₀S (mem_range_self ξ)) hξ⟩]
          exact hV.preimage (hlpc.comp hγ₀)
        exact range_subset_iff.2 fun ξ => (hA.symm ▸ mem_univ ξ : ξ ∈ {ξ | γ₀ ξ ∈ L})
      exact this ▸ hγ₀e
    obtain ⟨J, hJ, hmin⟩ := (hfin.subset (sep_subset _ _)).exists_minimalFor Jordan.cell _ hne
    exact ⟨J, hJ, fun L hL => hmin hL⟩
  have hJj := hJC J hJ
  set F := Jordan.cell J
  set 𝒦₀ := {L ∈ 𝒞 | L ⊆ Jordan.inside J}
  have hmemF : ∀ L ∈ 𝒞, ∀ x ∈ L, x ∈ F → L = J ∨ L ∈ 𝒦₀ := fun L hL x hxL hxF => by
    by_cases h : L = J
    · exact Or.inl h
    · exact Or.inr ⟨hL, (Jordan.subset_cell L).trans
        (hJj.cell_subset_inside_of_mem (hJC L hL) (hdis hL hJ h) hxL hxF)⟩
  have hbd : ∀ L ∈ 𝒦₀, L ≠ J ∧ ¬ess L ∧ Jordan.cell L ⊆ Jordan.inside J := by
    rintro L ⟨hL, hLin⟩
    obtain ⟨x, hx⟩ := (hJC L hL).nonempty
    have hne : L ≠ J := fun h => (Jordan.disjoint_inside J).le_bot ⟨hLin hx, h ▸ hx⟩
    have hin := hJj.cell_subset_inside_of_mem (hJC L hL) (hdis hL hJ hne) hx (Or.inl (hLin hx))
    refine ⟨hne, fun he => ?_, hin⟩
    obtain ⟨z, hz⟩ := hJj.nonempty
    exact (Jordan.disjoint_inside J).le_bot
      ⟨hin (hJmin L ⟨hL, he⟩ (hin.trans (Jordan.inside_subset_cell J)) (Or.inr hz)), hz⟩
  set P : Set (Set ℂ) → Prop := fun 𝒦 => ∃ f O, IsOpen O ∧ F ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧
    InjOn f F ∧ (∀ x ∈ F, Injective (fderiv ℝ f x)) ∧
    (∀ x ∈ F, (f x ∈ S ↔ x ∈ J ∨ x ∈ ⋃₀ 𝒦)) ∧ ∀ x ∈ F, f x ∈ S → f =ᶠ[𝓝 x] lp
  have hP0 : P 𝒦₀ := by
    refine ⟨lp, univ, isOpen_univ, subset_univ _, (Knot.contDiff_levelPoint c).contDiffOn,
      hlpi.injOn, fun x _ => ?_, fun x hx => ?_, fun x _ _ => EventuallyEq.rfl⟩
    · rw [(Knot.hasFDerivAt_levelPoint c x).fderiv]
      exact injective_complexPlaneInclL
    · constructor
      · intro hxS
        obtain ⟨L, hL, hxL⟩ := hU.superset hxS
        rcases hmemF L hL x hxL hx with rfl | h
        exacts [Or.inl hxL, Or.inr ⟨L, h, hxL⟩]
      · rintro (hxJ | ⟨L, hL, hxL⟩)
        exacts [hsub J hJ hxJ, hsub L hL.1 hxL]
  have h𝒦₀ : 𝒦₀.Finite := hfin.subset (sep_subset _ _)
  obtain ⟨𝒦, ⟨h𝒦, hP⟩, hmin⟩ := ((h𝒦₀.finite_subsets.subset fun _ h => h.1 :
    {𝒦 | 𝒦 ⊆ 𝒦₀ ∧ P 𝒦}.Finite)).exists_minimal ⟨𝒦₀, subset_rfl, hP0⟩
  obtain ⟨f, O, hO, hFO, hf, hfi, hfd, hfS, hfl⟩ := hP
  have hflp : ∀ x ∈ F, f x ∈ S → f x = lp x := fun x hx hxS => (hfl x hx hxS).eq_of_nhds
  rcases eq_empty_or_nonempty 𝒦 with h𝒦e | h𝒦n
  · -- the cell has become a compressing disc
    obtain ⟨⟨γJ, hγJ, hγJi, hγJr⟩, hsm⟩ := h𝒞 J hJ
    obtain ⟨β, Oβ, hβ, hOβ, hβO, hβi, hβd, hβs, -, hβc⟩ :=
      PlaneCurve.exists_smoothDisc hγJ hγJi (hγJr.symm ▸ hsm)
    rw [hγJr] at hβs hβc
    have hβF : MapsTo β (closedBall 0 1) F := fun z hz => hβc.subset (mem_image_of_mem β hz)
    have hDS : f '' F ∩ S = lp '' J := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxS⟩
        rcases (hfS x hx).1 hxS with h | h
        · exact ⟨x, h, (hflp x hx hxS).symm⟩
        · simp [h𝒦e] at h
      · rintro ⟨x, hx, rfl⟩
        have hxS := (hfS x (Or.inr hx)).2 (Or.inl hx)
        rw [← hflp x (Or.inr hx) hxS]
        exact ⟨mem_image_of_mem f (Or.inr hx), hxS⟩
    refine ⟨f '' F, ⟨f ∘ β, ⟨Oβ ∩ β ⁻¹' O, hOβ.inter (hO.preimage hβ.continuous),
      fun z hz => ⟨hβO hz, hFO (hβF hz)⟩,
      (hf.comp hβ.contDiffOn fun z hz => hz.2).contMDiffOn⟩,
      hfi.comp (hβi.mono hβO) hβF, fun z hz => ?_, by rw [image_comp, hβc], ?_⟩, ?_⟩
    · rw [mfderiv_eq_fderiv, fderiv_comp z ((hf.contDiffAt (hO.mem_nhds
        (hFO (hβF hz)))).differentiableAt (by simp)) (hβ.differentiable (by simp) z)]
      exact (hfd _ (hβF hz)).comp (hβd z (hβO hz))
    · rw [hDS, image_comp, hβs]
      exact image_congr fun x hx =>
        hflp x (Or.inr hx) ((hfS x (Or.inr hx)).2 (Or.inl hx))
    · convert hJe using 2
      rw [← hDS]
      ext x
      simp
  -- a member with a disc containing the fewest members
  exfalso
  have hdisc : ∀ L ∈ 𝒦, ∃ α O, IsLevelBoundDisc S c L α O := by
    intro L hL
    obtain ⟨⟨δ, hδ, hδi, hδr⟩, hsm⟩ := h𝒞 L (h𝒦 hL).1
    obtain ⟨β, Oβ, hβ, hOβ, hβO, hβi, hβd, hβs, -, -⟩ :=
      PlaneCurve.exists_smoothDisc hδ hδi (hδr.symm ▸ hsm)
    rw [hδr] at hβs
    have hrim : (lp ∘ β) '' sphere 0 1 = lp '' L := by rw [image_comp, hβs]
    obtain ⟨α, Oα, h1, h2, h3, h4, h5, -, h6, h7⟩ := hS.exists_smoothDisc hT (φ := lp ∘ β) hOβ
      (sphere_subset_closedBall.trans hβO)
      ((Knot.contDiff_levelPoint c).comp_contDiffOn hβ.contDiffOn)
      (fun a ha b hb hab => hβi (hβO (sphere_subset_closedBall ha))
        (hβO (sphere_subset_closedBall hb)) (hlpi hab))
      (fun z hz hd => by
        rw [fderiv_levelPoint_comp (hβ.differentiable (by simp) z)] at hd
        have h0 := hβd z (hβO (sphere_subset_closedBall hz))
          ((injective_complexPlaneInclL (hd.trans (map_zero _).symm)).trans (map_zero _).symm)
        rcases mul_eq_zero.1 h0 with h0 | h0
        exacts [Complex.I_ne_zero h0, by simp [h0] at hz])
      (fun z hz => hsub L (h𝒦 hL).1 (hβs.subset (mem_image_of_mem β hz)))
      (by rw [hrim]; exact not_not.1 (hbd L (h𝒦 hL)).2.1)
    exact ⟨α, Oα, h1, h2, h3, h4, h5, h6, h7.trans hrim⟩
  set m : (ℂ → EuclideanSpace ℝ (Fin 3)) → Set (Set ℂ) :=
    fun α => {L ∈ 𝒦 | (lp '' L ∩ α '' ball 0 1).Nonempty}
  obtain ⟨L₀, hL₀⟩ := h𝒦n
  obtain ⟨α₀, O₀, hα₀⟩ := hdisc L₀ hL₀
  have hex : ∃ n, ∃ K ∈ 𝒦, ∃ α O, IsLevelBoundDisc S c K α O ∧ (m α).ncard = n :=
    ⟨_, L₀, hL₀, α₀, O₀, hα₀, rfl⟩
  obtain ⟨K, hK, α, Oα, hα, hn⟩ := Nat.find_spec hex
  have hKC := (h𝒦 hK).1
  have hclean0 : ∀ L ∈ 𝒦, L ≠ K → Disjoint (lp '' L) (α '' closedBall 0 1) := by
    intro L hL hLK
    by_contra hmeet
    rw [not_disjoint_iff_nonempty_inter] at hmeet
    obtain ⟨δ, -, -, hδb, hδimg⟩ := hα.exists_curve (hJC L (h𝒦 hL).1) (hsub L (h𝒦 hL).1)
      (hdis (h𝒦 hL).1 hKC hLK) hmeet
    have hLm : (lp '' L ∩ α '' ball 0 1).Nonempty := by
      rw [← hδimg, inter_eq_left.2 (image_mono hδb)]
      exact (range_nonempty δ).image α
    obtain ⟨V, hV, hLV, honly⟩ := hopen L (h𝒦 hL).1
    obtain ⟨α', O', hα', hball', hdj⟩ := hα.exists_smaller (hJC L (h𝒦 hL).1) (hsub L (h𝒦 hL).1)
      (hdis (h𝒦 hL).1 hKC hLK) hreg hV hLV honly hLm
    have hlt : (m α').ncard < (m α).ncard := by
      refine ncard_lt_ncard ⟨fun M hM => ⟨hM.1, hM.2.mono (inter_subset_inter_right _ hball')⟩,
        fun hsub' => ?_⟩ (((h𝒦₀.subset h𝒦).subset (sep_subset _ _)))
      exact ((hsub' ⟨hL, hLm⟩).2).ne_empty hdj.inter_eq
    exact Nat.find_min hex (hn ▸ hlt) ⟨L, hL, α', O', hα', rfl⟩
  have hJclean : Disjoint (lp '' J) (α '' closedBall 0 1) := by
    by_contra hmeet
    rw [not_disjoint_iff_nonempty_inter] at hmeet
    exact hJe (hα.boundsDisk hJj (hsub J hJ) (hdis hJ hKC (hbd K (h𝒦 hK)).1.symm) hmeet)
  -- push the cell across the disc
  obtain ⟨⟨δ, hδ, hδi, hδr⟩, hsm⟩ := h𝒞 K hKC
  obtain ⟨β₀, Oβ₀, hβ₀, hOβ₀, hβ₀O, hβ₀i, hβ₀d, hβ₀s, -, -⟩ :=
    PlaneCurve.exists_smoothDisc hδ hδi (hδr.symm ▸ hsm)
  obtain ⟨β, Oβ, hβ, hOβ, hβO, hβi, hβd, hrim, hβc⟩ :=
    hα.exists_matching hβ₀ hOβ₀ hβ₀O hβ₀i hβ₀d (hβ₀s.trans hδr)
  have hcellK : Jordan.cell K ⊆ Jordan.inside J := (hbd K (h𝒦 hK)).2.2
  have hfK : ∀ x ∈ K, x ∈ F ∧ f x ∈ S := fun x hx =>
    have hxF : x ∈ F := Or.inl (hcellK (Or.inr hx))
    ⟨hxF, (hfS x hxF).2 (Or.inr ⟨K, hK, hx⟩)⟩
  have hβsK : ∀ u ∈ sphere (0 : ℂ) 1, β u ∈ K := fun u hu => by
    obtain ⟨k, hk, hku⟩ := hα.image_sphere.subset (mem_image_of_mem α hu)
    exact hlpi (hku.trans (hrim hu)) ▸ hk
  have hfβ : ∀ u ∈ sphere (0 : ℂ) 1, f ∘ β =ᶠ[𝓝 u] lp ∘ β := fun u hu =>
    (hfl _ (hfK _ (hβsK u hu)).1 (hfK _ (hβsK u hu)).2).comp_tendsto hβ.continuous.continuousAt
  obtain ⟨f', hf', hf'i, hf'd, hf'S, hf'l⟩ :=
    exists_push_across_disc (S := S) hα.isOpen hα.closedBall_subset hα.contDiffOn hα.injOn
      hα.injective_fderiv hα.exists_image_eq hJj.isCompact_cell hO hFO hf hfi hfd hβ hOβ hβO hβi
      hβd (by rw [hJj.interior_cell, hβc]; exact hcellK)
      (fun u hu => (hrim hu).trans (hfβ u hu).eq_of_nhds.symm)
      (fun u hu => by
        rw [(hfβ u hu).fderiv_eq]
        have huO := hα.closedBall_subset (sphere_subset_closedBall hu)
        refine fderiv_notMem_range hu ?_ (hα.contDiffOn.contDiffAt (hα.isOpen.mem_nhds huO))
          (hα.injective_fderiv u huO)
          (eventually_of_mem (hα.isOpen.mem_nhds huO) fun w hw => hα.mem hw)
          (hβ.differentiable (by simp) u) (hβd u (hβO (sphere_subset_closedBall hu))) hrim
        rw [show α u = lp (β u) from hrim hu]
        exact hreg _ (hsub K hKC (hβsK u hu)))
      (by
        rintro y ⟨⟨z, hz, rfl⟩, x, hx, hxy⟩
        have hxS : f x ∈ S := hxy ▸ hα.mem (hα.closedBall_subset hz)
        have hxl : lp x = α z := (hflp x hx hxS).symm.trans hxy
        rcases (hfS x hx).1 hxS with h | ⟨L, hL, h⟩
        · exact absurd ⟨x, h, hxl⟩ (disjoint_right.1 hJclean ⟨z, hz, rfl⟩)
        · by_cases hLK : L = K
          · exact hα.image_sphere.superset ⟨x, hLK ▸ h, hxl⟩
          · exact absurd ⟨x, h, hxl⟩ (disjoint_right.1 (hclean0 L hL hLK) ⟨z, hz, rfl⟩))
  set 𝒦' := {L ∈ 𝒦 | Disjoint L (Jordan.cell K)}
  have hP' : P 𝒦' := by
    refine ⟨f', O, hO, hFO, hf', hf'i, hf'd, fun x hx => ?_, fun x hx hxS =>
      (hf'l x hx hxS).trans (hfl x hx ((hf'S x hx).1 hxS).1)⟩
    rw [hf'S x hx, hfS x hx, hβc]
    constructor
    · rintro ⟨h | ⟨L, hL, hxL⟩, hxK⟩
      · exact Or.inl h
      refine Or.inr ⟨L, ⟨hL, ?_⟩, hxL⟩
      refine disjoint_left.2 fun y hyL hyK => hxK ?_
      by_cases hLK : L = K
      · exact Or.inr (hLK ▸ hxL)
      · exact Or.inl ((hJC K hKC).cell_subset_inside_of_mem (hJC L (h𝒦 hL).1)
          (hdis (h𝒦 hL).1 hKC hLK) hyL hyK (Or.inr hxL))
    · rintro (h | ⟨L, hL, hxL⟩)
      · exact ⟨Or.inl h, fun hxK => (Jordan.disjoint_inside J).le_bot ⟨hcellK hxK, h⟩⟩
      · exact ⟨Or.inr ⟨L, hL.1, hxL⟩, disjoint_left.1 hL.2 hxL⟩
  have hK' : K ∈ 𝒦' := hmin ⟨(sep_subset _ _).trans h𝒦, hP'⟩ (sep_subset _ _) hK
  obtain ⟨z, hz⟩ := (hJC K hKC).nonempty
  exact disjoint_left.1 hK'.2 hz (Or.inr hz)

/-- A diffeomorphism of space carries compressing discs to compressing discs. -/
theorem IsCompressingDisc.image {D : Set (EuclideanSpace ℝ (Fin 3))} (h : IsCompressingDisc S D)
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    IsCompressingDisc (Ψ '' S) (Ψ '' D) := by
  obtain ⟨⟨f, ⟨U, hU, hDU, hf⟩, hinj, hd, hfD, hfC⟩, hb⟩ := h
  refine ⟨⟨Ψ ∘ f, ⟨U, hU, hDU, Ψ.contMDiff.comp_contMDiffOn hf⟩,
    fun a ha b hb hab => hinj ha hb (Ψ.injective hab), fun z hz => ?_,
    by rw [image_comp, hfD],
    by rw [image_comp, hfC]; exact image_inter Ψ.injective⟩, ?_⟩
  · rw [mfderiv_comp z (Ψ.contMDiff.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds (hDU hz))).mdifferentiableAt (by simp))]
    exact (Ψ.mfderivToContinuousLinearEquiv (by simp) (f z)).injective.comp (hd z hz)
  · rintro ⟨d, hde, hdC⟩
    set e : ↥S ≃ₜ ↥(Ψ '' S) := Ψ.toHomeomorph.image S
    refine hb ⟨e.symm ∘ d, e.symm.isEmbedding.comp hde, ?_⟩
    rw [image_comp, hdC]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hy
      have : Ψ ((e.symm y : S) : EuclideanSpace ℝ (Fin 3)) = y := by
        conv_rhs => rw [← e.apply_symm_apply y]
        rfl
      show ((e.symm y : S) : EuclideanSpace ℝ (Fin 3)) ∈ D
      rwa [← Ψ.injective (hwy.trans this.symm)]
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

/-- **Closed surfaces of positive genus in three-space are compressible.** -/
theorem IsSmoothSurface.exists_isCompressingDisc (hS : IsSmoothSurface S) (hc : IsCompact S)
    {g : ℕ} (hg : 1 ≤ g) (hT : Surface.IsOfType ↥S g 0 0) : ∃ D, IsCompressingDisc S D := by
  obtain ⟨Ψ, C, hM⟩ := hS.exists_morsePosition hc
  obtain ⟨D, hD⟩ := hM.exists_isCompressingDisc (hS.image Ψ) (hc.image Ψ.continuous) hg
    (hT.of_homeomorph (Ψ.toHomeomorph.image S))
  refine ⟨Ψ.symm '' D, ?_⟩
  have h := hD.image Ψ.symm
  rwa [← image_comp, show (Ψ.symm : _ → _) ∘ Ψ = id from funext Ψ.symm_apply_apply, image_id] at h

end Manifold3
