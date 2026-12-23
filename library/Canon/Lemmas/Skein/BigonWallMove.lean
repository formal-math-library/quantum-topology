/-
Ambient moves of boundary tangles which move the ends, and the wall moves of the strip.
-/
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.Wall.EndHeight

/-!
# Wall moves of the thickened strip

An injective immersion of a thickened surface into itself which preserves the boundary carries a
boundary tangle to a boundary tangle as soon as the images of the ends are vertical segments
over the end locus, run through upwards, with distinct heights over each component; a smooth
family of such maps which starts at the identity is an isotopy.  Unlike the interior
diffeotopies of `Canon/Lemmas/Skein/Wall/Ambient.lean`, such a family may move the ends.

For the strip `[0, 1] × ℝ` the *wall moves* `((x, y), h) ↦ ((x, y + u * B x h), h + u * Z x h)`
are of this kind: a shear along the boundary lines followed by a change of the heights.

## Main definitions and results

* `Skein.IsTangleParam.comp_of_mem_boundary_iff`: the image of a boundary tangle.
* `Skein.IsTangleParam.isotopicB_comp`: a family of such maps is an isotopy.
* `Skein.Bigon.wallMove B Z u`: the wall move at the time `u`.
* `Skein.Bigon.contMDiff_wallMove`, `Skein.Bigon.injective_wallMove`,
  `Skein.Bigon.injective_mfderiv_wallMove`: smoothness, injectivity, immersion.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- An injective immersion of the thickened surface into itself which preserves the boundary
carries a parametrisation of a boundary tangle to a parametrisation of a boundary tangle,
provided that the images of the ends are vertical segments over `X`, run through upwards, and
that the images of the boundary points over one component of `X` have distinct heights. -/
theorem IsTangleParam.comp_of_mem_boundary_iff (h : IsTangleParam I X c a) {F : S × ℝ → S × ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F) (hinj : Injective F)
    (hder : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F x))
    (hbd : ∀ x, F x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      (F (a j (t, s))).1 ∈ X ∧ (F (a j (t, s))).1 = (F (a j (t, 0))).1)
    (hup : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      StrictMonoOn (fun s => (F (a j (t, s))).2) (Icc (-1) 1))
    (hheight : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a,
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn X (F p).1 = connectedComponentIn X (F q).1 → (F p).2 = (F q).2 →
      p = q) :
    IsTangleParam I X (fun i => F ∘ c i) (fun j => F ∘ a j) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, -, -⟩ := h
  have hint : ∀ x, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint x → (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (F x) := by
    intro x hx
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hx ⊢
    exact fun hb => hx ((hbd x).1 hb)
  refine ⟨⟨h1.comp_of_injOn hF hinj.injOn (fun x _ => hder x) fun x hx => ?_,
      fun j => hF.comp_contMDiffOn (h2 j), fun j p hp => ?_,
      fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (hinj heq),
      fun j p hp => (hbd _).trans (h5 j p hp), ?_⟩, hend, hup, ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hint _ (h1.2.2.2.2 i s t ht)
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F (a j p) :=
      hF.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 j).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hder _).comp (h3 j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hinj).2 h6
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheq
    rw [hheight p hp q hq ((hbd p).1 hpb) ((hbd q).1 hqb) hpq hheq]

/-- A jointly smooth family of maps of the thickened surface which carries a parametrisation of
a boundary tangle to parametrisations of boundary tangles at all times of `[0, 1]`, and is the
identity at the time `0`, moves the stated tangle of the parametrisation by an isotopy. -/
theorem IsTangleParam.isotopicB_comp (h : IsTangleParam I X c a) {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Φ q.1 q.2)
    (h0 : Φ 0 = id)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i => Φ u ∘ c i) (fun j => Φ u ∘ a j))
    (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).IsotopicB
      (StatedTangle.ofParam (hT 1 (right_mem_Icc.2 zero_le_one)) σ) := by
  refine ⟨n, m, fun u i => Φ u ∘ c i, fun u j => Φ u ∘ a j, σ, ⟨fun i => ?_, fun j => ?_⟩, hT,
    ?_, rfl⟩
  · exact hΦ.comp (contDiff_fst.contMDiff.prodMk ((h.1.1.1 i).comp contDiff_snd.contMDiff))
  · exact hΦ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · simp only [h0, id_comp]
    rfl

end Ambient

end Skein

namespace Skein

namespace Bigon

/-- The *wall move* of the thickened strip at the time `u`, for two functions `B` and `Z` of the
first coordinate `x` and of the height `h`: the point `((x, y), h)` goes to
`((x, y + u * B x h), h + u * Z x h)`, a shear along the walls followed by a change of the
heights. -/
def wallMove (B Z : ℝ → ℝ → ℝ) (u : ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((p.1.1, p.1.2 + u * B p.1.1 p.2), p.2 + u * Z p.1.1 p.2)

/-- The wall move at the time `0` is the identity. -/
theorem wallMove_zero (B Z : ℝ → ℝ → ℝ) : wallMove B Z 0 = id := by
  funext p
  simp [wallMove]

/-- The wall move does not change the first coordinate. -/
theorem wallMove_fst_fst (B Z : ℝ → ℝ → ℝ) (u : ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (wallMove B Z u p).1.1 = p.1.1 :=
  rfl

/-- The wall move preserves the boundary. -/
theorem wallMove_mem_boundary_iff (B Z : ℝ → ℝ → ℝ) (u : ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    wallMove B Z u p ∈
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
      p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
  rw [mem_boundary_thickStrip_iff, mem_boundary_thickStrip_iff, wallMove_fst_fst]

/-- The coordinates of the product of the line with the thickened strip are smooth. -/
theorem contMDiff_thickStrip_coords :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => (q.1, ((q.2.1.1 : ℝ), q.2.1.2, q.2.2)) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2 := contMDiff_snd
  have h21 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2.1 := contMDiff_fst.comp h2
  exact contMDiff_fst.prodMk_space
    ((contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp h21)).prodMk_space
      ((contMDiff_snd.comp h21).prodMk_space (contMDiff_snd.comp h2)))

/-- The wall move is jointly smooth in the time and the point, for smooth `B` and `Z`. -/
theorem contMDiff_wallMove {B Z : ℝ → ℝ → ℝ} (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => wallMove B Z q.1 q.2 := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2 := contMDiff_snd
  have h21 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2.1 := contMDiff_fst.comp h2
  have hy : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1 + v.1 * B v.2.1 v.2.2.2 :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_fst.mul
      (hB.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  have hh : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.2 + v.1 * Z v.2.1 v.2.2.2 :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_fst.mul
      (hZ.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  exact ((contMDiff_fst.comp h21).prodMk (hy.contMDiff.comp contMDiff_thickStrip_coords)).prodMk
    (hh.contMDiff.comp contMDiff_thickStrip_coords)

/-- The wall move at a fixed time is smooth. -/
theorem contMDiff_wallMove_apply {B Z : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2) (u : ℝ) :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (wallMove B Z u) :=
  (contMDiff_wallMove hB hZ).comp (contMDiff_const.prodMk contMDiff_id)

/-- The wall move is injective when the heights are changed increasingly. -/
theorem injective_wallMove {B Z : ℝ → ℝ → ℝ} {u : ℝ}
    (hmono : ∀ x, StrictMono fun z => z + u * Z x z) : Injective (wallMove B Z u) := by
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ h
  simp only [wallMove, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, h2⟩, h3⟩ := h
  obtain rfl : z = z' := (hmono x).injective h3
  simp only [add_left_inj] at h2
  rw [h2]

/-- A differentiable map with a differentiable left inverse has injective differentials. -/
theorem injective_mfderiv_of_leftInverse {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f g : M → M} {x : M}
    (hf : MDifferentiableAt J J f x) (hg : MDifferentiableAt J J g (f x))
    (hgf : ∀ y, g (f y) = y) : Injective (mfderiv J J f x) := by
  have h1 : mfderiv J J (g ∘ f) x = (mfderiv J J g (f x)).comp (mfderiv J J f x) :=
    mfderiv_comp x hg hf
  have h2 : g ∘ f = id := funext hgf
  rw [h2, mfderiv_id] at h1
  intro v w hvw
  have h3 := congrArg (mfderiv J J g (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h1] at h3
  exact h3

/-- The differentials of the wall move are injective when the heights are changed with
positive derivative. -/
theorem injective_mfderiv_wallMove {B Z : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2) {u : ℝ}
    (hpos : ∀ x z, 0 < deriv (fun z' => z' + u * Z x z') z) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Injective (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (wallMove B Z u) p) := by
  have h0 : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ) := contDiff_const
  -- the shear along the walls, with its inverse
  have hY : ∀ v : ℝ, ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (wallMove B (fun _ _ => 0) v) := fun v =>
    contMDiff_wallMove_apply hB h0 v
  have hYinj : Injective (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (wallMove B (fun _ _ => 0) u) p) := by
    refine injective_mfderiv_of_leftInverse (g := wallMove B (fun _ _ => 0) (-u))
      ((hY u).mdifferentiableAt (by simp)) ((hY (-u)).mdifferentiableAt (by simp)) fun q => ?_
    simp [wallMove]
  -- the change of the heights
  have hφ : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2 + u * Z q.1.1 q.2 := by
    have h := contMDiff_snd.comp (contMDiff_wallMove_apply (B := fun _ _ => 0) h0 hZ u)
    exact h
  have hHinj := KRel.injective_mfderiv_heightChange (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (φ := fun (x : Icc (0 : ℝ) 1 × ℝ) (z : ℝ) => z + u * Z x.1 z)
    (p := wallMove B (fun _ _ => 0) u p) (hφ.mdifferentiableAt (by simp)) (hpos _ _).ne'
  have hcomp : wallMove B Z u =
      (fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (q.1, q.2 + u * Z q.1.1 q.2)) ∘
        wallMove B (fun _ _ => 0) u := by
    funext q
    simp [wallMove]
  have hH : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (q.1, q.2 + u * Z q.1.1 q.2) :=
    contMDiff_fst.prodMk hφ
  rw [hcomp, mfderiv_comp p (hH.mdifferentiableAt (by simp)) ((hY u).mdifferentiableAt (by simp))]
  exact hHinj.comp hYinj

end Bigon

end Skein
