/-
A relation at the wall of the half-plane, moved into a small box and changed by a move in it.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.SLnWeb.StandardWall
import Canon.Lemmas.SLnSkein.WebCurve

/-!
# Relations at the wall in a box

The webs of a relation at the wall of the thickened half-plane, whose pictures agree outside a
box of the standard half-ball, are isotopic to webs that agree outside a small box of the cube,
inside which they are the pictures changed by any compactly supported isotopy of the box that
fixes the wall, and near which there is no other end at the wall.

## Main definitions

* `Skein.SLnCounit.wallCoord`, `Skein.SLnCounit.standardWallBox`, `Skein.SLnCounit.wallBox`:
  the coordinates, the box in them and the box in the cube.
* `Skein.SLnCounit.wallMap`, `Skein.SLnCounit.wallFrame`: the box of the picture in the cube.

## Main results

* `Skein.FramedWeb.IsWallMove.exists_box`: the relation in a box.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnCounit

/-- A point of the thickened half-plane by its coordinates. -/
def wallCoord (p : EuclideanHalfSpace 2 × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (p.1.1, p.2)

/-- The box of half height `ρ` in the standard half-ball. -/
def standardWallBox (ρ : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | |p.2| ≤ ρ ∧ |p.1.1 1| ≤ 6 / 5 ∧ p.1.1 0 ≤ 11 / 4}

/-- The box in the cube, scaled by `r`, around the middle point of the wall. -/
def wallBox (r ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1 - 1 / 2| ≤ r * ρ ∧ |p.2.1 - 1 / 2| ≤ r * (6 / 5) ∧ 1 / 2 - r * (11 / 4) ≤ p.2.2}

/-- The coordinates of the standard half-ball, scaled by `r` into the cube. -/
def wallMap (r : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * z.2, 1 / 2 + r * z.1 1, 1 / 2 - r * z.1 0)

/-- The linear part of `Skein.SLnCounit.wallMap`. -/
def wallLin (r : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (r • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
    ((r • ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))).prod
      (-(r • ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)))))

/-- The scaled coordinates are affine. -/
theorem hasFDerivAt_wallMap (r : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    HasFDerivAt (wallMap r) (wallLin r) z := by
  have h : wallMap r = fun z => (1 / 2, 1 / 2, 1 / 2) + wallLin r z := by
    funext z
    simp [wallMap, wallLin, sub_eq_add_neg]
  rw [h]
  exact ((wallLin r).hasFDerivAt).const_add _

/-- The framed point of the picture changed by `g`, in the scaled box of the cube. -/
def wallFrame (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (wallMap r (g (wallCoord z.1)), wallLin r (fderiv ℝ g (wallCoord z.1) z.2.1),
    wallLin r (fderiv ℝ g (wallCoord z.1) z.2.2))

/-- A function of the coordinates has its derivative on the thickened half-plane. -/
theorem hasMFDerivAt_comp_wallCoord {G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ × ℝ × ℝ}
    {L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ} {p : EuclideanHalfSpace 2 × ℝ}
    (h : HasFDerivAt G L (wallCoord p)) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (G ∘ wallCoord) p L := by
  have hc : Continuous wallCoord :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨h.continuousAt.comp hc.continuousAt, (h.hasFDerivWithinAt).congr' (fun z hz => ?_)
    (mem_range_self _)⟩
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q₁, q₂⟩ := q
  have e₁ : ∀ x : EuclideanHalfSpace 2, chartAt (EuclideanHalfSpace 2) x =
      OpenPartialHomeomorph.refl _ := fun x => chartAt_self_eq
  have e₂ : ∀ x : ℝ, chartAt ℝ x = OpenPartialHomeomorph.refl _ := fun x => chartAt_self_eq
  have e₃ : ∀ x : ℝ × ℝ × ℝ, chartAt (ℝ × ℝ × ℝ) x = OpenPartialHomeomorph.refl _ :=
    fun x => chartAt_self_eq
  simp [writtenInExtChartAt, extChartAt, wallCoord, Function.comp_def, prodChartedSpace_chartAt,
    e₁, e₂, e₃]
  exact congrArg (fun z : EuclideanHalfSpace 2 => G (z.1, q₂)) ((𝓡∂ 2).left_inv q₁)

/-- A map into the thickened half-plane is smooth when its coordinates are. -/
theorem contMDiff_halfPlane_prod {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] {g : M → EuclideanHalfSpace 2 × ℝ}
    (hg : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ fun x => wallCoord (g x)) :
    ContMDiff J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g := by
  have h₁ : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun x => (g x).1.1 :=
    ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → _)).contMDiff).comp hg
  have h₂ : ContMDiff J 𝓘(ℝ, ℝ) ∞ fun x => (g x).2 :=
    ((contDiff_snd : ContDiff ℝ ∞ (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → _)).contMDiff).comp hg
  refine (contMDiff_iff_target.2 ⟨continuous_induced_rng.2 h₁.continuous, fun y => ?_⟩).prodMk h₂
  exact h₁.contMDiffOn

/-- An isotopy of the coordinates which fixes the plane of the wall is a family of diffeomorphisms
of the thickened half-plane which fixes the wall: no point can cross the plane. -/
theorem exists_halfPlane_family {C : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hφ : CompactFamily.IsIsotopy C φ) (hwall : ∀ s z, φ s z ≠ z → z.1 0 ≠ 0) :
    ∃ k l : ℝ → EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (EuclideanHalfSpace 2 × ℝ) => k p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (EuclideanHalfSpace 2 × ℝ) => l p.1 p.2) ∧
      (∀ s p, k s (l s p) = p) ∧ (∀ s p, l s (k s p) = p) ∧
      ∀ s p, wallCoord (k s p) = φ s (wallCoord p) := by
  have hr : ∀ s z, φ s (invFun (φ s) z) = z := fun s =>
    Function.rightInverse_invFun (hφ.bijective s).2
  have hl : ∀ s z, invFun (φ s) (φ s z) = z := fun s =>
    Function.leftInverse_invFun (hφ.bijective s).1
  have hwall' : ∀ s z, invFun (φ s) z ≠ z → z.1 0 ≠ 0 := fun s z hne =>
    hwall s z fun h => hne (by conv_lhs => rw [← h, hl])
  have hnonneg : ∀ {ψ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ},
      CompactFamily.IsIsotopy C ψ → (∀ s z, ψ s z ≠ z → z.1 0 ≠ 0) →
      ∀ s (p : EuclideanHalfSpace 2 × ℝ), 0 ≤ (ψ s (wallCoord p)).1 0 := by
    intro ψ hψ hw s p
    by_contra! hlt
    have hcont : Continuous fun t => (ψ t (wallCoord p)).1 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp (hψ.contDiff.continuous.comp (continuous_id.prodMk continuous_const)))
    obtain ⟨t, ht⟩ := intermediate_value_univ s 0 hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, by rw [hψ.zero]; exact p.1.2⟩)
    have hfix : ∀ t z, z.1 0 = 0 → ψ t z = z := fun t z hz => by
      by_contra hne
      exact hw t z hne hz
    have h0 := (hψ.bijective t).1 (hfix t (ψ t (wallCoord p)) ht)
    rw [hfix s (wallCoord p) (by rw [← h0]; exact ht)] at hlt
    exact absurd hlt (not_lt.2 p.1.2)
  have hn := hnonneg hφ hwall
  have hn' := hnonneg hφ.inverse hwall'
  have hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ wallCoord :=
    ((𝓡∂ 2).contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hsm : ∀ {ψ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ},
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ => ψ q.1 q.2) →
      ∀ {g : ℝ → EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ},
      (∀ s p, wallCoord (g s p) = ψ s (wallCoord p)) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (EuclideanHalfSpace 2 × ℝ) => g p.1 p.2) := by
    intro ψ hψ g hg
    refine contMDiff_halfPlane_prod ?_
    simp only [hg]
    exact hψ.contMDiff.comp (contMDiff_fst.prodMk_space (hc.comp contMDiff_snd))
  have hext : ∀ {p q : EuclideanHalfSpace 2 × ℝ}, wallCoord p = wallCoord q → p = q :=
    fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  let k : ℝ → EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ := fun s p =>
    (⟨(φ s (wallCoord p)).1, hn s p⟩, (φ s (wallCoord p)).2)
  let l : ℝ → EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ := fun s p =>
    (⟨(invFun (φ s) (wallCoord p)).1, hn' s p⟩, (invFun (φ s) (wallCoord p)).2)
  exact ⟨k, l, hsm (ψ := φ) hφ.contDiff fun _ _ => rfl,
    hsm (ψ := fun s => invFun (φ s)) hφ.inverse.contDiff fun _ _ => rfl,
    fun s p => hext (hr s _), fun s p => hext (hl s _), fun _ _ => rfl⟩

/-- The boundary of the half-plane is one wall. -/
theorem connectedComponentIn_halfPlane_boundary {x y : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hy : y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) x =
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) y := by
  have hrange : range (WebPicture.halfPoint 0) = (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    refine Set.ext fun z => ⟨?_, fun hz => ⟨z.1 1, Subtype.ext ?_⟩⟩
    · rintro ⟨t, rfl⟩
      rw [Manifold.mem_boundary_euclideanHalfSpace_iff, WebPicture.coe_halfPoint le_rfl]
      simp
    · rw [Manifold.mem_boundary_euclideanHalfSpace_iff] at hz
      rw [WebPicture.coe_halfPoint le_rfl]
      ext i
      fin_cases i <;> simp [hz]
  have hpre : IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
    rw [← hrange]
    exact isPreconnected_range (continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> fun_prop)))
  exact (hpre.connectedComponentIn hx).trans (hpre.connectedComponentIn hy).symm

end Skein.SLnCounit

namespace Skein.FramedWeb

open SLnCounit

variable {n : ℕ}

/-- A picture restricts to a smaller region on which the parametrisation is injective. -/
theorem HasPicture.mono {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {S P : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [TopologicalSpace P]
    [ChartedSpace H' P] {W : FramedWeb I S n} {φ : P → S × ℝ} {B B' : Set P}
    {A : Set (TangentPair J P)} {X : Set P} {T : Fin n → Set P}
    (h : W.HasPicture φ B A X T) (hi : InjOn φ B) (hB : B' ⊆ B) :
    W.HasPicture φ B' A X T := by
  have key : ∀ {Y : Set (S × ℝ)} {Z : Set P}, Y ∩ φ '' B = φ '' (Z ∩ B) →
      Y ∩ φ '' B' = φ '' (Z ∩ B') := by
    intro Y Z hYZ
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨q', ⟨hq', hqB⟩, he⟩ := hYZ.subset ⟨hx, q, hB hq, rfl⟩
      obtain rfl := hi hqB (hB hq) he
      exact ⟨q', ⟨hq', hq⟩, rfl⟩
    · rintro ⟨q, ⟨hqZ, hq⟩, rfl⟩
      exact ⟨(hYZ.symm.subset ⟨q, ⟨hqZ, hB hq⟩, rfl⟩).1, q, hq, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, key h2, fun k => key (h3 k)⟩
  · rintro ⟨hz, q, hq, hqz⟩
    obtain ⟨z', ⟨hz', hzB⟩, rfl⟩ := h1.subset ⟨hz, q, hB hq, hqz⟩
    obtain rfl := hi hzB (hB hq) hqz.symm
    exact ⟨z', ⟨hz', hq⟩, rfl⟩
  · rintro ⟨z', ⟨hz', hzB⟩, rfl⟩
    exact ⟨(h1.symm.subset ⟨z', ⟨hz', hB hzB⟩, rfl⟩).1, z'.1, hzB, rfl⟩

/-- **A relation at the wall in a box.**  The webs of a relation at the wall, whose pictures agree
outside the box of half height `ρ` and have their vertices and ends in it, are isotopic to webs
which agree outside a small box of the cube, are inside it the pictures changed by the end of the
given isotopy of the box, and have no other end at the wall between the lowest and the highest
height of the box. -/
theorem IsWallMove.exists_box {ι : Type*} {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)}
    {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : IsWallMove Skein.halfPlaneOrientation W A V T) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hA : ∀ i j, A i ∩ pairsOver (standardHalfBall \ standardWallBox ρ) =
      A j ∩ pairsOver (standardHalfBall \ standardWallBox ρ))
    (hV : ∀ i, V i ⊆ standardWallBox ρ) (hT : ∀ i k, T i k ⊆ standardWallBox ρ)
    {C : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hφ : CompactFamily.IsIsotopy C φ)
    (hmoved : ∀ s z, φ s z ≠ z →
      z.1 0 ≠ 0 ∧ z.1 0 ≤ 11 / 4 ∧ |z.1 1| ≤ 6 / 5 ∧ |z.2| ≤ ρ) :
    ∃ (r : ℝ) (W' : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
      0 < r ∧ r ≤ 1 / 32 ∧ (∀ i, (W i).Isotopic (W' i)) ∧
      (∀ i j, AgreeOutside (cubeCoord ⁻¹' wallBox r ρ) (W' i) (W' j)) ∧
      (∀ i, {z ∈ cubeFrames (W' i) | z.1 ∈ wallBox r ρ} =
        wallFrame r (φ 1) '' (A i ∩ pairsOver (standardWallBox ρ))) ∧
      (∀ i, cubeCoord '' (W' i).vertices ∩ wallBox r ρ =
        (fun p => wallMap r (φ 1 (wallCoord p))) '' V i) ∧
      (∀ i k, cubeCoord '' (W' i).states k ∩ wallBox r ρ =
        (fun p => wallMap r (φ 1 (wallCoord p))) '' T i k) ∧
      ∀ i k, ∀ p ∈ cubeCoord '' (W' i).states k, p ∉ wallBox r ρ → r ≤ |p.1 - 1 / 2| := by
  obtain ⟨ψ, f, r, W₂, hr, hr', hψ, hf, hcube, hiso, hpic, hagree, hbetween⟩ := h.exists_standard
  obtain ⟨ψ', hψ', hinj, heq⟩ := exists_injective_halfDisc hψ
  set M : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ := Prod.map ψ' f with hM
  have hMψ : EqOn M (Prod.map ψ f) standardHalfBall := fun p hp => Prod.ext (heq hp.1) rfl
  have hdiff : ∀ {χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2},
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ →
      MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ f) :=
    fun hχ => (hχ.prodMap hf.1.contMDiff).mdifferentiable (by simp)
  have hpic' : ∀ i, (W₂ i).HasPicture M standardHalfBall (A i) (V i) (T i) := fun i =>
    (hpic i).congr uniqueMDiffOn_standardHalfBall (hdiff hψ.1) (hdiff hψ'.1) hMψ
  have hMinj : Injective M := hinj.prodMap (strictMono_of_deriv_pos hf.2).injective
  have hsub : standardWallBox ρ ⊆ standardHalfBall := fun p hp => ⟨fun k => by
    obtain ⟨-, h1, h0⟩ := hp
    fin_cases k
    · show |p.1.1 0| ≤ 3
      rw [abs_of_nonneg p.1.2]
      linarith
    · show |p.1.1 1| ≤ 3
      linarith, abs_le.1 (hp.1.trans (hρ.trans (by norm_num)))⟩
  have hcubeM : ∀ p ∈ standardHalfBall, cubeCoord (M p) = wallMap r (wallCoord p) := fun p hp => by
    rw [hMψ hp, hcube p hp]
    rfl
  have hpre : cubeCoord ⁻¹' wallBox r ρ = M '' standardWallBox ρ := by
    refine Set.ext fun q => ⟨fun hq => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hq
      set c := cubeCoord q with hc
      have hx : 0 ≤ (1 / 2 - c.2.2) / r :=
        div_nonneg (sub_nonneg.2 (cubeCoord_level_le q)) hr.le
      have hp : (WebPicture.halfPoint ((1 / 2 - c.2.2) / r) ((c.2.1 - 1 / 2) / r),
          (c.1 - 1 / 2) / r) ∈ standardWallBox ρ := by
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
          linarith
        · rw [WebPicture.coe_halfPoint hx]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
          linarith
        · rw [WebPicture.coe_halfPoint hx]
          simp only [Matrix.cons_val_zero]
          rw [div_le_iff₀ hr]
          linarith
      refine ⟨_, hp, injective_cubeCoord ?_⟩
      rw [hcubeM _ (hsub hp), wallMap, wallCoord, WebPicture.coe_halfPoint hx]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp [mul_div_cancel₀ _ hr.ne', hc]
    · rintro ⟨p, hp, rfl⟩
      show cubeCoord (M p) ∈ wallBox r ρ
      rw [hcubeM p (hsub hp)]
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨?_, ?_, ?_⟩ <;> simp only [wallMap, wallCoord, add_sub_cancel_left]
      · rw [abs_mul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left h1 hr.le
      · rw [abs_mul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left h2 hr.le
      · have := mul_le_mul_of_nonneg_left h3 hr.le
        linarith
  -- the move
  obtain ⟨k, l, hk, hl, hkl, hlk, hkφ⟩ := exists_halfPlane_family hφ fun s z hz => (hmoved s z hz).1
  have hext : ∀ {p q : EuclideanHalfSpace 2 × ℝ}, wallCoord p = wallCoord q → p = q :=
    fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have hkfix : ∀ s p, (p ∉ standardWallBox ρ ∨ p.1.1 0 = 0) → k s p = p := fun s p hp => by
    by_contra hne
    obtain ⟨h0, h1, h2, h3⟩ := hmoved s (wallCoord p) fun h => hne (hext ((hkφ s p).trans h))
    exact hp.elim (fun hp => hp ⟨h3, h2, h1⟩) fun hp => h0 hp
  have hk0 : ∀ p, k 0 p = p := fun p => hext ((hkφ 0 p).trans (hφ.zero _))
  have hkB : ∀ s, ∀ p ∈ standardWallBox ρ, k s p ∈ standardWallBox ρ := fun s p hp => by
    by_contra hn
    have h1 := hkfix s _ (.inl hn)
    exact hn (by rw [Function.LeftInverse.injective (hlk s) h1]; exact hp)
  have hcomp : IsCompact (standardWallBox ρ) := by
    refine ((isCompact_halfSquare 3).prod isCompact_Icc).of_isClosed_subset ?_ hsub
    have hc : ∀ j : Fin 2, Continuous fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    exact (isClosed_le continuous_snd.abs continuous_const).inter
      ((isClosed_le (hc 1).abs continuous_const).inter (isClosed_le (hc 0) continuous_const))
  have hlocψ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ψ' := fun x => hψ'.isLocalDiffeomorphAt x
  have hlocf : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f :=
    Manifold.isLocalDiffeomorph_of_deriv_ne_zero hf.1 fun t => (hf.2 t).ne'
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := Manifold.exists_diffeomorph_family_implant hMinj
    (hlocψ.prodMap hlocf) hcomp hk hl hkl hlk hk0 fun s p hp => hkfix s p (.inl hp)
  have hfixb : ∀ s, ∀ q : EuclideanHalfSpace 2 × ℝ,
      q.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → Ξ s q = q := by
    intro s q hq
    by_cases hqB : q ∈ M '' standardWallBox ρ
    · obtain ⟨p, -, rfl⟩ := hqB
      have hp0 : p.1.1 0 = 0 := (hψ'.2.2.2 p.1).1 hq
      rw [hΞq, hkfix s p (.inr hp0)]
    · exact hΞout s q hqB
  obtain ⟨W', hW'⟩ := exists_isotopic_family W₂ (Ψ := Ξ) hΞ hΞ0 fun s =>
    respectsWalls_of_fix ((Ξ s).mdifferentiable (by simp)) (hfixb s)
  have himage : ⇑(Ξ 1) '' (M '' standardWallBox ρ) = M '' standardWallBox ρ := by
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨k 1 p, hkB 1 p hp, (hΞq 1 p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨M (l 1 p), mem_image_of_mem M ?_, by rw [hΞq, hkl]⟩
      by_contra hn
      have h1 := hkfix 1 _ (.inl hn)
      rw [hkl] at h1
      exact hn (h1 ▸ hp)
  have hMk : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) M := hdiff hψ'.1
  have hk1 : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (k 1) :=
    (hk.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hfun : ⇑(Ξ 1) ∘ M = M ∘ k 1 := funext (hΞq 1)
  have hbox : ∀ i, (W' i).HasPicture (M ∘ k 1) (standardWallBox ρ) (A i) (V i) (T i) := fun i => by
    rw [← hfun]
    exact ((hpic' i).mono hMinj.injOn hsub).image (Ξ 1) hMk (hW' i).2.1 (hW' i).2.2.1
      (hW' i).2.2.2
  have hkimage : (M ∘ k 1) '' standardWallBox ρ = cubeCoord ⁻¹' wallBox r ρ := by
    rw [← hfun, image_comp, himage, hpre]
  have hpoint : ∀ p ∈ standardWallBox ρ,
      cubeCoord (M (k 1 p)) = wallMap r (φ 1 (wallCoord p)) := fun p hp => by
    rw [hcubeM _ (hsub (hkB 1 p hp)), hkφ]
  have hframe : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1 ∈ standardWallBox ρ → cubeFrame (tangentPairMap (M ∘ k 1) z) = wallFrame r (φ 1) z := by
    intro z hz
    have hd := hasMFDerivAt_comp_wallCoord (p := z.1)
      ((hasFDerivAt_wallMap r _).comp (wallCoord z.1)
        ((hφ.contDiff_apply 1).differentiable (by simp) (wallCoord z.1)).hasFDerivAt)
    have hd' := (hasMFDerivAt_cubeCoord (M (k 1 z.1))).comp z.1
      ((hMk.comp hk1) z.1).hasMFDerivAt
    have hu : UniqueMDiffWithinAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (standardHalfBall ∩ k 1 ⁻¹' standardHalfBall) z.1 := by
      have hball : k 1 ⁻¹' standardHalfBall ⊇ standardHalfBall := fun p hp => by
        by_cases hpB : p ∈ standardWallBox ρ
        · exact hsub (hkB 1 p hpB)
        · show k 1 p ∈ standardHalfBall
          rwa [hkfix 1 p (.inl hpB)]
      rw [inter_eq_left.2 hball]
      exact uniqueMDiffOn_standardHalfBall _ (hsub hz)
    have heq' : EqOn (cubeCoord ∘ M ∘ k 1) ((wallMap r ∘ φ 1) ∘ wallCoord)
        (standardHalfBall ∩ k 1 ⁻¹' standardHalfBall) := fun p hp => by
      show cubeCoord (M (k 1 p)) = _
      rw [hcubeM _ hp.2, hkφ]
      rfl
    have hval := hu.eq (hd'.hasMFDerivWithinAt)
      ((hd.hasMFDerivWithinAt).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall heq') (heq' ⟨hsub hz, hsub (hkB 1 _ hz)⟩))
    refine Prod.ext (hpoint _ hz) (Prod.ext ?_ ?_)
    · exact DFunLike.congr_fun hval z.2.1
    · exact DFunLike.congr_fun hval z.2.2
  refine ⟨r, W', hr, hr', fun i => .trans _ _ _ (hiso i) (hW' i).1, fun i j => ?_, fun i => ?_,
    fun i => ?_, fun i k' => ?_, fun i k' => ?_⟩
  · have hij : AgreeOutside (M '' standardWallBox ρ) (W₂ i) (W₂ j) := by
      obtain ⟨a1, a2, a3⟩ := hagree i j
      rw [← hMψ.image_eq] at a1 a2 a3
      have hset : ∀ {Y Y' : Set (EuclideanHalfSpace 2 × ℝ)} {Z Z' : Set (EuclideanHalfSpace 2 × ℝ)},
          Y ∩ M '' standardHalfBall = M '' (Z ∩ standardHalfBall) → Z ⊆ standardWallBox ρ →
          Y \ M '' standardHalfBall = Y' \ M '' standardHalfBall →
          Y \ M '' standardWallBox ρ ⊆ Y' \ M '' standardWallBox ρ := by
        rintro Y Y' Z Z' hY hZ hd q ⟨hq, hqn⟩
        by_cases hqB : q ∈ M '' standardHalfBall
        · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hY.subset ⟨hq, hqB⟩
          exact absurd (mem_image_of_mem M (hZ hp)) hqn
        · exact ⟨(hd.subset ⟨hq, hqB⟩).1, hqn⟩
      have hfr : ∀ i j, (W₂ i).frames \ pairsOver (M '' standardHalfBall) =
            (W₂ j).frames \ pairsOver (M '' standardHalfBall) →
          (W₂ i).frames \ pairsOver (M '' standardWallBox ρ) ⊆
            (W₂ j).frames \ pairsOver (M '' standardWallBox ρ) := by
        rintro i j hd z ⟨hz, hzn⟩
        by_cases hzB : z.1 ∈ M '' standardHalfBall
        · obtain ⟨z', ⟨hz', hz'B⟩, rfl⟩ := (hpic' i).1.subset ⟨hz, hzB⟩
          have hz'n : z'.1 ∉ standardWallBox ρ := fun h => hzn (mem_image_of_mem M h)
          refine ⟨((hpic' j).1.symm.subset ⟨z', ⟨?_, hz'B⟩, rfl⟩).1, hzn⟩
          exact ((hA i j).subset ⟨hz', hz'B, hz'n⟩).1
        · exact ⟨(hd.subset ⟨hz, hzB⟩).1, hzn⟩
      exact ⟨(hfr i j a1).antisymm (hfr j i a1.symm),
        (hset (Z' := V j) (hpic' i).2.1 (hV i) a2).antisymm
          (hset (Z' := V i) (hpic' j).2.1 (hV j) a2.symm),
        fun m => (hset (Z' := T j m) ((hpic' i).2.2 m) (hT i m) (a3 m)).antisymm
          (hset (Z' := T i m) ((hpic' j).2.2 m) (hT j m) (a3 m).symm)⟩
    have := hij.image (Ξ 1) (hW' i).2.1 (hW' i).2.2.1 (hW' i).2.2.2 (hW' j).2.1 (hW' j).2.2.1
      (hW' j).2.2.2
    rwa [himage, ← hpre] at this
  · obtain ⟨h1, -, -⟩ := hbox i
    rw [hkimage] at h1
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hzB⟩
      obtain ⟨z', hz', rfl⟩ := h1.subset ⟨hz₀, hzB⟩
      exact ⟨z', hz', (hframe z' hz'.2).symm⟩
    · rintro ⟨z', hz', rfl⟩
      rw [← hframe z' hz'.2]
      obtain ⟨hm, hmB⟩ := h1.symm.subset ⟨z', hz', rfl⟩
      exact ⟨mem_image_of_mem cubeFrame hm, hmB⟩
  · obtain ⟨-, h2, -⟩ := hbox i
    rw [hkimage, inter_eq_left.2 (hV i)] at h2
    rw [← image_inter_preimage, h2, ← image_comp]
    exact image_congr fun p hp => hpoint p (hV i hp)
  · obtain ⟨-, -, h3⟩ := hbox i
    have h3' := h3 k'
    rw [hkimage, inter_eq_left.2 (hT i k')] at h3'
    rw [← image_inter_preimage, h3', ← image_comp]
    exact image_congr fun p hp => hpoint p (hT i k' hp)
  · rintro _ ⟨q, hq, rfl⟩ hqn
    rw [(hW' i).2.2.2 k'] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    obtain ⟨hcar, hb⟩ := (W₂ i).states_subset hq₀
    rw [hfixb 1 q₀ hb] at hqn ⊢
    have hnball : q₀ ∉ Prod.map ψ f '' standardHalfBall := by
      rw [← hMψ.image_eq]
      intro hB
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := ((hpic' i).2.2 k').subset ⟨hq₀, hB⟩
      exact hqn (hpre.symm.subset (mem_image_of_mem M (hT i k' hp)) :)
    have h0 : ψ 0 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
      (hψ.2.2.2 0).2 (by rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]; simp)
    have hout := hbetween i q₀ ⟨hcar, hnball⟩ hb (connectedComponentIn_halfPlane_boundary hb h0)
      (ψ 0, f (-1)) rfl (ψ 0, f 1) rfl
    have hend : ∀ t : ℝ, |t| ≤ 1 → squash (f t) = 1 / 2 + r * t := fun t ht => by
      have h00 : ((0 : EuclideanHalfSpace 2), t) ∈ standardHalfBall :=
        ⟨fun j => by rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]; simp,
          abs_le.1 (ht.trans (by norm_num))⟩
      exact congrArg Prod.fst (hcube _ h00)
    have hmono := strictMono_squash
    show r ≤ |squash q₀.2 - 1 / 2|
    rcases lt_or_gt_of_ne (fun h : q₀.2 = f (-1) => hout ⟨h.ge, h.le.trans
      ((strictMono_of_deriv_pos hf.2).monotone (by norm_num))⟩) with h | h
    · have := hmono h
      rw [hend (-1) (by norm_num)] at this
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : f 1 < q₀.2 := by
        by_contra hle
        exact hout ⟨h.le, not_lt.1 hle⟩
      have := hmono h'
      rw [hend 1 (by norm_num)] at this
      rw [abs_of_pos (by linarith)]
      linarith

end Skein.FramedWeb

end
