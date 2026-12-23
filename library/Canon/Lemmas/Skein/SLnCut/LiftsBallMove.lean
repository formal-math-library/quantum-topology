import Canon.Lemmas.Skein.Cut.Sheet
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.SLnWeb.StandardWall
import Canon.Skein.SLn.Relations

/-!
# The lifts of the webs of a move off the wall

Pictures and agreements of webs lift along a cut map: where a parametrised region misses the
wall, a lift of a web has the picture of the web, and lifts with the same states over the wall
agree outside the preimage of a set outside which the webs agree.  So the webs of a move in an
oriented coordinate ball, or half-ball at the boundary, off the wall have lifts that form moves
of the cut surface with the same pictures, one for each choice of the states at the crossings,
which are the same for all the webs, and a linear relation between the classes of the webs of
such moves holds between the sums over lifts.

## Main results

* `Skein.IsCutMap.hasPicture_of_mem_lifts`, `Skein.IsCutMap.agreeOutside_of_mem_lifts`: the
  lifts of pictures and of agreements.
* `Skein.IsCutMap.isBallMove_of_mem_lifts`, `Skein.IsCutMap.isWallMove_of_mem_lifts`: the lifted
  moves.
* `Skein.IsCutMap.sum_smul_finsum_lifts_eq_zero`, `Skein.IsCutMap.finsum_webLifts_eq_smul`:
  relations between the sums over lifts.
-/

open scoped Manifold ContDiff
open Set

universe u

noncomputable section

namespace Skein

open FramedWeb SLnCounit

/-- Webs which agree outside a set with no point over `A` have the same crossings with `A`. -/
theorem FramedWeb.AgreeOutside.crossings_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {B : Set (S × ℝ)} {A : Set S}
    {W W' : FramedWeb I S n} (h : AgreeOutside B W W')
    (hBA : Disjoint B (Prod.fst ⁻¹' A)) : W.crossings A = W'.crossings A := by
  have key : ∀ {U U' : FramedWeb I S n}, U.frames \ pairsOver B = U'.frames \ pairsOver B →
      U.crossings A ⊆ U'.crossings A := by
    rintro U U' hU q ⟨⟨x, hx, rfl⟩, hA⟩
    exact ⟨⟨x, (hU.subset ⟨hx, fun hB => Set.disjoint_left.1 hBA hB hA⟩).1, rfl⟩, hA⟩
  exact subset_antisymm (key h.1) (key h.1.symm)

namespace IsCutMap

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}

/-- **A picture off the wall lifts.**  If `φ₁` lifts `φ` on a region whose image has no point
over the wall, the lifts of a web have in the image under `φ₁` the picture which the web has in
the image under `φ`. -/
theorem hasPicture_of_mem_lifts (hj : IsCutMap pr A) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] {φ : P → S × ℝ} {φ₁ : P → S₀ × ℝ}
    {R : Set P} (hR : UniqueMDiffOn J R) (hφ : MDifferentiable J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ)
    (hφ₁ : MDifferentiable J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ₁)
    (him : ∀ Y ⊆ R, φ₁ '' Y = Prod.map pr (id : ℝ → ℝ) ⁻¹' (φ '' Y))
    (hRA : Disjoint (φ '' R) (Prod.fst ⁻¹' A)) {W : FramedWeb (𝓡∂ 2) S n}
    {W₀ : FramedWeb (𝓡∂ 2) S₀ n} {X : Set (TangentPair J P)} {V : Set P} {T : Fin n → Set P}
    (h : W.HasPicture φ R X V T) (hW₀ : W₀ ∈ W.lifts pr) :
    W₀.HasPicture φ₁ R X V T := by
  set Φ : S₀ × ℝ → S × ℝ := Prod.map pr (id : ℝ → ℝ)
  have hpre : Φ ⁻¹' (φ '' R) = φ₁ '' R := (him _ Subset.rfl).symm
  have hpt : ∀ x ∈ R, Φ (φ₁ x) = φ x := fun x hx => by
    have h : φ₁ x ∈ Φ ⁻¹' (φ '' {x}) := by
      rw [← him {x} (singleton_subset_iff.2 hx)]
      exact ⟨x, rfl, rfl⟩
    obtain ⟨_, rfl, h⟩ := h
    exact h.symm
  have hmem : ∀ x ∈ R, ∀ p, Φ p = φ x → p = φ₁ x := fun x hx p hp => by
    have h : p ∈ φ₁ '' {x} := by
      rw [him {x} (singleton_subset_iff.2 hx)]
      exact ⟨x, rfl, hp.symm⟩
    obtain ⟨_, rfl, h⟩ := h
    exact h.symm
  have htp : ∀ a : TangentPair J P, a.1 ∈ R →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ₁ a) = tangentPairMap φ a := by
    intro a ha
    have hdΦ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (φ₁ a.1) :=
      hj.contMDiff_prodMap.mdifferentiableAt (by simp)
    have hd : mfderiv J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ a.1 =
        mfderiv J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ ∘ φ₁) a.1 := by
      rw [← mfderivWithin_eq_mfderiv (hR _ ha) (hφ a.1),
        ← mfderivWithin_eq_mfderiv (hR _ ha) (hdΦ.comp a.1 (hφ₁ a.1))]
      exact mfderivWithin_congr (fun x hx => (hpt x hx).symm) (hpt _ ha).symm
    rw [mfderiv_comp a.1 hdΦ (hφ₁ a.1)] at hd
    exact tangentPair_ext (hpt _ ha)
      (congrArg (fun L : E' →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L a.2.1) hd).symm
      (congrArg (fun L : E' →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L a.2.2) hd).symm
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hW₀.1]
    ext ⟨p, v, f⟩
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ⟨haX, haR⟩, he⟩ := h.1.subset
        ⟨h1, (show p ∈ Φ ⁻¹' (φ '' R) by rw [hpre]; exact h2)⟩
      obtain rfl := hmem a.1 haR p (congrArg Sigma.fst he).symm
      exact ⟨a, ⟨haX, haR⟩, tangentPairMap_injective (hj.injective_mfderiv_prodMap (φ₁ a.1))
        ((htp a haR).trans he)⟩
    · rintro ⟨a, ⟨haX, haR⟩, ha⟩
      rw [← ha]
      refine ⟨?_, mem_image_of_mem φ₁ haR⟩
      rw [mem_preimage, htp a haR]
      exact (h.1.symm.subset ⟨a, ⟨haX, haR⟩, rfl⟩).1
  · rw [hW₀.2.1, ← hpre, ← preimage_inter, h.2.1, him _ inter_subset_right]
  · ext p
    constructor
    · rintro ⟨hk, hp⟩
      rw [← hpre] at hp
      rcases (hj.mem_boundary_iff _).1 (W₀.states_subset hk).2 with hb | hA
      · obtain ⟨x, hx, hxp⟩ := (h.2.2 k).subset ⟨(hW₀.2.2.1 k p hb).1 hk, hp⟩
        exact ⟨x, hx, (hmem x hx.2 p hxp.symm).symm⟩
      · exact absurd hA (Set.disjoint_left.1 hRA hp)
    · rintro ⟨x, hx, rfl⟩
      have hk : Φ (φ₁ x) ∈ W.states k := by
        rw [hpt x hx.2]
        exact ((h.2.2 k).symm.subset (mem_image_of_mem φ hx)).1
      exact ⟨(hW₀.2.2.1 k _ (W.states_subset hk).2).2 hk, mem_image_of_mem φ₁ hx.2⟩

/-- **Agreement lifts.**  Lifts with the same states over the wall of webs which agree outside a
set agree outside its preimage. -/
theorem agreeOutside_of_mem_lifts (hj : IsCutMap pr A) {B : Set (S × ℝ)}
    {W W' : FramedWeb (𝓡∂ 2) S n} {W₀ W₀' : FramedWeb (𝓡∂ 2) S₀ n} (h : AgreeOutside B W W')
    (hW₀ : W₀ ∈ W.lifts pr) (hW₀' : W₀' ∈ W'.lifts pr)
    (hst : ∀ k p, pr p.1 ∈ A → (p ∈ W₀.states k ↔ p ∈ W₀'.states k)) :
    AgreeOutside (Prod.map pr (id : ℝ → ℝ) ⁻¹' B) W₀ W₀' := by
  set Φ : S₀ × ℝ → S × ℝ := Prod.map pr (id : ℝ → ℝ)
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [hW₀.1, hW₀'.1]
    exact congrArg (preimage (tangentPairMap Φ)) h.1
  · rw [hW₀.2.1, hW₀'.2.1]
    exact congrArg (preimage Φ) h.2.1
  · ext p
    constructor
    all_goals
      rintro ⟨hk, hp⟩
      refine ⟨?_, hp⟩
      rcases (hj.mem_boundary_iff _).1 (FramedWeb.states_subset _ hk).2 with hb | hA
    · exact (hW₀'.2.2.1 k p hb).2 ((h.2.2 k).subset ⟨(hW₀.2.2.1 k p hb).1 hk, hp⟩).1
    · exact (hst k p hA).1 hk
    · exact (hW₀.2.2.1 k p hb).2 ((h.2.2 k).symm.subset ⟨(hW₀'.2.2.1 k p hb).1 hk, hp⟩).1
    · exact (hst k p hA).2 hk

/-- **A move in a ball off the wall lifts to a move.**  Lifts of the webs of the move with the
same states over the wall are the webs of a move of the cut surface with the same pictures. -/
theorem isBallMove_of_mem_lifts (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφA : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' A)) {ι : Type*}
    {W : ι → FramedWeb (𝓡∂ 2) S n} {W₀ : ι → FramedWeb (𝓡∂ 2) S₀ n}
    {P : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hpic : ∀ i, (W i).HasPicture φ standardBall (P i) (V i) fun _ => ∅)
    (hout : ∀ i j, AgreeOutside (φ '' standardBall) (W i) (W j))
    (hW₀ : ∀ i, W₀ i ∈ (W i).lifts pr)
    (hst : ∀ i j k p, pr p.1 ∈ A → (p ∈ (W₀ i).states k ↔ p ∈ (W₀ j).states k)) :
    IsBallMove o₀ W₀ P V := by
  obtain ⟨φ₁, hφ₁, him⟩ := hj.exists_isOrientedBall_lift hjo hφ hφA
  refine ⟨φ₁, hφ₁, fun i => hj.hasPicture_of_mem_lifts uniqueMDiffOn_standardBall
    (hφ.1.mdifferentiable (by simp)) (hφ₁.1.mdifferentiable (by simp)) him hφA (hpic i) (hW₀ i),
    fun i j => ?_⟩
  rw [him _ Subset.rfl]
  exact hj.agreeOutside_of_mem_lifts (hout i j) (hW₀ i) (hW₀ j) (hst i j)

/-- **A move in a half-ball off the wall lifts to a move.**  Lifts of the webs of the move with
the same states over the wall are the webs of a move at a wall of the cut surface with the same
pictures. -/
theorem isWallMove_of_mem_lifts (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr)
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f)
    (hψA : Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' A)) {ι : Type*}
    {W : ι → FramedWeb (𝓡∂ 2) S n} {W₀ : ι → FramedWeb (𝓡∂ 2) S₀ n}
    {P : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hpic : ∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (P i) (V i) (T i))
    (hout : ∀ i j, AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W j))
    (hno : ∀ i, NoEndBetween (𝓡∂ 2) ((W i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)})
    (hW₀ : ∀ i, W₀ i ∈ (W i).lifts pr)
    (hst : ∀ i j k p, pr p.1 ∈ A → (p ∈ (W₀ i).states k ↔ p ∈ (W₀ j).states k)) :
    IsWallMove o₀ W₀ P V T := by
  obtain ⟨ψ₁, hψ₁, hlift, him⟩ := hj.exists_isOrientedHalfDisc_lift hjo hψ hψA
  have h0 : pr (ψ₁ 0) = ψ 0 := hlift 0 fun k => by
    rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]
    simp
  have hdiff : ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      [IsManifold (𝓡∂ 2) ∞ M] {χ : EuclideanHalfSpace 2 → M},
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ →
      MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ f) :=
    fun hχ => (hχ.prodMap hf.1.contMDiff).mdifferentiable (by simp)
  refine ⟨ψ₁, f, hψ₁, hf, fun i => hj.hasPicture_of_mem_lifts uniqueMDiffOn_standardHalfBall
    (hdiff hψ.1) (hdiff hψ₁.1) him hψA (hpic i) (hW₀ i), fun i j => ?_,
    fun i p hp hpb hc q hq q' hq' => ?_⟩
  · rw [him _ Subset.rfl]
    exact hj.agreeOutside_of_mem_lifts (hout i j) (hW₀ i) (hW₀ j) (hst i j)
  · have hb : pr (ψ₁ 0) ∈ (𝓡∂ 2).boundary S := by
      rw [h0]
      exact (hψ.2.2.2 0).2 rfl
    refine hj.noEndBetween hb (h0.symm ▸ hno i) p ?_ hpb hc q ?_ q' ?_
    · rw [him _ Subset.rfl] at hp
      exact ⟨(hj.mem_carrier_of_mem_lifts (hW₀ i)).1 hp.1, hp.2⟩
    · rw [mem_singleton_iff.1 hq]
      exact Prod.ext rfl rfl
    · rw [mem_singleton_iff.1 hq']
      exact Prod.ext rfl rfl

/-- **A relation between webs off the wall holds between the sums over lifts.**  If webs with
lifts have the same crossings, and `f` satisfies a linear relation on lifts with the same states
over the wall, the sums over lifts satisfy it. -/
theorem sum_smul_finsum_lifts_eq_zero {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (hj : IsCutMap pr A) {ι : Type*} [Fintype ι] {W : ι → FramedWeb (𝓡∂ 2) S n}
    (hW : ∀ i, ((W i).lifts pr).Nonempty)
    (hcr : ∀ i j, (W i).crossings A = (W j).crossings A)
    {f : FramedWeb (𝓡∂ 2) S₀ n → M} {r : ι → R}
    (hf : ∀ W₀ : ι → FramedWeb (𝓡∂ 2) S₀ n, (∀ i, W₀ i ∈ (W i).lifts pr) →
      (∀ i j k p, pr p.1 ∈ A → (p ∈ (W₀ i).states k ↔ p ∈ (W₀ j).states k)) →
      ∑ i, r i • f (W₀ i) = 0) :
    ∑ i, r i • ∑ᶠ T ∈ (W i).lifts pr, f T = 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  choose L hL using fun i => hj.exists_liftsEquiv (hW i)
  have := (hj.finite_crossings (hW i₀)).to_subtype
  have := Fintype.ofFinite ((W i₀).crossings A → Fin n)
  let e : ∀ i, ((W i₀).crossings A → Fin n) ≃ ((W i).crossings A → Fin n) := fun i =>
    Equiv.arrowCongr (Equiv.setCongr (hcr i₀ i)) (Equiv.refl _)
  have hsum : ∀ i, ∑ᶠ T ∈ (W i).lifts pr, f T = ∑ σ, f (L i (e i σ)).1 := fun i => by
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv ((e i).trans (L i)),
      finsum_eq_sum_of_fintype]
    rfl
  simp only [hsum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => hf _ (fun i => (L i (e i σ)).2) fun i j k p hA => ?_
  rw [hL i _ k p hA, hL j _ k p hA]
  exact ⟨fun ⟨hc, hk⟩ => ⟨hcr i j ▸ hc, hk⟩, fun ⟨hc, hk⟩ => ⟨hcr j i ▸ hc, hk⟩⟩

/-- **Relations in a ball off the wall hold between sums over lifts.**  If the two webs of a move
with given pictures differ by the factor `C` under `f`, so do the sums over the lifts of two
webs with lifts that differ by the pictures in a ball off the wall. -/
theorem finsum_webLifts_eq_smul {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr) {f : FramedWeb (𝓡∂ 2) S₀ n → M}
    {P : Fin 2 → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))} {C : R}
    (hrel : ∀ W : Fin 2 → FramedWeb (𝓡∂ 2) S₀ n, IsBallMove o₀ W P V → f (W 0) = C • f (W 1))
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφA : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' A)) {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : (W.lifts pr).Nonempty) (hW' : (W'.lifts pr).Nonempty)
    (h : W.HasPicture φ standardBall (P 0) (V 0) fun _ => ∅)
    (h' : W'.HasPicture φ standardBall (P 1) (V 1) fun _ => ∅)
    (hout : AgreeOutside (φ '' standardBall) W W') :
    ∑ᶠ T ∈ W.lifts pr, f T = C • ∑ᶠ T ∈ W'.lifts pr, f T := by
  classical
  have hout' : AgreeOutside (φ '' standardBall) W' W :=
    ⟨hout.1.symm, hout.2.1.symm, fun k => (hout.2.2 k).symm⟩
  have hcr : W'.crossings A = W.crossings A := hout'.crossings_eq hφA
  obtain ⟨L, hL⟩ := hj.exists_liftsEquiv hW
  obtain ⟨L', hL'⟩ := hj.exists_liftsEquiv hW'
  have := (hj.finite_crossings hW).to_subtype
  have := Fintype.ofFinite (W.crossings A → Fin n)
  set e : (W.crossings A → Fin n) ≃ (W'.crossings A → Fin n) :=
    Equiv.arrowCongr (Equiv.setCongr hcr.symm) (Equiv.refl _) with he
  rw [← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp_equiv L, ← finsum_comp_equiv (e.trans L'), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => hrel ![(L σ).1, (L' (e σ)).1] ?_
  refine hj.isBallMove_of_mem_lifts hjo hφ hφA (W := ![W, W'])
    (Fin.forall_fin_two.2 ⟨h, h'⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨⟨rfl, rfl, fun _ => rfl⟩, hout⟩,
      Fin.forall_fin_two.2 ⟨hout', ⟨rfl, rfl, fun _ => rfl⟩⟩⟩)
    (Fin.forall_fin_two.2 ⟨(L σ).2, (L' (e σ)).2⟩) ?_
  have key : ∀ k (p : S₀ × ℝ), pr p.1 ∈ A →
      (p ∈ (L σ).1.states k ↔ p ∈ (L' (e σ)).1.states k) := fun k p hA => by
    rw [hL σ k p hA, hL' (e σ) k p hA]
    exact ⟨fun ⟨hc, hk⟩ => ⟨hcr ▸ hc, hk⟩, fun ⟨hc, hk⟩ => ⟨hcr ▸ hc, hk⟩⟩
  exact Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun _ _ _ => Iff.rfl, key⟩,
      Fin.forall_fin_two.2 ⟨fun k p hA => (key k p hA).symm, fun _ _ _ => Iff.rfl⟩⟩

end IsCutMap

end Skein
