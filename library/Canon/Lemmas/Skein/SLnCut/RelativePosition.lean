import Canon.Lemmas.Skein.SLnCut.GeneralPosition
import Canon.Lemmas.Skein.SLnCut.LiftsCrossings
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.SweepValue

/-!
# General position relative to a picture

Finitely many webs which agree outside a compact set with no point over the wall, and are given
pictures inside it, are isotopic to webs with the same pictures which agree outside the set and
have lifts.  One slide makes the curves of all the webs transverse to the wall, one shear
separates the heights of the crossings, and one turning makes the framings upward there; all
three do nothing over the set, and the turning depends only on oriented framed points.

## Main results

* `Skein.FramedWeb.AgreeOutside.mem_carrier`: common points outside the set.
* `Skein.FramedWeb.HasPicture.image_of_fix`: diffeomorphisms fixing a picture.
* `Skein.IsCutMap.exists_isotopic_lifts_nonempty_of_hasPicture`: the position.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

noncomputable section

namespace Skein

open KRel SLnCut

namespace FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {W W' V V' : FramedWeb I S n} {B : Set (S × ℝ)}

/-- Webs agreeing outside a set have the same points outside it. -/
theorem AgreeOutside.mem_carrier (h : AgreeOutside B W W') {p : S × ℝ} (hp : p ∈ W.carrier)
    (hB : p ∉ B) : p ∈ W'.carrier :=
  let ⟨x, hx, hxp⟩ := hp
  ⟨x, (h.1.subset ⟨hx, fun hxB => hB (hxp ▸ hxB)⟩).1, hxp⟩

/-- A diffeomorphism which fixes the points of a picture carries it to the same picture. -/
theorem HasPicture.image_of_fix {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {φ : P → S × ℝ} {R : Set P}
    {A : Set (TangentPair J P)} {X : Set P} {T : Fin n → Set P}
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hR : UniqueMDiffOn J R) (hφ : MDifferentiable J (I.prod 𝓘(ℝ, ℝ)) φ)
    (hfix : ∀ p ∈ φ '' R, Φ p = p) (h : W.HasPicture φ R A X T)
    (hf : W'.frames = tangentPairMap Φ '' W.frames) (hv : W'.vertices = Φ '' W.vertices)
    (hs : ∀ k, W'.states k = Φ '' W.states k) : W'.HasPicture φ R A X T :=
  (h.image Φ hφ hf hv hs).congr hR ((Φ.mdifferentiable (by simp)).comp hφ) hφ
    fun p hp => (hfix _ (mem_image_of_mem φ hp)).symm

/-- A diffeomorphism which fixes a set carries webs agreeing outside it to such webs. -/
theorem AgreeOutside.image_of_fix (h : AgreeOutside B W V)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (hfix : ∀ p ∈ B, Φ p = p)
    (hWf : W'.frames = tangentPairMap Φ '' W.frames) (hWv : W'.vertices = Φ '' W.vertices)
    (hWs : ∀ k, W'.states k = Φ '' W.states k) (hVf : V'.frames = tangentPairMap Φ '' V.frames)
    (hVv : V'.vertices = Φ '' V.vertices) (hVs : ∀ k, V'.states k = Φ '' V.states k) :
    AgreeOutside B W' V' := by
  have hB : Φ '' B = B := by rw [image_congr hfix, image_id']
  exact hB ▸ h.image Φ hWf hWv hWs hVf hVv hVs

/-- A diffeomorphism which fixes the points over the boundary keeps those of the web there. -/
theorem mem_carrier_image_iff (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hf : W'.frames = tangentPairMap Φ '' W.frames) {p : S × ℝ} (hp : Φ p = p) :
    p ∈ W'.carrier ↔ p ∈ W.carrier := by
  rw [carrier_image Φ hf]
  refine ⟨?_, fun h => ⟨p, h, hp⟩⟩
  rintro ⟨q, hq, hqp⟩
  obtain rfl : q = p := Φ.injective (hqp.trans hp.symm)
  exact hq

end FramedWeb

namespace IsCutMap

open FramedWeb

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S} {n : ℕ}

/-- **General position relative to a picture.**  Finitely many webs which agree outside the
compact image of a region with no point over the wall, and have pictures in it, are isotopic to
webs with lifts which have the same pictures, agree outside the image and have the same points
over the boundary. -/
theorem exists_isotopic_lifts_nonempty_of_hasPicture [T2Space S₀] [T2Space S]
    (hj : IsCutMap pr A) (hn : 0 < n)
    (hone : ∀ L : Set S, IsCompact L → ∃ e ψ, IsWallChart o A e ψ ∧ L ∩ A ⊆ e.source)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    {φ : P → S × ℝ} {R : Set P} (hR : UniqueMDiffOn J R)
    (hφ : MDifferentiable J ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ) (hRc : IsCompact (φ '' R))
    (hRA : Disjoint (φ '' R) (Prod.fst ⁻¹' A)) {ι : Type*} [Finite ι]
    {W : ι → FramedWeb (𝓡∂ 2) S n} {X : ι → Set (TangentPair J P)} {V : ι → Set P}
    {T : ι → Fin n → Set P} (hpic : ∀ i, (W i).HasPicture φ R (X i) (V i) (T i))
    (hout : ∀ i j, AgreeOutside (φ '' R) (W i) (W j)) :
    ∃ W' : ι → FramedWeb (𝓡∂ 2) S n,
      (∀ i, (W i).Isotopic (W' i) ∧ ((W' i).lifts pr).Nonempty ∧
        (W' i).HasPicture φ R (X i) (V i) (T i) ∧
        ∀ p : S × ℝ, p.1 ∈ (𝓡∂ 2).boundary S → (p ∈ (W' i).carrier ↔ p ∈ (W i).carrier)) ∧
      ∀ i j, AgreeOutside (φ '' R) (W' i) (W' j) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨W, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hA := hj.isClosed_wall
  have hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, ψ, hψ, h⟩ := hone {x} isCompact_singleton
    exact ⟨e, ψ, hψ, h ⟨rfl, hx⟩⟩
  set B : Set (S × ℝ) := φ '' R
  set Q : Set S := Prod.fst '' B
  have hQ : _root_.IsClosed Q := (hRc.image continuous_fst).isClosed
  have hQA : Disjoint Q A := Set.disjoint_left.2 fun _ ⟨p, hp, hpx⟩ hx =>
    Set.disjoint_left.1 hRA hp (show p.1 ∈ A from hpx ▸ hx)
  choose nC nE c e s hp hf hv hs using fun i => (W i).exists_param
  -- transversality
  obtain ⟨Ψ, hΨ, hΨ0, hΨfix, hΨQ, htr⟩ :=
    exists_diffeomorph_family_isTransverseOver (o := o) hA hchart
      (κ := Σ i, Fin (nC i) ⊕ Fin (nE i)) (γ := fun k => drawnCurve (c k.1) (e k.1) k.2)
      (D := fun k => drawnDomain k.2)
      (fun k t ht => by
        obtain ⟨i, a | j⟩ := k
        · exact (contMDiffOn_univ.1 ((hp i).1 a).1.1) t
        · exact ((hp i).2.1 j).1.1.contMDiffAt (mem_interior_iff_mem_nhds.1 ht))
      (fun k => by
        obtain ⟨i, a | j⟩ := k
        · simp [drawnDomain]
        · refine (Set.toFinite ({0, 1} : Set ℝ)).subset ?_
          rintro t ⟨ht, hti⟩
          simp only [drawnDomain, Sum.elim_inr, interior_Icc, mem_Ioo, not_and, not_lt] at ht hti
          rcases eq_or_lt_of_le ht.1 with h' | h'
          · exact .inl h'.symm
          · exact .inr (le_antisymm ht.2 (hti h')))
      (fun k => by
        obtain ⟨i, a | j⟩ := k
        · have hper : Periodic (drawnCurve (c i) (e i) (.inl a)) 1 := fun t =>
            congrArg Bundle.TotalSpace.proj (((hp i).1 a).2.1 t)
          simp only [drawnDomain, Sum.elim_inl]
          rw [image_univ, ← hper.image_Icc one_pos 0, zero_add]
          exact isCompact_Icc.image_of_continuousOn
            (((hp i).1 a).1.1.continuousOn.mono (subset_univ _))
        · exact isCompact_Icc.image_of_continuousOn ((hp i).2.1 j).1.1.continuousOn)
      hQ hQA
  choose W₁ hi₁ hf₁ hv₁ hs₁ using fun i => (W i).exists_isotopic_image hΨ hΨ0
    fun v => respectsWalls_of_fix ((Ψ v).mdifferentiable (by simp)) (hΨfix v)
  set c₁ := fun i => moved (Ψ 1) (c i) with hc₁
  set e₁ := fun i => moved (Ψ 1) (e i) with he₁
  have hp₁ : ∀ i, IsWebParam n (c₁ i) (e₁ i) := fun i =>
    (hp i).tangentMap_diffeomorph (Ψ 1) (hΨfix 1)
  have htrc : ∀ i a t, (c₁ i a t).proj.1 ∈ A →
      IsTransverseAtB (𝓡∂ 2) A (fun t => (c₁ i a t).proj.1) t := fun i a t ht => by
    obtain ⟨-, e', ψ', hψ', hsrc, hd⟩ := htr ⟨i, .inl a⟩ t trivial ht trivial
    exact isTransverseAtB_of_deriv_ne_zero hψ' hsrc hd
  have htre : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, (e₁ i j t).proj.1 ∈ A →
      t ∈ Ioo (0 : ℝ) 1 ∧ IsTransverseAtB (𝓡∂ 2) A (fun t => (e₁ i j t).proj.1) t :=
    fun i j t ht hA' => by
      obtain ⟨hint, e', ψ', hψ', hsrc, hd⟩ := htr ⟨i, .inr j⟩ t ht hA' trivial
      simp only [drawnDomain, Sum.elim_inr, interior_Icc] at hint
      exact ⟨hint, isTransverseAtB_of_deriv_ne_zero hψ' hsrc hd⟩
  have hend₁ : ∀ i x, (endFrame (e₁ i) x).proj.1 ∉ A := fun i x hx => by
    obtain ⟨j, b⟩ := x
    have h' := (htre i j (endTime b) (by cases b <;> simp [endTime]) hx).1
    cases b <;> simp [endTime] at h'
  -- distinct heights
  set P₁ : Set (S × ℝ) := ⋃ i, {p | p ∈ Sigma.fst '' webFrames (c₁ i) (e₁ i) ∧ p.1 ∈ A}
  have hPfin : P₁.Finite := finite_iUnion fun i =>
    finite_webPoints_over hA (hp₁ i) (htrc i) (htre i)
  have hPA : ∀ p ∈ P₁, p.1 ∈ A := fun p hp' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
    exact hi.2
  obtain ⟨Φ, hΦ, hΦ0, hΦfix, hΦQ, hΦv, hΦinj⟩ :=
    exists_diffeomorph_family_injOn_snd hchart hPfin hPA hQ hQA
  choose W₂ hi₂ hf₂ hv₂ hs₂ using fun i => (W₁ i).exists_isotopic_image hΦ hΦ0
    fun v => respectsWalls_of_fix ((Φ v).mdifferentiable (by simp)) (hΦfix v)
  set c₂ := fun i => moved (Φ 1) (c₁ i) with hc₂
  set e₂ := fun i => moved (Φ 1) (e₁ i) with he₂
  have hp₂ : ∀ i, IsWebParam n (c₂ i) (e₂ i) := fun i =>
    (hp₁ i).tangentMap_diffeomorph (Φ 1) (hΦfix 1)
  have hF₁ : ∀ i, (W₁ i).frames = webFrames (c₁ i) (e₁ i) := fun i =>
    (hf₁ i).trans ((congrArg _ (hf i)).trans (webFrames_moved (hp i) (Ψ 1)).symm)
  have hF₂ : ∀ i, (W₂ i).frames = webFrames (c₂ i) (e₂ i) := fun i =>
    (hf₂ i).trans ((congrArg _ (hF₁ i)).trans (webFrames_moved (hp₁ i) (Φ 1)).symm)
  have hV₂ : ∀ i, (W₂ i).vertices = webVertices (e₂ i) := fun i => by
    rw [hv₂, hv₁, hv i]
    exact ((webVertices_moved (e := e₁ i) (Φ 1)).trans
      (congrArg _ (webVertices_moved (e := e i) (Ψ 1)))).symm
  have hend₂ : ∀ i x, (endFrame (e₂ i) x).proj.1 ∉ A := fun i x => by
    show (Φ 1 (endFrame (e₁ i) x).proj).1 ∉ A
    rw [hΦv]
    exact hend₁ i x
  have hmem : ∀ i, ∀ p ∈ Sigma.fst '' webFrames (c₂ i) (e₂ i), p.1 ∈ A →
      ∃ a ∈ P₁, Φ 1 a = p := by
    intro i p hp' hpA
    rw [hc₂, he₂, webFrames_moved (hp₁ i)] at hp'
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp'
    exact ⟨x.1, mem_iUnion.2 ⟨i, ⟨x, hx, rfl⟩, hΦv 1 x.1 ▸ hpA⟩, rfl⟩
  have hT : ∀ i, IsTransversePosition A (c₂ i) (e₂ i) := fun i => by
    refine ⟨hend₂ i, fun a t => ?_, fun j t ht => ?_, fun p hp' q hq hpA hqA _ hpq => ?_⟩
    · show (Φ 1 (c₁ i a t).proj).1 ∈ A →
        IsTransverseAtB (𝓡∂ 2) A (fun t => (Φ 1 (c₁ i a t).proj).1) t
      simp only [hΦv]
      exact htrc i a t
    · show (Φ 1 (e₁ i j t).proj).1 ∈ A →
        IsTransverseAtB (𝓡∂ 2) A (fun t => (Φ 1 (e₁ i j t).proj).1) t
      simp only [hΦv]
      exact fun h => (htre i j t (Ioo_subset_Icc_self ht) h).2
    · obtain ⟨a, ha, rfl⟩ := hmem i p hp' hpA
      obtain ⟨b, hb, rfl⟩ := hmem i q hq hqA
      exact congrArg (Φ 1) (hΦinj ha hb hpq)
  -- the upward framing
  obtain ⟨ch, ψ, hψ, hch⟩ := hone (Prod.fst '' P₁) (hPfin.image Prod.fst).isCompact
  have hran : ∀ i, ∀ p ∈ Sigma.fst '' webFrames (c₂ i) (e₂ i), p.1 ∈ A → p ∈ range ψ :=
    fun i p hp' hpA => by
      obtain ⟨a, ha, rfl⟩ := hmem i p hp' hpA
      exact hψ.mem_range_iff.2 (hch ⟨⟨a, ha, (hΦv 1 a).symm⟩, hpA⟩)
  have hBfix₁ : ∀ p ∈ B, Ψ 1 p = p := fun p hp' => hΨQ 1 p ⟨p, hp', rfl⟩
  have hBfix₂ : ∀ p ∈ B, Φ 1 p = p := fun p hp' => hΦQ 1 p ⟨p, hp', rfl⟩
  have hout₂ : ∀ i j, AgreeOutside B (W₂ i) (W₂ j) := fun i j =>
    ((hout i j).image_of_fix (Ψ 1) hBfix₁ (hf₁ i) (hv₁ i) (hs₁ i) (hf₁ j) (hv₁ j)
      (hs₁ j)).image_of_fix (Φ 1) hBfix₂ (hf₂ i) (hv₂ i) (hs₂ i) (hf₂ j) (hv₂ j) (hs₂ j)
  obtain ⟨K, β, θ, hturn, hKN⟩ := exists_isTurning_of_isTransversePosition hψ hA (hp₂ i₀) (hT i₀)
    (hran i₀) (N := ψ ⁻¹' Bᶜ) (hRc.isClosed.isOpen_compl.preimage hψ.isFibreChart.contMDiff.continuous)
    fun q _ hqA hqB => Set.disjoint_left.1 hRA hqB hqA
  have hturn' : ∀ i, IsTurning A ψ K β θ (W₂ i).frames (W₂ i).vertices := fun i => by
    rw [← hF₂ i₀, ← hV₂ i₀] at hturn
    refine ⟨hturn.isCompact, hturn.continuous_β, hturn.continuous_θ, hturn.mem_Icc,
      hturn.eq_zero, fun q hq hqv => ?_, fun x hx q hq hqx => ?_, fun p hp' hpA => ?_⟩
    · exact hturn.notMem_vertices q hq ((hout₂ i i₀).2.1.subset ⟨hqv, hKN hq⟩).1
    · exact hturn.frames x ((hout₂ i i₀).1.subset
        ⟨hx, fun hxB => hKN hq (show ψ q ∈ B from hqx ▸ hxB)⟩).1 q hq hqx
    · exact hturn.one p ((hout₂ i i₀).mem_carrier hp'
        fun hpB => Set.disjoint_left.1 hRA hpB hpA) hpA
  choose W₃ hd₃ hf₃ hv₃ hs₃ using fun i => IsTurning.exists_turned hψ (hturn' i)
  have hturnB : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      x.1 ∈ B → turnPair ψ β θ x = x := fun x hx =>
    tangentPair_ext rfl rfl (turnFraming_eq_self hψ.isFibreChart _ _ fun q hq =>
      hturn.eq_zero q fun hqK => hKN hqK (show ψ q ∈ B from hq ▸ hx))
  refine ⟨W₃, fun i => ⟨.trans _ _ _ (hi₁ i) (.trans _ _ _ (hi₂ i) (.rel _ _ (hd₃ i))), ?_, ?_,
    fun p hpb => ?_⟩, fun i j => ?_⟩
  · have h := hturn' i
    rw [hF₂ i, hV₂ i] at h
    refine hj.lifts_nonempty_of_isTransverseDrawing hn (h.isWebParam hψ (hp₂ i))
      (h.isTransverseDrawing hψ (hT i)) ?_ ?_
    · rw [(h.isTurnableDrawing hψ).webFrames_turn hψ, hf₃, hF₂]
    · have hend : ∀ x, endFrame (fun j => turnCurve ψ β θ (e₂ i j) (Icc 0 1)) x =
          endFrame (e₂ i) x := endFrame_turn hψ (h.isTurnableDrawing hψ).ends
      rw [hv₃, hV₂]
      simp only [webVertices, hend]
  · obtain ⟨h1, h2, h3⟩ : (W₂ i).HasPicture φ R (X i) (V i) (T i) :=
      ((hpic i).image_of_fix (Ψ 1) hR hφ hBfix₁ (hf₁ i) (hv₁ i) (hs₁ i)).image_of_fix
        (Φ 1) hR hφ hBfix₂ (hf₂ i) (hv₂ i) (hs₂ i)
    refine ⟨?_, (hv₃ i).symm ▸ h2, fun k => (hs₃ i).symm ▸ h3 k⟩
    rw [← h1, hf₃]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hB⟩
      rw [hturnB y hB]
      exact ⟨hy, hB⟩
    · rintro ⟨hy, hB⟩
      exact ⟨⟨x, hy, hturnB x hB⟩, hB⟩
  · have hc : (W₃ i).carrier = (W₂ i).carrier := by
      rw [carrier, carrier, hf₃, image_image]
      rfl
    rw [hc, mem_carrier_image_iff (Φ 1) (hf₂ i) (hΦfix 1 p hpb),
      mem_carrier_image_iff (Ψ 1) (hf₁ i) (hΨfix 1 p hpb)]
  · obtain ⟨h1, h2, h3⟩ := hout₂ i j
    refine ⟨?_, by rw [hv₃, hv₃, h2], fun k => by rw [hs₃, hs₃, h3]⟩
    have key : ∀ F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
        turnPair ψ β θ '' F \ pairsOver B = turnPair ψ β θ '' (F \ pairsOver B) := fun F => by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hB⟩
        exact ⟨y, ⟨hy, hB⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hB⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hB⟩
    rw [hf₃, hf₃, key, key, h1]

end IsCutMap

end Skein
