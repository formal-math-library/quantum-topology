/-
Moves of balanced diagrams commute with isotopies of the manifold that fix its boundary.
-/
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Lemmas.Sutured.Moves.MoveAlgebra
import Canon.Lemmas.Sutured.Moves.Transport
import Canon.Lemmas.Sutured.Slides.RealisedSystems

/-!
# Chains of moves followed by a diffeomorphism

Call a diagram carried onto a second one when an isotopy of the manifold that fixes the boundary
pointwise takes its surface and circles, in some order, to those of the second.  A move after
such an isotopy is one before it, so the diagrams joined by a chain of moves followed by such an
isotopy form classes of an equivalence relation.

## Main definitions

* `Sutured.BalancedDiagram.IsMove`: an isotopy, handleslide, stabilisation or destabilisation.
* `Sutured.BalancedDiagram.IsCarriedTo`: carried by an isotopy fixing the boundary pointwise.
* `Sutured.BalancedDiagram.IsJoinedTo`: a chain of moves, then carried.

## Main results

* `Sutured.BalancedDiagram.IsCarriedTo.exists_move`: a move after an isotopy is one before it.
* `Sutured.BalancedDiagram.IsJoinedTo.trans`, `Sutured.BalancedDiagram.IsJoinedTo.symm`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Sutured

section Images

variable {X : Type*} [TopologicalSpace X] {S b : Set X} {n m : ℕ}

/-- Homeomorphisms carry isotopies of circles to isotopies of circles. -/
theorem isCircleIsotopy_map (ψ : X ≃ₜ X) {c c' : Fin n → Circle → X}
    (h : Manifold3.IsCircleIsotopy S b c c') :
    Manifold3.IsCircleIsotopy (ψ '' S) (ψ '' b) (fun i => ψ ∘ c i) fun i => ψ ∘ c' i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨fun i => ψ ∘ F i, fun i => ψ.continuous.comp (hF i), fun i => ?_, fun i => ?_,
    fun t => ⟨fun i => ⟨ψ.isEmbedding.comp ((ht t).1 i).1, ?_⟩, fun i j hij => ?_⟩⟩
  · simp only [Function.comp_apply]
    rw [range_comp', h0, ← range_comp]
  · simp only [Function.comp_apply]
    rw [range_comp', h1, ← range_comp]
  · simp only [Function.comp_apply]
    rw [range_comp', ← image_sdiff ψ.injective]
    exact image_mono ((ht t).1 i).2
  · show Disjoint (range (ψ ∘ fun u => F i (t, u))) (range (ψ ∘ fun u => F j (t, u)))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective ψ.injective ((ht t).2 hij)

/-- Homeomorphisms carry handleslides of circles to handleslides of circles. -/
theorem isCircleHandleslide_map (ψ : X ≃ₜ X) {c c' : Fin n → Circle → X}
    (h : Manifold3.IsCircleHandleslide S b c c') :
    Manifold3.IsCircleHandleslide (ψ '' S) (ψ '' b) (fun i => ψ ∘ c i) fun i => ψ ∘ c' i := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hd, he⟩ := h
  refine ⟨i, j, hij, fun l hl => by simp only [range_comp]; rw [h1 l hl],
    ⟨ψ ∘ P, ψ.continuous.comp P.continuous⟩, ψ.isEmbedding.comp hP, ?_, fun l hli hlj => ?_, ?_⟩
  · show range (ψ ∘ P) ⊆ _
    rw [range_comp, ← image_sdiff ψ.injective]
    exact image_mono hr
  · show Disjoint (range (ψ ∘ P)) _
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective ψ.injective (hd l hli hlj)
  · show ({(ψ ∘ P) '' _, (ψ ∘ P) '' _, (ψ ∘ P) '' _} : Set (Set X)) = _
    simp only [range_comp, image_comp]
    simpa [image_insert_eq] using congrArg (Set.image fun A : Set X => ψ '' A) he

end Images

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {A B C : BalancedDiagram γ}

omit [CompactSpace M] [T2Space M] in
/-- Diffeomorphisms carry interior balls to interior balls. -/
theorem isInteriorBall_image (ψ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) {K : Set M} (h : IsInteriorBall K) :
    IsInteriorBall (ψ '' K) := by
  obtain ⟨e, he, c, r, hr, hrc, hsub, rfl⟩ := h
  refine ⟨Manifold.chartMap ψ.toHomeomorph e, Manifold.chartMap_mem_maximalAtlas ψ le_rfl he, c, r,
    hr, hrc, by rwa [Manifold.chartMap_target], ?_⟩
  rw [image_image]
  rfl

/-- An isotopy, a handleslide, a stabilisation or a destabilisation, between diagrams of any
kind. -/
def IsMove (A B : BalancedDiagram γ) : Prop :=
  IsIsotopy A B ∨ IsHandleslide A B ∨ IsStabilisation A B ∨ IsStabilisation B A

/-- Every move can be undone. -/
theorem IsMove.symm (h : IsMove A B) : IsMove B A := by
  obtain h | h | h | h := h
  exacts [Or.inl (h.symm), Or.inr (Or.inl (h.symm)),
    Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]

/-- The diagram `B` has the images under `ψ` of the surface and, in the orders `σ` and `τ`, of the
circles of `A`. -/
def HasImages (ψ : M → M) (A B : BalancedDiagram γ) (σ τ : Fin A.size ≃ Fin B.size) : Prop :=
  range B.inclusion = ψ '' range A.inclusion ∧
    ∀ i, range (B.lowerInM (σ i)) = ψ '' range (A.lowerInM i) ∧
      range (B.upperInM (τ i)) = ψ '' range (A.upperInM i)

/-- A stabilisation is carried to one by a diffeomorphism, whatever the orders of the circles. -/
theorem IsStabilisation.of_hasImages (ψ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) {A' B' : BalancedDiagram γ}
    {σA τA : Fin A.size ≃ Fin A'.size} {σB τB : Fin B.size ≃ Fin B'.size}
    (hA : HasImages ψ A A' σA τA) (hB : HasImages ψ B B' σB τB) (h : IsStabilisation A B) :
    IsStabilisation A' B' := by
  obtain ⟨hn, K, hK, ⟨⟨d⟩, hout⟩, a, e, hold, h1, h2, p, hp⟩ := h
  have hA' : A'.size = A.size := Fin.equiv_iff_eq.1 ⟨σA.symm⟩
  have hB' : B'.size = B.size := Fin.equiv_iff_eq.1 ⟨σB.symm⟩
  have hn' : B'.size = A'.size + 1 := by omega
  -- the orders of the circles of the larger diagram
  set up : (Fin A.size ≃ Fin A'.size) → Fin (A'.size + 1) ≃ Fin (A.size + 1) := fun π =>
    finSuccEquivLast.trans (π.symm.optionCongr.trans finSuccEquivLast.symm)
  have hup : ∀ (π : Fin A.size ≃ Fin A'.size) (i : Fin A'.size),
      up π i.castSucc = (π.symm i).castSucc := fun π i => by
    simp only [up, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquivLast_symm_some]
  have hlast : ∀ π : Fin A.size ≃ Fin A'.size, up π (Fin.last _) = Fin.last _ := fun π => by
    simp only [up, Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
      Option.map_none, finSuccEquivLast_symm_none]
  have hint : ψ '' interior K = interior (ψ '' K) := ψ.toHomeomorph.image_interior K
  refine ⟨hn', ψ '' K, isInteriorBall_image ψ hK, ⟨⟨?_⟩, ?_⟩,
    (up σA).trans (a.trans ((finCongr hn.symm).trans (σB.trans (finCongr hn')))),
    (up τA).trans (e.trans ((finCongr hn.symm).trans (τB.trans (finCongr hn')))),
    fun i => ?_, ?_⟩
  · exact ((Homeomorph.setCongr (by rw [hA.1, ← image_inter (injective_diffeo_coe ψ)]; rfl)).trans
      (ψ.toHomeomorph.image _).symm).trans d
  · rw [hA.1, hB.1, ← hint, ← image_sdiff (injective_diffeo_coe ψ), ← image_sdiff (injective_diffeo_coe ψ), hout]
  · obtain ⟨i₀, rfl⟩ := σA.surjective i
    obtain ⟨i₁, hi₁⟩ := τA.surjective (σA i₀)
    simp only [Equiv.trans_apply, hup, Equiv.symm_apply_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hA.2 i₀).1]
      exact disjoint_image_of_injective (injective_diffeo_coe ψ) (hold i₀).1
    · rw [← hi₁, (hA.2 i₁).2]
      exact disjoint_image_of_injective (injective_diffeo_coe ψ) (hold i₁).2.1
    · rw [(hB.2 _).1, (hA.2 i₀).1, (hold i₀).2.2.1]
    · rw [show τA.symm (σA i₀) = i₁ by rw [← hi₁, Equiv.symm_apply_apply], (hB.2 _).2,
        (hold i₁).2.2.2, ← hi₁, (hA.2 i₁).2]
  · simp only [Equiv.trans_apply, hlast, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [(hB.2 _).1, (hB.2 _).2]
    refine ⟨(image_mono h1).trans hint.le, (image_mono h2).trans hint.le, ψ p, ?_⟩
    rw [← image_inter (injective_diffeo_coe ψ), hp, image_singleton]

/-- The diagram `A` is carried onto `B` by an isotopy of the manifold that fixes the boundary
pointwise. -/
def IsCarriedTo (A B : BalancedDiagram γ) : Prop :=
  ∃ H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ t, ∀ q ∈ (𝓡∂ 3).boundary M, H t q = q) ∧
      ∃ σ τ, HasImages (H 1) A B σ τ

namespace IsCarriedTo

/-- Every diagram is carried onto itself. -/
protected theorem refl (A : BalancedDiagram γ) : IsCarriedTo A A :=
  ⟨fun _ => Diffeomorph.refl _ M ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Equiv.refl _,
    Equiv.refl _, (image_id _).symm, fun _ => ⟨(image_id _).symm, (image_id _).symm⟩⟩

/-- Isotopies run backwards carry back. -/
protected theorem symm (h : IsCarriedTo A B) : IsCarriedTo B A := by
  obtain ⟨H, hsm, h0, hb, σ, τ, hr, hc⟩ := h
  have h1 : ((H 1).symm.trans (H (1 - 1)) : M → M) = (H 1).symm := funext fun q => by simp [h0]
  refine ⟨fun t => (H 1).symm.trans (H (1 - t)), ?_, fun q => by simp, fun t q hq => ?_, σ.symm,
    τ.symm, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact hsm.comp (((contDiff_const.sub contDiff_id).comp_contMDiff contMDiff_fst).prodMk
      ((H 1).symm.contMDiff.comp contMDiff_snd))
  · rw [Diffeomorph.coe_trans, Function.comp_apply,
      show (H 1).symm q = q by conv_lhs => rw [← hb 1 q hq, (H 1).symm_apply_apply], hb _ q hq]
  · rw [h1, hr, image_image]
    simp
  · rw [h1, show range (B.lowerInM i) = range (B.lowerInM (σ (σ.symm i))) by simp, (hc _).1,
      image_image]
    simp
  · rw [h1, show range (B.upperInM i) = range (B.upperInM (τ (τ.symm i))) by simp, (hc _).2,
      image_image]
    simp

/-- Isotopies compose. -/
protected theorem trans (h : IsCarriedTo A B) (h' : IsCarriedTo B C) : IsCarriedTo A C := by
  obtain ⟨H, hsm, h0, hb, σ, τ, hr, hc⟩ := h
  obtain ⟨H', hsm', h0', hb', σ', τ', hr', hc'⟩ := h'
  refine ⟨fun t => (H t).trans (H' t), hsm'.comp (contMDiff_fst.prodMk hsm),
    fun q => by simp [h0, h0'], fun t q hq => by simp [hb t q hq, hb' t q hq], σ.trans σ',
    τ.trans τ', ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [Diffeomorph.coe_trans, image_comp, hr', hr]
  · rw [Diffeomorph.coe_trans, image_comp, Equiv.trans_apply, (hc' _).1, (hc i).1]
  · rw [Diffeomorph.coe_trans, image_comp, Equiv.trans_apply, (hc' _).2, (hc i).2]

/-- Carried diagrams are diffeomorphic compatibly up to isotopy. -/
theorem areDiffeomorphic (h : IsCarriedTo A B) : A.AreDiffeomorphic B := by
  obtain ⟨H, hsm, h0, hb, σ, τ, hr, hc⟩ := h
  have hfix : ∀ t, ∀ s : Set M, s ⊆ (𝓡∂ 3).boundary M → H t '' s = s := fun t s hs =>
    (image_congr fun q hq => hb t q (hs hq)).trans (image_id' s)
  have hR : γ.rPlus ∪ γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun q hq => by
    rw [γ.boundary_eq]
    exact Or.inl (Or.inl hq)
  have hn : B.size = A.size := Fin.equiv_iff_eq.1 ⟨σ.symm⟩
  exact ⟨H, hsm, h0, fun t => ⟨hfix t _ (subset_union_left.trans hR),
    hfix t _ (subset_union_right.trans hR), fun i => hfix t _ (by
      rintro _ ⟨z, rfl⟩
      exact γ.collar_subset i (mem_range_self (z, 0)))⟩, hr.symm, hn, σ.trans (finCongr hn),
    τ.trans (finCongr hn), fun i => ⟨by simp [(hc i).1], by simp [(hc i).2]⟩⟩

/-- **A move after an isotopy of the manifold is a move before it.** -/
theorem exists_move (h : IsCarriedTo A B) (hm : IsMove B C) :
    ∃ C', IsMove A C' ∧ IsCarriedTo C' C := by
  obtain ⟨K, hsm, h0, hb, σ, τ, hr, hc⟩ := h.symm
  -- the carried image of `C`
  set C₁ := C.pushforward (K 1) (hb 1) (preserves_of_isotopy K hsm h0)
  have hC₁r : range C₁.inclusion = K 1 '' range C.inclusion := range_comp (K 1) C.inclusion
  have hC₁ : ∀ i : Fin C.size, range (C₁.lowerInM i) = K 1 '' range (C.lowerInM i) ∧
      range (C₁.upperInM i) = K 1 '' range (C.upperInM i) := fun i =>
    ⟨(range_comp _ _ : range (K 1 ∘ (C.inclusion ∘ C.lower i)) = _),
      (range_comp _ _ : range (K 1 ∘ (C.inclusion ∘ C.upper i)) = _)⟩
  suffices key : ∀ (C' : BalancedDiagram γ) (σ' τ' : Fin C.size ≃ Fin C'.size),
      HasImages (K 1) C C' σ' τ' → IsMove A C' → ∃ C', IsMove A C' ∧ IsCarriedTo C' C by
    by_cases hn : C.size = B.size
    · -- the circles of the image are numbered as those of `A`
      obtain ⟨C', hC'n, hC'r, hC'l, hC'u⟩ := C₁.exists_renumbered
        (σ.symm.trans (finCongr hn.symm)) (τ.symm.trans (finCongr hn.symm))
      set π : (Fin B.size ≃ Fin A.size) → Fin C.size ≃ Fin C'.size := fun ρ =>
        (finCongr hn).trans (ρ.trans (finCongr hC'n.symm))
      have him : HasImages (K 1) C C' (π σ) (π τ) := ⟨hC'r.trans hC₁r, fun i =>
        ⟨by rw [hC'l, ← (hC₁ i).1]; congr 2; simp [π]; rfl,
          by rw [hC'u, ← (hC₁ i).2]; congr 2; simp [π]; rfl⟩⟩
      refine key C' _ _ him ?_
      have hAl : ∀ i, range (A.lowerInM i) = K 1 '' range (B.lowerInM (σ.symm i)) := fun i => by
        rw [← (hc _).1, Equiv.apply_symm_apply]
      have hAu : ∀ i, range (A.upperInM i) = K 1 '' range (B.upperInM (τ.symm i)) := fun i => by
        rw [← (hc _).2, Equiv.apply_symm_apply]
      have hCl : ∀ i, range (C'.lowerInM (Fin.cast hC'n.symm i)) =
          K 1 '' range (C.lowerInM (Fin.cast hn.symm (σ.symm i))) := fun i => by
        refine (congrArg range (hC'l _)).trans ((hC₁ _).1.trans ?_)
        congr 3
      have hCu : ∀ i, range (C'.upperInM (Fin.cast hC'n.symm i)) =
          K 1 '' range (C.upperInM (Fin.cast hn.symm (τ.symm i))) := fun i => by
        refine (congrArg range (hC'u _)).trans ((hC₁ _).2.trans ?_)
        congr 3
      have hrange : range B.inclusion = range C.inclusion →
          range C'.inclusion = range A.inclusion := fun h => by
        rw [hC'r, hC₁r, hr, h]
      obtain ⟨_, hBC, hl, hu⟩ | ⟨_, hBC, hs⟩ | ⟨h', -⟩ | ⟨h', -⟩ := hm
      · refine Or.inl ⟨hC'n, hrange hBC.symm, ?_, ?_⟩ <;> rw [hr, ← image_empty (K 1)]
        · refine circleIsotopy_congr
            (circleIsotopy_reindex σ.symm (isCircleIsotopy_map (K 1).toHomeomorph hl))
              (fun i => ?_) fun i => ?_
          · rw [hAl, range_comp]
            rfl
          · rw [hCl, range_comp]
            rfl
        · refine circleIsotopy_congr
            (circleIsotopy_reindex τ.symm (isCircleIsotopy_map (K 1).toHomeomorph hu))
              (fun i => ?_) fun i => ?_
          · rw [hAu, range_comp]
            rfl
          · rw [hCu, range_comp]
            rfl
      · refine Or.inr (Or.inl ⟨hC'n, hrange hBC.symm, ?_⟩)
        rw [hr, ← image_empty (K 1)]
        rcases hs with ⟨hs, he⟩ | ⟨hs, he⟩
        · refine Or.inl ⟨isCircleHandleslide_congr σ.symm (fun i => ?_) (fun i => ?_)
            (isCircleHandleslide_map (K 1).toHomeomorph hs), fun i => by rw [hCu, he, hAu]⟩
          · rw [hAl, range_comp]
            rfl
          · rw [hCl, range_comp]
            rfl
        · refine Or.inr ⟨isCircleHandleslide_congr τ.symm (fun i => ?_) (fun i => ?_)
            (isCircleHandleslide_map (K 1).toHomeomorph hs), fun i => by rw [hCl, he, hAl]⟩
          · rw [hAu, range_comp]
            rfl
          · rw [hCu, range_comp]
            rfl
      · omega
      · omega
    · refine key C₁ (Equiv.refl _) (Equiv.refl _) ⟨hC₁r, hC₁⟩ ?_
      obtain ⟨h', -⟩ | ⟨h', -⟩ | hs | hs := hm
      · exact absurd h' hn
      · exact absurd h' hn
      · exact Or.inr (Or.inr (Or.inl (hs.of_hasImages (K 1) ⟨hr, hc⟩
          (⟨hC₁r, hC₁⟩ : HasImages (K 1) C C₁ (Equiv.refl _) (Equiv.refl _)))))
      · exact Or.inr (Or.inr (Or.inr (hs.of_hasImages (K 1)
          (⟨hC₁r, hC₁⟩ : HasImages (K 1) C C₁ (Equiv.refl _) (Equiv.refl _)) ⟨hr, hc⟩)))
  intro C' σ' τ' him hmove
  exact ⟨C', hmove, IsCarriedTo.symm ⟨K, hsm, h0, hb, σ', τ', him⟩⟩

/-- A chain of moves after an isotopy of the manifold is one before it. -/
theorem exists_chain (h : IsCarriedTo A B) (hm : Relation.ReflTransGen IsMove B C) :
    ∃ C', Relation.ReflTransGen IsMove A C' ∧ IsCarriedTo C' C := by
  induction hm with
  | refl => exact ⟨A, .refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨P, hP, hPX⟩ := ih
    obtain ⟨Q, hQ, hQC⟩ := hPX.exists_move hstep
    exact ⟨Q, hP.tail hQ, hQC⟩

end IsCarriedTo

/-- The diagram `A` is *joined* to `B`: a chain of moves followed by an isotopy of the manifold
that fixes the boundary pointwise leads from `A` to `B`. -/
def IsJoinedTo (A B : BalancedDiagram γ) : Prop :=
  ∃ A', Relation.ReflTransGen IsMove A A' ∧ IsCarriedTo A' B

namespace IsJoinedTo

/-- Carried diagrams are joined. -/
theorem of_isCarriedTo (h : IsCarriedTo A B) : IsJoinedTo A B :=
  ⟨A, .refl, h⟩

/-- A move joins. -/
theorem of_move (h : IsMove A B) : IsJoinedTo A B :=
  ⟨B, .single h, IsCarriedTo.refl B⟩

/-- Joined diagrams may be joined further. -/
protected theorem trans (h : IsJoinedTo A B) (h' : IsJoinedTo B C) : IsJoinedTo A C := by
  obtain ⟨A', hA, hAB⟩ := h
  obtain ⟨B', hB, hBC⟩ := h'
  obtain ⟨A'', hA', hA''⟩ := hAB.exists_chain hB
  exact ⟨A'', hA.trans hA', hA''.trans hBC⟩

/-- Being joined is symmetric. -/
protected theorem symm (h : IsJoinedTo A B) : IsJoinedTo B A := by
  obtain ⟨A', hA, hAB⟩ := h
  refine hAB.symm.exists_chain ?_
  clear hAB
  induction hA with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

end IsJoinedTo

end BalancedDiagram

end Sutured
