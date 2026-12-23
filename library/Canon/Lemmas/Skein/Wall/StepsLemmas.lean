/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.WallEquiv
import Canon.Lemmas.Skein.Wall.WallIsotopy

/-!
# Wall steps, vertical realisations and the cores

First consequences of the definitions of `Canon/Lemmas/Skein/Wall/Steps.lean`.

The position of a germ of a tangle with respect to a wall, and the events of a family of germs at
the wall, are read off the cores on their parameters; so they pass to every germ, or family of
germs, with the same cores (`Skein.KRel.SameCores`), for instance to the germs obtained by
turning the bands about their cores.  A vertical realisation of a germ is a stated tangle
transverse to the wall, and it is a vertical realisation of every framing in the class of the
germ.

## Main results

* `Skein.KRel.IsCoreTransverse.of_sameCores_on`,
  `Skein.KRel.HasDistinctWallHeights.of_sameCores_on`: the two halves of good position depend
  only on the cores.
* `Skein.KRel.IsWallTangency.of_sameCores_on`, `Skein.KRel.IsWallHeightExchange.of_sameCores_on`,
  `Skein.KRel.IsWallStep.of_sameCores_on`: the events of a family at the wall, and being a wall
  step, depend only on the cores.
* `Skein.KRel.IsVerticalRealisation.isWallTransverse`: a vertical realisation is transverse to
  the wall.
* `Skein.KRel.IsVerticalRealisation.of_framingHomotopic`: a vertical realisation of a germ is a
  vertical realisation of every framing in its class.
* `Skein.KRel.IsTangleGermFamily.exists_isWallIsotopic_of`: the two ends of a family of germs
  which is vertical at the wall and in good position at all times have vertical realisations
  joined by a wall isotopy, given that such a family can be made exactly vertical at the wall.
* `Skein.KRel.wallEquiv_of_isWallIsotopic_of_isWallCupMove`,
  `Skein.KRel.wallEquiv_of_isWallIsotopic_of_isWallHeightExchange`: a wall isotopy, one move in
  either direction and a wall isotopy give equivalent tangles.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The position at the wall depends only on the cores -/

section SameCores

variable {X : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Germs with the same cores have the same cores near every interior parameter. -/
theorem SameCores.eventuallyEq (h : SameCores c c' a a') {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) : core c a k =ᶠ[𝓝 s] core c' a' k :=
  eventually_of_mem (isOpen_interior.mem_nhds hs) fun s' hs' => h k s' (interior_subset hs')

omit [ChartedSpace H S] in
/-- The distinctness of the heights of the wall points depends only on the cores on their
parameters. -/
theorem HasDistinctWallHeights.of_sameCores_on {W : Set S} (h : HasDistinctWallHeights W c a)
    (hc : SameCores c' c a' a) : HasDistinctWallHeights W c' a' := by
  intro k k' s hs s' hs' hW hW' hcomp hht
  rw [hc k s hs] at hW hcomp hht
  rw [hc k' s' hs'] at hW' hcomp hht
  exact h k k' s hs s' hs' hW hW' hcomp hht

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}

/-- Transversality of the cores to the wall depends only on the cores on their parameters: a
germ with the cores of a germ of a tangle whose cores are transverse to the wall has cores
transverse to the wall. -/
theorem IsCoreTransverse.of_sameCores_on (hg : IsTangleGerm I X c a)
    (h : IsCoreTransverse o W c a) (hc : SameCores c' c a' a) : IsCoreTransverse o W c' a' := by
  intro e ψ hψ k s hs hsrc h0
  rw [hc k s hs] at hsrc h0
  have heq : (fun s' => e (core c' a' k s').1 0) =ᶠ[𝓝 s] fun s' => e (core c a k s').1 0 :=
    (hc.eventuallyEq (hψ.mem_interior_coreDom hg hs hsrc)).fun_comp fun p : S × ℝ => e p.1 0
  rw [heq.deriv_eq]
  exact h e ψ hψ k s hs hsrc h0

variable {C C' : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A A' : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- A tangency with the wall of a family of germs of tangles is a tangency with the wall of
every family with the same cores. -/
theorem IsWallTangency.of_sameCores_on {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {u₀ : ℝ} {k : Fin n ⊕ Fin m} {s₀ : ℝ} (hG : IsTangleGermFamily I X C A)
    (h : IsWallTangency o W e C A u₀ k s₀)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u)) :
    IsWallTangency o W e C' A' u₀ k s₀ := by
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.mem
  have hs₀ : s₀ ∈ coreDom (n := n) (m := m) k := interior_subset h.mem_dom
  have hcore : core (C' u₀) (A' u₀) k s₀ = core (C u₀) (A u₀) k s₀ := hc u₀ hu₀ k s₀ hs₀
  have heq : core (C' u₀) (A' u₀) k =ᶠ[𝓝 s₀] core (C u₀) (A u₀) k :=
    (hc u₀ hu₀).eventuallyEq h.mem_dom
  have heq0 : (fun s => e (core (C' u₀) (A' u₀) k s).1 0) =ᶠ[𝓝 s₀]
      fun s => e (core (C u₀) (A u₀) k s).1 0 :=
    heq.fun_comp fun p : S × ℝ => e p.1 0
  have heq1 : (fun s => e (core (C' u₀) (A' u₀) k s).1 1) =ᶠ[𝓝 s₀]
      fun s => e (core (C u₀) (A u₀) k s).1 1 :=
    heq.fun_comp fun p : S × ℝ => e p.1 1
  have heq2 : (fun s => (core (C' u₀) (A' u₀) k s).2) =ᶠ[𝓝 s₀]
      fun s => (core (C u₀) (A u₀) k s).2 :=
    heq.fun_comp fun p : S × ℝ => p.2
  have heq3 : (fun u => e (core (C' u) (A' u) k s₀).1 0) =ᶠ[𝓝 u₀]
      fun u => e (core (C u) (A u) k s₀).1 0 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds h.mem) fun u hu => by
      simp only [hc u (Ioo_subset_Icc_self hu) k s₀ hs₀]
  exact
    { mem := h.mem
      mem_dom := h.mem_dom
      good := fun u hu hne => (h.good u hu hne).of_sameCores_on (hG.isTangleGerm hu) (hc u hu)
      heights := h.heights.of_sameCores_on (hc u₀ hu₀)
      mem_source := hcore ▸ h.mem_source
      wall := hcore ▸ h.wall
      tangent := heq0.deriv_eq ▸ h.tangent
      deriv2 := heq0.deriv.deriv_eq ▸ h.deriv2
      slope := heq2.deriv_eq ▸ h.slope
      shadow := heq1.deriv_eq ▸ h.shadow
      speed := heq3.deriv_eq ▸ h.speed
      unique := fun e' ψ' hψ' k' s hs hsrc h0 hder => by
        rw [hc u₀ hu₀ k' s hs] at hsrc h0
        have heq' : (fun s' => e' (core (C' u₀) (A' u₀) k' s').1 0) =ᶠ[𝓝 s]
            fun s' => e' (core (C u₀) (A u₀) k' s').1 0 :=
          ((hc u₀ hu₀).eventuallyEq
            (hψ'.mem_interior_coreDom (hG.isTangleGerm hu₀) hs hsrc)).fun_comp
            fun p : S × ℝ => e' p.1 0
        rw [heq'.deriv_eq] at hder
        exact h.unique e' ψ' hψ' k' s hs hsrc h0 hder }

/-- An exchange of heights on the wall of a family of germs of tangles is an exchange of heights
on the wall of every family with the same cores. -/
theorem IsWallHeightExchange.of_sameCores_on {u₀ : ℝ} {k₁ k₂ : Fin n ⊕ Fin m} {σ₁ σ₂ : ℝ → ℝ}
    (hG : IsTangleGermFamily I X C A) (h : IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u)) :
    IsWallHeightExchange o W C' A' u₀ k₁ k₂ σ₁ σ₂ := by
  have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self h.mem
  have heq : (fun u => (core (C' u) (A' u) k₁ (σ₁ u)).2 - (core (C' u) (A' u) k₂ (σ₂ u)).2)
      =ᶠ[𝓝 u₀] fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2 :=
    eventually_of_mem (isOpen_Ioo.mem_nhds h.mem) fun u hu => by
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
      simp only [hc u hu' k₁ (σ₁ u) (h.wall u hu').1, hc u hu' k₂ (σ₂ u) (h.wall u hu').2.1]
  exact
    { mem := h.mem
      good := fun u hu hne => (h.good u hu hne).of_sameCores_on (hG.isTangleGerm hu) (hc u hu)
      transverse := h.transverse.of_sameCores_on (hG.isTangleGerm hu₀) (hc u₀ hu₀)
      contDiff := h.contDiff
      wall := fun u hu => by
        obtain ⟨h1, h2, h3, h4⟩ := h.wall u hu
        exact ⟨h1, h2, (hc u hu k₁ _ h1).symm ▸ h3, (hc u hu k₂ _ h2).symm ▸ h4⟩
      ne := h.ne
      component := by
        rw [hc u₀ hu₀ k₁ _ (h.wall u₀ hu₀).1, hc u₀ hu₀ k₂ _ (h.wall u₀ hu₀).2.1]
        exact h.component
      height_eq := by
        rw [hc u₀ hu₀ k₁ _ (h.wall u₀ hu₀).1, hc u₀ hu₀ k₂ _ (h.wall u₀ hu₀).2.1]
        exact h.height_eq
      speed := heq.deriv_eq ▸ h.speed
      unique := fun k k' s hs s' hs' hW hW' hcomp hht => by
        rw [hc u₀ hu₀ k s hs] at hW hcomp hht
        rw [hc u₀ hu₀ k' s' hs'] at hW' hcomp hht
        exact h.unique k k' s hs s' hs' hW hW' hcomp hht }

/-- A family of germs of tangles with the cores of a wall step, which moves where the wall step
does, is a wall step. -/
theorem IsWallStep.of_sameCores_on (h : IsWallStep o W X C A) (hG' : IsTangleGermFamily I X C' A')
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u))
    (hloc : ∀ e, IsLocalTangleFamily e C A → IsLocalTangleFamily e C' A') :
    IsWallStep o W X C' A' := by
  obtain ⟨hG, hgood | ⟨e, ψ, u₀, k, s₀, hψ, hl, hev⟩ | ⟨u₀, k₁, k₂, σ₁, σ₂, hev⟩⟩ := h
  · exact ⟨hG', Or.inl fun u hu => (hgood u hu).of_sameCores_on (hG.isTangleGerm hu) (hc u hu)⟩
  · exact ⟨hG', Or.inr (Or.inl ⟨e, ψ, u₀, k, s₀, hψ, hloc e hl, hev.of_sameCores_on hG hc⟩)⟩
  · exact ⟨hG', Or.inr (Or.inr ⟨u₀, k₁, k₂, σ₁, σ₂, hev.of_sameCores_on hG hc⟩)⟩

end SameCores

/-! ### Vertical realisations -/

section Realisation

variable [IsManifold I ∞ S] {W : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ}
  {a a' : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ} {T : StatedSurfaceTangle I S}

/-- A vertical realisation of a germ of a tangle is transverse to the wall. -/
theorem IsVerticalRealisation.isWallTransverse (h : IsVerticalRealisation I W c a σ T) :
    T.IsWallTransverse W := by
  obtain ⟨c', a', w, -, -, hp, hT, hcl, ha, hh⟩ := h
  exact ⟨_, _, _, _, σ, hp, hT, hcl, ha, hh⟩

/-- A vertical realisation of a germ of a tangle is a vertical realisation of every framing of
the same cores in the class of the germ. -/
theorem IsVerticalRealisation.of_framingHomotopic (h : IsVerticalRealisation I W c' a' σ T)
    (hF : FramingHomotopic I (I.boundary S) c c' a a') : IsVerticalRealisation I W c a σ T := by
  obtain ⟨c'', a'', w, hw, hF', hrest⟩ := h
  exact ⟨c'', a'', w, hw, hF.trans hF', hrest⟩

/-- The stated tangle of the thin bands of a framing in the class of a germ, when these bands
cross the wall vertically and transversally with distinct heights over each component of the
wall, is a vertical realisation of the germ. -/
theorem isVerticalRealisation_ofParam (σ : Fin m → Bool → ℤˣ) {w : ℝ} (hw : 0 < w)
    (hF : FramingHomotopic I (I.boundary S) c c' a a')
    (hT : IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a'))
    (hvert : (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w c' i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w a' j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w c') (thinBand w a'),
        ∀ q ∈ bandSystemSet (thinBand w c') (thinBand w a'), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q) :
    IsVerticalRealisation I W c a σ (StatedTangle.ofParam hT σ) :=
  ⟨c', a', w, hw, hF, hT, rfl, hvert.1, hvert.2.1, hvert.2.2⟩

/-- **A family in good position at all times is a wall isotopy.**  The two ends of a family of
germs of tangles which is vertical at the wall, to first order, and whose cores are in good
position at all times have vertical realisations, with any given states, which are joined by a
wall isotopy.

The hypothesis `hvert` is the fact which the proof uses: a family which is vertical at the wall
to first order can be reframed so that its thin bands of one width are tangles at all times and
cross the wall vertically and transversally, with distinct heights over each component of the
wall, at the times of a closed set at which the cores are in good position.  It is applied with
the set of all times; the thin bands of the new family are then a wall isotopy. -/
theorem IsTangleGermFamily.exists_isWallIsotopic_of [FiniteDimensional ℝ E]
    (o : Manifold.Orientation I S)
    (hvert : ∀ {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGermFamily I (I.boundary S) C A → ∀ {F : Set ℝ}, IsClosed F →
      (∀ u ∈ Icc (0 : ℝ) 1, u ∈ F → IsCoreGood o W (C u) (A u)) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) →
      ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), 0 < w ∧
        IsTangleGermFamily I (I.boundary S) C' A' ∧
        (∀ u ∈ Icc (0 : ℝ) 1, SameCores (C' u) (C u) (A' u) (A u) ∧
          IsVerticalAtWall o W (C' u) (A' u) ∧
          FramingHomotopic I (I.boundary S) (C u) (C' u) (A u) (A' u) ∧
          IsTangleParam I (I.boundary S) (thinBand w (C' u)) (thinBand w (A' u))) ∧
        (∀ e, IsLocalTangleFamily e C A → IsLocalTangleFamily e C' A') ∧
        ∀ u ∈ Icc (0 : ℝ) 1, u ∈ F →
          (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C' u) i p).1 ∈ W →
            IsVerticalCrossing I W (thinBand w (C' u) i) p) ∧
          (∀ j, ∀ p ∈ bandRect, (thinBand w (A' u) j p).1 ∈ W →
            IsVerticalCrossing I W (thinBand w (A' u) j) p) ∧
          ∀ p ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)),
            ∀ q ∈ bandSystemSet (thinBand w (C' u)) (thinBand w (A' u)), p.1 ∈ W → q.1 ∈ W →
            connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q)
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u))
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalAtWall o W (C u) (A u)) (σ : Fin m → Bool → ℤˣ) :
    ∃ T T' : StatedSurfaceTangle I S, IsVerticalRealisation I W (C 0) (A 0) σ T ∧
      IsVerticalRealisation I W (C 1) (A 1) σ T' ∧ StatedTangle.IsWallIsotopic W T T' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨C₂, A₂, w, hw, hG₂, hall, -, hF⟩ :=
    hvert hG isClosed_univ (fun u hu _ => hgood u hu) hv
  have hT : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) (thinBand w (C₂ u)) (thinBand w (A₂ u)) :=
    fun u hu => (hall u hu).2.2.2
  exact ⟨StatedTangle.ofParam (hT 0 h0) σ, StatedTangle.ofParam (hT 1 h1) σ,
    isVerticalRealisation_ofParam σ hw (hall 0 h0).2.2.1 (hT 0 h0) (hF 0 h0 (mem_univ _)),
    isVerticalRealisation_ofParam σ hw (hall 1 h1).2.2.1 (hT 1 h1) (hF 1 h1 (mem_univ _)),
    isWallIsotopic_thinBand hG₂ hT (fun u hu => hF u hu (mem_univ _)) σ⟩

end Realisation

/-! ### Normal forms of the moves -/

section Moves

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {T T' T₁ T₂ : StatedSurfaceTangle I S}

/-- A wall isotopy, a cup move through the wall in either direction, and a wall isotopy: the
two ends are equivalent under the moves of the wall presentation. -/
theorem wallEquiv_of_isWallIsotopic_of_isWallCupMove (h : StatedTangle.IsWallIsotopic W T T₁)
    (hm : StatedTangle.IsWallCupMove o W T₁ T₂ ∨ StatedTangle.IsWallCupMove o W T₂ T₁)
    (h' : StatedTangle.IsWallIsotopic W T₂ T') : WallEquiv o W T T' := by
  have h₁ := h.isWallTransverse_right
  have h₂ := h'.isWallTransverse_left
  refine (wallEquiv_of_isWallIsotopic o h).trans
    (WallEquiv.trans ?_ (wallEquiv_of_isWallIsotopic o h'))
  rcases hm with hm | hm
  · exact wallEquiv_of_isWallCupMove h₁ h₂ hm
  · exact (wallEquiv_of_isWallCupMove h₂ h₁ hm).symm

/-- A wall isotopy, a height exchange on the wall in either direction, and a wall isotopy: the
two ends are equivalent under the moves of the wall presentation. -/
theorem wallEquiv_of_isWallIsotopic_of_isWallHeightExchange
    (h : StatedTangle.IsWallIsotopic W T T₁)
    (hm : StatedTangle.IsWallHeightExchange o W T₁ T₂ ∨
      StatedTangle.IsWallHeightExchange o W T₂ T₁)
    (h' : StatedTangle.IsWallIsotopic W T₂ T') : WallEquiv o W T T' := by
  have h₁ := h.isWallTransverse_right
  have h₂ := h'.isWallTransverse_left
  refine (wallEquiv_of_isWallIsotopic o h).trans
    (WallEquiv.trans ?_ (wallEquiv_of_isWallIsotopic o h'))
  rcases hm with hm | hm
  · exact wallEquiv_of_isWallHeightExchange h₁ h₂ hm
  · exact (wallEquiv_of_isWallHeightExchange h₂ h₁ hm).symm

end Moves

end Skein.KRel
