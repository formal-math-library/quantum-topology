import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Integral

/-!
# The Kontsevich invariants of a split union

If the components of a framed link are those of two framed links, one above the other, then its
framed and its modified Kontsevich invariant are the unions of those of the parts.

## Main results

* `Canon.SpatialFramedLink.IsFramedKontsevichIntegral.union`: the framed invariant.
* `Canon.SpatialFramedLink.IsModifiedKontsevichIntegral.union`: the modified invariant.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType.CircleChordSeries

variable {R : Type*} [CommRing R] {X : Skeleton}

/-- The actions at two different components commute. -/
theorem connectSumAt_comm {c d : X.Component} (hcd : c ≠ d) (z z' : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R X m) :
    connectSumAt d z' (connectSumAt c z Y) = connectSumAt c z (connectSumAt d z' Y) := by
  funext m
  simp only [connectSumAt, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨a, k⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = a := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨a, k⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = a := Finset.mem_antidiagonal.1 h'
    rfl
  · exact FramedChordSpace.connectSumAt_comm hcd _ _ _ _ _ _ _

end FiniteType.CircleChordSeries

namespace Link

variable {L L₁ L₂ : Link} {e : Fin L₁.numComponents ⊕ Fin L₂.numComponents ≃ Fin L.numComponents}
  (h : IsHeightUnion e L₁.curve L₂.curve L.curve)

include h

/-- A union of Morse links at disjoint heights is Morse. -/
theorem isMorse_of_isHeightUnion (h₁ : L₁.IsMorse) (h₂ : L₂.IsMorse) : L.IsMorse := by
  intro i
  obtain ⟨s | s, rfl⟩ := e.surjective i
  · rw [h.left]; exact h₁ s
  · rw [h.right]; exact h₂ s

/-- The preliminary integral of a union at disjoint heights is the union of the integrals. -/
theorem isKontsevichIntegral_union {X : ∀ m, ChordSpace ℂ (Skeleton.circles L₁.numComponents) m}
    {Y : ∀ m, ChordSpace ℂ (Skeleton.circles L₂.numComponents) m}
    (hX : L₁.IsKontsevichIntegral X) (hY : L₂.IsKontsevichIntegral Y) :
    L.IsKontsevichIntegral (ChordSpace.unionSeries e X Y) :=
  ⟨isMorse_of_isHeightUnion h hX.1 hY.1,
    h.hasIntegral (isLinkCurves_curve L₁) (isLinkCurves_curve L₂) hX.2 hY.2⟩

/-- The correction of a union acts on each part. -/
theorem maximaCorrection_union (ν : UnframedCircleSeries ℂ)
    (X : ∀ m, ChordSpace ℂ (Skeleton.circles L₁.numComponents) m)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L₂.numComponents) m) :
    L.maximaCorrection ν (ChordSpace.unionSeries e X Y) =
      ChordSpace.unionSeries e (L₁.maximaCorrection ν X) (L₂.maximaCorrection ν Y) := by
  unfold maximaCorrection
  have hl : ∀ s X Y, UnframedCircleSeries.connectSumAt (.inl (e (.inl s)))
      (ν ^ (L.numCriticalPoints (e (.inl s)) / 2)) (ChordSpace.unionSeries e X Y) =
      ChordSpace.unionSeries e
        (UnframedCircleSeries.connectSumAt (.inl s) (ν ^ (L₁.numCriticalPoints s / 2)) X) Y := by
    intro s X Y
    rw [show L.numCriticalPoints (e (.inl s)) = L₁.numCriticalPoints s by
      rw [numCriticalPoints, numCriticalPoints, h.left]]
    exact UnframedCircleSeries.connectSumAt_unionSeries_left e s _ X Y
  have hr : ∀ s X Y, UnframedCircleSeries.connectSumAt (.inl (e (.inr s)))
      (ν ^ (L.numCriticalPoints (e (.inr s)) / 2)) (ChordSpace.unionSeries e X Y) =
      ChordSpace.unionSeries e X
        (UnframedCircleSeries.connectSumAt (.inl s) (ν ^ (L₂.numCriticalPoints s / 2)) Y) := by
    intro s X Y
    rw [show L.numCriticalPoints (e (.inr s)) = L₂.numCriticalPoints s by
      rw [numCriticalPoints, numCriticalPoints, h.right], ChordSpace.unionSeries_comm e X Y,
      ChordSpace.unionSeries_comm e X]
    exact UnframedCircleSeries.connectSumAt_unionSeries_left
      ((Equiv.sumComm _ _).trans e) s _ Y X
  exact foldr_union e (ChordSpace.unionSeries e)
    (fun i => UnframedCircleSeries.connectSumAt (.inl i) (ν ^ (L.numCriticalPoints i / 2))) _ _
    hl hr (fun i j hij => UnframedCircleSeries.connectSumAt_comm (by simpa using hij) _ _) X Y

end Link

namespace SpatialFramedLink

variable {F F₁ F₂ : SpatialFramedLink}
  {e : Fin F₁.numComponents ⊕ Fin F₂.numComponents ≃ Fin F.numComponents}

/-- A series on each component of a union acts on each part. -/
theorem actOnComponents_union (z : Fin F.numComponents → CircleChordSeries ℂ)
    {z₁ : Fin F₁.numComponents → CircleChordSeries ℂ}
    {z₂ : Fin F₂.numComponents → CircleChordSeries ℂ} (hz₁ : ∀ s, z (e (.inl s)) = z₁ s)
    (hz₂ : ∀ s, z (e (.inr s)) = z₂ s)
    (X : ∀ m, FramedChordSpace ℂ (Skeleton.circles F₁.numComponents) m)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F₂.numComponents) m) :
    F.actOnComponents z (FramedChordSpace.unionSeries e X Y) =
      FramedChordSpace.unionSeries e (F₁.actOnComponents z₁ X) (F₂.actOnComponents z₂ Y) := by
  unfold actOnComponents
  have hl : ∀ s X Y, CircleChordSeries.connectSumAt (.inl (e (.inl s))) (z (e (.inl s)))
      (FramedChordSpace.unionSeries e X Y) =
      FramedChordSpace.unionSeries e (CircleChordSeries.connectSumAt (.inl s) (z₁ s) X) Y := by
    intro s X Y
    rw [hz₁]
    exact CircleChordSeries.connectSumAt_unionSeries_left e s _ X Y
  have hr : ∀ s X Y, CircleChordSeries.connectSumAt (.inl (e (.inr s))) (z (e (.inr s)))
      (FramedChordSpace.unionSeries e X Y) =
      FramedChordSpace.unionSeries e X (CircleChordSeries.connectSumAt (.inl s) (z₂ s) Y) := by
    intro s X Y
    rw [hz₂, FramedChordSpace.unionSeries_comm e X Y, FramedChordSpace.unionSeries_comm e X]
    exact CircleChordSeries.connectSumAt_unionSeries_left ((Equiv.sumComm _ _).trans e) s _ Y X
  exact foldr_union e (FramedChordSpace.unionSeries e)
    (fun i => CircleChordSeries.connectSumAt (.inl i) (z i)) _ _ hl hr
    (fun i j hij => CircleChordSeries.connectSumAt_comm (by simpa using hij) _ _) X Y

/-- The framing number of a component depends only on that component and its framing. -/
theorem framingNumber_congr {G : SpatialFramedLink} {i : Fin F.numComponents}
    {j : Fin G.numComponents} (hc : F.curve i = G.curve j) (hf : F.framing i = G.framing j) :
    F.framingNumber i = G.framingNumber j := by
  have hp : F.pushOff i = G.pushOff j := by
    funext ε t
    rw [pushOff, pushOff, hc, hf]
  rw [framingNumber, framingNumber, hc, hp]

variable {J₁ : ∀ m, FramedChordSpace ℂ (Skeleton.circles F₁.numComponents) m}
  {J₂ : ∀ m, FramedChordSpace ℂ (Skeleton.circles F₂.numComponents) m}

/-- The framed invariant of a union at disjoint heights is the union of the invariants. -/
theorem IsFramedKontsevichIntegral.union (h : IsHeightUnion e F₁.curve F₂.curve F.curve)
    (hf₁ : ∀ s, F.framing (e (.inl s)) = F₁.framing s)
    (hf₂ : ∀ s, F.framing (e (.inr s)) = F₂.framing s)
    (h₁ : F₁.IsFramedKontsevichIntegral J₁) (h₂ : F₂.IsFramedKontsevichIntegral J₂) :
    F.IsFramedKontsevichIntegral (FramedChordSpace.unionSeries e J₁ J₂) := by
  obtain ⟨Z₁, H, ν, hZ₁, hH, hν, rfl⟩ := h₁
  obtain ⟨Z₂, H', ν', hZ₂, hH', hν', rfl⟩ := h₂
  obtain rfl := Kontsevich.isKontsevichIntegral_unique hH hH'
  obtain rfl : ν = ν' := left_inv_eq_right_inv hν (by rw [mul_comm]; exact hν')
  refine ⟨_, H, ν, Link.isKontsevichIntegral_union h hZ₁ hZ₂, hH, hν, ?_⟩
  rw [Link.maximaCorrection_union h, ChordSpace.deframeOnComponents_unionSeries,
    actOnComponents_union _ (fun s => by rw [framingNumber_congr (h.left s) (hf₁ s)])
      fun s => by rw [framingNumber_congr (h.right s) (hf₂ s)]]

/-- The modified invariant of a union at disjoint heights is the union of the invariants. -/
theorem IsModifiedKontsevichIntegral.union (h : IsHeightUnion e F₁.curve F₂.curve F.curve)
    (hf₁ : ∀ s, F.framing (e (.inl s)) = F₁.framing s)
    (hf₂ : ∀ s, F.framing (e (.inr s)) = F₂.framing s)
    (h₁ : F₁.IsModifiedKontsevichIntegral J₁) (h₂ : F₂.IsModifiedKontsevichIntegral J₂) :
    F.IsModifiedKontsevichIntegral (FramedChordSpace.unionSeries e J₁ J₂) := by
  obtain ⟨K₁, H, ν, hK₁, hH, hν, rfl⟩ := h₁
  obtain ⟨K₂, H', ν', hK₂, hH', hν', rfl⟩ := h₂
  obtain rfl := Kontsevich.isKontsevichIntegral_unique hH hH'
  obtain rfl : ν = ν' := left_inv_eq_right_inv hν (by rw [mul_comm]; exact hν')
  refine ⟨FramedChordSpace.unionSeries e K₁ K₂, H, ν, hK₁.union h hf₁ hf₂ hK₂, hH, hν, ?_⟩
  exact (actOnComponents_union (fun _ => ν.deframe) (z₁ := fun _ => ν.deframe)
    (z₂ := fun _ => ν.deframe) (fun _ => rfl) (fun _ => rfl) K₁ K₂).symm

end SpatialFramedLink

end Canon
