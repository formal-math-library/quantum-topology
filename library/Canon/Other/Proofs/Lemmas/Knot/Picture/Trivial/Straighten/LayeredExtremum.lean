import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledListing
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledPair
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayerSlots

/-!
# The codes of a layered window about an extremum

At one end of a layered window about an extremum the pieces are arcs, at the other they are arcs
and one circle, each alone in its layer. The ends keep their layers along the rim, so the arcs of
the two sides join the numbered ends alike and in one order of height: the codes come by one list
of strips from crossingless codes that differ by a free circle.

## Main results

* `Link.DescendingArcs.exists_endEquiv_both`;
* `LinkCobordism.IsLayeredWindow.havePresentations_of_extremum`.
-/

noncomputable section

open Set

namespace Canon

namespace Link.DescendingArcs

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ} {k m m' : ℕ} (A : L.DescendingArcs c r m)
  (A' : L'.DescendingArcs c r m')

/-- If the arcs of two families follow one another in the order of a layer that is constant on
each, and the numbered ends of the two families have the same flags and layers, then the families
have as many arcs and join the ends alike. -/
theorem exists_endEquiv_both {lay : EuclideanSpace ℝ (Fin 3) → ℕ} {w : Fin m → ℕ}
    {w' : Fin m' → ℕ} (hw : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), lay (L.curve (A.comp j) s) = w j)
    (hw' : ∀ j, ∀ s ∈ Icc (A'.lo j) (A'.hi j), lay (L'.curve (A'.comp j) s) = w' j)
    (hmono : StrictMono w) (hmono' : StrictMono w') {e e' : Fin k → PictureEnd}
    (he : L.IsRimList c r e) (he' : L'.IsRimList c r e')
    (hflag : ∀ i, (e i).2 = (e' i).2) (hlay : ∀ i, lay (e i).1 = lay (e' i).1) :
    ∃ (h : m' = m) (σ : Fin k ≃ Fin m × Bool),
      (∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      ∀ i, e' i = (L'.curve (A'.comp (Fin.cast h.symm (σ i).1))
        (A'.endParam (Fin.cast h.symm (σ i).1, (σ i).2)), (σ i).2) := by
  obtain ⟨σ, hσ⟩ := A.exists_endEquiv he
  obtain ⟨σ', hσ'⟩ := A'.exists_endEquiv he'
  have hmem : ∀ {L : Link} {m : ℕ} (A : L.DescendingArcs c r m) (x : Fin m × Bool),
      A.endParam x ∈ Icc (A.lo x.1) (A.hi x.1) := fun A x => by
    rcases A.endParam_mem x with h | h <;> rw [h] <;> simp [(A.lo_lt x.1).le]
  have key : ∀ i, w (σ i).1 = w' (σ' i).1 := fun i => by
    rw [← hw _ _ (hmem A (σ i)), ← hw' _ _ (hmem A' (σ' i))]
    have h := hlay i
    rw [hσ i, hσ' i] at h
    exact h
  have hrange : range w = range w' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := σ.surjective (j, true)
      exact ⟨_, by rw [← key i, hi]⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := σ'.surjective (j, true)
      exact ⟨_, by rw [key i, hi]⟩
  obtain rfl : m' = m := by
    have h := congrArg Set.ncard hrange
    rwa [ncard_range_of_injective hmono.injective, ncard_range_of_injective hmono'.injective,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      eq_comm] at h
  obtain rfl : w = w' := (StrictMono.range_inj hmono hmono').1 hrange
  refine ⟨rfl, σ, hσ, fun i => ?_⟩
  have hfst : (σ' i).1 = (σ i).1 := (hmono.injective (key i)).symm
  have hsnd : (σ' i).2 = (σ i).2 :=
    ((congrArg Prod.snd (hσ' i)).symm.trans (hflag i).symm).trans (congrArg Prod.snd (hσ i))
  simpa [← hfst, ← hsnd] using hσ' i

end Link.DescendingArcs

namespace LinkCobordism

open VirtualTangleDiagram

variable {L₀ L₁ U V : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {ℓ : Finset ℝ}
  {n : ℕ} {e e' : Fin n → PictureEnd}

/-- The pieces of the slice at one end of a window keep their layers. -/
private theorem layer_eq_start {t : ℝ} (ht : t ∈ Icc a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) {m : ℕ} {closed : Finset (Fin m)}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : T.IsSteadyListing t c r closed γ) (i : Fin m)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : layer ℓ (γ i u 2) = layer ℓ (γ i 0 2) :=
  layer_eq_of_continuousOn isPreconnected_Icc (hγ.1.continuousOn i)
    (fun x hx => by
      have := hγ.1.cover.symm.subset (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
      exact hℓ (γ i x, t) ⟨this.1, this.2, ht⟩)
    hu (left_mem_Icc.2 zero_le_one)

/-- Pieces in separate layers, arcs at one time and arcs with a circle at the other, with ends of
the same layers, come by one list of strips from codes that join alike. -/
private theorem havePresentations_of_layers {tU tV : ℝ} (h : T.IsWindow c r a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (htU : tU ∈ Icc a b) (htV : tV ∈ Icc a b)
    (dU : T.HasSeparateLayers tU c r 0 ℓ) (dV : T.HasSeparateLayers tV c r 1 ℓ)
    (hU : T.IsSliceAt tU U) (hUg : T.IsGenericOver tU univ) (hV : T.IsSliceAt tV V)
    (hVg : T.IsGenericOver tV univ) (F : U.HoleFilling (.disc c r) e)
    (F' : V.HoleFilling (.disc c r) e') (hflag : ∀ i, (e i).2 = (e' i).2)
    (hlay : ∀ i, layer ℓ ((e i).1 2) = layer ℓ ((e' i).1 2)) :
    HavePresentations AreAlikeJoined F.code F'.code := by
  obtain ⟨m, closed, γ, hn, hγ, hord⟩ := dU
  obtain rfl := Finset.card_eq_zero.1 hn
  obtain ⟨m', closed', γ', hn', hγ', hord'⟩ := dV
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 hn'
  obtain ⟨m', rfl⟩ : ∃ q, m' = q + 1 := ⟨m' - 1, (Nat.sub_add_cancel i₀.pos).symm⟩
  have htr : ∀ {t}, t ∈ Icc a b → ∀ p ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0 :=
    fun {t} ht p hp hpt => h.rim_transverse p hp (hpt ▸ ht)
  have hinj : ∀ {t}, t ∈ Icc a b → ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q :=
    fun {t} ht p hp q hq hpt => h.rim_injective p hp q hq (hpt ▸ ht)
  obtain ⟨A, hA⟩ := hγ.exists_descendingArcs hU h.radius_pos (htr htU) (hinj htU)
  obtain ⟨A', hA'⟩ := hγ'.exists_circledArcs hV h.radius_pos (htr htV) (hinj htV)
  have he := F.isTangleIn.isPiece.isRimList
  have he' : (V.without A'.circle).IsRimList c r e' := by
    obtain ⟨hends, hall, hθ⟩ := F'.isTangleIn.isPiece.isRimList
    obtain ⟨θ, -, -, hθ'⟩ := hθ
    refine ⟨fun j => ?_, fun i s hs => hall _ s hs, F'.isTangleIn.isPiece.isRimList.2.2⟩
    obtain ⟨i, s, hs, hne, hfl⟩ := hends j
    obtain ⟨l, rfl⟩ := V.exists_withoutIndex (i := A'.circle) (l := i) fun hi => by
      subst hi
      have hon : V.sqDist c A'.circle s = r ^ 2 := by
        rw [Link.sqDist, show V.shadow A'.circle s = circlePlanePoint c r (θ j) by
          rw [Link.shadow, hs]; exact hθ' j]
        exact sqDist_circlePlanePoint c r _
      exact (show V.sqDist c A'.circle s < r ^ 2 from A'.mem_open s).ne hon
    exact ⟨l, s, hs, hne, hfl⟩
  obtain ⟨hm, σ, hσ, hσ'⟩ := A.exists_endEquiv_both A'.arcs (lay := fun x => layer ℓ (x 2))
    (w := fun j => layer ℓ (γ j 0 2)) (w' := fun j => layer ℓ (γ' (i₀.succAbove j) 0 2))
    (fun j s hs => by
      obtain ⟨u, hu, eu⟩ := (hA j).1.subset (mem_image_of_mem _ hs)
      show layer ℓ (U.curve (A.comp j) s 2) = _
      rw [← eu]
      exact layer_eq_start htU hℓ hγ j hu)
    (fun j s hs => by
      obtain ⟨u, hu, eu⟩ := (hA' j).subset (mem_image_of_mem _ hs)
      show layer ℓ ((V.without A'.circle).curve (A'.arcs.comp j) s 2) = _
      rw [← eu]
      exact layer_eq_start htV hℓ hγ' _ hu)
    hord (hord'.comp (Fin.strictMono_succAbove i₀)) he he' hflag hlay
  subst hm
  exact Link.CircledArcs.havePresentations_alike A A' (hU.isGeneric hUg) (hV.isGeneric hVg)
    F.isTangleIn F'.isTangleIn σ hσ hσ'

/-- **The codes about an extremum.** Between the ends of a layered window whose critical points
are extrema, the rim numbered along the surface, the codes come by one list of strips from
crossingless codes that join the ends alike and differ by one free circle. -/
theorem IsLayeredWindow.havePresentations_of_extremum (h : T.IsLayeredWindow c r a b)
    (hext : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    (hU : T.IsSliceAt a U) (hUg : T.IsGenericOver a univ) (hV : T.IsSliceAt b V)
    (hVg : T.IsGenericOver b univ) (F : U.HoleFilling (.disc c r) e)
    (F' : V.HoleFilling (.disc c r) e') (hrim : T.IsRimMotion c r a b e e') :
    HavePresentations AreAlikeJoined F.code F'.code := by
  obtain ⟨p, hp, hnd, -⟩ := h.exists_critical
  obtain ⟨ℓ, hℓ, hkind⟩ := h.exists_layers
  have hab := h.lt.le
  have hlay := fun i => hrim.layer_eq hab hℓ i
  have hflag := fun i => (hrim i).1
  rcases hkind p hp hnd.1 with ⟨-, da, db⟩ | ⟨-, da, db⟩ | ⟨hmin, hmax, -⟩
  · exact havePresentations_of_layers h.toIsWindow hℓ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
      da db hU hUg hV hVg F F' hflag hlay
  · exact (havePresentations_of_layers h.toIsWindow hℓ (right_mem_Icc.2 hab)
      (left_mem_Icc.2 hab) db da hV hVg hU hUg F' F (fun i => (hflag i).symm)
      fun i => (hlay i).symm).symm fun g => g.symm
  · exact absurd (hext p hp hnd.1) (not_or.2 ⟨hmin, hmax⟩)

end LinkCobordism

end Canon

end
