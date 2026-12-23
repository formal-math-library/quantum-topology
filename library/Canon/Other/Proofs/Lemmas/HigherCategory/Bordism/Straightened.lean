import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan

/-!
# Straightened families of bordisms

Labelled families over several grids are moved by straightenings towards the common grid of these.
The member of the result over a parameter depends only on the members over it and on the values of
the parameters of the move there.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m m' l l' : ℕ} {k : Fin n → ℕ}

/-- Two grids have the same intervals over a pair of parameters. -/
def IntervalGrid.SameAt (I : IntervalGrid k l) (s : TopologicalSimplex l) (I' : IntervalGrid k l')
    (s' : TopologicalSimplex l') : Prop :=
  ∀ i t, (I i).lo t s = (I' i).lo t s' ∧ (I i).hi t s = (I' i).hi t s'

section Congr

variable {s : TopologicalSimplex l} {s' : TopologicalSimplex l'}

theorem IntervalFamily.knots_congr {k : ℕ} {I : IntervalFamily k l} {I' : IntervalFamily k l'}
    (h : ∀ t, I.lo t s = I'.lo t s' ∧ I.hi t s = I'.hi t s') : I.knots s = I'.knots s' := by
  simp only [IntervalFamily.knots, IntervalFamily.innerPoint, (h _).1, (h _).2]

theorem IntervalFamily.common_congr {k : ℕ} {I : Fin m → IntervalFamily k l}
    {I' : Fin m → IntervalFamily k l'}
    (h : ∀ β t, (I β).lo t s = (I' β).lo t s' ∧ (I β).hi t s = (I' β).hi t s') (t : Fin (k + 1)) :
    (common I).lo t s = (common I').lo t s' ∧ (common I).hi t s = (common I').hi t s' := by
  have hr : radius I s = radius I' s' := by
    simp only [radius, straighten, knots_congr (h _), (h _ _).1, (h _ _).2]
  simp only [common, hr, and_self]

theorem IntervalGrid.SameAt.common {Is : Fin m → IntervalGrid k l}
    {Is' : Fin m → IntervalGrid k l'} (h : ∀ β, (Is β).SameAt s (Is' β) s') :
    (IntervalGrid.common Is).SameAt s (IntervalGrid.common Is') s' := fun i t ↦
  IntervalFamily.common_congr (fun γ t ↦ h γ i t) t

theorem IntervalGrid.SameAt.combine {I J : IntervalGrid k l} {I' J' : IntervalGrid k l'}
    (hI : I.SameAt s I' s') (hJ : J.SameAt s J' s')
    {u : C(TopologicalSimplex l, unitInterval)} {u' : C(TopologicalSimplex l', unitInterval)}
    (hu : u s = u' s') : (I.combine J u).SameAt s (I'.combine J' u') s' := fun i t ↦ by
  simp only [IntervalGrid.combine, IntervalFamily.combine, hu, (hI i t).1, (hI i t).2, (hJ i t).1,
    (hJ i t).2, and_self]

theorem AmbientMove.time_straighten_congr {I : IntervalGrid k l} {I' : IntervalGrid k l'}
    (hI : I.SameAt s I' s') {u b : C(TopologicalSimplex l, unitInterval)}
    {u' b' : C(TopologicalSimplex l', unitInterval)} (hu : u s = u' s')
    (w : C(TopologicalSimplex l, ℝ)) (w' : C(TopologicalSimplex l', ℝ)) (i : Fin n) :
    (fun x ↦ (straighten I u b w).time i (x, s)) =
      fun x ↦ (straighten I' u' b' w').time i (x, s') := by
  funext x
  simp only [straighten, hu, IntervalFamily.straighten, IntervalFamily.knots_congr (hI i)]

theorem AmbientMove.apply_straighten_congr {I : IntervalGrid k l} {I' : IntervalGrid k l'}
    (hI : I.SameAt s I' s') {u b : C(TopologicalSimplex l, unitInterval)}
    {u' b' : C(TopologicalSimplex l', unitInterval)} {w : C(TopologicalSimplex l, ℝ)}
    {w' : C(TopologicalSimplex l', ℝ)} (hu : u s = u' s') (hb : b s = b' s') (hw : w s = w' s')
    (e : Ambient n) :
    ((straighten I u b w).apply (e, s)).1 = ((straighten I' u' b' w').apply (e, s')).1 := by
  refine Prod.ext ?_
    (funext fun i ↦ congrFun (time_straighten_congr (b := b) (b' := b') hI hu w w' i) (e.2 i))
  show shiftMix (b s) (w s) e.1 = shiftMix (b' s') (w' s') e.1
  rw [hb, hw]

end Congr

theorem IntervalGrid.combine_one (I J : IntervalGrid k l) :
    I.combine J (ContinuousMap.const _ 1) = J := by
  funext i
  ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine]

theorem IntervalGrid.combine_eq_right (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} {s : TopologicalSimplex l} (hu : (u s : ℝ) = 1) :
    (I.combine J u).SameAt s J s := fun i t ↦ by
  simp [IntervalGrid.combine, IntervalFamily.combine, hu]

theorem IntervalGrid.combine_eq_left (I J : IntervalGrid k l)
    {u : C(TopologicalSimplex l, unitInterval)} {s : TopologicalSimplex l} (hu : (u s : ℝ) = 0) :
    (I.combine J u).SameAt s I s := fun i t ↦ by
  simp [IntervalGrid.combine, IntervalFamily.combine, hu]

theorem AmbientMove.apply_straighten_zero (I : IntervalGrid k l)
    (u b : C(TopologicalSimplex l, unitInterval)) (w : C(TopologicalSimplex l, ℝ))
    {p : Point n l} (hu : (u p.2 : ℝ) = 0) (hb : (b p.2 : ℝ) = 0) (hw : w p.2 = 0) :
    (straighten I u b w).apply p = p := by
  refine Prod.ext (Prod.ext ?_ (funext fun i ↦ ?_)) rfl
  · show shiftMix (b p.2) (w p.2) p.1.1 = p.1.1
    rw [hb, hw, shiftMix_zero]
  · simp [AmbientMove.apply, timeMap, timeParam, straighten, hu]

/-- Moved parts are disjoint when at each parameter either they are moved in one way, or their
translations are pairwise different and every coordinate is shifted to the next. -/
theorem AmbientMove.disjoint_straighten (I : Fin m → IntervalGrid k l)
    (u b : C(TopologicalSimplex l, unitInterval)) (w : Fin m → C(TopologicalSimplex l, ℝ))
    {M : Fin m → Set (Point n l)}
    (hw : ∀ s, ((∀ β γ, w β s = w γ s ∧ (I β).SameAt s (I γ) s) ∧
        Pairwise (Function.onFun Disjoint M)) ∨
      ((b s : ℝ) = 1 ∧ Function.Injective fun β ↦ w β s)) :
    Pairwise (Function.onFun Disjoint fun β ↦ (straighten (I β) u b (w β)).apply '' M β) := by
  intro β γ hne
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have hs : p.2 = q.2 := show ((straighten (I β) u b (w β)).apply p).2 =
    ((straighten (I γ) u b (w γ)).apply q).2 from congrArg Prod.snd hqp.symm
  rcases hw p.2 with ⟨h, hM⟩ | ⟨hb, h⟩
  · have hsame : (straighten (I γ) u b (w γ)).apply q = (straighten (I β) u b (w β)).apply q := by
      refine Prod.ext (apply_straighten_congr ?_ rfl rfl ?_ q.1) rfl
      · rw [← hs]
        exact (h γ β).2
      · rw [← hs]
        exact (h γ β).1
    obtain rfl := (straighten (I β) u b (w β)).apply_injective (hsame.symm.trans hqp)
    exact disjoint_left.1 (hM hne) hp hq
  · have h0 : ((straighten (I γ) u b (w γ)).apply q).1.1 0 =
        ((straighten (I β) u b (w β)).apply p).1.1 0 := congrArg (fun x : Point n l ↦ x.1.1 0) hqp
    simp only [AmbientMove.apply, shiftMix, straighten, ← hs, hb] at h0
    exact hne (h (by simpa using h0.symm))

/-- Parts over grids `Is (g β)`, moved by straightenings to the grid `J`. -/
noncomputable def BordismFamily.straightened (Is : Fin m' → IntervalGrid k l)
    (J : IntervalGrid k l) (g : Fin m → Fin m') (M : Fin m → Set (Point n l))
    (hM : ∀ β, IsBordismFamily (Is (g β)) (M β))
    (u b : C(TopologicalSimplex l, unitInterval)) (w : Fin m → C(TopologicalSimplex l, ℝ))
    (hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J)
    (hd : Pairwise (Function.onFun Disjoint fun β ↦
      (AmbientMove.straighten (Is (g β)) u b (w β)).apply '' M β)) :
    BordismFamily n m k l where
  intervals := J
  part β := (AmbientMove.straighten (Is (g β)) u b (w β)).apply '' M β
  isBordismFamily β :=
    hJ β ▸ (AmbientMove.mapsGrid_straighten Is (g β) u b (w β)).isBordismFamily (hM β)
  disjoint := hd

/-- The member of a straightened family depends only on the data at the parameter. -/
theorem BordismFamily.sameMember_straightened {Is : Fin m' → IntervalGrid k l}
    {J : IntervalGrid k l} {g : Fin m → Fin m'} {M : Fin m → Set (Point n l)}
    {hM : ∀ β, IsBordismFamily (Is (g β)) (M β)}
    {u b : C(TopologicalSimplex l, unitInterval)} {w : Fin m → C(TopologicalSimplex l, ℝ)}
    {hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J}
    {hd : Pairwise (Function.onFun Disjoint fun β ↦
      (AmbientMove.straighten (Is (g β)) u b (w β)).apply '' M β)}
    (σ' : BordismFamily n m k l') {I' : Fin m → IntervalGrid k l'} {M' : Fin m → Set (Point n l')}
    {u' b' : C(TopologicalSimplex l', unitInterval)} {w' : Fin m → C(TopologicalSimplex l', ℝ)}
    {s : TopologicalSimplex l} {s' : TopologicalSimplex l'}
    (hσ' : ∀ β, σ'.part β = (AmbientMove.straighten (I' β) u' b' (w' β)).apply '' M' β)
    (hJ' : J.SameAt s σ'.intervals s') (hI : ∀ β, (Is (g β)).SameAt s (I' β) s')
    (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s') ∈ M' β) (hu : u s = u' s') (hb : b s = b' s')
    (hw : ∀ β, w β s = w' β s') :
    (straightened Is J g M hM u b w hJ hd).SameMember s σ' s' := by
  refine ⟨hJ', fun e β ↦ ?_⟩
  change _ ↔ (e, s') ∈ σ'.part β
  rw [hσ']
  constructor
  · rintro ⟨⟨e₀, t⟩, hp, hpe⟩
    obtain rfl : t = s := congrArg Prod.snd hpe
    exact ⟨(e₀, s'), (hmem β e₀).1 hp, Prod.ext ((AmbientMove.apply_straighten_congr (hI β) hu hb
      (hw β) e₀).symm.trans (congrArg Prod.fst hpe)) rfl⟩
  · rintro ⟨⟨e₀, t⟩, hp, hpe⟩
    obtain rfl : t = s' := congrArg Prod.snd hpe
    exact ⟨(e₀, s), (hmem β e₀).2 hp, Prod.ext ((AmbientMove.apply_straighten_congr (hI β) hu hb
      (hw β) e₀).trans (congrArg Prod.fst hpe)) rfl⟩

/-- Where the parameters of the move vanish a straightened family has the members it had. -/
theorem BordismFamily.sameMember_straightened_zero {Is : Fin m' → IntervalGrid k l}
    {J : IntervalGrid k l} {g : Fin m → Fin m'} {M : Fin m → Set (Point n l)}
    {hM : ∀ β, IsBordismFamily (Is (g β)) (M β)}
    {u b : C(TopologicalSimplex l, unitInterval)} {w : Fin m → C(TopologicalSimplex l, ℝ)}
    {hJ : ∀ β, (Is (g β)).combine (IntervalGrid.common Is) u = J}
    {hd : Pairwise (Function.onFun Disjoint fun β ↦
      (AmbientMove.straighten (Is (g β)) u b (w β)).apply '' M β)}
    (σ' : BordismFamily n m k l) {s : TopologicalSimplex l}
    (hJ' : J.SameAt s σ'.intervals s) (hmem : ∀ β e, (e, s) ∈ M β ↔ (e, s) ∈ σ'.part β)
    (hu : (u s : ℝ) = 0) (hb : (b s : ℝ) = 0) (hw : ∀ β, w β s = 0) :
    (straightened Is J g M hM u b w hJ hd).SameMember s σ' s := by
  refine ⟨hJ', fun e β ↦ ?_⟩
  constructor
  · rintro ⟨⟨e₀, t⟩, hp, hpe⟩
    obtain rfl : t = s := congrArg Prod.snd hpe
    rw [AmbientMove.apply_straighten_zero _ _ _ _ hu hb (hw β)] at hpe
    exact hpe ▸ (hmem β e₀).1 hp
  · exact fun he ↦ ⟨(e, s), (hmem β e).2 he,
      AmbientMove.apply_straighten_zero _ _ _ _ hu hb (hw β)⟩

end Canon.Bordism
