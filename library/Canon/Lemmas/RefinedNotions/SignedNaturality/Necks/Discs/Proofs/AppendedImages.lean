/-
The absolute signs of discs of two families of circles and of the families with a pair appended.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedDomains
import Canon.Lemmas.FloerApplications.Signs.Lens.BigonDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CoordinateSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.AppendedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.SameCircles.DiscRatios

/-!
# Absolute signs and a pair of circles appended in any place

Two families of circles of a surface are carried holomorphically to another surface, and a pair of
circles is appended there that meet once.  The circles of the new families have any order, any
directions and any parameters.

## Main results

* `RefinedNotions.SignedNecks.exists_orientsImages_append`: the absolute signs of discs with the
  crossing added are those of the discs, up to signs of the ends.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs RefinedNotions.SignedNaturality
open Supplements.ContactIndependence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace RefinedNotions.SignedNecks

section Circles

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d n : ℕ}
  {e : OpenPartialHomeomorph S S'} {a b : Fin d → Circle → S} {a' b' : Fin n → Circle → S'}
  (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
  (hes : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target)

/-- The carried circles of a family, followed by one more circle. -/
def followedBy (e : S → S') (a : Fin d → Circle → S) (γ : Circle → S') :
    Fin (d + 1) → Circle → S' :=
  Fin.snoc (fun k => e ∘ a k) γ

include he hes

/-- Carried circles with one more circle off the carried part are a smooth family. -/
theorem isSmoothFamily_followedBy (ha : IsSmoothFamily a) (has : ∀ k, range (a k) ⊆ e.source)
    (ha' : IsSmoothFamily a') {i : Fin n} (hd : Disjoint e.target (range (a' i))) :
    IsSmoothFamily (followedBy e a (a' i)) := by
  refine ⟨?_, Fin.lastCases ?_ fun k => ?_⟩
  · rw [followedBy, Fin.snoc_eq_cons_rotate]
    exact isCurveFamily_comp_perm (isCurveFamily_cons he hes ha.1 has ha'.1 hd) (finRotate _)
  · rw [followedBy, Fin.snoc_last]
    exact ha'.2 i
  · rw [followedBy, Fin.snoc_castSucc]
    exact (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_source
      he).comp_contMDiff (ha.2 k) fun t => has k (mem_range_self _)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- Carried circles that cross still do, also with two more circles that cross. -/
theorem crosses_followedBy (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, range (a k) ⊆ e.source) (hbs : ∀ k, range (b k) ⊆ e.source)
    (hab' : Crosses a' b') {i j : Fin n} (hi : Disjoint e.target (range (a' i)))
    (hj : Disjoint e.target (range (b' j))) :
    Crosses (followedBy e a (a' i)) (followedBy e b (b' j)) := by
  have hm : ∀ {c : Fin d → Circle → S} (_ : ∀ k, range (c k) ⊆ e.source) k s,
      (e ∘ c k) s ∈ e.target := fun hc k s => e.map_source (hc k (mem_range_self s))
  refine Fin.lastCases (Fin.lastCases ?_ fun l => ?_) fun k => Fin.lastCases ?_ fun l => ?_
  · rw [followedBy, followedBy, Fin.snoc_last, Fin.snoc_last]
    exact hab' i j
  · rw [followedBy, followedBy, Fin.snoc_last, Fin.snoc_castSucc]
    exact fun s t h => (disjoint_left.1 hi (hm hbs l t) ⟨s, h⟩).elim
  · rw [followedBy, followedBy, Fin.snoc_last, Fin.snoc_castSucc]
    exact fun s t h => (disjoint_left.1 hj (hm has k s) ⟨t, h.symm⟩).elim
  · rw [followedBy, followedBy, Fin.snoc_castSucc, Fin.snoc_castSucc]
    intro s t h
    have hs := has k (mem_range_self s)
    have h1 : a k s = b l t := e.injOn hs (hbs l (mem_range_self t)) h
    have hd := (he _ hs).mdifferentiableAt (e.open_source.mem_nhds hs)
    rw [velocity_comp (ha.continuous k) hd (ha.velocity_ne_zero k s),
      velocity_comp (hb.continuous l) (h1 ▸ hd) (hb.velocity_ne_zero l t), ← h1, map_mul,
      mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
    refine mul_ne_zero (Complex.normSq_pos.2 fun h0 => ?_).ne' (hab k l s t h1)
    exact one_ne_zero (α := ℂ) (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective ⟨he, hes⟩ hs
      (h0.trans (map_zero _).symm))

end Circles

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d n : ℕ}

/-- **Images with the crossing added**: the absolute orientations of two families with a pair
appended orient them as the discs, up to signs of the ends. -/
theorem exists_orientsImages_append [NeZero d] {e : OpenPartialHomeomorph S S'} {W A B : Set S'}
    {c : S'} {a b : Fin d → Circle → S} {a' b' : Fin n → Circle → S'}
    (h : IsAppendedPair e W A B c a b a' b') (hn : n = d + 1) (ha : IsSmoothFamily a)
    (hb : IsSmoothFamily b) (hab : Crosses a b) (ha' : IsSmoothFamily a') (hb' : IsSmoothFamily b')
    (hab' : Crosses a' b') {F : SymmetricProductSpace S d → SymmetricProductSpace S' n}
    (hF : ∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∈ e.source) →
      SymmetricProductSpace.points (F x) = c ::ₘ (SymmetricProductSpace.points x).map e)
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexStructurePath (d := d) (SymmetricProductSpace S d)))
    (hI' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b'))
      (complexStructurePath (d := n) (SymmetricProductSpace S' n))) :
    ∃ δ : SymmetricProductSpace S d → ℤˣ,
      OrientsImages F (complexStructurePath _) (complexStructurePath _)
        (changeAtGenerators (discOrientation ha hb hab) fun x => δ x)
        (discOrientation ha' hb' hab') := by
  subst hn
  obtain ⟨i, hi⟩ : A ∈ range (range ∘ a') := h.lower_eq ▸ mem_insert _ _
  obtain ⟨j, hj⟩ : B ∈ range (range ∘ b') := h.upper_eq ▸ mem_insert _ _
  have he := h.contMDiffOn.mdifferentiableOn (by simp)
  have hes := h.contMDiffOn_symm.mdifferentiableOn (by simp)
  have hA : Disjoint e.target (range (a' i)) := h.disjoint.mono_right (hi.le.trans h.lower_new)
  have hB : Disjoint e.target (range (b' j)) := h.disjoint.mono_right (hj.le.trans h.upper_new)
  have h1 := isSmoothFamily_followedBy he hes ha h.lower_source ha' hA
  have h2 := isSmoothFamily_followedBy he hes hb h.upper_source hb' hB
  have h3 := crosses_followedBy he hes ha.1 hb.1 hab h.lower_source h.upper_source hab' hA hB
  have hr : ∀ {γ : Fin d → Circle → S} {γ' : Circle → S'} {Z : Set S'}, range γ' = Z →
      range (range ∘ followedBy e γ γ') = insert Z (range fun i => e '' range (γ i)) := by
    rintro γ γ' _ rfl
    rw [followedBy, Fin.comp_snoc, Fin.range_snoc]
    exact congrArg (insert _ <| range ·) (funext fun k => range_comp e (γ k))
  have hP : IsAppendedPair e W A B c a b (followedBy e a (a' i)) (followedBy e b (b' j)) :=
    { h with lower_eq := hr hi, upper_eq := hr hj }
  have hta : torus (range ∘ a') = torus (range ∘ followedBy e a (a' i)) :=
    (torus_eq_cons ha'.1 h.lower_eq).trans (torus_eq_cons h1.1 hP.lower_eq).symm
  have htb : torus (range ∘ b') = torus (range ∘ followedBy e b (b' j)) :=
    (torus_eq_cons hb'.1 h.upper_eq).trans (torus_eq_cons h2.1 hP.upper_eq).symm
  have hJ : IsTamedPath (torus (range ∘ followedBy e a (a' i)))
      (torus (range ∘ followedBy e b (b' j)))
      (complexStructurePath (d := d + 1) (SymmetricProductSpace S' (d + 1))) := by
    rwa [← hta, ← htb]
  have h4 := orientsImages_append hP ha hb hab h1 h2 h3 (fun k => Fin.snoc_castSucc ..)
    (fun k => Fin.snoc_castSucc ..) hF hI hJ
  obtain ⟨ε, hε⟩ := exists_sign_eq_of_isCoordinateSystem h1 h2 h3 hta htb
    (isCoordinateSystem_discOrientation ha' hb' hab')
  refine ⟨fun x => ε (F x) * lastSign (crossingFrame (followedBy e a (a' i))
    (followedBy e b (b' j)) (F x)).1, ?_⟩
  rintro x y ⟨x', hx'⟩ ⟨y', hy'⟩ hx hy φ φ' κ r r' β hr hr' him hs hβ hβ'
  have hcls : ∀ {A B A₁ B₁ : Set (SymmetricProductSpace S' (d + 1))} (φ : WhitneyClass A B x' y'),
      A = A₁ → B = B₁ → r'.IsOver φ → ∃ ψ : WhitneyClass A₁ B₁ x' y', r'.IsOver ψ := by
    rintro _ _ _ _ φ rfl rfl h
    exact ⟨φ, h⟩
  obtain ⟨ψ, hψ⟩ := hcls φ' hta htb hr'
  have h5 := h4 x y ⟨x', hta ▸ htb ▸ hx'⟩ ⟨y', hta ▸ htb ▸ hy'⟩ hx hy φ ψ κ r r' β hr hψ him hs hβ
    hβ'
  refine (hε (x := ⟨x', hta ▸ htb ▸ hx'⟩) (y := ⟨y', hta ▸ htb ▸ hy'⟩) ψ φ' _ r' _ hI' hψ hr'
    hβ').trans ?_
  rw [h5]
  show _ * (((lastSign _ * lastSign _ : ℤˣ) : ℤ) * _) = ((_ * _ : ℤˣ) : ℤ) * _
  obtain rfl : F x = x' := hx
  obtain rfl : F y = y' := hy
  push_cast
  ring

end RefinedNotions.SignedNecks

end
