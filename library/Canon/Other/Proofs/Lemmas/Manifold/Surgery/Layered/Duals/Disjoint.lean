import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DualBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Triple
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Reach

/-!
# Disjoint curves crossing a third once

Two disjoint curves crossing `y` once each are carried to one another keeping `y`: the twist of the
first along `y` meets the second and `y` only in one common point, where the exchange of two curves
at a common crossing applies.

## Main results

* `Canon.IsDualBand.carriedKeeping_twist`: a curve is carried to its twist along `y`;
* `Canon.CarriedKeeping.of_disjoint`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve crossing `y` once is carried, keeping `y`, to its twist along a band about `y`. -/
theorem IsDualBand.carriedKeeping_twist [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {U : Set F} {e : ℝ × ℝ → F} {a b y : SimpleClosedCurve (𝓡 2) F} {w η μ C c r : ℝ}
    {L : ℝ → ℝ × ℝ} (hB : IsDualBand e a b y w η μ C c L) (heU : e '' strip w ⊆ U)
    (ht : a.IsTransverse y) (h1 : (a.range ∩ y.range).ncard = 1) (hr : 0 < r) (hrw : r < w)
    (h : IsAnnularBand (𝓡 2) (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2))) (n : ℤˣ) :
    CarriedKeeping o U y a (a.mapDiffeomorph (bandTwist h n)) ∧
      bandTwist h n '' y.range = y.range ∧ bandTwist h n '' U = U ∧
      ∀ p, p ∉ e '' strip r → bandTwist h n p = p := by
  have hrange : range (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)) = e '' strip r :=
    ((hB.fibred.band.mono hr hrw.le).isBand_squeezeLine).2
  have hsub : range (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)) ⊆ U :=
    hrange ▸ (image_mono fun q hq => lt_trans (show |q.2| < r from hq) hrw).trans heU
  have hcore : ∀ x, (fun q : ℝ × ℝ => e (q.1, squeezeLine r q.2)) (x, 0) = y x := fun x => by
    simp [squeezeLine, hB.core]
  obtain ⟨l, hl, hlt⟩ := IsDualLetter.exists_twist_eq (o := o) (y := y) h hsub
    (.inl (congrArg range (funext hcore))) hcore (g := a) ht.symm (by rwa [inter_comm]) n
  refine ⟨.of_twist hl IsIsotopicToIdIn.id (image_id _) ?_, ?_, ?_,
    fun p hp => Band.twist_of_notMem (hrange ▸ hp) _⟩
  · rw [image_id, a.range_mapDiffeomorph, show ⇑l.twist = ⇑(bandTwist h n) from funext hlt]
  · rw [show ⇑(bandTwist h n) = ⇑l.twist from (funext hlt).symm]
    exact hl.2.2.2.1
  · exact image_eq_of_eqOn_compl (bandTwist h n).bijective fun p hp =>
      Band.twist_of_notMem (fun hm => hp (hsub hm)) _

/-- Disjoint curves in an open set which cross `y` once each are carried to one another keeping
`y`. -/
theorem CarriedKeeping.of_disjoint [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    {U : Set F} (hU : IsOpen U) {a b y : SimpleClosedCurve (𝓡 2) F} (hyU : y.range ⊆ U)
    (haU : a.range ⊆ U) (hbU : b.range ⊆ U) (hay : a.MeetsOnce y) (hby : b.MeetsOnce y)
    (hab : Disjoint a.range b.range) : CarriedKeeping o U y a b := by
  obtain ⟨p₀, hp₀⟩ := ncard_eq_one.1 hay.2
  obtain ⟨p₁, hp₁⟩ := ncard_eq_one.1 hby.2
  have hne : p₀ ≠ p₁ := by
    rintro rfl
    exact disjoint_left.1 hab (hp₀.symm ▸ mem_singleton p₀ : p₀ ∈ a.range ∩ y.range).1
      (hp₁.symm ▸ mem_singleton p₀ : p₀ ∈ b.range ∩ y.range).1
  obtain ⟨a', b', y', e, w, η, μ, C, L, ⟨hra, hrb, hry⟩, ⟨ha0, hb0⟩, hB, heU⟩ :=
    exists_isDualBand o hU hyU hay.1 hby.1 hp₀ hp₁ hne
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  obtain ⟨r, hr, hrw, htw⟩ := (hB.eventually_twist 1).exists
  obtain ⟨hband, hrange⟩ := (hB.fibred.band.mono hr hrw.le).isBand_squeezeLine
  obtain ⟨t₀, -, -, -, -, -, -, hmeet⟩ := htw hband
  have hay' : a'.IsTransverse y' := hay.1.of_range_eq hra hry
  obtain ⟨hcarry, hTy, hTU, hTfix⟩ := hB.carriedKeeping_twist o heU hay'
    (by rw [hra, hry]; exact hay.2) hr hrw hband 1
  set T := bandTwist hband ((1 : ℤˣ) : ℤ)
  set γ := a'.mapDiffeomorph T
  -- the twisted curve meets `y` at the crossing of `b` only
  have hw := hB.fibred.band.pos
  have hTp : T p₀ = p₁ := by
    rw [← ha0, ← hB.fibred.fibre 0 (by simpa using hw)]
    refine (hB.fibred.band.twist_squeezeLine_apply hr hrw.le ((1 : ℤˣ) : ℤ)
      (x := 0) (s := 0) (by simpa using hw)).trans ?_
    rw [squeezedStep_zero hr, ← hb0, ← (hB.path 0 ⟨by linarith [hB.pos], hB.pos.le⟩).2.1, hB.start]
    norm_num
  have hiγy : γ.range ∩ y'.range = {p₁} := by
    rw [a'.range_mapDiffeomorph, ← hTy, ← image_inter (f := ⇑T) T.injective, hra, hry, hp₀,
      image_singleton, hTp]
  have hγy : γ.IsTransverse y' := (hay'.mapDiffeomorph T).of_range_eq rfl
    (by rw [y'.range_mapDiffeomorph, hTy])
  -- all common points with `b` lie in the band
  have hcommon : ∀ s t, γ s = b' t → b' t ∈ e '' strip w := fun s t hst => by
    by_contra hout
    have hs : a' s ∉ e '' strip r := fun hm => by
      obtain ⟨⟨x, v⟩, hv, hxv⟩ := hm
      refine hout ?_
      rw [← hst]
      change T (a' s) ∈ _
      have hv' : |v| < w := lt_trans (show |v| < r from hv) hrw
      rw [← hxv]
      exact ⟨_, show ((x + (1 : ℤˣ).val * squeezedStep r v, v) : ℝ × ℝ) ∈ strip w from hv',
        (hB.fibred.band.twist_squeezeLine_apply hr hrw.le _ hv').symm⟩
    have : a' s = b' t := (hTfix _ hs).symm.trans hst
    rw [← hra, ← hrb] at hab
    exact disjoint_left.1 hab ⟨s, rfl⟩ ⟨t, this.symm⟩
  have hγb : γ.IsTransverse b' := fun s t hst => (hmeet s t hst (hcommon s t hst)).2
  have hiγb : γ.range ∩ b'.range = {p₁} := by
    have hp : p₁ ∈ γ.range ∩ b'.range :=
      ⟨(hiγy.symm ▸ mem_singleton p₁ : p₁ ∈ γ.range ∩ y'.range).1, 0, hb0⟩
    refine subset_antisymm ?_ (singleton_subset_iff.2 hp)
    rintro z ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨⟨s', hs'⟩, t', ht'⟩ := hp
    rw [mem_singleton_iff, ← ht, ← ht', (hmeet s t ht.symm (hcommon s t ht.symm)).1,
      (hmeet s' t' (hs'.trans ht'.symm) (hcommon s' t' (hs'.trans ht'.symm))).1]
  have hγU : γ.range ⊆ U := by
    rw [a'.range_mapDiffeomorph, hra]
    exact (image_mono haU).trans hTU.subset
  obtain ⟨β, d, g, hβ, hβU, hβd, hdg, hdg1, h, hh, hhy, him⟩ := exists_twist_image_eq_fixing o hU
    hγU (hrb ▸ hbU) hγy (hby.1.of_range_eq hrb hry) hγb hiγy (by rw [hrb, hry, hp₁]) hiγb
  obtain ⟨l, hl, hlt⟩ := IsDualLetter.exists_twist_eq (o := o) (y := y) hβ
    (hβU.trans sdiff_subset)
    (.inr (disjoint_left.2 fun p hp hpy => (hβU hp).2 (hry.symm ▸ hpy))) hβd hdg hdg1 1
  refine CarriedKeeping.trans (b := γ) ?_ (CarriedKeeping.of_twist hl hh ?_ ?_)
  · exact hcarry.congr_range hra rfl hry
  · rw [← hry]
    exact hhy.image_eq.trans (image_id _)
  · rw [← hrb, show ⇑l.twist = Band.twist β ((1 : ℤˣ) : ℤ) from funext hlt]
    exact him

end Canon
