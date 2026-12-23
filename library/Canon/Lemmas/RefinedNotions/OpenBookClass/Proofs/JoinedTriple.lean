/-
Triples of the turned two-handle with canonical systems on both sides.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaAdmissible
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.RiseStep
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.IsotopicCores
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.JoinedSystems
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedDiscs
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SlidCores
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TipTriple

/-!
# Triples with canonical systems on both sides

On the surface of a triple of the turned two-handle let a frame have the framing as its last
direction.  Wound in all directions its circles are on a diagram of the surgered manifold, wound in
all directions but the last on one of the manifold of the knot.  With the basepoint at a joined
point where the periodic domains have the Chern numbers of two classes of fields as values, the
triple of these families has canonical systems of orientations for both classes (Ozsváth and Szabó,
*Holomorphic disks and three-manifold invariants: properties and applications*, Section 10).

## Main result

* `RefinedNotions.OpenBookClass.exists_joinedTriple`: the triple.
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerTheory.TwistedInfinity FurtherProofs.ContactClass
open FloerAnalysis.MOV (BoundsDiscIn)
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open FurtherTheory.FloerNaturality (MarkedSurface)
open FurtherProofs.FloerNaturality (markedMulti)

noncomputable section

/-- A joined point is off the bands of every winding. -/
theorem FloerTheory.TorsionNonvanishing.WindFrame.IsJoined.windBand_ne {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ} {F : WindFrame S d k} {w : S}
    (hj : F.IsJoined w) (A : Finset (Fin k)) (n : ℤ) (j : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.windBand A n j p ≠ w := by
  obtain ⟨C, -, -, hw, hC, -⟩ := hj.exists_joined
  rcases F.windBand_mem A n j hp with ⟨u, hu, e⟩ | ⟨i, -, u, hu, e⟩ <;> rw [e]
  · exact fun h => hC j u hu (h ▸ hw)
  · exact hj.ne_dual i u hu

namespace RefinedNotions.OpenBookClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- Circles that an isotopy of the surface carries to each other bound discs of the same kind. -/
theorem HasCoreDisc.of_isotopic {M : Canon.ClosedOrientedManifold 3} {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {U L : Set M.carrier}
    {ι : S → M.carrier} (hU : MOV.IsSide U) (hemb : Topology.IsEmbedding ι)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hr : range ι = frontier U) (hL : IsClosed L) (hLU : Disjoint L (frontier U))
    {b b' : Circle → S} (hb : Topology.IsEmbedding b) (hb' : Topology.IsEmbedding b')
    {f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hf : Manifold.IsSmoothlyIsotopicRefl f)
    (hfb : f '' range b = range b') (h : HasCoreDisc Uᶜ (ι ∘ b) L) :
    HasCoreDisc Uᶜ (ι ∘ b') L := by
  obtain ⟨Φ, hΦU, hΦL, hΦι⟩ := exists_homeomorph_apply_eq hU hemb hι himm hr hL hLU hf
  obtain ⟨F, hF, hFU, hFb, hone⟩ := h
  have hcomp : Φ ∘ ι ∘ b = ι ∘ f ∘ b := funext fun u => hΦι _
  obtain ⟨G, hG, hGr, -, hGb⟩ := Manifold3.exists_disc_of_range_eq
    (Φ.isEmbedding.comp (hemb.comp hb)) (hemb.comp hb')
    (by rw [hcomp, range_comp ι, range_comp ι, range_comp (⇑f), hfb]) (Φ.isEmbedding.comp hF)
    fun z u hz => congrArg Φ (hFb z u hz)
  have hΦ : Φ '' L = L := (image_congr hΦL).trans (image_id' L)
  refine ⟨G, hG, ?_, hGb, ?_⟩
  · rw [hGr, range_comp, ← hΦU, ← image_compl_eq Φ.bijective]
    exact image_mono hFU
  · rw [hGr, range_comp, ← hΦ, ← image_inter Φ.injective, ncard_image_of_injective _ Φ.injective,
      hone]

/-- **The discs of a winding**: if a circle isotopic to the last dual circle bounds a disc that
meets the knot once, and the cores of the other directions bound discs off the knot, then the
circles of the winding without that direction bound discs of these two kinds. -/
theorem exists_discs_family (hD : IsTurnedTriple E D U e)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U)) {k : ℕ}
    {F : WindFrame D.Surface D.d k} {j : Fin k}
    (hbd : ∀ i ≠ F.idx j,
      BoundsDiscIn ((E.toBase '' U)ᶜ \ range (K 0)) (E.toBase ∘ e ∘ F.core i))
    {μ : Circle → D.Surface} (hμ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ)
    (hμK : HasCoreDisc (E.toBase '' U)ᶜ (E.toBase ∘ e ∘ μ) (range (K 0)))
    (hμF : ∃ f : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, Manifold.IsSmoothlyIsotopicRefl f ∧
      f '' range μ = range fun s => F.dual j (s, -3 / 4)) {n : ℤ} {h : Fin D.d → ℝ → ℝ} {η ψ : ℝ}
    (hs : F.IsThetaShift Finset.univ j n h η ψ) (hw : F.IsWinding n (F.shiftHeights j h η ψ)) :
    ∃ G : Fin D.d → Metric.closedBall (0 : ℂ) 1 → X.carrier,
      (∀ i, Topology.IsEmbedding (G i) ∧ range (G i) ⊆ (E.toBase '' U)ᶜ ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → G i z =
          (E.toBase ∘ e) (F.family (Finset.univ.erase j) n (F.shiftHeights j h η ψ) i u)) ∧
      ∃ i₀, (∀ i, i ≠ i₀ → Disjoint (range (G i)) (range (K 0))) ∧
        (range (G i₀) ∩ range (K 0)).ncard = 1 := by
  have hK : IsClosed (range (K 0)) := ((K.periodic' 0).compact_of_continuous Real.two_pi_pos.ne'
    (K.contMDiff' 0).continuous).isClosed
  have hc := (hw.isAttachingFamily (Finset.univ.erase j)).1
  have hKU : Disjoint (range (K 0)) (frontier (E.toBase '' U)) := by
    rw [← hD.placed_base.range_eq]
    exact disjoint_right.2 fun _ ⟨x, hx⟩ => hx ▸ (toBase_mem_of_isTurnedTriple hD hX x).2
  obtain ⟨f, hf, hfr⟩ := hμF
  refine exists_discs_of_boundsDiscIn (M := (reversed X).toClosed) hD.placed_base hX hK hc
    (m := F.idx j) (.of_isotopic (M := (reversed X).toClosed) hX hD.placed_base.isEmbedding
      hD.placed_base.contMDiff hD.placed_base.injective_mfderiv hD.placed_base.range_eq hK hKU
      hμ.isEmbedding (hc _).isEmbedding hf (hfr.trans ?_) hμK) fun i hi => ?_
  · rw [← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun s => (hs.erase_idx_exp s).symm)
  exact boundsDiscIn_family hw (fun l hl => by
    obtain rfl : l = j := by simpa using hl
    exact hi.symm) hD.placed_base.isEmbedding.continuous
    (toBase_mem_of_isTurnedTriple hD hX) (hbd i hi)

/-- **Winding a triple with a joined basepoint**: let the periodic domains of a frame have at a
joined point the opposites of their pairings with `s₀` as values, and let `s` pair in the same way
with those that do not jump across the framing.  Then a triple of windings has canonical systems for
both classes. -/
theorem exists_joinedTriple (hD : IsTurnedTriple E D U e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U)) (hgen : IsGeneric D (.refl _))
    (Δ : MultiAnalyticData (markedMulti D (.refl _))) {s₀ : X₀.SpinClass} {s : X.SpinClass}
    {v₀ v : Fin D.d → ℤ} (hv₀ : IsChernVector (surgeredDiagram hD hU hgen Δ) s₀ v₀)
    (hv : IsChernVector (baseDiagram hD hX hgen Δ) s v) {k : ℕ}
    {F : WindFrame D.Surface D.d (k + 1)} {w : D.Surface} (hFl : F.lower = D.curve 0)
    (hj : F.IsJoined w)
    (hF₀ : ∀ q x, (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic q) (F.lower i) θ (x i)) → F.periodic q w = -(x ⬝ᵥ v₀))
    (hF : ∀ (q : Fin k) x, (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic q.castSucc) (F.lower i) θ (x i)) → x ⬝ᵥ v₀ = x ⬝ᵥ v)
    (hbd₀ : ∀ j, BoundsDiscIn Uᶜ (e ∘ F.core j))
    (hbd : ∀ j ≠ F.idx (Fin.last k),
      BoundsDiscIn ((E.toBase '' U)ᶜ \ range (K 0)) (E.toBase ∘ e ∘ F.core j))
    {μ : Circle → D.Surface} (hμ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ)
    (hμK : HasCoreDisc (E.toBase '' U)ᶜ (E.toBase ∘ e ∘ μ) (range (K 0)))
    (hμF : ∃ f : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface, Manifold.IsSmoothlyIsotopicRefl f ∧
      f '' range μ = range fun s => F.dual (Fin.last k) (s, -3 / 4)) :
    ∃ (D' : MultiDiagram 3) (e' : D'.Surface → X₀.carrier) (hD' : IsTurnedTriple E D' U e'),
      (∀ m, HasSubordinatePosition (D'.curve 2) (D'.curve 1) (D'.w m) 1) ∧
      IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e' ∘ D'.curve 2 i) (range (K 0)) ∧
      ∀ {Y} (hY : IsGeneric D' Y) (Δ' : MultiAnalyticData (markedMulti D' Y)),
        (∃ or, (surgeredDiagram hD' hU hY Δ').IsCanonicalOrientation or s₀) ∧
          ∃ or, (baseDiagram hD' hX hY Δ').IsCanonicalOrientation or s := by
  have hd : 0 < D.d := D.d_pos
  have he₁ : Finset.univ.map Fin.castSuccEmb = Finset.univ.erase (Fin.last k) := by
    ext i
    simp [Fin.exists_castSucc_eq]
  have h₀ := holdsForWindings_isCanonicalOrientation (surgeredDiagram hD hU hgen Δ) hd hv₀ hFl hj
    (.refl _) hF₀
  have h₁ := holdsForWindings_isCanonicalOrientation (baseDiagram hD hX hgen Δ) hd hv hFl hj
    Fin.castSuccEmb fun q x hx => (hF₀ _ x hx).trans (congrArg (-·) (hF q x hx))
  rw [Finset.map_refl] at h₀
  rw [he₁] at h₁
  obtain ⟨N₁, H⟩ := h₀.and (exists_hasRiseMatrix F hd (Finset.mem_univ (Fin.last k)) h₁)
  -- a winding by many turns
  obtain ⟨N, hN₁, hN⟩ : ∃ N : ℕ, N₁ ≤ N ∧ ∑ b, |F.periodic b w| < |-(N : ℤ)| :=
    ⟨N₁ + (∑ b, |F.periodic b w|).toNat + 1, by omega, by
      rw [abs_neg, Nat.abs_cast]
      have := Int.self_le_toNat (∑ b, |F.periodic b w|)
      push_cast
      omega⟩
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  obtain ⟨δ₁, hδ₁, H⟩ := H N hN₁
  have hflat {r : ℝ} (hr : 0 < r) : IsFlatTranslate r (0 : Fin D.d → ℝ → ℝ) :=
    fun j => ⟨contDiff_const, fun _ => rfl, fun t => ⟨by simpa using hr.le, by simp [hr.le]⟩⟩
  have hw := hwind 0 (hflat hδ₀)
  obtain ⟨H₀, η, ψ, hsh, hw', H₁, hη, hb, -⟩ := H 0 (hflat hδ₁) hw
  have hb' (q s) := (hb q s).le
  -- the triple of the two windings
  let M := hsh.triple hd (hw.isPreconnected _) (hw'.isPreconnected _)
  have hwb (q) (p : ℝ × ℝ) (hp : |p.2| < 1) := hj.windBand_ne Finset.univ (-(N : ℤ)) q hp
  have hoff {A : Finset (Fin (k + 1))} {h : Fin D.d → ℝ → ℝ}
      (hh : F.IsSmallTranslate (-(N : ℤ)) h) : w ∉ circleSet (F.family A (-(N : ℤ)) h) := fun hm =>
    let ⟨q, u, hu⟩ := mem_iUnion.1 hm
    hj.windBand_ne A _ q (hh.abs_lt q _) hu
  have hwM : w ∉ ⋃ i, ⋃ c, range (M.curve i c) := fun h =>
    (hsh.iUnion_curve.subset h).elim (fun h => h.elim hj.notMem_lower (hoff hsh.small))
      (hoff hsh.small_shift)
  let D' := pointMulti M rfl fun i h => hwM (mem_iUnion.2 ⟨i, h⟩)
  have hK' := exists_discs_family hD hX hbd hμ hμK hμF hsh hw'
  have hl (i u) : D.curve 0 i u = F.lower i u := by rw [hFl]
  have hD' : IsTurnedTriple E D' U e := {
    one := rfl
    isAdmissible := fun φ hφ hne => hsh.isAdmissible_at hη hw hw' hb' hwb
      (fun g hg => (hj.apply_eq_sum hw (fun _ _ => by simp) hg).2) hN hwM
      (fun i => (hφ i).mono (singleton_subset_iff.2 ⟨⟨0, Nat.one_pos⟩, rfl⟩)) hne
    disjoint := hD.disjoint
    placed := { hD.placed with
      lower_null := fun i => by
        obtain ⟨f, hf, hfu⟩ := hD.placed.lower_null i
        exact ⟨f, hf, fun ζ u h => (hfu ζ u h).trans (congrArg e (hl i u))⟩
      upper_null := fun i => by
        obtain ⟨f, hf, hfu⟩ := boundsDiscIn_family hw (A := Finset.univ) (by simp)
          hD.placed.isEmbedding.continuous (fun x => ((BP.isOpen_of_isSide hU).frontier_eq.subset
            (hD.placed.range_eq.subset (mem_range_self x))).2) (hbd₀ i)
        exact ⟨f, hf.trans sdiff_empty.ge, hfu⟩ }
    placed_base := { hD.placed_base with
      lower_null := fun i => by
        obtain ⟨f, hf, hfu⟩ := hD.placed_base.lower_null i
        exact ⟨f, hf, fun ζ u h => (hfu ζ u h).trans (congrArg (E.toBase ∘ e) (hl i u))⟩
      upper_null := fun i => by
        obtain ⟨f, hf, -⟩ := hK'
        exact ⟨⟨f i, (hf i).1.continuous⟩, (hf i).2.1.trans sdiff_empty.ge, (hf i).2.2⟩ } }
  have hlow (Y : MarkedSurface D.Surface) : (range fun i => range (Y.map ∘ D.curve 0 i)) =
      range fun i => range (Y.map ∘ F.lower i) := by rw [hFl]
  have hs' := fun _ : Fin D'.k => hasSubordinatePosition_family hsh hb' hwb
  refine ⟨D', e, hD', hs', hD'.isDualCore_of_discs hU hX hs' hK', fun {Y} hY Δ' =>
    ⟨H₀ _ Y.map ⟨rfl, rfl, rfl, fun x => congrArg e (Y.map.symm_apply_apply x),
      Y.isOrientationPreservingOn, hlow Y, rfl, rfl⟩, H₁ _ Y.map ⟨rfl, rfl, rfl,
        fun x => congrArg (E.toBase ∘ e) (Y.map.symm_apply_apply x), Y.isOrientationPreservingOn,
        hlow Y, rfl, rfl⟩⟩⟩

end RefinedNotions.OpenBookClass

end
