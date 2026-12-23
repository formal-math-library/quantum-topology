/-
The meridian band of a centre line of a family of bands, off a compact set.
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.LinkingSign.Linkable
import Canon.Lemmas.Skein.LinkingSign.Meridian
import Canon.Lemmas.Skein.LinkingSign.MeridianSplit
import Canon.Lemmas.Skein.LinkingSign.Spectator0

/-!
# The meridian band of a centre line, off a compact set

Let `c` be a family of bands in an oriented connected Hausdorff three-manifold, `j` one of its
bands and `K` a compact set off the centre lines.  `Skein.IsBandFamily.exists_meridian_band`
gives a band `μ` around a small meridian circle of the `j`-th centre line, off `K` and off the
centre lines, such that

* adding `μ` to a framed link inside `K` is adding a trivial framed knot;
* a transport with values in the signs on the complement of the centre lines has the value `-1`
  on the centre line of `μ` exactly if it does not extend over the `j`-th centre line;
* adding `μ` to the union of a framed link `Y` inside `K` and the bands of `c` made thin enough
  does not change the push-off sign, if that union is null-homologous modulo two.

The band is the meridian band of `Skein.IsBandFamily.exists_meridian_of_isClosed` for the closed
set made of `K` and the bands of `c` other than the `j`-th.  Its disc transport is a linking
transport with the value `-1` on the `j`-th centre line and `1` on the loops inside that closed
set, and a linking transport of the union of `Y` and the thin bands has the value `-1` on the
meridian circle, so that `Skein.IsBandFamily.pushOffSign_union_meridian` applies.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/- As in `Canon.Lemmas.Skein.LinkingSign.Class`: the priority of these instances is lowered so
that unions of framed links elaborate as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

namespace IsBandFamily

variable [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]

/-- **The meridian band of a centre line, off a compact set.**  Let `c` be a family of bands in
an oriented connected Hausdorff three-manifold, `j` one of its bands and `K` a compact set off
the centre lines.  There is a band `μ` off `K` and off the centre lines of `c` such that

* a framed link inside `K` together with `μ` is the union of that link and a trivial framed
  knot;
* a path transport with values in the signs on the complement of the centre lines of `c` has
  the value `-1` on the centre line of `μ` exactly if it is not the restriction of a path
  transport on the complement of the centre lines other than the `j`-th;
* for every sufficiently small `w` and every framed link `Y` inside `K` which misses the bands
  of `c` made thinner by the factor `w`, if the union `Z` of `Y` and these thin bands is
  null-homologous modulo two, then `Z` and the union of `Z` and `μ` have the same push-off
  sign. -/
theorem exists_meridian_band (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c) (j : Fin n)
    (K : Set M) (hK : IsCompact K) (hKc : Disjoint K (coreSet c)) :
    ∃ μ : ℝ × ℝ → M, IsBandFamily I (fun _ : Fin 1 => μ) ∧
      Disjoint (bandSet fun _ : Fin 1 => μ) K ∧
      Disjoint (bandSet fun _ : Fin 1 => μ) (coreSet c) ∧
      (∀ L L₁ : FramedLink I M, (L : Set M) ⊆ K →
        (L₁ : Set M) = (L : Set M) ∪ bandSet (fun _ : Fin 1 => μ) → IsTrivialUnion o L L₁) ∧
      (∀ (τ : PathTransport ↥(coreSet c)ᶜ ℤˣ) (y : ↥(coreSet c)ᶜ) (g : Path y y),
        (∀ s : unitInterval, (g s : M) = μ (s, 0)) →
        (τ.toFun g = -1 ↔ ¬∃ ρ : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ,
          ρ.comap (coreComplInclusion c j) = τ)) ∧
      ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ Y Z Z₁ : FramedLink I M,
        (Y : Set M) ⊆ K → Disjoint (Y : Set M) (bandSet (Skein.thinBand w c)) →
        (Z : Set M) = (Y : Set M) ∪ bandSet (Skein.thinBand w c) →
        (Z₁ : Set M) = (Z : Set M) ∪ bandSet (fun _ : Fin 1 => μ) → Z.IsNull →
        Z₁.pushOffSign = Z.pushOffSign := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  -- the closed set made of `K` and the bands of `c` other than the `j`-th
  have hFc : IsClosed (K ∪ ⋃ k ∈ {k : Fin n | k ≠ j}, band c k) :=
    hK.isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun k _ => (hc.isCompact_band k).isClosed)
  have hjF : ∀ s, c j (s, 0) ∉ K ∪ ⋃ k ∈ {k : Fin n | k ≠ j}, band c k := by
    rintro s (hx | hx)
    · exact Set.disjoint_left.1 hKc hx ⟨j, s, rfl⟩
    · obtain ⟨k, hk, ⟨s', t⟩, ⟨-, ht⟩, h⟩ := mem_iUnion₂.1 hx
      exact hk (hc.2.2.2.1 k j s' t s 0 (abs_le.2 ht) h0 h).1
  -- the meridian band off that closed set, with its disc transport
  obtain ⟨μ, hμ, τμ, hμF, hμc, htriv, hτμ, hμnull, hμsign, hM2, hin, hM1⟩ :=
    hc.exists_meridian_of_isClosed o hE j hFc hjF
  -- the bands of `c` made thin enough miss the meridian band
  have hμclosed : IsClosed (bandSet fun _ : Fin 1 => μ) :=
    FramedLink.isClosed_coe (⟨_, 1, _, hμ, rfl⟩ : FramedLink I M)
  obtain ⟨w₀, hw₀, hw₀1, hdisj⟩ := exists_pos_forall_disjoint_thinBand hc hμclosed
    fun i s hx => Set.disjoint_left.1 hμc hx ⟨i, s, rfl⟩
  refine ⟨μ, hμ, hμF.mono_right subset_union_left, hμc,
    fun L L₁ hLK hL₁ => htriv L L₁ (hLK.trans subset_union_left) hL₁,
    fun τ y g hg => hM1 c j hc.isClosed_coreSet rfl (fun _ hx => Or.inr hx) τ 0 g hg,
    w₀, hw₀, fun w hw hww₀ Y Z Z₁ hYK hYd hZ hZ₁ hZnull => ?_⟩
  -- the union of a framed link inside `K` and the thin bands, with a linking transport
  have hw1 : w ≤ 1 := hww₀.trans hw₀1
  have hthin : IsBandFamily I (Skein.thinBand w c) := hc.thinBand hw hw1
  obtain ⟨k, y, hy, hYy⟩ := Y.exists_bands
  have hYy' : (Y : Set M) = bandSet y := hYy
  have hty : Disjoint (bandSet (Skein.thinBand w c)) (bandSet y) := by
    rw [← hYy']
    exact hYd.symm
  have happ : IsBandFamily I (Fin.append (Skein.thinBand w c) y) := hthin.append hy hty
  have hZe : (Z : Set M) = bandSet (Fin.append (Skein.thinBand w c) y) := by
    rw [hZ, hYy', bandSet_append, Set.union_comm]
  have happnull : happ.IsNull := (FramedLink.isNull_iff_of_bandSet_eq happ hZe).1 hZnull
  obtain ⟨τe, hτe⟩ := happ.exists_isLinkingTransport o hE happnull
  have hA : (⟨_, 1, _, hμ, rfl⟩ : FramedLink I M).pushOffSign = 1 := by
    rw [FramedLink.pushOffSign_eq o hE ((FramedLink.isNull_iff_of_bandSet_eq hμ rfl).2 hμnull)
      hμ rfl hτμ, hμsign]
  have key := pushOffSign_union_meridian o hE happ happnull hτe (Fin.castAdd k j)
    (N := (K ∪ ⋃ k ∈ {k : Fin n | k ≠ j}, band c k)ᶜ) (fun k' hk' s hx => hx ?_) hμ
    (by
      rw [bandSet_append]
      exact Set.disjoint_union_right.2 ⟨hdisj w hw hww₀,
        hμF.mono_right ((hYy' ▸ hYK).trans subset_union_left)⟩)
    hτμ hμnull
    (fun g hg => hM2 g fun s => (hg s).trans (by
      rw [Fin.append_left, thinBand_apply, mul_zero]))
    (fun g hg => hin g fun s => not_not.1 (hg s))
    (fun g hg => (hM1 (Fin.append (Skein.thinBand w c) y) (Fin.castAdd k j)
      happ.isClosed_coreSet ?_ ?_ τe 0 g hg).2 (hτe _))
    (A := ⟨_, 1, _, hμ, rfl⟩) (B := Z) (C := Z₁) rfl hZe (hZ₁.trans (Set.union_comm _ _))
  · rw [key, hA, one_mul]
  · -- the upper edges of the other bands lie in the closed set
    induction k' using Fin.addCases with
    | left i =>
      refine Or.inr (mem_iUnion₂.2 ⟨i, fun hij => hk' (by rw [hij]), ?_⟩)
      rw [Fin.append_left, thinBand_apply, mul_one]
      exact ⟨(s, w), ⟨mem_univ _, ⟨by linarith, hw1⟩⟩, rfl⟩
    | right i =>
      refine Or.inl (hYK ?_)
      rw [hYy', Fin.append_right]
      exact ⟨i, s, 1, h1, rfl⟩
  · -- the `j`-th centre line of the thin bands is that of `c`
    refine congrArg range (funext fun s => ?_)
    rw [Fin.append_left, thinBand_apply, mul_zero]
  · -- the other centre lines lie in `K` or are centre lines of `c`
    rintro x ⟨k', s, hk', rfl⟩
    induction k' using Fin.addCases with
    | left i =>
      refine Or.inr ⟨i, s, fun hij => hk' (by rw [hij]), ?_⟩
      rw [Fin.append_left, thinBand_apply, mul_zero]
    | right i =>
      refine Or.inl (Or.inl (hYK ?_))
      rw [hYy', Fin.append_right]
      exact ⟨i, s, 0, h0, rfl⟩

end IsBandFamily

end Skein
