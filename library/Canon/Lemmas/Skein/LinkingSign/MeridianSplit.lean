/-
The push-off sign of a meridian circle together with a family of bands.
-/
import Canon.Lemmas.Skein.LinkingSign.Bridge
import Canon.Lemmas.Skein.LinkingSign.Product
import Canon.Lemmas.Skein.LinkingSign.WellDefined

/-!
# A meridian circle splits from a family of bands

Let `e` be a family of bands in an oriented connected Hausdorff three-manifold whose centre
lines are null-homologous modulo two, and let `m` be a band around a small meridian circle of
the `j`-th centre line, null-homologous modulo two.  Let `τe` and `τm` be linking transports of
`e` and of `m` such that `τe` has the value `-1` on the centre line of `m`, and `τm` is the
transport of a disc spanned by the circle: `-1` on the `j`-th centre line, `1` on the loops
away from the disc.  Then the push-off sign of the union of `m` with the bands of `e` is the
product of the push-off signs of `m` and of `e` (`Skein.IsBandFamily.pushOffSign_union_meridian`).

The product of `τm` and `τe` is a linking transport of the union, and its push-off sign is the
product of the two push-off signs, of the value of `τe` on the push-off of the meridian circle
and of the values of `τm` on the push-offs of the bands of `e`.  The push-off of the meridian
circle is homotopic to the circle in the complement of the centre lines of `e`, where `τe` has
the value `-1` on it; the push-off of the `j`-th band is homotopic to its centre line off the
circle, where `τm` has the value `-1`; the push-offs of the other bands are away from the disc.
The two signs cancel.

## Main results

* `Skein.IsBandFamily.toFun_level_eq_of_disjoint`: a transport on the complement of a set which
  does not meet a band takes the same value on all the level curves of the band.
* `Skein.IsBandFamily.pushOffSign_union_meridian`: the meridian circle splits from the family.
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

/-- A path transport with values in a commutative group on the complement of a set `C` which
does not meet the bands of a family takes the same value on all the level curves
`s ↦ b i (s, t)`, `|t| ≤ 1`, of a band: they are freely homotopic inside the band. -/
theorem toFun_level_eq_of_disjoint {G : Type*} [CommGroup G] {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {C : Set M} (hC : Disjoint (bandSet b) C) (τ : PathTransport ↥Cᶜ G)
    (i : Fin n) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {y y' : ↥Cᶜ} (g : Path y y)
    (g' : Path y' y') (hg : ∀ s : unitInterval, (g s : M) = b i (s, t))
    (hg' : ∀ s : unitInterval, (g' s : M) = b i (s, t')) : τ.toFun g = τ.toFun g' := by
  let K : C(unitInterval × unitInterval, M) :=
    ⟨fun p => b i ((p.2 : ℝ), (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * t'),
      (hb.1 i).continuous.comp (by fun_prop)⟩
  refine τ.toFun_eq_of_freeHomotopy_compl K (fun r => ?_) (fun p => ?_) g g' (fun s => ?_)
    fun s => ?_
  · have h1 := hb.2.1 i 0 ((1 - (r : ℝ)) * t + (r : ℝ) * t')
    rw [zero_add] at h1
    simpa [K] using h1.symm
  · refine Set.disjoint_left.1 hC ⟨i, (p.2 : ℝ), _, ?_, rfl⟩
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    rw [abs_le] at ht ht' ⊢
    constructor <;> nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  · rw [hg]
    simp [K]
  · rw [hg']
    simp [K]

variable [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]

/-- **A meridian circle splits from a family of bands.**  Let `e` be a family of bands in an
oriented connected Hausdorff three-manifold whose centre lines are null-homologous modulo two,
with a linking transport `τe`.  Let `j` be one of the bands and `N` a set which misses the
upper edges of the other bands of `e`.  Let `m` be a band which misses the bands of `e`,
null-homologous modulo two, with a linking transport `τm` which has the value `-1` on the
`j`-th centre line of `e` and `1` on the loops missing `N`, and suppose that `τe` has the value
`-1` on the centre line of `m`.  Then the push-off sign of the union of `m` and the bands of
`e` is the product of the push-off signs of `m` and of `e`. -/
theorem pushOffSign_union_meridian (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {e : Fin n → ℝ × ℝ → M} (he : IsBandFamily I e)
    (henull : he.IsNull) {τe : PathTransport ↥(coreSet e)ᶜ ℤˣ} (hτe : IsLinkingTransport e τe)
    (j : Fin n) {N : Set M} (hNe : ∀ k, k ≠ j → ∀ s : ℝ, e k (s, 1) ∉ N)
    {m : ℝ × ℝ → M} (hm : IsBandFamily I fun _ : Fin 1 => m)
    {τm : PathTransport ↥(coreSet fun _ : Fin 1 => m)ᶜ ℤˣ}
    (hd : Disjoint (bandSet fun _ : Fin 1 => m) (bandSet e))
    (hτm : IsLinkingTransport (fun _ : Fin 1 => m) τm) (hmnull : hm.IsNull)
    (hcore : ∀ {y : ↥(coreSet fun _ : Fin 1 => m)ᶜ} (g : Path y y),
      (∀ s : unitInterval, (g s : M) = e j (s, 0)) → τm.toFun g = -1)
    (hout : ∀ {y : ↥(coreSet fun _ : Fin 1 => m)ᶜ} (g : Path y y),
      (∀ s, (g s : M) ∉ N) → τm.toFun g = 1)
    (hmer : ∀ {y : ↥(coreSet e)ᶜ} (g : Path y y),
      (∀ s : unitInterval, (g s : M) = m (s, 0)) → τe.toFun g = -1)
    {A B C : FramedLink I M} (hA : (A : Set M) = bandSet fun _ : Fin 1 => m)
    (hB : (B : Set M) = bandSet e) (hC : (C : Set M) = (A : Set M) ∪ B) :
    C.pushOffSign = A.pushOffSign * B.pushOffSign := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have happ : IsBandFamily I (Fin.append (fun _ : Fin 1 => m) e) := hm.append he hd
  -- centre lines lie in the bands
  have hsubm : coreSet (fun _ : Fin 1 => m) ⊆ bandSet fun _ : Fin 1 => m := by
    rintro _ ⟨i, s, rfl⟩
    exact ⟨i, s, 0, h0, rfl⟩
  have hsube : coreSet e ⊆ bandSet e := by
    rintro _ ⟨i, s, rfl⟩
    exact ⟨i, s, 0, h0, rfl⟩
  -- the push-offs of the two families, off the centre lines of the other family
  let g : ∀ i : Fin 1, Path (⟨m (0, 1), fun hx => Set.disjoint_left.1 hd ⟨0, 0, 1, h1, rfl⟩
      (hsube hx)⟩ : ↥(coreSet e)ᶜ) ⟨m (0, 1), fun hx =>
        Set.disjoint_left.1 hd ⟨0, 0, 1, h1, rfl⟩ (hsube hx)⟩ := fun i =>
    (hm.levelLoop i 1).subtypeMk (s := (coreSet e)ᶜ) fun s hx =>
      Set.disjoint_left.1 hd ⟨i, s, 1, h1, rfl⟩ (hsube hx)
  let g' : ∀ k : Fin n, Path (⟨e k (0, 1), fun hx => Set.disjoint_left.1 hd
      (hsubm hx) ⟨k, 0, 1, h1, rfl⟩⟩ : ↥(coreSet fun _ : Fin 1 => m)ᶜ)
      ⟨e k (0, 1), fun hx => Set.disjoint_left.1 hd (hsubm hx) ⟨k, 0, 1, h1, rfl⟩⟩ := fun k =>
    (he.levelLoop k 1).subtypeMk (s := (coreSet fun _ : Fin 1 => m)ᶜ) fun s hx =>
      Set.disjoint_left.1 hd (hsubm hx) ⟨k, s, 1, h1, rfl⟩
  have hsign := hm.pushOffSign_append he happ τm τe g (fun i s => rfl) g' fun k s => rfl
  -- the linking transport of `e` on the push-off of the meridian circle
  have hval : ∏ i, τe.toFun (g i) = -1 := by
    rw [Fin.prod_univ_one]
    have hmem : ∀ s : unitInterval, m (s, 0) ∉ coreSet e := fun s hx =>
      Set.disjoint_left.1 hd ⟨0, s, 0, h0, rfl⟩ (hsube hx)
    have e1 : τe.toFun (g 0) = τe.toFun ((hm.levelLoop 0 0).subtypeMk hmem) :=
      hm.toFun_level_eq_of_disjoint (hd.mono_right hsube) τe 0 h1 h0 _ _ (fun s => rfl)
        fun s => rfl
    rw [e1]
    exact hmer _ fun s => rfl
  -- the transport of the meridian circle on the push-offs of the bands of `e`
  have hval' : ∏ k, τm.toFun (g' k) = -1 := by
    rw [Fintype.prod_eq_single j fun k hk => hout (g' k) fun s => hNe k hk s]
    have hmem : ∀ s : unitInterval, e j (s, 0) ∉ coreSet fun _ : Fin 1 => m :=
      fun s hx => Set.disjoint_left.1 hd (hsubm hx) ⟨j, s, 0, h0, rfl⟩
    have e1 : τm.toFun (g' j) = τm.toFun ((he.levelLoop j 0).subtypeMk hmem) :=
      he.toFun_level_eq_of_disjoint (hd.symm.mono_right hsubm) τm j h1 h0 _ _ (fun s => rfl)
        fun s => rfl
    rw [e1]
    exact hcore _ fun s => rfl
  rw [hval, hval', mul_assoc, mul_assoc] at hsign
  -- the three push-off signs, read on the families
  have hC' : (C : Set M) = bandSet (Fin.append (fun _ : Fin 1 => m) e) := by
    rw [hC, hA, hB, bandSet_append]
  have happnull : happ.IsNull := (IsBandFamily.isNull_append_iff hmnull he happ).2 henull
  rw [FramedLink.pushOffSign_eq o hE ((FramedLink.isNull_iff_of_bandSet_eq happ hC').2 happnull)
      happ hC' (IsLinkingTransport.append hm he (hd.mono hsubm hsube) hτm hτe), hsign,
    FramedLink.pushOffSign_eq o hE ((FramedLink.isNull_iff_of_bandSet_eq hm hA).2 hmnull) hm hA
      hτm,
    FramedLink.pushOffSign_eq o hE ((FramedLink.isNull_iff_of_bandSet_eq he hB).2 henull) he hB
      hτe]
  norm_num

end IsBandFamily

end Skein
