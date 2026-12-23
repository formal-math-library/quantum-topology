/-
The push-off sign of the union of a framed link with a trivial framed knot.
-/
import Canon.Lemmas.Skein.LinkingSign.Bridge
import Canon.Lemmas.Skein.LinkingSign.DiscTransport
import Canon.Lemmas.Skein.LinkingSign.Product

/-!
# The push-off sign of a trivial union

Let `φ` be an oriented coordinate ball of a Hausdorff three-manifold `M`.  The image under `φ`
of the standard flat annulus is a band, `Skein.tiltedBand 0` seen through `φ`, whose centre line
is the image of `Skein.flatAnnulusCore`.

* The disc transport of `φ` is a linking transport of this band
  (`Skein.IsOrientedBall.isLinkingTransport_flatCircleTransport`); the band is null-homologous
  modulo two and its push-off sign is `1`.
* For a family of bands `b` off the coordinate ball with a linking transport `τ`, the product of
  `τ` and the disc transport is a linking transport of `b` together with the new band, with the
  push-off sign of `τ`, and it agrees with `τ` on the paths off the coordinate ball
  (`Skein.IsOrientedBall.exists_isLinkingTransport_append`).
* `Skein.IsTrivialUnion.exists_isLinkingTransport`: the union of a framed link which has a
  linking transport with a trivial framed knot has one, with the same push-off sign.
* `Skein.IsTrivialUnion.pushOffSign_eq_of_forall`: the push-off sign of a null-homologous framed
  link does not change under the union with a trivial framed knot, given that the push-off sign
  of a null-homologous link is read on any of its families of bands and that such a link has a
  linking transport.
-/

open Set Real

open scoped Manifold ContDiff

noncomputable section

namespace Skein

universe u

/-- The centre line of the standard flat annulus is the centre line of the flat band
`Skein.tiltedBand 0`. -/
theorem flatAnnulusCore_eq_range :
    flatAnnulusCore = range fun s : ℝ => tiltedBand 0 (s, 0) := by
  have e0 : ∀ s t : ℝ, tiltedBand 0 (s, t) 0 = (3 / 2 + t / 2) * cos (2 * π * s) := by
    intro s t
    simp [tiltedBand]
  have e1 : ∀ s t : ℝ, tiltedBand 0 (s, t) 1 = (3 / 2 + t / 2) * sin (2 * π * s) := by
    intro s t
    simp [tiltedBand]
  have e2 : ∀ s t : ℝ, tiltedBand 0 (s, t) 2 = 0 := by
    intro s t
    simp [tiltedBand]
  have e3 : ∀ s t : ℝ, tiltedBand 0 (s, t) 0 * tiltedBand 0 (s, t) 0 +
      tiltedBand 0 (s, t) 1 * tiltedBand 0 (s, t) 1 = (3 / 2 + t / 2) ^ 2 := by
    intro s t
    rw [e0, e1]
    linear_combination (3 / 2 + t / 2) ^ 2 * cos_sq_add_sin_sq (2 * π * s)
  ext p
  constructor
  · rintro ⟨hz, hr⟩
    have hp : p ∈ bandSet (fun _ : Fin 1 => tiltedBand 0) := by
      rw [bandSet_tiltedBand_zero]
      exact ⟨hz, by rw [hr]; norm_num, by rw [hr]; norm_num⟩
    obtain ⟨_, s, t, ht, hst⟩ := hp
    change tiltedBand 0 (s, t) = p at hst
    rw [← hst, e3] at hr
    rw [abs_le] at ht
    have ht0 : t = 0 := by nlinarith [ht.1, ht.2]
    exact ⟨s, by rw [← hst, ht0]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨e2 s 0, ?_⟩
    rw [e3]
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The centre line of the image of the flat band under a map `φ` is the image of the centre
line of the standard flat annulus. -/
theorem coreSet_comp_tiltedBand (φ : EuclideanSpace ℝ (Fin 3) → M) :
    coreSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' flatAnnulusCore := by
  rw [flatAnnulusCore_eq_range]
  ext x
  constructor
  · rintro ⟨-, s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨-, ⟨s, rfl⟩, rfl⟩
    exact ⟨0, s, rfl⟩

/-- The disc transport of an oriented coordinate ball, as a path transport on the complement of
the centre line of the image of the flat band. -/
def IsOrientedBall.flatCircleTransport [T2Space M] (hφ : IsOrientedBall o φ) :
    PathTransport ↥(coreSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)))ᶜ ℤˣ :=
  hφ.discTransport.comap
    ⟨Set.inclusion (compl_subset_compl.2 (coreSet_comp_tiltedBand φ).ge), continuous_inclusion _⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The points of the flat band lie in the standard flat annulus. -/
theorem tiltedBand_zero_mem_standardAnnulus (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    tiltedBand 0 (s, t) ∈ standardAnnulus := by
  rw [← bandSet_tiltedBand_zero]
  exact ⟨0, s, t, ht, rfl⟩

/-- **The disc transport is a linking transport** of the image of the flat band under an
oriented coordinate ball: it does not extend over the centre line, for it takes the value `-1`
on a loop inside the coordinate ball. -/
theorem IsOrientedBall.isLinkingTransport_flatCircleTransport [T2Space M]
    (hφ : IsOrientedBall o φ) :
    IsLinkingTransport (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))
      hφ.flatCircleTransport := by
  rintro i ⟨ρ, hρ⟩
  have hT' : φ '' (openStandardBall \ flatAnnulusCore) ⊆
      (coreSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)))ᶜ := by
    rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ hx
    rw [coreSet_comp_tiltedBand] at hx
    obtain ⟨q, hq, hqp⟩ := hx
    have e : q = p := hφ.2.2 (openStandardBall_subset_standardBall
      (flatAnnulusDisc_subset_openStandardBall (flatAnnulusCore_subset_flatAnnulusDisc hq)))
      (openStandardBall_subset_standardBall hp) hqp
    exact hpc (e ▸ hq)
  obtain ⟨x, μ, hμ, hμ1⟩ := hφ.exists_loop_discTransport_eq_neg_one
    (compl_subset_compl.2 (coreSet_comp_tiltedBand φ).ge) hT'
  have h1 : hφ.flatCircleTransport.toFun μ = -1 := hμ1
  have h2 : (ρ.comap (coreComplInclusion _ i)).toFun μ = 1 :=
    hφ.toFun_eq_one_of_forall_mem_image
      (S := (coreSetOff (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) i)ᶜ)
      (fun _ _ ⟨j, _, hj, _⟩ => hj (Subsingleton.elim j i)) ρ _ hμ
  rw [hρ, h1] at h2
  exact absurd h2 (by decide)

/-- The push-off sign of the image of the flat band with respect to the disc transport is `1`:
the upper edge of the band does not cross the flat disc. -/
theorem IsOrientedBall.pushOffSign_flatCircleTransport [T2Space M] (hφ : IsOrientedBall o φ)
    (hc : IsBandFamily I fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) :
    hc.pushOffSign hφ.flatCircleTransport = 1 := by
  unfold IsBandFamily.pushOffSign
  rw [Fin.prod_univ_one]
  exact hφ.discTransport_toFun_of_forall_mem_standardAnnulus _ fun s =>
    ⟨tiltedBand 0 (s, 1), tiltedBand_zero_mem_standardAnnulus s (by simp), rfl⟩

/-- The image of the flat band under an oriented coordinate ball is null-homologous modulo two:
its centre line lies in the coordinate ball. -/
theorem IsOrientedBall.isNull_comp_tiltedBand (hφ : IsOrientedBall o φ)
    (hc : IsBandFamily I fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) : hc.IsNull := by
  intro ρ
  rw [Fin.prod_univ_one]
  exact hφ.toFun_eq_one_of_forall_mem_image' ρ _ fun s => ⟨tiltedBand 0 (s, 0),
    (standardAnnulus_subset_openStandardBall
      (tiltedBand_zero_mem_standardAnnulus s (by simp))).1, rfl⟩

/-- **A linking transport of a trivial union.**  Let `φ` be an oriented coordinate ball of a
Hausdorff manifold and `b` a family of bands which misses the image of the standard ball, with a
linking transport `τ`.  The family `b` together with the image of the flat band has a linking
transport with the push-off sign of `τ` which agrees with `τ` on the paths that miss the image
of the standard ball: the product of `τ` and the disc transport. -/
theorem IsOrientedBall.exists_isLinkingTransport_append [T2Space M] (hφ : IsOrientedBall o φ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (happ : IsBandFamily I (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) :
    ∃ τ' : PathTransport
        ↥(coreSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))ᶜ ℤˣ,
      IsLinkingTransport (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) τ' ∧
      happ.pushOffSign τ' = hb.pushOffSign τ ∧
      ∀ {x y : ↥(coreSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))ᶜ}
        (γ : Path x y), (∀ t, (γ t : M) ∉ φ '' standardBall) →
          τ'.toFun γ = τ.toFun (γ.map (coreComplAppendRight _ b).continuous) := by
  have hc := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hcore : coreSet b ⊆ bandSet b := fun _ ⟨i, s, h⟩ => ⟨i, s, 0, by simp, h⟩
  have hcc : coreSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) ⊆ φ '' standardBall := by
    rw [coreSet_comp_tiltedBand]
    exact image_mono ((flatAnnulusCore_subset_flatAnnulusDisc.trans
      flatAnnulusDisc_subset_openStandardBall).trans openStandardBall_subset_standardBall)
  have hdisc : φ '' flatAnnulusDisc ⊆ φ '' standardBall :=
    image_mono (flatAnnulusDisc_subset_openStandardBall.trans
      openStandardBall_subset_standardBall)
  have hball : φ '' openStandardBall ⊆ (coreSet b)ᶜ := fun _ hx hx' =>
    Set.disjoint_left.1 hd (image_mono openStandardBall_subset_standardBall hx) (hcore hx')
  -- the upper edges of each family as loops off the centre lines of the other
  have hg : ∀ (i : Fin 1) (s : unitInterval), hc.levelLoop i 1 s ∈ (coreSet b)ᶜ := fun i s hx =>
    Set.disjoint_left.1 hd ⟨_, tiltedBand_mem_standardBall 0 (by simp), rfl⟩ (hcore hx)
  have hg' : ∀ (j : Fin n) (s : unitInterval), hb.levelLoop j 1 s ∈
      (coreSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)))ᶜ := fun j s hx =>
    Set.disjoint_left.1 hd (hcc hx) ⟨j, s, 1, by simp, rfl⟩
  have hone : ∀ j : Fin n,
      hφ.flatCircleTransport.toFun ((hb.levelLoop j 1).subtypeMk (hg' j)) = 1 := fun j =>
    hφ.discTransport_toFun_of_forall_notMem _ fun s hx =>
      Set.disjoint_left.1 hd (hdisc hx) ⟨j, s, 1, by simp, rfl⟩
  refine ⟨(hφ.flatCircleTransport.comap (coreComplAppendLeft _ b)).mul
    (τ.comap (coreComplAppendRight _ b)),
    IsLinkingTransport.append hc hb (hd.mono hcc hcore)
      hφ.isLinkingTransport_flatCircleTransport hτ, ?_, fun {x y} γ hγ => ?_⟩
  · rw [hc.pushOffSign_append hb happ hφ.flatCircleTransport τ
      (fun i => (hc.levelLoop i 1).subtypeMk (hg i)) (fun _ _ => rfl)
      (fun j => (hb.levelLoop j 1).subtypeMk (hg' j)) (fun _ _ => rfl),
      hφ.pushOffSign_flatCircleTransport hc, one_mul, Fin.prod_univ_one,
      hφ.toFun_eq_one_of_forall_mem_image hball τ _ fun s => ⟨tiltedBand 0 (s, 1),
        (standardAnnulus_subset_openStandardBall
          (tiltedBand_zero_mem_standardAnnulus s (by simp))).1, rfl⟩,
      mul_one, Finset.prod_eq_one fun j _ => hone j, mul_one]
  · rw [PathTransport.mul_toFun]
    have h1 : (hφ.flatCircleTransport.comap (coreComplAppendLeft _ b)).toFun γ = 1 :=
      hφ.discTransport_toFun_of_forall_notMem _ fun t hx => hγ t (hdisc hx)
    rw [h1, one_mul]
    rfl

/-- A family of bands off the standard ball of an oriented coordinate ball together with the
image of the flat band is null-homologous modulo two exactly if the family is. -/
theorem IsOrientedBall.isNull_append_iff (hφ : IsOrientedBall o φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (happ : IsBandFamily I (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b)) :
    happ.IsNull ↔ hb.IsNull :=
  IsBandFamily.isNull_append_iff
    (hφ.isNull_comp_tiltedBand (SkeinModule.isBandFamily_comp_tiltedBand hφ 0)) hb happ

/-- **Trivial unions are linkable.**  If `L'` is the union of the framed link `L` and a trivial
framed knot, then every family of bands sweeping out `L` with a linking transport `τ` is part of
a family of bands sweeping out `L'` which has a linking transport with the push-off sign of
`τ`, and which is null-homologous modulo two exactly if the given family is. -/
theorem IsTrivialUnion.exists_isLinkingTransport [T2Space M] {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hLb : (L : Set M) = bandSet b) {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ}
    (hτ : IsLinkingTransport b τ) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M) (hb' : IsBandFamily I b')
      (τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ), (L' : Set M) = bandSet b' ∧
        IsLinkingTransport b' τ' ∧ hb'.pushOffSign τ' = hb.pushOffSign τ ∧
        (hb'.IsNull ↔ hb.IsNull) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  rw [hLb] at hd hL'
  have hc := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hset : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hsub : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) ⊆ φ '' standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact Set.mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have happ := hc.append hb (hd.mono_left hsub)
  obtain ⟨τ', hτ', hsign, -⟩ := hφ.exists_isLinkingTransport_append hb hd happ hτ
  exact ⟨_, _, happ, τ', by rw [hL', bandSet_append, hset, Set.union_comm], hτ', hsign,
    hφ.isNull_append_iff hb happ⟩

/-- **The push-off sign of a trivial union**, from the two facts about null-homologous framed
links proved elsewhere: the push-off sign of such a link is the push-off sign of every family of
bands sweeping it out, for every linking transport of the family (`hW`), and such a link has a
family of bands with a linking transport (`hex`).  If `L'` is the union of the framed link `L`
of a connected Hausdorff manifold and a trivial framed knot and `L` is null-homologous modulo
two, then `L'` and `L` have the same push-off sign. -/
theorem IsTrivialUnion.pushOffSign_eq_of_forall [T2Space M] [ConnectedSpace M]
    (hW : ∀ K : FramedLink I M, K.IsNull → ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), (K : Set M) = bandSet b →
      ∀ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ →
        K.pushOffSign = hb.pushOffSign τ)
    (hex : ∀ K : FramedLink I M, K.IsNull → ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (_ : IsBandFamily I b) (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ),
        (K : Set M) = bandSet b ∧ IsLinkingTransport b τ)
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') (hL : L.IsNull) :
    L'.pushOffSign = L.pushOffSign := by
  obtain ⟨n, b, hb, τ, hLb, hτ⟩ := hex L hL
  obtain ⟨n', b', hb', τ', hL'b', hτ', hsign, hnull⟩ := h.exists_isLinkingTransport hb hLb hτ
  have hL' : L'.IsNull :=
    (FramedLink.isNull_iff_of_bandSet_eq hb' hL'b').2 (hnull.2 (hL n b hb hLb))
  rw [hW L' hL' n' b' hb' hL'b' τ' hτ', hsign, hW L hL n b hb hLb τ hτ]

end Skein
