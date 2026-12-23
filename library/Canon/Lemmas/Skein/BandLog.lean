/-
Continuous logarithms on the bands of a framed link and their continuation along isotopies.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Topology.CircleLog

/-!
# Continuous logarithms on bands

A complex function without zeros on a band of a framed link may or may not have a continuous
logarithm there: it has one exactly when it does not wind around the origin along the band.
Whether it does is unchanged when the band and the function move continuously, and this gives
invariants of isotopy that see more than the number of components.

## Main definitions and results

* `Skein.HasLogOn S f`: the function `f` has a continuous logarithm on the set `S`.
* `Skein.hasLogOn_band_of_isotopy`: along an isotopy of bands, and a continuous family of
  functions without zeros on the moving band, a continuous logarithm at one time gives one at
  any other time.
* `Skein.connectedComponentIn_bandSet`: the connected components of the set swept out by a band
  family are its bands.
* `Skein.FramedLink.IsotopicB.forall_hasLogOn_iff`: for a continuous function without zeros on
  the manifold, having a continuous logarithm on every component of a framed link is an isotopy
  invariant.
* `Skein.IsNested`: a subset of the plane one of whose components winds around a point of
  another.
* `Skein.FramedLink.IsotopicB.isNested_iff`: isotopic framed links of the plane are nested or not
  together.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The complex function `f` has a continuous logarithm on the set `S`. -/
def HasLogOn {X : Type*} [TopologicalSpace X] (S : Set X) (f : X → ℂ) : Prop :=
  ∃ l : X → ℂ, ContinuousOn l S ∧ ∀ x ∈ S, Complex.exp (l x) = f x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Logarithms continue along isotopies.**  Let `F u`, `0 ≤ u ≤ 1`, be a continuous family of
band families of a Hausdorff manifold and `g u` a continuous family of complex functions such that
`g u` has no zero on the `j`-th band of `F u`.  If `g a` has a continuous logarithm on the `j`-th
band of `F a`, then `g b` has one on the `j`-th band of `F b`. -/
theorem hasLogOn_band_of_isotopy [T2Space M] {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) (j : Fin n)
    {g : ℝ → M → ℂ} (hg : Continuous fun p : ℝ × M => g p.1 p.2)
    (hg0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ band (F u) j, g u x ≠ 0)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : HasLogOn (band (F a) j) (g a)) : HasLogOn (band (F b) j) (g b) := by
  obtain ⟨l, hl, hexp⟩ := h
  -- the parameter runs from `a` to `b`
  set u : unitInterval → ℝ := fun τ => a + τ * (b - a) with hu_def
  have hu : ∀ τ, u τ ∈ Icc (0 : ℝ) 1 := fun τ => by
    have h0 := τ.2.1
    have h1 := τ.2.2
    simp only [hu_def, mem_Icc]
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  -- the quotient map from the strip to the annulus, with the parameter
  let Q : C(unitInterval × (ℝ × Icc (-1 : ℝ) 1), unitInterval × (Circle × Icc (-1 : ℝ) 1)) :=
    (ContinuousMap.id _).prodMap stripToAnnulus
  have hQ : Topology.IsQuotientMap Q := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h1 : IsOpenQuotientMap (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
      Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
        (Homeomorph.mulLeft₀ (2 * Real.pi) hpi).isOpenQuotientMap
    have h2 : IsOpenQuotientMap stripToAnnulus := h1.prodMap IsOpenQuotientMap.id
    exact (IsOpenQuotientMap.id.prodMap h2).isQuotientMap
  -- the moving function on the strip
  let Ψ : C(unitInterval × (ℝ × Icc (-1 : ℝ) 1), ℂ) :=
    ⟨fun p => g (u p.1) (F (u p.1) j (p.2.1, p.2.2)), by
      have h1 : Continuous fun p : unitInterval × (ℝ × Icc (-1 : ℝ) 1) => u p.1 := by
        simp only [hu_def]
        fun_prop
      have h2 : Continuous fun p : unitInterval × (ℝ × Icc (-1 : ℝ) 1) =>
          ((u p.1, p.2.1, (p.2.2 : ℝ)) : ℝ × ℝ × ℝ) := by
        simp only [hu_def]
        fun_prop
      exact hg.comp (h1.prodMk ((hF j).comp h2))⟩
  have hfac : Function.FactorsThrough Ψ Q := by
    rintro ⟨τ, p⟩ ⟨τ', q⟩ hpq
    have h1 : τ = τ' := congrArg Prod.fst hpq
    have h2 : stripToAnnulus p = stripToAnnulus q := congrArg Prod.snd hpq
    obtain ⟨h3, k, hk⟩ := stripToAnnulus_eq_iff.1 h2
    subst h1
    show g (u τ) (F (u τ) j (p.1, p.2)) = g (u τ) (F (u τ) j (q.1, q.2))
    rw [hk, h3, (hband (u τ) (hu τ)).apply_add_int j q.1 q.2 k]
  let Φ : C(unitInterval × (Circle × Icc (-1 : ℝ) 1), ℂ) := hQ.lift Ψ hfac
  have hΦ : ∀ τ (p : ℝ × Icc (-1 : ℝ) 1),
      Φ (τ, stripToAnnulus p) = g (u τ) (F (u τ) j (p.1, p.2)) := fun τ p =>
    congrArg (fun f : C(unitInterval × (ℝ × Icc (-1 : ℝ) 1), ℂ) => f (τ, p))
      (hQ.lift_comp Ψ hfac)
  have hΦ0 : ∀ y, Φ y ≠ 0 := by
    rintro ⟨τ, y⟩
    obtain ⟨p, rfl⟩ := isQuotientMap_stripToAnnulus.surjective y
    rw [hΦ]
    exact hg0 (u τ) (hu τ) _ ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, rfl⟩
  have hu0 : u 0 = a := by simp [hu_def]
  have hu1 : u 1 = b := by simp [hu_def]
  -- the logarithm at the start, on the annulus
  let αa := (hband a ha).annulus j
  have hl₀ : Continuous fun y => l (αa y) :=
    hl.comp_continuous αa.continuous fun y => by
      rw [← (hband a ha).range_annulus j]
      exact mem_range_self y
  have h0 : ∀ y, Complex.exp (l (αa y)) = Φ (0, y) := by
    intro y
    obtain ⟨p, rfl⟩ := isQuotientMap_stripToAnnulus.surjective y
    rw [hΦ, hu0, (hband a ha).annulus_stripToAnnulus j p]
    exact hexp _ ⟨(p.1, p.2), ⟨mem_univ _, p.2.2⟩, rfl⟩
  obtain ⟨l₁, hl₁, hexp₁⟩ := CircleLog.exists_log_of_homotopy Φ Φ.continuous hΦ0 _ hl₀ h0
  -- back to the band at the end
  let αb := (hband b hb).annulus j
  have hinj : Function.Injective αb := (hband b hb).annulus_injective j
  have hemb : Topology.IsClosedEmbedding αb := αb.continuous.isClosedEmbedding hinj
  let e := hemb.isEmbedding.toHomeomorph
  have : Nonempty (Circle × Icc (-1 : ℝ) 1) := ⟨(1, ⟨0, by norm_num⟩)⟩
  have hinv : ∀ y, Function.invFun αb (αb y) = y := Function.leftInverse_invFun hinj
  refine ⟨fun x => l₁ (Function.invFun αb x), ?_, ?_⟩
  · rw [← (hband b hb).range_annulus j, continuousOn_iff_continuous_domRestrict]
    have h1 : (range αb).domRestrict (fun x => l₁ (Function.invFun αb x)) = l₁ ∘ e.symm := by
      funext x
      obtain ⟨y, rfl⟩ : ∃ y, e y = x := e.surjective x
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact congrArg l₁ (hinv y)
    rw [h1]
    exact hl₁.comp e.symm.continuous
  · intro x hx
    rw [← (hband b hb).range_annulus j] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨p, rfl⟩ := isQuotientMap_stripToAnnulus.surjective y
    show Complex.exp (l₁ (Function.invFun αb (αb (stripToAnnulus p)))) = _
    rw [hinv, hexp₁, hΦ, hu1, (hband b hb).annulus_stripToAnnulus j p]

/-- The connected component, in the set swept out by a band family of a Hausdorff manifold, of a
point of the `i`-th band is the `i`-th band. -/
theorem connectedComponentIn_bandSet [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {i : Fin n} {x : M} (hx : x ∈ band b i) :
    connectedComponentIn (bandSet b) x = band b i := by
  have hsub : band b i ⊆ bandSet b := by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion (band b) i
  refine Subset.antisymm ?_ ?_
  · refine FinitePieces.subset_of_inter_nonempty (fun k => (hb.isCompact_band k).isClosed)
      hb.pairwise_disjoint_band isPreconnected_connectedComponentIn ?_
      ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
    rw [← bandSet_eq_iUnion]
    exact connectedComponentIn_subset _ _
  · exact (hb.isConnected_band i).isPreconnected.subset_connectedComponentIn hx hsub

/-- A subset `S` of the plane is *nested* if one of its connected components winds around a
point `p` of another one: the function `z ↦ z - p` has no continuous logarithm on it.  Two
concentric annuli are nested, two annuli side by side are not. -/
def IsNested (S : Set ℂ) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, q ∉ connectedComponentIn S p ∧
    ¬HasLogOn (connectedComponentIn S q) fun z => z - p

/-- The set swept out by a band family of the plane is nested exactly when one band winds around
a point of another band. -/
theorem isNested_bandSet_iff {n : ℕ} {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b) :
    IsNested (bandSet b) ↔
      ∃ i j, i ≠ j ∧ ∃ p ∈ band b i, ¬HasLogOn (band b j) fun z => z - p := by
  have hsub : ∀ i, band b i ⊆ bandSet b := fun i => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion (band b) i
  constructor
  · rintro ⟨p, hp, q, hq, hqp, hlog⟩
    rw [bandSet_eq_iUnion] at hp hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rw [connectedComponentIn_bandSet hb hi] at hqp
    rw [connectedComponentIn_bandSet hb hj] at hlog
    refine ⟨i, j, ?_, p, hi, hlog⟩
    rintro rfl
    exact hqp hj
  · rintro ⟨i, j, hij, p, hp, hlog⟩
    obtain ⟨q, hq⟩ := (hb.isConnected_band j).nonempty
    refine ⟨p, hsub i hp, q, hsub j hq, ?_, ?_⟩
    · rw [connectedComponentIn_bandSet hb hp]
      exact Set.disjoint_right.1 (hb.pairwise_disjoint_band hij) hq
    · rw [connectedComponentIn_bandSet hb hq]
      exact hlog

/-- Along an isotopy of bands of the plane, nestedness at one time gives nestedness at any other
time: bands cannot pass through one another. -/
theorem isNested_bandSet_of_isotopy {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → ℂ}
    (hF : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, ℂ) (F u))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : IsNested (bandSet (F a))) : IsNested (bandSet (F b)) := by
  rw [isNested_bandSet_iff (hband a ha)] at h
  rw [isNested_bandSet_iff (hband b hb)]
  obtain ⟨i, j, hij, p, ⟨⟨s, t⟩, hst, rfl⟩, hlog⟩ := h
  refine ⟨i, j, hij, F b i (s, t), ⟨(s, t), hst, rfl⟩, fun hlogb => hlog ?_⟩
  refine hasLogOn_band_of_isotopy (I := 𝓘(ℝ, ℂ)) hF hband j (g := fun u z => z - F u i (s, t))
    ?_ ?_ hb ha hlogb
  · exact continuous_snd.sub ((hF i).comp (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, s, t)))
  · intro u hu x hx h0
    have h1 : x = F u i (s, t) := sub_eq_zero.1 h0
    exact Set.disjoint_left.1 ((hband u hu).pairwise_disjoint_band hij) ⟨(s, t), hst, h1.symm⟩ hx

/-- A complex function has a continuous logarithm on every connected component of the set swept
out by a band family of a Hausdorff manifold exactly when it has one on every band. -/
theorem forall_hasLogOn_connectedComponentIn_bandSet_iff [T2Space M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (f : M → ℂ) :
    (∀ x ∈ bandSet b, HasLogOn (connectedComponentIn (bandSet b) x) f) ↔
      ∀ j, HasLogOn (band b j) f := by
  constructor
  · intro h j
    obtain ⟨x, hx⟩ := (hb.isConnected_band j).nonempty
    have hx' : x ∈ bandSet b := by
      rw [bandSet_eq_iUnion]
      exact mem_iUnion.2 ⟨j, hx⟩
    have := h x hx'
    rwa [connectedComponentIn_bandSet hb hx] at this
  · intro h x hx
    rw [bandSet_eq_iUnion] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_bandSet hb hj]
    exact h j

namespace FramedLink

/-- Let `f` be a continuous complex function without zeros on a Hausdorff manifold.  For framed
links joined by an isotopy of bands, `f` has a continuous logarithm on every component of the one
exactly when it has one on every component of the other. -/
theorem BandIsotopic.forall_hasLogOn_iff [T2Space M] {L L' : FramedLink I M}
    (h : L.BandIsotopic L') {f : M → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    (∀ x ∈ (L : Set M), HasLogOn (connectedComponentIn (L : Set M) x) f) ↔
      ∀ x ∈ (L' : Set M), HasLogOn (connectedComponentIn (L' : Set M) x) f := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  have hF' : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := fun i => (hF i).continuous
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [h0, h1, forall_hasLogOn_connectedComponentIn_bandSet_iff (hband 0 m0),
    forall_hasLogOn_connectedComponentIn_bandSet_iff (hband 1 m1)]
  exact ⟨fun H j => hasLogOn_band_of_isotopy hF' hband j (g := fun _ => f)
      (hf.comp continuous_snd) (fun _ _ x _ => hf0 x) m0 m1 (H j),
    fun H j => hasLogOn_band_of_isotopy hF' hband j (g := fun _ => f)
      (hf.comp continuous_snd) (fun _ _ x _ => hf0 x) m1 m0 (H j)⟩

/-- **An isotopy invariant.**  Let `f` be a continuous complex function without zeros on a
Hausdorff manifold.  Whether `f` has a continuous logarithm on every component of a framed link,
that is, whether no component winds around the zeros removed, depends only on the isotopy class
of the link. -/
theorem IsotopicB.forall_hasLogOn_iff [T2Space M] {L L' : FramedLink I M} (h : L.IsotopicB L')
    {f : M → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    (∀ x ∈ (L : Set M), HasLogOn (connectedComponentIn (L : Set M) x) f) ↔
      ∀ x ∈ (L' : Set M), HasLogOn (connectedComponentIn (L' : Set M) x) f := by
  induction h with
  | rel _ _ h => exact h.forall_hasLogOn_iff hf hf0
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Framed links of the plane joined by an isotopy of bands are nested or not together. -/
theorem BandIsotopic.isNested_iff {L L' : FramedLink 𝓘(ℝ, ℂ) ℂ} (h : L.BandIsotopic L') :
    IsNested (L : Set ℂ) ↔ IsNested (L' : Set ℂ) := by
  obtain ⟨n, F, hF, hband, h0, h1⟩ := h
  rw [h0, h1]
  have hF' : ∀ i, Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2 := fun i => (hF i).continuous
  exact ⟨isNested_bandSet_of_isotopy hF' hband ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
    isNested_bandSet_of_isotopy hF' hband ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩

/-- **Nestedness is an isotopy invariant.**  Isotopic framed links of the plane are nested or not
together. -/
theorem IsotopicB.isNested_iff {L L' : FramedLink 𝓘(ℝ, ℂ) ℂ} (h : L.IsotopicB L') :
    IsNested (L : Set ℂ) ↔ IsNested (L' : Set ℂ) := by
  induction h with
  | rel _ _ h => exact h.isNested_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FramedLink

end Skein
