/-
The disc transport of a trivial component.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.TrivialKnot

/-!
# The disc transport of a trivial component

The centre line of the standard flat annulus in a coordinate ball `φ` of an oriented
three-manifold `M` bounds the flat disc of radius `3/2`.  The complement of the centre line
carries a path transport with values `±1` which counts, modulo two, how often a path crosses
that disc: the *disc transport*.

## Main definitions

* `Skein.flatAnnulusCore`, `Skein.flatAnnulusDisc`: the centre line of the standard flat annulus
  and the flat disc that it bounds.
* `Skein.openStandardBall`, `Skein.discShell`: the open standard ball, and the open standard ball
  without the part of the plane `z = 0` outside the open disc.
* `Skein.IsOrientedBall.discTransport`: the disc transport.
-/

open Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace Skein

universe u

/-- The centre line of the standard flat annulus: the circle of radius `3/2` about the origin in
the plane `z = 0`. -/
def flatAnnulusCore : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ p 0 * p 0 + p 1 * p 1 = 9 / 4}

/-- The closed flat disc bounded by the centre line of the standard flat annulus: the points of
the plane `z = 0` at distance at most `3/2` from the origin. -/
def flatAnnulusDisc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ p 0 * p 0 + p 1 * p 1 ≤ 9 / 4}

/-- The open standard ball: the open cube of the points all of whose coordinates lie in
`(-3, 3)`. -/
def openStandardBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ k, |p k| < 3}

/-- The open standard ball without the points of the plane `z = 0` at distance at least `3/2`
from the origin.  A path in this set passes from one side of the plane `z = 0` to the other only
through the open flat disc bounded by the centre line of the standard flat annulus. -/
def discShell : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (∀ k, |p k| < 3) ∧ (p 2 = 0 → p 0 * p 0 + p 1 * p 1 < 9 / 4)}

/-- The centre line of the standard flat annulus lies in the disc that it bounds. -/
theorem flatAnnulusCore_subset_flatAnnulusDisc : flatAnnulusCore ⊆ flatAnnulusDisc :=
  fun _ hp => ⟨hp.1, hp.2.le⟩

/-- The open standard ball lies in the standard ball. -/
theorem openStandardBall_subset_standardBall : openStandardBall ⊆ standardBall :=
  fun _ hp k => (hp k).le

/-- The flat disc lies in the open standard ball. -/
theorem flatAnnulusDisc_subset_openStandardBall : flatAnnulusDisc ⊆ openStandardBall := by
  rintro p ⟨hz, hr⟩ k
  rw [abs_lt]
  fin_cases k
  · change -3 < p 0 ∧ p 0 < 3
    constructor <;> nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · change -3 < p 1 ∧ p 1 < 3
    constructor <;> nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · change -3 < p 2 ∧ p 2 < 3
    rw [hz]
    constructor <;> norm_num

/-- The points of the flat disc off its boundary circle lie in the shell. -/
theorem flatAnnulusDisc_diff_flatAnnulusCore_subset :
    flatAnnulusDisc \ flatAnnulusCore ⊆ discShell :=
  fun _ hp => ⟨flatAnnulusDisc_subset_openStandardBall hp.1, fun _ =>
    lt_of_le_of_ne hp.1.2 fun h => hp.2 ⟨hp.1.1, h⟩⟩

/-- The open standard ball is open. -/
theorem isOpen_openStandardBall : IsOpen openStandardBall := by
  have h : openStandardBall = ⋂ k : Fin 3, {p : EuclideanSpace ℝ (Fin 3) | |p k| < 3} := by
    ext p
    simp [openStandardBall]
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-- The shell is open. -/
theorem isOpen_discShell : IsOpen discShell := by
  have h : discShell = openStandardBall ∩
      ({p : EuclideanSpace ℝ (Fin 3) | p 2 ≠ 0} ∪ {p | p 0 * p 0 + p 1 * p 1 < 9 / 4}) := by
    ext p
    simp only [discShell, openStandardBall, mem_inter_iff, mem_union, mem_ofPred_eq]
    tauto
  rw [h]
  exact isOpen_openStandardBall.inter
    ((isOpen_ne_fun (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
      continuous_const).union (isOpen_lt (by fun_prop) continuous_const))

/-- The flat disc is compact. -/
theorem isCompact_flatAnnulusDisc : IsCompact flatAnnulusDisc := by
  refine isCompact_standardBall.of_isClosed_subset ?_
    (flatAnnulusDisc_subset_openStandardBall.trans openStandardBall_subset_standardBall)
  exact (isClosed_eq (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
    continuous_const).inter
      (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0 * p 0 + p 1 * p 1)
        (by fun_prop) continuous_const)

/-- The open standard ball is convex. -/
theorem convex_openStandardBall : Convex ℝ openStandardBall := by
  intro p hp q hq a c ha hc hac k
  have h1 := hp k
  have h2 := hq k
  rw [abs_lt] at h1 h2 ⊢
  have e : (a • p + c • q) k = a * p k + c * q k := by simp
  rw [e]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hc1 : c = 1 := by linarith
    subst hc1
    constructor <;> linarith
  · constructor <;> nlinarith

/-- The standard flat annulus lies in the part of the plane `z = 0` in the open standard
ball. -/
theorem standardAnnulus_subset_openStandardBall :
    standardAnnulus ⊆ {p | p ∈ openStandardBall ∧ p 2 = 0} := by
  rintro p ⟨hz, -, hr⟩
  refine ⟨fun k => ?_, hz⟩
  rw [abs_lt]
  fin_cases k
  · change -3 < p 0 ∧ p 0 < 3
    constructor <;> nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · change -3 < p 1 ∧ p 1 < 3
    constructor <;> nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · change -3 < p 2 ∧ p 2 < 3
    rw [hz]
    constructor <;> norm_num

/-- A path transport is trivial on every loop that is the image of a loop of the open standard
ball under a continuous map: the open standard ball is convex, hence simply connected. -/
theorem _root_.PathTransport.toFun_eq_one_of_openStandardBall {Y : Type*} [TopologicalSpace Y]
    {G : Type*} [Group G] (ρ : PathTransport Y G) (f : C(↥openStandardBall, Y))
    {k : ↥openStandardBall} (ν : Path k k) {x : Y} (μ : Path x x) (h : ∀ t, μ t = f (ν t)) :
    ρ.toFun μ = 1 := by
  have : ContractibleSpace ↥openStandardBall :=
    convex_openStandardBall.contractibleSpace ⟨0, fun k => by simp⟩
  have h1 : ρ.toFun μ = ρ.toFun (ν.map f.continuous) := ρ.toFun_congr _ _ h
  have h2 : ρ.toFun (ν.map f.continuous) = ρ.toFun ((Path.refl k).map f.continuous) :=
    ρ.map_homotopic ((SimplyConnectedSpace.paths_homotopic ν (Path.refl k)).map f)
  have h3 : ρ.toFun ((Path.refl k).map f.continuous) = ρ.toFun (Path.refl (f k)) :=
    ρ.toFun_congr _ _ fun _ => rfl
  rw [h1, h2, h3, ρ.map_refl]

open Classical in
/-- The side of the plane `z = 0` on which a point of the coordinate ball `φ` lies, as a sign:
`-1` at the images of the points of the open standard ball with `z < 0`, and `1` at all other
points of `M`. -/
def lowerSign {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (x : M) : ℤˣ :=
  if x ∈ φ '' {p | p ∈ openStandardBall ∧ p 2 < 0} then -1 else 1

open Classical in
/-- The sign of the image of a point of the open standard ball: `-1` if the point lies below the
plane `z = 0`, and `1` otherwise. -/
theorem lowerSign_apply {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : InjOn φ standardBall) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ openStandardBall) : lowerSign φ (φ p) = if p 2 < 0 then -1 else 1 := by
  unfold lowerSign
  by_cases h : p 2 < 0
  · rw [if_pos h, if_pos ⟨p, ⟨hp, h⟩, rfl⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨q, ⟨hq, hq2⟩, hqp⟩
    have e : q = p := hφ (openStandardBall_subset_standardBall hq)
      (openStandardBall_subset_standardBall hp) hqp
    exact h (e ▸ hq2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- An oriented coordinate ball is an open map. -/
theorem IsOrientedBall.isOpenMap (hφ : IsOrientedBall o φ) : IsOpenMap φ :=
  (isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1).isOpenMap

/-- **The disc transport exists.**  Let `φ` be an oriented coordinate ball of the Hausdorff
manifold `M`.  The complement of the image of the centre line of the standard flat annulus
carries a path transport with values `±1` which is trivial on the paths that miss the image of
the flat disc, and whose value on a path inside the image of the shell is the product of the
signs of its two end points: it is `-1` exactly if the end points lie on different sides of the
plane `z = 0`. -/
theorem IsOrientedBall.exists_discTransport [T2Space M] (hφ : IsOrientedBall o φ) :
    ∃ τ : PathTransport ↥(φ '' flatAnnulusCore)ᶜ ℤˣ,
      (∀ {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b),
        (∀ t, (γ t : M) ∉ φ '' flatAnnulusDisc) → τ.toFun γ = 1) ∧
      ∀ {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b),
        (∀ t, (γ t : M) ∈ φ '' discShell) → τ.toFun γ = lowerSign φ a * lowerSign φ b := by
  classical
  have hopen := hφ.isOpenMap
  have hinj := hφ.2.2
  have hcont : Continuous φ := hφ.1.continuous
  have hD : IsClosed (φ '' flatAnnulusDisc) := (isCompact_flatAnnulusDisc.image hcont).isClosed
  let U : Set ↥(φ '' flatAnnulusCore)ᶜ := {x | (x : M) ∉ φ '' flatAnnulusDisc}
  let V : Set ↥(φ '' flatAnnulusCore)ᶜ := {x | (x : M) ∈ φ '' discShell}
  have hU : IsOpen U := hD.isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := (hopen _ isOpen_discShell).preimage continuous_subtype_val
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : M) ∈ φ '' flatAnnulusDisc
    · obtain ⟨p, hp, hpx⟩ := hx
      exact Or.inr ⟨p, flatAnnulusDisc_diff_flatAnnulusCore_subset
        ⟨hp, fun hc => x.2 ⟨p, hc, hpx⟩⟩, hpx⟩
    · exact Or.inl hx
  let σ : PathTransport ↥U ℤˣ := ⟨fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl⟩
  let σ' : PathTransport ↥V ℤˣ :=
    ⟨fun {x y} _ => lowerSign φ x * lowerSign φ y, fun {x y z} _ _ => by
      rw [mul_assoc, ← mul_assoc (lowerSign φ y), Int.units_mul_self, one_mul], fun _ => rfl⟩
  -- the two open halves of the shell off the plane
  set Lo : Set M := φ '' {p | p ∈ openStandardBall ∧ p 2 < 0} with hLo
  set Up : Set M := φ '' {p | p ∈ openStandardBall ∧ 0 < p 2} with hUp
  have hLoo : IsOpen Lo := hopen _ (isOpen_openStandardBall.inter
    (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop) continuous_const))
  have hUpo : IsOpen Up := hopen _ (isOpen_openStandardBall.inter
    (isOpen_lt (g := fun p : EuclideanSpace ℝ (Fin 3) => p 2) continuous_const (by fun_prop)))
  have hdisj : Disjoint Up Lo := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩ ⟨q, ⟨hq, hq2⟩, hqp⟩
    have e : q = p := hinj (openStandardBall_subset_standardBall hq)
      (openStandardBall_subset_standardBall hp) hqp
    rw [e] at hq2
    exact lt_asymm hp2 hq2
  have hσ : ∀ {a b : ↥(φ '' flatAnnulusCore)ᶜ} (p : Path a b) (hp : ∀ t, p t ∈ U)
      (hp' : ∀ t, p t ∈ V), σ.toFun (p.subtypeMk hp) = σ'.toFun (p.subtypeMk hp') := by
    intro a b p hp hp'
    change (1 : ℤˣ) = lowerSign φ a * lowerSign φ b
    have hsub : range (fun t => (p t : M)) ⊆ Up ∪ Lo := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨q, hq, hqt⟩ := hp' t
      have hq2 : q 2 ≠ 0 := fun h0 => hp t ⟨q, ⟨h0, (hq.2 h0).le⟩, hqt⟩
      rcases lt_or_gt_of_ne hq2 with h | h
      · exact Or.inr ⟨q, ⟨hq.1, h⟩, hqt⟩
      · exact Or.inl ⟨q, ⟨hq.1, h⟩, hqt⟩
    have hpre : IsPreconnected (range fun t => (p t : M)) :=
      isPreconnected_range (continuous_subtype_val.comp p.continuous)
    have ha : (a : M) ∈ range fun t => (p t : M) := ⟨0, congrArg Subtype.val p.source⟩
    have hb : (b : M) ∈ range fun t => (p t : M) := ⟨1, congrArg Subtype.val p.target⟩
    rcases hpre.subset_or_subset hUpo hLoo hdisj hsub with h | h
    · have ha' : (a : M) ∉ Lo := Set.disjoint_left.1 hdisj (h ha)
      have hb' : (b : M) ∉ Lo := Set.disjoint_left.1 hdisj (h hb)
      unfold lowerSign
      rw [if_neg ha', if_neg hb', one_mul]
    · unfold lowerSign
      rw [if_pos (h ha), if_pos (h hb)]
      rfl
  obtain ⟨τ, ⟨h1, h2⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV σ σ' hσ
  refine ⟨τ, fun {a b} γ hγ => ?_, fun {a b} γ hγ => ?_⟩
  · have e : τ.toFun ((γ.subtypeMk (s := U) hγ).map continuous_subtype_val) = 1 :=
      congrArg (fun ρ : PathTransport ↥U ℤˣ => ρ.toFun (γ.subtypeMk (s := U) hγ)) h1
    rw [← e]
    exact τ.toFun_congr _ _ fun _ => rfl
  · have e : τ.toFun ((γ.subtypeMk (s := V) hγ).map continuous_subtype_val) =
        lowerSign φ a * lowerSign φ b :=
      congrArg (fun ρ : PathTransport ↥V ℤˣ => ρ.toFun (γ.subtypeMk (s := V) hγ)) h2
    rw [← e]
    exact τ.toFun_congr _ _ fun _ => rfl

/-- The **disc transport** of an oriented coordinate ball `φ` of a Hausdorff manifold: the path
transport with values `±1` on the complement of the image of the centre line of the standard
flat annulus which is trivial on the paths that miss the image of the flat disc, and whose value
on a path inside the image of the shell is `-1` exactly if the end points of the path lie on
different sides of the plane `z = 0`. -/
def IsOrientedBall.discTransport [T2Space M] (hφ : IsOrientedBall o φ) :
    PathTransport ↥(φ '' flatAnnulusCore)ᶜ ℤˣ :=
  hφ.exists_discTransport.choose

/-- The disc transport is trivial on the paths that miss the image of the flat disc. -/
theorem IsOrientedBall.discTransport_toFun_of_forall_notMem [T2Space M]
    (hφ : IsOrientedBall o φ) {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b)
    (hγ : ∀ t, (γ t : M) ∉ φ '' flatAnnulusDisc) : hφ.discTransport.toFun γ = 1 :=
  hφ.exists_discTransport.choose_spec.1 γ hγ

/-- The value of the disc transport on a path inside the image of the shell is the product of
the signs of its end points. -/
theorem IsOrientedBall.discTransport_toFun_of_forall_mem [T2Space M]
    (hφ : IsOrientedBall o φ) {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b)
    (hγ : ∀ t, (γ t : M) ∈ φ '' discShell) :
    hφ.discTransport.toFun γ = lowerSign φ a * lowerSign φ b :=
  hφ.exists_discTransport.choose_spec.2 γ hγ

/-- The disc transport is trivial on the paths inside the image of the part of the plane `z = 0`
in the open standard ball: such a path does not cross the centre line, so it stays either
inside the flat disc or outside it. -/
theorem IsOrientedBall.discTransport_toFun_of_forall_mem_plane [T2Space M]
    (hφ : IsOrientedBall o φ) {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b)
    (hγ : ∀ t, (γ t : M) ∈ φ '' {p | p ∈ openStandardBall ∧ p 2 = 0}) :
    hφ.discTransport.toFun γ = 1 := by
  have hopen := hφ.isOpenMap
  have hinj := hφ.2.2
  set In : Set M := φ '' {p | p ∈ openStandardBall ∧ p 0 * p 0 + p 1 * p 1 < 9 / 4} with hIn
  set Out : Set M := φ '' {p | p ∈ openStandardBall ∧ 9 / 4 < p 0 * p 0 + p 1 * p 1} with hOut
  have hIno : IsOpen In := hopen _ (isOpen_openStandardBall.inter
    (isOpen_lt (f := fun p : EuclideanSpace ℝ (Fin 3) => p 0 * p 0 + p 1 * p 1) (by fun_prop)
      continuous_const))
  have hOuto : IsOpen Out := hopen _ (isOpen_openStandardBall.inter
    (isOpen_lt (g := fun p : EuclideanSpace ℝ (Fin 3) => p 0 * p 0 + p 1 * p 1)
      continuous_const (by fun_prop)))
  have hdisj : Disjoint Out In := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hpr⟩, rfl⟩ ⟨q, ⟨hq, hqr⟩, hqp⟩
    have e : q = p := hinj (openStandardBall_subset_standardBall hq)
      (openStandardBall_subset_standardBall hp) hqp
    rw [e] at hqr
    exact lt_asymm hpr hqr
  have hsub : range (fun t => (γ t : M)) ⊆ Out ∪ In := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, ⟨hp, hp2⟩, hpt⟩ := hγ t
    have hne : p 0 * p 0 + p 1 * p 1 ≠ 9 / 4 := fun h => (γ t).2 ⟨p, ⟨hp2, h⟩, hpt⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨p, ⟨hp, h⟩, hpt⟩
    · exact Or.inl ⟨p, ⟨hp, h⟩, hpt⟩
  have hpre : IsPreconnected (range fun t => (γ t : M)) :=
    isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  rcases hpre.subset_or_subset hOuto hIno hdisj hsub with h | h
  · refine hφ.discTransport_toFun_of_forall_notMem γ fun t ht => ?_
    obtain ⟨p, ⟨hp, hpr⟩, hpt⟩ := h ⟨t, rfl⟩
    obtain ⟨q, hq, hqt⟩ := ht
    have e : q = p := hinj
      (openStandardBall_subset_standardBall (flatAnnulusDisc_subset_openStandardBall hq))
      (openStandardBall_subset_standardBall hp) (hqt.trans hpt.symm)
    rw [e] at hq
    exact absurd hq.2 (not_le.2 hpr)
  · have key : ∀ t, ∃ p, p ∈ discShell ∧ p 2 = 0 ∧ φ p = (γ t : M) := by
      intro t
      obtain ⟨p, ⟨hp, hp2⟩, hpt⟩ := hγ t
      obtain ⟨q, ⟨hq, hqr⟩, hqt⟩ := h ⟨t, rfl⟩
      have e : q = p := hinj (openStandardBall_subset_standardBall hq)
        (openStandardBall_subset_standardBall hp) (hqt.trans hpt.symm)
      rw [e] at hqr
      exact ⟨p, ⟨hp, fun _ => hqr⟩, hp2, hpt⟩
    have hs : ∀ t, lowerSign φ (γ t : M) = 1 := by
      intro t
      obtain ⟨p, hp, hp2, hpt⟩ := key t
      rw [← hpt, lowerSign_apply hinj hp.1, if_neg (by rw [hp2]; exact lt_irrefl 0)]
    have ha := hs 0
    have hb := hs 1
    rw [γ.source] at ha
    rw [γ.target] at hb
    rw [hφ.discTransport_toFun_of_forall_mem γ fun t => (by
      obtain ⟨p, hp, -, hpt⟩ := key t
      exact ⟨p, hp, hpt⟩), ha, hb, one_mul]

/-- The disc transport is trivial on the paths inside the image of the standard flat annulus: on
the curves parallel to its centre line, on either side of it. -/
theorem IsOrientedBall.discTransport_toFun_of_forall_mem_standardAnnulus [T2Space M]
    (hφ : IsOrientedBall o φ) {a b : ↥(φ '' flatAnnulusCore)ᶜ} (γ : Path a b)
    (hγ : ∀ t, (γ t : M) ∈ φ '' standardAnnulus) : hφ.discTransport.toFun γ = 1 :=
  hφ.discTransport_toFun_of_forall_mem_plane γ fun t =>
    image_mono standardAnnulus_subset_openStandardBall (hγ t)

/-- A loop of a space over `M` whose points all lie over the image of the open standard ball
under an oriented coordinate ball is the image of a loop of the open standard ball. -/
theorem IsOrientedBall.exists_path_lift (hφ : IsOrientedBall o φ) {Y : Type*}
    [TopologicalSpace Y] {g : Y → M} (hg : Continuous g) {x : Y} (μ : Path x x)
    (hμ : ∀ t, g (μ t) ∈ φ '' openStandardBall) :
    ∃ (k : ↥openStandardBall) (ν : Path k k), ∀ t, φ (ν t) = g (μ t) := by
  have hemb : IsEmbedding fun p : ↥openStandardBall => φ p :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hφ.1.continuous.comp continuous_subtype_val)
      (fun p q h => Subtype.ext (hφ.2.2 (openStandardBall_subset_standardBall p.2)
        (openStandardBall_subset_standardBall q.2) h))
      (hφ.isOpenMap.comp isOpen_openStandardBall.isOpenEmbedding_subtypeVal.isOpenMap)).isEmbedding
  have hr : ∀ t, g (μ t) ∈ range fun p : ↥openStandardBall => φ p := fun t => by
    obtain ⟨p, hp, h⟩ := hμ t
    exact ⟨⟨p, hp⟩, h⟩
  have he : ∀ t, φ (hemb.toHomeomorph.symm ⟨g (μ t), hr t⟩) = g (μ t) := fun t =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨g (μ t), hr t⟩)
  have h01 : hemb.toHomeomorph.symm ⟨g (μ 1), hr 1⟩ =
      hemb.toHomeomorph.symm ⟨g (μ 0), hr 0⟩ :=
    congrArg hemb.toHomeomorph.symm
      (Subtype.ext (congrArg g (μ.target.trans μ.source.symm)))
  exact ⟨hemb.toHomeomorph.symm ⟨g (μ 0), hr 0⟩,
    { toFun := fun t => hemb.toHomeomorph.symm ⟨g (μ t), hr t⟩
      continuous_toFun := hemb.toHomeomorph.symm.continuous.comp
        ((hg.comp μ.continuous).subtype_mk hr)
      source' := rfl
      target' := h01 }, he⟩

/-- A path transport on a subset of `M` that contains the image of the open standard ball under
an oriented coordinate ball is trivial on the loops inside that image. -/
theorem IsOrientedBall.toFun_eq_one_of_forall_mem_image (hφ : IsOrientedBall o φ) {S : Set M}
    (hS : φ '' openStandardBall ⊆ S) {G : Type*} [Group G] (ρ : PathTransport ↥S G) {x : ↥S}
    (μ : Path x x) (hμ : ∀ t, (μ t : M) ∈ φ '' openStandardBall) : ρ.toFun μ = 1 := by
  obtain ⟨k, ν, hν⟩ := hφ.exists_path_lift continuous_subtype_val μ hμ
  exact ρ.toFun_eq_one_of_openStandardBall
    ⟨fun p => ⟨φ p, hS ⟨p, p.2, rfl⟩⟩,
      (hφ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩ ν μ
    fun t => Subtype.ext (hν t).symm

/-- A path transport on `M` is trivial on the loops inside the image of the open standard ball
under an oriented coordinate ball. -/
theorem IsOrientedBall.toFun_eq_one_of_forall_mem_image' (hφ : IsOrientedBall o φ)
    {G : Type*} [Group G] (ρ : PathTransport M G) {x : M} (μ : Path x x)
    (hμ : ∀ t, μ t ∈ φ '' openStandardBall) : ρ.toFun μ = 1 := by
  obtain ⟨k, ν, hν⟩ := hφ.exists_path_lift continuous_id μ hμ
  exact ρ.toFun_eq_one_of_openStandardBall
    ⟨fun p => φ p, hφ.1.continuous.comp continuous_subtype_val⟩ ν μ fun t => (hν t).symm

/-- **The disc transport is `-1` on a meridian of the centre line.**  In every subset `T` of the
complement of the image of the centre line that contains the image of the rest of the open
standard ball there is a loop inside the image of the open standard ball on which the disc
transport takes the value `-1`: a triangle in the plane `y = 0` around the point `(3/2, 0, 0)`
of the centre line. -/
theorem IsOrientedBall.exists_loop_discTransport_eq_neg_one [T2Space M]
    (hφ : IsOrientedBall o φ) {T : Set M} (hT : T ⊆ (φ '' flatAnnulusCore)ᶜ)
    (hT' : φ '' (openStandardBall \ flatAnnulusCore) ⊆ T) :
    ∃ (x : ↥T) (μ : Path x x), (∀ t, (μ t : M) ∈ φ '' openStandardBall) ∧
      hφ.discTransport.toFun (μ.map (continuous_inclusion hT)) = -1 := by
  have hinj := hφ.2.2
  -- the corners of the triangle
  set P : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1] with hP
  set Q : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, -1] with hQ
  set R : EuclideanSpace ℝ (Fin 3) := !₂[5 / 2, 0, 0] with hR
  have J₁ : JoinedIn discShell P Q := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_subset_iff]
    intro a b ha hb hab
    have e0 : (a • P + b • Q) 0 = a + b := by simp [hP, hQ]
    have e1 : (a • P + b • Q) 1 = 0 := by simp [hP, hQ]
    have e2 : (a • P + b • Q) 2 = a - b := by simp [hP, hQ]; ring
    refine ⟨fun k => ?_, fun _ => ?_⟩
    · rw [abs_lt]
      fin_cases k
      · change -3 < (a • P + b • Q) 0 ∧ (a • P + b • Q) 0 < 3
        rw [e0]
        constructor <;> linarith
      · change -3 < (a • P + b • Q) 1 ∧ (a • P + b • Q) 1 < 3
        rw [e1]
        constructor <;> norm_num
      · change -3 < (a • P + b • Q) 2 ∧ (a • P + b • Q) 2 < 3
        rw [e2]
        constructor <;> linarith
    · rw [e0, e1, hab]
      norm_num
  have J₂ : JoinedIn (openStandardBall \ flatAnnulusDisc) Q R := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_subset_iff]
    intro a b ha hb hab
    have e0 : (a • Q + b • R) 0 = a + b * (5 / 2) := by simp [hQ, hR]
    have e1 : (a • Q + b • R) 1 = 0 := by simp [hQ, hR]
    have e2 : (a • Q + b • R) 2 = -a := by simp [hQ, hR]
    refine ⟨fun k => ?_, fun h => ?_⟩
    · rw [abs_lt]
      fin_cases k
      · change -3 < (a • Q + b • R) 0 ∧ (a • Q + b • R) 0 < 3
        rw [e0]
        constructor <;> linarith
      · change -3 < (a • Q + b • R) 1 ∧ (a • Q + b • R) 1 < 3
        rw [e1]
        constructor <;> norm_num
      · change -3 < (a • Q + b • R) 2 ∧ (a • Q + b • R) 2 < 3
        rw [e2]
        constructor <;> linarith
    · obtain ⟨hz, hr⟩ := h
      rw [e2] at hz
      rw [e0, e1] at hr
      have ha0 : a = 0 := by linarith
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1] at hr
      norm_num at hr
  have J₃ : JoinedIn (openStandardBall \ flatAnnulusDisc) R P := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_subset_iff]
    intro a b ha hb hab
    have e0 : (a • R + b • P) 0 = a * (5 / 2) + b := by simp [hP, hR]
    have e1 : (a • R + b • P) 1 = 0 := by simp [hP, hR]
    have e2 : (a • R + b • P) 2 = b := by simp [hP, hR]
    refine ⟨fun k => ?_, fun h => ?_⟩
    · rw [abs_lt]
      fin_cases k
      · change -3 < (a • R + b • P) 0 ∧ (a • R + b • P) 0 < 3
        rw [e0]
        constructor <;> linarith
      · change -3 < (a • R + b • P) 1 ∧ (a • R + b • P) 1 < 3
        rw [e1]
        constructor <;> norm_num
      · change -3 < (a • R + b • P) 2 ∧ (a • R + b • P) 2 < 3
        rw [e2]
        constructor <;> linarith
    · obtain ⟨hz, hr⟩ := h
      rw [e2] at hz
      rw [e0, e1] at hr
      have ha1 : a = 1 := by linarith
      rw [ha1, hz] at hr
      norm_num at hr
  have J₂₃ := J₂.trans J₃
  have h₁ : ∀ t, J₁.somePath t ∈ openStandardBall \ flatAnnulusCore := fun t =>
    ⟨(J₁.somePath_mem t).1, fun hc => absurd ((J₁.somePath_mem t).2 hc.1) (not_lt.2 hc.2.ge)⟩
  have h₂ : ∀ t, J₂₃.somePath t ∈ openStandardBall \ flatAnnulusCore := fun t =>
    ⟨(J₂₃.somePath_mem t).1, fun hc =>
      (J₂₃.somePath_mem t).2 (flatAnnulusCore_subset_flatAnnulusDisc hc)⟩
  have hg : Continuous fun p : ↥(openStandardBall \ flatAnnulusCore) =>
      (⟨φ p, hT' ⟨p, p.2, rfl⟩⟩ : ↥T) :=
    (hφ.1.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨_, ((J₁.somePath.subtypeMk h₁).trans (J₂₃.somePath.subtypeMk h₂)).map hg,
    fun t => ⟨_, (((J₁.somePath.subtypeMk h₁).trans (J₂₃.somePath.subtypeMk h₂)) t).2.1, rfl⟩,
    ?_⟩
  rw [Path.map_trans, Path.map_trans, PathTransport.map_trans,
    hφ.discTransport_toFun_of_forall_mem _ fun t => ⟨_, J₁.somePath_mem t, rfl⟩,
    hφ.discTransport_toFun_of_forall_notMem _ fun t ht => (by
      obtain ⟨q, hq, hqt⟩ := ht
      have e : q = J₂₃.somePath t := hinj
        (openStandardBall_subset_standardBall (flatAnnulusDisc_subset_openStandardBall hq))
        (openStandardBall_subset_standardBall (J₂₃.somePath_mem t).1) hqt
      exact (J₂₃.somePath_mem t).2 (e ▸ hq))]
  have hP2 : ¬ P 2 < 0 := by simp [hP]
  have hQ2 : Q 2 < 0 := by simp [hQ]
  change lowerSign φ (φ P) * lowerSign φ (φ Q) * 1 = -1
  have hPm : P ∈ openStandardBall := by
    have h := J₁.somePath_mem 0
    rw [J₁.somePath.source] at h
    exact h.1
  have hQm : Q ∈ openStandardBall := by
    have h := J₁.somePath_mem 1
    rw [J₁.somePath.target] at h
    exact h.1
  rw [lowerSign_apply hinj hPm, lowerSign_apply hinj hQm, if_neg hP2, if_pos hQ2]
  rfl

end Skein
