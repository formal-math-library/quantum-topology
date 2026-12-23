/-
From a sign of the framed links of trivial class to a sign of all framed links.
-/
import Canon.Lemmas.Algebra.SymmetricCocycle
import Canon.Lemmas.Skein.LinkingSign.Spectator
import Canon.Lemmas.Skein.LinkingSign.Spectator0

/-!
# From a sign of the framed links of trivial class to a sign of all framed links

Let `M` be an oriented Hausdorff sigma-compact three-manifold, `cl` a class of framed links with
values in a commutative group `V` of exponent two (invariant under isotopy, skein triples and
trivial framed knots, multiplicative for disjoint unions, every class the class of a framed
knot), and `Q` a sign of framed links which behaves on the framed links of class `1` like the
sign `(-1) ^ (number of components)` behaves on all framed links, and which is `1` on doubles
(`Skein.IsLinkingSign`).  The file extends `Q` to a sign `s` of all framed links with the same
four properties (`Skein.exists_sign_of_linkingSign`); these are the hypotheses of
`Skein.exists_skeinModule_equiv_charRing_of_sign`.

## The construction

* *Spectators.*  For a framed link `L` and a band family `c` whose cores miss `L`, the sign `Q`
  of the union of `L` with thin bands about the cores of `c` does not depend on the width: the
  spectator value of `L` beside `c` (`Skein.IsSpectatorValue`).  It is invariant under the
  isotopies, skein triples and trivial unions of an open set which misses the cores of `c`.
* *Reference pairs.*  A reference pair of class `a` consists of two disjoint framed knots of
  class `a` whose union has sign `1` (`Skein.IsReferencePair`), for instance the two quarter
  sub-bands of a framed knot of class `a` (`Skein.IsLinkingSign.isReferencePair_sides`).  For a
  framed link of class `a` which misses both cores the two spectator values agree
  (`Skein.IsLinkingSign.spectatorValue_eq`), since the union of the two quarter sub-links of the
  link is a double.  An isotopy between framed links which miss both cores is cut into isotopies
  which miss one of the cores (`Skein.FramedLink.reflTransGen_of_isotopicB_map_val`), so the
  spectator value is an isotopy invariant of the framed links of class `a`
  (`Skein.IsLinkingSign.isSpectatorValue_of_isotopicB`): the sign value `Skein.IsSignValue`.
  Its product on two disjoint framed links of class `a` is the sign `Q` of their union
  (`Skein.IsLinkingSign.isSignValue_mul`).
* *All classes.*  The sign values with respect to one reference pair for every class form a
  class sign `s₀` (`Skein.IsClassSign`).  Its defect `s₀ (L ∪ L') * s₀ L * s₀ L'` on disjoint
  framed links depends only on the classes of `L` and `L'` (`Skein.IsClassSign.exists_defect`);
  it is a symmetric two-cocycle on `V`, constant on the diagonal, hence a coboundary up to that
  constant (`CommGroup.exists_eq_mul_mul_of_symmetric_cocycle`), and correcting `s₀` by the
  cochain gives `s`.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/- As in `Canon.Skein.CharacterRing.Proofs`: the priority of these instances is lowered so that
`Disjoint (L : Set M) L'` elaborates as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

/-- A *linking sign* on the framed links of an oriented manifold: a class `cl` of framed links
with values in a commutative group of exponent two, invariant under isotopy, under the smoothing
of a crossing and under the addition of a trivial framed knot and multiplicative for disjoint
unions, together with a sign `Q` of framed links which, on the framed links of class `1`, is
invariant under isotopy, changes when a crossing is smoothed, does not change when a trivial
framed knot is added and is multiplicative for disjoint unions, and which is `1` on the doubles:
the framed links swept out by the two sub-bands of quarter width about the levels `-1/2` and
`1/2` of the bands of a band family. -/
structure IsLinkingSign (o : Manifold.Orientation I M) {V : Type*} [CommGroup V]
    (cl : FramedLink I M → V) (Q : FramedLink I M → ℤˣ) : Prop where
  /-- Every class is its own inverse. -/
  mul_self : ∀ v : V, v * v = 1
  /-- Isotopic framed links have the same class. -/
  cl_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = cl L'
  /-- The framed links of a skein triple have the same class. -/
  cl_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
    cl L0 = cl Lp ∧ cl Li = cl Lp
  /-- A trivial framed knot does not change the class. -/
  cl_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L' = cl L
  /-- The class is multiplicative for disjoint unions. -/
  cl_union : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
    (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → cl L'' = cl L * cl L'
  /-- On framed links of class `1` the sign is invariant under isotopy. -/
  Q_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = 1 → Q L = Q L'
  /-- On framed links of class `1` the sign changes when a crossing is smoothed. -/
  Q_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → cl Lp = 1 →
    Q L0 = -Q Lp ∧ Q Li = -Q Lp
  /-- On framed links of class `1` a trivial framed knot does not change the sign. -/
  Q_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L = 1 → Q L' = Q L
  /-- On framed links of class `1` the sign is multiplicative for disjoint unions. -/
  Q_union : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
    (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → cl L = 1 → cl L' = 1 → Q L'' = Q L * Q L'
  /-- The sign of a double is `1`. -/
  Q_double : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b → ∀ D : FramedLink I M,
    (D : Set M) = bandSet (fun i p => b i (widthAffine (-1 / 2) (1 / 4) p)) ∪
      bandSet (fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) → cl D = 1 → Q D = 1

variable {o : Manifold.Orientation I M} {V : Type*} [CommGroup V] {cl : FramedLink I M → V}
  {Q : FramedLink I M → ℤˣ} {m n : ℕ} {c : Fin m → ℝ × ℝ → M} {a : V}

/-- A framed link and a family of bands disjoint from it sweep out a framed link. -/
theorem FramedLink.exists_coe_eq_union_bandSet (L : FramedLink I M) (hc : IsBandFamily I c)
    (hd : Disjoint (L : Set M) (bandSet c)) :
    ∃ X : FramedLink I M, (X : Set M) = (L : Set M) ∪ bandSet c :=
  ⟨L.union ⟨_, m, c, hc, rfl⟩, FramedLink.coe_union hd⟩

/-- The class of a framed link swept out by thinner bands of a band family is the class of the
framed links swept out by the family. -/
theorem IsLinkingSign.cl_thinBand (h : IsLinkingSign o cl Q) (hc : IsBandFamily I c)
    (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) {T : FramedLink I M} (hT : (T : Set M) = bandSet (thinBand w c)) :
    cl T = a := by
  rw [← ha ⟨_, m, c, hc, rfl⟩ rfl]
  exact (h.cl_iso _ _ (FramedLink.bandIsotopic_thinBand hc hw hw1 rfl hT).isotopic).symm

/-- The class of the union of a framed link with thinner bands of a band family of class `a`
disjoint from it. -/
theorem IsLinkingSign.cl_union_thinBand (h : IsLinkingSign o cl Q) (hc : IsBandFamily I c)
    (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) {L X : FramedLink I M} (hd : Disjoint (L : Set M) (bandSet (thinBand w c)))
    (hX : (X : Set M) = (L : Set M) ∪ bandSet (thinBand w c)) : cl X = cl L * a := by
  rw [h.cl_union L ⟨_, m, _, hc.thinBand hw hw1, rfl⟩ X hd hX,
    h.cl_thinBand hc ha hw hw1 (T := ⟨_, m, _, hc.thinBand hw hw1, rfl⟩) rfl]

/-- The sign `v` is the *spectator value* of the framed link `L` beside the band family `c`: for
every small enough width, the bands of that width about the cores of `c` miss `L`, and the sign
`Q` of the union of `L` with these bands is `v`. -/
def IsSpectatorValue (Q : FramedLink I M → ℤˣ) (c : Fin m → ℝ × ℝ → M) (L : FramedLink I M)
    (v : ℤˣ) : Prop :=
  ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ →
    Disjoint (L : Set M) (bandSet (thinBand w c)) ∧
    ∀ X : FramedLink I M, (X : Set M) = (L : Set M) ∪ bandSet (thinBand w c) → Q X = v

/-- A framed link has at most one spectator value beside a band family. -/
theorem IsSpectatorValue.unique (hc : IsBandFamily I c) {L : FramedLink I M} {v v' : ℤˣ}
    (hv : IsSpectatorValue Q c L v) (hv' : IsSpectatorValue Q c L v') : v = v' := by
  obtain ⟨w₀, hw₀, hw₀1, h₀⟩ := hv
  obtain ⟨w₁, hw₁, hw₁1, h₁⟩ := hv'
  have hw : 0 < min w₀ w₁ := lt_min hw₀ hw₁
  obtain ⟨hd, hQ⟩ := h₀ _ hw (min_le_left _ _)
  obtain ⟨X, hX⟩ := L.exists_coe_eq_union_bandSet
    (hc.thinBand hw ((min_le_left _ _).trans hw₀1)) hd
  exact (hQ X hX).symm.trans ((h₁ _ hw (min_le_right _ _)).2 X hX)

/-- A framed link of class `a` which misses the cores of a band family of class `a` has a
spectator value beside the family. -/
theorem IsLinkingSign.exists_isSpectatorValue (h : IsLinkingSign o cl Q) (hc : IsBandFamily I c)
    (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a) {L : FramedLink I M}
    (hL : cl L = a) (hLc : ∀ i s, c i (s, 0) ∉ (L : Set M)) :
    ∃ v : ℤˣ, IsSpectatorValue Q c L v := by
  obtain ⟨w₀, hw₀, hw₀1, hdis⟩ := exists_pos_forall_disjoint_thinBand hc L.isClosed_coe hLc
  obtain ⟨X₀, hX₀⟩ := L.exists_coe_eq_union_bandSet (hc.thinBand hw₀ hw₀1) (hdis w₀ hw₀ le_rfl)
  refine ⟨Q X₀, w₀, hw₀, hw₀1, fun w hw hww₀ => ⟨hdis w hw hww₀, fun X hX => ?_⟩⟩
  refine h.Q_iso X X₀
    (FramedLink.isotopicB_union_thinBand hc hw hww₀ hw₀1 (hdis w₀ hw₀ le_rfl) hX hX₀) ?_
  rw [h.cl_union_thinBand hc ha hw (hww₀.trans hw₀1) (hdis w hw hww₀) hX, hL, h.mul_self]

/-- **Transfer of spectator values.**  Let `L` have the spectator value `v` beside the band
family `c` and let `L'` be a framed link which misses the cores of `c`.  If for all small widths
the sign of the union of `L'` with the thin bands is `v'` whenever the sign of the union of `L`
with them is `v`, then `L'` has the spectator value `v'`. -/
theorem IsSpectatorValue.transfer (hc : IsBandFamily I c) {L L' : FramedLink I M} {v v' : ℤˣ}
    (hv : IsSpectatorValue Q c L v) (hL'c : ∀ i s, c i (s, 0) ∉ (L' : Set M)) {w₁ : ℝ}
    (hw₁ : 0 < w₁)
    (H : ∀ w : ℝ, 0 < w → w ≤ w₁ → w ≤ 1 → ∀ X X' : FramedLink I M,
      Disjoint (L : Set M) (bandSet (thinBand w c)) →
      Disjoint (L' : Set M) (bandSet (thinBand w c)) →
      (X : Set M) = (L : Set M) ∪ bandSet (thinBand w c) →
      (X' : Set M) = (L' : Set M) ∪ bandSet (thinBand w c) → Q X = v → Q X' = v') :
    IsSpectatorValue Q c L' v' := by
  obtain ⟨w₀, hw₀, hw₀1, h₀⟩ := hv
  obtain ⟨w₂, hw₂, hw₂1, hdis⟩ := exists_pos_forall_disjoint_thinBand hc L'.isClosed_coe hL'c
  refine ⟨min (min w₀ w₁) w₂, lt_min (lt_min hw₀ hw₁) hw₂, (min_le_right _ _).trans hw₂1,
    fun w hw hww => ?_⟩
  have hww₀ : w ≤ w₀ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₁ : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₂ : w ≤ w₂ := hww.trans (min_le_right _ _)
  refine ⟨hdis w hw hww₂, fun X' hX' => ?_⟩
  obtain ⟨hd, hQ⟩ := h₀ w hw hww₀
  obtain ⟨X, hX⟩ := L.exists_coe_eq_union_bandSet (hc.thinBand hw (hww₀.trans hw₀1)) hd
  exact H w hw hww₁ (hww₀.trans hw₀1) X X' hd (hdis w hw hww₂) hX hX' (hQ X hX)

/-- The image of a framed link of an open set misses every point outside the open set. -/
theorem FramedLink.notMem_map_subtype_val {U : Opens M} (K : FramedLink I U) {x : M}
    (hx : x ∉ U) : x ∉ ((K.map (Subtype.val : U → M) : FramedLink I M) : Set M) := by
  rw [FramedLink.coe_map_subtype_val]
  rintro ⟨y, -, rfl⟩
  exact hx y.2

/-- Spectator values beside a band family are invariant under the isotopies of an open set
which misses the cores of the family. -/
theorem IsLinkingSign.isSpectatorValue_of_isotopicB_opens (h : IsLinkingSign o cl Q)
    (hc : IsBandFamily I c) (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a)
    {U : Opens M} (hcU : ∀ i s, c i (s, 0) ∉ U) {X Y : FramedLink I U} (hXY : X.IsotopicB Y)
    (hX : cl (X.map (Subtype.val : U → M)) = a) {v : ℤˣ}
    (hv : IsSpectatorValue Q c (X.map (Subtype.val : U → M)) v) :
    IsSpectatorValue Q c (Y.map (Subtype.val : U → M)) v := by
  obtain ⟨w₁, hw₁, -, hiso⟩ := hXY.exists_pos_union_thinBand hc hcU
  refine hv.transfer hc (fun i s => Y.notMem_map_subtype_val (hcU i s)) hw₁
    fun w hw hww₁ hw1 X' Y' hd _ hX' hY' hQ => ?_
  rw [← hQ]
  refine (h.Q_iso X' Y' (hiso w hw hww₁ X' Y' ?_ ?_) ?_).symm
  · rw [hX', FramedLink.coe_map_subtype_val]
  · rw [hY', FramedLink.coe_map_subtype_val]
  · rw [h.cl_union_thinBand hc ha hw hw1 hd hX', hX, h.mul_self]

/-- Beside a band family, the spectator value changes sign when a crossing is smoothed inside
an open set which misses the cores of the family. -/
theorem IsLinkingSign.isSpectatorValue_skeinTriple_opens (h : IsLinkingSign o cl Q)
    (hc : IsBandFamily I c) (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a)
    {U : Opens M} (hcU : ∀ i s, c i (s, 0) ∉ U) {Kp K0 Ki : FramedLink I U}
    (hK : IsSkeinTriple (o.restrictOpens U) Kp K0 Ki)
    (hp : cl (Kp.map (Subtype.val : U → M)) = a) {v : ℤˣ}
    (hv : IsSpectatorValue Q c (Kp.map (Subtype.val : U → M)) v) :
    IsSpectatorValue Q c (K0.map (Subtype.val : U → M)) (-v) ∧
      IsSpectatorValue Q c (Ki.map (Subtype.val : U → M)) (-v) := by
  obtain ⟨w₁, hw₁, -, htri⟩ := hK.exists_pos_union_thinBand o hc hcU
  have hmiss : ∀ K : FramedLink I U, ∀ i s,
      c i (s, 0) ∉ ((K.map (Subtype.val : U → M) : FramedLink I M) : Set M) :=
    fun K i s => K.notMem_map_subtype_val (hcU i s)
  obtain ⟨w₂, hw₂, hw₂1, hdis0⟩ :=
    exists_pos_forall_disjoint_thinBand hc (FramedLink.isClosed_coe _) (hmiss K0)
  obtain ⟨w₃, hw₃, hw₃1, hdisi⟩ :=
    exists_pos_forall_disjoint_thinBand hc (FramedLink.isClosed_coe _) (hmiss Ki)
  have hcoe : ∀ K : FramedLink I U, ∀ {X : FramedLink I M} {w : ℝ},
      (X : Set M) = ((K.map (Subtype.val : U → M) : FramedLink I M) : Set M) ∪
        bandSet (thinBand w c) →
      (X : Set M) = Subtype.val '' (K : Set U) ∪ bandSet (thinBand w c) := fun K X w hX => by
    rw [hX, FramedLink.coe_map_subtype_val]
  constructor
  · refine hv.transfer hc (hmiss K0) (lt_min hw₁ hw₃)
      fun w hw hww hw1 Xp X0 hd _ hXp hX0 hQ => ?_
    obtain ⟨Xi, hXi⟩ := FramedLink.exists_coe_eq_union_bandSet _ (hc.thinBand hw hw1)
      (hdisi w hw (hww.trans (min_le_right _ _)))
    have ht := htri w hw (hww.trans (min_le_left _ _)) Xp X0 Xi (hcoe Kp hXp) (hcoe K0 hX0)
      (hcoe Ki hXi)
    rw [← hQ]
    refine (h.Q_flip Xp X0 Xi ht ?_).1
    rw [h.cl_union_thinBand hc ha hw hw1 hd hXp, hp, h.mul_self]
  · refine hv.transfer hc (hmiss Ki) (lt_min hw₁ hw₂)
      fun w hw hww hw1 Xp Xi hd _ hXp hXi hQ => ?_
    obtain ⟨X0, hX0⟩ := FramedLink.exists_coe_eq_union_bandSet _ (hc.thinBand hw hw1)
      (hdis0 w hw (hww.trans (min_le_right _ _)))
    have ht := htri w hw (hww.trans (min_le_left _ _)) Xp X0 Xi (hcoe Kp hXp) (hcoe K0 hX0)
      (hcoe Ki hXi)
    rw [← hQ]
    refine (h.Q_flip Xp X0 Xi ht ?_).2
    rw [h.cl_union_thinBand hc ha hw hw1 hd hXp, hp, h.mul_self]

/-- Beside a band family, the spectator value does not change when a trivial framed knot is
added inside an open set which misses the cores of the family. -/
theorem IsLinkingSign.isSpectatorValue_trivialUnion_opens (h : IsLinkingSign o cl Q)
    (hc : IsBandFamily I c) (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a)
    {U : Opens M} (hcU : ∀ i s, c i (s, 0) ∉ U) {K K' : FramedLink I U}
    (hK : IsTrivialUnion (o.restrictOpens U) K K')
    (hp : cl (K.map (Subtype.val : U → M)) = a) {v : ℤˣ}
    (hv : IsSpectatorValue Q c (K.map (Subtype.val : U → M)) v) :
    IsSpectatorValue Q c (K'.map (Subtype.val : U → M)) v := by
  obtain ⟨w₁, hw₁, -, htri⟩ := hK.exists_pos_union_thinBand o hc hcU
  refine hv.transfer hc (fun i s => K'.notMem_map_subtype_val (hcU i s)) hw₁
    fun w hw hww₁ hw1 X X' hd _ hX hX' hQ => ?_
  rw [← hQ]
  refine h.Q_triv X X' (htri w hw hww₁ X X' ?_ ?_) ?_
  · rw [hX, FramedLink.coe_map_subtype_val]
  · rw [hX', FramedLink.coe_map_subtype_val]
  · rw [h.cl_union_thinBand hc ha hw hw1 hd hX, hp, h.mul_self]

/-! ### Reference pairs -/

omit [T2Space M] in
/-- In a group of exponent two, elements with product `1` are equal. -/
theorem IsLinkingSign.eq_of_mul_eq_one (h : IsLinkingSign o cl Q) {x y : V} (hxy : x * y = 1) :
    x = y := by
  rw [← mul_one x, ← h.mul_self y, ← mul_assoc, hxy, one_mul]

/-- **The square of four disjoint links.**  Let `A₁`, `A₂`, `B₁`, `B₂` be pairwise disjoint
framed links such that `A₁ ∪ B₁`, `A₂ ∪ B₂` and `A₁ ∪ A₂` have class `1`.  Then the signs of
`A₁ ∪ B₁` and `A₂ ∪ B₂` have the same product as the signs of `A₁ ∪ A₂` and `B₁ ∪ B₂`: both are
the sign of the union of the four. -/
theorem IsLinkingSign.Q_square (h : IsLinkingSign o cl Q) {A₁ A₂ B₁ B₂ : FramedLink I M}
    (dA : Disjoint (A₁ : Set M) A₂) (d₁₁ : Disjoint (A₁ : Set M) B₁)
    (d₁₂ : Disjoint (A₁ : Set M) B₂) (d₂₁ : Disjoint (A₂ : Set M) B₁)
    (d₂₂ : Disjoint (A₂ : Set M) B₂) (dB : Disjoint (B₁ : Set M) B₂)
    (h₁ : cl A₁ * cl B₁ = 1) (h₂ : cl A₂ * cl B₂ = 1) (hA : cl A₁ * cl A₂ = 1)
    {P₁ P₂ PA PB : FramedLink I M} (hP₁ : (P₁ : Set M) = (A₁ : Set M) ∪ (B₁ : Set M))
    (hP₂ : (P₂ : Set M) = (A₂ : Set M) ∪ (B₂ : Set M))
    (hPA : (PA : Set M) = (A₁ : Set M) ∪ (A₂ : Set M))
    (hPB : (PB : Set M) = (B₁ : Set M) ∪ (B₂ : Set M)) : Q P₁ * Q P₂ = Q PA * Q PB := by
  have hd : Disjoint (P₁ : Set M) P₂ := by
    rw [hP₁, hP₂, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨dA, d₁₂⟩, d₂₁.symm, dB⟩
  have hd' : Disjoint (PA : Set M) PB := by
    rw [hPA, hPB, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨d₁₁, d₁₂⟩, d₂₁, d₂₂⟩
  have hB : cl B₁ * cl B₂ = 1 := by
    rw [← h.eq_of_mul_eq_one h₁, ← h.eq_of_mul_eq_one h₂, hA]
  rw [← h.Q_union P₁ P₂ (P₁.union P₂) hd (FramedLink.coe_union hd)
      (by rw [h.cl_union A₁ B₁ P₁ d₁₁ hP₁, h₁]) (by rw [h.cl_union A₂ B₂ P₂ d₂₂ hP₂, h₂]),
    ← h.Q_union PA PB (P₁.union P₂) hd'
      (by rw [FramedLink.coe_union hd, hP₁, hP₂, hPA, hPB, Set.union_union_union_comm])
      (by rw [h.cl_union A₁ A₂ PA dA hPA, hA]) (by rw [h.cl_union B₁ B₂ PB dB hPB, hB])]

omit [TopologicalSpace M] [T2Space M] [IsManifold I ∞ M] in
/-- Thinner bands lie in their bands. -/
theorem bandSet_thinBand_subset (c : Fin m → ℝ × ℝ → M) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    bandSet (thinBand w c) ⊆ bandSet c :=
  bandSet_comp_widthAffine_subset c (z := 0) (r := w)
    (by rw [abs_zero, zero_add, abs_of_pos hw]; exact hw1)

omit [T2Space M] [IsManifold I ∞ M] in
/-- A framed link with a spectator value beside a band family misses the cores of the family. -/
theorem IsSpectatorValue.core_notMem {L : FramedLink I M} {v : ℤˣ}
    (hv : IsSpectatorValue Q c L v) (i : Fin m) (s : ℝ) : c i (s, 0) ∉ (L : Set M) := by
  obtain ⟨w₀, hw₀, -, h₀⟩ := hv
  intro hL
  refine Set.disjoint_left.1 (h₀ w₀ hw₀ le_rfl).1 hL ⟨i, s, 0, by simp, ?_⟩
  rw [thinBand_apply, mul_zero]

omit [T2Space M] [IsManifold I ∞ M] in
/-- The sub-bands of quarter width about the levels `-1/2` and `1/2` of the bands of a band
family sweep out disjoint sets. -/
theorem IsBandFamily.disjoint_bandSet_sides {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    Disjoint (bandSet fun i p => b i (widthAffine (-1 / 2) (1 / 4) p))
      (bandSet fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
  simp only [widthAffine_apply] at he
  have h1 : |(-1 / 2 : ℝ) + 1 / 4 * t| ≤ 1 :=
    abs_add_mul_le_one (by rw [abs_of_neg (by norm_num), abs_of_pos (by norm_num)]; norm_num) ht
  have h2 : |(1 / 2 : ℝ) + 1 / 4 * t'| ≤ 1 :=
    abs_add_mul_le_one (by rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num) ht'
  obtain ⟨-, h3, -⟩ := hb.2.2.2.1 j i s' _ s _ h2 h1 he
  have := abs_le.1 ht
  have := abs_le.1 ht'
  linarith

omit [T2Space M] [IsManifold I ∞ M] in
/-- A framed link is isotopic to the framed link swept out by lengthwise sub-bands of its
bands. -/
theorem FramedLink.isotopicB_subBand {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {z r : ℝ}
    (hr : 0 < r) (hz : |z| + r ≤ 1) {X Y : FramedLink I M} (hX : (X : Set M) = bandSet b)
    (hY : (Y : Set M) = bandSet fun i p => b i (widthAffine z r p)) : X.IsotopicB Y := by
  have hc : IsBandFamily I (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → M) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have he : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → M) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨i, -⟩
    exact i.elim0
  refine FramedLink.isotopicB_subBand_union hb hc (by rw [he]; exact disjoint_empty _) hr hz ?_ ?_
  · rw [hX, he, Set.union_empty]
  · rw [hY, he, Set.union_empty]

/-- A *reference pair* of class `a` for a linking sign: two single bands which sweep out
disjoint sets, both of class `a`, such that the sign `Q` is `1` on the union of the thinner
bands of every width about their two cores. -/
structure IsReferencePair (cl : FramedLink I M → V) (Q : FramedLink I M → ℤˣ)
    (c₁ c₂ : Fin 1 → ℝ × ℝ → M) (a : V) : Prop where
  /-- The first band is a band. -/
  band₁ : IsBandFamily I c₁
  /-- The second band is a band. -/
  band₂ : IsBandFamily I c₂
  /-- The two bands are disjoint. -/
  disjoint : Disjoint (bandSet c₁) (bandSet c₂)
  /-- The first band has class `a`. -/
  cl₁ : ∀ C : FramedLink I M, (C : Set M) = bandSet c₁ → cl C = a
  /-- The second band has class `a`. -/
  cl₂ : ∀ C : FramedLink I M, (C : Set M) = bandSet c₂ → cl C = a
  /-- The sign of the two bands, made thinner, is `1`. -/
  Q_pair : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ D : FramedLink I M,
    (D : Set M) = bandSet (thinBand w c₁) ∪ bandSet (thinBand w c₂) → Q D = 1

variable {c₁ c₂ : Fin 1 → ℝ × ℝ → M}

/-- Passing to lengthwise sub-bands does not change the spectator value of a framed link. -/
theorem IsLinkingSign.isSpectatorValue_subBand (h : IsLinkingSign o cl Q)
    (hc : IsBandFamily I c) (ha : ∀ C : FramedLink I M, (C : Set M) = bandSet c → cl C = a)
    {x : Fin n → ℝ × ℝ → M} (hx : IsBandFamily I x) {z r : ℝ} (hr : 0 < r) (hz : |z| + r ≤ 1)
    {X Y : FramedLink I M} (hXx : (X : Set M) = bandSet x)
    (hY : (Y : Set M) = bandSet fun i p => x i (widthAffine z r p)) (hX : cl X = a) {v : ℤˣ}
    (hv : IsSpectatorValue Q c X v) : IsSpectatorValue Q c Y v := by
  have hsub : (Y : Set M) ⊆ X := by
    rw [hY, hXx]
    exact bandSet_comp_widthAffine_subset x (by rwa [abs_of_pos hr])
  obtain ⟨w₀, hw₀, hw₀1, h₀⟩ := hv
  refine ⟨w₀, hw₀, hw₀1, fun w hw hww₀ => ?_⟩
  obtain ⟨hd, hQ⟩ := h₀ w hw hww₀
  have hw1 := hww₀.trans hw₀1
  refine ⟨hd.mono_left hsub, fun Y' hY' => ?_⟩
  obtain ⟨X', hX'⟩ := X.exists_coe_eq_union_bandSet (hc.thinBand hw hw1) hd
  rw [← hQ X' hX']
  refine (h.Q_iso X' Y' (FramedLink.isotopicB_subBand_union hx (hc.thinBand hw hw1)
    (by rw [← hXx]; exact hd) hr hz (by rw [hX', hXx]) (by rw [hY', hY])) ?_).symm
  rw [h.cl_union_thinBand hc ha hw hw1 hd hX', hX, h.mul_self]

/-- **The product of two spectator values.**  Let `J` and `K` be disjoint framed links of class
`a` with spectator values `v` beside the first band and `v'` beside the second band of a
reference pair of class `a`, such that `J` misses the core of the second band and `K` the core
of the first.  Then `v * v'` is the sign of `J ∪ K`. -/
theorem IsLinkingSign.spectatorValue_mul (h : IsLinkingSign o cl Q)
    (hp : IsReferencePair cl Q c₁ c₂ a) {J K N : FramedLink I M}
    (hJK : Disjoint (J : Set M) K) (hN : (N : Set M) = (J : Set M) ∪ (K : Set M))
    (hJ : cl J = a) (hK : cl K = a) (hJ₂ : ∀ s, c₂ 0 (s, 0) ∉ (J : Set M))
    (hK₁ : ∀ s, c₁ 0 (s, 0) ∉ (K : Set M)) {v v' : ℤˣ} (hv : IsSpectatorValue Q c₁ J v)
    (hv' : IsSpectatorValue Q c₂ K v') : v * v' = Q N := by
  obtain ⟨w₀, hw₀, hw₀1, h₀⟩ := hv
  obtain ⟨w₁, hw₁, -, h₁⟩ := hv'
  obtain ⟨w₂, hw₂, -, hdJ₂⟩ := exists_pos_forall_disjoint_thinBand hp.band₂ J.isClosed_coe
    (fun i s => by rw [Subsingleton.elim i 0]; exact hJ₂ s)
  obtain ⟨w₃, hw₃, -, hdK₁⟩ := exists_pos_forall_disjoint_thinBand hp.band₁ K.isClosed_coe
    (fun i s => by rw [Subsingleton.elim i 0]; exact hK₁ s)
  obtain ⟨w, hw, hww₀, hww₁, hww₂, hww₃⟩ :
      ∃ w : ℝ, 0 < w ∧ w ≤ w₀ ∧ w ≤ w₁ ∧ w ≤ w₂ ∧ w ≤ w₃ :=
    ⟨min (min w₀ w₁) (min w₂ w₃), lt_min (lt_min hw₀ hw₁) (lt_min hw₂ hw₃),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hw1 : w ≤ 1 := hww₀.trans hw₀1
  obtain ⟨dJ₁, hQJ⟩ := h₀ w hw hww₀
  obtain ⟨dK₂, hQK⟩ := h₁ w hw hww₁
  have dJ₂ := hdJ₂ w hw hww₂
  have dK₁ := hdK₁ w hw hww₃
  obtain ⟨T₁, hT₁⟩ : ∃ T : FramedLink I M, (T : Set M) = bandSet (thinBand w c₁) :=
    ⟨⟨_, 1, _, hp.band₁.thinBand hw hw1, rfl⟩, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T : FramedLink I M, (T : Set M) = bandSet (thinBand w c₂) :=
    ⟨⟨_, 1, _, hp.band₂.thinBand hw hw1, rfl⟩, rfl⟩
  rw [← hT₁] at dJ₁ dK₁ hQJ
  rw [← hT₂] at dJ₂ dK₂ hQK
  have dT : Disjoint (T₁ : Set M) T₂ := by
    rw [hT₁, hT₂]
    exact hp.disjoint.mono (bandSet_thinBand_subset c₁ hw hw1)
      (bandSet_thinBand_subset c₂ hw hw1)
  have hclT₁ : cl T₁ = a := h.cl_thinBand hp.band₁ hp.cl₁ hw hw1 hT₁
  have hclT₂ : cl T₂ = a := h.cl_thinBand hp.band₂ hp.cl₂ hw hw1 hT₂
  have hsq := h.Q_square hJK dJ₁ dJ₂ dK₁ dK₂ dT (by rw [hJ, hclT₁, h.mul_self])
    (by rw [hK, hclT₂, h.mul_self]) (by rw [hJ, hK, h.mul_self]) (FramedLink.coe_union dJ₁)
    (FramedLink.coe_union dK₂) hN (FramedLink.coe_union dT)
  rw [hQJ _ (FramedLink.coe_union dJ₁), hQK _ (FramedLink.coe_union dK₂),
    hp.Q_pair w hw hw1 (T₁.union T₂) (by rw [FramedLink.coe_union dT, hT₁, hT₂]), mul_one]
    at hsq
  exact hsq

/-- **The two spectators of a reference pair give the same value.**  A framed link of class `a`
with spectator values beside both bands of a reference pair of class `a` has the same value
beside both: the two sub-links swept out by the quarter sub-bands about the levels `-1/2` and
`1/2` of its bands have these values, and their union is a double. -/
theorem IsLinkingSign.spectatorValue_eq (h : IsLinkingSign o cl Q)
    (hp : IsReferencePair cl Q c₁ c₂ a) {X : FramedLink I M} (hX : cl X = a) {v v' : ℤˣ}
    (hv : IsSpectatorValue Q c₁ X v) (hv' : IsSpectatorValue Q c₂ X v') : v = v' := by
  obtain ⟨n, x, hx, hXx⟩ := X.exists_bands
  have hXx : (X : Set M) = bandSet x := hXx
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hz₁ : |(-1 / 2 : ℝ)| + 1 / 4 ≤ 1 := by rw [abs_of_neg (by norm_num)]; norm_num
  have hz₂ : |(1 / 2 : ℝ)| + 1 / 4 ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨X₁, hX₁⟩ : ∃ Y : FramedLink I M,
      (Y : Set M) = bandSet (fun i p => x i (widthAffine (-1 / 2) (1 / 4) p)) :=
    ⟨⟨_, n, _, hx.comp_widthAffine hr hz₁, rfl⟩, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ Y : FramedLink I M,
      (Y : Set M) = bandSet (fun i p => x i (widthAffine (1 / 2) (1 / 4) p)) :=
    ⟨⟨_, n, _, hx.comp_widthAffine hr hz₂, rfl⟩, rfl⟩
  have hd : Disjoint (X₁ : Set M) X₂ := by
    rw [hX₁, hX₂]
    exact hx.disjoint_bandSet_sides
  have hcl₁ : cl X₁ = a := by
    rw [← hX]
    exact (h.cl_iso _ _ (FramedLink.isotopicB_subBand hx hr hz₁ hXx hX₁)).symm
  have hcl₂ : cl X₂ = a := by
    rw [← hX]
    exact (h.cl_iso _ _ (FramedLink.isotopicB_subBand hx hr hz₂ hXx hX₂)).symm
  have hsub₁ : (X₁ : Set M) ⊆ X := by
    rw [hX₁, hXx]
    exact bandSet_comp_widthAffine_subset x (by rwa [abs_of_pos hr])
  have hsub₂ : (X₂ : Set M) ⊆ X := by
    rw [hX₂, hXx]
    exact bandSet_comp_widthAffine_subset x (by rwa [abs_of_pos hr])
  have hmul := h.spectatorValue_mul hp hd (FramedLink.coe_union hd) hcl₁ hcl₂
    (fun s hs => hv'.core_notMem 0 s (hsub₁ hs)) (fun s hs => hv.core_notMem 0 s (hsub₂ hs))
    (h.isSpectatorValue_subBand hp.band₁ hp.cl₁ hx hr hz₁ hXx hX₁ hX hv)
    (h.isSpectatorValue_subBand hp.band₂ hp.cl₂ hx hr hz₂ hXx hX₂ hX hv')
  rw [h.Q_double n x hx (X₁.union X₂) (by rw [FramedLink.coe_union hd, hX₁, hX₂])
    (by rw [h.cl_union X₁ X₂ _ hd (FramedLink.coe_union hd), hcl₁, hcl₂, h.mul_self])] at hmul
  exact (mul_eq_one_iff_eq_inv.1 hmul).trans (Int.units_inv_eq_self v')

/-- Beside the two bands of a reference pair of class `a`, a framed link of class `a` which
misses both cores has the same spectator values. -/
theorem IsLinkingSign.isSpectatorValue_iff (h : IsLinkingSign o cl Q)
    (hp : IsReferencePair cl Q c₁ c₂ a) {X : FramedLink I M} (hX : cl X = a)
    (h₁ : ∀ s, c₁ 0 (s, 0) ∉ (X : Set M)) (h₂ : ∀ s, c₂ 0 (s, 0) ∉ (X : Set M)) {v : ℤˣ} :
    IsSpectatorValue Q c₁ X v ↔ IsSpectatorValue Q c₂ X v := by
  constructor
  · intro hv
    obtain ⟨v', hv'⟩ := h.exists_isSpectatorValue hp.band₂ hp.cl₂ hX
      (fun i s => by rw [Subsingleton.elim i 0]; exact h₂ s)
    rwa [h.spectatorValue_eq hp hX hv hv']
  · intro hv
    obtain ⟨v', hv'⟩ := h.exists_isSpectatorValue hp.band₁ hp.cl₁ hX
      (fun i s => by rw [Subsingleton.elim i 0]; exact h₁ s)
    rwa [← h.spectatorValue_eq hp hX hv' hv]

/-! ### The sign of the framed links of one class -/

/-- The union of the cores of two single bands. -/
def referenceCores (c₁ c₂ : Fin 1 → ℝ × ℝ → M) : Set M :=
  range (fun s : ℝ => c₁ 0 (s, 0)) ∪ range fun s : ℝ => c₂ 0 (s, 0)

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- A set which misses the cores of two single bands does not contain a point of the first
core. -/
theorem notMem_of_disjoint_referenceCores_left {X : Set M}
    (hX : Disjoint X (referenceCores c₁ c₂)) (i : Fin 1) (s : ℝ) : c₁ i (s, 0) ∉ X := fun hm =>
  Set.disjoint_left.1 hX hm (Or.inl (by rw [Subsingleton.elim i 0]; exact mem_range_self s))

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- A set which misses the cores of two single bands does not contain a point of the second
core. -/
theorem notMem_of_disjoint_referenceCores_right {X : Set M}
    (hX : Disjoint X (referenceCores c₁ c₂)) (i : Fin 1) (s : ℝ) : c₂ i (s, 0) ∉ X := fun hm =>
  Set.disjoint_left.1 hX hm (Or.inr (by rw [Subsingleton.elim i 0]; exact mem_range_self s))

/-- The core of a single band of an oriented Hausdorff three-manifold is a tubed circle. -/
theorem IsBandFamily.isTubedCircle_core (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {c : Fin 1 → ℝ × ℝ → M} (hc : IsBandFamily I c) :
    IsTubedCircle I (range fun s : ℝ => c 0 (s, 0)) := by
  have e : c = fun _ => c 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [e] at hc
  exact isTubedCircle_of_isBandFamily o hE hc

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- The cores of two single bands which sweep out disjoint sets are disjoint. -/
theorem disjoint_range_core (hd : Disjoint (bandSet c₁) (bandSet c₂)) :
    Disjoint (range fun s : ℝ => c₁ 0 (s, 0)) (range fun s : ℝ => c₂ 0 (s, 0)) :=
  hd.mono (by rintro _ ⟨s, rfl⟩; exact ⟨0, s, 0, by simp, rfl⟩)
    (by rintro _ ⟨s, rfl⟩; exact ⟨0, s, 0, by simp, rfl⟩)

omit [CommGroup V] in
/-- The union of the cores of a reference pair of an oriented Hausdorff three-manifold is
closed, it is the complement of an open subset, it has no interior points, and finitely many
smooth curves are pushed off it by a diffeotopy supported in any given neighbourhood. -/
theorem IsReferencePair.cores_push (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hp : IsReferencePair cl Q c₁ c₂ a) :
    IsClosed (referenceCores c₁ c₂) ∧ interior (referenceCores c₁ c₂) = ∅ ∧
      (∃ W : Opens M, (W : Set M) = (referenceCores c₁ c₂)ᶜ) ∧
      ∀ V : Set M, IsOpen V → referenceCores c₁ c₂ ⊆ V → ∀ (m : ℕ) (γ : Fin m → ℝ → M),
        (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) → ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
          (∀ u, ∀ x ∉ V, Φ u x = x) ∧ ∀ i t, Φ 1 (γ i t) ∉ referenceCores c₁ c₂ := by
  have ht₁ := hp.band₁.isTubedCircle_core o hE
  have ht₂ := hp.band₂.isTubedCircle_core o hE
  have hC : IsClosed (referenceCores c₁ c₂) :=
    ht₁.isCompact.isClosed.union ht₂.isCompact.isClosed
  refine ⟨hC, ?_, ⟨⟨_, hC.isOpen_compl⟩, rfl⟩, fun V hV hcV m γ hγ => ?_⟩
  · rw [referenceCores, interior_union_isClosed_of_interior_empty ht₁.isCompact.isClosed
      ht₂.interior_eq_empty, ht₁.interior_eq_empty]
  · exact IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem_union hE ht₁ ht₂
      (disjoint_range_core hp.disjoint) hV hcV hγ

/-- A framed link inside an open subset is the image of a framed link of the open subset. -/
theorem FramedLink.exists_map_subtype_val_eq {W : Opens M} {X : FramedLink I M}
    (hXW : (X : Set M) ⊆ W) :
    ∃ X' : FramedLink I W, (X'.map (Subtype.val : W → M) : FramedLink I M) = X := by
  obtain ⟨n, b, hb, hXb⟩ := X.exists_bands
  have hXb : (X : Set M) = bandSet b := hXb
  obtain ⟨X', hX'⟩ := hb.exists_framedLink_opens (V := W) (by rw [← hXb]; exact hXW)
  exact ⟨X', CoreComplement.map_subtype_val_eq (hX'.trans hXb.symm)⟩

/-- The image in the manifold of the image of a framed link of an open subset in a larger open
subset is its image in the manifold. -/
theorem FramedLink.map_val_map_inclusion (o : Manifold.Orientation I M) {W U : Opens M}
    (hWU : W ≤ U) (K : FramedLink I W) :
    ((K.map (Opens.inclusion hWU) : FramedLink I U).map (Subtype.val : U → M) :
      FramedLink I M) = K.map (Subtype.val : W → M) := by
  apply FramedLink.ext
  rw [FramedLink.coe_map_subtype_val, FramedLink.coe_map_subtype_val,
    FramedLink.coe_map (contMDiff_inclusion hWU) (inclusion_injective hWU)
      (SkeinModule.preserves_inclusion o hWU), image_image]

/-- **Spectator values are invariant under isotopy.**  Let two framed links which miss the
cores of a reference pair of class `a` be isotopic, the first of class `a`.  Then they have the
same spectator value beside the first band: the isotopy is cut into isotopies which miss one of
the two cores; beside the band of that core the value does not change, and the two bands give
the same values. -/
theorem IsLinkingSign.isSpectatorValue_of_isotopicB (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a) {X Y : FramedLink I M}
    (hXc : Disjoint (X : Set M) (referenceCores c₁ c₂))
    (hYc : Disjoint (Y : Set M) (referenceCores c₁ c₂)) (hXY : X.IsotopicB Y) (hX : cl X = a)
    {v : ℤˣ} (hv : IsSpectatorValue Q c₁ X v) : IsSpectatorValue Q c₁ Y v := by
  have ht₁ := hp.band₁.isTubedCircle_core o hE
  have ht₂ := hp.band₂.isTubedCircle_core o hE
  obtain ⟨-, -, ⟨W, hW⟩, -⟩ := hp.cores_push o hE
  obtain ⟨U₁, hU₁⟩ : ∃ U : Opens M, (U : Set M) = (range fun s : ℝ => c₁ 0 (s, 0))ᶜ :=
    ⟨⟨_, ht₁.isCompact.isClosed.isOpen_compl⟩, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U : Opens M, (U : Set M) = (range fun s : ℝ => c₂ 0 (s, 0))ᶜ :=
    ⟨⟨_, ht₂.isCompact.isClosed.isOpen_compl⟩, rfl⟩
  have hWU₁ : W ≤ U₁ := by
    rw [← SetLike.coe_subset_coe, hW, hU₁]
    exact compl_subset_compl.2 subset_union_left
  have hWU₂ : W ≤ U₂ := by
    rw [← SetLike.coe_subset_coe, hW, hU₂]
    exact compl_subset_compl.2 subset_union_right
  obtain ⟨X', rfl⟩ := FramedLink.exists_map_subtype_val_eq (W := W) (X := X)
    (by rw [hW]; exact hXc.subset_compl_right)
  obtain ⟨Y', rfl⟩ := FramedLink.exists_map_subtype_val_eq (W := W) (X := Y)
    (by rw [hW]; exact hYc.subset_compl_right)
  have hchain := FramedLink.reflTransGen_of_isotopicB_map_val hE ht₁ ht₂
    (disjoint_range_core hp.disjoint) hW hU₁ hU₂ hWU₁ hWU₂ hXY
  have hcU₁ : ∀ (i : Fin 1) (s : ℝ), c₁ i (s, 0) ∉ U₁ := fun i s hm => by
    rw [Subsingleton.elim i 0, ← SetLike.mem_coe, hU₁] at hm
    exact hm (mem_range_self s)
  have hcU₂ : ∀ (i : Fin 1) (s : ℝ), c₂ i (s, 0) ∉ U₂ := fun i s hm => by
    rw [Subsingleton.elim i 0, ← SetLike.mem_coe, hU₂] at hm
    exact hm (mem_range_self s)
  have hcW₁ : ∀ s : ℝ, c₁ 0 (s, 0) ∉ W := fun s hm => hcU₁ 0 s (hWU₁ hm)
  have hcW₂ : ∀ s : ℝ, c₂ 0 (s, 0) ∉ W := fun s hm => hcU₂ 0 s (hWU₂ hm)
  clear hXY hYc hXc
  suffices key : cl (Y'.map (Subtype.val : W → M)) = a ∧
      IsSpectatorValue Q c₁ (Y'.map (Subtype.val : W → M)) v from key.2
  induction hchain with
  | refl => exact ⟨hX, hv⟩
  | @tail Z Y'' _ hstep ih =>
    obtain ⟨hZ, hvZ⟩ := ih
    rcases hstep with hstep | hstep
    · have hiso := FramedLink.IsotopicB.map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U₁) hstep
      have hval := h.isSpectatorValue_of_isotopicB_opens hp.band₁ hp.cl₁ hcU₁ hstep
        (by rw [FramedLink.map_val_map_inclusion o hWU₁]; exact hZ)
        (by rw [FramedLink.map_val_map_inclusion o hWU₁]; exact hvZ)
      rw [FramedLink.map_val_map_inclusion o hWU₁] at hval
      rw [FramedLink.map_val_map_inclusion o hWU₁, FramedLink.map_val_map_inclusion o hWU₁]
        at hiso
      exact ⟨(h.cl_iso _ _ hiso).symm.trans hZ, hval⟩
    · have hiso := FramedLink.IsotopicB.map contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U₂) hstep
      rw [FramedLink.map_val_map_inclusion o hWU₂, FramedLink.map_val_map_inclusion o hWU₂]
        at hiso
      have hY'' : cl (Y''.map (Subtype.val : W → M)) = a := (h.cl_iso _ _ hiso).symm.trans hZ
      have hvZ₂ := (h.isSpectatorValue_iff hp hZ
        (fun s => Z.notMem_map_subtype_val (hcW₁ s))
        (fun s => Z.notMem_map_subtype_val (hcW₂ s))).1 hvZ
      have hval := h.isSpectatorValue_of_isotopicB_opens hp.band₂ hp.cl₂ hcU₂ hstep
        (by rw [FramedLink.map_val_map_inclusion o hWU₂]; exact hZ)
        (by rw [FramedLink.map_val_map_inclusion o hWU₂]; exact hvZ₂)
      rw [FramedLink.map_val_map_inclusion o hWU₂] at hval
      exact ⟨hY'', (h.isSpectatorValue_iff hp hY''
        (fun s => Y''.notMem_map_subtype_val (hcW₁ s))
        (fun s => Y''.notMem_map_subtype_val (hcW₂ s))).2 hval⟩

/-- The sign `v` is the *sign value* of the framed link `L` with respect to a pair of single
bands: `L` is isotopic to a framed link which misses the cores of the two bands and has the
spectator value `v` beside the first band. -/
def IsSignValue (Q : FramedLink I M → ℤˣ) (c₁ c₂ : Fin 1 → ℝ × ℝ → M) (L : FramedLink I M)
    (v : ℤˣ) : Prop :=
  ∃ X : FramedLink I M, Disjoint (X : Set M) (referenceCores c₁ c₂) ∧ L.IsotopicB X ∧
    IsSpectatorValue Q c₁ X v

omit [T2Space M] [IsManifold I ∞ M] in
/-- Isotopic framed links have the same sign values. -/
theorem IsSignValue.of_isotopicB {L L' : FramedLink I M} {v : ℤˣ}
    (hv : IsSignValue Q c₁ c₂ L v) (hLL' : L.IsotopicB L') : IsSignValue Q c₁ c₂ L' v := by
  obtain ⟨X, hXc, hLX, hvX⟩ := hv
  exact ⟨X, hXc, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hLL') hLX, hvX⟩

/-- A framed link of class `a` has a sign value with respect to a reference pair of class
`a`. -/
theorem IsLinkingSign.exists_isSignValue (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a) {L : FramedLink I M}
    (hL : cl L = a) : ∃ v : ℤˣ, IsSignValue Q c₁ c₂ L v := by
  obtain ⟨-, -, ⟨W, hW⟩, -⟩ := hp.cores_push o hE
  obtain ⟨K, hK⟩ := FramedLink.exists_isotopicB_map_val_compl_circles hE
    (hp.band₁.isTubedCircle_core o hE) (hp.band₂.isTubedCircle_core o hE)
    (disjoint_range_core hp.disjoint) hW L
  have hoff : Disjoint ((K.map (Subtype.val : W → M) : FramedLink I M) : Set M)
      (referenceCores c₁ c₂) :=
    Set.disjoint_left.2 fun x hx hxc => K.notMem_map_subtype_val (x := x)
      (by rw [← SetLike.mem_coe, hW]; exact fun hn => hn hxc) hx
  obtain ⟨v, hv⟩ := h.exists_isSpectatorValue hp.band₁ hp.cl₁
    ((h.cl_iso _ _ hK).symm.trans hL) (notMem_of_disjoint_referenceCores_left hoff)
  exact ⟨v, _, hoff, hK, hv⟩

/-- A framed link of class `a` has at most one sign value with respect to a reference pair of
class `a`. -/
theorem IsLinkingSign.isSignValue_unique (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a) {L : FramedLink I M}
    (hL : cl L = a) {v v' : ℤˣ} (hv : IsSignValue Q c₁ c₂ L v)
    (hv' : IsSignValue Q c₁ c₂ L v') : v = v' := by
  obtain ⟨X, hXc, hLX, hvX⟩ := hv
  obtain ⟨X', hX'c, hLX', hvX'⟩ := hv'
  exact (h.isSpectatorValue_of_isotopicB hE hp hXc hX'c
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hLX) hLX')
    ((h.cl_iso _ _ hLX).symm.trans hL) hvX).unique hp.band₁ hvX'

/-- The sign value with respect to a reference pair of class `a` changes sign when a crossing
of a framed link of class `a` is smoothed. -/
theorem IsLinkingSign.isSignValue_skeinTriple [SigmaCompactSpace M] (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a)
    {Lp L0 Li : FramedLink I M} (hL : IsSkeinTriple o Lp L0 Li) (hLp : cl Lp = a) {v : ℤˣ}
    (hv : IsSignValue Q c₁ c₂ Lp v) :
    IsSignValue Q c₁ c₂ L0 (-v) ∧ IsSignValue Q c₁ c₂ Li (-v) := by
  obtain ⟨hC, hCi, ⟨W, hW⟩, hpush⟩ := hp.cores_push o hE
  obtain ⟨Kp, K0, Ki, hK, hp', h0', hi'⟩ :=
    CoreComplement.exists_isSkeinTriple_opens_of_push hC hCi hpush hW hL
  obtain ⟨X, hXc, hLX, hvX⟩ := hv
  have hoff : ∀ K : FramedLink I W,
      Disjoint ((K.map (Subtype.val : W → M) : FramedLink I M) : Set M)
        (referenceCores c₁ c₂) := fun K =>
    Set.disjoint_left.2 fun x hx hxc => K.notMem_map_subtype_val (x := x)
      (by rw [← SetLike.mem_coe, hW]; exact fun hn => hn hxc) hx
  have hcW : ∀ (i : Fin 1) (s : ℝ), c₁ i (s, 0) ∉ W := fun i s hm => by
    rw [← SetLike.mem_coe, hW] at hm
    exact hm (Or.inl (by rw [Subsingleton.elim i 0]; exact mem_range_self s))
  have hvKp : IsSpectatorValue Q c₁ (Kp.map (Subtype.val : W → M)) v :=
    h.isSpectatorValue_of_isotopicB hE hp hXc (hoff Kp)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hLX) hp')
      ((h.cl_iso _ _ hLX).symm.trans hLp) hvX
  obtain ⟨hv0, hvi⟩ := h.isSpectatorValue_skeinTriple_opens hp.band₁ hp.cl₁ hcW hK
    ((h.cl_iso _ _ hp').symm.trans hLp) hvKp
  exact ⟨⟨_, hoff K0, h0', hv0⟩, ⟨_, hoff Ki, hi', hvi⟩⟩

/-- The sign value with respect to a reference pair of class `a` does not change when a trivial
framed knot is added to a framed link of class `a`. -/
theorem IsLinkingSign.isSignValue_trivialUnion (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a)
    {L L' : FramedLink I M} (hL : IsTrivialUnion o L L') (hLa : cl L = a) {v : ℤˣ}
    (hv : IsSignValue Q c₁ c₂ L v) : IsSignValue Q c₁ c₂ L' v := by
  obtain ⟨hC, hCi, ⟨W, hW⟩, hpush⟩ := hp.cores_push o hE
  obtain ⟨K, K', hK, hLK, hLK'⟩ :=
    CoreComplement.exists_isTrivialUnion_opens_of_push hC hCi hpush hW hL
  obtain ⟨X, hXc, hLX, hvX⟩ := hv
  have hoff : ∀ K : FramedLink I W,
      Disjoint ((K.map (Subtype.val : W → M) : FramedLink I M) : Set M)
        (referenceCores c₁ c₂) := fun K =>
    Set.disjoint_left.2 fun x hx hxc => K.notMem_map_subtype_val (x := x)
      (by rw [← SetLike.mem_coe, hW]; exact fun hn => hn hxc) hx
  have hcW : ∀ (i : Fin 1) (s : ℝ), c₁ i (s, 0) ∉ W := fun i s hm => by
    rw [← SetLike.mem_coe, hW] at hm
    exact hm (Or.inl (by rw [Subsingleton.elim i 0]; exact mem_range_self s))
  have hvK : IsSpectatorValue Q c₁ (K.map (Subtype.val : W → M)) v :=
    h.isSpectatorValue_of_isotopicB hE hp hXc (hoff K)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hLX) hLK)
      ((h.cl_iso _ _ hLX).symm.trans hLa) hvX
  exact ⟨_, hoff K', hLK', h.isSpectatorValue_trivialUnion_opens hp.band₁ hp.cl₁ hcW hK
    ((h.cl_iso _ _ hLK).symm.trans hLa) hvK⟩

omit [T2Space M] [IsManifold I ∞ M] in
/-- A band family of `n + n'` bands consists of the family of its first `n` bands and the
family of its last `n'` bands, which sweep out disjoint sets. -/
theorem IsBandFamily.split {n n' : ℕ} {b : Fin (n + n') → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandFamily I (fun j => b (Fin.castAdd n' j)) ∧
      IsBandFamily I (fun j => b (Fin.natAdd n j)) ∧
      Disjoint (bandSet fun j => b (Fin.castAdd n' j)) (bandSet fun j => b (Fin.natAdd n j)) ∧
      bandSet b =
        bandSet (fun j => b (Fin.castAdd n' j)) ∪ bandSet fun j => b (Fin.natAdd n j) := by
  refine ⟨hb.reindex (Fin.castAdd_injective n n'), hb.reindex (Fin.natAdd_injective n' n), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
    obtain ⟨hij, -⟩ := hb.2.2.2.1 _ _ s' t' s t ht' ht he
    have := congrArg Fin.val hij
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := i.2
    omega
  · rw [← bandSet_append, Fin.append_castAdd_natAdd]

/-- **The product of two sign values.**  Let `J` and `K` be disjoint framed links of class `a`
with sign values `v` and `v'` with respect to a reference pair of class `a`.  Then `v * v'` is
the sign of `J ∪ K`. -/
theorem IsLinkingSign.isSignValue_mul (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) (hp : IsReferencePair cl Q c₁ c₂ a) {J K N : FramedLink I M}
    (hJK : Disjoint (J : Set M) K) (hN : (N : Set M) = (J : Set M) ∪ (K : Set M))
    (hJ : cl J = a) (hK : cl K = a) {v v' : ℤˣ} (hv : IsSignValue Q c₁ c₂ J v)
    (hv' : IsSignValue Q c₁ c₂ K v') : v * v' = Q N := by
  obtain ⟨n, bJ, hbJ, hJb⟩ := J.exists_bands
  have hJb : (J : Set M) = bandSet bJ := hJb
  obtain ⟨n', bK, hbK, hKb⟩ := K.exists_bands
  have hKb : (K : Set M) = bandSet bK := hKb
  have hx : IsBandFamily I (Fin.append bJ bK) :=
    hbJ.append hbK (by rw [← hJb, ← hKb]; exact hJK)
  obtain ⟨x', hx', hx'c, hiso⟩ := hx.exists_isotopicB_compl_circles hE
    (hp.band₁.isTubedCircle_core o hE) (hp.band₂.isTubedCircle_core o hE)
    (disjoint_range_core hp.disjoint)
  obtain ⟨hxJ, hxK, hdJK, hsplit⟩ := hx'.split
  obtain ⟨J', hJ'⟩ : ∃ J' : FramedLink I M,
      (J' : Set M) = bandSet (fun j => x' (Fin.castAdd n' j)) := ⟨⟨_, n, _, hxJ, rfl⟩, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : FramedLink I M,
      (K' : Set M) = bandSet (fun j => x' (Fin.natAdd n j)) := ⟨⟨_, n', _, hxK, rfl⟩, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : FramedLink I M, (N' : Set M) = bandSet x' :=
    ⟨⟨_, _, _, hx', rfl⟩, rfl⟩
  have hJJ' : J.IsotopicB J' := hiso n (Fin.castAdd n') (Fin.castAdd_injective n n') J J'
    (by rw [hJb]; congr 1; funext j; exact (Fin.append_left bJ bK j).symm) hJ'
  have hKK' : K.IsotopicB K' := hiso n' (Fin.natAdd n) (Fin.natAdd_injective n' n) K K'
    (by rw [hKb]; congr 1; funext j; exact (Fin.append_right bJ bK j).symm) hK'
  have hNN' : N.IsotopicB N' := hiso (n + n') id injective_id N N'
    (by rw [hN, hJb, hKb, ← bandSet_append]; rfl) hN'
  have hd' : Disjoint (J' : Set M) K' := by
    rw [hJ', hK']
    exact hdJK
  have hN'' : (N' : Set M) = (J' : Set M) ∪ (K' : Set M) := by rw [hN', hJ', hK', hsplit]
  have hJ'c : Disjoint (J' : Set M) (referenceCores c₁ c₂) :=
    hx'c.mono_left (by rw [← hN', hN'']; exact subset_union_left)
  have hK'c : Disjoint (K' : Set M) (referenceCores c₁ c₂) :=
    hx'c.mono_left (by rw [← hN', hN'']; exact subset_union_right)
  have hclJ' : cl J' = a := (h.cl_iso _ _ hJJ').symm.trans hJ
  have hclK' : cl K' = a := (h.cl_iso _ _ hKK').symm.trans hK
  obtain ⟨vJ, hvJ⟩ := h.exists_isSpectatorValue hp.band₁ hp.cl₁ hclJ'
    (notMem_of_disjoint_referenceCores_left hJ'c)
  obtain ⟨vK, hvK⟩ := h.exists_isSpectatorValue hp.band₁ hp.cl₁ hclK'
    (notMem_of_disjoint_referenceCores_left hK'c)
  have e₁ : vJ = v := h.isSignValue_unique hE hp hJ ⟨J', hJ'c, hJJ', hvJ⟩ hv
  have e₂ : vK = v' := h.isSignValue_unique hE hp hK ⟨K', hK'c, hKK', hvK⟩ hv'
  have hvK₂ := (h.isSpectatorValue_iff hp hclK'
    (notMem_of_disjoint_referenceCores_left hK'c 0)
    (notMem_of_disjoint_referenceCores_right hK'c 0)).1 hvK
  have hmul := h.spectatorValue_mul hp hd' hN'' hclJ' hclK'
    (notMem_of_disjoint_referenceCores_right hJ'c 0)
    (notMem_of_disjoint_referenceCores_left hK'c 0) hvJ hvK₂
  rw [e₁, e₂] at hmul
  rw [hmul]
  exact (h.Q_iso N N' hNN' (by rw [h.cl_union J K N hJK hN, hJ, hK, h.mul_self])).symm

/-- **The sign of the framed links of one class.**  For a reference pair of class `a` of a
linking sign on an oriented Hausdorff sigma-compact three-manifold there is a sign `σ` of framed
links which, on the framed links of class `a`, is invariant under isotopy, changes when a
crossing is smoothed, does not change when a trivial framed knot is added, and such that
`σ J * σ K` is the sign `Q` of `J ∪ K` for disjoint framed links `J`, `K` of class `a`. -/
theorem IsLinkingSign.exists_sign_of_isReferencePair [SigmaCompactSpace M]
    (h : IsLinkingSign o cl Q) (hE : Module.finrank ℝ E = 3)
    (hp : IsReferencePair cl Q c₁ c₂ a) :
    ∃ σ : FramedLink I M → ℤˣ,
      (∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = a → σ L = σ L') ∧
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → cl Lp = a →
        σ L0 = -σ Lp ∧ σ Li = -σ Lp) ∧
      (∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L = a → σ L' = σ L) ∧
      ∀ J K N : FramedLink I M, Disjoint (J : Set M) K →
        (N : Set M) = (J : Set M) ∪ (K : Set M) → cl J = a → cl K = a → σ J * σ K = Q N := by
  have hex : ∀ L : FramedLink I M, ∃ v : ℤˣ, cl L = a → IsSignValue Q c₁ c₂ L v := fun L => by
    by_cases hL : cl L = a
    · obtain ⟨v, hv⟩ := h.exists_isSignValue hE hp hL
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h' => absurd h' hL⟩
  choose σ hσ using hex
  refine ⟨σ, fun L L' hLL' hL => ?_, fun Lp L0 Li hL hLp => ?_, fun L L' hL hLa => ?_,
    fun J K N hJK hN hJ hK => h.isSignValue_mul hE hp hJK hN hJ hK (hσ J hJ) (hσ K hK)⟩
  · have hL' : cl L' = a := (h.cl_iso _ _ hLL').symm.trans hL
    exact h.isSignValue_unique hE hp hL' ((hσ L hL).of_isotopicB hLL') (hσ L' hL')
  · obtain ⟨h0, hi⟩ := h.isSignValue_skeinTriple hE hp hL hLp (hσ Lp hLp)
    obtain ⟨hcl0, hcli⟩ := h.cl_flip Lp L0 Li hL
    exact ⟨h.isSignValue_unique hE hp (hcl0.trans hLp) (hσ L0 (hcl0.trans hLp)) h0,
      h.isSignValue_unique hE hp (hcli.trans hLp) (hσ Li (hcli.trans hLp)) hi⟩
  · have hL' : cl L' = a := (h.cl_triv L L' hL).trans hLa
    exact h.isSignValue_unique hE hp hL' (hσ L' hL')
      (h.isSignValue_trivialUnion hE hp hL hLa (hσ L hLa))

/-! ### All classes -/

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- Making the bands of two families thinner commutes with putting the families together. -/
theorem thinBand_append {n' : ℕ} (w : ℝ) (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M) :
    thinBand w (Fin.append b b') = Fin.append (thinBand w b) (thinBand w b') := by
  funext i p
  induction i using Fin.addCases with
  | left i => simp [thinBand]
  | right j => simp [thinBand]

omit [T2Space M] [IsManifold I ∞ M] in
/-- The framed link swept out by two band families with disjoint sets is isotopic to the framed
link swept out by the thinner bands of the two families. -/
theorem FramedLink.isotopicB_thinBand_union {n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hd : Disjoint (bandSet b) (bandSet b')) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {X Y : FramedLink I M} (hX : (X : Set M) = bandSet b ∪ bandSet b')
    (hY : (Y : Set M) = bandSet (thinBand w b) ∪ bandSet (thinBand w b')) : X.IsotopicB Y :=
  (FramedLink.bandIsotopic_thinBand (hb.append hb' hd) hw hw1 (by rw [hX, bandSet_append])
    (by rw [hY, thinBand_append, bandSet_append])).isotopic

/-- **The reference pair of a framed knot.**  For a single band of class `a`, the two sub-bands
of quarter width about its levels `-1/2` and `1/2` are a reference pair of class `a`: they are
isotopic to the band, and together they sweep out a double. -/
theorem IsLinkingSign.isReferencePair_sides (h : IsLinkingSign o cl Q)
    {b : Fin 1 → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (ha : ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = a) :
    IsReferencePair cl Q (fun i p => b i (widthAffine (-1 / 2) (1 / 4) p))
      (fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) a := by
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hz₁ : |(-1 / 2 : ℝ)| + 1 / 4 ≤ 1 := by rw [abs_of_neg (by norm_num)]; norm_num
  have hz₂ : |(1 / 2 : ℝ)| + 1 / 4 ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hs₁ := hb.comp_widthAffine hr hz₁
  have hs₂ := hb.comp_widthAffine hr hz₂
  have hdd := hb.disjoint_bandSet_sides
  have hcl₁ : ∀ C : FramedLink I M,
      (C : Set M) = bandSet (fun i p => b i (widthAffine (-1 / 2) (1 / 4) p)) → cl C = a :=
    fun C hC => by
      rw [← ha ⟨_, 1, b, hb, rfl⟩ rfl]
      exact (h.cl_iso _ _ (FramedLink.isotopicB_subBand hb hr hz₁ rfl hC)).symm
  have hcl₂ : ∀ C : FramedLink I M,
      (C : Set M) = bandSet (fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) → cl C = a :=
    fun C hC => by
      rw [← ha ⟨_, 1, b, hb, rfl⟩ rfl]
      exact (h.cl_iso _ _ (FramedLink.isotopicB_subBand hb hr hz₂ rfl hC)).symm
  refine ⟨hs₁, hs₂, hdd, hcl₁, hcl₂, fun w hw hw1 D hD => ?_⟩
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : FramedLink I M,
      (D₀ : Set M) = bandSet (fun i p => b i (widthAffine (-1 / 2) (1 / 4) p)) ∪
        bandSet (fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) :=
    ⟨(⟨_, 1, _, hs₁, rfl⟩ : FramedLink I M).union ⟨_, 1, _, hs₂, rfl⟩, FramedLink.coe_union hdd⟩
  have hclD₀ : cl D₀ = 1 := by
    rw [h.cl_union ⟨_, 1, _, hs₁, rfl⟩ ⟨_, 1, _, hs₂, rfl⟩ D₀ hdd hD₀, hcl₁ _ rfl, hcl₂ _ rfl,
      h.mul_self]
  rw [← h.Q_double 1 b hb D₀ hD₀ hclD₀]
  exact (h.Q_iso D₀ D (FramedLink.isotopicB_thinBand_union hs₁ hs₂ hdd hw hw1 hD₀ hD)
    hclD₀).symm

/-- A *class sign* of a linking sign: a sign of framed links which is invariant under isotopy,
changes when a crossing is smoothed, does not change when a trivial framed knot is added, and
whose product on two disjoint framed links of the same class is the sign `Q` of their union. -/
structure IsClassSign (o : Manifold.Orientation I M) (cl : FramedLink I M → V)
    (Q : FramedLink I M → ℤˣ) (s₀ : FramedLink I M → ℤˣ) : Prop where
  /-- Isotopic framed links have the same sign. -/
  iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → s₀ L = s₀ L'
  /-- The sign changes when a crossing is smoothed. -/
  flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
    s₀ L0 = -s₀ Lp ∧ s₀ Li = -s₀ Lp
  /-- A trivial framed knot does not change the sign. -/
  triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s₀ L' = s₀ L
  /-- The product of the signs of disjoint framed links of the same class. -/
  mul : ∀ J K N : FramedLink I M, Disjoint (J : Set M) K →
    (N : Set M) = (J : Set M) ∪ (K : Set M) → cl J = cl K → s₀ J * s₀ K = Q N

variable {s₀ : FramedLink I M → ℤˣ}

/-- **A class sign exists.**  For a linking sign on an oriented Hausdorff sigma-compact
three-manifold in which every class is the class of a framed knot, the signs of the framed links
of the single classes, taken with respect to the reference pair of a framed knot of each class,
form a class sign. -/
theorem IsLinkingSign.exists_isClassSign [SigmaCompactSpace M] (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3)
    (hknot : ∀ v : V, ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = v) :
    ∃ s₀ : FramedLink I M → ℤˣ, IsClassSign o cl Q s₀ := by
  have hex : ∀ a : V, ∃ σ : FramedLink I M → ℤˣ,
      (∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = a → σ L = σ L') ∧
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → cl Lp = a →
        σ L0 = -σ Lp ∧ σ Li = -σ Lp) ∧
      (∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L = a → σ L' = σ L) ∧
      ∀ J K N : FramedLink I M, Disjoint (J : Set M) K →
        (N : Set M) = (J : Set M) ∪ (K : Set M) → cl J = a → cl K = a →
        σ J * σ K = Q N := fun a => by
    obtain ⟨b, hb, hba⟩ := hknot a
    exact h.exists_sign_of_isReferencePair hE (h.isReferencePair_sides hb hba)
  choose σ hσi hσf hσt hσm using hex
  refine ⟨fun L => σ (cl L) L, fun L L' hLL' => ?_, fun Lp L0 Li hL => ?_, fun L L' hL => ?_,
    fun J K N hJK hN hcl => ?_⟩
  · show σ (cl L) L = σ (cl L') L'
    rw [← h.cl_iso L L' hLL']
    exact hσi _ L L' hLL' rfl
  · obtain ⟨h0, hi⟩ := h.cl_flip Lp L0 Li hL
    show σ (cl L0) L0 = -σ (cl Lp) Lp ∧ σ (cl Li) Li = -σ (cl Lp) Lp
    rw [h0, hi]
    exact hσf _ Lp L0 Li hL rfl
  · show σ (cl L') L' = σ (cl L) L
    rw [h.cl_triv L L' hL]
    exact hσt _ L L' hL rfl
  · show σ (cl J) J * σ (cl K) K = Q N
    rw [← hcl]
    exact hσm _ J K N hJK hN rfl hcl.symm

/-- **General position beside two bands.**  Let `c₁`, `c₂` be single bands of an oriented
Hausdorff three-manifold which sweep out disjoint sets, and `x` a band family.  There are a band
family `x'` and a width `w` such that the bands of `x'` miss the bands of width `w` about the
cores of `c₁` and `c₂`, and for every sub-family of `x` and the corresponding sub-family of `x'`
the framed links swept out are isotopic. -/
theorem IsBandFamily.exists_isotopicB_disjoint_thinBand (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hc₁ : IsBandFamily I c₁) (hc₂ : IsBandFamily I c₂)
    (hd : Disjoint (bandSet c₁) (bandSet c₂)) {x : Fin n → ℝ × ℝ → M} (hx : IsBandFamily I x) :
    ∃ (x' : Fin n → ℝ × ℝ → M) (w : ℝ), IsBandFamily I x' ∧ 0 < w ∧ w ≤ 1 ∧
      Disjoint (bandSet x') (bandSet (Skein.thinBand w c₁)) ∧
      Disjoint (bandSet x') (bandSet (Skein.thinBand w c₂)) ∧
      ∀ (k : ℕ) (ι : Fin k → Fin n), Injective ι → ∀ X Y : FramedLink I M,
        (X : Set M) = bandSet (fun j => x (ι j)) → (Y : Set M) = bandSet (fun j => x' (ι j)) →
        X.IsotopicB Y := by
  obtain ⟨x', hx', hx'c, hiso⟩ := hx.exists_isotopicB_compl_circles hE
    (hc₁.isTubedCircle_core o hE) (hc₂.isTubedCircle_core o hE) (disjoint_range_core hd)
  have hcl : IsClosed (bandSet x') :=
    FramedLink.isClosed_coe (⟨_, n, x', hx', rfl⟩ : FramedLink I M)
  obtain ⟨w₁, hw₁, hw₁1, h₁⟩ := exists_pos_forall_disjoint_thinBand hc₁ hcl
    (notMem_of_disjoint_referenceCores_left hx'c)
  obtain ⟨w₂, hw₂, -, h₂⟩ := exists_pos_forall_disjoint_thinBand hc₂ hcl
    (notMem_of_disjoint_referenceCores_right hx'c)
  exact ⟨x', min w₁ w₂, hx', lt_min hw₁ hw₂, (min_le_left _ _).trans hw₁1,
    h₁ _ (lt_min hw₁ hw₂) (min_le_left _ _), h₂ _ (lt_min hw₁ hw₂) (min_le_right _ _), hiso⟩

/-- **Disjoint framed knots of given classes.**  For a linking sign in which every class is the
class of a framed knot, any two classes are the classes of two single bands which sweep out
disjoint sets. -/
theorem IsLinkingSign.exists_disjoint_bands (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3)
    (hknot : ∀ v : V, ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = v) (a a' : V) :
    ∃ p p' : Fin 1 → ℝ × ℝ → M, IsBandFamily I p ∧ IsBandFamily I p' ∧
      Disjoint (bandSet p) (bandSet p') ∧
      (∀ R : FramedLink I M, (R : Set M) = bandSet p → cl R = a) ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet p' → cl R = a' := by
  obtain ⟨b, hb, hba⟩ := hknot a
  obtain ⟨q, hq, hqa⟩ := hknot a'
  have hp := h.isReferencePair_sides hb hba
  obtain ⟨q', w, hq', hw, hw1, hd₁, -, hiso⟩ :=
    IsBandFamily.exists_isotopicB_disjoint_thinBand o hE hp.band₁ hp.band₂ hp.disjoint hq
  refine ⟨_, q', hp.band₁.thinBand hw hw1, hq', hd₁.symm,
    fun R hR => h.cl_thinBand hp.band₁ hp.cl₁ hw hw1 hR, fun R hR => ?_⟩
  rw [← hqa ⟨_, 1, q, hq, rfl⟩ rfl]
  exact (h.cl_iso _ _ (hiso 1 id injective_id _ R rfl hR)).symm

/-- **Disjoint framed links of given classes.**  For a linking sign in which every class is the
class of a framed knot, any three classes are the classes of three pairwise disjoint framed
links. -/
theorem IsLinkingSign.exists_disjoint_links (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3)
    (hknot : ∀ v : V, ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = v) (a b c : V) :
    ∃ L₁ L₂ L₃ : FramedLink I M, Disjoint (L₁ : Set M) L₂ ∧ Disjoint (L₁ : Set M) L₃ ∧
      Disjoint (L₂ : Set M) L₃ ∧ cl L₁ = a ∧ cl L₂ = b ∧ cl L₃ = c := by
  obtain ⟨p, p', hp, hp', hd, hpa, hpb⟩ := h.exists_disjoint_bands hE hknot a b
  obtain ⟨q, hq, hqc⟩ := hknot c
  obtain ⟨q', w, hq', hw, hw1, hd₁, hd₂, hiso⟩ :=
    IsBandFamily.exists_isotopicB_disjoint_thinBand o hE hp hp' hd hq
  refine ⟨⟨_, 1, _, hp.thinBand hw hw1, rfl⟩, ⟨_, 1, _, hp'.thinBand hw hw1, rfl⟩,
    ⟨_, 1, q', hq', rfl⟩,
    hd.mono (bandSet_thinBand_subset p hw hw1) (bandSet_thinBand_subset p' hw hw1),
    hd₁.symm, hd₂.symm, h.cl_thinBand hp hpa hw hw1 rfl, h.cl_thinBand hp' hpb hw hw1 rfl, ?_⟩
  rw [← hqc ⟨_, 1, q, hq, rfl⟩ rfl]
  exact (h.cl_iso _ _ (hiso 1 id injective_id _ _ rfl rfl)).symm

/-- **The defect of a class sign on disjoint pairs.**  Let `L`, `L'`, `N`, `N'` be pairwise
disjoint framed links such that `L` and `N` have the same class and `L'` and `N'` have the same
class.  Then a class sign `s₀` has the same defect on the two pairs:
`s₀ (L ∪ L') * s₀ L * s₀ L' = s₀ (N ∪ N') * s₀ N * s₀ N'`. -/
theorem IsClassSign.defect_eq_of_disjoint (hs : IsClassSign o cl Q s₀)
    (h : IsLinkingSign o cl Q) {L L' N N' U U' : FramedLink I M}
    (dL : Disjoint (L : Set M) L') (dN : Disjoint (N : Set M) N')
    (d₁ : Disjoint (L : Set M) N) (d₂ : Disjoint (L : Set M) N')
    (d₃ : Disjoint (L' : Set M) N) (d₄ : Disjoint (L' : Set M) N')
    (hU : (U : Set M) = (L : Set M) ∪ (L' : Set M))
    (hU' : (U' : Set M) = (N : Set M) ∪ (N' : Set M)) (hcl : cl L = cl N)
    (hcl' : cl L' = cl N') : s₀ U * s₀ L * s₀ L' = s₀ U' * s₀ N * s₀ N' := by
  have dA : Disjoint ((L.union N : FramedLink I M) : Set M) (L'.union N' : FramedLink I M) := by
    rw [FramedLink.coe_union d₁, FramedLink.coe_union d₄, Set.disjoint_union_left,
      Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨dL, d₂⟩, d₃.symm, dN⟩
  have dU : Disjoint (U : Set M) U' := by
    rw [hU, hU', Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨d₁, d₂⟩, d₃, d₄⟩
  have e₁ := hs.mul L N (L.union N) d₁ (FramedLink.coe_union d₁) hcl
  have e₂ := hs.mul L' N' (L'.union N') d₄ (FramedLink.coe_union d₄) hcl'
  have e₃ := hs.mul U U' ((L.union N).union (L'.union N')) dU
    (by rw [FramedLink.coe_union dA, FramedLink.coe_union d₁, FramedLink.coe_union d₄, hU, hU',
      Set.union_union_union_comm])
    (by rw [h.cl_union L L' U dL hU, h.cl_union N N' U' dN hU', hcl, hcl'])
  have e₄ := h.Q_union (L.union N) (L'.union N') _ dA (FramedLink.coe_union dA)
    (by rw [h.cl_union L N _ d₁ (FramedLink.coe_union d₁), hcl, h.mul_self])
    (by rw [h.cl_union L' N' _ d₄ (FramedLink.coe_union d₄), hcl', h.mul_self])
  rw [e₄, ← e₁, ← e₂] at e₃
  have key : ∀ x y p q p' q' : ℤˣ, x * y = p * q * (p' * q') → x * p * p' = y * q * q' := by
    decide
  exact key _ _ _ _ _ _ e₃

/-- **The defect of a class sign is the defect of a pair of framed knots.**  Let `L`, `L'` be
disjoint framed links and `p`, `p'` single bands which sweep out disjoint sets, of the classes
of `L` and of `L'`.  Then a class sign has the same defect on the pair `L`, `L'` and on the pair
of framed knots swept out by `p` and `p'`: the first pair is moved off the cores of the two
bands, the bands are made thin, and the two pairs are then disjoint. -/
theorem IsClassSign.defect_eq_bands (hs : IsClassSign o cl Q s₀) (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3) {p p' : Fin 1 → ℝ × ℝ → M} (hp : IsBandFamily I p)
    (hp' : IsBandFamily I p') (hd : Disjoint (bandSet p) (bandSet p'))
    {L L' U P P' PP : FramedLink I M} (dL : Disjoint (L : Set M) L')
    (hU : (U : Set M) = (L : Set M) ∪ (L' : Set M)) (hP : (P : Set M) = bandSet p)
    (hP' : (P' : Set M) = bandSet p') (hPP : (PP : Set M) = bandSet p ∪ bandSet p')
    (hcl : cl L = cl P) (hcl' : cl L' = cl P') :
    s₀ U * s₀ L * s₀ L' = s₀ PP * s₀ P * s₀ P' := by
  obtain ⟨n, bL, hbL, hLb⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet bL := hLb
  obtain ⟨n', bL', hbL', hL'b⟩ := L'.exists_bands
  have hL'b : (L' : Set M) = bandSet bL' := hL'b
  have hx : IsBandFamily I (Fin.append bL bL') :=
    hbL.append hbL' (by rw [← hLb, ← hL'b]; exact dL)
  obtain ⟨x', w, hx', hw, hw1, hd₁, hd₂, hiso⟩ :=
    IsBandFamily.exists_isotopicB_disjoint_thinBand o hE hp hp' hd hx
  obtain ⟨hxL, hxL', hdsplit, hsplit⟩ := hx'.split
  obtain ⟨L₁, hL₁⟩ : ∃ Y : FramedLink I M,
      (Y : Set M) = bandSet (fun j => x' (Fin.castAdd n' j)) := ⟨⟨_, n, _, hxL, rfl⟩, rfl⟩
  obtain ⟨L₁', hL₁'⟩ : ∃ Y : FramedLink I M,
      (Y : Set M) = bandSet (fun j => x' (Fin.natAdd n j)) := ⟨⟨_, n', _, hxL', rfl⟩, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ Y : FramedLink I M, (Y : Set M) = bandSet x' :=
    ⟨⟨_, _, _, hx', rfl⟩, rfl⟩
  obtain ⟨Pw, hPw⟩ : ∃ Y : FramedLink I M, (Y : Set M) = bandSet (thinBand w p) :=
    ⟨⟨_, 1, _, hp.thinBand hw hw1, rfl⟩, rfl⟩
  obtain ⟨Pw', hPw'⟩ : ∃ Y : FramedLink I M, (Y : Set M) = bandSet (thinBand w p') :=
    ⟨⟨_, 1, _, hp'.thinBand hw hw1, rfl⟩, rfl⟩
  have dPw : Disjoint (Pw : Set M) Pw' := by
    rw [hPw, hPw']
    exact hd.mono (bandSet_thinBand_subset p hw hw1) (bandSet_thinBand_subset p' hw hw1)
  have hLL₁ : L.IsotopicB L₁ := hiso n (Fin.castAdd n') (Fin.castAdd_injective n n') L L₁
    (by rw [hLb]; congr 1; funext j; exact (Fin.append_left bL bL' j).symm) hL₁
  have hLL₁' : L'.IsotopicB L₁' := hiso n' (Fin.natAdd n) (Fin.natAdd_injective n' n) L' L₁'
    (by rw [hL'b]; congr 1; funext j; exact (Fin.append_right bL bL' j).symm) hL₁'
  have hUU₁ : U.IsotopicB U₁ := hiso (n + n') id injective_id U U₁
    (by rw [hU, hLb, hL'b, ← bandSet_append]; rfl) hU₁
  have hPPw : P.IsotopicB Pw := (FramedLink.bandIsotopic_thinBand hp hw hw1 hP hPw).isotopic
  have hPPw' : P'.IsotopicB Pw' :=
    (FramedLink.bandIsotopic_thinBand hp' hw hw1 hP' hPw').isotopic
  have hPPPw : PP.IsotopicB (Pw.union Pw') := FramedLink.isotopicB_thinBand_union hp hp' hd hw
    hw1 hPP (by rw [FramedLink.coe_union dPw, hPw, hPw'])
  have hsub : (L₁ : Set M) ⊆ bandSet x' := by
    rw [hL₁, hsplit]
    exact subset_union_left
  have hsub' : (L₁' : Set M) ⊆ bandSet x' := by
    rw [hL₁', hsplit]
    exact subset_union_right
  have key := hs.defect_eq_of_disjoint h (L := L₁) (L' := L₁') (N := Pw) (N' := Pw') (U := U₁)
    (U' := Pw.union Pw') (by rw [hL₁, hL₁']; exact hdsplit) dPw
    (by rw [hPw]; exact hd₁.mono_left hsub) (by rw [hPw']; exact hd₂.mono_left hsub)
    (by rw [hPw]; exact hd₁.mono_left hsub') (by rw [hPw']; exact hd₂.mono_left hsub')
    (by rw [hU₁, hL₁, hL₁', hsplit]) (FramedLink.coe_union dPw)
    ((h.cl_iso _ _ hLL₁).symm.trans (hcl.trans (h.cl_iso _ _ hPPw)))
    ((h.cl_iso _ _ hLL₁').symm.trans (hcl'.trans (h.cl_iso _ _ hPPw')))
  rw [← hs.iso _ _ hLL₁, ← hs.iso _ _ hLL₁', ← hs.iso _ _ hUU₁, ← hs.iso _ _ hPPw,
    ← hs.iso _ _ hPPw', ← hs.iso _ _ hPPPw] at key
  exact key

/-- **The defect of a class sign depends only on the classes.**  For a class sign `s₀` of a
linking sign in which every class is the class of a framed knot there is a function `d` of two
classes such that `s₀ (L ∪ L') * s₀ L * s₀ L' = d (cl L) (cl L')` for all disjoint framed links
`L`, `L'`. -/
theorem IsClassSign.exists_defect (hs : IsClassSign o cl Q s₀) (h : IsLinkingSign o cl Q)
    (hE : Module.finrank ℝ E = 3)
    (hknot : ∀ v : V, ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = v) :
    ∃ d : V → V → ℤˣ, ∀ L L' U : FramedLink I M, Disjoint (L : Set M) L' →
      (U : Set M) = (L : Set M) ∪ (L' : Set M) → s₀ U * s₀ L * s₀ L' = d (cl L) (cl L') := by
  choose p p' hp hp' hd hpa hpa' using h.exists_disjoint_bands hE hknot
  refine ⟨fun a a' => s₀ ((⟨_, 1, _, hp a a', rfl⟩ : FramedLink I M).union
    ⟨_, 1, _, hp' a a', rfl⟩) * s₀ ⟨_, 1, _, hp a a', rfl⟩ * s₀ ⟨_, 1, _, hp' a a', rfl⟩,
    fun L L' U dL hU => ?_⟩
  exact hs.defect_eq_bands h hE (hp _ _) (hp' _ _) (hd _ _) dL hU rfl rfl
    (FramedLink.coe_union (hd _ _)) (hpa _ _ _ rfl).symm (hpa' _ _ _ rfl).symm

/-- **A sign of framed links from a linking sign.**  Let `M` be an oriented Hausdorff
sigma-compact three-manifold, `cl` a class of framed links with values in a commutative group of
exponent two which is invariant under isotopy, under the smoothing of a crossing and under the
addition of a trivial framed knot, multiplicative for disjoint unions, and such that every class
is the class of a framed knot.  Let `Q` be a sign of framed links which, on the framed links of
class `1`, is invariant under isotopy, changes when a crossing is smoothed, does not change when
a trivial framed knot is added and is multiplicative for disjoint unions, and which is `1` on
the doubles of class `1`: the framed links swept out by the sub-bands of quarter width about the
levels `-1/2` and `1/2` of the bands of a band family.  Then there is a sign `s` of all framed
links which is invariant under isotopy, changes when a crossing is smoothed, does not change
when a trivial framed knot is added and is multiplicative for disjoint unions. -/
theorem exists_sign_of_linkingSign [SigmaCompactSpace M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {V : Type*} [CommGroup V] (hV : ∀ v : V, v * v = 1)
    (cl : FramedLink I M → V)
    (hcl_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = cl L')
    (hcl_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      cl L0 = cl Lp ∧ cl Li = cl Lp)
    (hcl_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L' = cl L)
    (hcl_union : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → cl L'' = cl L * cl L')
    (hcl_knot : ∀ v : V, ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → cl R = v)
    (Q : FramedLink I M → ℤˣ)
    (hQ_iso : ∀ L L' : FramedLink I M, L.IsotopicB L' → cl L = 1 → Q L = Q L')
    (hQ_flip : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → cl Lp = 1 →
      Q L0 = -Q Lp ∧ Q Li = -Q Lp)
    (hQ_triv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → cl L = 1 → Q L' = Q L)
    (hQ_union : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
      (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → cl L = 1 → cl L' = 1 →
      Q L'' = Q L * Q L')
    (hQ_double : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b →
      ∀ D : FramedLink I M,
        (D : Set M) = bandSet (fun i p => b i (widthAffine (-1 / 2) (1 / 4) p)) ∪
          bandSet (fun i p => b i (widthAffine (1 / 2) (1 / 4) p)) → cl D = 1 → Q D = 1) :
    ∃ s : FramedLink I M → ℤˣ,
      (∀ L L' : FramedLink I M, L.IsotopicB L' → s L = s L') ∧
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → s L0 = -s Lp ∧ s Li = -s Lp) ∧
      (∀ L L' : FramedLink I M, IsTrivialUnion o L L' → s L' = s L) ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) L' →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → s L'' = s L * s L' := by
  have h : IsLinkingSign o cl Q :=
    ⟨hV, hcl_iso, hcl_flip, hcl_triv, hcl_union, hQ_iso, hQ_flip, hQ_triv, hQ_union, hQ_double⟩
  obtain ⟨s₀, hs⟩ := h.exists_isClassSign hE hcl_knot
  obtain ⟨d, hd⟩ := hs.exists_defect h hE hcl_knot
  have hempty : cl (∅ : FramedLink I M) = 1 := by
    have h1 := hcl_union ∅ ∅ ∅ (by simp) (by simp)
    exact left_eq_mul.1 h1
  -- the defect is symmetric, a cocycle, and constant on the diagonal
  have hsymm : ∀ a b : V, d a b = d b a := fun a b => by
    obtain ⟨L₁, L₂, -, d₁₂, -, -, rfl, rfl, -⟩ := h.exists_disjoint_links hE hcl_knot a b 1
    rw [← hd L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂),
      ← hd L₂ L₁ (L₁.union L₂) d₁₂.symm (by rw [FramedLink.coe_union d₁₂, Set.union_comm]),
      mul_right_comm]
  have hdiag : ∀ a : V, d a a = s₀ ∅ := fun a => by
    obtain ⟨L₁, L₂, -, d₁₂, -, -, rfl, h₂, -⟩ := h.exists_disjoint_links hE hcl_knot a a 1
    have e₁ := hd L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂)
    rw [h₂] at e₁
    have e₂ := hs.mul L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂) h₂.symm
    have e₃ := hs.mul (L₁.union L₂) ∅ (L₁.union L₂) (by simp) (by simp)
      (by rw [hempty, hcl_union L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂), h₂, hV])
    rw [← e₁]
    have key : ∀ x l l' u q : ℤˣ, l * l' = q → x * u = q → x * l * l' = u := by decide
    exact key _ _ _ _ _ e₂ e₃
  have hcoc : ∀ a b c : V, d a b * d (a * b) c = d b c * d a (b * c) := fun a b c => by
    obtain ⟨L₁, L₂, L₃, d₁₂, d₁₃, d₂₃, rfl, rfl, rfl⟩ :=
      h.exists_disjoint_links hE hcl_knot a b c
    have dU : Disjoint ((L₁.union L₂ : FramedLink I M) : Set M) L₃ := by
      rw [FramedLink.coe_union d₁₂, Set.disjoint_union_left]
      exact ⟨d₁₃, d₂₃⟩
    have dU' : Disjoint (L₁ : Set M) (L₂.union L₃ : FramedLink I M) := by
      rw [FramedLink.coe_union d₂₃, Set.disjoint_union_right]
      exact ⟨d₁₂, d₁₃⟩
    have e₁ := hd L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂)
    have e₂ := hd (L₁.union L₂) L₃ _ dU (FramedLink.coe_union dU)
    have e₃ := hd L₂ L₃ _ d₂₃ (FramedLink.coe_union d₂₃)
    have e₄ := hd L₁ (L₂.union L₃) ((L₁.union L₂).union L₃) dU'
      (by rw [FramedLink.coe_union dU, FramedLink.coe_union d₁₂, FramedLink.coe_union d₂₃,
        Set.union_assoc])
    rw [hcl_union L₁ L₂ _ d₁₂ (FramedLink.coe_union d₁₂)] at e₂
    rw [hcl_union L₂ L₃ _ d₂₃ (FramedLink.coe_union d₂₃)] at e₄
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    have key : ∀ x l₁ l₂ y l₃ z : ℤˣ,
        x * l₁ * l₂ * (y * x * l₃) = z * l₂ * l₃ * (y * l₁ * z) := by decide
    exact key _ _ _ _ _ _
  obtain ⟨η, -, hη⟩ := CommGroup.exists_eq_mul_mul_of_symmetric_cocycle hV
    (fun a b => s₀ ∅ * d a b) (fun a b => by rw [hsymm])
    (fun a b c => by rw [mul_mul_mul_comm, hcoc, mul_mul_mul_comm])
    (fun a => by rw [hdiag, Int.units_mul_self])
  refine ⟨fun L => s₀ ∅ * η (cl L) * s₀ L, fun L L' hLL' => ?_, fun Lp L0 Li hL => ?_,
    fun L L' hL => ?_, fun L L' L'' hdis hL'' => ?_⟩
  · show s₀ ∅ * η (cl L) * s₀ L = s₀ ∅ * η (cl L') * s₀ L'
    rw [hcl_iso L L' hLL', hs.iso L L' hLL']
  · obtain ⟨h0, hi⟩ := hcl_flip Lp L0 Li hL
    obtain ⟨h0', hi'⟩ := hs.flip Lp L0 Li hL
    show s₀ ∅ * η (cl L0) * s₀ L0 = -(s₀ ∅ * η (cl Lp) * s₀ Lp) ∧
      s₀ ∅ * η (cl Li) * s₀ Li = -(s₀ ∅ * η (cl Lp) * s₀ Lp)
    rw [h0, hi, h0', hi', mul_neg]
    exact ⟨rfl, rfl⟩
  · show s₀ ∅ * η (cl L') * s₀ L' = s₀ ∅ * η (cl L) * s₀ L
    rw [hcl_triv L L' hL, hs.triv L L' hL]
  · have h1 := hd L L' L'' hdis hL''
    have h2 := hη (cl L) (cl L')
    show s₀ ∅ * η (cl L'') * s₀ L'' = s₀ ∅ * η (cl L) * s₀ L * (s₀ ∅ * η (cl L') * s₀ L')
    rw [hcl_union L L' L'' hdis hL'']
    rw [← h1] at h2
    have key : ∀ u e e' e'' x x' x'' : ℤˣ, u * (x'' * x * x') = e * e' * e'' →
        u * e'' * x'' = u * e * x * (u * e' * x') := by decide
    exact key _ _ _ _ _ _ _ h2

end Skein
