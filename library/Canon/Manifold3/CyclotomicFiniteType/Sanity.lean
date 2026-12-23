/-
Tests for cyclotomic finite type invariants of oriented connected 3-manifolds.
-/
import Canon.Manifold3.CyclotomicFiniteType
import Canon.Manifold.OrientedManifold.Sanity
import Canon.Manifold3.FiniteType.Sanity
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSphere
import Canon.Lemmas.Manifold3.OrientedSurgeryCountable

/-!
# Tests for cyclotomic finite type invariants of oriented connected 3-manifolds

* The set `𝓜`: orientation-preserving diffeomorphism is an equivalence relation on the connected
  oriented 3-manifolds, two of them have the same class exactly when they are related, and every
  element is a class; the closed manifolds up to orientation-preserving diffeomorphism, and
  among them the integral homology spheres, sit inside `𝓜`; Euclidean space is an element of
  `𝓜` which is not compact, so its class is not the class of the 3-sphere.
* Alternating sums: the alternating sum of a link with framings `1 / m i` exists exactly when the
  manifold is connected and the tube preserves orientation, and it is unique; for the link
  without components it is the class of the manifold; for a knot it is the class of the manifold
  minus the class of the surgered manifold; for the great circle of the 3-sphere with any
  framing `1 / m` it is zero; for the trefoil with framing `1 / m`, `m ≡ 1` modulo `5`, it is
  the class of the 3-sphere minus another class; the coefficients of the alternating sum of a
  link with at least one component add up to zero; with the framings `1 / 0` the alternating sum
  of such a link is zero; the surgery with framing `1 / ε`, `ε = ±1`, is the surgery on the knot
  framed by the parallel with `ε` more twists; the alternating sum of a link in a compact
  manifold is an alternating sum of classes of closed manifolds.
* Admissible surgery data: for a knot they are a zero-framed tube and a non-zero integer; the
  trefoil with its zero-framed tube and the Borromean rings have them; the great circle with its
  tube with `k` twists has them only for `k = 0`, and the Hopf link has none; a surgery on a knot
  of the 3-sphere with admissible data gives an integral homology sphere, so the alternating sum
  of such a knot is the class of the 3-sphere minus the class of a homology sphere, while the
  surgery along the tube with `-1` twists of the great circle does not give one.
* The subgroups `F_d`: the alternating sum of a null-homologous knot with framing `1 / m` lies
  in `F_d` for the function `d` with the one non-zero value `d |m| = 1`; so do the generators of
  the first term of the filtration of Ohtsuki, for `d 1 = 1`; `F_0` is the whole group; for
  `d ≠ 0` the subgroup `F_d` lies in the kernel of the augmentation, so it contains no basis
  element; the subgroup for one component of framing `±1 / n` is not zero for
  `n = 1, 4, 6, 9, …`.
* Maps of cyclotomic finite type: a map is one exactly when, for some `d`, it kills the
  alternating sums of all admissible surgery data counted by `d`; the zero map and the
  augmentation are; so is every map that does not see surgeries with framings `1 / m`, for
  instance a map with the value `1` on the compact manifolds, as the 3-sphere, and `0` on the
  others, as Euclidean space;
  composition with a homomorphism keeps the property; a map that vanishes on `F_d` for one
  component of framing `±1 / n` takes the same value on a manifold and on the result of a
  surgery with framing `1 / n` or `-1 / n` on a null-homologous knot; only the zero map
  vanishes on `F_0`; the coefficient of the class of the 3-sphere and the identity do not
  vanish on the subgroup for one component of framing `±1 / n`, `n = 1, 4, 6, 9, …`.

That a given map is of cyclotomic finite type for no `d` at all needs a non-zero element in every
subgroup `F_d`, which the sources obtain from the invariant of Le, Murakami and Ohtsuki; the
tests give the failures level by level.
-/

namespace Manifold3.CyclotomicFiniteTypeSanity

open scoped Manifold ContDiff

open IsCyclotomicFiniteType

/-! ### The set of oriented connected 3-manifolds -/

/-- Orientation-preserving diffeomorphism is an equivalence relation on the connected oriented
3-manifolds. -/
theorem diffeomorphic_equivalence :
    Equivalence fun M N : {M : Manifold.OrientedManifold.{0} (𝓡 3) // ConnectedSpace M.carrier} =>
      M.1.orientation.Diffeomorphic N.1.orientation where
  refl M := ⟨Diffeomorph.refl _ _ _, M.1.orientation.preserves_diffeomorph_refl⟩
  symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩
  trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Two connected oriented 3-manifolds have the same class in `𝓜` exactly when some
orientation-preserving diffeomorphism carries one to the other. -/
theorem mk_eq_mk_iff (M N : Manifold.OrientedManifold.{0} (𝓡 3)) (h : ConnectedSpace M.carrier)
    (h' : ConnectedSpace N.carrier) :
    ManifoldClass.mk M h = ManifoldClass.mk N h' ↔ M.orientation.Diffeomorphic N.orientation :=
  ⟨fun e => diffeomorphic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact e), fun e => Quot.sound e⟩

/-- Every element of `𝓜` is the class of a connected oriented 3-manifold. -/
theorem exists_mk_eq (x : ManifoldClass) :
    ∃ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (h : ConnectedSpace M.carrier),
      ManifoldClass.mk M h = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- Example. A connected oriented 3-manifold has the class of the 3-sphere exactly when some
orientation-preserving diffeomorphism carries the 3-sphere to it. -/
theorem mk_sphere_eq_iff (M : Manifold.OrientedManifold.{0} (𝓡 3)) (h : ConnectedSpace M.carrier) :
    ManifoldClass.mk orientedSphere connectedSpace_orientedSphere = ManifoldClass.mk M h ↔
      (Manifold.sphereOrientation 3).Diffeomorphic M.orientation :=
  mk_eq_mk_iff orientedSphere M _ h

/-- Link with the closed oriented 3-manifolds (`BordismB.ClosedOrientedManifold`), the compact
members of `𝓜`: two connected closed oriented 3-manifolds have the same class in `𝓜` exactly
when some orientation-preserving diffeomorphism carries one to the other. -/
theorem mk_ofClosed_eq_iff (M N : BordismB.ClosedOrientedManifold 3)
    (h : ConnectedSpace M.carrier) (h' : ConnectedSpace N.carrier) :
    ManifoldClass.mk (Manifold.OrientedManifold.ofClosed M) h =
        ManifoldClass.mk (Manifold.OrientedManifold.ofClosed N) h' ↔
      M.orientation.Diffeomorphic N.orientation :=
  mk_eq_mk_iff _ _ h h'

/-- Link with the set of integral homology spheres (`Manifold3.HomologySphereClass`), which sits
inside `𝓜`: two integral homology spheres have the same class in `𝓜` exactly when they have the
same class in the set of homology spheres. -/
theorem mk_ofClosed_eq_iff_homologySphereClass (M N : BordismB.ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : IsIntegralHomologySphere (𝓡 3) N.carrier) :
    ManifoldClass.mk (Manifold.OrientedManifold.ofClosed M) hM.2.2.2.2.1 =
        ManifoldClass.mk (Manifold.OrientedManifold.ofClosed N) hN.2.2.2.2.1 ↔
      HomologySphereClass.mk M hM = HomologySphereClass.mk N hN := by
  rw [mk_ofClosed_eq_iff]
  have heq : Equivalence fun M N : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier} => M.1.orientation.Diffeomorphic N.1.orientation :=
    ⟨fun M => ⟨Diffeomorph.refl _ _ _, M.1.orientation.preserves_diffeomorph_refl⟩,
      fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩,
      fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩⟩
  exact ⟨fun e => Quot.sound e, fun e => heq.eqvGen_iff.1 (Quot.eqvGen_exact e)⟩

/-- Example of a manifold which is not compact. Euclidean space `ℝ³` is a connected oriented
3-manifold, and its class in `𝓜` is not the class of the 3-sphere. -/
theorem mk_euclidean_ne_mk_sphere :
    ManifoldClass.mk (Manifold.OrientedManifold.euclidean 3)
        (inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 3)))) ≠
      ManifoldClass.mk orientedSphere connectedSpace_orientedSphere := by
  intro e
  obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 e
  have hs : CompactSpace orientedSphere.carrier :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hc : CompactSpace (EuclideanSpace ℝ (Fin 3)) := f.toHomeomorph.symm.compactSpace
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) hc.isCompact_univ

/-! ### Alternating sums -/

section Surgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A Dehn surgery does not change connectedness: the new manifold is connected exactly when
the old one is. -/
theorem connectedSpace_iff_of_isOrientedDehnSurgery {k : ℕ} {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y k} {T : Knot.Tube L} {p q : Fin k → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    ConnectedSpace Y ↔ ConnectedSpace N := by
  have hpre := Clasper.preconnectedSpace_iff_of_isOrientedDehnSurgery h
  obtain ⟨-, -, e, g, r, s, -, -, -, -, -, hcov, -, -⟩ := h
  constructor
  · intro hY
    have := hpre.1 inferInstance
    obtain ⟨y⟩ := hY.toNonempty
    by_cases hy : y ∈ L.complement
    · exact { toNonempty := ⟨e ⟨y, hy⟩⟩ }
    · rw [Knot.Link.mem_complement] at hy
      push Not at hy
      obtain ⟨i, -⟩ := hy
      exact { toNonempty := ⟨g i (0, 0)⟩ }
  · intro hN
    have := hpre.2 inferInstance
    obtain ⟨z⟩ := hN.toNonempty
    have hz : z ∈ Set.range e ∪ ⋃ i, Set.range (g i) := hcov ▸ Set.mem_univ z
    rcases hz with ⟨y, -⟩ | hz
    · exact { toNonempty := ⟨y.1⟩ }
    · obtain ⟨i, -⟩ := Set.mem_iUnion.1 hz
      exact { toNonempty := ⟨T i (0, 0)⟩ }

/-- A Dehn surgery does not change compactness: the new manifold is compact exactly when the old
one is, since the surgery can be undone by a surgery. -/
theorem compactSpace_iff_of_isOrientedDehnSurgery {k : ℕ} {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y k} {T : Knot.Tube L} {p q : Fin k → ℤ}
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsOrientedDehnSurgery oY T p q oN) :
    CompactSpace Y ↔ CompactSpace N := by
  constructor
  · intro _
    exact OrientedSurgerySanity.compactSpace_of_isOrientedDehnSurgery h
  · intro _
    have : T2Space N := h.1
    obtain ⟨K, T', p', -, h'⟩ := OrientedSurgerySanity.exists_dual_surgery h
    exact OrientedSurgerySanity.compactSpace_of_isOrientedDehnSurgery h'

end Surgery

section Brackets

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {k : ℕ} {L : Knot.Link (𝓡 3) M.carrier k}

/-- The alternating sum of a link with framings `1 / m i` is unique: it does not depend on the
manifolds taken as results of the surgeries along the sublinks. -/
theorem isBracket_unique (T : Knot.Tube L) (m : Fin k → ℤ)
    {x y : ManifoldClass →₀ ℤ} (hx : IsBracket T m x)
    (hy : IsBracket T m y) : x = y := by
  obtain ⟨W, hW, hS, rfl⟩ := hx
  obtain ⟨W', hW', hS', rfl⟩ := hy
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(mk_eq_mk_iff (W s) (W' s) (hW s) (hW' s)).2
    (OrientedSurgerySanity.exists_diffeomorph_of_isOrientedDehnSurgery (hS s) (hS' s))]

/-- The alternating sum of a link with framings `1 / m i` exists exactly when the manifold is
connected and the tube preserves its orientation. -/
theorem exists_isBracket_iff (T : Knot.Tube L) (m : Fin k → ℤ) :
    (∃ x : ManifoldClass →₀ ℤ, IsBracket T m x) ↔
      ConnectedSpace M.carrier ∧ T.PreservesOrientation M.orientation := by
  constructor
  · rintro ⟨x, W, hW, hS, -⟩
    exact ⟨(connectedSpace_iff_of_isOrientedDehnSurgery (hS ∅)).2 (hW ∅), (hS ∅).2.1⟩
  · rintro ⟨hM, hT⟩
    have key : ∀ s : Finset (Fin k), ∃ W : Manifold.OrientedManifold.{0} (𝓡 3),
        IsOrientedDehnSurgery M.orientation T (fun _ => 1)
          (fun i => if i ∈ s then m i else 0) W.orientation := fun s =>
      exists_orientedManifold_isOrientedDehnSurgery M T hT fun i => isCoprime_one_left
    choose W hS using key
    exact ⟨_, W, fun s => (connectedSpace_iff_of_isOrientedDehnSurgery (hS s)).1 hM, hS, rfl⟩

/-- Link with the closed manifolds. Surgery keeps compactness, so the alternating sum of a link
in a compact manifold is an alternating sum of classes of closed oriented 3-manifolds
(`BordismB.ClosedOrientedManifold`), the manifolds of the filtration of Ohtsuki. -/
theorem exists_closed_of_isBracket [CompactSpace M.carrier] (T : Knot.Tube L)
    (m : Fin k → ℤ) {x : ManifoldClass →₀ ℤ} (hx : IsBracket T m x) :
    ∃ (W : Finset (Fin k) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, ConnectedSpace (W s).carrier),
      x = ∑ s : Finset (Fin k), (-1 : ℤ) ^ s.card •
        Finsupp.single (ManifoldClass.mk (Manifold.OrientedManifold.ofClosed (W s)) (hW s)) 1 := by
  obtain ⟨W, hW, hS, rfl⟩ := hx
  have hc : ∀ s, CompactSpace (W s).carrier := fun s =>
    OrientedSurgerySanity.compactSpace_of_isOrientedDehnSurgery (hS s)
  exact ⟨fun s => @Manifold.OrientedManifold.toClosed 3 (W s) (hc s), hW, rfl⟩

/-- The alternating sum of the link without components in the connected manifold `M` is the
class of `M`. -/
theorem isBracket_zero_iff (hM : ConnectedSpace M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 0} (T : Knot.Tube L) (m : Fin 0 → ℤ)
    (x : ManifoldClass →₀ ℤ) :
    IsBracket T m x ↔ x = Finsupp.single (ManifoldClass.mk M hM) 1 := by
  have h0 : IsBracket T m (Finsupp.single (ManifoldClass.mk M hM) 1) := by
    refine ⟨fun _ => M, fun _ => hM, fun s => ?_, ?_⟩
    · have hq : (fun i : Fin 0 => if i ∈ s then m i else 0) = fun _ => 0 :=
        funext fun i => i.elim0
      rw [hq]
      exact OrientedSurgerySanity.trivial_surgery M.orientation T fun i => i.elim0
    · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]
  exact ⟨fun h => isBracket_unique T m h h0, fun h => h ▸ h0⟩

/-- The alternating sum of a knot `K` with framing `1 / m` in the connected manifold `M` is the
class of `M` minus the class of the manifold obtained from `M` by the surgery with coefficient
`1 / m` along `K`. -/
theorem isBracket_one_iff (hM : ConnectedSpace M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L) (m : ℤ) (x : ManifoldClass →₀ ℤ) :
    IsBracket T (fun _ => m) x ↔
      ∃ (W : Manifold.OrientedManifold.{0} (𝓡 3)) (hW : ConnectedSpace W.carrier),
        IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => m) W.orientation ∧
        x = Finsupp.single (ManifoldClass.mk M hM) 1 -
          Finsupp.single (ManifoldClass.mk W hW) 1 := by
  have hq0 : (fun i : Fin 1 => if i ∈ (∅ : Finset (Fin 1)) then m else 0) = fun _ => 0 := by
    funext i
    simp
  have hq1 : (fun i : Fin 1 => if i ∈ ({0} : Finset (Fin 1)) then m else 0) = fun _ => m := by
    funext i
    simp [Subsingleton.elim i 0]
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    have h0 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => 0)
        (W ∅).orientation := hq0 ▸ hS ∅
    have h1 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => m)
        (W {0}).orientation := hq1 ▸ hS {0}
    refine ⟨W {0}, hW {0}, h1, ?_⟩
    rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
      (mk_eq_mk_iff M (W ∅) hM (hW ∅)).2
        (OrientedSurgerySanity.exists_diffeomorph_of_isOrientedDehnSurgery
          (OrientedSurgerySanity.trivial_surgery M.orientation T h0.2.1) h0)]
  · rintro ⟨W, hW, hS, rfl⟩
    have key : ∀ P : Manifold.OrientedManifold.{0} (𝓡 3), P = M ∨ P = W →
        ConnectedSpace P.carrier := by
      rintro P (rfl | rfl)
      exacts [hM, hW]
    have key0 : ∀ P : Manifold.OrientedManifold.{0} (𝓡 3), P = M →
        IsOrientedDehnSurgery M.orientation T (fun _ => 1)
          (fun i => if i ∈ (∅ : Finset (Fin 1)) then m else 0) P.orientation := by
      rintro P rfl
      rw [hq0]
      exact OrientedSurgerySanity.trivial_surgery P.orientation T hS.2.1
    have key1 : ∀ P : Manifold.OrientedManifold.{0} (𝓡 3), P = W →
        IsOrientedDehnSurgery M.orientation T (fun _ => 1)
          (fun i => if i ∈ ({0} : Finset (Fin 1)) then m else 0) P.orientation := by
      rintro P rfl
      rw [hq1]
      exact hS
    refine ⟨fun s => if s = ∅ then M else W, fun s => key _ ?_, fun s => ?_, ?_⟩
    · by_cases hs : s = ∅
      · exact Or.inl (if_pos hs)
      · exact Or.inr (if_neg hs)
    · have hs : s = ∅ ∨ s = {0} := by
        revert s
        decide
      rcases hs with rfl | rfl
      · exact key0 _ (if_pos rfl)
      · exact key1 _ (if_neg (by decide))
    · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
        pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
      rfl

/-- Limit case. With the framings `1 / 0`, which admissible surgery data exclude, every surgery
gives the manifold back, and the alternating sum of a link with at least one component is
zero. -/
theorem isBracket_const_zero (hM : ConnectedSpace M.carrier) (T : Knot.Tube L)
    (hT : T.PreservesOrientation M.orientation) (hk : 0 < k) :
    IsBracket T (fun _ => 0) 0 := by
  refine ⟨fun _ => M, fun _ => hM, fun s => ?_, ?_⟩
  · have hq : (fun i : Fin k => if i ∈ s then (0 : ℤ) else 0) = fun _ => 0 :=
      funext fun i => ite_self _
    rw [hq]
    exact OrientedSurgerySanity.trivial_surgery M.orientation T hT
  · rw [← Finset.sum_smul, Finset.sum_neg_one_pow_card_fin ℤ hk, zero_smul]

/-- Link with surgery on framed knots. For `ε = ±1` the surgery with framing `1 / ε` along a
tube of a knot is the surgery on the knot framed by the parallel of the tube with `ε` more
twists, the surgery used for the alternating sums of Ohtsuki (`Manifold3.IsLinkBracket`). -/
theorem isOrientedDehnSurgery_unit_iff_twist {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => ε) W.orientation ↔
      IsOrientedDehnSurgery M.orientation (T.twist fun _ => ε) (fun _ => 0) (fun _ => 1)
        W.orientation := by
  rw [OrientedSurgerySanity.isOrientedDehnSurgery_twist_iff]
  simp only [zero_add, mul_one]
  rcases hε with rfl | rfl
  · rfl
  · have h1 : (-(fun _ : Fin 1 => (1 : ℤ))) = fun _ => -1 := rfl
    have h2 : (-(fun _ : Fin 1 => (-1 : ℤ))) = fun _ => 1 := by
      funext i
      simp
    constructor
    · intro h
      have h3 := OrientedSurgerySanity.isOrientedDehnSurgery_neg h
      rwa [h1, h2] at h3
    · intro h
      have h3 := OrientedSurgerySanity.isOrientedDehnSurgery_neg h
      rwa [h1, h2] at h3

/-- The coefficients of the alternating sum of a link with at least one component add up to
zero. -/
theorem augmentation_eq_zero_of_isBracket (T : Knot.Tube L) (m : Fin k → ℤ)
    (hk : 0 < k) {x : ManifoldClass →₀ ℤ} (hx : IsBracket T m x) :
    Finsupp.linearCombination ℤ (fun _ : ManifoldClass => (1 : ℤ)) x = 0 := by
  obtain ⟨W, hW, -, rfl⟩ := hx
  rw [map_sum]
  simp only [map_zsmul, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin ℤ hk

end Brackets

/-- Value. The alternating sum of the great circle of the 3-sphere with framing `1 / m` is zero,
for every integer `m`: the surgery gives the 3-sphere back. -/
theorem isBracket_sphere_unknot (m : ℤ) :
    IsBracket (M := orientedSphere) (Knot.SphereTube.tube 0) (fun _ => m) 0 :=
  (isBracket_one_iff (M := orientedSphere) connectedSpace_orientedSphere _ m 0).2
    ⟨orientedSphere, connectedSpace_orientedSphere, OrientedSurgerySanity.unknot_surgery_sphere m,
      (sub_self _).symm⟩

/-- Value. The alternating sum of the link without components in the 3-sphere is the class of
the 3-sphere. -/
theorem isBracket_sphere_empty (L : Knot.Link (𝓡 3) orientedSphere.carrier 0)
    (T : Knot.Tube L) (m : Fin 0 → ℤ) :
    IsBracket T m
      (Finsupp.single (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) 1) :=
  (isBracket_zero_iff connectedSpace_orientedSphere T m _).2 rfl

/-- Value. Knots whose alternating sum is not zero. Let `m` be an integer with `m ≡ 1` modulo
`5`, for instance `m = 1`.  The trefoil `T(2, 3)` of the 3-sphere has a zero-framed tube such
that the surgery with framing `1 / m` along it gives a connected oriented 3-manifold `W` whose
class is not the class of the 3-sphere, and the alternating sum is the class of the 3-sphere
minus the class of `W`. -/
theorem exists_isBracket_trefoil (m : ℤ) (h5 : (5 : ℤ) ∣ 1 - m) :
    ∃ (T : Knot.Tube (Knot.torusKnot 2 3 (by decide))) (W : Manifold.OrientedManifold.{0} (𝓡 3))
      (hW : ConnectedSpace W.carrier), T.IsZeroFramed ∧
      ManifoldClass.mk W hW ≠ ManifoldClass.mk orientedSphere connectedSpace_orientedSphere ∧
      IsBracket (M := orientedSphere) T (fun _ => m)
        (Finsupp.single (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) 1 -
          Finsupp.single (ManifoldClass.mk W hW) 1) := by
  obtain ⟨N, _, _, _, _, oN, hs, hH⟩ :=
    exists_isOrientedDehnSurgery_torusKnot_and_isIntegralHomologySphere 2 3 (by decide) m
  have hs0 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (Knot.TorusKnotTube.tube 2 3 (by decide) (-6)) (fun _ => 1) (fun _ => m) oN := hs
  have hne := hs0.isEmpty_homeomorph_sphere_trefoil (by decide) h5
  have : CompactSpace N := hH.2.2.1
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN : ConnectedSpace N := hH.2.2.2.2.1
  have hs' : IsOrientedDehnSurgery orientedSphere.orientation
      (Knot.TorusKnotTube.tube 2 3 (by decide) (-6)) (fun _ => 1) (fun _ => m)
      (Manifold.OrientedManifold.orientation { carrier := N, orientation := oN }) := hs0
  refine ⟨Knot.TorusKnotTube.tube 2 3 (by decide) (-6), { carrier := N, orientation := oN }, hN,
    Knot.TorusKnotTube.isZeroFramed_tube 2 3 (by decide), fun e => ?_, ?_⟩
  · obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 e
    exact hne.false f.toHomeomorph
  · exact (isBracket_one_iff (M := orientedSphere) connectedSpace_orientedSphere
      _ m _).2 ⟨_, hN, hs', rfl⟩

/-! ### Admissible surgery data -/

section Admissible

/-- For a knot, admissible surgery data are a zero-framed tube and a non-zero integer: a link
with one component is algebraically split. -/
theorem isAdmissible_knot_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K)
    (m : ℤ) : IsAdmissible T (fun _ => m) ↔ T.IsZeroFramed ∧ m ≠ 0 :=
  ⟨fun h => ⟨h.1, h.2.2 0⟩,
    fun h => ⟨h.1, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h.2⟩⟩

/-- Example. The trefoil `T(2, 3)` of the 3-sphere with its tube twisted `-6` times with respect
to the Clifford torus and any non-zero integer are admissible surgery data. -/
theorem isAdmissible_trefoil (m : ℤ) (hm : m ≠ 0) :
    IsAdmissible (Knot.TorusKnotTube.tube 2 3 (by decide) (-6)) fun _ => m :=
  (isAdmissible_knot_iff _ m).2 ⟨Knot.TorusKnotTube.isZeroFramed_tube 2 3 (by decide), hm⟩

/-- Value and non-example. The great circle of the 3-sphere with its tube with `k` twists and the
integer `m` are admissible surgery data exactly when `k = 0` and `m ≠ 0`: the parallel of the
tube with `k` twists winds `k` times around the great circle, so the great circle with this tube
is null-homologous with its framing only for `k = 0`. -/
theorem isAdmissible_sphereTube_iff (k m : ℤ) :
    IsAdmissible (Knot.SphereTube.tube k) (fun _ => m) ↔ k = 0 ∧ m ≠ 0 := by
  rw [isAdmissible_knot_iff, Knot.SphereTube.tube_isZeroFramed_iff]

/-- Non-example. The Hopf link, the great circle of the 3-sphere with the parallel of its tube
with one twist, has no admissible surgery data, whatever the tube and the integers are: it is
not algebraically split. -/
theorem not_isAdmissible_hopf (T : Knot.Tube ((Knot.SphereTube.tube 1).corePair 0))
    (m : Fin 2 → ℤ) : ¬ IsAdmissible T m := fun h =>
  FiniteTypeSanity.not_isAlgebraicallySplit_hopf
    ⟨FiniteTypeSanity.isIntegralHomologySphere_sphere, h.2.1⟩

/-- Example with three components. The Borromean rings have a tube with which all non-zero
integers are admissible surgery data. -/
theorem exists_isAdmissible_borromeanRings :
    ∃ T : Knot.Tube Knot.borromeanRings, ∀ m : Fin 3 → ℤ, (∀ i, m i ≠ 0) → IsAdmissible T m := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_isZeroFramed_sphere Knot.borromeanRings
  exact ⟨T, fun m hm => ⟨hT, FiniteTypeSanity.isAlgebraicallySplit_borromeanRings.2, hm⟩⟩

/-- Property. Admissible surgery keeps the homology of the 3-sphere: a manifold obtained from the
3-sphere by the surgery with framing `1 / m` on a knot with admissible surgery data is an
integral homology sphere. -/
theorem isIntegralHomologySphere_of_isAdmissible
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (m : ℤ) (h : IsAdmissible T fun _ => m) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hS : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1) (fun _ => m) oN) :
    IsIntegralHomologySphere (𝓡 3) N :=
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  hS.isIntegralHomologySphere h.1 (Or.inl rfl)

/-- Property. The alternating sum of a knot of the 3-sphere with admissible surgery data is the
class of the 3-sphere minus the class of an integral homology sphere. -/
theorem exists_isIntegralHomologySphere_of_isBracket
    {K : Knot.Link (𝓡 3) orientedSphere.carrier 1} (T : Knot.Tube K) (m : ℤ)
    (h : IsAdmissible T fun _ => m) {x : ManifoldClass →₀ ℤ}
    (hx : IsBracket (M := orientedSphere) T (fun _ => m) x) :
    ∃ (W : Manifold.OrientedManifold.{0} (𝓡 3)) (hW : ConnectedSpace W.carrier),
      IsIntegralHomologySphere (𝓡 3) W.carrier ∧
      x = Finsupp.single (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) 1 -
        Finsupp.single (ManifoldClass.mk W hW) 1 := by
  obtain ⟨W, hW, hS, rfl⟩ :=
    (isBracket_one_iff (M := orientedSphere) connectedSpace_orientedSphere T m _).1 hx
  exact ⟨W, hW, isIntegralHomologySphere_of_isAdmissible T m h hS, rfl⟩

/-- Non-example. Without the zero framing the homology changes: the great circle with its tube
with `-1` twists and the integer `1` are not admissible, and a manifold obtained from the
3-sphere by the surgery with framing `1 / 1` along this tube is not an integral homology
sphere. -/
theorem not_isAdmissible_and_not_isIntegralHomologySphere_twisted {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hS : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      (fun _ => 1) (fun _ => 1) oN) :
    ¬ IsAdmissible (Knot.SphereTube.tube (-1)) (fun _ => (1 : ℤ)) ∧
      ¬ IsIntegralHomologySphere (𝓡 3) N :=
  ⟨fun h => by simpa using ((isAdmissible_sphereTube_iff (-1) 1).1 h).1,
    OrientedSurgerySanity.not_isIntegralHomologySphere_of_surgery_twisted (by norm_num) hS⟩

end Admissible

/-! ### The subgroups `F_d` -/

section Filtration

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)}

/-- The alternating sum of a null-homologous knot with framing `1 / m`, `m ≠ 0`, lies in the
subgroup `F_d` for the function `d` with `d |m| = 1` and `d n = 0` for every other `n`. -/
theorem sub_mem_filtration_single (hM : ConnectedSpace M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L) (hT : T.IsZeroFramed) (m : ℤ)
    (hm : m ≠ 0) {W : Manifold.OrientedManifold.{0} (𝓡 3)} (hW : ConnectedSpace W.carrier)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => m) W.orientation) :
    Finsupp.single (ManifoldClass.mk M hM) 1 - Finsupp.single (ManifoldClass.mk W hW) 1 ∈
      filtration (Finsupp.single m.natAbs.toPNat' 1) := by
  refine AddSubgroup.subset_closure ⟨M, 1, L, T, fun _ => m, hM,
    (isAdmissible_knot_iff T m).2 ⟨hT, hm⟩, fun n => ?_,
    (isBracket_one_iff hM T m _).2 ⟨W, hW, hS, rfl⟩⟩
  have hm' : (m.natAbs.toPNat' : ℕ) = m.natAbs := by
    rw [Nat.toPNat'_coe, if_pos (Int.natAbs_pos.2 hm)]
  by_cases hn : m.natAbs.toPNat' = n
  · subst hn
    rw [Finsupp.single_eq_same]
    simp [hm']
  · have hn' : ¬ m.natAbs = (n : ℕ) := fun h => hn (PNat.eq (hm'.trans h))
    rw [Finsupp.single_apply, if_neg hn]
    simp [hn']

/-- Link with the filtration of Ohtsuki. Let `K` be a knot in the connected manifold `M` with a
zero-framed tube `T`, and let `ε = ±1`.  The tube with `ε` more twists is unit-framed, and the
class of `M` minus the class of a manifold obtained from `M` by surgery on `K` framed by the
parallel of this tube, a generator of the first term of the filtration of Ohtsuki when `M` is a
homology sphere, lies in the subgroup `F_d` for one component of framing `±1`. -/
theorem sub_mem_filtration_of_twist (hM : ConnectedSpace M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L) (hT : T.IsZeroFramed) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) {W : Manifold.OrientedManifold.{0} (𝓡 3)} (hW : ConnectedSpace W.carrier)
    (hS : IsOrientedDehnSurgery M.orientation (T.twist fun _ => ε) (fun _ => 0) (fun _ => 1)
      W.orientation) :
    (T.twist fun _ => ε).HasUnitFraming ∧
      Finsupp.single (ManifoldClass.mk M hM) 1 - Finsupp.single (ManifoldClass.mk W hW) 1 ∈
        filtration (Finsupp.single 1 1) := by
  have hfr : ∀ i, (T.twist fun _ => ε).HasFraming i ε := fun i => by
    have h := (T.hasFraming_twist_iff (fun _ => ε) i 0).2
      (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT i)
    rwa [zero_add] at h
  have hne : ε ≠ 0 := by
    rcases hε with rfl | rfl <;> decide
  have h1 : ε.natAbs.toPNat' = 1 := by
    rcases hε with rfl | rfl <;> rfl
  have hmem := sub_mem_filtration_single hM T hT ε hne hW
    ((isOrientedDehnSurgery_unit_iff_twist T ε hε).2 hS)
  rw [h1] at hmem
  refine ⟨?_, hmem⟩
  rcases hε with rfl | rfl
  · exact ⟨fun _ => 1, fun i => by simpa using hfr i⟩
  · exact ⟨fun _ => -1, fun i => by simpa using hfr i⟩

/-- The subgroup `F_0`, generated by the alternating sums of the links without components, is
the whole group `ℤ𝓜`. -/
theorem filtration_zero : filtration 0 = ⊤ := by
  refine top_unique fun x _ => ?_
  clear * -
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single c n =>
    obtain ⟨P, hP, rfl⟩ := exists_mk_eq c
    have h1 : Finsupp.single (ManifoldClass.mk P hP) (1 : ℤ) ∈ filtration 0 :=
      AddSubgroup.subset_closure ⟨P, 0, Clasper.TubeSurgery.emptyLink P.carrier,
        Clasper.TubeSurgery.emptyTube P.carrier, fun i => i.elim0, hP,
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun n => by simp,
        (isBracket_zero_iff hP _ _ _).2 rfl⟩
    have h2 := zsmul_mem h1 n
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h2

/-- For `d ≠ 0` the subgroup `F_d` lies in the kernel of the augmentation, the homomorphism with
the value `1` on every manifold: its generators are alternating sums of links with at least one
component. -/
theorem filtration_le_ker_augmentation {d : ℕ+ →₀ ℕ} (hd : d ≠ 0) :
    filtration d ≤
      (Finsupp.linearCombination ℤ fun _ : ManifoldClass => (1 : ℤ)).toAddMonoidHom.ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨P, k, L, T, m, -, -, hcount, hx⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (Finsupp.ext fun n => by simpa using (hcount n).symm) hd
    · exact hk
  exact augmentation_eq_zero_of_isBracket T m hk hx

/-- For `d ≠ 0` no basis element of `ℤ𝓜` lies in the subgroup `F_d`. -/
theorem single_notMem_filtration {d : ℕ+ →₀ ℕ} (hd : d ≠ 0) (c : ManifoldClass) :
    Finsupp.single c (1 : ℤ) ∉ filtration d := fun h => by
  have h0 := filtration_le_ker_augmentation hd h
  simp at h0

/-- The subgroup `F_d` for one component of framing `±1 / n` is not zero when `n = |m|` for an
integer `m ≡ 1` modulo `5`, so for `n = 1, 4, 6, 9, 11, …`: it contains the class of the
3-sphere minus the class of a surgery on the trefoil, which is not zero. -/
theorem filtration_single_ne_bot (m : ℤ) (h5 : (5 : ℤ) ∣ 1 - m) :
    filtration (Finsupp.single m.natAbs.toPNat' 1) ≠ ⊥ := by
  have hm : m ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨T, W, hW, hz, hne, hx⟩ := exists_isBracket_trefoil m h5
  obtain ⟨W', hW', hS', hx'⟩ :=
    (isBracket_one_iff (M := orientedSphere) connectedSpace_orientedSphere T m _).1 hx
  have hmem : Finsupp.single (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) 1 -
      Finsupp.single (ManifoldClass.mk W' hW') 1 ∈
        filtration (Finsupp.single m.natAbs.toPNat' 1) :=
    sub_mem_filtration_single connectedSpace_orientedSphere T hz m hm hW' hS'
  intro hbot
  rw [hbot, AddSubgroup.mem_bot, sub_eq_zero] at hmem
  have h1 := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) hmem
  have h2 := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) (sub_right_inj.1 hx')
  exact hne (h2.trans h1.symm)

/-- The subgroup `F_d` for one component of framing `±1`, the first term of the filtration of
Ohtsuki extended to all manifolds, is not zero. -/
theorem filtration_single_one_ne_bot : filtration (Finsupp.single 1 1) ≠ ⊥ :=
  filtration_single_ne_bot 1 (by norm_num)

end Filtration

/-! ### Maps of cyclotomic finite type -/

section Maps

variable {A : Type*} [AddCommGroup A]

/-- A homomorphism is of cyclotomic finite type exactly when its kernel contains one of the
subgroups `F_d`. -/
theorem isCyclotomicFiniteType_iff_exists_le_ker (f : (ManifoldClass →₀ ℤ) →+ A) :
    IsCyclotomicFiniteType f ↔ ∃ d : ℕ+ →₀ ℕ, filtration d ≤ f.ker :=
  exists_congr fun d => AddSubgroup.map_eq_bot_iff (filtration d)

/-- A homomorphism is of cyclotomic finite type exactly when, for some `d`, it kills the
alternating sums of all admissible surgery data with exactly `d n` components of framing
`1 / n` or `-1 / n` for every `n`. -/
theorem isCyclotomicFiniteType_iff (f : (ManifoldClass →₀ ℤ) →+ A) :
    IsCyclotomicFiniteType f ↔ ∃ d : ℕ+ →₀ ℕ, ∀ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (k : ℕ)
      (L : Knot.Link (𝓡 3) M.carrier k) (T : Knot.Tube L) (m : Fin k → ℤ),
      ConnectedSpace M.carrier → IsAdmissible T m →
      (∀ n : ℕ+, (Finset.univ.filter fun i => (m i).natAbs = n).card = d n) →
      ∀ x, IsBracket T m x → f x = 0 := by
  rw [isCyclotomicFiniteType_iff_exists_le_ker]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, fun M k L T m hM hT hc x hx =>
      hd (AddSubgroup.subset_closure ⟨M, k, L, T, m, hM, hT, hc, hx⟩)⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, (AddSubgroup.closure_le _).2 ?_⟩
    rintro x ⟨M, k, L, T, m, hM, hT, hc, hx⟩
    exact hd M k L T m hM hT hc x hx

/-- Example. The zero map is of cyclotomic finite type. -/
theorem isCyclotomicFiniteType_zero :
    IsCyclotomicFiniteType (0 : (ManifoldClass →₀ ℤ) →+ A) :=
  (isCyclotomicFiniteType_iff_exists_le_ker _).2 ⟨0, fun _ _ => rfl⟩

/-- Example. The augmentation, the homomorphism with the value `1` on every manifold, is of
cyclotomic finite type: it vanishes on every `F_d` with `d ≠ 0`. -/
theorem isCyclotomicFiniteType_augmentation :
    IsCyclotomicFiniteType
      (Finsupp.linearCombination ℤ fun _ : ManifoldClass => (1 : ℤ)).toAddMonoidHom :=
  (isCyclotomicFiniteType_iff_exists_le_ker _).2
    ⟨Finsupp.single 1 1, filtration_le_ker_augmentation (by simp)⟩

/-- Example. A map that does not see surgeries with framings `1 / m`, taking the same value on a
manifold and on every manifold obtained from it by such a surgery along a link, is of cyclotomic
finite type: it vanishes on every `F_d` with `d ≠ 0`. -/
theorem isCyclotomicFiniteType_of_forall_surgery_eq (f : (ManifoldClass →₀ ℤ) →+ A)
    (hf : ∀ (M W : Manifold.OrientedManifold.{0} (𝓡 3)) (hM : ConnectedSpace M.carrier)
      (hW : ConnectedSpace W.carrier) (k : ℕ) (L : Knot.Link (𝓡 3) M.carrier k)
      (T : Knot.Tube L) (q : Fin k → ℤ),
      IsOrientedDehnSurgery M.orientation T (fun _ => 1) q W.orientation →
      f (Finsupp.single (ManifoldClass.mk W hW) 1) =
        f (Finsupp.single (ManifoldClass.mk M hM) 1)) :
    IsCyclotomicFiniteType f := by
  refine (isCyclotomicFiniteType_iff_exists_le_ker f).2 ⟨Finsupp.single 1 1, ?_⟩
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨M, k, L, T, m, hM, -, hcount, W, hW, hS, rfl⟩
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := hcount 1
      simp at h1
    · exact hk
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
  have h1 : ∀ s : Finset (Fin k),
      f ((-1 : ℤ) ^ s.card • Finsupp.single (ManifoldClass.mk (W s) (hW s)) 1) =
        (-1 : ℤ) ^ s.card • f (Finsupp.single (ManifoldClass.mk M hM) 1) := fun s => by
    rw [map_zsmul, hf M (W s) hM (hW s) k L T _ (hS s)]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_smul,
    Finset.sum_neg_one_pow_card_fin ℤ hk, zero_smul]

/-- Example. An invariant of cyclotomic finite type which is not constant: some homomorphism of
cyclotomic finite type takes the value `1` on the class of every compact manifold and the value
`0` on the class of every manifold which is not compact.  Surgery does not change compactness,
so this map vanishes on every `F_d` with `d ≠ 0`. -/
theorem exists_isCyclotomicFiniteType_compact :
    ∃ f : (ManifoldClass →₀ ℤ) →+ ℤ, IsCyclotomicFiniteType f ∧
      (∀ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (hM : ConnectedSpace M.carrier),
        CompactSpace M.carrier → f (Finsupp.single (ManifoldClass.mk M hM) 1) = 1) ∧
      ∀ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (hM : ConnectedSpace M.carrier),
        ¬ CompactSpace M.carrier → f (Finsupp.single (ManifoldClass.mk M hM) 1) = 0 := by
  classical
  let c : ManifoldClass → ℤ := Quot.lift
    (fun M : {M : Manifold.OrientedManifold.{0} (𝓡 3) // ConnectedSpace M.carrier} =>
      if CompactSpace M.1.carrier then (1 : ℤ) else 0) (by
    rintro M N ⟨φ, -⟩
    have hiff : CompactSpace M.1.carrier ↔ CompactSpace N.1.carrier :=
      ⟨fun _ => φ.toHomeomorph.compactSpace, fun _ => φ.toHomeomorph.symm.compactSpace⟩
    simp only [hiff])
  have hc : ∀ (M : Manifold.OrientedManifold.{0} (𝓡 3)) (hM : ConnectedSpace M.carrier),
      c (ManifoldClass.mk M hM) = if CompactSpace M.carrier then 1 else 0 := fun M hM => rfl
  refine ⟨(Finsupp.linearCombination ℤ c).toAddMonoidHom, ?_, fun M hM hcomp => ?_,
    fun M hM hcomp => ?_⟩
  · refine isCyclotomicFiniteType_of_forall_surgery_eq _ fun M W hM hW k L T q hS => ?_
    simp only [LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul, hc]
    exact if_congr (compactSpace_iff_of_isOrientedDehnSurgery hS).symm rfl rfl
  · simp [hc, hcomp]
  · simp [hc, hcomp]

/-- Example. Some homomorphism of cyclotomic finite type has the value `1` on the class of the
3-sphere and the value `0` on the class of Euclidean space. -/
theorem exists_isCyclotomicFiniteType_sphere_euclidean :
    ∃ f : (ManifoldClass →₀ ℤ) →+ ℤ, IsCyclotomicFiniteType f ∧
      f (Finsupp.single (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) 1) = 1 ∧
      f (Finsupp.single (ManifoldClass.mk (Manifold.OrientedManifold.euclidean 3)
        (inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin 3))))) 1) = 0 := by
  obtain ⟨f, hf, h1, h0⟩ := exists_isCyclotomicFiniteType_compact
  refine ⟨f, hf, h1 _ _ ?_, h0 _ _ fun hc => ?_⟩
  · exact inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  · have hc' : CompactSpace (EuclideanSpace ℝ (Fin 3)) := hc
    exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) hc'.isCompact_univ

/-- Property. The composition of a map of cyclotomic finite type with a homomorphism of abelian
groups is of cyclotomic finite type. -/
theorem isCyclotomicFiniteType_comp {B : Type*} [AddCommGroup B]
    {f : (ManifoldClass →₀ ℤ) →+ A} (hf : IsCyclotomicFiniteType f) (g : A →+ B) :
    IsCyclotomicFiniteType (g.comp f) := by
  obtain ⟨d, hd⟩ := (isCyclotomicFiniteType_iff_exists_le_ker f).1 hf
  refine (isCyclotomicFiniteType_iff_exists_le_ker _).2 ⟨d, fun x hx => ?_⟩
  have h0 : f x = 0 := hd hx
  simp [AddMonoidHom.mem_ker, h0]

/-- Property. A map that vanishes on the subgroup `F_d` for one component of framing `±1 / n`
does not see the surgeries with framing `1 / n` or `-1 / n` on null-homologous knots: it takes
the same value on a manifold and on the manifold obtained by such a surgery. -/
theorem apply_eq_of_filtration_single_le_ker {f : (ManifoldClass →₀ ℤ) →+ A}
    {M W : Manifold.OrientedManifold.{0} (𝓡 3)} (hM : ConnectedSpace M.carrier)
    (hW : ConnectedSpace W.carrier) {L : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube L)
    (hT : T.IsZeroFramed) (m : ℤ) (hm : m ≠ 0)
    (hf : filtration (Finsupp.single m.natAbs.toPNat' 1) ≤ f.ker)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => m) W.orientation) :
    f (Finsupp.single (ManifoldClass.mk M hM) 1) =
      f (Finsupp.single (ManifoldClass.mk W hW) 1) := by
  have h0 : f (Finsupp.single (ManifoldClass.mk M hM) 1 -
      Finsupp.single (ManifoldClass.mk W hW) 1) = 0 :=
    hf (sub_mem_filtration_single hM T hT m hm hW hS)
  rwa [map_sub, sub_eq_zero] at h0

/-- Non-example. Only the zero map vanishes on `F_0`, the whole group. -/
theorem filtration_zero_le_ker_iff (f : (ManifoldClass →₀ ℤ) →+ A) :
    filtration 0 ≤ f.ker ↔ f = 0 := by
  rw [filtration_zero]
  constructor
  · intro h
    exact AddMonoidHom.ext fun x => h (AddSubgroup.mem_top x)
  · rintro rfl x -
    rfl

/-- Non-example, level by level. Let `m ≡ 1` modulo `5` and `n = |m|`, so `n = 1, 4, 6, 9, …`.
The coefficient of the class of the 3-sphere does not vanish on the subgroup `F_d` for one
component of framing `±1 / n`: the surgery with framing `1 / m` on the trefoil changes the
3-sphere. -/
theorem not_filtration_single_le_ker_apply (m : ℤ) (h5 : (5 : ℤ) ∣ 1 - m) :
    ¬ filtration (Finsupp.single m.natAbs.toPNat' 1) ≤
      (Finsupp.applyAddHom (ManifoldClass.mk orientedSphere connectedSpace_orientedSphere) :
        (ManifoldClass →₀ ℤ) →+ ℤ).ker := by
  intro h
  have hm : m ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨T, W, hW, hz, hne, hx⟩ := exists_isBracket_trefoil m h5
  obtain ⟨W', hW', hS', hx'⟩ :=
    (isBracket_one_iff (M := orientedSphere) connectedSpace_orientedSphere T m _).1 hx
  have h2 : ManifoldClass.mk W hW = ManifoldClass.mk W' hW' :=
    Finsupp.single_left_injective (one_ne_zero (α := ℤ)) (sub_right_inj.1 hx')
  have h3 := apply_eq_of_filtration_single_le_ker connectedSpace_orientedSphere hW' T hz
    m hm h hS'
  rw [← h2] at h3
  simp [hne] at h3

/-- Non-example, level by level. The identity of `ℤ𝓜` does not vanish on the subgroup `F_d` for
one component of framing `±1 / n`, for the same `n`. -/
theorem not_filtration_single_le_ker_id (m : ℤ) (h5 : (5 : ℤ) ∣ 1 - m) :
    ¬ filtration (Finsupp.single m.natAbs.toPNat' 1) ≤
      (AddMonoidHom.id (ManifoldClass →₀ ℤ)).ker := by
  intro h
  refine filtration_single_ne_bot m h5 (eq_bot_iff.2 fun x hx => ?_)
  exact h hx

end Maps

end Manifold3.CyclotomicFiniteTypeSanity
