/-
Tests of Ohtsuki's filtration of the free module on the integral homology 3-spheres.
-/
import Canon.Manifold3.FiniteType.FiltrationFrom
import Canon.Manifold3.OhtsukiFiltration
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.FurtherTheory.OhtsukiFundamentalRelation
import Canon.Lemmas.FurtherTheory.SplitTrefoilPair
import Canon.Manifold3.FiniteType.Sanity

/-!
# Tests of Ohtsuki's filtration

It is the filtration by exactly `k` components, so with integer coefficients the filtration
`Manifold3.ohtsukiFiltration`, decreases, starts with the whole module and is
proper and non-zero at the indices `1` and `2`; a bracket lies at every index up to its number
of components.  The brackets built are that of the trefoil with framing `1`, a non-zero element
of index `1`, that of a split pair of such trefoils, a non-zero element of index `2` in
characteristic zero, and that of the Borromean rings with three unit framings, of index `3`.

The fundamental relation `[M, L ∪ K] = [M, L] - [M_K, L]` holds for any component `K`, the link
`L` in `M_K` keeping its framings, so the two smaller brackets agree modulo the next index.  The
augmentation vanishes from index `1` on; boundary links give elements of the filtration; and the
linear forms vanishing at index `m + 1` are those whose signed sums over the sublinks of the
links with `m + 1` components vanish, which are the invariants of degree `m`.
-/

noncomputable section

namespace Manifold3.AsFiltrationFromSanity

open Manifold3 FiniteTypeSanity
open scoped Manifold ContDiff

variable (R : Type*) [CommRing R]

/-- Asking at least `k` components gives the same submodule as asking exactly `k`. -/
theorem asFiltrationFrom_eq_asFiltration (k : ℕ) :
    asFiltrationFrom R k = asFiltration R k :=
  le_antisymm (iSup₂_le fun _ hj => antitone_asFiltration R hj)
    (le_iSup₂ (f := fun j (_ : j ≥ k) => asFiltration R j) k le_rfl)

/-- Link: with integer coefficients it is `Manifold3.ohtsukiFiltration`. -/
theorem asFiltrationFrom_int (k : ℕ) : asFiltrationFrom ℤ k = Manifold3.ohtsukiFiltration k :=
  asFiltrationFrom_eq_asFiltration ℤ k

/-- The filtration decreases. -/
theorem antitone_asFiltrationFrom : Antitone (asFiltrationFrom R) :=
  fun a _ hab => iSup₂_le fun j hj =>
    le_iSup₂ (f := fun j (_ : j ≥ a) => asFiltration R j) j (hab.trans hj)

/-- The filtration starts with the whole module. -/
theorem asFiltrationFrom_zero : asFiltrationFrom R 0 = ⊤ :=
  top_le_iff.1 ((asFiltration_zero R).ge.trans
    (le_iSup₂ (f := fun j (_ : j ≥ 0) => asFiltration R j) 0 le_rfl))

/-- Non-example. From index `1` on the class of a homology sphere is not in it. -/
theorem single_notMem_asFiltrationFrom [Nontrivial R] {k : ℕ} (hk : 0 < k)
    (c : HomologySphereClass) : Finsupp.single c (1 : R) ∉ asFiltrationFrom R k := by
  rw [asFiltrationFrom_eq_asFiltration]
  exact (single_notMem_filtrations R hk c).1

/-- The links with exactly `k` components, and with more, give elements of index `k`. -/
theorem asFiltration_le_asFiltrationFrom {j k : ℕ} (h : k ≤ j) :
    asFiltration R j ≤ asFiltrationFrom R k :=
  le_iSup₂ (f := fun i (_ : i ≥ k) => asFiltration R i) j h

/-- The bracket of an algebraically split unit-framed link with `d` components in an integral
homology sphere lies at every index up to `d`. -/
theorem isLinkBracket_mem_asFiltrationFrom {d k : ℕ} (hk : k ≤ d)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier d} {T : Knot.Tube L} (hL : IsAlgebraicallySplit L)
    (hT : T.HasUnitFraming) {x : HomologySphereClass →₀ R} (hx : IsLinkBracket R T x) :
    x ∈ asFiltrationFrom R k :=
  asFiltration_le_asFiltrationFrom R hk (Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩)

/-- Example with one component.  The bracket of the trefoil of the 3-sphere with framing `1` is
the class of the 3-sphere less the class of a homology sphere that is not the 3-sphere: it is
a non-zero element of index `1`. -/
theorem exists_trefoil_bracket_mem_asFiltrationFrom [Nontrivial R] :
    ∃ (T : Knot.Tube (Knot.torusKnot 2 3 (by decide))) (x : HomologySphereClass →₀ R),
      T.HasFraming 0 1 ∧ IsLinkBracket R (M := sphere) T x ∧ x ≠ 0 ∧
        x ∈ asFiltrationFrom R 1 := by
  obtain ⟨T, W, hW, hf, hu, hne, hs, hx⟩ := exists_isLinkBracket_trefoil R
  refine ⟨T, _, hf, hx, fun h => ?_, isLinkBracket_mem_asFiltrationFrom R le_rfl
    isIntegralHomologySphere_sphere
    (isAlgebraicallySplit_of_le_one isIntegralHomologySphere_sphere _ le_rfl) hu hx⟩
  have h1 := DFunLike.congr_fun h (HomologySphereClass.mk W hW)
  simp [hne] at h1

/-- At index `1` the filtration is neither zero nor the whole module. -/
theorem asFiltrationFrom_one_ne_bot_and_ne_top [Nontrivial R] :
    asFiltrationFrom R 1 ≠ ⊥ ∧ asFiltrationFrom R 1 ≠ ⊤ := by
  obtain ⟨T, x, -, -, hx0, hx⟩ := exists_trefoil_bracket_mem_asFiltrationFrom R
  refine ⟨fun h => hx0 ?_, fun h => single_notMem_asFiltrationFrom R one_pos
    (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) (h ▸ Submodule.mem_top)⟩
  rw [h] at hx
  exact (Submodule.mem_bot R).1 hx

/-- Example with three components.  For any three signs the Borromean rings so framed have a
bracket, and it lies at each of the indices `0`, `1`, `2` and `3`. -/
theorem exists_borromean_bracket_mem_asFiltrationFrom (ε : Fin 3 → ℤˣ) {k : ℕ} (hk : k ≤ 3) :
    ∃ (T : Knot.Tube Knot.borromeanRings) (x : HomologySphereClass →₀ R),
      (∀ a, T.HasFraming a (ε a)) ∧ IsLinkBracket R (M := sphere) T x ∧
        x ∈ asFiltrationFrom R k := by
  obtain ⟨T, x, hf, hx, hx3⟩ := exists_isLinkBracket_borromeanRings R ε
  exact ⟨T, x, hf, hx, asFiltration_le_asFiltrationFrom R hk hx3⟩

/-- Example with two components, non-zero.  Two trefoils in disjoint caps, each with framing `1`,
have a bracket of index `2`; in characteristic zero it is not zero, for the surgery on either
trefoil is not the 3-sphere, so its coefficient at the 3-sphere is `1` or `2`. -/
theorem exists_trefoilPair_bracket_mem_asFiltrationFrom [CharZero R] :
    ∃ x : HomologySphereClass →₀ R,
      IsLinkBracket R (M := sphere) FurtherTheory.SplitTrefoilPair.pairTube x ∧ x ≠ 0 ∧
        x ∈ asFiltrationFrom R 2 := by
  classical
  open FurtherTheory.SplitTrefoilPair in
  have hL := isAlgebraicallySplit_pair isIntegralHomologySphere_sphere
  open FurtherTheory.SplitTrefoilPair in
  obtain ⟨x, hx⟩ := (exists_isLinkBracket_sphere_iff_of_isAlgebraicallySplit R pairTube
    preservesOrientation_pairTube hL).2 hasUnitFraming_pairTube
  refine ⟨x, hx, fun h0 => ?_, isLinkBracket_mem_asFiltrationFrom R le_rfl
    isIntegralHomologySphere_sphere hL FurtherTheory.SplitTrefoilPair.hasUnitFraming_pairTube hx⟩
  obtain ⟨W, hW, hS, he⟩ := hx
  have hsc : SimplyConnectedSpace sphere.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hne : ∀ i, HomologySphereClass.mk (W {i}) (hW _) ≠
      HomologySphereClass.mk sphere isIntegralHomologySphere_sphere := fun i h => by
    obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 h
    exact FurtherTheory.SplitTrefoilPair.not_simplyConnectedSpace_of_singleton i (hS {i})
      f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hem : HomologySphereClass.mk (W ∅) (hW _) =
      HomologySphereClass.mk sphere isIntegralHomologySphere_sphere :=
    ((mk_eq_mk_iff _ _ _ _).2 ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))).symm
  have h1 := DFunLike.congr_fun h0 (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)
  have hu : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [he, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h1
  rcases eq_or_ne (HomologySphereClass.mk (W {0, 1}) (hW _))
    (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) with h2 | h2 <;>
    simp [hem, hne 0, hne 1, h2, one_add_one_eq_two] at h1

/-- With integer coefficients, indeed in characteristic zero, the index `2` is not zero. -/
theorem asFiltrationFrom_two_ne_bot [CharZero R] : asFiltrationFrom R 2 ≠ ⊥ := fun h => by
  obtain ⟨x, -, hx0, hx⟩ := exists_trefoilPair_bracket_mem_asFiltrationFrom R
  rw [h] at hx
  exact hx0 ((Submodule.mem_bot R).1 hx)

/-- **The fundamental relation** `[M, L ∪ K] = [M, L] - [M_K, L]`, with `K` any component.  Surgery
on `K` gives a homology sphere `M_K`, which contains the complement of `K` by an
orientation-preserving embedding `j`; the other solid tori are carried by `j` to a link `L` with
the same framings, again algebraically split.  The brackets of the other components in `M` and in
`M_K` lie at index `d`, and their difference, the bracket of the whole link, at index `d + 1`. -/
theorem exists_fundamental_relation {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    {L : Knot.Link (𝓡 3) M.carrier (d + 1)} {T : Knot.Tube L} (hL : IsAlgebraicallySplit L)
    (hT : T.HasUnitFraming) (K : Fin (d + 1)) {x : HomologySphereClass →₀ R}
    (hx : IsLinkBracket R T x) :
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (j : M.carrier → M'.carrier)
      (L' : Knot.Link (𝓡 3) M'.carrier d) (T' : Knot.Tube L')
      (x₁ x₂ : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M'.carrier ∧
      Clasper.IsTubeSurgery M.orientation (fun i : (({K} : Finset (Fin (d + 1))) : Type) => T i)
        M'.orientation ∧
      (∀ p ∉ Set.range (L K), ContMDiffAt (𝓡 3) (𝓡 3) ∞ j p ∧
        M.orientation.PreservesAt M'.orientation j p) ∧
      Set.InjOn j (Set.range (L K))ᶜ ∧
      (∀ i, T' i = j ∘ T (K.succAbove i)) ∧
      (∀ i k, T.HasFraming (K.succAbove i) k → T'.HasFraming i k) ∧
      IsAlgebraicallySplit L' ∧
      IsLinkBracket R (T.sublink K.succAboveEmb) x₁ ∧ IsLinkBracket R T' x₂ ∧ x = x₁ - x₂ ∧
      x₁ ∈ asFiltrationFrom R d ∧ x₂ ∈ asFiltrationFrom R d ∧
      x₁ - x₂ ∈ asFiltrationFrom R (d + 1) := by
  obtain ⟨M', j, L', T', x₁, x₂, hM', hS, hj, hji, hT', hf, hL', hu', hx₁, hx₂, he⟩ :=
    FurtherTheory.exists_stage_of_isLinkBracket hL hT K hx
  obtain ⟨ε, hε⟩ := hT
  exact ⟨M', j, L', T', x₁, x₂, hM', hS, hj, hji, hT', hf, hL', hx₁, hx₂, he,
    isLinkBracket_mem_asFiltrationFrom R le_rfl hL.1 (isAlgebraicallySplit_sublink L _ hL)
      ⟨fun i => ε (K.succAbove i), fun i => hε _⟩ hx₁,
    isLinkBracket_mem_asFiltrationFrom R le_rfl hM' hL' hu' hx₂,
    he ▸ isLinkBracket_mem_asFiltrationFrom R le_rfl hL.1 hL ⟨ε, hε⟩ hx⟩

/-- From index `1` on the signs of the brackets cancel: the augmentation vanishes. -/
theorem asFiltrationFrom_le_ker_augmentation {k : ℕ} (hk : 0 < k) :
    asFiltrationFrom R k ≤ LinearMap.ker (homologySphereAugmentation R) :=
  iSup₂_le fun _ hj => Manifold3.asFiltration_le_ker_augmentation R (hk.trans_le hj)

/-- A bracket of a boundary link with at least `k` components lies at index `k`. -/
theorem boundaryFiltration_le_asFiltrationFrom {j k : ℕ} (h : k ≤ j) :
    boundaryFiltration R j ≤ asFiltrationFrom R k :=
  (boundaryFiltration_le_asFiltration j).trans (asFiltration_le_asFiltrationFrom R h)

/-- A knot with framing `±1` changes the class of its homology sphere by an element of index
`1`: the class of `M` and that of the surgery `W` agree in the first step. -/
theorem sub_mem_asFiltrationFrom_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
      Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ asFiltrationFrom R 1 :=
  asFiltration_le_asFiltrationFrom R le_rfl (sub_mem_asFiltration_one R hM hW T hT hS).1

/-- **The invariants of type `m` of the source.**  A linear form vanishes at index `m + 1` exactly
when, for every algebraically split unit-framed link with `m + 1` components in a homology sphere
and all the results `W s` of the surgeries on its sublinks, the empty one included, the values
at the `W s`, with the sign of the parity of `s`, add up to zero. -/
theorem asFiltrationFrom_succ_le_ker_iff (m : ℕ) (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    asFiltrationFrom R (m + 1) ≤ LinearMap.ker v ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3) (L : Knot.Link (𝓡 3) M.carrier (m + 1))
        (T : Knot.Tube L), IsAlgebraicallySplit L → T.HasUnitFraming →
        ∀ (W : Finset (Fin (m + 1)) → BordismB.ClosedOrientedManifold 3)
          (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier),
          (∀ s : Finset (Fin (m + 1)),
            Clasper.IsTubeSurgery M.orientation (fun i : s => T i) (W s).orientation) →
          ∑ s : Finset (Fin (m + 1)),
            (-1 : R) ^ s.card * v (Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) = 0 := by
  constructor
  · intro h M L T hL hT W hW hS
    simpa only [map_sum, map_smul, smul_eq_mul] using
      LinearMap.mem_ker.1 (h (isLinkBracket_mem_asFiltrationFrom R le_rfl hL.1 hL hT
        ⟨W, hW, hS, rfl⟩))
  · intro h
    rw [asFiltrationFrom_eq_asFiltration]
    refine Submodule.span_le.2 ?_
    rintro x ⟨M, L, T, -, hL, hT, W, hW, hS, rfl⟩
    simpa only [SetLike.mem_coe, LinearMap.mem_ker, map_sum, map_smul, smul_eq_mul] using h M L T hL hT W hW hS

/-- Link: these forms are the finite type invariants of degree `m` by algebraically split
links. -/
theorem asFiltrationFrom_succ_le_ker_iff_isFiniteType (m : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    asFiltrationFrom R (m + 1) ≤ LinearMap.ker v ↔
      IsFiniteTypeOfDegree (asFiltration R) m v := by
  rw [asFiltrationFrom_eq_asFiltration]
  exact ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩

/-- The quotient by the index `m + 1` has these forms as its dual space: each of them factors
through it in exactly one way, and every form on the quotient gives one. -/
theorem existsUnique_comp_mkQ_iff (m : ℕ) (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    (∃! φ : (HomologySphereClass →₀ R) ⧸ asFiltrationFrom R (m + 1) →ₗ[R] R,
        v = φ.comp (asFiltrationFrom R (m + 1)).mkQ) ↔
      IsFiniteTypeOfDegree (asFiltration R) m v := by
  rw [← asFiltrationFrom_succ_le_ker_iff_isFiniteType]
  constructor
  · rintro ⟨φ, rfl, -⟩ x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]
  · intro h
    exact ⟨(asFiltrationFrom R (m + 1)).liftQ v h, (Submodule.liftQ_mkQ _ _ h).symm,
      fun φ hφ => Submodule.linearMap_qext _ (hφ.symm.trans (Submodule.liftQ_mkQ _ _ h).symm)⟩

end Manifold3.AsFiltrationFromSanity

end
