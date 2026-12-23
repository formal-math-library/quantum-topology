/-
Tests of `Manifold3.ohtsukiFiltration`: its generators; the term of index zero is the whole
group; the terms decrease; the terms of positive index lie in the kernel of the augmentation and
contain no class of a homology sphere; the class of the 3-sphere minus the class of the surgery
on the trefoil with framing one is a non-zero element of the term of index one; the link with the
finite type invariants; the filtration by boundary links lies inside.
-/
import Canon.Manifold3.OhtsukiFiltration
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration

namespace Manifold3.OhtsukiFiltrationSanity

open scoped Manifold ContDiff

open FiniteTypeSanity

/-- The generators: the alternating sum of an algebraically split link with `k` components and
framings `±1` in an integral homology sphere lies in the term of index `k`. -/
theorem mem_ohtsukiFiltration_of_isLinkBracket {k : ℕ} {M : BordismB.ClosedOrientedManifold 3}
    {L : Knot.Link (𝓡 3) M.carrier k} (T : Knot.Tube L)
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (hL : IsAlgebraicallySplit L)
    (hT : T.HasUnitFraming) {x : HomologySphereClass →₀ ℤ} (hx : IsLinkBracket ℤ T x) :
    x ∈ ohtsukiFiltration k :=
  Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩

/-- The term of index `k` is the smallest subgroup that contains these alternating sums: it lies
in every subgroup that contains them. -/
theorem ohtsukiFiltration_le_iff {k : ℕ} (N : Submodule ℤ (HomologySphereClass →₀ ℤ)) :
    ohtsukiFiltration k ≤ N ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3) (L : Knot.Link (𝓡 3) M.carrier k)
        (T : Knot.Tube L) (x : HomologySphereClass →₀ ℤ),
        IsIntegralHomologySphere (𝓡 3) M.carrier → IsAlgebraicallySplit L → T.HasUnitFraming →
          IsLinkBracket ℤ T x → x ∈ N := by
  constructor
  · intro h M L T x hM hL hT hx
    exact h (mem_ohtsukiFiltration_of_isLinkBracket T hM hL hT hx)
  · intro h
    refine Submodule.span_le.2 ?_
    rintro x ⟨M, L, T, hM, hL, hT, hx⟩
    exact h M L T x hM hL hT hx

/-- The filtration starts with the whole group: `F_0 = ℤℳ`. -/
theorem ohtsukiFiltration_zero : ohtsukiFiltration 0 = ⊤ :=
  asFiltration_zero_eq_top ℤ

/-- The subgroups form a filtration: each term contains all later ones.  Surgery on the last
component splits the alternating sum of a link with `k + 1` components into two alternating sums
of links with `k` components. -/
theorem antitone_ohtsukiFiltration : Antitone ohtsukiFiltration :=
  antitone_asFiltration ℤ

/-- An invariant of degree `k` is of every higher degree. -/
theorem ohtsukiFiltration_succ_le_ker_of_le {k m : ℕ} (hkm : k ≤ m)
    {v : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ} (hv : ohtsukiFiltration (k + 1) ≤ LinearMap.ker v) :
    ohtsukiFiltration (m + 1) ≤ LinearMap.ker v :=
  (antitone_ohtsukiFiltration (Nat.succ_le_succ hkm)).trans hv

/-- From index `1` on, the terms lie in the kernel of the augmentation, the linear form with the
value `1` on every homology sphere: the signs of an alternating sum cancel. -/
theorem ohtsukiFiltration_le_ker_augmentation {k : ℕ} (hk : 0 < k) :
    ohtsukiFiltration k ≤ LinearMap.ker (homologySphereAugmentation ℤ) :=
  asFiltration_le_ker_augmentation ℤ hk

/-- Non-example. The class of a homology sphere lies in no term of positive index. -/
theorem single_notMem_ohtsukiFiltration {k : ℕ} (hk : 0 < k) (c : HomologySphereClass) :
    Finsupp.single c (1 : ℤ) ∉ ohtsukiFiltration k :=
  single_notMem_asFiltration hk c

/-- The first step of the filtration is strict: `F_1` is a proper subgroup of `F_0`. -/
theorem ohtsukiFiltration_one_lt_zero : ohtsukiFiltration 1 < ohtsukiFiltration 0 := by
  rw [ohtsukiFiltration_zero]
  refine lt_top_iff_ne_top.2 fun h => ?_
  have h1 := single_notMem_ohtsukiFiltration one_pos HomologySphereClass.unitSphere
  rw [h] at h1
  exact h1 Submodule.mem_top

/-- A knot with framing `±1` in a homology sphere `M` gives an element of `F_1`: the class of
`M` minus the class of the homology sphere `W` obtained from `M` by surgery along the knot. -/
theorem sub_mem_ohtsukiFiltration_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : ℤ) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ ohtsukiFiltration 1 :=
  (sub_mem_asFiltration_one ℤ hM hW T hT hS).1

/-- Value. The term `F_1` is not zero: surgery on the 3-sphere along the trefoil with framing
`1` gives a homology sphere `W` that is not the 3-sphere, and the class of the 3-sphere minus the
class of `W` is a non-zero element of `F_1`. -/
theorem exists_ne_zero_mem_ohtsukiFiltration_one :
    ∃ x ∈ ohtsukiFiltration 1, x ≠ 0 := by
  obtain ⟨T, W, hW, -, hT, hne, hS, -⟩ := exists_isLinkBracket_trefoil ℤ
  refine ⟨_, sub_mem_ohtsukiFiltration_one (M := sphere) isIntegralHomologySphere_sphere hW T hT hS,
    fun h => ?_⟩
  have h1 := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) (sub_eq_zero.1 h)
  exact hne h1.symm

/-- The invariants of finite type: a linear form on `ℤℳ` vanishes on `F_{k+1}` exactly when it
is a finite type invariant of degree `k` for the filtration by algebraically split links. -/
theorem ohtsukiFiltration_succ_le_ker_iff (k : ℕ)
    (v : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ) :
    ohtsukiFiltration (k + 1) ≤ LinearMap.ker v ↔
      IsFiniteTypeOfDegree (asFiltration ℤ) k v :=
  ⟨fun h => ⟨Or.inl rfl, h⟩, fun h => h.2⟩

/-- The alternating sums of boundary links lie in the filtration: a boundary link is
algebraically split. -/
theorem boundaryFiltration_le_ohtsukiFiltration (k : ℕ) :
    boundaryFiltration ℤ k ≤ ohtsukiFiltration k :=
  boundaryFiltration_le_asFiltration k

end Manifold3.OhtsukiFiltrationSanity
