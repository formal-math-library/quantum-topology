/-
The inverted pair of an interval bundle piece.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.InvertedPair
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.KindTest
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossTests

/-!
# Interval bundle pieces against the other kinds

The mirror group of a piece with a boundary group of finite index has two odd involutions with a
product kept up to inversion.  So the piece has no signed homeomorphism to or from a split piece,
nor, as it has sides, to or from a closed one.

## Main results

* `LowDimensionalTopology.Refuter.exists_invertedPair_of_bundle`.
* `LowDimensionalTopology.Refuter.not_signedHomeo_bundle_split`,
  `LowDimensionalTopology.Refuter.not_signedHomeo_closed_bundle`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.IBundle
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Canon (manifoldBoundary)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {x y : PieceInput} {a : ℕ} {P : List (List ℕ)}

/-- The index of a boundary group is that of the boundary loops at a joined point. -/
theorem index_boundaryGroups {M : Type} [TopologicalSpace M] {x₀ : M} {ι : Type}
    {p : ι → manifoldBoundary 3 M} (γ : ∀ i, Path (p i : M) x₀) (j : ι)
    {q : manifoldBoundary 3 M} (l : Joined q (p j)) :
    (boundaryGroups p γ j).index = (FundamentalGroup.map (boundaryIncl M) q).range.index :=
  (Subgroup.index_map_equiv _ (fundamentalGroupMulEquivOfPath (γ j))).trans
    (index_range_eq_of_path l.somePath)

/-- **A piece with a boundary group of finite index has an inverted pair.** -/
theorem exists_invertedPair_of_bundle (hx : IsPiece x) (hfin : HasFiniteIndexBoundary x.space)
    (hP : treeTest x.1 a P = true) {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) :
    ∃ r r', r * r = 1 ∧ π r ≠ 1 ∧ r' * r' = 1 ∧ π r' ≠ 1 ∧ r ≠ r' ∧
      ∀ g, g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹ := by
  obtain ⟨B⟩ := hx.exists_boundaryModel hP
  have hidx : ∀ (j : Fin B.num) {v : ℕ} {hv : SameMember x.sides v v},
      Joined (labelVertex hv) (labelVertex (B.rep_mem j)) →
        (boundaryGroups B.point B.path j).index =
          (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.index :=
    fun j _ _ h => index_boundaryGroups B.path j (h.map hx.boundaryEquiv.symm.continuous)
  suffices key : ∃ r r' : MirrorGroup (boundaryGroups B.point B.path), r * r = 1 ∧
      MirrorGroup.parity _ r ≠ 1 ∧ r' * r' = 1 ∧ MirrorGroup.parity _ r' ≠ 1 ∧ r ≠ r' ∧
        ∀ g, g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹ by
    obtain ⟨r, r', hr, hodd, hr', hodd', hne, hg⟩ := key
    let φ : pieceGroup x P ≃* MirrorGroup (boundaryGroups B.point B.path) := B.equiv
    have hπφ : ∀ z, π z = MirrorGroup.parity _ (φ z) := fun z => by rw [B.eq_parity hπ]; rfl
    refine ⟨φ.symm r, φ.symm r', by rw [← map_mul, hr, map_one], by simpa [hπφ] using hodd,
      by rw [← map_mul, hr', map_one], by simpa [hπφ] using hodd',
      fun h => hne (φ.symm.injective h), fun g => ?_⟩
    obtain ⟨g, rfl⟩ := φ.symm.surjective g
    simpa only [← map_mul, ← map_inv, φ.symm.injective.eq_iff] using hg g
  obtain ⟨v, hv, ⟨hall, h2, -⟩ | ⟨hbv, w, hw, hvw, hor, hbw⟩⟩ := hx.exists_label_bundle hfin
  · obtain ⟨i, -⟩ := (B.exists_joined (labelVertex hv)).exists
    have : Subsingleton (Fin B.num) := ⟨fun j k =>
      (B.exists_joined (labelVertex hv)).unique (hall _).symm (hall _).symm⟩
    exact MirrorGroup.exists_invertedPair_of_index_two ((hidx i (hall _)).trans h2)
  · obtain ⟨i, hi⟩ := (B.exists_joined (labelVertex hv)).exists
    obtain ⟨j, hj⟩ := (B.exists_joined (labelVertex hw)).exists
    have htop : ∀ (k : Fin B.num) {u : ℕ} {hu : SameMember x.sides u u},
        Function.Bijective (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hu)) →
          Joined (labelVertex hu) (labelVertex (B.rep_mem k)) →
            boundaryGroups B.point B.path k = ⊤ := fun k _ _ hb h => by
      rw [← Subgroup.index_eq_one, hidx k h, Subgroup.index_eq_one]
      exact MonoidHom.range_eq_top.2 hb.2
    refine MirrorGroup.exists_invertedPair_of_top (i := i) (j := j)
      (fun h => hvw (hi.symm.trans (h ▸ hj))) (fun k => ?_) (htop i hbv hi.symm)
      (htop j hbw hj.symm)
    exact (hor (labelVertex (B.rep_mem k))).imp
      (fun h => (B.exists_joined (labelVertex hv)).unique h.symm hi)
      fun h => (B.exists_joined (labelVertex hw)).unique h.symm hj

variable {e : Bool}

/-- **An interval bundle piece has no signed homeomorphism to or from a split piece.** -/
theorem not_signedHomeo_bundle_split {τ : Type} [Primcodable τ] (T : KindTest τ)
    {s : BundleCert} {t : SplitSide (List τ)} (hx : IsPiece x) (hy : IsPiece y)
    (hs : bundleTest x s = true) (ht : sideTest T.vertexTest y t = true) :
    ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e := by
  have hP := (bundleTest_iff.1 hs).2.2.1
  obtain ⟨π, hπ⟩ := exists_isMirrorParity hP
  obtain ⟨r, r', hr, hodd, hr', hodd', hne, hpair⟩ :=
    exists_invertedPair_of_bundle hx (hasFiniteIndexBoundary_of_bundleTest hx hs) hP hπ
  exact not_signedHomeo_pair_split T (fun _ _ _ _ h => h.invertedPair) hx hy hP hπ hr hodd
    hr' hodd' hne hpair ht

/-- **A closed special piece has no signed homeomorphism to or from an interval bundle piece.** -/
theorem not_signedHomeo_closed_bundle {s : ClosedCert} {t : BundleCert} (hx : IsPiece x)
    (hy : IsPiece y) (hs : closedKindTest x s = true) (ht : bundleTest y t = true) :
    ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e := by
  simp only [closedKindTest, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hxs, -⟩, htree⟩, -⟩ := hs
  exact not_signedHomeo_of_sides hx hy htree (bundleTest_iff.1 ht).2.2.1 hxs
    (sideList_ne_nil_of_bundleTest ht)

end LowDimensionalTopology.Refuter
