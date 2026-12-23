/-
Unions of sequences of compact manifolds with proper maps.
-/
import Canon.Lemmas.Manifold.IncreasingUnion
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Unions of compact manifolds

Let every member of a sequence of compact manifolds be glued to something along a part of its
boundary, the wall, to give the next one, whose wall is away from it.  The members without their
walls are an increasing sequence of open parts of a manifold, which need not be compact.  If the
members are mapped to a space `X`, and what is glued to them is sent farther and farther away, the
map of the union is proper.

## Main results

* `Manifold.exists_properUnion`
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **The union of a sequence of compact manifolds with proper maps.**  Let `κ n` map the compact
oriented manifold `A n` into the next one, injectively, off the closed set `V n` as a local
diffeomorphism that preserves the orientations, and away from `V (n + 1)`.  Let the maps `F n` of
the manifolds to `X` be compatible with these maps, and let `F (n + 1)` send only points of `A n` to
the member `K n` of an exhaustion of `X`.  Then there are an oriented manifold `W` with a proper map
`G` to `X` and injective maps `ι n` of the manifolds to `W`, compatible with all these maps, which
off `V n` are local diffeomorphisms that preserve the orientations; the points that `G` sends to
`K n` lie in the image of `ι n`. -/
theorem exists_properUnion {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : ℕ → Type}
    [∀ n, TopologicalSpace (A n)] [∀ n, T2Space (A n)] [∀ n, CompactSpace (A n)]
    [∀ n, ChartedSpace H (A n)] [∀ n, IsManifold I ∞ (A n)] [∀ n, IsManifold I 1 (A n)]
    (o : ∀ n, Orientation I (A n)) {V : ∀ n, Set (A n)} (hV : ∀ n, IsClosed (V n))
    {κ : ∀ n, C(A n, A (n + 1))} (hκ : ∀ n, Injective (κ n))
    (hκd : ∀ n, ∀ a ∉ V n, IsLocalDiffeomorphAt I I ∞ (κ n) a ∧
      (o n).PreservesAt (o (n + 1)) (κ n) a)
    (hκV : ∀ n a, κ n a ∉ V (n + 1)) {X : Type*} [TopologicalSpace X] [T2Space X]
    (K : CompactExhaustion X) {F : ∀ n, C(A n, X)} (hF : ∀ n a, F (n + 1) (κ n a) = F n a)
    (hFK : ∀ n a, F (n + 1) a ∈ K n → a ∈ range (κ n)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace H W)
      (_ : IsManifold I ∞ W) (_ : IsManifold I 1 W) (oW : Orientation I W)
      (ι : ∀ n, C(A n, W)) (G : C(W, X)), IsProperMap G ∧ (∀ n a, ι (n + 1) (κ n a) = ι n a) ∧
        (∀ n, Injective (ι n)) ∧
        (∀ n, ∀ a ∉ V n, IsLocalDiffeomorphAt I I ∞ (ι n) a ∧ (o n).PreservesAt oW (ι n) a) ∧
        (∀ n a, G (ι n a) = F n a) ∧ ∀ n w, G w ∈ K n → w ∈ range (ι n) := by
  let O : ∀ n, Opens (A n) := fun n => ⟨(V n)ᶜ, (hV n).isOpen_compl⟩
  have hO : ∀ n, ∀ a : O n, (a : A n) ∉ V n := fun n a => a.2
  let k : ∀ n, O n → O (n + 1) := fun n a => ⟨κ n a, hκV n a⟩
  have hkd : ∀ n, IsLocalDiffeomorph I I ∞ (k n) := fun n =>
    isLocalDiffeomorph_codRestrict_opens (f := fun a : O n => κ n a)
      (fun a => (isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (O n) a).comp I _
        (hκd n a (hO n a)).1) (O (n + 1)) fun a => hκV n a
  obtain ⟨W, _, _, _, _, _, oW, p, hp, hpi, hpd, hpo, hcov⟩ := exists_increasingUnion (I := I)
    (fun n => O n) (fun n => (o n).restrictOpens (O n)) k
    (fun n a b h => Subtype.ext (hκ n (congrArg Subtype.val h))) hkd
    fun n => Orientation.preserves_restrictOpens_of_comp (j := κ n) (fun _ => rfl)
      (fun v => (hkd n v).mdifferentiableAt (by simp))
      (fun a ha => (hκd n a ha).1.mdifferentiableAt (by simp)) fun a ha => (hκd n a ha).2
  -- the maps of the pieces
  let ι : ∀ n, C(A n, W) := fun n => ⟨fun a => p (n + 1) ⟨κ n a, hκV n a⟩,
    (hpd (n + 1)).contMDiff.continuous.comp ((κ n).continuous.subtype_mk _)⟩
  have hιp : ∀ n (a : O n), ι n a = p n a := fun n a => hp n a
  have hικ : ∀ n a, ι (n + 1) (κ n a) = ι n a := fun n a => hιp (n + 1) ⟨κ n a, hκV n a⟩
  have hιi : ∀ n, Injective (ι n) := fun n a b h =>
    hκ n (congrArg Subtype.val (hpi (n + 1) h))
  have hιd : ∀ n, ∀ a ∉ V n,
      IsLocalDiffeomorphAt I I ∞ (ι n) a ∧ (o n).PreservesAt oW (ι n) a := fun n a ha => by
    have h1 := isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (O n) ⟨a, ha⟩
    have h2 : ι n ∘ (Subtype.val : O n → A n) = p n := funext (hιp n)
    have h3 : IsLocalDiffeomorphAt I I ∞ (ι n) a := h1.of_comp_right (h2 ▸ hpd n _)
    exact ⟨h3, ((o n).restrictOpens_preserves (O n) ⟨a, ha⟩).of_comp_right (h2 ▸ hpo n _)
      (h3.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  -- every point lies in all late pieces
  have hup : ∀ {m n} (h : m ≤ n) (a : A m), ∃ b, ι n b = ι m a ∧ F n b = F m a :=
    fun {m n} h a => by
      induction n, h using Nat.le_induction with
      | base => exact ⟨a, rfl, rfl⟩
      | succ n h ih =>
        obtain ⟨b, hb, hb'⟩ := ih
        exact ⟨κ n b, (hικ n b).trans hb, (hF n b).trans hb'⟩
  have hcov' : ∀ w, ∃ n a, ι n a = w := fun w => by
    obtain ⟨n, a, ha⟩ := hcov w
    exact ⟨n, a, (hιp n a).trans ha⟩
  choose c q hq using hcov'
  have hG : ∀ n a, F (c (ι n a)) (q (ι n a)) = F n a := fun n a => by
    obtain ⟨b, hb, hb'⟩ := hup (le_max_left n (c (ι n a))) a
    obtain ⟨d, hd, hd'⟩ := hup (le_max_right n (c (ι n a))) (q (ι n a))
    rw [← hd', ← hb', hιi _ (hd.trans ((hq _).trans hb.symm))]
  let G : C(W, X) := ⟨fun w => F (c w) (q w), continuous_iff_continuousAt.2 fun w => by
    obtain ⟨n, a, rfl⟩ := hcov w
    have h1 : IsOpenEmbedding (p n) := .of_continuous_injective_isOpenMap
      (hpd n).contMDiff.continuous (hpi n) (hpd n).isOpenMap
    refine h1.continuousAt_iff.1 ?_
    have h2 : (fun w => F (c w) (q w)) ∘ p n = fun a : O n => F n a := funext fun b => by
      rw [comp_apply, ← hιp, hG]
    rw [h2]
    exact ((F n).continuous.comp continuous_subtype_val).continuousAt⟩
  have hdown : ∀ {n m} (h : n ≤ m) (a : A m), F m a ∈ K n → ι m a ∈ range (ι n) :=
    fun {n m} h a ha => by
      induction m, h using Nat.le_induction with
      | base => exact mem_range_self a
      | succ m h ih =>
        obtain ⟨b, rfl⟩ := hFK m a (K.subset h ha)
        rw [hικ]
        exact ih b (hF m b ▸ ha)
  have hGK : ∀ n w, G w ∈ K n → w ∈ range (ι n) := fun n w hw => by
    obtain ⟨m, a, rfl⟩ : ∃ m a, ι m a = w := ⟨_, _, hq w⟩
    rcases le_total m n with h | h
    · obtain ⟨b, hb, -⟩ := hup h a
      exact ⟨b, hb⟩
    · exact hdown h a (hG m a ▸ hw)
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨K (n + 1), K.isCompact _, mem_interior_iff_mem_nhds.1 (K.subset_interior_succ n hn)⟩⟩
  refine ⟨W, _, inferInstance, _, inferInstance, inferInstance, oW, ι, G,
    isProperMap_iff_isCompact_preimage.2 ⟨G.continuous, fun L hL => ?_⟩, hικ, hιi, hιd, hG, hGK⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
  exact (isCompact_range (ι n).continuous).of_isClosed_subset (hL.isClosed.preimage G.continuous)
    fun w hw => hGK n w (hn hw)

end Manifold
