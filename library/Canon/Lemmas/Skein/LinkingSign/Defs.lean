/-
Linking transports of a family of bands and the push-off sign of a framed link.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Skein.FramedLink

/-!
# Linking transports and the push-off sign

Let `b` be a family of bands in a manifold `M`, with centre lines `s ↦ b i (s, 0)`.

* `Skein.coreSet b` is the union of the centre lines and `Skein.coreSetOff b i` the union of the
  centre lines of the bands other than the `i`-th.
* A *linking transport* of `b` (`Skein.IsLinkingTransport`) is a path transport with values in
  the signs `ℤˣ` on the complement of the centre lines which does not extend over any of them:
  for no `i` is it the restriction of a path transport on the complement of the other centre
  lines.  Its value on a loop is the parity of the linking number of the loop with the centre
  lines, and a transport is a linking transport exactly when its value on the small circles
  around every centre line is `-1`.
* `Skein.IsBandFamily.levelLoop hb i t` is the closed curve `s ↦ b i (s, t)`, a loop of `M`,
  and `Skein.IsBandFamily.edgeLoop hb i` the upper edge `s ↦ b i (s, 1)` of the `i`-th band, a
  loop in the complement of the centre lines: the centre line pushed off itself along the band.
* `Skein.IsBandFamily.pushOffSign hb τ` is the product of the values of the transport `τ` on
  the upper edges of the bands: for a linking transport, the parity of the total linking number
  of the centre lines with their push-offs.
* `Skein.IsBandFamily.IsNull hb`: the centre lines are null-homologous modulo two together,
  every path transport of `M` with values in `ℤˣ` having the product `1` over them.
* `Skein.FramedLink.IsNull L`: the framed link `L` is null-homologous modulo two.
* `Skein.FramedLink.pushOffSign L`: the push-off sign of some family of bands sweeping out the
  framed link `L` and some linking transport of it, and `1` if there is none.

In an oriented three-manifold a null family has a linking transport, any two of its linking
transports differ by the restriction of a transport of `M`, so that the push-off sign of a null
family does not depend on the linking transport, and it depends only on the set swept out by
the family; these facts are proved in the other files of this folder.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The union of the centre lines `s ↦ b i (s, 0)` of a family of bands. -/
def coreSet (b : Fin n → ℝ × ℝ → M) : Set M :=
  {x | ∃ i s, b i (s, 0) = x}

/-- The union of the centre lines of the bands of a family other than the `i`-th. -/
def coreSetOff (b : Fin n → ℝ × ℝ → M) (i : Fin n) : Set M :=
  {x | ∃ j s, j ≠ i ∧ b j (s, 0) = x}

omit [TopologicalSpace M] in
/-- The centre lines of the bands other than the `i`-th are among the centre lines. -/
theorem coreSetOff_subset_coreSet (b : Fin n → ℝ × ℝ → M) (i : Fin n) :
    coreSetOff b i ⊆ coreSet b := fun _ ⟨j, s, _, h⟩ => ⟨j, s, h⟩

/-- The inclusion of the complement of all centre lines of a family of bands into the complement
of the centre lines other than the `i`-th. -/
def coreComplInclusion (b : Fin n → ℝ × ℝ → M) (i : Fin n) :
    C(↥(coreSet b)ᶜ, ↥(coreSetOff b i)ᶜ) :=
  ⟨Set.inclusion (compl_subset_compl.2 (coreSetOff_subset_coreSet b i)),
    continuous_inclusion _⟩

/-- A **linking transport** of a family of bands: a path transport with values in the signs on
the complement of the centre lines which, for every `i`, is not the restriction of a path
transport on the complement of the centre lines other than the `i`-th. -/
def IsLinkingTransport (b : Fin n → ℝ × ℝ → M) (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ) : Prop :=
  ∀ i, ¬∃ ρ : PathTransport ↥(coreSetOff b i)ᶜ ℤˣ, ρ.comap (coreComplInclusion b i) = τ

namespace IsBandFamily

variable {b : Fin n → ℝ × ℝ → M}

/-- The centre lines of a family of bands form a compact set. -/
theorem isCompact_coreSet (hb : IsBandFamily I b) : IsCompact (coreSet b) := by
  have h : coreSet b = ⋃ i, (fun s : ℝ => b i (s, 0)) '' Icc 0 1 := by
    ext x
    simp only [coreSet, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, s, rfl⟩
      refine ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have hper : ∀ (k : ℕ) (u : ℝ), b i (u + k, 0) = b i (u, 0) := by
        intro k
        induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u
          rw [Nat.cast_succ, ← add_assoc, hb.2.1, ih]
      have hperz : ∀ (k : ℤ) (u : ℝ), b i (u + k, 0) = b i (u, 0) := by
        intro k u
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
        · exact_mod_cast hper m u
        · have := hper m (u + ((-(m : ℤ) : ℤ) : ℝ))
          rw [← this]
          congr 2
          push_cast
          ring
      have := hperz ⌊s⌋ (Int.fract s)
      rw [Int.fract_add_floor] at this
      exact this.symm
    · rintro ⟨i, s, -, rfl⟩
      exact ⟨i, s, rfl⟩
  rw [h]
  refine isCompact_iUnion fun i => isCompact_Icc.image ?_
  exact (hb.1 i).continuous.comp (by fun_prop)

/-- The centre lines of a family of bands in a Hausdorff manifold form a closed set. -/
theorem isClosed_coreSet [T2Space M] (hb : IsBandFamily I b) : IsClosed (coreSet b) :=
  hb.isCompact_coreSet.isClosed

/-- A point of a band which is not on its centre line is on no centre line. -/
theorem notMem_coreSet (hb : IsBandFamily I b) (i : Fin n) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1)
    (ht0 : t ≠ 0) : b i (s, t) ∉ coreSet b := by
  rintro ⟨j, s', h⟩
  exact ht0 (hb.2.2.2.1 j i s' 0 s t (by simp) ht h).2.1.symm

/-- The closed curve `s ↦ b i (s, t)` of the `i`-th band of a family at the level `t`, as a
loop of the manifold; the level `0` is the centre line. -/
def levelLoop (hb : IsBandFamily I b) (i : Fin n) (t : ℝ) : Path (b i (0, t)) (b i (0, t)) where
  toFun s := b i (s, t)
  continuous_toFun := (hb.1 i).continuous.comp (by fun_prop)
  source' := rfl
  target' := by
    have h := hb.2.1 i 0 t
    rw [zero_add] at h
    exact h

/-- The upper edge `s ↦ b i (s, 1)` of the `i`-th band of a family, as a loop in the complement
of the centre lines: the centre line pushed off itself along the band. -/
def edgeLoop (hb : IsBandFamily I b) (i : Fin n) :
    Path (⟨b i (0, 1), hb.notMem_coreSet i 0 (by simp) one_ne_zero⟩ : ↥(coreSet b)ᶜ)
      ⟨b i (0, 1), hb.notMem_coreSet i 0 (by simp) one_ne_zero⟩ :=
  (hb.levelLoop i 1).subtypeMk fun s => hb.notMem_coreSet i s (by simp) one_ne_zero

/-- The points of the upper edge. -/
@[simp]
theorem coe_edgeLoop_apply (hb : IsBandFamily I b) (i : Fin n) (s : unitInterval) :
    (hb.edgeLoop i s : M) = b i (s, 1) :=
  rfl

/-- The **push-off sign** of a family of bands with respect to a path transport on the
complement of its centre lines: the product of the values of the transport on the upper edges
of the bands. -/
def pushOffSign (hb : IsBandFamily I b) (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ) : ℤˣ :=
  ∏ i, τ.toFun (hb.edgeLoop i)

/-- The centre lines of a family of bands are null-homologous modulo two, taken together: every
path transport of the manifold with values in the signs has the product `1` over them. -/
def IsNull (hb : IsBandFamily I b) : Prop :=
  ∀ ρ : PathTransport M ℤˣ, ∏ i, ρ.toFun (hb.levelLoop i 0) = 1

end IsBandFamily

/-- The framed link `L` is null-homologous modulo two: the centre lines of every family of bands
which sweeps out `L` are null-homologous modulo two, taken together. -/
def FramedLink.IsNull (L : FramedLink I M) : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b), (L : Set M) = bandSet b → hb.IsNull

open Classical in
/-- The **push-off sign** of a framed link: the push-off sign of a family of bands which sweeps
out the link with respect to a linking transport of the family, and `1` if no family of bands
sweeping out the link has a linking transport.  For a link which is null-homologous modulo two
in an oriented three-manifold there are such a family and transport and the sign does not depend
on them; it is the parity of the total linking number of the link with its push-off. -/
def FramedLink.pushOffSign (L : FramedLink I M) : ℤˣ :=
  if h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ
  then h.choose_spec.choose_spec.choose.pushOffSign h.choose_spec.choose_spec.choose_spec.choose
  else 1

/-- The push-off sign of a family of bands which sweeps out the empty set is `1`: the family has
no band. -/
theorem IsBandFamily.pushOffSign_eq_one_of_bandSet_eq_empty {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ) (h : bandSet b = ∅) :
    hb.pushOffSign τ = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have hi : b i (0, 0) ∈ bandSet b := ⟨i, 0, 0, by simp, rfl⟩
  rw [h] at hi
  exact hi.elim

/-- The push-off sign of the empty framed link is `1`. -/
theorem FramedLink.pushOffSign_empty [IsManifold I ∞ M] [T2Space M] : (∅ : FramedLink I M).pushOffSign = 1 := by
  unfold FramedLink.pushOffSign
  split_ifs with h
  · exact IsBandFamily.pushOffSign_eq_one_of_bandSet_eq_empty _ _
      (h.choose_spec.choose_spec.choose_spec.choose_spec.1.symm.trans FramedLink.coe_empty)
  · rfl

end Skein
