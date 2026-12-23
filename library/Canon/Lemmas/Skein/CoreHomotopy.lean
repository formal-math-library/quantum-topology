/-
Framed links with freely homotopic core curves, and realisation of families of closed curves.
-/
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.RealiseCurves
import Canon.Lemmas.Skein.Stack

/-!
# Framed links with homotopic core curves

Two framed links have *homotopic cores* when their core curves can be listed so that
corresponding curves are freely homotopic.  At `A = -1` such links have the same class in the
skein module.  The relation is transitive, contains isotopy and respects disjoint unions.  In a
three-manifold, connected or not, every finite family of closed curves is freely homotopic to the
core curves of a framed link; hence any two framed links can be moved apart, keeping the
homotopy classes of their cores.

## Main definitions and results

* `Skein.FramedLink.HasHomotopicCores`: the relation.
* `Skein.FramedLink.HasHomotopicCores.mk_eq`: such links have the same class at `A = -1`.
* `Skein.FramedLink.exists_hasHomotopicCores_disjoint`: moving two framed links apart.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace FramedLink

/-- Two framed links have homotopic cores when they have core curves listed so that corresponding
curves are freely homotopic. -/
def HasHomotopicCores (L L' : FramedLink I M) : Prop :=
  ∃ (n : ℕ) (c c' : Fin n → C(Circle, M)), L.HasCores c ∧ L'.HasCores c' ∧
    ∀ i, (c i).Homotopic (c' i)

/-- Core curves matched by a bijection up to homotopy and reversal make the cores homotopic. -/
theorem HasCores.exists_homotopic_of_equiv {L' : FramedLink I M} {n n' : ℕ}
    {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)}
    (h' : L'.HasCores c') (e : Fin n ≃ Fin n')
    (he : ∀ i, (c i).Homotopic (c' (e i)) ∨ (c i).Homotopic ((c' (e i)).comp Circle.invMap)) :
    ∃ c'' : Fin n → C(Circle, M), L'.HasCores c'' ∧ ∀ i, (c i).Homotopic (c'' i) := by
  classical
  refine ⟨_, (h'.reindex e).reverse {i | ¬ (c i).Homotopic (c' (e i))}, fun i => ?_⟩
  by_cases hi : (c i).Homotopic (c' (e i))
  · simp [hi]
  · simp [hi, (he i).resolve_left hi]

namespace HasHomotopicCores

variable {L L' L'' : FramedLink I M}

protected theorem refl (L : FramedLink I M) : L.HasHomotopicCores L :=
  let ⟨n, c, hc⟩ := L.exists_hasCores
  ⟨n, c, c, hc, hc, fun i => ContinuousMap.Homotopic.refl (c i)⟩

protected theorem symm (h : L.HasHomotopicCores L') : L'.HasHomotopicCores L :=
  let ⟨n, c, c', hc, hc', hcc'⟩ := h
  ⟨n, c', c, hc', hc, fun i => (hcc' i).symm⟩

/-- For given core curves of the first link, the second has homotopic core curves. -/
theorem exists_hasCores [T2Space M] (h : L.HasHomotopicCores L') {n : ℕ}
    {c : Fin n → C(Circle, M)} (hc : L.HasCores c) :
    ∃ c' : Fin n → C(Circle, M), L'.HasCores c' ∧ ∀ i, (c i).Homotopic (c' i) := by
  obtain ⟨m, d, d', hd, hd', hdd'⟩ := h
  obtain ⟨e, he⟩ := hc.exists_equiv_homotopic hd
  exact hd'.exists_homotopic_of_equiv e fun i =>
    Circle.homotopic_or_inv_trans (he i) (Or.inl (hdd' (e i)))

protected theorem trans [T2Space M] (h : L.HasHomotopicCores L')
    (h' : L'.HasHomotopicCores L'') : L.HasHomotopicCores L'' := by
  obtain ⟨n, c, c', hc, hc', hcc'⟩ := h
  obtain ⟨c'', hc'', h''⟩ := h'.exists_hasCores hc'
  exact ⟨n, c, c'', hc, hc'', fun i => (hcc' i).trans (h'' i)⟩

/-- Isotopic framed links have homotopic cores. -/
theorem of_isotopic [T2Space M] (h : L.IsotopicB L') : L.HasHomotopicCores L' := by
  obtain ⟨n, c, hc⟩ := L.exists_hasCores
  obtain ⟨m, c', hc'⟩ := L'.exists_hasCores
  obtain ⟨e, he⟩ := hc.exists_equiv_homotopic_of_isotopic h hc'
  obtain ⟨c'', hc'', h''⟩ := hc'.exists_homotopic_of_equiv e he
  exact ⟨n, c, c'', hc, hc'', h''⟩

/-- At `A = -1`, framed links with homotopic cores have the same class. -/
theorem mk_eq [IsManifold I ∞ M] [T2Space M] (h : L.HasHomotopicCores L')
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] :
    SkeinModule.mk o R (-1) L = SkeinModule.mk o R (-1) L' :=
  let ⟨_, _, _, hc, hc', hcc'⟩ := h
  Homotopy.mk_eq_of_hasCores_of_homotopic o hE R hc hc' hcc'

end HasHomotopicCores

/-- The core curves of two disjoint framed links together are core curves of their union. -/
theorem HasCores.append_of_disjoint {L L' L'' : FramedLink I M} {n n' : ℕ}
    {c : Fin n → C(Circle, M)} {c' : Fin n' → C(Circle, M)} (h : L.HasCores c)
    (h' : L'.HasCores c') (hd : Disjoint (L : Set M) (L' : Set M))
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) : L''.HasCores (Fin.append c c') := by
  obtain ⟨b, hb, hL, hc⟩ := h
  obtain ⟨b', hb', hL', hc'⟩ := h'
  refine ⟨Fin.append b b', hb.append hb' (by rw [← hL, ← hL']; exact hd), ?_, fun i s => ?_⟩
  · rw [hu, hL, hL', bandSet_append]
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; exact hc i s
    | right j => rw [Fin.append_right, Fin.append_right]; exact hc' j s

/-- A framed link whose core curves are listed in two groups is the union of two disjoint framed
links with these core curves. -/
theorem HasCores.exists_union {L'' : FramedLink I M} {n n' : ℕ}
    {c : Fin (n + n') → C(Circle, M)} (h : L''.HasCores c) :
    ∃ L L' : FramedLink I M, L.HasCores (fun i => c (Fin.castAdd n' i)) ∧
      L'.HasCores (fun j => c (Fin.natAdd n j)) ∧
      Disjoint (L : Set M) (L' : Set M) ∧ (L'' : Set M) = (L : Set M) ∪ (L' : Set M) := by
  have := L''.isManifold
  have := L''.t2Space
  obtain ⟨b, hb, hL, hc⟩ := h
  have h1 : IsBandFamily I fun i : Fin n => b (Fin.castAdd n' i) :=
    hb.reindex (Fin.castAdd_injective n n')
  have h2 : IsBandFamily I fun j : Fin n' => b (Fin.natAdd n j) :=
    hb.reindex (Fin.natAdd_injective n' n)
  refine ⟨⟨bandSet fun i : Fin n => b (Fin.castAdd n' i), n, _, h1, rfl⟩,
    ⟨bandSet fun j : Fin n' => b (Fin.natAdd n j), n', _, h2, rfl⟩,
    ⟨_, h1, rfl, fun i s => hc _ s⟩, ⟨_, h2, rfl, fun j s => hc _ s⟩, ?_, ?_⟩
  · change Disjoint (bandSet fun i : Fin n => b (Fin.castAdd n' i))
      (bandSet fun j : Fin n' => b (Fin.natAdd n j))
    rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', hx⟩
    have h := congrArg Fin.val (hb.2.2.2.1 _ _ s t s' t' ht ht' hx.symm).1
    rw [Fin.val_castAdd, Fin.val_natAdd] at h
    exact absurd i.is_lt (by rw [h]; exact Nat.not_lt.2 (Nat.le_add_right n j))
  · change (L'' : Set M) = bandSet (fun i : Fin n => b (Fin.castAdd n' i)) ∪
      bandSet fun j : Fin n' => b (Fin.natAdd n j)
    rw [hL, ← bandSet_append, Fin.append_castAdd_natAdd]

/-- Disjoint unions of framed links with homotopic cores have homotopic cores. -/
theorem HasHomotopicCores.union {L L' L'' K K' K'' : FramedLink I M}
    (h : L.HasHomotopicCores K) (h' : L'.HasHomotopicCores K')
    (hd : Disjoint (L : Set M) (L' : Set M)) (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M))
    (hdK : Disjoint (K : Set M) (K' : Set M))
    (huK : (K'' : Set M) = (K : Set M) ∪ (K' : Set M)) : L''.HasHomotopicCores K'' := by
  obtain ⟨n, c, d, hc, hd', hcd⟩ := h
  obtain ⟨n', c', d', hc', hd'', hcd'⟩ := h'
  refine ⟨_, _, _, hc.append_of_disjoint hc' hd hu, hd'.append_of_disjoint hd'' hdK huK,
    fun i => ?_⟩
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]; exact hcd i
  | right j => rw [Fin.append_right, Fin.append_right]; exact hcd' j

/-- A framed link with cores homotopic to those of a disjoint union is a disjoint union of
framed links with cores homotopic to those of the parts. -/
theorem HasHomotopicCores.exists_parts [T2Space M] {L L' L'' K'' : FramedLink I M}
    (h : L''.HasHomotopicCores K'') (hd : Disjoint (L : Set M) (L' : Set M))
    (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) :
    ∃ K K' : FramedLink I M, L.HasHomotopicCores K ∧ L'.HasHomotopicCores K' ∧
      Disjoint (K : Set M) (K' : Set M) ∧ (K'' : Set M) = (K : Set M) ∪ (K' : Set M) := by
  obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
  obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
  obtain ⟨d, hd', hcd⟩ := h.exists_hasCores (hc.append_of_disjoint hc' hd hu)
  obtain ⟨K, K', hK, hK', hdK, huK⟩ := hd'.exists_union
  refine ⟨K, K', ⟨_, c, _, hc, hK, fun i => ?_⟩, ⟨_, c', _, hc', hK', fun j => ?_⟩, hdK, huK⟩
  · simpa using hcd (Fin.castAdd n' i)
  · simpa using hcd (Fin.natAdd n j)

/-- Framed links of an open subset with homotopic cores have homotopic cores in the manifold. -/
theorem HasHomotopicCores.subtype_val {U : TopologicalSpace.Opens M} {K K' : FramedLink I U}
    (h : K.HasHomotopicCores K') {L L' : FramedLink I M}
    (hL : (L : Set M) = Subtype.val '' (K : Set U))
    (hL' : (L' : Set M) = Subtype.val '' (K' : Set U)) : L.HasHomotopicCores L' := by
  have key : ∀ {n : ℕ} {c : Fin n → C(Circle, U)} {K : FramedLink I U} {L : FramedLink I M},
      K.HasCores c → (L : Set M) = Subtype.val '' (K : Set U) →
      L.HasCores fun i => (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)).comp (c i) := by
    intro n c K L hc hL
    obtain ⟨b, hb, hK, hcb⟩ := hc
    exact ⟨_, hb.subtype_val, by rw [hL, hK]; exact (bandSet_comp Subtype.val b).symm,
      fun i s => congrArg Subtype.val (hcb i s)⟩
  obtain ⟨n, c, c', hc, hc', hcc'⟩ := h
  exact ⟨n, _, _, key hc hL, key hc' hL',
    fun i => (ContinuousMap.Homotopic.refl _).comp (hcc' i)⟩

end FramedLink

/-- **Moving two links apart.**  In a three-manifold, connected or not, any two framed links have
homotopic cores with two disjoint framed links whose union is a framed link. -/
theorem FramedLink.exists_hasHomotopicCores_disjoint [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) (L L' : FramedLink I M) :
    ∃ L₁ L₂ L'' : FramedLink I M, L.HasHomotopicCores L₁ ∧ L'.HasHomotopicCores L₂ ∧
      Disjoint (L₁ : Set M) (L₂ : Set M) ∧ (L'' : Set M) = (L₁ : Set M) ∪ (L₂ : Set M) := by
  obtain ⟨n, c, hc⟩ := FramedLink.exists_hasCores L
  obtain ⟨n', c', hc'⟩ := FramedLink.exists_hasCores L'
  obtain ⟨L'', d, hd, hdc⟩ := Homotopy.exists_hasCores_homotopic (I := I) hE (Fin.append c c')
  obtain ⟨L₁, L₂, h₁, h₂, hdis, hu⟩ := hd.exists_union
  refine ⟨L₁, L₂, L'', ⟨_, c, _, hc, h₁, fun i => ?_⟩, ⟨_, c', _, hc', h₂, fun j => ?_⟩,
    hdis, hu⟩
  · simpa using (hdc (Fin.castAdd n' i)).symm
  · simpa using (hdc (Fin.natAdd n j)).symm

end Skein
