import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Skein.Cores
import Canon.Skein.Module

/-!
# The classes of the core curves of a framed link

* `Fintype.exists_equiv_of_map_univ_eq`: two families indexed by finite types which have the same
  multiset of values differ by a bijection of the index types.
* `FundamentalGroup.RepresentsLoop.homotopic`: two free loops represented by the same element of
  the fundamental group are freely homotopic.
* `Skein.FramedLink.HasCoreClasses`: the components of the framed link `L` represent the multiset
  `s` of elements of the fundamental group `π₁(M, x)`.
* `Skein.FramedLink.HasCores.hasCoreClasses`: core curves of a framed link and elements
  representing them give the multiset of these elements as core classes.
* `Skein.FramedLink.exists_hasCoreClasses`: if every finite family of elements of the fundamental
  group is represented by the core curves of a framed link, then every multiset of elements is the
  multiset of core classes of a framed link.
* `Skein.FramedLink.HasCoreClasses.apply_eq`: if the value of a function on a framed link depends
  only on the free homotopy classes of its core curves, then two framed links with the same multiset
  of core classes have the same value.
-/

open scoped Manifold ContDiff

/-- Two families indexed by finite types which have the same multiset of values differ by a
bijection of the index types. -/
theorem Fintype.exists_equiv_of_map_univ_eq {α α' β : Type*} [Fintype α] [Fintype α']
    (f : α → β) (g : α' → β) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ α', ∀ a, g (e a) = f a := by
  classical
  have hcard : ∀ b : β, Fintype.card {a // f a = b} = Fintype.card {a' // g a' = b} := by
    intro b
    have h1 := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card_def, Finset.filter_val] using h1
  let e : α ≃ α' := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (hcard b)).trans
      (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => ((Fintype.equivOfCardEq (hcard (f a))) ⟨a, rfl⟩).2⟩

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two free loops represented by the same element of the fundamental group are freely
homotopic. -/
theorem RepresentsLoop.homotopic {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (h' : RepresentsLoop g γ') : γ.Homotopic γ' := by
  obtain ⟨p, ℓ, hg, hp, hℓ⟩ := representsLoop_iff_exists_homotopic.1 h
  obtain ⟨p', ℓ', hg', hp', hℓ'⟩ := representsLoop_iff_exists_homotopic.1 h'
  have hpp' : p.Homotopic p' := Path.Homotopic.Quotient.exact (hg.symm.trans hg')
  have hℓℓ' : ℓ.Homotopic ℓ' :=
    homotopic_of_path_homotopic hpp' (fun t => (hp t).symm) (fun t => (hp' t).symm)
  exact (hℓ.symm.trans hℓℓ').trans hℓ'

end FundamentalGroup

namespace Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The components of the framed link `L` represent the multiset `s` of elements of the
fundamental group `π₁(M, x)`: for some family `c` of core curves of `L`, each core curve is
represented by an element of the group, and these elements, counted with multiplicity, are
the elements of `s`.  Since each core curve may be run in either direction and is represented
by a whole conjugacy class, `s` is determined by `L` only up to conjugating and inverting its
elements. -/
def FramedLink.HasCoreClasses (L : FramedLink I M) (x : M)
    (s : Multiset (FundamentalGroup M x)) : Prop :=
  ∃ (k : ℕ) (c : Fin k → C(Circle, M)) (γ : Fin k → FundamentalGroup M x),
    L.HasCores c ∧ (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) ∧
      Finset.univ.val.map γ = s

/-- Core curves of a framed link and elements representing them give the multiset of these
elements as core classes. -/
theorem FramedLink.HasCores.hasCoreClasses {L : FramedLink I M} {k : ℕ}
    {c : Fin k → C(Circle, M)} (hc : L.HasCores c) {x : M} {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    L.HasCoreClasses x (Finset.univ.val.map γ) :=
  ⟨k, c, γ, hc, hγ, rfl⟩

/-- If every finite family of elements of the fundamental group is represented by the core
curves of a framed link, then every multiset of elements is the multiset of core classes of a
framed link. -/
theorem FramedLink.exists_hasCoreClasses {x : M}
    (hreal : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
        ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (s : Multiset (FundamentalGroup M x)) : ∃ L : FramedLink I M, L.HasCoreClasses x s := by
  obtain ⟨L, c, hc, hγ⟩ := hreal s.toList.length s.toList.get
  refine ⟨L, _, c, _, hc, hγ, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- If the value of a function on a framed link depends only on the free homotopy classes of its
core curves, then two framed links with the same multiset of core classes have the same value. -/
theorem FramedLink.HasCoreClasses.apply_eq {α : Type*} {F : FramedLink I M → α}
    (hhom : ∀ (k : ℕ) (L L' : FramedLink I M) (c c' : Fin k → C(Circle, M)), L.HasCores c →
      L'.HasCores c' → (∀ i, (c i).Homotopic (c' i)) → F L = F L')
    {L L' : FramedLink I M} {x : M} {s : Multiset (FundamentalGroup M x)}
    (h : L.HasCoreClasses x s) (h' : L'.HasCoreClasses x s) : F L = F L' := by
  obtain ⟨k, c, γ, hc, hγ, rfl⟩ := h
  obtain ⟨k', c', γ', hc', hγ', hs⟩ := h'
  obtain ⟨e, he⟩ := Fintype.exists_equiv_of_map_univ_eq γ γ' hs.symm
  obtain rfl : k = k' := Fin.equiv_iff_eq.1 ⟨e⟩
  exact hhom k L L' c (fun i => c' (e i)) hc (hc'.reindex e) fun i =>
    (hγ i).homotopic (by rw [← he i]; exact hγ' (e i))

end Skein
