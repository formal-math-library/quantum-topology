/-
The cohomology in degree zero of the outgoing open collars of a family of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.TotalSpace
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Positive
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular

/-!
# The cohomology of the outgoing collars

The total space of the outgoing open collars of a family of surfaces has one component for each
outgoing open boundary, so maps of families are bijective on its cohomology in degree `0`.
-/

open AlgebraicTopology ChainFactorization Set Topology Function

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Joined

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]

/-- A map that is bijective on path components is bijective on cohomology in degree `0`. -/
theorem bijective_map_zero_of_joined {f : C(S, T)} (h : MapsTo f ∅ ∅)
    (h₁ : ∀ y, ∃ x, Joined (f x) y) (h₂ : ∀ x x', Joined (f x) (f x') → Joined x x') :
    Bijective (relativeCohomology.map ℤ ℤ 0 f h) := by
  have key : ∀ {U : Type u} [TopologicalSpace U] (c : relativeCohomology ℤ U ℤ ∅ 0) {x y : U},
      Joined x y → (relH0Equiv ∅ c).1.1 y = (relH0Equiv ∅ c).1.1 x := fun c x y hxy =>
    eq_of_relCoboundary_eq_zero (relH0Equiv ∅ c).2 hxy.somePath
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · refine (relH0Equiv ∅).map_eq_zero_iff.1 (Subtype.ext (Subtype.ext (funext fun y => ?_)))
    obtain ⟨x, hx⟩ := h₁ y
    have h' := relH0Equiv_map (f := f) (h := h) c
    rw [hc, map_zero] at h'
    exact (key c hx).trans (congrFun (congrArg Subtype.val h') x).symm
  · choose g hg using h₁
    let m : relFunctions (∅ : Set T) := ⟨fun y => (relH0Equiv ∅ c).1.1 (g y), fun _ hx => hx.elim⟩
    have hm : relCoboundary ∅ m = 0 := Subtype.ext (funext fun y => funext fun y' => funext fun p =>
      sub_eq_zero.2 (key c (h₂ _ _ ((hg y).trans (⟨p⟩ : Joined y y') |>.trans (hg y').symm))))
    refine ⟨(relH0Equiv ∅).symm ⟨m, hm⟩, (relH0Equiv ∅).injective (Subtype.ext ?_)⟩
    rw [relH0Equiv_map, LinearEquiv.apply_symm_apply]
    exact Subtype.ext (funext fun x => key c (h₂ _ _ (hg (f x)).symm))

/-- A path does not leave a member of an open partition. -/
theorem mem_of_joined {ι : Type*} {R : ι → Set T} (ho : ∀ k, IsOpen (R k))
    (hd : ∀ k l, k ≠ l → Disjoint (R k) (R l)) (hc : ∀ x, ∃ k, x ∈ R k) {x y : T} (h : Joined x y)
    {k : ι} (hx : x ∈ R k) : y ∈ R k := by
  have hk : (R k)ᶜ = ⋃ l, ⋃ _ : l ≠ k, R l := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, exists_prop]
    constructor
    · exact fun hz => (hc z).imp fun l hl => ⟨fun e => hz (e ▸ hl), hl⟩
    · exact fun ⟨l, hlk, hl⟩ hz => disjoint_left.1 (hd l k hlk) hl hz
  have hclo : IsClopen (R k) := by
    refine ⟨⟨?_⟩, ho k⟩
    rw [hk]
    exact isOpen_iUnion fun l => isOpen_iUnion fun _ => ho l
  exact hclo.connectedComponent_subset hx (pathComponent_subset_component x h)

end Joined

namespace OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- Two points of the outgoing open collars are joined there if they lie in the same collar. -/
theorem joined_outgoingPart_iff (X : OpenClosedFamily α β n) {p q : X.outgoingPart}
    {k : Fin β.numOpen} (hp : p.1 ∈ range (X.outgoingMap k)) :
    Joined p q ↔ q.1 ∈ range (X.outgoingMap k) := by
  constructor
  · refine fun h => mem_of_joined (R := fun k => Subtype.val ⁻¹' range (X.outgoingMap k))
      (fun k => (X.isOpenEmbedding_outgoingMap k).isOpen_range.preimage continuous_subtype_val)
      (fun k l hkl => ?_) (fun x => ?_) h hp
    · refine disjoint_left.2 ?_
      rintro x ⟨u, hu⟩ ⟨v, hv⟩
      exact X.outgoingMap_ne k l hkl u v (hu.trans hv.symm)
    · exact (X.mem_outgoingPart x.1).1 x.2
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := hp
    have : PathConnectedSpace (ExtendedSimplex n × halfAnnulus) := inferInstance
    let f : C(ExtendedSimplex n × halfAnnulus, X.outgoingPart) :=
      ⟨fun w => ⟨X.outgoingMap k w, (X.mem_outgoingPart _).2 ⟨k, w, rfl⟩⟩, by fun_prop⟩
    obtain rfl : f u = p := Subtype.ext hu
    obtain rfl : f v = q := Subtype.ext hv
    exact ⟨(PathConnectedSpace.somePath u v).map f.continuous⟩

/-- A map of total spaces that respects the outgoing open collars is bijective on their cohomology
in degree `0`. -/
theorem bijective_map_outgoingPart {X : OpenClosedFamily α β m} {Y : OpenClosedFamily α β n}
    (f : C(ExtendedSimplex m × X.carrier, ExtendedSimplex n × Y.carrier))
    (h : MapsTo f X.outgoingPart Y.outgoingPart)
    (hf : ∀ k u, f (X.outgoingMap k u) ∈ range (Y.outgoingMap k))
    (h' : MapsTo (h.restrict f _ _) ∅ ∅) :
    Bijective (relativeCohomology.map ℤ ℤ 0
      (⟨h.restrict f _ _, f.continuous.restrict h⟩ : C(X.outgoingPart, Y.outgoingPart)) h') := by
  have hf' : ∀ {k} {x : X.outgoingPart}, x.1 ∈ range (X.outgoingMap k) →
      f x.1 ∈ range (Y.outgoingMap k) := fun {k x} ⟨u, hu⟩ => hu ▸ hf k u
  refine bijective_map_zero_of_joined h' (fun y => ?_) fun x x' hx => ?_
  · obtain ⟨k, v, hv⟩ := (Y.mem_outgoingPart y.1).1 y.2
    exact ⟨⟨X.outgoingMap k (Classical.arbitrary _), (X.mem_outgoingPart _).2 ⟨k, _, rfl⟩⟩,
      (Y.joined_outgoingPart_iff (hf k _)).2 ⟨v, hv⟩⟩
  · obtain ⟨k, hk⟩ := (X.mem_outgoingPart x.1).1 x.2
    obtain ⟨l, hl⟩ := (X.mem_outgoingPart x'.1).1 x'.2
    obtain ⟨u, hu⟩ := (Y.joined_outgoingPart_iff (hf' hk)).1 hx
    obtain ⟨v, hv⟩ := hf' hl
    obtain rfl : k = l := by_contra fun h => Y.outgoingMap_ne k l h u v (hu.trans hv.symm)
    exact (X.joined_outgoingPart_iff hk).2 hl

end OpenClosedFamily

end StatementNotions.OpenModuli
