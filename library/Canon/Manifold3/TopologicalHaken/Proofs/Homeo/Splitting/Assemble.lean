/-
A rigid splitting of the kernel gives one of the group.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Extend
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.SubdivideFinite

/-!
# From a splitting of a normal subgroup to one of the group

A rigid splitting, with finitely many orbits, of a group isomorphic to a normal subgroup `P` of
`O` is extended to `O` and subdivided.  The result is a rigid splitting of `O` with respect to
`P` with finitely many orbits; its rigid vertices are the old ones, meet `P` in the old
stabilisers and have neighbours at the old ones, their middle points standing for inverted edges.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.of_mulEquiv`: transport along an isomorphism.
* `LowDimensionalTopology.Splitting.exists_rigidSplitting_of_normal`.
-/

open SimpleGraph MulAction Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

universe u

variable {O : Type u} [Group O] {V : Type} {T : SimpleGraph V} {small : Set V}

/-- A rigid splitting is transported along an isomorphism of groups. -/
theorem IsRigidSplitting.of_mulEquiv {G : Type u} [Group G] [MulAction G V] {fibre : V → G}
    (h : IsRigidSplitting (⊤ : Subgroup G) T small fibre) {H : Type u} [Group H] (f : H ≃* G) :
    letI := MulAction.compHom V f.toMonoidHom
    IsRigidSplitting (⊤ : Subgroup H) T small fun v => f.symm (fibre v) := by
  let _ := MulAction.compHom V f.toMonoidHom
  have hto : ∀ (g : H) (v : V), g • v = f g • v := fun _ _ => rfl
  have hfrom : ∀ (g : G) (v : V), f.symm g • v = g • v := fun g v => by simp [hto]
  exact
  { isTree := h.isTree
    preservesAdj := fun g => h.preservesAdj (f g)
    noInversion := fun g => h.noInversion (f g)
    torsionFree := fun g _ n hn hgn =>
      (EmbeddingLike.map_eq_one_iff (f := f)).1
        (h.torsionFree (f g) trivial n hn (by rw [← map_pow, hgn, map_one]))
    commute := fun a b hab g _ k _ h₁ h₂ h₃ h₄ => f.injective (by
      simpa using (h.commute hab (f g) trivial (f k) trivial h₁ h₂ h₃ h₄).eq)
    noncyclic := fun a b hab => by
      obtain ⟨x, -, y, -, h₁, h₂, h₃, h₄, hind⟩ := h.noncyclic hab
      refine ⟨f.symm x, trivial, f.symm y, trivial, ?_, ?_, ?_, ?_, fun m n hmn =>
        hind m n (f.symm.injective (by simpa using hmn))⟩ <;> rw [hfrom] <;> assumption
    star := fun v hv a b hva hvb hab g _ h₁ h₂ h₃ => by
      obtain ⟨n, hn, j, hj⟩ := h.star v hv hva hvb hab (f g) trivial h₁ h₂ h₃
      exact ⟨n, hn, j, f.injective (by simpa using hj)⟩
    fibre_ne := fun v w hvw m n hmn => f.injective (by
      simpa using h.fibre_ne hvw m n (f.symm.injective (by simpa using hmn)))
    small_nbrs := fun s hs => by
      obtain ⟨a, b, ha, hb, hab, hiff, g, hgs, hga⟩ := h.small_nbrs s hs
      exact ⟨a, b, ha, hb, hab, hiff, f.symm g, by rwa [hfrom], by rwa [hfrom]⟩
    small_squares := fun s hs g _ k _ hgs hks => f.injective (by
      simpa using (h.small_squares s hs (f g) trivial (f k) trivial hgs hks).eq)
    rigid := fun v hv => (h.rigid v hv).congr
      { toFun := fun p => ⟨f.symm p.1, (hfrom p.1 v).trans p.2.1, trivial⟩
        invFun := fun p => ⟨f p.1, p.2.1, trivial⟩
        left_inv := fun p => Subtype.ext (f.apply_symm_apply p.1)
        right_inv := fun p => Subtype.ext (f.symm_apply_apply p.1)
        map_mul' := fun p q => Subtype.ext (map_mul f.symm p.1 q.1) } }

/-- **A rigid splitting of a normal subgroup gives one of the group.**  The old vertices are
among the new ones with the same stabilisers in the subgroup, and the other new vertices are
small, with every neighbour fixed by what fixes them in the subgroup. -/
theorem exists_rigidSplitting_of_normal (P : Subgroup O) [P.Normal] {G : Type u} [Group G]
    [MulAction G V] {fibre : V → G} (f : ↥P ≃* G)
    (h : IsRigidSplitting (⊤ : Subgroup G) T small fibre)
    (hV : ∃ s : Set V, s.Finite ∧ ∀ v, ∃ g : G, g • v ∈ s)
    (hD : ∃ s : Set (V × V), s.Finite ∧ ∀ v w, T.Adj v w → ∃ g : G, (g • v, g • w) ∈ s) :
    ∃ (W : Type) (_ : MulAction O W) (T' : SimpleGraph W) (small' : Set W) (fibre' : W → O)
      (ι : V → W),
      IsRigidSplitting P T' small' fibre' ∧ Function.Injective ι ∧
        (∀ v, ι v ∈ small' ↔ v ∈ small) ∧
        (∀ w, (w ∉ small' ∨ ∃ (p : ↥P) (z : W),
          T'.Adj w z ∧ (p : O) • w = w ∧ (p : O) • z ≠ z) → ∃ v, ι v = w) ∧
        (∀ (p : ↥P) v, (p : O) • ι v = ι v ↔ f p • v = v) ∧
        (∀ v, fibre' (ι v) = f.symm (fibre v)) ∧
        (∃ s : Set W, s.Finite ∧ ∀ x : W, ∃ g : O, g • x ∈ s) ∧
        (∃ s : Set (W × W), s.Finite ∧ ∀ x y : W, T'.Adj x y → ∃ g : O, (g • x, g • y) ∈ s) ∧
        ∀ v, ∃ ν : V → W, (∀ a, T.Adj v a → T'.Adj (ι v) (ν a)) ∧
          (∀ a b, T.Adj v a → T.Adj v b → ν a = ν b → a = b) ∧
          (∀ z, T'.Adj (ι v) z → ∃ a, T.Adj v a ∧ ν a = z) ∧
          ∀ (p : ↥P) a, f p • v = v → (p : O) • ν a = ν (f p • a) := by
  let _ : MulAction ↥P V := MulAction.compHom V f.toMonoidHom
  have hP := h.of_mulEquiv f
  let _ : MulAction O V := hP.extendedAction
  have hc : ∀ (p : ↥P) (v : V), (p : O) • v = p • v := hP.extendedAction_coe
  have hto : ∀ (p : ↥P) (v : V), p • v = f p • v := fun _ _ => rfl
  have key := isRigidSplitting_subdivide hP hc hP.extendedAction_preservesAdj
    hP.extendedAction_mem_small_iff
  refine ⟨Subdivided O T, inferInstance, subdivide O T, subdivideSmall O T small, _,
    Subdivided.old, key, fun _ _ e => Subdivided.old.inj e, fun v => Iff.rfl, fun w hw => ?_,
    fun p v => by simp [hc, hto], fun v => rfl, ?_, ?_, fun v => ?_⟩
  · cases w with
    | old v => exact ⟨v, rfl⟩
    | mid e =>
      -- an element of the subgroup exchanging the ends of the edge would invert it
      rcases hw with hw | ⟨p, z, hz, hpe, hpz⟩
      · exact absurd trivial hw
      cases z with
      | mid e' => exact absurd hz not_subdivide_mid_mid
      | old u =>
        obtain ⟨u', hu'⟩ := Sym2.mem_iff_exists.1 (show u ∈ e.1 from hz)
        have huu' : T.Adj u u' := by simpa [hu'] using e.2.mem_edgeSet
        have h1 : e.1.map ((p : O) • ·) = e.1 :=
          congrArg Subtype.val (Subdivided.mid.inj hpe)
        rw [hu', Sym2.map_mk, Sym2.eq_iff] at h1
        rcases h1 with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact absurd (congrArg Subdivided.old h1) hpz
        · rw [hc, hto] at h1 h2
          exact absurd h2 (h.noInversion (f p) huu' h1)
  · refine exists_finite_reps_subdivided hc ?_ ?_
    · obtain ⟨s, hs, hs'⟩ := hV
      refine ⟨s, hs, fun v => ?_⟩
      obtain ⟨g, hg⟩ := hs' v
      exact ⟨f.symm g, by simpa [hto] using hg⟩
    · obtain ⟨s, hs, hs'⟩ := hD
      refine ⟨s, hs, fun v w hvw => ?_⟩
      obtain ⟨g, hg⟩ := hs' v w hvw
      exact ⟨f.symm g, by simpa [hto] using hg⟩
  · refine exists_finite_reps_subdivided_darts hc ?_
    obtain ⟨s, hs, hs'⟩ := hD
    refine ⟨s, hs, fun v w hvw => ?_⟩
    obtain ⟨g, hg⟩ := hs' v w hvw
    exact ⟨f.symm g, by simpa [hto] using hg⟩
  · classical
    refine ⟨fun a => if hi : IsInverted O T s(v, a) then .mid ⟨_, hi⟩ else .old a,
      fun a ha => ?_, fun a b _ _ hab => ?_, fun z hz => ?_, fun p a hp => ?_⟩
    · dsimp only
      split
      · exact Sym2.mem_mk_left v a
      · exact ⟨ha, ‹_›⟩
    · dsimp only at hab
      split at hab <;> split at hab
      · exact Sym2.congr_right.1 (congrArg Subtype.val (Subdivided.mid.inj hab))
      · exact absurd hab (by simp)
      · exact absurd hab (by simp)
      · exact Subdivided.old.inj hab
    · cases z with
      | old a => exact ⟨a, hz.1, dif_neg hz.2⟩
      | mid e =>
        obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 (show v ∈ e.1 from hz)
        exact ⟨a, by simpa [ha] using e.2.mem_edgeSet,
          (dif_pos (ha ▸ e.2)).trans (congrArg Subdivided.mid (Subtype.ext ha.symm))⟩
    · have hpv : (p : O) • v = v := (hc p v).trans ((hto p v).trans hp)
      have hmap : s(v, a).map ((p : O) • ·) = s(v, f p • a) := by
        rw [Sym2.map_mk, hpv, hc, hto]
      have hiff : IsInverted O T s(v, a) ↔ IsInverted O T s(v, f p • a) :=
        ⟨fun h => hmap ▸ h.map (p : O), fun h => by
          have h1 := (hmap.symm ▸ h : IsInverted O T (s(v, a).map ((p : O) • ·))).map (p : O)⁻¹
          simpa [Sym2.map_map] using h1⟩
      by_cases hi : IsInverted O T s(v, a)
      · simp only [dif_pos hi, dif_pos (hiff.1 hi), smul_mid]
        exact congrArg Subdivided.mid (Subtype.ext hmap)
      · simp only [dif_neg hi, dif_neg (hiff.not.1 hi), smul_old]
        exact congrArg Subdivided.old ((hc p a).trans (hto p a))

end LowDimensionalTopology.Splitting
