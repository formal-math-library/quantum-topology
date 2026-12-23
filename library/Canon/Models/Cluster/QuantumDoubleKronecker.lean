import Canon.Lemmas.Cluster.QuantumDoubleRelabel
import Canon.Cluster.QuantumXVariety.Sanity

/-!
# The quantum double of a feed free of polygons

A feed free of polygons, one whose equivalent feeds have multipliers `1` and no two distinct
indices `a`, `b` with `|ε a b| ≤ 1`, has a quantum double: the relations of its saturated
coordinate groupoid are those of the feed isomorphisms and the involutivity of the mutations,
which the relabellings and the quantum mutations of the doubles satisfy. The feed of Kronecker
type is such a feed.

## Main definitions

* `Cluster.IsQuantumDouble.doubleRelabelHom`, `Cluster.IsQuantumDouble.doubleMutationHom`: the
  relabelling of the generators of the doubles along a feed isomorphism and the quantum mutation
  of the double along a mutation of feeds, as morphisms of the category `QTor*`.
* `Cluster.IsQuantumDouble.doublePathFunctor`: the functor from the formal composites of
  mutations and feed isomorphisms to `QPos*` that they give.
* `Cluster.IsQuantumDouble.IsDoubleCompatible`: the relations of the groupoid hold for the
  doubles at the feeds equivalent to a feed, and `Cluster.IsQuantumDouble.pathDouble`: the
  quantum double of such a feed.

## Main results

* `Cluster.IsQuantumDouble.isQuantumDouble_pathDouble`: a feed such that the relations of the
  groupoid hold for the doubles has a quantum double.
* `Cluster.IsQuantumDouble.exists_isQuantumDouble_of_isPolygonFree`: a feed free of polygons has
  a quantum double.
* `Cluster.IsQuantumDouble.exists_isQuantumDouble_kroneckerFeed`: the feed of Kronecker type
  has a quantum double.
-/

noncomputable section

namespace Cluster

namespace IsQuantumDouble

open CategoryTheory Opposite SaturatedCoordinateGroupoid Feed Feed.SkewField
open IsQuantumXVariety (isoHom mutationHom)
open QuantumXVarietySanity (unitFeed unitFeed_ε toRationalFeed_unitFeed
  matrixMutation_of_isMutation isMutation_unique eq_of_isIsomorphism_refl IsPolygonFree
  kroneckerFeed isPolygonFree_kroneckerFeed)

attribute [local instance] FintypeCat.fintype

section Letters

variable {x g y : IndexedFeed.{0}}

/-- A feed isomorphism carries the matrix of the feed with multipliers `1` of the first feed to
that of the second. -/
theorem unitFeed_ε_of_isIsomorphism (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) (a b : x.1) :
    (unitFeed g).ε (σ a) (σ b) = (unitFeed x).ε a b := by
  by_cases hd : ∀ a, x.2.d a = 1
  · have hd' : ∀ a, g.2.d a = 1 := fun a => by
      rw [← σ.apply_symm_apply a, h.2, hd]
    rw [unitFeed_ε hd, unitFeed_ε hd', h.1]
  · have hd' : ¬∀ a, g.2.d a = 1 := fun h' => hd fun a => by rw [← h.2, h']
    simp [unitFeed, hd, hd']

open Classical in
/-- A mutation of feeds carries the mutation of the matrix of the feed with multipliers `1` of
the first feed to the matrix of that of the second. -/
theorem unitFeed_ε_of_isMutation (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ)
    (a b : x.1) : (unitFeed g).ε (μ a) (μ b) = matrixMutation id (unitFeed x).ε k a b := by
  by_cases hd : ∀ a, x.2.d a = 1
  · have hd' : ∀ a, g.2.d a = 1 := fun a => by
      rw [← μ.apply_symm_apply a, h.1, hd]
    rw [unitFeed_ε hd, unitFeed_ε hd']
    exact matrixMutation_of_isMutation h a b
  · have hd' : ¬∀ a, g.2.d a = 1 := fun h' => hd fun a => by rw [← h.1, h']
    have h0 : (unitFeed x).ε = 0 := if_neg hd
    have h0' : (unitFeed g).ε = 0 := if_neg hd'
    rw [h0, h0', matrixMutation_zero]
    rfl

/-- The relabelling of the generators of the doubles along a feed isomorphism `σ`: the morphism
of `QTor*` that fixes `q` and sends `B' (σ a)` to `B a` and `X' (σ a)` to `X a`. -/
def doubleRelabelHom (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    QuantumTorusCat.of (doubleFeed (unitFeed g)) ⟶ QuantumTorusCat.of (doubleFeed (unitFeed x)) :=
  ⟨(relabelEquiv (unitFeed x) (unitFeed g) σ (unitFeed_ε_of_isIsomorphism σ h) fun _ => rfl :
      (doubleFeed (unitFeed g)).SkewField →+* (doubleFeed (unitFeed x)).SkewField),
    star_relabelEquiv _ _ _ _ _, mapsTo_relabelEquiv _ _ _ _ _⟩

open Classical in
/-- The quantum mutation of the doubles along a mutation `μ` of feeds in a direction `k`: the
morphism of `QTor*` that fixes `q` and sends `B' (μ j)` and `X' (μ j)` to the right-hand sides
of the quantum mutation formulas. -/
def doubleMutationHom (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    QuantumTorusCat.of (doubleFeed (unitFeed g)) ⟶ QuantumTorusCat.of (doubleFeed (unitFeed x)) :=
  ⟨(relabelMutation (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
      (unitFeed_ε_of_isMutation k μ h) :
      (doubleFeed (unitFeed g)).SkewField →+* (doubleFeed (unitFeed x)).SkewField),
    star_relabelMutation _ _ _ _ _ _, mapsTo_relabelMutation _ _ _ _ _ _⟩

/-- The relabelling fixes `q`. -/
theorem doubleRelabelHom_qRoot (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    TorusHom.toRingHom (doubleRelabelHom σ h) (qRoot (doubleFeed (unitFeed g))) =
      qRoot (doubleFeed (unitFeed x)) :=
  relabelEquiv_qRoot _ _ _ _ _

/-- The relabelling along `σ` sends `B' (σ a)` to `B a`. -/
theorem doubleRelabelHom_B (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) (a : x.1) :
    TorusHom.toRingHom (doubleRelabelHom σ h) (B (unitFeed g) (σ a)) = B (unitFeed x) a :=
  relabelEquiv_B _ _ _ _ _ a

/-- The relabelling along `σ` sends `X' (σ a)` to `X a`. -/
theorem doubleRelabelHom_X (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) (a : x.1) :
    TorusHom.toRingHom (doubleRelabelHom σ h) (IsQuantumDouble.X (unitFeed g) (σ a)) =
      IsQuantumDouble.X (unitFeed x) a :=
  relabelEquiv_X _ _ _ _ _ a

open Classical in
/-- The quantum mutation of the doubles fixes `q`. -/
theorem doubleMutationHom_qRoot (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    TorusHom.toRingHom (doubleMutationHom k μ h) (qRoot (doubleFeed (unitFeed g))) =
      qRoot (doubleFeed (unitFeed x)) :=
  relabelMutation_qRoot (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
    (unitFeed_ε_of_isMutation k μ h)

open Classical in
/-- The quantum mutation of the doubles along `μ` in the direction `k` sends `B' (μ j)` to the
right-hand side of the quantum mutation formula. -/
theorem doubleMutationHom_B (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) (j : x.1) :
    TorusHom.toRingHom (doubleMutationHom k μ h) (B (unitFeed g) (μ j)) =
      mutationImageB (unitFeed x) (qRoot (doubleFeed (unitFeed x))) (monomialB (unitFeed x))
        (IsQuantumDouble.X (unitFeed x)) k j :=
  relabelMutation_B (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
    (unitFeed_ε_of_isMutation k μ h) j

open Classical in
/-- The quantum mutation of the doubles along `μ` in the direction `k` sends `X' (μ j)` to the
right-hand side of the quantum mutation formula. -/
theorem doubleMutationHom_X (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) (j : x.1) :
    TorusHom.toRingHom (doubleMutationHom k μ h) (IsQuantumDouble.X (unitFeed g) (μ j)) =
      IsQuantumXVariety.mutationImage (unitFeed x) (qRoot (doubleFeed (unitFeed x)))
        (IsQuantumDouble.X (unitFeed x)) k j :=
  relabelMutation_X (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
    (unitFeed_ε_of_isMutation k μ h) j

/-- Relabellings compose. -/
theorem doubleRelabelHom_comp (σ : x.1 ≃ g.1) (τ : g.1 ≃ y.1) (hσ : x.2.IsIsomorphism g.2 σ)
    (hτ : g.2.IsIsomorphism y.2 τ) (hστ : x.2.IsIsomorphism y.2 (σ.trans τ)) :
    doubleRelabelHom τ hτ ≫ doubleRelabelHom σ hσ = doubleRelabelHom (σ.trans τ) hστ :=
  Subtype.ext (RingHom.ext fun z =>
    relabelEquiv_relabelEquiv (unitFeed x) (unitFeed g) (unitFeed y) σ τ
      (unitFeed_ε_of_isIsomorphism σ hσ) (fun _ => rfl) (unitFeed_ε_of_isIsomorphism τ hτ)
      (fun _ => rfl) (unitFeed_ε_of_isIsomorphism (σ.trans τ) hστ) (fun _ => rfl) z)

/-- The relabelling along the identity is the identity. -/
theorem doubleRelabelHom_refl (h : x.2.IsIsomorphism x.2 (Equiv.refl x.1)) :
    doubleRelabelHom (Equiv.refl x.1) h = 𝟙 _ :=
  Subtype.ext (RingHom.ext fun z =>
    relabelEquiv_refl (unitFeed x) (unitFeed_ε_of_isIsomorphism (Equiv.refl x.1) h)
      (fun _ => rfl) z)

/-- The relabelling along a bijection equal to the identity is the identity. -/
theorem doubleRelabelHom_eq_id {σ : x.1 ≃ x.1} (hσ : σ = Equiv.refl x.1)
    (h : x.2.IsIsomorphism x.2 σ) : doubleRelabelHom σ h = 𝟙 _ := by
  subst hσ
  exact doubleRelabelHom_refl h

open Classical in
/-- A relabelling followed by a quantum mutation is the quantum mutation along the composite
bijection. -/
theorem doubleMutationHom_comp_doubleRelabelHom (σ : x.1 ≃ g.1) (k : g.1) (μ : g.1 ≃ y.1)
    (hσ : x.2.IsIsomorphism g.2 σ) (hμ : g.2.IsMutation y.2 k μ)
    (hσμ : x.2.IsMutation y.2 (σ.symm k) (σ.trans μ)) :
    doubleMutationHom k μ hμ ≫ doubleRelabelHom σ hσ =
      doubleMutationHom (σ.symm k) (σ.trans μ) hσμ := by
  obtain ⟨k', rfl⟩ := σ.surjective k
  suffices H : ∀ (k'' : x.1) (_ : k'' = k') (hσμ : x.2.IsMutation y.2 k'' (σ.trans μ)),
      doubleMutationHom (σ k') μ hμ ≫ doubleRelabelHom σ hσ =
        doubleMutationHom k'' (σ.trans μ) hσμ from H _ (σ.symm_apply_apply k') hσμ
  intro k'' e hσμ'
  subst e
  exact Subtype.ext (RingHom.ext fun z =>
    relabelEquiv_relabelMutation (unitFeed x) (unitFeed g) (unitFeed y) σ k'' μ
      (unitFeed_ε_of_isIsomorphism σ hσ) (fun _ => rfl) (fun _ => rfl)
      (unitFeed_ε_of_isMutation (σ k'') μ hμ) (fun _ => rfl)
      (unitFeed_ε_of_isMutation k'' (σ.trans μ) hσμ') z)

open Classical in
/-- A quantum mutation followed by a relabelling is the quantum mutation along the composite
bijection. -/
theorem doubleRelabelHom_comp_doubleMutationHom (k : x.1) (μ : x.1 ≃ g.1) (σ : g.1 ≃ y.1)
    (hμ : x.2.IsMutation g.2 k μ) (hσ : g.2.IsIsomorphism y.2 σ)
    (hμσ : x.2.IsMutation y.2 k (μ.trans σ)) :
    doubleRelabelHom σ hσ ≫ doubleMutationHom k μ hμ = doubleMutationHom k (μ.trans σ) hμσ :=
  Subtype.ext (RingHom.ext fun z =>
    relabelMutation_relabelEquiv (unitFeed x) (unitFeed g) (unitFeed y) k μ σ (fun _ => rfl)
      (unitFeed_ε_of_isMutation k μ hμ) (unitFeed_ε_of_isIsomorphism σ hσ) (fun _ => rfl)
      (fun _ => rfl) (unitFeed_ε_of_isMutation k (μ.trans σ) hμσ) z)

open Classical in
/-- A quantum mutation followed by the quantum mutation of the mutated feed in the same
direction is the identity. -/
theorem doubleMutationHom_comp_doubleMutationHom (k : x.1) (μ : x.1 ≃ g.1)
    (hμ : x.2.IsMutation g.2 k μ) (hμ' : g.2.IsMutation x.2 (μ k) μ.symm) :
    doubleMutationHom (μ k) μ.symm hμ' ≫ doubleMutationHom k μ hμ = 𝟙 _ :=
  Subtype.ext (RingHom.ext fun z =>
    relabelMutation_relabelMutation (unitFeed x) (unitFeed g) k μ (fun _ => rfl)
      (unitFeed_ε_of_isMutation k μ hμ) (fun _ => rfl)
      (unitFeed_ε_of_isMutation (μ k) μ.symm hμ') z)

end Letters

section PathFunctor

/-- The morphism of `QTor*` of a letter: the relabelling of the doubles for a feed isomorphism,
and the quantum mutation of the doubles for a mutation. -/
def doubleLetterHom {g g' : IndexedFeed.{0}} (e : g ⟶ g') :
    QuantumTorusCat.of (doubleFeed (unitFeed g')) ⟶ QuantumTorusCat.of (doubleFeed (unitFeed g)) :=
  Sum.elim (fun σ => doubleRelabelHom σ.1 σ.2)
    (fun kμ => doubleMutationHom kμ.1.1 kμ.1.2 kμ.2) (e : FeedStep g g')

/-- The functor from the formal composites of mutations and feed isomorphisms to `QPos*` that
sends a feed to the quantum torus algebra of the double of its feed with multipliers `1`, and a
letter to its morphism. -/
def doublePathFunctor : Paths IndexedFeed.{0} ⥤ QuantumTorusCatᵒᵖ :=
  Paths.lift
    { obj := fun g => op (QuantumTorusCat.of (doubleFeed (unitFeed g)))
      map := fun e => (doubleLetterHom e).op }

/-- The functor `doublePathFunctor` sends a feed isomorphism to the relabelling. -/
theorem doublePathFunctor_isoPath {f g : IndexedFeed.{0}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) :
    doublePathFunctor.map (isoPath σ h) = (doubleRelabelHom σ h).op :=
  Paths.lift_toPath _ _

/-- The functor `doublePathFunctor` sends a mutation to the quantum mutation of the doubles. -/
theorem doublePathFunctor_mutationPath {f g : IndexedFeed.{0}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) :
    doublePathFunctor.map (mutationPath k μ h) = (doubleMutationHom k μ h).op :=
  Paths.lift_toPath _ _

/-- The functor `doublePathFunctor` sends a composite `(σ ∘ μ) ^ (2 * n)` with `i = j` to an
identity: the composite is a loop, the transposition is the identity and the quantum mutations
cancel in pairs. -/
theorem doublePathFunctor_of_isPolygonWalk {I : FintypeCat.{0}} [DecidableEq I] (i : I) :
    ∀ (n : ℕ) (f g : RationalFeed I)
      (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, g⟩),
      IsPolygonWalk i i (n + n) f g w →
        ∃ h : f = g, doublePathFunctor.map w = eqToHom
          (congrArg (fun a => doublePathFunctor.obj ((Paths.of IndexedFeed.{0}).obj ⟨I, a⟩)) h)
  | 0, f, g, w, hw => by
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, by simp⟩
  | n + 1, f, g, w, hw => by
    have hw' : IsPolygonWalk i i (n + n + 1 + 1) f g w := by
      rwa [show n + 1 + (n + 1) = n + n + 1 + 1 by omega] at hw
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw'
    obtain ⟨f₃, f₄, hμ', hσ', r', hr', rfl⟩ := hr
    obtain rfl : f' = f'' := (eq_of_isIsomorphism_refl (Equiv.swap_self i) hσ).symm
    obtain rfl : f₃ = f₄ := (eq_of_isIsomorphism_refl (Equiv.swap_self i) hσ').symm
    obtain rfl : f = f₃ := isMutation_unique (SaturatedTests.isMutation_symm hμ) hμ'
    obtain ⟨h, hr''⟩ := doublePathFunctor_of_isPolygonWalk i n f g r' hr'
    refine ⟨h, ?_⟩
    have h1 : doubleMutationHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) i (Equiv.refl I) hμ' ≫
        doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ = 𝟙 _ :=
      doubleMutationHom_comp_doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i
        (Equiv.refl I) hμ hμ'
    have hA : doublePathFunctor.map
        (isoPath (f := ⟨I, f'⟩) (g := ⟨I, f'⟩) (Equiv.swap i i) hσ) = 𝟙 _ := by
      rw [doublePathFunctor_isoPath,
        doubleRelabelHom_eq_id (x := ⟨I, f'⟩) (Equiv.swap_self i) hσ]
      rfl
    have hA' : doublePathFunctor.map
        (isoPath (f := ⟨I, f⟩) (g := ⟨I, f⟩) (Equiv.swap i i) hσ') = 𝟙 _ := by
      rw [doublePathFunctor_isoPath,
        doubleRelabelHom_eq_id (x := ⟨I, f⟩) (Equiv.swap_self i) hσ']
      rfl
    have hB :
        doublePathFunctor.map
            (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ) ≫
          doublePathFunctor.map
            (mutationPath (f := ⟨I, f'⟩) (g := ⟨I, f⟩) i (Equiv.refl I) hμ') = 𝟙 _ := by
      rw [doublePathFunctor_mutationPath, doublePathFunctor_mutationPath]
      exact op_comp.symm.trans (congrArg Quiver.Hom.op h1)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hA, hA',
      Category.id_comp, Category.id_comp, ← Category.assoc, hB, Category.id_comp, hr'']

/-- Two formal composites from a feed `x` that are identified in the groupoid have the same
image under `doublePathFunctor`, if `doublePathFunctor` sends to identities the composites
`(σ ∘ μ) ^ (h + 2)` of the polygon relations at `x` with `i ≠ j`: the relations of the feed
isomorphisms, the involutivity of the mutations and the polygon relations with `i = j` hold for
the doubles of all feeds. -/
theorem doublePathFunctor_eq_of_saturatedRel (x y : IndexedFeed.{0})
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : SaturatedRel (X := x) (Y := y) p q)
    (hx : ∀ (_ : DecidableEq x.1) (i j : x.1) (p' : Fin 4)
      (w : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj x), i ≠ j →
      x.2.ε i j = -((p' : ℤ) * x.2.ε j i) → x.2.ε i j = -(p' : ℤ) →
      IsPolygonWalk i j (![2, 3, 4, 6] p' + 2) x.2 x.2 w → doublePathFunctor.map w = 𝟙 _) :
    doublePathFunctor.map p = doublePathFunctor.map q := by
  rcases h with ⟨g, σ, τ, hσ, hτ, hστ, rfl, rfl⟩ | ⟨rfl, h, rfl, rfl⟩ |
    ⟨g, σ, k, μ, hσ, hμ, hσμ, rfl, rfl⟩ | ⟨g, k, μ, σ, hμ, hσ, hμσ, rfl, rfl⟩ |
    ⟨rfl, g, k, μ, hμ, hμ', rfl, rfl⟩ | ⟨rfl, _, i, j, p', p, ⟨h1, h2⟩, hw, rfl, rfl⟩
  · rw [Functor.map_comp, doublePathFunctor_isoPath, doublePathFunctor_isoPath,
      doublePathFunctor_isoPath]
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (doubleRelabelHom_comp σ τ hσ hτ hστ))
  · rw [Functor.map_comp, doublePathFunctor_isoPath, doubleRelabelHom_refl]
    exact Category.id_comp _
  · rw [Functor.map_comp, doublePathFunctor_isoPath, doublePathFunctor_mutationPath,
      doublePathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (doubleMutationHom_comp_doubleRelabelHom σ k μ hσ hμ hσμ))
  · rw [Functor.map_comp, doublePathFunctor_mutationPath, doublePathFunctor_isoPath,
      doublePathFunctor_mutationPath]
    exact op_comp.symm.trans
      (congrArg Quiver.Hom.op (doubleRelabelHom_comp_doubleMutationHom k μ σ hμ hσ hμσ))
  · have hB : doublePathFunctor.map (mutationPath k μ hμ) ≫
        doublePathFunctor.map (mutationPath (μ k) μ.symm hμ') = 𝟙 _ := by
      rw [doublePathFunctor_mutationPath, doublePathFunctor_mutationPath]
      exact op_comp.symm.trans
        (congrArg Quiver.Hom.op (doubleMutationHom_comp_doubleMutationHom k μ hμ hμ'))
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hB, Category.id_comp]
  · by_cases hij : i = j
    · subst hij
      have hp' : p' = 0 := by
        have h0 : x.2.ε i i = 0 := SaturatedTests.ε_self x.2 i
        rw [h0] at h2
        exact Fin.ext (by simpa using h2)
      subst hp'
      obtain ⟨h, hw'⟩ := doublePathFunctor_of_isPolygonWalk i 2 x.2 x.2 p hw
      rw [hw']
      simp
    · rw [hx _ i j p' p hij h1 h2 hw]
      simp

/-- A feed `x` with multipliers `1` and no two distinct indices `a`, `b` with `|ε a b| ≤ 1` has
no polygon relations with `i ≠ j`. -/
theorem false_of_two_le_abs_of_eq_neg {x : IndexedFeed.{0}} (hd : ∀ a, x.2.d a = 1)
    (hε : ∀ a b : x.1, a ≠ b → 2 ≤ |x.2.ε a b|) {i j : x.1} (hij : i ≠ j) (p' : Fin 4)
    (h1 : x.2.ε i j = -((p' : ℤ) * x.2.ε j i)) (h2 : x.2.ε i j = -(p' : ℤ)) : False := by
  have hskew : x.2.ε j i = -x.2.ε i j := by
    have h3 := x.2.skew j i
    rw [hd i, hd j, div_one, div_one] at h3
    exact_mod_cast h3
  have h4 := hε i j hij
  rw [hskew] at h1
  rw [h2] at h1 h4
  have h5 : ((p' : ℕ) : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 p'.2
  have h6 : (0 : ℤ) ≤ ((p' : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [abs_neg, abs_of_nonneg h6] at h4
  nlinarith

end PathFunctor

section Existence

/-- The relations of the saturated coordinate groupoid hold for the doubles at the feeds
equivalent to `i`: every such feed has multipliers `1`, and two formal composites from it that
are identified in the groupoid have the same image under `doublePathFunctor`. -/
def IsDoubleCompatible (i : IndexedFeed.{0}) : Prop :=
  ∀ x : IndexedFeed.{0}, IsEquivalent i x → (∀ a, x.2.d a = 1) ∧
    ∀ (y : IndexedFeed.{0})
      (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y),
      SaturatedRel (X := x) (Y := y) p q → doublePathFunctor.map p = doublePathFunctor.map q

variable {i : IndexedFeed.{0}}

/-- The relations of the groupoid hold for the doubles at the feeds equivalent to a feed free
of polygons. -/
theorem isDoubleCompatible_of_isPolygonFree (hi : IsPolygonFree i) : IsDoubleCompatible i :=
  fun x hx => ⟨(hi x hx).1, fun y p q h =>
    doublePathFunctor_eq_of_saturatedRel x y p q h fun _ _ _ p' _ hij h1 h2 _ =>
      (false_of_two_le_abs_of_eq_neg (hi x hx).1 (hi x hx).2 hij p' h1 h2).elim⟩

/-- Two formal composites from a feed equivalent to `i` that give the same morphism of the
groupoid have the same image under `doublePathFunctor`, if the relations of the groupoid hold
for the doubles. -/
theorem doublePathFunctor_eq_of_compClosure (hi : IsDoubleCompatible i) {x y : IndexedFeed.{0}}
    (hx : IsEquivalent i x)
    (p q : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj y)
    (h : HomRel.CompClosure SaturatedRel p q) :
    doublePathFunctor.map p = doublePathFunctor.map q := by
  cases h with
  | intro a b u m₁ m₂ v hr =>
    have ha : IsEquivalent i a := IsEquivalent.trans hx ⟨u⟩
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => doublePathFunctor.map u ≫ t ≫ doublePathFunctor.map v)
      ((hi a ha).2 b m₁ m₂ hr)

/-- The quantum double of a feed `i` such that the relations of the groupoid hold for the
doubles: a class goes to the quantum torus algebra of the double of its representative, and
the class of a formal composite of mutations and feed isomorphisms to the composite of the
quantum mutations and the relabellings of the doubles. -/
def pathDouble (hi : IsDoubleCompatible i) :
    SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ where
  obj c := op (QuantumTorusCat.of (doubleFeed (unitFeed (representative c))))
  map {c c'} w := Quot.liftOn w.hom
    (fun p : (Paths.of IndexedFeed.{0}).obj (representative c) ⟶
      (Paths.of IndexedFeed.{0}).obj (representative c') => doublePathFunctor.map p)
    fun p q h => doublePathFunctor_eq_of_compClosure hi (isEquivalent_representative c) p q h
  map_id c := doublePathFunctor.map_id _
  map_comp := by
    rintro c c' c'' ⟨⟨p⟩⟩ ⟨⟨q⟩⟩
    exact doublePathFunctor.map_comp p q

/-- The functor `pathDouble` sends the morphism of a feed isomorphism to the relabelling. -/
theorem pathDouble_map_isoHom (hi : IsDoubleCompatible i)
    (c c' : SaturatedCoordinateGroupoid i)
    (σ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsIsomorphism (representative c').2 σ) :
    (pathDouble hi).map (isoHom c c' σ h) = (doubleRelabelHom σ h).op :=
  doublePathFunctor_isoPath σ h

/-- The functor `pathDouble` sends the morphism of a mutation to the quantum mutation of the
doubles. -/
theorem pathDouble_map_mutationHom (hi : IsDoubleCompatible i)
    (c c' : SaturatedCoordinateGroupoid i) (k : (representative c).1)
    (μ : (representative c).1 ≃ (representative c').1)
    (h : (representative c).2.IsMutation (representative c').2 k μ) :
    (pathDouble hi).map (mutationHom c c' k μ h) = (doubleMutationHom k μ h).op :=
  doublePathFunctor_mutationPath k μ h

/-- The homomorphism of skew fields that a functor attaches to a morphism, from the image of
the morphism. -/
theorem torusMap_eq_of_eq {F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ}
    {t : ∀ c : SaturatedCoordinateGroupoid i, Feed (representative c).1}
    (hobj : ∀ c, F.obj c = op (QuantumTorusCat.of (doubleFeed (t c))))
    {c c' : SaturatedCoordinateGroupoid i} (w : c ⟶ c')
    {m : (op (QuantumTorusCat.of (doubleFeed (t c))) : QuantumTorusCatᵒᵖ) ⟶
      op (QuantumTorusCat.of (doubleFeed (t c')))}
    (e : eqToHom (hobj c).symm ≫ F.map w ≫ eqToHom (hobj c') = m) :
    IsQuantumDouble.torusMap F t hobj w = TorusHom.toRingHom m.unop := by
  subst e
  rfl

/-- A feed such that the relations of the groupoid hold for the doubles has a quantum double:
the functor `pathDouble`. -/
theorem isQuantumDouble_pathDouble (hi : IsDoubleCompatible i) :
    IsQuantumDouble i (pathDouble hi) := by
  have hd : ∀ c : SaturatedCoordinateGroupoid i, ∀ a, (representative c).2.d a = 1 := fun c =>
    (hi _ (isEquivalent_representative c)).1
  refine ⟨fun c => unitFeed (representative c), fun c => toRationalFeed_unitFeed (hd c),
    fun c => rfl, fun c c' σ h => ?_, fun c c' k μ h => ?_⟩
  · have e : IsQuantumDouble.torusMap (pathDouble hi)
        (fun c => unitFeed (representative c)) (fun c => rfl) (isoHom c c' σ h) =
        TorusHom.toRingHom (doubleRelabelHom σ h) :=
      torusMap_eq_of_eq (F := pathDouble hi) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (isoHom c c' σ h) (m := (doubleRelabelHom σ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans
          (pathDouble_map_isoHom hi c c' σ h)))
    rw [e]
    exact ⟨doubleRelabelHom_qRoot σ h, fun j => ⟨doubleRelabelHom_B σ h j,
      doubleRelabelHom_X σ h j⟩⟩
  · have e : IsQuantumDouble.torusMap (pathDouble hi)
        (fun c => unitFeed (representative c)) (fun c => rfl) (mutationHom c c' k μ h) =
        TorusHom.toRingHom (doubleMutationHom k μ h) :=
      torusMap_eq_of_eq (F := pathDouble hi) (t := fun c => unitFeed (representative c))
        (fun c => rfl) (mutationHom c c' k μ h) (m := (doubleMutationHom k μ h).op)
        ((Category.id_comp _).trans ((Category.comp_id _).trans
          (pathDouble_map_mutationHom hi c c' k μ h)))
    rw [e]
    exact ⟨doubleMutationHom_qRoot k μ h, fun j => ⟨doubleMutationHom_B k μ h j,
      doubleMutationHom_X k μ h j⟩⟩

/-- A feed free of polygons has a quantum double. -/
theorem exists_isQuantumDouble_of_isPolygonFree (hi : IsPolygonFree i) :
    ∃ F : SaturatedCoordinateGroupoid i ⥤ QuantumTorusCatᵒᵖ, IsQuantumDouble i F :=
  ⟨pathDouble (isDoubleCompatible_of_isPolygonFree hi),
    isQuantumDouble_pathDouble (isDoubleCompatible_of_isPolygonFree hi)⟩

/-- The feed of Kronecker type, with two indices, `ε 0 1 = 2` and multipliers `1`, has a
quantum double. -/
theorem exists_isQuantumDouble_kroneckerFeed :
    ∃ F : SaturatedCoordinateGroupoid kroneckerFeed ⥤ QuantumTorusCatᵒᵖ,
      IsQuantumDouble kroneckerFeed F :=
  exists_isQuantumDouble_of_isPolygonFree isPolygonFree_kroneckerFeed

end Existence

end IsQuantumDouble

end Cluster
