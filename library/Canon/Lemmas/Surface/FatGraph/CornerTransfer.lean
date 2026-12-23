/-
Maps between dual graphs given on corners.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.CornerGraph
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy

/-!
# Maps between dual graphs given on corners

A map of corners which commutes with the group gives a map of darts of two dual graphs, and a map
of the dual graphs is homotopic in the surface to the identity when lifts of it join points of the
cover attached to the corners in an equivariant way.

* `Surface.FatGraph.FatMap.ofEquiv`: an isomorphism as a fat map.
* `FareySet.IdealTriangulation.Realisation.exists_equiv_of_corners`: the bijection of darts.
* `FareySet.IdealTriangulation.Realisation.homotopic_of_centres`: the criterion.
* `FareySet.IdealTriangulation.Realisation.Transfers`: a fat map between two dual graphs is
  homotopic to the identity in the surface; it is transitive and holds for one set of corners.
-/

noncomputable section

open Filter

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- An isomorphism commutes with the powers of the rotation. -/
theorem relabel_pow (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d)) (i : ℕ) (d : G.Dart) :
    e ((G.σ ^ i) d) = (H.σ ^ i) (e d) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, hσ, ih]; rfl

/-- An isomorphism keeps the order at a vertex. -/
theorem relabel_btw (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d)) {a b c : G.Dart}
    (h : G.Btw a b c) : H.Btw (e a) (e b) (e c) := by
  have hv : ∀ {x y}, G.SameVertex x y → H.SameVertex (e x) (e y) := fun {x y} k => by
    obtain ⟨i, rfl⟩ := k.exists_nat_pow_eq
    rw [relabel_pow e hσ]
    exact sameVertex_σ_pow _ i
  have hs : ∀ {x y}, G.SameVertex x y → H.steps (e x) (e y) = G.steps x y := fun {x y} k => by
    refine le_antisymm (steps_le (steps_pos k) (by rw [← relabel_pow e hσ, pow_steps k]))
      (steps_le (steps_pos (hv k)) (e.injective ?_))
    rw [relabel_pow e hσ, pow_steps (hv k)]
  exact ⟨hv h.1, hv h.2.1, e.injective.ne h.2.2.1, e.injective.ne h.2.2.2.1, by
    rw [hs h.1, hs h.2.1]; exact h.2.2.2.2⟩

/-- An isomorphism of graphs without marked vertices as a fat map. -/
def FatMap.ofEquiv (e : G.Dart ≃ H.Dart) (hσ : ∀ d, e (G.σ d) = H.σ (e d))
    (hτ : ∀ d, e (G.τ d) = H.τ (e d)) (hG : G.marked = ∅) (hH : H.marked = ∅) : FatMap G H where
  base := e
  word d := [e d]
  base_σ d := hσ d ▸ sameVertex_σ (e d)
  word_τ d := by simp [revWalk, hτ]
  isWalk d := hτ d ▸ isWalk_singleton (e d)
  word_ne_nil _ := List.cons_ne_nil _ _
  base_eq _ := rfl
  lt _ _ := False
  lt_over _ _ h := h.elim
  lt_irrefl _ h := h
  lt_trans _ _ _ h := h.elim
  lt_total s t h hne := by
    refine absurd (strand_ext ?_ ?_) hne
    · simpa [Strand.over] using h
    · have h1 := s.2.isLt
      have h2 := t.2.isLt
      simp only [List.length_singleton] at h1 h2
      omega
  lt_rev _ _ _ _ _ _ h := h.elim
  ordered a b c _ _ _ h := Or.inl (by
    simp only [Strand.over, Fin.getElem_fin, List.getElem_singleton]
    exact relabel_btw e hσ h)
  noncrossing a b c d _ _ hab h := by
    have h1 := a.2.isLt
    have h2 := b.2.isLt
    simp only [List.length_singleton] at h1 h2
    refine absurd (Or.inl ⟨by omega, by omega, ?_⟩) hab
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · obtain ⟨i, hi⟩ := h.1.exists_nat_pow_eq
      simp only [Strand.over, Fin.getElem_fin, List.getElem_singleton, ← relabel_pow e hσ] at hi
      rw [← e.injective hi]
      exact sameVertex_σ_pow _ i
    all_goals tauto
  base_mem_marked d hd := by simp [hG] at hd
  exists_marked_over x hx := by simp [hH] at hx
  marked_injective d hd := by simp [hG] at hd

end FatGraph

end Surface

namespace FareySet

namespace IdealTriangulation

open Surface Surface.FatGraph

variable {S : Type*} [TopologicalSpace S] {Γ : Type*} {C : Type*} [Group Γ] [CircularOrder C]
  [MulAction Γ C] {E : Type*} [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {U U' U'' : IdealTriangulation Γ p cusp ι}

namespace Realisation

/-- A fat map between the dual graphs is homotopic to the identity in the surface. -/
def Transfers (R : Realisation U) (R' : Realisation U') : Prop :=
  ∃ g : FatMap R.graph R'.graph, ∀ F : C(R.graph.Space, R'.graph.Space),
    g.IsSpaceMap F → R.graphMap.Homotopic (R'.graphMap.comp F)

/-- The relation is transitive. -/
theorem Transfers.trans {R : Realisation U} {R' : Realisation U'} {R'' : Realisation U''}
    (h : R.Transfers R') (h' : R'.Transfers R'') : R.Transfers R'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g'.comp g, fun M hM => ?_⟩
  obtain ⟨F, hF⟩ := g.toWalkMap.exists_isSpaceMap
  obtain ⟨F', hF'⟩ := g'.toWalkMap.exists_isSpaceMap
  have hM' : M.Homotopic (F'.comp F) :=
    WalkMap.homotopic_comp (w := (g'.comp g).toWalkMap) (fun d => SameVertex.refl _ _)
      (fun d => Relation.EqvGen.refl _) hF hF' hM
  have h₁ : (R''.graphMap.comp M).Homotopic ((R''.graphMap.comp F').comp F) :=
    (ContinuousMap.Homotopic.refl R''.graphMap).comp hM'
  exact (hg F hF).trans (((hg' F' hF').comp (ContinuousMap.Homotopic.refl F)).trans h₁.symm)

variable (R : Realisation U) (R' : Realisation U')

/-- A map of corners which commutes with the group and is injective and surjective on corners
gives a bijection of the darts. -/
theorem exists_equiv_of_corners (ν : C × C × C → C × C × C)
    (hν : ∀ c : C × C × C, IsCorner U.label c.1 c.2.1 c.2.2 →
      IsCorner U'.label (ν c).1 (ν c).2.1 (ν c).2.2)
    (hsmul : ∀ (g : Γ) (c : C × C × C), IsCorner U.label c.1 c.2.1 c.2.2 → ν (g • c) = g • ν c)
    (hinj : ∀ c c' : C × C × C, IsCorner U.label c.1 c.2.1 c.2.2 →
      IsCorner U.label c'.1 c'.2.1 c'.2.2 → ν c = ν c' → c = c')
    (hsurj : ∀ c' : C × C × C, IsCorner U'.label c'.1 c'.2.1 c'.2.2 →
      ∃ c : C × C × C, IsCorner U.label c.1 c.2.1 c.2.2 ∧ ν c = c') :
    ∃ e : R.graph.Dart ≃ R'.graph.Dart, ∀ v x y, IsCorner U.label v x y →
      e (R.dart v x y) = R'.dart (ν (v, x, y)).1 (ν (v, x, y)).2.1 (ν (v, x, y)).2.2 := by
  have := U.isFareyAction
  choose cv cx cy hc hd using R.exists_eq_dart
  let f : R.graph.Dart → R'.graph.Dart := fun d =>
    R'.dart (ν (cv d, cx d, cy d)).1 (ν (cv d, cx d, cy d)).2.1 (ν (cv d, cx d, cy d)).2.2
  have hf : ∀ v x y, IsCorner U.label v x y →
      f (R.dart v x y) = R'.dart (ν (v, x, y)).1 (ν (v, x, y)).2.1 (ν (v, x, y)).2.2 := by
    intro v x y h
    obtain ⟨g, hg⟩ := (R.dart_eq_iff (hc _) h).1 (hd _)
    refine (R'.dart_eq_iff (hν _ (hc _)) (hν _ h)).2 ⟨g, ?_⟩
    exact (hsmul g _ (hc _)).symm.trans (congrArg ν hg)
  refine ⟨Equiv.ofBijective f ⟨fun d d' k => ?_, fun d' => ?_⟩, hf⟩
  · obtain ⟨g, hg⟩ := (R'.dart_eq_iff (hν _ (hc d)) (hν _ (hc d'))).1 k
    rw [← hd d, ← hd d']
    refine (R.dart_eq_iff (hc d) (hc d')).2 ⟨g, ?_⟩
    exact hinj _ _ (isCorner_smul U.label_smul g (hc d)) (hc d') ((hsmul g _ (hc d)).trans hg)
  · obtain ⟨v', x', y', h', rfl⟩ := R'.exists_eq_dart d'
    obtain ⟨⟨v, x, y⟩, h, e⟩ := hsurj (v', x', y') h'
    exact ⟨R.dart v x y, by rw [hf v x y h, e]⟩

/-- **The identity in the surface.**  A map of dual graphs is homotopic to the identity in the
surface when points of the cover attached to the corners, the same for the corners of one face
and moved by the group with them, are joined by lifts of the images of the darts. -/
theorem homotopic_of_centres {H : FatGraph} (Θ' : C(H.Space, S)) {g : WalkMap R.graph H}
    {F : C(R.graph.Space, H.Space)} (hF : g.IsSpaceMap F) (q : C → C → C → E)
    (hnext : ∀ v x y, IsCorner U.label v x y → q x y v = q v x y)
    (hsmul : ∀ (t : Γ) v x y, IsCorner U.label v x y → q (t • v) (t • x) (t • y) = t • q v x y)
    (hpath : ∀ v x y z, IsCorner U.label v x y → IsCorner U.label x v z →
      IsPathLift p Θ' (g.base (R.dart v x y)) (g.word (R.dart v x y)) (q v x y) (q x v z)) :
    R.graphMap.Homotopic (Θ'.comp F) := by
  choose cv cx cy hc hd using R.exists_eq_dart
  have key : ∀ d v x y, IsCorner U.label v x y → R.dart v x y = d →
      ∃ t : Γ, t • q (cv d) (cx d) (cy d) = q v x y ∧
        t • R.centre (cv d) (cx d) (cy d) = R.centre v x y := by
    intro d v x y h hd'
    obtain ⟨t, ht⟩ := (R.dart_eq_iff (hc d) h).1 ((hd d).trans hd'.symm)
    simp only [Prod.smul_mk, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨t, (hsmul t _ _ _ (hc d)).symm, (R.centre_smul t (hc d)).symm⟩
  refine homotopic_of_pathLifts U.isQuotientCoveringMap Θ' hF
    (fun d => R.centre (cv d) (cx d) (cy d)) (fun d => q (cv d) (cx d) (cy d)) (fun d => ?_)
    fun d => ?_
  · have h := hc d
    have h' : IsCorner U.label (cy d) (cv d) (cx d) := isCorner_next (isCorner_next h)
    obtain ⟨t, t₁, t₂⟩ := key (R.graph.σ d) _ _ _ h' (by rw [← R.σ_dart h, hd])
    refine ⟨t⁻¹, ?_, ?_⟩ <;> rw [inv_smul_eq_iff]
    · rw [t₂, ← R.centre_next h']
    · rw [t₁, ← hnext _ _ _ h']
  · obtain ⟨z, hz, he⟩ := R.exists_across (hc d)
    obtain ⟨t, t₁, t₂⟩ := key (R.graph.τ d) _ _ _ hz (by rw [he, hd])
    refine ⟨t, ?_, ?_⟩
    · rw [t₂]
      simpa only [hd] using R.isPathLift_dart (hc d) hz d
    · rw [t₁]
      simpa only [hd] using hpath _ _ _ z (hc d) hz

/-- A lifted centre lies over the vertex of its dart. -/
theorem centre_over {v x y : C} (h : IsCorner U.label v x y) :
    p (R.centre v x y) = R.graphMap (Space.mk (R.dart v x y) 0) := by
  obtain ⟨z, hz, -⟩ := R.exists_across h
  obtain ⟨γ, -, hγ, h₀, -⟩ := R.isPathLift_dart h hz (R.dart v x y)
  rw [← h₀, hγ]
  simp [pathPoint]

/-- Two realisations of triangulations with the same corners transfer. -/
theorem transfers_of_isCorner_iff
    (hcor : ∀ v x y, IsCorner U.label v x y ↔ IsCorner U'.label v x y) : R.Transfers R' := by
  obtain ⟨e, he⟩ := R.exists_equiv_of_corners R' id (fun c h => (hcor _ _ _).1 h)
    (fun _ _ _ => rfl) (fun _ _ _ _ h => h) fun c h => ⟨c, (hcor _ _ _).2 h, rfl⟩
  have hσ : ∀ d, e (R.graph.σ d) = R'.graph.σ (e d) := fun d => by
    obtain ⟨v, x, y, h, rfl⟩ := R.exists_eq_dart d
    rw [R.σ_dart h, he _ _ _ (isCorner_next (isCorner_next h)), he _ _ _ h]
    exact (R'.σ_dart ((hcor _ _ _).1 h)).symm
  have hτ : ∀ d, e (R.graph.τ d) = R'.graph.τ (e d) := fun d => by
    obtain ⟨v, x, y, h, rfl⟩ := R.exists_eq_dart d
    obtain ⟨z, hz, hz'⟩ := R.exists_across h
    rw [← hz', he _ _ _ hz, he _ _ _ h]
    exact (R'.τ_dart ((hcor _ _ _).1 h) ((hcor _ _ _).1 hz)).symm
  refine ⟨FatMap.ofEquiv e hσ hτ ofTriangulation_marked ofTriangulation_marked, fun F hF =>
    R.homotopic_of_centres R'.graphMap hF R'.centre
      (fun v x y h => R'.centre_next ((hcor _ _ _).1 h))
      (fun t v x y h => R'.centre_smul t ((hcor _ _ _).1 h)) fun v x y z h hz => ?_⟩
  show IsPathLift p R'.graphMap _ [e (R.dart v x y)] _ _
  rw [he _ _ _ h]
  exact R'.isPathLift_dart ((hcor _ _ _).1 h) ((hcor _ _ _).1 hz) _

end Realisation

end IdealTriangulation

end FareySet

end
