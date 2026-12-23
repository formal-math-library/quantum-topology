import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Presentation
import Canon.Lemmas.Links3.Proofs.SimplicialComplex.ListedRelators
import Canon.Lemmas.Links3.SimplicialComplex.EdgePathGroup
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The presentation of a listed complex

The proofs present the edge-path group of a listed complex by the pairs of labels, with the triangle
relators, and kill certified walks from a base label to all labels.  The official presentation kills
the edges of a maximal tree.  For every maximal tree the two groups are isomorphic, and an
isomorphism keeps the closed walks at the base label.  It keeps all pairs if the certified walks run
in the tree.

## Main result

* `Published3.Links.ListedPresentation.exists_mulEquiv`: the isomorphism.
-/

open LowDimensionalTopology LowDimensionalTopology.ListedGroup NormalSurfaces.Conjugacy Published2.SimplicialPath

namespace Published3.Links.ListedPresentation

open SimplicialComplex ListedRelators

variable {c : ℕ × List (List ℕ)} {P : List (List ℕ)} {G : SimpleGraph {v // SameMember c v v}}

/-- The graph of the labels, as a graph on the numbers. -/
abbrev onLabels (G : SimpleGraph {v // SameMember c v v}) : SimpleGraph ℕ :=
  G.map Subtype.val

/-- The edges of the graph. -/
theorem onLabels_adj {v w : {v // SameMember c v v}} (h : G.Adj v w) : (onLabels G).Adj v w :=
  SimpleGraph.map_adj_apply' h (Subtype.coe_ne_coe.2 h.ne)

/-- The labels along a walk in a graph. -/
def labels {u v : {v // SameMember c v v}} (p : G.Walk u v) : List ℕ := p.support.map Subtype.val

/-- The labels along a walk that begins with an edge. -/
theorem labels_cons {u v w : {v // SameMember c v v}} (h : G.Adj u v) (p : G.Walk v w) :
    labels (.cons h p) = ↑u :: ↑v :: (labels p).tail := by
  rw [labels, labels, SimpleGraph.Walk.support_cons, ← p.cons_tail_support]
  rfl

/-- The labels along a walk begin with its first vertex. -/
theorem labels_eq_cons {u v : {v // SameMember c v v}} (p : G.Walk u v) :
    labels p = ↑u :: (labels p).tail := by
  rw [labels, ← p.cons_tail_support]
  rfl

/-- A walk along edges of the complex is a walk of labels. -/
theorem isWalk_labels (hle : ∀ v w, G.Adj v w → SameMember c v w) {u v : {v // SameMember c v v}}
    (p : G.Walk u v) : isWalk c u v (labels p) := by
  induction p with
  | @nil u => simpa [labels] using u.2
  | cons h p ih =>
    rw [labels_cons, isWalk_cons_cons, ← labels_eq_cons]
    exact ⟨rfl, hle _ _ h, ih⟩

/-- The value of a walk along trivial edges is trivial. -/
theorem walkVal_labels {H : Type*} [Group H] {σ : ℕ → ℕ → H}
    (hσ : ∀ v w, G.Adj v w → σ v w = 1) {u v : {v // SameMember c v v}} (p : G.Walk u v) :
    walkVal σ (labels p) = 1 := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [labels_cons, walkVal, ← labels_eq_cons, ih, hσ _ _ h, mul_one]

/-- The value of the walk in a tree from a base label. -/
noncomputable def treeStep (hG : G.IsTree) (a : {v // SameMember c v v}) (v : ℕ) :
    wordGroup (faceWords c) :=
  open scoped Classical in
  if hv : SameMember c v v then
    walkVal (stepVal c) (labels (hG.existsUnique_path a ⟨v, hv⟩).choose) else 1

/-- The value of the walk in a tree, for a label. -/
theorem treeStep_coe (hG : G.IsTree) (a v : {v // SameMember c v v}) {p : G.Walk a v}
    (hp : p.IsPath) : treeStep hG a v = walkVal (stepVal c) (labels p) := by
  rw [treeStep, dif_pos v.2, (hG.existsUnique_path a v).unique hp
    (hG.existsUnique_path a ⟨v, v.2⟩).choose_spec.1]

/-- The value at the base label is trivial. -/
theorem treeStep_self (hG : G.IsTree) (a : {v // SameMember c v v}) : treeStep hG a a = 1 :=
  treeStep_coe hG a a SimpleGraph.Walk.IsPath.nil

/-- Along an edge the values in a tree differ by the step. -/
theorem treeStep_adj (hG : G.IsTree) (hle : ∀ v w, G.Adj v w → SameMember c v w)
    (a : {v // SameMember c v v}) {v w : {v // SameMember c v v}} (h : G.Adj v w) :
    treeStep hG a v * stepVal c v w = treeStep hG a w := by
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path a v
  obtain ⟨q, hq, -⟩ := hG.existsUnique_path a w
  have hc : ∀ {x y : {v // SameMember c v v}} (p : G.Walk a x) (h : G.Adj x y),
      walkVal (stepVal c) (labels (p.concat h)) =
        walkVal (stepVal c) (labels p) * stepVal c x y := fun p h => by
    rw [labels, SimpleGraph.Walk.support_concat, List.map_append]
    exact (isWalk_concat (isWalk_labels hle p) (hle _ _ h)).2
  rw [treeStep_coe hG a v hp, treeStep_coe hG a w hq]
  by_cases hv : v ∈ q.support
  · rw [hG.isAcyclic.path_concat hp hq h hv, hc]
  · rw [hG.isAcyclic.path_concat hq hp h.symm
      (hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hv), hc,
      stepVal_symm (hle _ _ h), inv_mul_cancel_right]

/-- Closing up along other walks keeps what is closed up. -/
theorem treeHom_treeVal {a : ℕ} {π ρ : ℕ → wordGroup (faceWords c)} (ha : ρ a = 1)
    (hπ : ∀ v, SameMember c v v → ∃ l, isWalk c a v l ∧ walkVal (stepVal c) l = π v) (k : ℕ) :
    treeHom ρ (S := Set.univ) (fun _ _ _ _ => Set.mem_univ _) (treeVal c π Set.univ k) =
      treeVal c π Set.univ k := by
  by_cases hk : SameMember c k.unpair.1 k.unpair.2
  · obtain ⟨l, hl, hlπ⟩ := hπ _ hk.left
    obtain ⟨l', hl', hlπ'⟩ := hπ _ hk.right
    rw [treeVal, if_pos ⟨hk, Set.mem_univ _⟩, map_mul, map_mul, map_inv, ← hlπ, ← hlπ',
      treeHom_walkVal _ _ hl (Set.mem_univ _), treeHom_walkVal _ _ hl' (Set.mem_univ _), treeHom,
      PresentedGroup.toGroup.of, treeVal, if_pos ⟨hk, Set.mem_univ _⟩, ha]
    group
  · rw [treeVal, if_neg fun h => hk h.1, map_one]

/-- The pairs in the official group. -/
noncomputable def toPairs (c : ℕ × List (List ℕ)) (T : SimpleGraph ℕ) :
    wordGroup (faceWords c) →* PresentedGroup (relators (listComplex c) T) :=
  PresentedGroup.toGroup (f := fun k => edgeValue _ T k.unpair.1 k.unpair.2) fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h₁, h₂, h₃⟩, rfl⟩ := mem_faceWords.1 hw
    have hs : {a, b, e} ∈ listComplex c :=
      ⟨by simp, by simp [h₁, h₂, h₃], m, hm, by simp [ha, hb, he]⟩
    have h := edgeValue_mul (T := T) hs (u := a) (v := b) (w := e) (by simp) (by simp) (by simp)
    rw [show FreeGroup.mk (faceWord a b e) = .of (Nat.pair a b) * .of (Nat.pair b e) *
      (.of (Nat.pair a e))⁻¹ from rfl]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Nat.unpair_pair]
    rw [h, mul_inv_cancel]

/-- The official group in the pairs, along the walks of a tree. -/
noncomputable def fromPairs (hG : G.IsTree) (hle : ∀ v w, G.Adj v w → SameMember c v w)
    (a : {v // SameMember c v v}) :
    PresentedGroup (relators (listComplex c) (onLabels G)) →* wordGroup (faceWords c) :=
  PresentedGroup.toGroup (f := fun e => treeVal c (treeStep hG a) Set.univ (edgeNumber e))
    fun r hr => by
      have h : (FreeGroup.lift fun e : OrientedEdge (listComplex c) =>
          treeVal c (treeStep hG a) Set.univ (edgeNumber e)) =
            ((treeHom (treeStep hG a) (S := Set.univ) fun _ _ _ _ => Set.mem_univ _).comp
              (PresentedGroup.mk _)).comp (FreeGroup.map edgeNumber) := FreeGroup.ext_hom _ _
        fun e => by
          rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.map.of, MonoidHom.comp_apply]
          exact (PresentedGroup.toGroup.of _).symm
      rw [h, MonoidHom.comp_apply]
      obtain ⟨x, y, hxy, ⟨-, v, w, hvw, rfl, rfl⟩, hr⟩ | ⟨w, hw, hr⟩ :=
        image_relators c _ ▸ Set.mem_image_of_mem (FreeGroup.map edgeNumber) hr
      · rw [hr, MonoidHom.comp_apply]
        refine (PresentedGroup.toGroup.of _).trans ?_
        rw [treeVal, if_pos (by simpa using hxy), Nat.unpair_pair]
        exact mul_inv_eq_one.2 (treeStep_adj hG hle a hvw)
      · rw [← hr, MonoidHom.comp_apply, PresentedGroup.one_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩),
          map_one]

/-- The step of a pair in the official group. -/
theorem toPairs_stepVal (T : SimpleGraph ℕ) (x y : ℕ) :
    toPairs c T (stepVal c x y) = edgeValue _ T x y := by
  rw [toPairs, stepVal, PresentedGroup.toGroup.of, Nat.unpair_pair]

/-- A pair that is closed up along trivial walks is the pair itself in the official group. -/
theorem toPairs_treeVal {T : SimpleGraph ℕ} {π : ℕ → wordGroup (faceWords c)}
    (hπ : ∀ v, SameMember c v v → toPairs c T (π v) = 1) (x y : ℕ) :
    toPairs c T (treeVal c π Set.univ (Nat.pair x y)) = edgeValue _ T x y := by
  by_cases h : SameMember c x y
  · rw [treeVal, if_pos (by simpa using h), Nat.unpair_pair, map_mul, map_mul, map_inv,
      hπ x h.left, hπ y h.right, one_mul, inv_one, mul_one]
    exact toPairs_stepVal T x y
  · rw [treeVal, if_neg (by simpa using h), map_one, edgeValue,
      dif_neg (by rwa [exists_mem_listComplex_iff])]

/-- **The presentation of a listed complex.**  The group that the proof presents is the official
edge-path group for every maximal tree.  The isomorphism keeps the closed walks at the base label,
and all pairs if the certified walks run in the tree. -/
theorem exists_mulEquiv {a : ℕ} (h : treeTest c a P = true) (hG : G.IsTree)
    (hle : ∀ v w, G.Adj v w → SameMember c v w) :
    ∃ e : listedGroup (listPresentation c P) ≃*
        PresentedGroup (relators (listComplex c) (onLabels G)),
      (∀ l, isWalk c a a l → e (listedVal _ (walkWord l)) =
        walkVal (edgeValue (listComplex c) (onLabels G)) l) ∧
      ((∀ v, SameMember c v v → ∀ p ∈ (P.getD v []).zip (P.getD v []).tail,
          (onLabels G).Adj p.1 p.2) →
        ∀ x y, e (listedVal _ [(Nat.pair x y, true)]) = edgeValue _ _ x y) := by
  obtain ⟨hPa, ha, hP⟩ := treeTest_iff.1 h
  set b : {v // SameMember c v v} := ⟨a, ha⟩
  have hof : ∀ k, fromListed h (PresentedGroup.of k) = treeVal c (treePath c P) Set.univ k :=
    fun k => PresentedGroup.toGroup.of _
  have h1 : ∀ x, fromPairs hG hle b (toPairs c (onLabels G) (fromListed h x)) =
      fromListed h x := by
    refine DFunLike.congr_fun (f := ((fromPairs hG hle b).comp (toPairs c (onLabels G))).comp
      (fromListed h)) (PresentedGroup.ext fun k => ?_)
    have e : (fromPairs hG hle b).comp (toPairs c (onLabels G)) =
        treeHom (treeStep hG b) (S := Set.univ) fun _ _ _ _ => Set.mem_univ _ :=
      PresentedGroup.ext fun k => by
        rw [MonoidHom.comp_apply, toPairs, PresentedGroup.toGroup.of, edgeValue]
        refine Eq.trans ?_ (PresentedGroup.toGroup.of _).symm
        split_ifs with hk
        · refine (PresentedGroup.toGroup.of _).trans ?_
          rw [edgeNumber, Nat.pair_unpair]
        · rw [map_one, treeVal, if_neg fun hk' => hk ((exists_mem_listComplex_iff c _ _).2 hk'.1)]
    rw [MonoidHom.comp_apply, hof, e]
    exact treeHom_treeVal (treeStep_self hG b) (fun v hv => ⟨_, hP v hv, rfl⟩) k
  have h2 : ∀ x, toListed c P (fromListed h x) = x := by
    refine DFunLike.congr_fun (f := (toListed c P).comp (fromListed h)) (g := MonoidHom.id _)
      (PresentedGroup.ext fun k => ?_)
    have e : PresentedGroup.of k = toListed c P (PresentedGroup.of k) := (toListed_of k).symm
    rw [MonoidHom.comp_apply, e, fromListed_toListed, toListed_treeHom h, MonoidHom.id_apply]
  have h3 : ∀ y, closeHom c P (fromPairs hG hle b y) = fromPairs hG hle b y := by
    refine DFunLike.congr_fun (f := (closeHom c P).comp (fromPairs hG hle b))
      (PresentedGroup.ext fun p => ?_)
    rw [MonoidHom.comp_apply, fromPairs, PresentedGroup.toGroup.of]
    refine treeHom_treeVal (a := a) (by rw [treePath, hPa]; rfl) (fun v hv => ?_) _
    obtain ⟨p, hp, -⟩ := hG.existsUnique_path b ⟨v, hv⟩
    exact ⟨_, isWalk_labels hle p, (treeStep_coe hG b ⟨v, hv⟩ hp).symm⟩
  have h4 : ∀ y, toPairs c (onLabels G) (fromPairs hG hle b y) = y := by
    refine DFunLike.congr_fun (f := (toPairs c (onLabels G)).comp (fromPairs hG hle b))
      (g := MonoidHom.id _) (PresentedGroup.ext fun p => ?_)
    rw [MonoidHom.comp_apply, fromPairs, PresentedGroup.toGroup.of, MonoidHom.id_apply,
      of_eq_edgeValue]
    refine toPairs_treeVal (fun v hv => ?_) p.source p.target
    obtain ⟨p, hp, -⟩ := hG.existsUnique_path b ⟨v, hv⟩
    rw [treeStep_coe hG b ⟨v, hv⟩ hp, map_walkVal]
    exact walkVal_labels (fun v w hvw =>
      (toPairs_stepVal _ _ _).trans (edgeValue_of_adj (onLabels_adj hvw))) p
  refine ⟨MonoidHom.toMulEquiv ((toPairs c (onLabels G)).comp (fromListed h))
    ((toListed c P).comp (fromPairs hG hle b)) (MonoidHom.ext fun x => ?_)
    (MonoidHom.ext fun y => ?_), fun l hl => ?_, fun hT x y => ?_⟩
  · simp [h1, h2]
  · simp [fromListed_toListed, h3, h4]
  · rw [← toListed_wordVal, wordVal_walkWord]
    change toPairs c _ (fromListed h (toListed c P _)) = _
    rw [fromListed_toListed, closeHom, treeHom_walkVal _ _ hl (Set.mem_univ _), treePath, hPa,
      walkVal, one_mul, inv_one, mul_one, map_walkVal]
    · simp only [toPairs_stepVal]
    · simp
  · refine (congrArg (toPairs c _) (hof _)).trans (toPairs_treeVal (fun v hv => ?_) x y)
    rw [treePath, map_walkVal]
    simp only [toPairs_stepVal]
    have hw : ∀ l : List ℕ, (∀ p ∈ l.zip l.tail, (onLabels G).Adj p.1 p.2) →
        walkVal (fun x y => edgeValue (listComplex c) (onLabels G) x y) l = 1 := fun l => by
      induction l with
      | nil => exact fun _ => rfl
      | cons x l ih =>
        cases l with
        | nil => exact fun _ => rfl
        | cons y l =>
          intro hl
          rw [walkVal, edgeValue_of_adj (hl (x, y) (by simp)), one_mul]
          exact ih fun p hp => hl p (by simp_all)
    exact hw _ (hT v hv)

end Published3.Links.ListedPresentation
