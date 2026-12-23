/-
A positional sum split at the side of a pattern on five vertices.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.StateSum.Graded.PatternSum

/-!
# Positional sums around the side of a pattern

Let five ordered vertices of a complex carry one side of a pattern: the sets of them that are
faces are those that do not contain the vertices naming the other facets, and every face at the
common face of the side lies on the five vertices.  The positional sum is then a sum over the
values on the edges and triangles shared by the side and the rest of the complex, of the sum of
the rest times the sum of the side.

## Main definitions

* `ShortProofs.TVInvariance.sharedComplex`, `offFace`: the shared part and the rest.

## Main results

* `ShortProofs.TVInvariance.positionalSum_eq_sum_sideSum`: the split sum.
-/

open Function PreAbstractSimplicialComplex StateSum
open scoped Classical

noncomputable section

namespace ShortProofs.TVInvariance

/-- The faces on five vertices that lie on both sides of a pattern. -/
def sharedComplex (P : Finset (Fin 5)) : PreAbstractSimplicialComplex (Fin 5) where
  faces := {t | t.Nonempty ∧ ¬P ⊆ t ∧ ¬Pᶜ ⊆ t}
  isRelLowerSet_faces := fun _ ht =>
    ⟨ht.1, fun _ hs hne => ⟨hne, fun h => ht.2.1 (h.trans hs), fun h => ht.2.2 (h.trans hs)⟩⟩

/-- The faces of a complex that do not contain a given set. -/
def offFace {V : Type*} (K : PreAbstractSimplicialComplex V) (A : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {t | t ∈ K.faces ∧ ¬A ⊆ t}
  isRelLowerSet_faces := fun _ ht => ⟨(K.isRelLowerSet_faces ht.1).1,
    fun _ hs hne => ⟨(K.isRelLowerSet_faces ht.1).2 hs hne, fun h => ht.2 (h.trans hs)⟩⟩

/-- The faces on five vertices of one side of a pattern. -/
def sideComplex (P : Finset (Fin 5)) : PreAbstractSimplicialComplex (Fin 5) where
  faces := {t | t.Nonempty ∧ ¬P ⊆ t}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hs hne => ⟨hne, fun h => ht.2 (h.trans hs)⟩⟩

variable {k : Type*} [Field k] {J I₀ : Type*} {N : ℕ}

/-- Values on the shared edges, read on all pairs. -/
def edgeLabels [Nonempty J] (L : PreAbstractSimplicialComplex (Fin 5)) (l : L.OrdEdge → J) :
    Fin 5 × Fin 5 → J :=
  extend Subtype.val l fun _ => Classical.arbitrary J

/-- Values on the shared triangles, named by the pairs of vertices that they miss. -/
def triangleStates [Nonempty I₀] (L : PreAbstractSimplicialComplex (Fin 5))
    (r : L.OrdTriangle → I₀) (x : Fin 5 × Fin 5) : I₀ :=
  extend Subtype.val r (fun _ => Classical.arbitrary I₀)
    (triangleVertex x 0, triangleVertex x 1, triangleVertex x 2)

/-- The weights of the edges outside the side, the shared ones frozen to `l`. -/
def outerEdgeWeight (e : Fin 5 → Fin N) (L : PreAbstractSimplicialComplex (Fin 5)) (d : J → k)
    (l : L.OrdEdge → J) (x y : Fin N) (j : J) : k :=
  if h : ∃ ε : L.OrdEdge, (e ε.1.1, e ε.1.2) = (x, y) then (if j = l h.choose then d j else 0)
  else d j

/-- The weights of the triangles outside the side, the shared ones frozen to `r`. -/
def outerTriangleWeight (e : Fin 5 → Fin N) (L : PreAbstractSimplicialComplex (Fin 5))
    (wt : Fin N → Fin N → Fin N → I₀ → k) (r : L.OrdTriangle → I₀) (x y z : Fin N) (i : I₀) : k :=
  if h : ∃ τ : L.OrdTriangle, (e τ.1.1, e τ.1.2.1, e τ.1.2.2) = (x, y, z) then
    (if i = r h.choose then wt x y z i else 0)
  else wt x y z i

variable [Nonempty J] [Nonempty I₀]

/-- The weights of the edges on the side, the shared ones frozen to `l`. -/
def sideEdgeWeight (L : PreAbstractSimplicialComplex (Fin 5)) (d : J → k) (l : L.OrdEdge → J)
    (a b : Fin 5) (j : J) : k :=
  if (a, b) ∈ Set.range (Subtype.val : L.OrdEdge → _) then
    (if j = edgeLabels L l (a, b) then 1 else 0)
  else d j

/-- The weights of the triangles on the side, the shared ones frozen to `r`. -/
def sideTriangleWeight (L : PreAbstractSimplicialComplex (Fin 5)) (r : L.OrdTriangle → I₀)
    (a b z : Fin 5) (i : I₀) : k :=
  if (a, b, z) ∈ Set.range (Subtype.val : L.OrdTriangle → _) then
    (if i = extend Subtype.val r (fun _ => Classical.arbitrary I₀) (a, b, z) then 1 else 0)
  else 1

variable [Fintype J] [Fintype I₀]

/-- The sum of a side with the shared values frozen is the sum of the side with these values
outside. -/
theorem positionalSum_sideComplex {L : PreAbstractSimplicialComplex (Fin 5)} {e : Fin 5 → Fin N}
    {P : Finset (Fin 5)} (hL : ∀ t, t ∈ L.faces ↔ t.Nonempty ∧ ¬P ⊆ t ∧ ¬Pᶜ ⊆ t)
    {O : Set (Fin 4 → Fin N)} {σ : Bool}
    (hO : ∀ a ∈ P, e ∘ a.succAbove ∈ O ↔ xor σ (decide (Even (a : ℕ))) = true)
    (gp gn : TetWeights k J I₀) (d : J → k) (c : k) {G : Type*} (g : Fin 5 → Fin 5 → G)
    (l : L.OrdEdge → J) (r : L.OrdTriangle → I₀) :
    (if P.card = 4 then c⁻¹ else 1) *
        positionalSum gp gn ∅ (sideEdgeWeight L d l) (sideTriangleWeight L r) (sideComplex P)
          {w | e ∘ w ∈ O} =
      sideSum gp gn (fun _ : G => Finset.univ) (fun _ _ _ => Finset.univ) d c σ g P
        (edgeLabels L l) (triangleStates L r) := by
  let de : ℕ → ℕ → J → k := fun a b j =>
    if h : a < 5 ∧ b < 5 then sideEdgeWeight (k := k) L d l ⟨a, h.1⟩ ⟨b, h.2⟩ j else 0
  let wtn : ℕ → ℕ → ℕ → I₀ → k := fun a b z i =>
    if h : a < 5 ∧ b < 5 ∧ z < 5 then sideTriangleWeight (k := k) L r ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨z, h.2.2⟩ i else 0
  have hde : ∀ a b : Fin 5, de a b = sideEdgeWeight (k := k) L d l a b := fun a b => funext fun j =>
    dif_pos (And.intro a.isLt b.isLt)
  have hwn : ∀ a b z : Fin 5, wtn a b z = sideTriangleWeight (k := k) L r a b z := fun a b z => funext fun i =>
    dif_pos (And.intro a.isLt (And.intro b.isLt z.isLt))
  have hval : IsOrdEmbedding (Fin.val : Fin 5 → ℕ) (sideComplex P) ((sideComplex P).map Fin.val) :=
    ⟨Fin.val_injective, fun _ _ h _ => h, fun s hs => mem_faces_map.2 ⟨s, hs, rfl⟩⟩
  rw [← positionalSum_eq_of_forall_exists_image hval (fun t ht => mem_faces_map.1 ht)
    (P' := (Fin.val ∘ ·) '' {w | e ∘ w ∈ O}) (de' := de) (wt' := wtn)
    (fun τ => Fin.val_injective.comp_left.mem_set_image) (fun ε => hde _ _) (fun τ => hwn _ _ _)]
  refine (positionalSum_eq_sideSum (L := (sideComplex P).map Fin.val) (fun t => ⟨?_, ?_⟩) (fun a ha => ?_)
    gp gn _ d c g _ _ (de := de) (wt := wtn) ?_ ?_ ?_ ?_ ?_ ?_ ?_).symm
  · intro ht
    obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 ht
    refine ⟨hs.1.image _, fun x hx => ?_, fun h => hs.2 ?_⟩
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 y.isLt
    · rw [Finset.map_eq_image] at h
      exact (Finset.image_subset_image_iff Fin.val_injective).1 h
  · rintro ⟨hne, hsub, hP⟩
    have himg : (Finset.univ.filter fun a : Fin 5 => (a : ℕ) ∈ t).image Fin.val = t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, Finset.mem_range.1 (hsub hx)⟩, hx, rfl⟩⟩
    refine mem_faces_map.2 ⟨_, ⟨?_, fun h => hP ?_⟩, himg⟩
    · exact Finset.image_nonempty.1 (himg.symm ▸ hne)
    · rw [← himg, Finset.map_eq_image]
      exact Finset.image_subset_image h
  · rw [Fin.val_injective.comp_left.mem_set_image]
    exact hO a ha
  · exact fun x _ j _ => Finset.mem_univ j
  · intro x hx j _
    rw [hde]
    refine if_neg fun ⟨ε, h⟩ => ((hL _).1 ε.2.2).2.2 ?_
    rw [h]
    exact (Finset.mem_filter.1 hx).2.2
  · intro x hx hx' j hj
    obtain ⟨-, hlt, hne⟩ := Finset.mem_filter.1 hx
    have hmemL : x ∈ Set.range (Subtype.val : L.OrdEdge → _) := ⟨⟨x, hlt, (hL _).2 ⟨by simp,
      fun h => hne (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, by rwa [compl_compl]⟩),
      fun h => hx' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h⟩)⟩⟩, rfl⟩
    rw [hde] at hj
    replace hj : (if x ∈ Set.range (Subtype.val : L.OrdEdge → _) then
      (if j = edgeLabels L l x then (1 : k) else 0) else d j) ≠ 0 := hj
    rw [if_pos hmemL] at hj
    exact by_contra fun hn => hj (if_neg hn)
  · intro x hx hx'
    obtain ⟨-, hlt, hne⟩ := Finset.mem_filter.1 hx
    have hmemL : x ∈ Set.range (Subtype.val : L.OrdEdge → _) := ⟨⟨x, hlt, (hL _).2 ⟨by simp,
      fun h => hne (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, by rwa [compl_compl]⟩),
      fun h => hx' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h⟩)⟩⟩, rfl⟩
    rw [hde]
    exact (if_pos hmemL).trans (if_pos rfl)
  · intro x hx i
    rw [hwn]
    obtain ⟨-, hlt, h1, h2⟩ := Finset.mem_filter.1 hx
    refine if_neg fun ⟨τ, h⟩ => ((hL _).1 τ.2.2.2).2.2 ?_
    rw [h]
    intro a ha
    exact (exists_triangleVertex_iff x hlt a).2
      ⟨fun h => Finset.mem_compl.1 ha (h ▸ h1), fun h => Finset.mem_compl.1 ha (h ▸ h2)⟩
  all_goals
    intro x hx hx'
    obtain ⟨-, hlt, hne⟩ := Finset.mem_filter.1 hx
    have hout : ∀ {B : Finset (Fin 5)}, x ∉ sideTriangles B → ¬Bᶜ ⊆
        ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} : Finset (Fin 5)) := by
      intro B hB h
      refine hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, ?_, ?_⟩) <;>
        by_contra hn <;>
        simpa using (exists_triangleVertex_iff x hlt _).1 (h (Finset.mem_compl.2 hn))
    obtain ⟨h0, h1⟩ := triangleVertex_strictMono x hlt
    have hmemL : (triangleVertex x 0, triangleVertex x 1, triangleVertex x 2) ∈
        Set.range (Subtype.val : L.OrdTriangle → _) :=
      ⟨⟨(triangleVertex x 0, triangleVertex x 1, triangleVertex x 2), h0, h1,
        (hL _).2 ⟨Finset.insert_nonempty _ _,
          fun h => hout (B := Pᶜ) hne (by rwa [compl_compl]), hout (B := P) hx'⟩⟩, rfl⟩
  · intro i hi
    rw [hwn] at hi
    simp only [sideTriangleWeight, if_pos hmemL] at hi
    exact by_contra fun hn => hi (if_neg hn)
  · rw [hwn]
    exact (if_pos hmemL).trans (if_pos rfl)

/-- **The sum split at a side.**  The two factors are the sum of the rest with the shared values
frozen and the sum of the side with these values outside. -/
theorem positionalSum_eq_sum_sideSum {K K₁ : PreAbstractSimplicialComplex (Fin N)}
    {L : PreAbstractSimplicialComplex (Fin 5)} {e : Fin 5 → Fin N} (he : StrictMono e)
    {P : Finset (Fin 5)} (hL : ∀ t, t ∈ L.faces ↔ t.Nonempty ∧ ¬P ⊆ t ∧ ¬Pᶜ ⊆ t)
    (hK₁ : ∀ t, t ∈ K₁.faces ↔ t ∈ K.faces ∧ ¬Pᶜ.image e ⊆ t)
    (hmem : ∀ s : Finset (Fin 5), s.image e ∈ K.faces ↔ s.Nonempty ∧ ¬P ⊆ s)
    (hstar : ∀ t ∈ K.faces, Pᶜ.image e ⊆ t → t ⊆ Finset.univ.image e)
    {O O₁ : Set (Fin 4 → Fin N)} {σ : Bool}
    (hO : ∀ a ∈ P, e ∘ a.succAbove ∈ O ↔ xor σ (decide (Even (a : ℕ))) = true)
    (hO₁ : ∀ τ : K₁.OrdTetrahedron, τ.toFun ∈ O ↔ τ.toFun ∈ O₁)
    (gp gn : TetWeights k J I₀) (d : J → k) {wt : Fin N → Fin N → Fin N → I₀ → k}
    (hwt : ∀ x ∈ sideTriangles P, ∀ i,
      wt (e (triangleVertex x 0)) (e (triangleVertex x 1)) (e (triangleVertex x 2)) i = 1)
    (c : k) {G : Type*} (g : Fin 5 → Fin 5 → G) :
    (if P.card = 4 then c⁻¹ else 1) * positionalSum gp gn ∅ (fun _ _ => d) wt K O =
      ∑ᶠ v : (L.OrdEdge → J) × (L.OrdTriangle → I₀),
        positionalSum gp gn ∅ (outerEdgeWeight e L d v.1) (outerTriangleWeight e L wt v.2) K₁ O₁ *
          sideSum gp gn (fun _ : G => Finset.univ) (fun _ _ _ => Finset.univ) d c σ g P
            (edgeLabels L v.1) (triangleStates L v.2) := by
  have hinj : Injective e := he.injective
  have hglue : IsGluing L K₁ (sideComplex P) K e id id e :=
    { left₀ := ⟨hinj, fun _ _ h _ => he h, fun s hs => (hK₁ _).2
        ⟨(hmem s).2 ⟨((hL s).1 hs).1, ((hL s).1 hs).2.1⟩,
          fun h => ((hL s).1 hs).2.2 ((Finset.image_subset_image_iff hinj).1 h)⟩⟩
      right₀ := ⟨injective_id, fun _ _ h _ => h, fun s hs => by
        rw [Finset.image_id]; exact ⟨((hL s).1 hs).1, ((hL s).1 hs).2.1⟩⟩
      left := ⟨injective_id, fun _ _ h _ => h, fun s hs => by
        rw [Finset.image_id]; exact ((hK₁ s).1 hs).1⟩
      right := ⟨hinj, fun _ _ h _ => he h, fun s hs => (hmem s).2 hs⟩
      comm := fun _ => rfl
      exists_mem := fun t ht => by
        by_cases hA : Pᶜ.image e ⊆ t
        · obtain ⟨s, -, hst⟩ := Finset.subset_image_iff.1 (hstar t ht hA)
          exact Or.inr ⟨s, (hmem s).1 (hst ▸ ht), hst⟩
        · exact Or.inl ⟨t, (hK₁ t).2 ⟨ht, hA⟩, Finset.image_id⟩
      inter := fun t₁ h₁ t₂ h₂ h => by
        rw [Finset.image_id] at h
        exact ⟨t₂, (hL _).2 ⟨h₂.1, h₂.2, fun hA =>
          ((hK₁ _).1 h₁).2 (h ▸ Finset.image_subset_image hA)⟩, h.symm⟩
      card_le := fun s hs => by
        obtain ⟨-, hP, hP'⟩ := (hL s).1 hs
        obtain ⟨a, ha, has⟩ := Finset.not_subset.1 hP
        obtain ⟨b, hb, hbs⟩ := Finset.not_subset.1 hP'
        have hab : a ≠ b := fun h => Finset.mem_compl.1 hb (h ▸ ha)
        have := Finset.card_le_card (show s ⊆ (Finset.univ.erase a).erase b from fun x hx =>
          Finset.mem_erase.2 ⟨fun h => hbs (h ▸ hx),
            Finset.mem_erase.2 ⟨fun h => has (h ▸ hx), Finset.mem_univ _⟩⟩)
        simpa [Finset.card_erase_of_mem, hab.symm] using this }
  have hchE : ∀ (ε : L.OrdEdge), ∃ h : ∃ ε' : L.OrdEdge, (e ε'.1.1, e ε'.1.2) = (e ε.1.1, e ε.1.2),
      h.choose = ε := fun ε => ⟨⟨ε, rfl⟩, Subtype.ext (hinj.prodMap hinj
        (Exists.choose_spec (⟨ε, rfl⟩ : ∃ ε' : L.OrdEdge,
          (e ε'.1.1, e ε'.1.2) = (e ε.1.1, e ε.1.2))))⟩
  have hchT : ∀ (τ : L.OrdTriangle), ∃ h : ∃ τ' : L.OrdTriangle,
      (e τ'.1.1, e τ'.1.2.1, e τ'.1.2.2) = (e τ.1.1, e τ.1.2.1, e τ.1.2.2),
      h.choose = τ := fun τ => ⟨⟨τ, rfl⟩, Subtype.ext (hinj.prodMap (hinj.prodMap hinj)
        (Exists.choose_spec (⟨τ, rfl⟩ : ∃ τ' : L.OrdTriangle,
          (e τ'.1.1, e τ'.1.2.1, e τ'.1.2.2) = (e τ.1.1, e τ.1.2.1, e τ.1.2.2))))⟩
  have hlabel : ∀ (l : L.OrdEdge → J) (ε : L.OrdEdge), edgeLabels L l ε.1 = l ε := fun l =>
    Subtype.val_injective.extend_apply l _
  have hstate : ∀ (r : L.OrdTriangle → I₀) (τ : L.OrdTriangle),
      extend Subtype.val r (fun _ => Classical.arbitrary I₀) τ.1 = r τ := fun r =>
    Subtype.val_injective.extend_apply r _
  have hde₂ : ∀ (l : L.OrdEdge → J) (ε : L.OrdEdge) j, sideEdgeWeight (k := k) L d l ε.1.1 ε.1.2 j = if j = l ε then 1 else 0 := by
    intro l ε j
    show (if ε.1 ∈ Set.range Subtype.val then
      (if j = edgeLabels L l ε.1 then (1 : k) else 0) else d j) = _
    rw [if_pos ⟨ε, rfl⟩, hlabel]
  have hwt₂ : ∀ (r : L.OrdTriangle → I₀) (τ : L.OrdTriangle) i,
      sideTriangleWeight (k := k) L r τ.1.1 τ.1.2.1 τ.1.2.2 i = if i = r τ then 1 else 0 := by
    intro r τ i
    show (if τ.1 ∈ Set.range Subtype.val then (if i =
      extend Subtype.val r (fun _ => Classical.arbitrary I₀) τ.1 then (1 : k) else 0) else 1) = _
    rw [if_pos ⟨τ, rfl⟩, hstate]
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite K₁.OrdEdge := Subtype.finite
  have : Finite K₁.OrdTriangle := Subtype.finite
  have : Finite (sideComplex P).OrdEdge := Subtype.finite
  have : Finite (sideComplex P).OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite ((L.OrdEdge → J) × (L.OrdTriangle → I₀))
  rw [positionalSum_eq_sum_mul hglue (fun v : (L.OrdEdge → J) × (L.OrdTriangle → I₀) => v.1)
    (fun v => v.2) (fun _ _ h => h) (P₁ := O₁) (P₂ := {w | e ∘ w ∈ O}) (Q₁ := ∅) (Q₂ := ∅)
    (de₁ := fun v => outerEdgeWeight e L d v.1) (de₂ := fun v => sideEdgeWeight L d v.1)
    (wt₁ := fun v => outerTriangleWeight e L wt v.2) (wt₂ := fun v => sideTriangleWeight L v.2)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hO₁ (fun _ => Iff.rfl)
    ?he₁ ?he₂ ?he₀₁ ?he₀₂ ?he₀ ?ht₁ ?ht₂ ?ht₀₁ ?ht₀₂ ?ht₀
    (fun p _ => ⟨(_, _), rfl, rfl⟩) (fun _ => Set.toFinite _) (fun _ => Set.toFinite _),
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  case he₁ =>
    intro v ε hε
    funext j
    refine dif_neg fun ⟨ε', h⟩ => hε ⟨ε', Subtype.ext h⟩
  case he₂ =>
    intro v ε hε
    funext j
    refine if_neg fun ⟨ε', h⟩ => hε ⟨ε', Subtype.ext h⟩
  case he₀₁ =>
    intro v ε j hj
    obtain ⟨h, hc⟩ := hchE ε
    simp only [outerEdgeWeight, dif_pos h, hc] at hj
    exact by_contra fun hne => hj (if_neg hne)
  case he₀₂ =>
    intro v ε j hj
    simp only [id_eq, hde₂] at hj
    exact by_contra fun hne => hj (if_neg hne)
  case he₀ =>
    intro v ε
    obtain ⟨h, hc⟩ := hchE ε
    simp only [id_eq, outerEdgeWeight, dif_pos h, hc, hde₂, if_true, mul_one]
  case ht₁ =>
    intro v τ hτ
    funext i
    refine dif_neg fun ⟨τ', h⟩ => hτ ⟨τ', Subtype.ext h⟩
  case ht₂ =>
    intro v τ hτ
    funext i
    obtain ⟨⟨a, b, z⟩, hab, hbz, hf⟩ := τ
    have hnot : ({a, b, z} : Finset (Fin 5)) ∉ L.faces := fun hm =>
      hτ ⟨⟨(a, b, z), hab, hbz, hm⟩, rfl⟩
    obtain ⟨x, hx, rfl, rfl, rfl⟩ := exists_pair_triangleVertex_eq a b z hab hbz
    refine (if_neg fun ⟨τ', h⟩ => hτ ⟨τ', Subtype.ext h⟩).trans (hwt x ?_ i).symm
    have hP' : Pᶜ ⊆ ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} : Finset _) :=
      by_contra fun h => hnot ((hL _).2 ⟨hf.1, hf.2, h⟩)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, ?_, ?_⟩ <;>
      by_contra hn <;>
      simpa using (exists_triangleVertex_iff x hx _).1 (hP' (Finset.mem_compl.2 hn))
  case ht₀₁ =>
    intro v τ i hi
    obtain ⟨h, hc⟩ := hchT τ
    simp only [outerTriangleWeight, dif_pos h, hc] at hi
    exact by_contra fun hne => hi (if_neg hne)
  case ht₀₂ =>
    intro v τ i hi
    simp only [id_eq, hwt₂] at hi
    exact by_contra fun hne => hi (if_neg hne)
  case ht₀ =>
    intro v τ
    obtain ⟨h, hc⟩ := hchT τ
    simp only [id_eq, outerTriangleWeight, dif_pos h, hc, hwt₂, if_true, mul_one]
  -- each side factor is the sum of the side
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm]
  exact congrArg _ (positionalSum_sideComplex hL hO gp gn d c g v.1 v.2)

end ShortProofs.TVInvariance
