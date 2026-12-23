/-
The gluing of the tetrahedra of a finite simplicial complex.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Triangulation.Basic

/-!
# Gluings from simplicial complexes

Tetrahedra are given by their four vertices `V i : Fin 4 → Fin N`, no two with the same set.  When
every triangle of a tetrahedron lies in exactly one other tetrahedron, the tetrahedra make a
gluing; when, moreover, the tetrahedra at each simplex are joined through triangles at it, the
space of that gluing is the union of the closed simplices.

## Main definitions and results

* `NormalSurfaces.IsPairingOf V g`: the gluing `g` pairs faces with the same vertices.
* `NormalSurfaces.exists_isPairingOf`: such a gluing exists; `exists_isPairingOf_of_choice`
  chooses the neighbours when a triangle lies in several tetrahedra.
* `NormalSurfaces.IsPairingOf.nonempty_homeomorph`: its space is the realisation.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Set

namespace NormalSurfaces

variable {m N : ℕ} (V : Fin m → Fin 4 → Fin N)

/-- The vertices of a tetrahedron. -/
def tetraSet (i : Fin m) : Finset (Fin N) := Finset.univ.image (V i)

/-- The vertices of the face `a` of the tetrahedron `i`. -/
def triangleSet (i : Fin m) (a : Fin 4) : Finset (Fin N) := (Finset.univ.erase a).image (V i)

/-- The labels of a tetrahedron are those of its corners. -/
theorem mem_tetraSet {i : Fin m} {v : Fin N} : v ∈ tetraSet V i ↔ ∃ b, V i b = v := by
  simp [tetraSet]

/-- The labels of a face are those of the other corners. -/
theorem mem_triangleSet {i : Fin m} {a : Fin 4} {v : Fin N} :
    v ∈ triangleSet V i a ↔ ∃ b ≠ a, V i b = v := by
  simp [triangleSet]

/-- The gluing `g` takes every face to a face of another tetrahedron with the same vertices. -/
def IsPairingOf (g : TetrahedralGluing (Fin m)) : Prop :=
  ∀ i a, (g.partner (i, a)).1 ≠ i ∧
    ∀ b, b ≠ a → V (g.partner (i, a)).1 (g.vertexMap (i, a) b) = V i b

variable {V} (hV : ∀ i, Function.Injective (V i))

include hV in
/-- A face has three labels. -/
theorem card_triangleSet (i : Fin m) (a : Fin 4) : (triangleSet V i a).card = 3 := by
  rw [triangleSet, Finset.card_image_of_injective _ (hV i)]
  simp

include hV in
/-- A tetrahedron has four labels. -/
theorem card_tetraSet (i : Fin m) : (tetraSet V i).card = 4 := by
  rw [tetraSet, Finset.card_image_of_injective _ (hV i)]
  simp

/-- The labels of a face are labels of its tetrahedron. -/
theorem triangleSet_subset (i : Fin m) (a : Fin 4) : triangleSet V i a ⊆ tetraSet V i :=
  Finset.image_subset_image (Finset.erase_subset _ _)

include hV in
/-- Two tetrahedra through one triangle match its corners. -/
theorem exists_perm_of_subset {i j : Fin m} {a : Fin 4} (h : triangleSet V i a ⊆ tetraSet V j) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ b, b ≠ a → V j (σ b) = V i b := by
  classical
  have hmem : ∀ b, b ≠ a → ∃ d, V j d = V i b := fun b hb =>
    (mem_tetraSet V).1 (h ((mem_triangleSet V).2 ⟨b, hb, rfl⟩))
  choose f hf using hmem
  let φ : {b : Fin 4 // b ≠ a} → Fin 4 := fun b => f b b.2
  have hφ : Function.Injective φ := fun b c e => Subtype.ext (hV i (by
    rw [← hf b b.2, ← hf c c.2]; exact congrArg (V j) e))
  refine ⟨(Equiv.ofInjective φ hφ).extendSubtype, fun b hb => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ b hb]
  exact hf b hb

include hV in
/-- A bijection of corners that matches the faces is determined. -/
theorem perm_eq_of_match {i j : Fin m} {a : Fin 4} {σ ρ : Equiv.Perm (Fin 4)}
    (hσ : ∀ b, b ≠ a → V j (σ b) = V i b) (hρ : ∀ b, b ≠ a → V j (ρ b) = V i b) : σ = ρ := by
  have hne : ∀ b, b ≠ a → σ b = ρ b := fun b hb => hV j ((hσ b hb).trans (hρ b hb).symm)
  ext1 b
  rcases eq_or_ne b a with rfl | hb
  · obtain ⟨c, hc⟩ := ρ.surjective (σ b)
    rcases eq_or_ne c b with rfl | hcb
    · exact hc.symm
    · exact absurd (σ.injective ((hne c hcb).trans hc)) hcb
  · exact hne b hb

include hV in
/-- A symmetric choice of one tetrahedron across every triangle makes a gluing. -/
theorem exists_isPairingOf_of_choice {R : Fin m → Fin 4 → Fin m → Prop}
    (hR : ∀ i a j, R i a j → j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j)
    (hone : ∀ i a, ∃! j, R i a j)
    (hsymm : ∀ i a j (σ : Equiv.Perm (Fin 4)), R i a j → (∀ b, b ≠ a → V j (σ b) = V i b) →
      R j (σ a) i) :
    ∃ g : TetrahedralGluing (Fin m), IsPairingOf V g ∧ ∀ i a, R i a (g.partner (i, a)).1 := by
  classical
  choose other hother using fun i a => (hone i a).exists
  choose perm hperm using fun i a => exists_perm_of_subset hV (hR i a _ (hother i a)).2
  let p : Fin m × Fin 4 → Fin m × Fin 4 := fun f => (other f.1 f.2, perm f.1 f.2 f.2)
  have hinv : ∀ i a, ∀ b, b ≠ (perm i a a) → V i ((perm i a)⁻¹ b) = V (other i a) b := by
    intro i a b hb
    have hne : (perm i a)⁻¹ b ≠ a := fun e => hb (Equiv.Perm.inv_eq_iff_eq.1 e)
    rw [← hperm i a _ hne]
    simp
  have hback : ∀ i a, other (other i a) (perm i a a) = i := fun i a =>
    (hone _ _).unique (hother _ _) (hsymm i a _ _ (hother i a) (hperm i a))
  have hpermback : ∀ i a, perm (other i a) (perm i a a) = (perm i a)⁻¹ := fun i a =>
    perm_eq_of_match hV (j := i)
      (fun b hb => by rw [← hperm (other i a) (perm i a a) b hb, hback])
      (hinv i a)
  refine ⟨{
    partner := p
    vertexMap := fun f => perm f.1 f.2
    partner_partner := fun f => ?_
    partner_ne := fun f e => (hR _ _ _ (hother f.1 f.2)).1 (congrArg Prod.fst e)
    vertexMap_self := fun f => rfl
    vertexMap_partner := fun f => hpermback f.1 f.2 },
    fun i a => ⟨(hR _ _ _ (hother i a)).1, hperm i a⟩, hother⟩
  simp only [p, hback, hpermback]
  simp

include hV in
/-- When every triangle is in exactly one other tetrahedron, the tetrahedra make a gluing. -/
theorem exists_isPairingOf
    (htwo : ∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j) :
    ∃ g : TetrahedralGluing (Fin m), IsPairingOf V g := by
  refine (exists_isPairingOf_of_choice hV (fun i a j h => h) htwo fun i a j σ h hσ =>
    ⟨h.1.symm, fun v hv => ?_⟩).imp fun g hg => hg.1
  obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hv
  refine (mem_tetraSet V).2 ⟨σ⁻¹ b, ?_⟩
  rw [← hσ _ fun e => hb (Equiv.Perm.inv_eq_iff_eq.1 e)]
  simp

namespace IsPairingOf

variable {g : TetrahedralGluing (Fin m)} (hg : IsPairingOf V g)

include hg in
/-- The labels of a face are labels of the tetrahedron across it. -/
theorem triangleSet_subset_partner (i : Fin m) (a : Fin 4) :
    triangleSet V i a ⊆ tetraSet V (g.partner (i, a)).1 := fun v hv => by
  obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hv
  exact (mem_tetraSet V).2 ⟨_, (hg i a).2 b hb⟩

variable (V) in
/-- The point of the realisation at a point of a tetrahedron. -/
noncomputable def toRealisation (p : Σ _ : Fin m, stdSimplex ℝ (Fin 4)) : Fin N → ℝ :=
  (stdSimplex.map (V p.1) p.2 : Fin N → ℝ)

/-- The coordinate at a label of the image of a point. -/
theorem toRealisation_apply (p : Σ _ : Fin m, stdSimplex ℝ (Fin 4)) (v : Fin N) :
    toRealisation V p v = ∑ b, if V p.1 b = v then (p.2 : Fin 4 → ℝ) b else 0 := by
  classical
  rw [toRealisation, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

include hV in
/-- The coordinate at the label of a corner is that of the corner. -/
theorem toRealisation_apply_vertex (p : Σ _ : Fin m, stdSimplex ℝ (Fin 4)) (b : Fin 4) :
    toRealisation V p (V p.1 b) = (p.2 : Fin 4 → ℝ) b := by
  rw [toRealisation_apply, Finset.sum_eq_single b (fun c _ hc => if_neg ((hV p.1).ne hc)) (by simp),
    if_pos rfl]

/-- A point lands in the face of its tetrahedron. -/
theorem toRealisation_mem (p : Σ _ : Fin m, stdSimplex ℝ (Fin 4)) :
    toRealisation V p ∈ closedFace (tetraSet V p.1) := by
  refine ⟨(stdSimplex.map (V p.1) p.2).2, fun v hv => ?_⟩
  rw [toRealisation_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg fun e => hv ((mem_tetraSet V).2 ⟨b, e⟩)

include hg in
/-- Glued points have one image. -/
theorem toRealisation_eq_of_glued {p q : Σ _ : Fin m, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    toRealisation V p = toRealisation V q := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨a, hxa, hj, hxy⟩ := h
  subst hj
  funext v
  rw [toRealisation_apply, toRealisation_apply,
    ← Equiv.sum_comp (g.vertexMap (i, a))
      fun d => if V (g.partner (i, a)).1 d = v then (y : Fin 4 → ℝ) d else 0]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hxy]
  rcases eq_or_ne b a with rfl | hb
  · simp [hxa]
  · rw [(hg i a).2 b hb]

include hV in
/-- One step across a triangle that contains all vertices of a point keeps the point, if the face
is glued to that tetrahedron. -/
theorem exists_glued_step {i j : Fin m}
    (hnext : ∀ a, j ≠ i → triangleSet V i a ⊆ tetraSet V j → (g.partner (i, a)).1 = j)
    {x : stdSimplex ℝ (Fin 4)} {s : Finset (Fin N)}
    (hsupp : ∀ v, toRealisation V ⟨i, x⟩ v ≠ 0 → v ∈ s)
    (hsj : s ⊆ tetraSet V j) (hc : (tetraSet V i ∩ tetraSet V j).card = 3) :
    ∃ y, Quot.mk g.Glued ⟨i, x⟩ = Quot.mk g.Glued ⟨j, y⟩ := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (tetraSet V i \ tetraSet V j).card = 1 by
    rw [Finset.card_sdiff, Finset.inter_comm, hc, card_tetraSet hV])
  obtain ⟨hvi, hvj⟩ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  obtain ⟨a, rfl⟩ := (mem_tetraSet V).1 hvi
  have hij : j ≠ i := fun e => hvj (e ▸ hvi)
  have hsub : triangleSet V i a ⊆ tetraSet V j := fun w hw => by
    by_contra hwj
    obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hw
    exact hb (hV i (Finset.mem_singleton.1 (hv ▸ Finset.mem_sdiff.2
      ⟨triangleSet_subset i a hw, hwj⟩)))
  obtain rfl := hnext a hij hsub
  have hxa : (x : Fin 4 → ℝ) a = 0 := by
    by_contra hne
    exact hvj (hsj (hsupp _ (by rwa [toRealisation_apply_vertex hV])))
  refine ⟨stdSimplex.map (g.vertexMap (i, a)) x, Quot.sound ⟨a, hxa, rfl, fun c => ?_⟩⟩
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    show Finset.univ.filter (fun b => g.vertexMap (i, a) b = g.vertexMap (i, a) c) = {c} by
      ext b; simp]
  simp

include hV hg in
/-- Among tetrahedra that are joined through triangles at every simplex and glued to one another
across them, points with the same weights are one point of the gluing. -/
theorem mk_eq_of_toRealisation_eq {ι : Type*} (e : ι → Fin m)
    (hnext : ∀ i a j, e j ≠ e i → triangleSet V (e i) a ⊆ tetraSet V (e j) →
      (g.partner (e i, a)).1 = e j)
    (hconn : ∀ i j (s : Finset (Fin N)), s.Nonempty → s ⊆ tetraSet V (e i) →
      s ⊆ tetraSet V (e j) → Relation.ReflTransGen (fun k l =>
        (s ⊆ tetraSet V (e k) ∧ s ⊆ tetraSet V (e l)) ∧
          (tetraSet V (e k) ∩ tetraSet V (e l)).card = 3) i j)
    {i j : ι} {x y : stdSimplex ℝ (Fin 4)}
    (h : toRealisation V ⟨e i, x⟩ = toRealisation V ⟨e j, y⟩) :
    Quot.mk g.Glued ⟨e i, x⟩ = Quot.mk g.Glued ⟨e j, y⟩ := by
  classical
  let φ : g.space → Fin N → ℝ := Quot.lift (toRealisation V) fun p q h =>
    hg.toRealisation_eq_of_glued h
  set s : Finset (Fin N) := Finset.univ.filter fun v => toRealisation V ⟨e i, x⟩ v ≠ 0
  have hs : ∀ k z, toRealisation V ⟨k, z⟩ = toRealisation V ⟨e i, x⟩ → s ⊆ tetraSet V k := by
    intro k z hz v hv
    by_contra hvk
    exact (Finset.mem_filter.1 hv).2 (hz ▸ (toRealisation_mem ⟨k, z⟩).2 v hvk)
  have hne : s.Nonempty := by
    rw [Finset.filter_nonempty_iff]
    by_contra hall
    push Not at hall
    have := (toRealisation_mem (V := V) ⟨e i, x⟩).1.2
    simp [Finset.sum_eq_zero fun v hv => hall v hv] at this
  suffices H : ∀ k, Relation.ReflTransGen (fun k l =>
      (s ⊆ tetraSet V (e k) ∧ s ⊆ tetraSet V (e l)) ∧
        (tetraSet V (e k) ∩ tetraSet V (e l)).card = 3) i k →
      ∃ z, Quot.mk g.Glued ⟨e i, x⟩ = Quot.mk g.Glued ⟨e k, z⟩ by
    obtain ⟨z, hz⟩ := H j (hconn i j s hne (hs _ x rfl) (hs _ y h.symm))
    rw [hz]
    have e' : toRealisation V ⟨e j, z⟩ = toRealisation V ⟨e j, y⟩ :=
      (congrArg φ hz).symm.trans h
    suffices z = y by rw [this]
    ext b
    simpa only [toRealisation_apply_vertex hV] using congrFun e' (V (e j) b)
  intro k hk
  induction hk with
  | refl => exact ⟨x, rfl⟩
  | @tail k l _ hstep ih =>
    obtain ⟨z, hz⟩ := ih
    have hzx : toRealisation V ⟨e k, z⟩ = toRealisation V ⟨e i, x⟩ := (congrArg φ hz).symm
    obtain ⟨w, hw⟩ := exists_glued_step hV (fun a => hnext k a l) (x := z) (s := s)
      (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hzx ▸ hv⟩) hstep.1.2 hstep.2
    exact ⟨w, hz.trans hw⟩

include hV in
/-- Every point of a closed simplex is the image of a point of its tetrahedron. -/
theorem exists_toRealisation_eq {i : Fin m} {w : Fin N → ℝ}
    (hw : w ∈ closedFace (tetraSet V i)) : ∃ x, toRealisation V ⟨i, x⟩ = w := by
  classical
  obtain ⟨⟨hpos, hsum⟩, hzero⟩ := hw
  have hsumV : ∑ b, w (V i b) = 1 := by
    rw [← hsum, ← Finset.sum_image (f := w) fun b _ c _ e => hV i e]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv
  refine ⟨⟨fun b => w (V i b), fun b => hpos _, hsumV⟩, funext fun v => ?_⟩
  by_cases hv : v ∈ tetraSet V i
  · obtain ⟨b, rfl⟩ := (mem_tetraSet V).1 hv
    exact toRealisation_apply_vertex hV _ b
  · rw [(toRealisation_mem ⟨i, _⟩).2 v hv, hzero v hv]

include hV hg in
/-- The map that sends each point to its weights on the labels is a homeomorphism onto the union of
the closed simplices, if the tetrahedra at each simplex are joined through triangles at it. -/
theorem exists_homeomorph (htwo : ∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j)
    (hconn : ∀ i j (s : Finset (Fin N)), s.Nonempty → s ⊆ tetraSet V i → s ⊆ tetraSet V j →
      Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
        (tetraSet V k ∩ tetraSet V l).card = 3) i j) :
    ∃ e : g.space ≃ₜ (⋃ i, closedFace (tetraSet V i) : Set (Fin N → ℝ)),
      ∀ p, (e (Quot.mk g.Glued p) : Fin N → ℝ) = toRealisation V p := by
  let φ : g.space → (⋃ i, closedFace (tetraSet V i) : Set (Fin N → ℝ)) :=
    Quot.lift (fun p => ⟨toRealisation V p, mem_iUnion.2 ⟨p.1, toRealisation_mem p⟩⟩)
      fun p q h => Subtype.ext (hg.toRealisation_eq_of_glued h)
  have hφc : Continuous φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun i => ?_) _)
    exact continuous_subtype_val.comp (stdSimplex.continuous_map (V i))
  have hinj : Function.Injective φ := by
    intro P Q h
    induction P using Quot.ind with
    | mk p =>
    induction Q using Quot.ind with
    | mk q =>
    exact hg.mk_eq_of_toRealisation_eq hV id (fun i a j hji hsub => ((htwo i a).unique
      ⟨hji, hsub⟩ ⟨(hg i a).1, hg.triangleSet_subset_partner i a⟩).symm) hconn
      (congrArg (fun P : (⋃ i, closedFace (tetraSet V i) : Set (Fin N → ℝ)) => P.1) h)
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨x, hx⟩ := exists_toRealisation_eq hV hi
    exact ⟨Quot.mk _ ⟨i, x⟩, Subtype.ext hx⟩
  have := g.compactSpace_space
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hφc,
    fun _ => rfl⟩

include hV hg in
/-- The space of the gluing is the union of the closed simplices, if the tetrahedra at each simplex
are joined through triangles at it. -/
theorem nonempty_homeomorph (htwo : ∀ i a, ∃! j, j ≠ i ∧ triangleSet V i a ⊆ tetraSet V j)
    (hconn : ∀ i j (s : Finset (Fin N)), s.Nonempty → s ⊆ tetraSet V i → s ⊆ tetraSet V j →
      Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
        (tetraSet V k ∩ tetraSet V l).card = 3) i j) :
    Nonempty (g.space ≃ₜ (⋃ i, closedFace (tetraSet V i) : Set (Fin N → ℝ))) :=
  ⟨(hg.exists_homeomorph hV htwo hconn).choose⟩

end IsPairingOf

end NormalSurfaces
