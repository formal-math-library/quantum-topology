/-
A triangulated cobordism with a cone over its boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.TrianglesAtEdge
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.TuraevViro.CellMoves.OrientedComplex
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismDarts

/-!
# A triangulated cobordism with a cone over its boundary

## Main results

* `TuraevViro.DiscClosure.isCircle_link`: in a triangulated closed surface the link of a vertex is a
  circle.
* `TuraevViro.RelativeComplex.isManifoldPair`: a triangulated cobordism between closed surfaces
  looks like a manifold with boundary, so that it becomes a singular manifold by a cone.
* `TuraevViro.RelativeComplex.exists_isSingularManifold`: this singular manifold has an orientation
  for which the cobordism has the darts of the complex.
-/

open PreAbstractSimplicialComplex Geometry.SimplicialComplex ShortProofs.TuraevViroExtended

namespace TuraevViro

variable {n n' m : ℕ} {ι : Type} [IsEmpty ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- **The link of a vertex in a triangulated closed surface is a circle.** -/
theorem DiscClosure.isCircle_link (S : DiscClosure K P v) (x : Fin n) : (K.link {x}).IsCircle := by
  have hmem : ∀ {w}, ({w} : Finset (Fin n)) ∈ (K.link {x}).faces ↔ x ≠ w ∧ {x, w} ∈ K.faces :=
    fun {w} => mem_vertices_link.trans (by rw [Finset.mem_singleton, Finset.pair_comm, ne_comm])
  -- successive darts at the vertex are joined across a triangle
  have hrot : ∀ d : K.Dart, d.1.1 = x → (S.rot d).1.1 = x ∧ ∃ t : K.OrdTriangle,
      S.face d = .inl t ∧ triangleVertices t = {x, d.1.2, (S.rot d).1.2} := fun d hd => by
    refine ⟨((S.vert_eq_iff d _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hd, ?_⟩
    rcases h : S.face d with t | j
    exacts [⟨t, rfl, hd ▸ triangleVertices_eq_rot S h⟩, isEmptyElim j]
  have htri : ∀ {t : K.OrdTriangle} {a b}, triangleVertices t = {x, a, b} →
      b ≠ a ∧ {a, b} ∈ (K.link {x}).faces ∧ (triangleVertices t).erase x = {a, b} := by
    intro t a b ht
    obtain ⟨hf, h3⟩ := triangleVertices_mem t
    rw [ht] at hf h3 ⊢
    have hx : x ∉ ({a, b} : Finset (Fin n)) := fun hx => by
      rw [Finset.insert_eq_of_mem hx] at h3
      have := Finset.card_le_two (a := a) (b := b)
      omega
    refine ⟨fun h => ?_, ⟨Finset.insert_nonempty _ _, Finset.disjoint_singleton_right.2 hx,
      by rwa [Finset.union_comm]⟩, Finset.erase_insert hx⟩
    rw [Finset.card_insert_of_notMem hx, h, Finset.pair_eq_singleton] at h3
    exact absurd h3 (by simp)
  refine isCircle_of_two_neighbours (Set.toFinite _) ?_ (fun t ht => ?_) (fun w hw => ?_)
    fun a b ha hb => ?_
  · obtain ⟨d, rfl⟩ := S.vert_surjective x
    exact ⟨{d.1.2}, hmem.2 d.2⟩
  · have := S.card_le_three _ ht.2.2
    rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at this
    omega
  · let d : K.Dart := ⟨(x, w), hmem.1 hw⟩
    have hd' : (S.rot⁻¹ d).1.1 = x := (S.vert_eq_iff _ d).2 ⟨1, by simp⟩
    obtain ⟨-, t, ht, htv⟩ := hrot d rfl
    obtain ⟨-, t', ht', htv'⟩ := hrot _ hd'
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at htv'
    have hsw : S.face d.swap = .inl t' := ((S.face_eq_iff _ _).2 ⟨1, rfl⟩).trans ht'
    have hne : t ≠ t' := fun h => face_ne_face_swap S ht (h ▸ hsw)
    obtain ⟨h₁, h₂, h₃⟩ := htri htv
    obtain ⟨h₁', h₂', h₃'⟩ := htri htv'
    refine ⟨(S.rot d).1.2, (S.rot⁻¹ d).1.2, fun h => hne (triangleVertices_injective ?_),
      fun w' => ⟨fun ⟨hw', hf⟩ => ?_, ?_⟩⟩
    · rw [htv, htv', h, Finset.pair_comm]
    · obtain ⟨t₀, h, h'⟩ := eq_erase_of_mem_linkEdges S (d := d) rfl (mem_linkEdges.2
        ⟨Finset.card_pair hw'.symm, Finset.disjoint_singleton_right.1 hf.2.1,
          by rw [Finset.insert_eq, Finset.union_comm]; exact hf.2.2⟩)
        (Finset.mem_insert_self w {w'})
      have hm : w' ∈ (triangleVertices t₀).erase x := h' ▸ by simp
      obtain h | h := h
      · rw [← Sum.inl_injective (ht.symm.trans h), h₃] at hm
        exact .inl (Finset.mem_singleton.1 ((Finset.mem_insert.1 hm).resolve_left hw'))
      · rw [← Sum.inl_injective (hsw.symm.trans h), h₃'] at hm
        exact .inr ((Finset.mem_insert.1 hm).resolve_right (Finset.mem_singleton.not.2 hw'))
    · rintro (rfl | rfl)
      exacts [⟨h₁, h₂⟩, ⟨h₁'.symm, by rwa [Finset.pair_comm]⟩]
  · obtain ⟨k, -, hk⟩ :=
      ((S.vert_eq_iff ⟨(x, a), hmem.1 ha⟩ ⟨(x, b), hmem.1 hb⟩).1 rfl).exists_pow_eq'
    have key : ∀ k : ℕ, ((S.rot ^ k) ⟨(x, a), hmem.1 ha⟩).1.1 = x ∧ Relation.ReflTransGen
        (fun x' y => ({x', y} : Finset (Fin n)) ∈ (K.link {x}).faces) a
          ((S.rot ^ k) ⟨(x, a), hmem.1 ha⟩).1.2 := fun k => by
      induction k with
      | zero => exact ⟨rfl, .refl⟩
      | succ k ih =>
        obtain ⟨h, t, -, ht⟩ := hrot _ ih.1
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨h, ih.2.tail (htri ht).2.1⟩
    have h := (key k).2
    rwa [hk] at h

namespace RelativeComplex

variable {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)

/-- The links of the vertices on the boundary are circles. -/
theorem isCircle_link_ends {x : Fin m} (hx : {x} ∈ (K.map W.source ⊔ K'.map W.target).faces) :
    ((K.map W.source ⊔ K'.map W.target).link {x}).IsCircle := by
  have hne : ∀ a b, {a} ∈ K.faces → {b} ∈ K'.faces → W.source a ≠ W.target b := fun a b ha hb h =>
    (W.common_faces _ ha _ hb (by simp [h])).elim fun j _ => isEmptyElim j
  have hone : ∀ {p : ℕ} {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m},
      ({x} : Finset (Fin m)) ∈ (A.map f).faces → ∃ a, {a} ∈ A.faces ∧ f a = x := by
    rintro p A f ⟨s, hs, hsx : s.image f = {x}⟩
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 (hsx ▸ Finset.mem_singleton_self x)
    exact ⟨a, mem_faces_of_subset hs (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a), hax⟩
  obtain hx | hx := hx
  · obtain ⟨a, ha, rfl⟩ := hone hx
    rw [link_sup_of_not_mem (Finset.singleton_nonempty _) fun h => (hone h).elim fun b hb =>
      hne a b ha hb.1 hb.2.symm, ← Finset.image_singleton, link_map _ W.source_strictMono.injective]
    exact (S.isCircle_link a).map W.source_strictMono.injective
  · obtain ⟨b, hb, rfl⟩ := hone hx
    rw [sup_comm, link_sup_of_not_mem (Finset.singleton_nonempty _) fun h => (hone h).elim
      fun a ha => hne a b ha.1 hb ha.2, ← Finset.image_singleton,
      link_map _ W.target_strictMono.injective]
    exact (S'.isCircle_link b).map W.target_strictMono.injective

omit [IsEmpty ι] in
/-- A triangle is on the boundary exactly when it is in one tetrahedron. -/
theorem mem_ends_iff {t : Finset (Fin m)} (ht : t ∈ L.faces) (h3 : t.card = 3) :
    t ∈ (K.map W.source ⊔ K'.map W.target).faces ↔ ∃! σ : L.OrdTetrahedron, t ⊆ σ.verts :=
  (W.boundary_faces t).symm.trans ((image_mem_boundary_iff single_one_injective.injOn
    (faces_onFinsupp L) ht).trans ⟨fun ⟨w, _, htw, hw, hσ⟩ => by
      rwa [Finset.eq_of_subset_of_card_le htw (hw.trans h3.symm).le],
      fun hσ => ⟨t, ht, subset_rfl, h3, hσ⟩⟩)

/-- **A triangulated cobordism between closed surfaces** looks like a manifold with boundary. -/
theorem isManifoldPair : IsManifoldPair L (K.map W.source ⊔ K'.map W.target) := by
  have hL : ∀ {s}, s ∈ L.faces → L.HasConnectedLink s :=
    hasConnectedLink W.isOrientation.2.2.2.1 W.isManifold
  have hapex : ∀ {t : Finset (Fin m)} {σ : L.OrdTetrahedron}, t.card = 3 → t ⊆ σ.verts →
      ∃ a ∉ t, σ.verts = insert a t := fun {t σ} h3 hσ => by
    obtain ⟨a, ha, h⟩ := Finset.exists_eq_insert_iff.2 ⟨hσ, by rw [h3, σ.card_verts]⟩
    exact ⟨a, ha, h.symm⟩
  have htet : ∀ {t : Finset (Fin m)} {a}, t.card = 3 → a ∉ t → insert a t ∈ L.faces →
      ∃ σ : L.OrdTetrahedron, σ.verts = insert a t := fun h3 ha hf =>
    OrdTetrahedron.exists_verts_eq hf (by rw [Finset.card_insert_of_notMem ha, h3])
  have hle : K.map W.source ⊔ K'.map W.target ≤ L := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [W.image_source_mem s hs, W.image_target_mem s hs]
  refine ⟨W.isOrientation.2.2.2.1, W.isOrientation.2.2.2.2, hle, fun s hs => ?_, fun t ht h3 => ?_,
    fun t ht h3 ht' => ?_, ?_, fun _ => W.isCircle_link_ends, fun e he h2 a b ha hb => ?_⟩
  · obtain ⟨σ, hσ⟩ := (hL hs).1
    exact ⟨σ.verts, σ.verts_mem, hσ, σ.card_verts⟩
  · obtain ⟨σ, hσ, huniq⟩ := (W.mem_ends_iff (hle ht) h3).1 ht
    obtain ⟨a, ha, hσa⟩ := hapex h3 hσ
    refine ⟨a, fun x => ⟨fun ⟨hx, hf⟩ => ?_, fun h => h ▸ ⟨ha, hσa ▸ σ.verts_mem⟩⟩⟩
    obtain ⟨τ, hτ⟩ := htet h3 hx hf
    obtain rfl := huniq τ ((Finset.subset_insert x t).trans_eq hτ.symm)
    exact (Finset.insert_inj hx).1 (hτ.symm.trans hσa)
  · obtain ⟨σ, hσ⟩ := (hL ht).1
    obtain ⟨τ, hτ, hne⟩ : ∃ τ : L.OrdTetrahedron, t ⊆ τ.verts ∧ τ ≠ σ := by
      by_contra! h
      exact ht' ((W.mem_ends_iff ht h3).2 ⟨σ, hσ, h⟩)
    obtain ⟨a, ha, hσa⟩ := hapex h3 hσ
    obtain ⟨b, hb, hτb⟩ := hapex h3 hτ
    have hab : a ≠ b := fun h => hne (OrdTetrahedron.verts_injective (by rw [hσa, hτb, h]))
    refine ⟨a, b, hab, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · -- the two sides of a triangle are ordered in opposite ways
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h3
      have hv : ∀ {x}, x ∉ ({p, q, r} : Finset (Fin m)) → insert x {p, q, r} ∈ L.faces →
          Function.Injective ![x, p, q, r] ∧ Finset.univ.image ![x, p, q, r] ∈ L.faces :=
        fun {x} hx hf => by
          have h : Finset.univ.image ![x, p, q, r] = insert x {p, q, r} := by simp [Fin.univ_succ]
          have h' := Finset.injOn_of_card_image_eq (f := ![x, p, q, r]) (s := Finset.univ)
            (by rw [h, Finset.card_insert_of_notMem hx, h3]; rfl)
          rw [Finset.coe_univ, Set.injOn_univ] at h'
          exact ⟨h', h ▸ hf⟩
      have key : ∀ {x y}, x ∉ ({p, q, r} : Finset (Fin m)) ∧ insert x {p, q, r} ∈ L.faces →
          y ∉ ({p, q, r} : Finset (Fin m)) ∧ insert y {p, q, r} ∈ L.faces → x ≠ y →
            (![x, p, q, r] ∈ Q ↔ ![y, p, q, r] ∉ Q) := fun hx hy hxy =>
        W.isOrientation.2.2.1 _ _ (hv hx.1 hx.2).1 (hv hx.1 hx.2).2 (hv hy.1 hy.2).1
          (hv hy.1 hy.2).2 hxy fun i hi => by fin_cases i <;> first | exact absurd rfl hi | rfl
      have h₁ := key ⟨ha, hσa ▸ σ.verts_mem⟩ ⟨hb, hτb ▸ τ.verts_mem⟩ hab
      by_contra! h
      exact iff_not_self (h₁.trans ((key hx ⟨hb, hτb ▸ τ.verts_mem⟩ h.2).symm.trans
        (key hx ⟨ha, hσa ▸ σ.verts_mem⟩ h.1)))
    · rintro (rfl | rfl)
      exacts [⟨ha, hσa ▸ σ.verts_mem⟩, ⟨hb, hτb ▸ τ.verts_mem⟩]
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [Finset.card_image_le.trans (S.card_le_three s hs),
      Finset.card_image_le.trans (S'.card_le_three s hs)]
  · obtain ⟨σ, hσ⟩ := (hL ha.2.2).1
    obtain ⟨τ, hτ⟩ := (hL hb.2.2).1
    have hσe := Finset.subset_union_right.trans hσ
    refine reflTransGen_link_of_reflTransGen h2.le (((hL he).2 σ τ hσe
      (Finset.subset_union_right.trans hτ)).lift OrdTetrahedron.verts fun σ τ h => ⟨σ.verts_mem,
        τ.verts_mem, σ.card_verts, τ.card_verts, h.1.trans Finset.inter_subset_left,
        h.1.trans Finset.inter_subset_right, h.2⟩) σ.verts_mem hσe ?_ ?_
    exacts [Finset.mem_sdiff.2 ⟨hσ (by simp), Finset.disjoint_singleton_left.1 ha.2.1⟩,
      Finset.mem_sdiff.2 ⟨hτ (by simp), Finset.disjoint_singleton_left.1 hb.2.1⟩]

/-- **A triangulated cobordism closed by a cone** over its boundary is an oriented singular
manifold with the darts of the cobordism. -/
theorem exists_isSingularManifold {U : Type} [DecidableEq U] {e : Fin m → U}
    (he : Function.Injective e) {p : U} (hp : ∀ i, e i ≠ p) :
    ∃ (hK : ((L.map e).coneCompletion ((K.map W.source ⊔ K'.map W.target).map e) p
        ).IsSingularManifold) (O : Set (Fin 4 → U)) (hO : ((L.map e).coneCompletion
          ((K.map W.source ⊔ K'.map W.target).map e) p).IsOrientation O)
      (κ : (Σ p, W.toCobordism.manifold.Dart p) →
        OrderedTriangle (fun a b c d => ![a, b, c, d] ∈ O) p)
      (out : K.Dart ⊕ K'.Dart → OrderedTriangle (fun a b c d => ![a, b, c, d] ∈ O) p),
      W.toCobordism.HasDarts ((hO.isPositiveOrder hK).darts p) κ out ∧
        ∀ d, (out d).1.1 = e (W.dartEnds d).2 ∧ (out d).1.2.1 = e (W.dartEnds d).1 := by
  have h := W.isManifoldPair.map he
  have hL : ∀ {f}, f ∈ (L.map e).faces → ∀ x ∈ f, x ∈ Set.range e := by
    rintro _ ⟨s, -, rfl⟩ x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, rfl⟩
  have hg : ({p} : Finset U) ∉ (L.map e).faces := fun h =>
    (hL h p (Finset.mem_singleton_self p)).elim hp
  have hO := h.isOrientation_coneOrientation hg (W.isOrientation.opposite.map he)
  refine ⟨h.isSingularManifold_coneCompletion hg, _, hO, W.exists_hasDarts _ he hp
    (fun {a b c d} hv hap => ?_) fun x => ?_⟩
  · have ha := Finset.mem_image_of_mem ![a, b, c, d] (Finset.mem_univ 0)
    obtain hf | ⟨-, hf | ⟨hf, -⟩⟩ := (hO.1 _ hv).2
    exacts [hL hf _ ha, hL (h.le hf) _ (Finset.mem_erase.2 ⟨hap, ha⟩),
      absurd (Finset.mem_singleton.1 (hf ▸ ha)) hap]
  · have hx : ![e (x 1), e (x 2), e (x 3), e (x 0)] = e ∘ x ∘ finRotate 4 := by
      funext i
      fin_cases i <;> rfl
    have hn : p ∉ Finset.univ.image (e ∘ x ∘ finRotate 4) := fun hm =>
      (Finset.mem_image.1 hm).elim fun i hi => hp _ hi.2
    rw [hx, IsManifoldPair.mem_coneOrientation_of_notMem hn]
    have key : ∀ y : Fin 4 → Fin m, Function.Injective y → Finset.univ.image y ∈ L.faces →
        (y ∘ finRotate 4 ∈ Q ↔ y ∉ Q) := fun y hy hf => by
      rw [W.isOrientation.comp_perm_mem_iff hy hf, show (finRotate 4).sign = -1 by decide]
      simp
    constructor
    · intro hxQ
      obtain ⟨hi, hf⟩ := W.isOrientation.1 x hxQ
      exact ⟨_, ⟨hi.comp (finRotate 4).injective, by rwa [image_comp_perm],
        fun hr => (key x hi hf).1 hr hxQ⟩, rfl⟩
    · rintro ⟨y, ⟨hi, hf, hyQ⟩, hy⟩
      obtain rfl : y = x ∘ finRotate 4 := funext fun i => he (congrFun hy i)
      rw [image_comp_perm] at hf
      exact not_not.1 fun hn => hyQ ((key x (hi.of_comp_right (finRotate 4).surjective) hf).2 hn)

end RelativeComplex

end TuraevViro
