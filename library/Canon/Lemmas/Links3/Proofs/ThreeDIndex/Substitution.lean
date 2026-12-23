import Canon.Published3.Triangulation.EdgeTetrahedra
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Adjacent
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.TwoThree

/-!
# Substitutions of nodes and 2–3 moves

The proof of the invariance of the 3D index describes a triangulation by the system of its lifted
tetrahedra, the nodes, and a 2–3 move by a substitution of nodes.  Here the three new nodes are the
tetrahedra around the new edge, and a valid substitution is a 2–3 move of every triangulation with
the given system.  Conversely every 2–3 move between triangulations with such systems is a valid
substitution.

## Main results

* `Published3.Links.Substitution.three_eq_image_edgeTetrahedron`: the new tetrahedra.
* `Published3.Links.Substitution.exists_twoThreeMove`: the move of a substitution.
* `Published3.Links.Substitution.exists_isValid`: the substitution of a move.
-/

open Function SpineCalculus SpineCalculus.CellFlips SpineCalculus.Filling
  SpineCalculus.MoveTransport TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.Links.Substitution

variable {ι : Type*} [DecidableEq ι]

/-- **The new tetrahedra** of a substitution are the three around the edge of its apexes. -/
theorem three_eq_image_edgeTetrahedron (σ : Substitution ι) {c : Fin 3 → ι} (hc : Injective c)
    (hbase : σ.base = Finset.univ.image c) (hpole : ∀ j, σ.pole j ∉ σ.base) :
    σ.three = Finset.univ.image (edgeTetrahedron (σ.pole 0) (σ.pole 1) c) := by
  rw [Substitution.three, hbase, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  have h (j : Fin 2) : σ.pole j ≠ c i := fun e => hpole j (by simp [hbase, e])
  rw [comp_apply, Finset.erase_insert_of_ne (h 0), Finset.erase_insert_of_ne (h 1),
    ← Finset.image_erase hc]
  ext x
  simp [edgeTetrahedron]

variable {G M : Type*} [Group G] [MulAction G ι] [TopologicalSpace M] {T : GluedTetrahedra M}
  {σ : Substitution ι} {ok ok' : Node ι → Prop} {vs vs' : Node ι → Finset ι}
  {R R' : Node ι → Node ι → Finset ι → Prop} {D : Development T G ι} {node : T.Tet → Node ι}

/-- **A valid substitution is a 2–3 move**: on a triangulation with the first system of nodes, in
which the two old nodes are different tetrahedra with a common triangle, there is a 2–3 move to a
triangulation with the second system.  It takes away the old nodes, puts the new ones in their
place, and keeps the other tetrahedra as the substitution does. -/
theorem exists_twoThreeMove (hσ : σ.IsValid G ok vs R ok' vs' R') (hR : IsNodeSystem G ok vs R)
    (hD : IsNodeModel D node ok vs R) (hT : T.IsOrientedIdeal) (hold : ∀ j, ok (σ.old j))
    (hvs : ∀ j, vs (σ.old j) = insert (σ.pole j) σ.base) (hc : σ.base.card = 3)
    (hp : σ.pole 0 ≠ σ.pole 1) (hpc : ∀ j, σ.pole j ∉ σ.base)
    (hmate : R (σ.old 0) (σ.old 1) σ.base) (hne : ∀ g : G, moveNode g (σ.old 0) ≠ σ.old 1) :
    ∃ (T' : GluedTetrahedra M) (m : TwoThreeMove T T') (D' : Development T' G ι)
      (node' : T'.Tet → Node ι), T'.IsOrientedIdeal ∧ IsNodeModel D' node' ok' vs' R' ∧
        (∀ j, ∃ g : G, moveNode g (node (m.oldTet j)) = σ.old j) ∧
        (∀ s ∈ σ.three, ∃! k, node' (m.newTet k) = σ.new s) ∧
        ∀ t, ∃ g : G, node' (m.keep t).1 = σ.keep (moveNode g (node t.1)) := by
  obtain ⟨k, B, hM, hB, hnode, hinj, hpole, hbase⟩ :=
    hD.exists_gauged_bipyramid hR hT hold hvs hc hp hpc hmate hne
  obtain ⟨hthree, hinj3⟩ := Substitution.three_eq hinj hpole hbase
  refine ⟨B.subdivide hT.1, B.twoThreeMove hT.1, B.development hB hT.1,
    σ.subNode B (D.gauge k) fun t => moveNode (k t) (node t), B.isOrientedIdeal_subdivide hT,
    hσ.isNodeModel_development hinj hpole hbase hM hnode hR hB hT.1, fun j => ⟨_, hnode j⟩,
    fun s hs => ?_, fun t => ⟨k t.1, rfl⟩⟩
  have hmem (i : Fin 3) : (Finset.univ.image fun a => B.point (D.gauge k) (Bipyramid.newName i a)) ∈
      σ.three := hthree ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
  refine ⟨i, rfl, fun i' (e : σ.new _ = σ.new _) => hinj3 ?_⟩
  exact (hσ.new_injective 1 1 _ (hmem i') _ (hmem i) (congrArg _ e)).2

/-! ### 2–3 moves are substitutions -/

section Converse

variable {M' : Type*} [TopologicalSpace M'] {T' : GluedTetrahedra M'} {m : TwoThreeMove T T'}
  {D' : Development T' G ι} {node' : T'.Tet → Node ι}

omit [DecidableEq ι] in
/-- The five lifted vertices of the bipyramid of a 2–3 move. -/
theorem exists_points (h : AgreesTwoThree m D D') : ∃ p : Fin 5 → ι,
    (∀ j a, D.vertex (m.oldTet j) a = p (m.oldLabel j a)) ∧
      ∀ k a, D'.vertex (m.newTet k) a = p (m.newLabel k a) := by
  let p : Fin 5 → ι := fun v => if v = 4 then D.vertex (m.oldTet 1) (m.oldVertex 1 4) else
    D.vertex (m.oldTet 0) (m.oldVertex 0 v)
  have h0 : ∀ a, D.vertex (m.oldTet 0) a = p (m.oldLabel 0 a) := fun a => by
    rw [show p _ = _ from if_neg (m.oldLabel_ne 0 a), m.oldVertex_oldLabel]
  have h1 : ∀ a, D.vertex (m.oldTet 1) a = p (m.oldLabel 1 a) := fun a => by
    by_cases h4 : m.oldLabel 1 a = 4
    · rw [show p _ = _ from if_pos h4, ← h4, m.oldVertex_oldLabel]
    · have hl : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
      have hv : m.oldLabel 0 (m.oldVertex 0 (m.oldLabel 1 a)) = m.oldLabel 1 a :=
        m.oldLabel_oldVertex h4
      have hne : m.oldVertex 0 (m.oldLabel 1 a) ≠ m.oldVertex 0 0 := fun e => by
        rw [e, hl] at hv
        exact m.oldLabel_ne 1 a hv.symm
      obtain ⟨hn, hg⟩ := m.neighbourSide_inner hl
      have e := D.vertex_neighbour (m.oldTet 0) _ _ hne
      rw [h.deck_old _ hl, one_smul, hn] at e
      rw [show p _ = _ from if_neg h4, ← e]
      exact congrArg _ (m.oldLabel_injective 1 (hv.symm.trans (hg _ hne).symm))
  have hold : ∀ j a, D.vertex (m.oldTet j) a = p (m.oldLabel j a) :=
    fun j => Fin.cases h0 (fun j => by obtain rfl := Subsingleton.elim j 0; exact h1) j
  refine ⟨p, hold, fun k a => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a ≠ missedOld j :=
    (by decide : ∀ v : Fin 5, ∃ j, v ≠ missedOld j) _
  have hx := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
  have hv := m.oldLabel_oldVertex hj
  have hne : m.oldVertex j (m.newLabel k a) ≠ m.oldVertex j (missedNew k) := fun e => by
    rw [e, hx] at hv
    exact m.newLabel_ne k a hv.symm
  have e := h.vertex _ _ _ (m.sideCorr_outer hx) _ hne
  have ha : m.outerMap j k (m.oldVertex j (m.newLabel k a)) = a :=
    m.newLabel_injective k ((m.newLabel_outerMap_of_ne hx hne).trans hv)
  rw [ha] at e
  rw [show D'.vertex (m.newTet k) a = _ from e, hold, hv]

/-- The translates of the nodes of a model are different. -/
theorem injective_moveNode (hR : IsNodeSystem G ok vs R) (hD : IsNodeModel D node ok vs R) :
    Injective fun z : G × T.Tet => moveNode z.1 (node z.2) := fun z _ h =>
  (hD.existsUnique _ (hR.ok_move z.1 _ (hD.ok_node z.2)).1).unique rfl h.symm

/-- A triangle of a translate of a node is a translate of a side of the tetrahedron. -/
theorem exists_eq_side (hR : IsNodeSystem G ok vs R) (hD : IsNodeModel D node ok vs R) (g : G)
    (t : T.Tet) {s : Finset ι} (hs : s ⊆ vs (moveNode g (node t))) (h3 : s.card = 3) :
    ∃ b, s = ((Finset.univ.erase b).image (D.vertex t)).image (g • ·) := by
  have hF : Injective fun a => g • D.vertex t a := (MulAction.injective g).comp (hD.injective t)
  rw [(hR.ok_move g _ (hD.ok_node t)).2, hD.verts, Finset.image_image] at hs
  obtain ⟨b, hb⟩ : ∃ b, g • D.vertex t b ∉ s := by
    by_contra! hall
    have := Finset.card_le_card (Finset.image_subset_iff.2 fun b (_ : b ∈ Finset.univ) => hall b)
    rw [Finset.card_image_of_injective _ hF, h3] at this
    simp at this
  refine ⟨b, Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hs hx)
    rw [Finset.image_image]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨fun e => hb (e ▸ hx), Finset.mem_univ a⟩)
  · rw [Finset.image_image, h3]
    exact (Finset.card_image_le).trans (by simp)

/-- The vertices of the new tetrahedra. -/
theorem image_vertex_newTet {p : Fin 5 → ι} (hp : Injective p)
    (hnew : ∀ k a, D'.vertex (m.newTet k) a = p (m.newLabel k a)) (k : Fin 3) :
    Finset.univ.image (D'.vertex (m.newTet k)) = (Finset.univ.image p).erase (p (missedNew k)) := by
  rw [← Finset.image_erase hp, show D'.vertex (m.newTet k) = p ∘ m.newLabel k from
    funext (hnew k), ← Finset.image_image]
  congr 1
  ext v
  refine ⟨fun hv => ?_, fun hv => Finset.mem_image.2 ⟨_, Finset.mem_univ _,
    m.newLabel_newVertex (Finset.ne_of_mem_erase hv)⟩⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.mem_erase.2 ⟨m.newLabel_ne k a, Finset.mem_univ _⟩

/-- Mates in a layout are tetrahedra with a common triangle. -/
theorem mate_spec {S : Hyperbolic.SiteCells.Sites ι} {L : Layout ι} (hL : IsLayout S L)
    (u v : Node ι) (t : Finset ι) (h : L.Mate S u v t) :
    L.IsTet S u ∧ t ⊆ L.verts u ∧ t.card = 3 := by
  rcases h with h | h
  · exact ⟨(hL.glued_spec h).1.1, (hL.glued_spec h).2.1, (hL.glued_spec h).2.2.2⟩
  · exact ⟨(hL.glued_spec h).1.2.1, (hL.glued_spec h).2.2.1, (hL.glued_spec h).2.2.2⟩

/-- **A 2–3 move is a valid substitution**: when a triangulation and the one after a 2–3 move are
modelled on systems of nodes by developments that agree, the nodes of the five tetrahedra and the
kept nodes form a valid substitution between the two systems.  Mates of the first system have a
common triangle, as in every layout. -/
theorem exists_isValid (h : AgreesTwoThree m D D') (hR : IsNodeSystem G ok vs R)
    (hD : IsNodeModel D node ok vs R) (hR' : IsNodeSystem G ok' vs' R')
    (hD' : IsNodeModel D' node' ok' vs' R')
    (hmin : ∀ u v t, R u v t → ok u ∧ t ⊆ vs u ∧ t.card = 3) :
    ∃ σ : Substitution ι, σ.IsValid G ok vs R ok' vs' R' ∧
      (∀ j, σ.old j = node (m.oldTet j)) ∧ (∀ j, vs (σ.old j) = insert (σ.pole j) σ.base) ∧
      σ.base.card = 3 ∧ σ.pole 0 ≠ σ.pole 1 ∧ (∀ j, σ.pole j ∉ σ.base) ∧
      R (σ.old 0) (σ.old 1) σ.base ∧ (∀ g : G, moveNode g (σ.old 0) ≠ σ.old 1) ∧
      (∀ k, ∃ s ∈ σ.three, σ.new s = node' (m.newTet k)) ∧
      ∀ t, σ.keep (node t.1) = node' (m.keep t).1 := by
  classical
  obtain ⟨p, hold, hnew⟩ := exists_points h
  have hp : Injective p := fun v w e => by
    obtain ⟨k, hv, hw⟩ := (by decide : ∀ v w : Fin 5, ∃ k, v ≠ missedNew k ∧ w ≠ missedNew k) v w
    rw [← m.newLabel_newVertex hv, ← m.newLabel_newVertex hw, ← hnew, ← hnew] at e
    rw [← m.newLabel_newVertex hv, ← m.newLabel_newVertex hw, hD'.injective _ e]
  let V : Fin 3 → Finset ι := fun k => Finset.univ.image (D'.vertex (m.newTet k))
  have hV : ∀ k, V k = (Finset.univ.image p).erase (p (missedNew k)) := image_vertex_newTet hp hnew
  have hVi : Injective V := fun k l e => by
    by_contra hkl
    have h1 : p (missedNew k) ∈ V l := hV l ▸ Finset.mem_erase.2
      ⟨hp.ne (missedNew_injective.ne hkl), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [← e, hV] at h1
    exact Finset.notMem_erase _ _ h1
  have hF := injective_moveNode hR hD
  have hF' := injective_moveNode hR' hD'
  let K : G × {t : T.Tet // t ∉ Set.range m.oldTet} → Node ι := fun z => moveNode z.1 (node z.2.1)
  have hK : Injective K := fun z z' e => by
    have e' := @hF (z.1, z.2.1) (z'.1, z'.2.1) e
    exact Prod.ext (Prod.ext_iff.1 e').1 (Subtype.ext (Prod.ext_iff.1 e').2)
  let σ : Substitution ι :=
    { old := fun j => node (m.oldTet j)
      pole := ![p 0, p 4]
      base := Finset.univ.image fun k => p (missedNew k)
      keep := extend K (fun z => moveNode z.1 (node' (m.keep z.2).1)) id
      new := extend V (fun k => node' (m.newTet k)) fun _ => node (m.oldTet 0) }
  have hthree : σ.three = Finset.univ.image V := by
    have hall : insert (σ.pole 0) (insert (σ.pole 1) σ.base) = Finset.univ.image p := by
      ext x
      simp [σ, Fin.exists_fin_succ, missedNew, eq_comm]
      tauto
    rw [Substitution.three, hall, Finset.image_image]
    exact Finset.image_congr fun k _ => (hV k).symm
  have hmemV : ∀ k, V k ∈ σ.three := fun k => hthree ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hkeep : ∀ (g : G) (t : {t : T.Tet // t ∉ Set.range m.oldTet}),
      σ.keep (moveNode g (node t.1)) = moveNode g (node' (m.keep t).1) := fun g t =>
    hK.extend_apply (fun z => moveNode z.1 (node' (m.keep z.2).1)) id (g, t)
  have hkeepold : ∀ (g : G) j, σ.keep (moveNode g (node (m.oldTet j))) =
      moveNode g (node (m.oldTet j)) := fun g j =>
    extend_apply' (f := K) (fun z => moveNode z.1 (node' (m.keep z.2).1)) id _ fun ⟨z, hz⟩ =>
      z.2.2 ⟨j, (Prod.ext_iff.1 (@hF (z.1, z.2.1) (g, m.oldTet j) hz)).2.symm⟩
  have hσnew : ∀ k, σ.new (V k) = node' (m.newTet k) := fun k =>
    hVi.extend_apply (fun k => node' (m.newTet k)) (fun _ => node (m.oldTet 0)) k
  have hkept : ∀ (g : G) t, σ.Kept G (moveNode g (node t)) ↔ t ∉ Set.range m.oldTet :=
    fun g t => ⟨fun hk ⟨j, hj⟩ => hk g j (hj ▸ rfl), fun ht g' j e =>
      ht ⟨j, (Prod.ext_iff.1 (@hF (g', m.oldTet j) (g, t) e)).2⟩⟩
  have hverts : ∀ t : {t : T.Tet // t ∉ Set.range m.oldTet},
      D'.vertex (m.keep t).1 = D.vertex t.1 := fun t => funext fun a => by
    obtain ⟨b, hb⟩ := exists_ne a
    exact h.vertex _ _ _ (m.sideCorr_keep t.2 b) a hb.symm
  have hrep : ∀ (g : G) t b w, σ.Replaces G (moveNode g (node t))
      (((Finset.univ.erase b).image (D.vertex t)).image (g • ·)) w →
        ∃ x' φ, m.SideCorr (t, b) x' φ ∧ w = moveNode g (node' x'.1) := by
    rintro g t b w (⟨hk, rfl⟩ | ⟨g', j, s, hs, e, rfl, hsub⟩)
    · exact ⟨_, _, m.sideCorr_keep ((hkept g t).1 hk) b, hkeep g ⟨t, (hkept g t).1 hk⟩⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
      obtain ⟨rfl, rfl⟩ : g = g' ∧ t = m.oldTet j := Prod.ext_iff.1 (@hF (g, t) (g', _) e)
      have hb : m.oldLabel j b = missedNew k := by
        by_contra hne
        have hv := m.oldLabel_oldVertex (missedOld_ne_missedNew j k).symm
        have h1 := (Finset.image_subset_image_iff (MulAction.injective g)).1 hsub
          (Finset.mem_image_of_mem _ (Finset.mem_erase.2
            ⟨fun e : m.oldVertex j (missedNew k) = b => hne (e ▸ hv), Finset.mem_univ _⟩))
        rw [hold, hv, hV] at h1
        exact Finset.notMem_erase _ _ h1
      exact ⟨_, _, m.sideCorr_outer hb, by rw [hσnew]⟩
  have hpole : ∀ j, σ.pole j ∉ σ.base := fun j => by
    fin_cases j <;> simp [σ, hp.eq_iff, Fin.exists_fin_succ, missedNew]
  have hvs : ∀ j, Finset.univ.image (D.vertex (m.oldTet j)) = insert (σ.pole j) σ.base := by
    intro j
    have e : Finset.univ.image (m.oldLabel j) = Finset.univ.erase (missedOld j) := by
      ext v
      refine ⟨fun hv => ?_, fun hv => Finset.mem_image.2 ⟨_, Finset.mem_univ _,
        m.oldLabel_oldVertex (Finset.ne_of_mem_erase hv)⟩⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_erase.2 ⟨m.oldLabel_ne j a, Finset.mem_univ _⟩
    have e' : ∀ j, Finset.univ.erase (missedOld j) =
        insert (![0, 4] j) (Finset.univ.image missedNew) := by decide
    rw [show D.vertex (m.oldTet j) = p ∘ m.oldLabel j from funext (hold j), ← Finset.image_image, e,
      e', Finset.image_insert, Finset.image_image]
    fin_cases j <;> rfl
  refine ⟨σ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j => rfl, fun j => ?_, ?_, ?_, fun j => ?_,
    ?_, fun g hg => ?_, fun k => ⟨V k, hmemV k, hσnew k⟩, fun t => ?_⟩
  · intro u hu hk
    obtain ⟨⟨g, t⟩, rfl, -⟩ := hD.existsUnique u hu
    have ht := (hkept g t).1 hk
    obtain ⟨h1, h2⟩ := hR'.ok_move g _ (hD'.ok_node (m.keep ⟨t, ht⟩).1)
    rw [hkeep g ⟨t, ht⟩]
    refine ⟨h1, ?_⟩
    rw [h2, hD'.verts, (hR.ok_move g _ (hD.ok_node t)).2, hD.verts, hverts ⟨t, ht⟩]
  · intro g u hu
    obtain ⟨⟨g', t⟩, rfl, -⟩ := hD.existsUnique u hu
    change σ.keep (moveNode g (moveNode g' (node t))) = moveNode g (σ.keep (moveNode g' (node t)))
    by_cases ht : t ∈ Set.range m.oldTet
    · obtain ⟨j, rfl⟩ := ht
      rw [← moveNode_mul, hkeepold, hkeepold, moveNode_mul]
    · rw [← moveNode_mul, hkeep _ ⟨t, ht⟩, hkeep _ ⟨t, ht⟩, moveNode_mul]
  · intro s hs
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
    rw [hσnew]
    exact ⟨hD'.ok_node _, hD'.verts _⟩
  · intro w hw
    obtain ⟨⟨g, t'⟩, rfl, -⟩ := hD'.existsUnique w hw
    by_cases ht' : t' ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := ht'
      exact .inr ⟨g, V k, hmemV k, by rw [hσnew]⟩
    · obtain ⟨t, ht⟩ := m.keep.surjective ⟨t', ht'⟩
      exact .inl ⟨_, (hR.ok_move g _ (hD.ok_node t.1)).1, (hkept g t.1).2 t.2, by rw [hkeep, ht]⟩
  · intro u u' hu hu' hk hk' e
    obtain ⟨⟨g, t⟩, rfl, -⟩ := hD.existsUnique u hu
    obtain ⟨⟨g', t'⟩, rfl, -⟩ := hD.existsUnique u' hu'
    have ht := (hkept g t).1 hk
    have ht' := (hkept g' t').1 hk'
    rw [hkeep g ⟨t, ht⟩, hkeep g' ⟨t', ht'⟩] at e
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 (@hF' (g, _) (g', _) e)
    obtain rfl : t = t' := congrArg Subtype.val (m.keep.injective (Subtype.ext e2))
    rfl
  · intro u g s hs hu hk e
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
    obtain ⟨⟨g', t⟩, rfl, -⟩ := hD.existsUnique u hu
    rw [hσnew, hkeep g' ⟨t, (hkept g' t).1 hk⟩] at e
    exact (m.keep ⟨t, _⟩).2 ⟨k, (Prod.ext_iff.1 (@hF' (g', _) (g, _) e)).2.symm⟩
  · intro g g' s hs s' hs' e
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs')
    rw [hσnew, hσnew] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (@hF' (g, _) (g', _) e)
    exact ⟨e1, by rw [m.newTet_injective e2]⟩
  · intro s hs s' hs' hne
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs')
    have hkl : k ≠ l := fun e => hne (e ▸ rfl)
    have hl := m.newLabel_newVertex (missedNew_injective.ne hkl.symm)
    have hm := hD'.mate (m.newTet k) (m.newVertex k (missedNew l))
    rw [(m.neighbourSide_newTet hkl hl).1, h.deck_new k l hkl _ hl, moveNode_one,
      Finset.image_erase (hD'.injective _), hnew, hl] at hm
    rw [hσnew, hσnew]
    convert hm using 1
    rw [hV l, Finset.inter_erase, Finset.inter_eq_left.2]
    rw [hV k]
    exact Finset.erase_subset _ _
  · intro u u' t hr w w' hw hw'
    obtain ⟨hu, hts, h3⟩ := hmin u u' t hr
    obtain ⟨⟨g, t₀⟩, rfl, -⟩ := hD.existsUnique u hu
    obtain ⟨b, rfl⟩ := exists_eq_side hR hD g t₀ hts h3
    obtain rfl := hR.unique _ _ _ _ hu hts h3 (hR.rel_move g _ _ _ (hD.mate t₀ b)) hr
    obtain ⟨x', φ, hx, rfl⟩ := hrep g t₀ b w hw
    have hside : ((Finset.univ.erase (T.neighbourSide t₀ b).2).image
        (D.vertex (T.neighbourSide t₀ b).1)).image (D.deck t₀ b • ·) =
          (Finset.univ.erase b).image (D.vertex t₀) := by
      have e : Finset.univ.erase (T.neighbourSide t₀ b).2 =
          (Finset.univ.erase b).image (T.gluingPerm t₀ b) := by
        rw [Finset.image_erase (T.gluingPerm t₀ b).injective, Finset.image_univ_equiv,
          T.gluingPerm_apply_self]
      rw [e, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun v hv => D.vertex_neighbour t₀ b v (Finset.ne_of_mem_erase hv)
    have hside' : (Finset.univ.erase x'.2).image (D'.vertex x'.1) =
        (Finset.univ.erase b).image (D.vertex t₀) := by
      have e : Finset.univ.erase x'.2 = (Finset.univ.erase b).image φ := by
        rw [Finset.image_erase φ.injective, Finset.image_univ_equiv, ← hx.apply]
      rw [e, Finset.image_image]
      exact Finset.image_congr fun v hv => h.vertex _ _ _ hx v (Finset.ne_of_mem_erase hv)
    rw [← moveNode_mul, ← hside, Finset.image_image,
      show (g • ·) ∘ (D.deck t₀ b • ·) = ((g * D.deck t₀ b) • · : ι → ι) from
        funext fun x => (mul_smul g _ x).symm] at hw'
    obtain ⟨y', ψ, hy, rfl⟩ := hrep _ _ _ w' hw'
    have hm := hR'.rel_move g _ _ _ (hD'.mate x'.1 x'.2)
    rwa [(m.glue_outer _ _ _ hx _ _ hy).1, h.deck _ _ _ hx, ← moveNode_mul, hside'] at hm
  · rw [hD.verts, hvs]
  · exact Finset.card_image_of_injective _ (hp.comp missedNew_injective)
  · exact hp.ne (by decide)
  · exact hpole j
  · have hl : m.oldLabel 0 (m.oldVertex 0 0) = 0 := m.oldLabel_oldVertex (by decide)
    have hm := hD.mate (m.oldTet 0) (m.oldVertex 0 0)
    rwa [(m.neighbourSide_inner hl).1, h.deck_old _ hl, moveNode_one,
      Finset.image_erase (hD.injective _), hvs, hold, hl,
      show p 0 = σ.pole 0 from rfl, Finset.erase_insert (hpole 0)] at hm
  · exact absurd (Prod.ext_iff.1 (@hF (g, m.oldTet 0) (1, m.oldTet 1)
      (hg.trans (moveNode_one _).symm))).2 (m.oldTet_injective.ne (by decide))
  · simpa [moveNode_one] using hkeep 1 t

end Converse

end Published3.Links.Substitution
