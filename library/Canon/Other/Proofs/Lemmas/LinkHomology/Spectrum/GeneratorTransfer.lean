import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.DiagramEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FullEmbedding
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SaddlePairs
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SurvivorFacet

/-!
# The spectrum of a diagram found inside that of another

Let the crossings of a planar diagram `D` sit among those of a planar diagram `X`, the others
smoothed in one fixed way, so that the circles of `D` are among those of `X` and the remaining
ones are labelled `x`. If the part of a Khovanov functor of `X` on these generators keeps the
stable homotopy type, then it is a Khovanov functor of `D` and the spectra are equivalent.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

section Circles

variable {D D' : UnorientedDiagram} {φ : MarkedPoint D → MarkedPoint D'}

/-- Across a saddle between image points, a circle with no image point stays one: every point
shares both its circles with one image point or neither with any. -/
theorem JoinsCircles.image_or_forall_ne {B B' : Finset (Fin D'.numCrossings)}
    {P Q : MarkedPoint D} (h : JoinsCircles B B' (φ P) (φ Q)) (q : MarkedPoint D') :
    (∃ p, markedCircle q B = markedCircle (φ p) B ∧ markedCircle q B' = markedCircle (φ p) B') ∨
      (∀ p, markedCircle q B ≠ markedCircle (φ p) B) ∧
        ∀ p, markedCircle q B' ≠ markedCircle (φ p) B' := by
  by_cases h₁ : ∃ p, markedCircle q B = markedCircle (φ p) B
  · obtain ⟨p, hp⟩ := h₁
    exact .inl ⟨p, hp, (h.2 q (φ p)).2 (.inl hp)⟩
  simp only [not_exists] at h₁
  refine .inr ⟨h₁, fun p hp => ?_⟩
  rcases (h.2 q (φ p)).1 hp with e | ⟨e | e, -⟩ <;> exact h₁ _ e

/-- Along an edge with corresponding crossings the coefficients agree, if the circles without an
image point are labelled `x` at both ends. -/
theorem edgeCoeff_of_embedded (hD' : D'.IsPlanar) (hD : D.IsPlanar) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} {d : Fin 4} (hd : d = 0 ∨ d = 2)
    (hφ : ∀ a, φ (.inl (c, a)) = .inl (c', a + d))
    {g k : KhovanovGenerator D} {g' k' : KhovanovGenerator D'}
    (hc : c ∉ g.state) (hk : k.state = insert c g.state) (hc' : c' ∉ g'.state)
    (hk' : k'.state = insert c' g'.state)
    (hgc : CirclesAgree φ g.state g'.state) (hkc : CirclesAgree φ k.state k'.state)
    (hgl : ∀ p, g'.label (markedCircle (φ p) g'.state) = g.label (markedCircle p g.state))
    (hkl : ∀ p, k'.label (markedCircle (φ p) k'.state) = k.label (markedCircle p k.state))
    (hgx : ∀ q, (∃ p, markedCircle q g'.state = markedCircle (φ p) g'.state) ∨
      g'.label (markedCircle q g'.state) = .x)
    (hkx : ∀ q, (∃ p, markedCircle q k'.state = markedCircle (φ p) k'.state) ∨
      k'.label (markedCircle q k'.state) = .x) :
    edgeCoeff (0 : ℤ) 0 c' g' k' = edgeCoeff (0 : ℤ) 0 c g k := by
  refine edgeCoeff_transport_circles (i := 0 + d) (j := 2 + d) hgc hkc hgl hkl ?_
    (by rw [hφ]) (by rw [hφ]) (by rw [hφ]) (by rw [hφ]) fun q => ?_
  · rcases hd with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨rfl, rfl, fun hne => ?_⟩
      rw [hk]
      rcases hD.isMerge_or_isMerge hc with ⟨-, hm⟩ | ⟨hrel, -⟩
      · exact (D.circleThrough_eq_iff _).2 hm.rel
      · exact absurd ((D.circleThrough_eq_iff _).2 hrel) hne
  obtain ⟨P, Q, hP, hQ⟩ : ∃ P Q, φ P = .inl (c', 0) ∧ φ Q = .inl (c', 2) := by
    rcases hd with rfl | rfl
    · exact ⟨.inl (c, 0), .inl (c, 2), hφ 0, hφ 2⟩
    · exact ⟨.inl (c, 2), .inl (c, 0), hφ 2, hφ 0⟩
  have hboth : (∃ p, markedCircle q g'.state = markedCircle (φ p) g'.state ∧
      markedCircle q k'.state = markedCircle (φ p) k'.state) ∨
      (∀ p, markedCircle q g'.state ≠ markedCircle (φ p) g'.state) ∧
        ∀ p, markedCircle q k'.state ≠ markedCircle (φ p) k'.state := by
    rcases hD'.isMerge_or_isMerge hc' with ⟨-, hm⟩ | ⟨-, hm⟩
    · have h := joinsCircles_of_isMerge hm
      rw [← hk', ← hP, ← hQ] at h
      exact h.image_or_forall_ne q
    · have h := joinsCircles_of_isMerge hm
      rw [← hk', ← hP, ← hQ] at h
      exact (h.image_or_forall_ne q).imp (fun ⟨p, a, b⟩ => ⟨p, b, a⟩) And.symm
  refine hboth.imp_right fun ⟨hg, hk⟩ => ?_
  exact ((hgx q).resolve_left fun ⟨p, hp⟩ => hg p hp).trans
    ((hkx q).resolve_left fun ⟨p, hp⟩ => hk p hp).symm

/-- Ladybug faces go to ladybug faces. -/
theorem isLadybug_of_circlesAgree {f : Fin D.numCrossings → Fin D'.numCrossings}
    (hf : Function.Injective f) {sh : Fin D.numCrossings → Fin 4}
    (hsh : ∀ i, sh i = 0 ∨ sh i = 2) (hφ : ∀ i a, φ (.inl (i, a)) = .inl (f i, a + sh i))
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : ∀ i, f i ∈ B' ↔ i ∈ B) {i i' : Fin D.numCrossings} (h : IsLadybug D B i i')
    (hc : CirclesAgree φ B B') (hci : CirclesAgree φ (insert i B) (insert (f i) B')) :
    IsLadybug D' B' (f i) (f i') := by
  obtain ⟨hne, hi, hi', h₂, h₀', h₂', hsplit⟩ := h
  have hpt : ∀ i (a : Fin 4), φ (.inl (i, a + sh i)) = .inl (f i, a) := fun i a => by
    rw [hφ]
    rcases hsh i with e | e <;> rw [e] <;> fin_cases a <;> rfl
  have hall : ∀ x a, x = i ∨ x = i' → a = 0 ∨ a = 2 →
      D.circleThrough B (x, a) = D.circleThrough B (i, 0) := by
    rintro x a (rfl | rfl) (rfl | rfl)
    exacts [rfl, h₂, h₀', h₂']
  have hev : ∀ x (a : Fin 4), a = 0 ∨ a = 2 → a + sh x = 0 ∨ a + sh x = 2 := fun x a ha => by
    rcases hsh x with e | e <;> rcases ha with rfl | rfl <;> simp [e]
  have hall' : ∀ x (a : Fin 4), x = i ∨ x = i' → a = 0 ∨ a = 2 →
      D'.circleThrough B' (f x, a) = D'.circleThrough B' (f i, 0) := fun x a hx ha => by
    have := (hc (.inl (x, a + sh x)) (.inl (i, 0 + sh i))).2
      ((hall x _ hx (hev x a ha)).trans (hall i _ (.inl rfl) (hev i 0 (.inl rfl))).symm)
    rwa [hpt, hpt] at this
  refine ⟨fun e => hne (hf e), fun e => hi ((hB i).1 e), fun e => hi' ((hB i').1 e),
    hall' i 2 (.inl rfl) (.inr rfl), hall' i' 0 (.inr rfl) (.inl rfl),
    hall' i' 2 (.inr rfl) (.inr rfl), fun e => hsplit ?_⟩
  have h := (hci (.inl (i', 0 + sh i')) (.inl (i', 2 + sh i'))).1 (by rw [hpt, hpt]; exact e)
  rcases hsh i' with e' | e' <;> rw [e'] at h
  exacts [h, h.symm]

/-- If the circles correspond one to one, so do the sums of the degrees of their labels. -/
theorem sum_degree_of_circlesAgree {g : KhovanovGenerator D'} {k : KhovanovGenerator D}
    (hc : CirclesAgree φ k.state g.state)
    (hsurj : ∀ q, ∃ p, markedCircle q g.state = markedCircle (φ p) g.state)
    (hl : ∀ p, g.label (markedCircle (φ p) g.state) = k.label (markedCircle p k.state)) :
    ∑ C, (g.label C).degree = ∑ C, (k.label C).degree := by
  classical
  choose pt hpt using markedCircle_surjective k.state
  refine (Fintype.sum_bijective (fun C => markedCircle (φ (pt C)) g.state)
    ⟨fun C C' h => (hpt C).symm.trans (((hc _ _).1 h).trans (hpt C')), fun C => ?_⟩ _ _
    fun C => by rw [hl, hpt]).symm
  obtain ⟨q, rfl⟩ := markedCircle_surjective g.state C
  obtain ⟨p, hp⟩ := hsurj q
  exact ⟨markedCircle p k.state, ((hc _ _).2 (hpt _)).trans hp.symm⟩

/-- Along a map onto all circles every generator is the image of exactly one labelling. -/
theorem existsUnique_of_circlesAgree {B' : Finset (Fin D'.numCrossings)}
    (k : KhovanovGenerator D) (hc : CirclesAgree φ k.state B')
    (hsurj : ∀ q, ∃ p, markedCircle q B' = markedCircle (φ p) B') :
    ∃! g : KhovanovGenerator D', g.state = B' ∧
      ∀ p, g.label (markedCircle (φ p) g.state) = k.label (markedCircle p k.state) := by
  choose pt hpt using hsurj
  obtain ⟨g, hg, hgl⟩ := exists_generator B' (fun q => k.label (markedCircle (pt q) k.state))
    fun q q' h => congrArg k.label ((hc _ _).1 ((hpt q).symm.trans (h.trans (hpt q'))))
  refine ⟨g, ⟨hg, fun p => ?_⟩, fun g' ⟨hg', hl⟩ => generator_ext (hg'.trans hg.symm) fun q => ?_⟩
  · rw [hgl]
    exact congrArg k.label ((hc _ _).1 (hpt (φ p)).symm)
  · rw [hgl, ← hl]
    subst hg'
    exact congrArg g'.label (hpt q)

end Circles

variable {X D : LinkDiagram} {left : Bool} (f : Fin D.numCrossings → Fin X.numCrossings)
  {E : Finset (Fin X.numCrossings)}
  {phi : MarkedPoint D.toUnorientedDiagram → MarkedPoint X.toUnorientedDiagram}
  {sh : Fin D.numCrossings → Fin 4} {P : KhovanovGenerator X.toUnorientedDiagram → Prop}

/-- A fully embedded part of a Khovanov functor of `X` on the generators that correspond to those
of `D` restricts to a Khovanov functor of `D`. -/
theorem isKhovanovFunctor_pullback_of_embedded (hX : X.IsPlanar) (hD : D.IsPlanar)
    (hf : Function.Injective f) (hE : ∀ i, f i ∉ E) (hsh : ∀ i, sh i = 0 ∨ sh i = 2)
    (hphi : ∀ i a, phi (.inl (i, a)) = .inl (f i, a + sh i))
    (hcircles : ∀ B, CirclesAgree phi B (B.image f ∪ E))
    (hex : ∀ k : KhovanovGenerator D.toUnorientedDiagram, ∃! g, P g ∧
      g.state = k.state.image f ∪ E ∧
      ∀ p, g.label (markedCircle (phi p) g.state) = k.label (markedCircle p k.state))
    (hdeg : ∀ g (k : KhovanovGenerator D.toUnorientedDiagram), P g → g.state = k.state.image f ∪ E →
      (∀ p, g.label (markedCircle (phi p) g.state) = k.label (markedCircle p k.state)) →
      g.quantumDegree = k.quantumDegree)
    (hcover : ∀ g (B : Finset (Fin D.numCrossings)), P g → g.state = B.image f ∪ E → ∀ q,
      (∃ p, markedCircle q g.state = markedCircle (phi p) g.state) ∨
        g.label (markedCircle q g.state) = .x)
    {J : Set ℤ} {F : BurnsideCubeFunctor X.numCrossings}
    {gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator X.toUnorientedDiagram //
      g.state = vertexState v ∧ g.quantumDegree ∈ J}}
    (hedge : EdgeCondition gen)
    (hface : ∀ (u v v' w : CubeVertex X.numCrossings) (huv : v < u) (hvw : w < v) (huv' : v' < u)
      (hv'w : w < v') (i i' : Fin X.numCrossings),
      vertexState v = insert i (vertexState w) → vertexState v' = insert i' (vertexState w) →
      vertexState u = insert i (insert i' (vertexState w)) →
      IsLadybug X.toUnorientedDiagram (vertexState w) i i' →
      ∀ (p : {q : F.hom _ _ hvw × F.hom _ _ huv // F.src q.1 = F.tgt q.2})
        (q : {q : F.hom _ _ hv'w × F.hom _ _ huv' // F.src q.1 = F.tgt q.2}),
        F.comp huv hvw p = F.comp huv' hv'w q →
        ∀ s ∈ ladybugSlots left i,
          (gen v (F.tgt p.1.2)).1.label (X.circleThrough (gen v (F.tgt p.1.2)).1.state s) =
            (gen v' (F.tgt q.1.2)).1.label (X.circleThrough (gen v' (F.tgt q.1.2)).1.state s))
    {G : BurnsideCubeFunctor X.numCrossings} (e : BurnsideCubeFunctor.FullEmbedding G F)
    (he : ∀ v, Set.range (e.obj v) = {x | P (gen v x).1}) :
    IsKhovanovFunctor D J
      (G.pullback (survivorVertex f E) (strictMono_survivorVertex hf hE)) left := by
  set σ := survivorVertex f E
  have hσ : StrictMono σ := strictMono_survivorVertex hf hE
  have hσs : ∀ v, vertexState (σ v) = (vertexState v).image f ∪ E :=
    vertexState_survivorVertex f E
  have hmem : ∀ v i, f i ∈ vertexState (σ v) ↔ i ∈ vertexState v := fun v i => by
    rw [hσs, Finset.mem_union, hf.mem_finset_image, or_iff_left (hE i)]
  have hins : ∀ {u v i}, vertexState u = insert i (vertexState v) →
      vertexState (σ u) = insert (f i) (vertexState (σ v)) := fun {u v i} h => by
    rw [hσs, hσs, h, Finset.image_insert, Finset.insert_union]
  have hgP : ∀ {v} (x : G.obj v), P (gen v (e.obj v x)).1 := fun {v} x => (he v).subset ⟨x, rfl⟩
  have hgB : ∀ v (x : G.obj (σ v)),
      (gen (σ v) (e.obj _ x)).1.state = (vertexState v).image f ∪ E :=
    fun v x => (gen (σ v) (e.obj _ x)).2.1.trans (hσs v)
  have key : ∀ v (x : G.obj (σ v)), ∃ k : {k : KhovanovGenerator D.toUnorientedDiagram //
      k.state = vertexState v ∧ k.quantumDegree ∈ J}, ∀ p,
      (gen (σ v) (e.obj _ x)).1.label (markedCircle (phi p) (gen (σ v) (e.obj _ x)).1.state) =
        k.1.label (markedCircle p k.1.state) := fun v x => by
    obtain ⟨k, hk, hkl⟩ := exists_generator (vertexState v)
      (fun p => (gen (σ v) (e.obj _ x)).1.label
        (markedCircle (phi p) (gen (σ v) (e.obj _ x)).1.state))
      fun p q hpq => congrArg _ (by rw [hgB v x]; exact (hcircles _ p q).2 hpq)
    refine ⟨⟨k, hk, ?_⟩, fun p => (hkl p).symm⟩
    rw [← hdeg _ k (hgP x) (hk ▸ hgB v x) fun p => (hkl p).symm]
    exact (gen (σ v) (e.obj _ x)).2.2
  choose down hto using key
  have hbij : ∀ v, Function.Bijective (down v) := fun v => by
    refine ⟨fun x y hxy => e.obj_injective _ ((gen (σ v)).injective (Subtype.ext ?_)), fun k => ?_⟩
    · exact (hex (down v x).1).unique ⟨hgP x, by rw [(down v x).2.1]; exact hgB v x, hto v x⟩
        ⟨hgP y, by rw [(down v x).2.1]; exact hgB v y, fun p => by rw [hxy]; exact hto v y p⟩
    · obtain ⟨g, ⟨hP, hg, hgl⟩, -⟩ := hex k.1
      have hgv : g.state = vertexState (σ v) := by rw [hg, k.2.1, hσs]
      have hgJ : g.quantumDegree ∈ J := (hdeg g k.1 hP hg hgl).symm ▸ k.2.2
      obtain ⟨x, hx⟩ : (gen (σ v)).symm ⟨g, hgv, hgJ⟩ ∈ Set.range (e.obj (σ v)) := by
        rw [he]
        simpa using hP
      refine ⟨x, Subtype.ext (generator_ext ((down v x).2.1.trans k.2.1.symm) fun p => ?_)⟩
      rw [← hto v x p, hx, Equiv.apply_symm_apply]
      exact hgl p
  let gen' : ∀ v, G.obj (σ v) ≃ {k : KhovanovGenerator D.toUnorientedDiagram //
      k.state = vertexState v ∧ k.quantumDegree ∈ J} := fun v => Equiv.ofBijective _ (hbij v)
  have hagree : ∀ v (x : G.obj (σ v)),
      CirclesAgree phi (down v x).1.state (gen (σ v) (e.obj _ x)).1.state := fun v x => by
    rw [(down v x).2.1, hgB v x]
    exact hcircles _
  refine ⟨gen', fun u v h hcard x y => ?_, ?_⟩
  · obtain ⟨i, hi, hu⟩ := exists_vertexState_eq_insert h hcard
    have hstate := hins hu
    let toF : {a : G.hom (σ u) (σ v) (hσ h) // G.src a = x ∧ G.tgt a = y} →
        {a : F.hom (σ u) (σ v) (hσ h) // F.src a = e.obj _ x ∧ F.tgt a = e.obj _ y} :=
      fun a => ⟨e.hom _ a.1, by rw [e.src_hom, a.2.1], by rw [e.tgt_hom, a.2.2]⟩
    have htoF : Function.Bijective toF :=
      ⟨fun a b hab => Subtype.ext (e.hom_injective _ (congrArg Subtype.val hab)),
      fun ⟨a, hax, hay⟩ => by
        obtain ⟨b, rfl⟩ := e.exists_hom _ a x y hax.symm hay.symm
        rw [e.src_hom] at hax
        rw [e.tgt_hom] at hay
        exact ⟨⟨b, e.obj_injective _ hax, e.obj_injective _ hay⟩, rfl⟩⟩
    refine (Nat.card_eq_of_bijective toF htoF).trans ((hedge _ _ (hσ h)
      (card_succ (hσ h) hstate) _ _).trans (if_congr ((edge_step_iff (hσ h) hstate _ _).trans
        (Iff.trans ?_ (edge_step_iff (F := G.pullback σ hσ) (gen := gen') h hu y x).symm))
        rfl rfl))
    have hgy := (gen (σ v) (e.obj _ y)).2.1
    have hgx := (gen (σ u) (e.obj _ x)).2.1
    have hks : (down u x).1.state = insert i (down v y).1.state := by
      rw [(down u x).2.1, (down v y).2.1, hu]
    have hky : i ∉ (down v y).1.state := by rw [(down v y).2.1]; exact hi
    have hks' : (gen (σ u) (e.obj _ x)).1.state =
        insert (f i) (gen (σ v) (e.obj _ y)).1.state := by rw [hgx, hgy, hstate]
    have hky' : f i ∉ (gen (σ v) (e.obj _ y)).1.state := by
      rw [hgy, hmem]
      exact hi
    have hco := edgeCoeff_of_embedded hX hD (hsh i) (hphi i) hky hks hky' hks' (hagree v y)
      (hagree u x) (hto v y) (hto u x) (hcover _ _ (hgP y) (hgB v y))
      (hcover _ _ (hgP x) (hgB u x))
    exact ⟨fun hs => ⟨hky, hks, hco ▸ hs.2.2⟩, fun hs => ⟨hky', hks', hco.symm ▸ hs.2.2⟩⟩
  · rintro u v v' w huv hvw huv' hv'w i i' hv hv' hu hlady ⟨⟨b, a⟩, hab⟩ ⟨⟨b', a'⟩, hab'⟩ hcomp
      s hs
    obtain ⟨c, hc, rfl⟩ : ∃ c, (f i, c + sh i) ∈ ladybugSlots left (f i) ∧ s = (i, c) := by
      cases left <;> simp only [ladybugSlots, Bool.false_eq_true, if_false, if_true,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hs ⊢ <;>
        rcases hs with rfl | rfl <;> rcases hsh i with e' | e' <;>
        exact ⟨_, by simp [e'], rfl⟩
    have hlady' : IsLadybug X.toUnorientedDiagram (vertexState (σ w)) (f i) (f i') :=
      isLadybug_of_circlesAgree hf hsh hphi (hmem w) hlady
        (by rw [hσs]; exact hcircles _)
        (by rw [hσs, ← Finset.insert_union, ← Finset.image_insert]; exact hcircles _)
    have hu' : vertexState (σ u) = insert (f i) (insert (f i') (vertexState (σ w))) := by
      rw [hσs, hσs, hu, Finset.image_insert, Finset.image_insert, Finset.insert_union,
        Finset.insert_union]
    have hcomp' := congrArg (e.hom _) hcomp
    erw [e.comp_hom (hσ huv) (hσ hvw), e.comp_hom (hσ huv') (hσ hv'w)] at hcomp'
    have hres := hface _ _ _ _ (hσ huv) (hσ hvw) (hσ huv') (hσ hv'w) (f i) (f i') (hins hv)
      (hins hv') hu' hlady' _ _ hcomp' (f i, c + sh i) hc
    erw [e.tgt_hom, e.tgt_hom] at hres
    have hp : ∀ v (x : G.obj (σ v)),
        (down v x).1.label (D.circleThrough (down v x).1.state (i, c)) =
        (gen (σ v) (e.obj _ x)).1.label
          (X.circleThrough (gen (σ v) (e.obj _ x)).1.state (f i, c + sh i)) := fun v x => by
      have := hto v x (.inl (i, c))
      rw [hphi] at this
      exact this.symm
    exact (hp v _).trans (hres.trans (hp v' _).symm)

/-- If the part of the Khovanov functor of `X` on the generators of `D` keeps the stable
homotopy type, and the other crossings are smoothed to `1` at `E`, which counts the excess of
negative crossings, then `X` and `D` have equivalent spectra. -/
theorem haveEquivalentSpectra_of_embedded (hX : X.IsPlanar) (hD : D.IsPlanar) (left : Bool)
    (j : ℤ) (hf : Function.Injective f) (hE : ∀ i, f i ∉ E) (hsh : ∀ i, sh i = 0 ∨ sh i = 2)
    (hphi : ∀ i a, phi (.inl (i, a)) = .inl (f i, a + sh i))
    (hcircles : ∀ B, CirclesAgree phi B (B.image f ∪ E))
    (hP : ∀ g, P g → ∃ B : Finset (Fin D.numCrossings), g.state = B.image f ∪ E)
    (hex : ∀ k : KhovanovGenerator D.toUnorientedDiagram, ∃! g, P g ∧
      g.state = k.state.image f ∪ E ∧
      ∀ p, g.label (markedCircle (phi p) g.state) = k.label (markedCircle p k.state))
    (hdeg : ∀ g (k : KhovanovGenerator D.toUnorientedDiagram), P g → g.state = k.state.image f ∪ E →
      (∀ p, g.label (markedCircle (phi p) g.state) = k.label (markedCircle p k.state)) →
      g.quantumDegree = k.quantumDegree)
    (hcover : ∀ g (B : Finset (Fin D.numCrossings)), P g → g.state = B.image f ∪ E → ∀ q,
      (∃ p, markedCircle q g.state = markedCircle (phi p) g.state) ∨
        g.label (markedCircle q g.state) = .x)
    (hn : X.numNegative = D.numNegative + E.card)
    (hpeel : ∀ (F : BurnsideCubeFunctor X.numCrossings)
      (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator X.toUnorientedDiagram //
        g.state = vertexState v ∧ g.quantumDegree ∈ ({j} : Set ℤ)}),
      EdgeCondition gen → ∀ k, X.numCrossings < k → ∀ R : SpatialRefinement F k,
      ∃ (G : BurnsideCubeFunctor X.numCrossings) (e : BurnsideCubeFunctor.FullEmbedding G F)
        (R' : SpatialRefinement G k), (∀ v, Set.range (e.obj v) = {x | P (gen v x).1}) ∧
          AreStablyEquivalent R.realization R'.realization) :
    HaveEquivalentSpectra left j X D := by
  obtain ⟨F, hF⟩ := exists_isKhovanovFunctor_pair hX {j} left
  obtain ⟨R⟩ := nonempty_spatialRefinement F (Nat.le_succ X.numCrossings)
  obtain ⟨gen, hedge, hface⟩ := id hF
  obtain ⟨G, e, R', he, hR⟩ := hpeel F gen hedge _ (Nat.lt_succ_self _) R
  have hempty : ∀ w, w ∉ Set.range (survivorVertex f E) → IsEmpty (G.obj w) := fun w hw =>
    ⟨fun x => hw (by
      obtain ⟨B, hB⟩ := hP _ ((he w).subset ⟨x, rfl⟩)
      refine ⟨vertexOfState B, vertexState_injective ?_⟩
      rw [vertexState_survivorVertex, vertexState_vertexOfState, ← hB, (gen w _).2.1])⟩
  obtain ⟨r, hr⟩ := SpatialRefinement.exists_survivor f hf E hE (survivorVertex f E)
    (strictMono_survivorVertex hf hE) (vertexState_survivorVertex f E) hempty
    (Nat.lt_succ_self _) R'
  have hF' := isKhovanovFunctor_pullback_of_embedded f hX hD hf hE hsh hphi hcircles hex hdeg
    hcover hedge hface e he
  refine ⟨F, hF, _, R, _, hF', _, r, Nat.lt_succ_self _,
    Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective f hf), ?_⟩
  have h := (hR.trans hr).addShift (X.numNegative : ℤ)
  have hshift : ((X.numCrossings + 1 : ℕ) : ℤ) - E.card + X.numNegative =
      ((X.numCrossings + 1 : ℕ) : ℤ) + D.numNegative := by omega
  simp only [hshift] at h
  exact h

/-- The case where every circle of `X` over a state of `D` has a point of `D` on it. -/
theorem haveEquivalentSpectra_of_embedded_of_surjective (hX : X.IsPlanar) (hD : D.IsPlanar)
    (left : Bool) (j : ℤ) (hf : Function.Injective f) (hE : ∀ i, f i ∉ E)
    (hsh : ∀ i, sh i = 0 ∨ sh i = 2) (hphi : ∀ i a, phi (.inl (i, a)) = .inl (f i, a + sh i))
    (hcircles : ∀ B, CirclesAgree phi B (B.image f ∪ E))
    (hsurj : ∀ (B : Finset (Fin D.numCrossings)) q,
      ∃ p, markedCircle q (B.image f ∪ E) = markedCircle (phi p) (B.image f ∪ E))
    (hP : ∀ g, P g ↔ ∃ B : Finset (Fin D.numCrossings), g.state = B.image f ∪ E)
    (hn : X.numNegative = D.numNegative + E.card)
    (hp : X.numPositive = D.numPositive + E.card)
    (hpeel : ∀ (F : BurnsideCubeFunctor X.numCrossings)
      (gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator X.toUnorientedDiagram //
        g.state = vertexState v ∧ g.quantumDegree ∈ ({j} : Set ℤ)}),
      EdgeCondition gen → ∀ k, X.numCrossings < k → ∀ R : SpatialRefinement F k,
      ∃ (G : BurnsideCubeFunctor X.numCrossings) (e : BurnsideCubeFunctor.FullEmbedding G F)
        (R' : SpatialRefinement G k), (∀ v, Set.range (e.obj v) = {x | P (gen v x).1}) ∧
          AreStablyEquivalent R.realization R'.realization) :
    HaveEquivalentSpectra left j X D := by
  refine haveEquivalentSpectra_of_embedded f hX hD left j hf hE hsh hphi hcircles
    (fun g => (hP g).1) (fun k => ?_) (fun g k _ hg hl => ?_)
    (fun g B _ hg q => .inl (hg ▸ hsurj B q)) hn hpeel
  · obtain ⟨g, ⟨hg, hl⟩, hu⟩ :=
      existsUnique_of_circlesAgree k (hcircles k.state) (hsurj k.state)
    exact ⟨g, ⟨(hP g).2 ⟨_, hg⟩, hg, hl⟩, fun g' h => hu g' ⟨h.2.1, h.2.2⟩⟩
  · have hcard : g.state.card = k.state.card + E.card := by
      rw [hg, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf]
      exact Finset.disjoint_left.2 fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hE i
    simp only [KhovanovGenerator.quantumDegree, KhovanovGenerator.bracketDegree, hcard,
      sum_degree_of_circlesAgree (hg ▸ hcircles k.state) (fun q => hg ▸ hsurj k.state q) hl, hn, hp]
    push_cast
    ring

end Canon.LinkHomology

end
