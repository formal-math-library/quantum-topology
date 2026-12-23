import Canon.Lemmas.SatakeTheory.Chains.LoopClasses

/-!
# All morphisms between chains of one modification

Over the identities the morphisms between two chains of one modification by loops are the pairs of
elements over the disc that take one loop to the other, and they compose by multiplying.

## Main results

* `SatakeTheory.exists_eq_cosetHom`, `SatakeTheory.cosetHom_injective`: they are these pairs.
* `SatakeTheory.cosetHom_comp`: their composites.
* `SatakeTheory.eq_id_oneStep`: the operation of one step has no other endomorphism.
* `SatakeTheory.exists_eq_arcLoop`: only loops that extend over the disc are undone at all nodes.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace SatakeTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {g g' g'' : Loop.{u, w} (G := G) x}

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- An element read at an equal node. -/
theorem comp_node_eq (a : ∀ n : ChainNode oneStep.{w},
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G)
    {m n : ChainNode oneStep.{w}} (hm : m = n) (q : m.disc (fun _ => x) ⟶ n.disc fun _ => x)
    (hq : q.map = 𝟙 R) : functionsTestHom X q ≫ a m = a n := by
  subst hm
  rw [ChainPoint.Sanity.functionsTestHom_eq_id q hq, Category.id_comp]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Elements over the disc multiply at every node. -/
theorem intertwiner_mul (b₀ b₁ c₀ c₁ : Arc.{u, w} (G := G) x) (n : ChainNode oneStep.{w}) :
    intertwiner b₀ b₁ n * intertwiner c₀ c₁ n = intertwiner (b₀ * c₀) (b₁ * c₁) n := by
  unfold intertwiner arcAt
  split_ifs <;> exact (MonObj.comp_mul _ _ _).symm

/-- Two translations and two maps of trivial bundles, for bundles equal to trivial ones. -/
theorem translateMap_comp₄ {Y₀ Y₁ Y₂ Y₃ Y₄ : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {P₂ : SchemeTorsor G Y₂}
    {P₃ : SchemeTorsor G Y₃} {P₄ : SchemeTorsor G Y₄} {p : Y₄ ⟶ Y₃}
    {q : Y₃ ⟶ Y₂} {r : Y₂ ⟶ Y₁} {t : Y₁ ⟶ Y₀} {c : Y₄ ⟶ Y₀} {l : SchemeTorsor.MapOver p P₄ P₃}
    {l' : SchemeTorsor.MapOver q P₃ P₂} {m : SchemeTorsor.MapOver r P₂ P₁}
    {m' : SchemeTorsor.MapOver t P₁ P₀} {n : SchemeTorsor.MapOver c P₄ P₀}
    (h₀ : P₀ = SchemeTorsor.trivial G Y₀) (h₁ : P₁ = SchemeTorsor.trivial G Y₁)
    (h₂ : P₂ = SchemeTorsor.trivial G Y₂) (h₃ : P₃ = SchemeTorsor.trivial G Y₃)
    (h₄ : P₄ = SchemeTorsor.trivial G Y₄) (a : Y₄ ⟶ G) (b : Y₃ ⟶ G) (d : Y₂ ⟶ G) (d' : Y₁ ⟶ G)
    (z : Y₄ ⟶ G) (hl : HEq l (translateMap p a)) (hl' : HEq l' (translateMap q b))
    (hm : HEq m (translateMap r d)) (hm' : HEq m' (translateMap t d'))
    (hn : HEq n (translateMap c z)) (e : p ≫ q ≫ r ≫ t = c) (hd : d = 1) (hd' : d' = 1)
    (hz : (p ≫ b) * a = z) : ((l.hom ≫ l'.hom) ≫ m.hom) ≫ m'.hom = n.hom := by
  subst h₀ h₁ h₂ h₃ h₄ hd hd' hz e
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hl'
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hm'
  obtain rfl := eq_of_heq hn
  rw [translateMap_comp rfl, translateMap_comp rfl,
    translateMap_comp (h := p ≫ q ≫ r ≫ t) (by simp only [Category.assoc])]
  simp only [MonObj.comp_one, one_mul]

/-- **Morphisms of double coset relations compose by multiplying.** -/
theorem cosetHom_comp {b₀ b₁ c₀ c₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) (hc : arcLoop c₀ * g'' = g' * arcLoop c₁)
    (hbc : arcLoop (b₀ * c₀) * g'' = g * arcLoop (b₁ * c₁)) :
    ChainPoint.Hom.comp (cosetHom hb) (cosetHom hc) = cosetHom hbc := by
  have ho : (ChainPoint.Hom.comp (cosetHom hb) (cosetHom hc)).operation =
      (cosetHom hbc).operation := Category.id_comp (𝟙 oneStep.{w})
  have hm : (ChainPoint.Hom.comp (cosetHom hb) (cosetHom hc)).map =
      (cosetHom hbc).map := Category.id_comp (𝟙 R)
  refine ChainPoint.Hom.ext' ho hm fun (n : ChainNode oneStep.{w}) => ?_
  have hn : n.lift (𝟙 oneStep.{w}) = n := ChainNode.lift_id n
  have hn₂ : n.lift (𝟙 oneStep.{w} ≫ 𝟙 oneStep) = n :=
    (congrArg n.lift (Category.id_comp (𝟙 oneStep.{w}))).trans hn
  refine translateMap_comp₄ rfl rfl rfl rfl rfl (intertwiner c₀ c₁ n)
    (intertwiner b₀ b₁ (n.lift (𝟙 oneStep.{w}))) _ _ (intertwiner (b₀ * c₀) (b₁ * c₁) n) HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
    (transition_eq_one g (congrArg ChainNode.inputs (hn₂.trans
      ((congrArg (ChainNode.lift (𝟙 oneStep.{w})) hn).trans hn).symm)))
    (transition_eq_one g (congrArg ChainNode.inputs (hn.trans hn₂.symm))) ?_
  · refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl)).trans
        (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl))).trans
          (ChainPoint.functionsTestHom_comp _ _ _ ?_)
    change ((𝟙 R ≫ 𝟙 R) ≫ 𝟙 R) ≫ 𝟙 R = 𝟙 R
    simp
  · exact (congrArg (· * intertwiner c₀ c₁ n) (comp_node_eq (intertwiner b₀ b₁) hn _ rfl)).trans
      (intertwiner_mul b₀ b₁ c₀ c₁ n)

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- At the whole disc an element is itself. -/
theorem arcAt_diskNode (b : Arc.{u, w} (G := G) x) : arcAt b diskNode = b :=
  (congrArg (· ≫ b) (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)).trans (Category.id_comp b)

omit [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- So it is after the step. -/
theorem arcAt_diskNodeAfter (b : Arc.{u, w} (G := G) x) : arcAt b diskNodeAfter = b :=
  (congrArg (· ≫ b) (ChainPoint.Sanity.functionsTestHom_eq_id (D := diskNode.{w}.disc fun _ => x)
    _ rfl)).trans (Category.id_comp b)

/-- A map between bundles equal to trivial ones is a translation. -/
theorem exists_heq_translateMap {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} (h : P = SchemeTorsor.trivial G Y)
    (h' : P' = SchemeTorsor.trivial G Y') (m : SchemeTorsor.MapOver f P' P) :
    ∃ a : Y' ⟶ G, HEq m (translateMap f a) := by
  subst h h'
  exact (exists_eq_translateMap f m).imp fun a ha => heq_of_eq (SchemeTorsor.MapOver.ext ha)

/-- The elements of a square of translations, for bundles equal to trivial ones. -/
theorem mul_eq_of_square {Y₁ Y₁' Y₂ Y₂' : Over (Spec (CommRingCat.of k))}
    {P₁ : SchemeTorsor G Y₁} {P₁' : SchemeTorsor G Y₁'} {P₂ : SchemeTorsor G Y₂}
    {P₂' : SchemeTorsor G Y₂'} {r : Y₂ ⟶ Y₁} {l : Y₁ ⟶ Y₁'} {l' : Y₂ ⟶ Y₂'} {r' : Y₂' ⟶ Y₁'}
    {m : SchemeTorsor.MapOver r P₂ P₁} {n : SchemeTorsor.MapOver l P₁ P₁'}
    {n' : SchemeTorsor.MapOver l' P₂ P₂'} {m' : SchemeTorsor.MapOver r' P₂' P₁'}
    (e : m.hom ≫ n.hom = n'.hom ≫ m'.hom) (h₁ : P₁ = SchemeTorsor.trivial G Y₁)
    (h₁' : P₁' = SchemeTorsor.trivial G Y₁') (h₂ : P₂ = SchemeTorsor.trivial G Y₂)
    (h₂' : P₂' = SchemeTorsor.trivial G Y₂') {b : Y₂ ⟶ G} {a : Y₁ ⟶ G} {a' : Y₂ ⟶ G}
    {b' : Y₂' ⟶ G} (hm : HEq m (translateMap r b)) (hn : HEq n (translateMap l a))
    (hn' : HEq n' (translateMap l' a')) (hm' : HEq m' (translateMap r' b')) :
    (r ≫ a) * b = (l' ≫ b') * a' := by
  subst h₁ h₁' h₂ h₂'
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hn'
  obtain rfl := eq_of_heq hm'
  have h : l' ≫ r' = r ≫ l := by
    rw [translateMap_comp rfl, translateMap_comp rfl] at e
    have e' := congrArg (fun z => lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ z ≫ fst Y₁' G) e
    change lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ lift (fst Y₂ G ≫ r ≫ l) _ ≫ fst Y₁' G =
      lift (𝟙 Y₂) (1 : Y₂ ⟶ G) ≫ lift (fst Y₂ G ≫ l' ≫ r') _ ≫ fst Y₁' G at e'
    simpa using e'.symm
  exact (translateMap_comp_eq_iff h b a a' b').1 e

/-- The element by which a map of trivial bundles translates, read at the unit section. -/
def translation {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    (m : SchemeTorsor.MapOver f (SchemeTorsor.trivial G Y') (SchemeTorsor.trivial G Y)) : Y' ⟶ G :=
  lift (𝟙 Y') 1 ≫ (m.hom : Y' ⊗ G ⟶ Y ⊗ G) ≫ snd Y G

/-- It is the element of a translation. -/
theorem translation_translateMap {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) (a : Y' ⟶ G) :
    translation (translateMap f a) = a := by
  change lift (𝟙 Y') 1 ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) ≫ snd Y G = a
  rw [lift_snd, MonObj.comp_mul, lift_fst_assoc, lift_snd, mul_one, Category.id_comp]

/-- The element by which a morphism between chains of loops translates the bundle at a node. -/
def elementAt (m : ChainPoint.Hom (loopPoint x g) (loopPoint x g')) (n : ChainNode oneStep.{w}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G :=
  translation (m.torsor n)

/-- For a morphism of a double coset relation it is the intertwiner. -/
theorem elementAt_cosetHom {b₀ b₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) (n : ChainNode oneStep.{w}) :
    elementAt (cosetHom hb) n = intertwiner b₀ b₁ n :=
  translation_translateMap _ _

/-- **Different pairs of elements give different morphisms.** -/
theorem cosetHom_injective {b₀ b₁ c₀ c₁ : Arc.{u, w} (G := G) x}
    (hb : arcLoop b₀ * g' = g * arcLoop b₁) (hc : arcLoop c₀ * g' = g * arcLoop c₁)
    (h : cosetHom hb = cosetHom hc) : b₀ = c₀ ∧ b₁ = c₁ := by
  have key : ∀ n : ChainNode oneStep.{w}, intertwiner b₀ b₁ n = intertwiner c₀ c₁ n := fun n =>
    (elementAt_cosetHom hb n).symm.trans ((congrArg (elementAt · n) h).trans
      (elementAt_cosetHom hc n))
  have h₀ : ∀ b b' : Arc.{u, w} (G := G) x, intertwiner b b' diskNode = b := fun b b' =>
    (if_neg Set.not_nonempty_empty).trans (arcAt_diskNode b)
  have h₁ : ∀ b b' : Arc.{u, w} (G := G) x, intertwiner b b' diskNodeAfter = b' := fun b b' =>
    (if_pos (⟨(0 : Fin 1), trivial⟩ : (diskNodeAfter.{w}).inputs.Nonempty)).trans
      (arcAt_diskNodeAfter b')
  exact ⟨(h₀ b₀ b₁).symm.trans ((key diskNode).trans (h₀ c₀ c₁)),
    (h₁ b₀ b₁).symm.trans ((key diskNodeAfter).trans (h₁ c₀ c₁))⟩

/-- **Every morphism over the identities is that of a double coset relation.** -/
theorem exists_eq_cosetHom (f : ChainPoint.Hom (loopPoint x g) (loopPoint x g'))
    (ho : f.operation = 𝟙 _) (hm : f.map = 𝟙 R) :
    ∃ (b₀ b₁ : Arc.{u, w} (G := G) x) (hb : arcLoop b₀ * g' = g * arcLoop b₁), f = cosetHom hb := by
  obtain ⟨o, φ, hp, t, nat⟩ := f
  dsimp only at ho hm
  subst ho hm
  have ht : ∀ n : ChainNode oneStep.{w},
      ∃ a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G,
        t n = nodeMap g g' hp n a := fun n =>
    (exists_eq_translateMap _ (t n)).imp fun _ h => SchemeTorsor.MapOver.ext h
  choose a ha using ht
  obtain rfl : t = fun n => nodeMap g g' hp n (a n) := funext ha
  have key : ∀ {n n' : ChainNode oneStep.{w}} (h : n ≤ n'),
      (functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a n) * transition g' n n' =
        transition g n n' * a n' := fun {n n'} h =>
    (naturality_iff g g' hp h (a n) (a n')).1 (nat h)
  have same : ∀ {n n' : ChainNode oneStep.{w}} (h : n ≤ n'), n.inputs = n'.inputs →
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a n = a n' := by
    intro n n' h e
    simpa only [transition_eq_one g' e, transition_eq_one g e, mul_one, one_mul] using key h
  have hb : arcLoop (a diskNode) * g' = g * arcLoop (a diskNodeAfter) := by
    have h₁ := key (offNode_le (n := offNodeAfter) subset_rfl)
    rw [transition_off g, transition_off g', ← same diskNodeAfter_le rfl] at h₁
    refine (congrArg (· * g') ?_).trans h₁
    refine Eq.trans ?_ ((congrArg (· ≫ a offNode) (ChainPoint.Sanity.functionsTestHom_eq_id
      (D := offNode.{w}.disc fun _ => x) _ rfl)).trans (Category.id_comp _)).symm
    exact same diskNode_le rfl
  have hn : ∀ n, intertwiner (a diskNode) (a diskNodeAfter) n = a n := by
    intro n
    unfold intertwiner
    split_ifs with h
    · have e : n.inputs = Set.univ := Set.eq_univ_of_forall fun i =>
        Subsingleton.elim (α := Fin 1) h.some i ▸ h.some_mem
      exact same (n := diskNodeAfter)
        ⟨Set.subset_univ _, fun _ h => h.elim, fun _ h => absurd (by rw [e]; rfl) h⟩ e.symm
    · have e : n.inputs = ∅ := Set.not_nonempty_iff_eq_empty.1 h
      exact same (n := diskNode)
        ⟨Set.subset_univ _, fun _ h => h.elim, fun _ h => absurd (by rw [e]; rfl) h⟩ e.symm
  have e : ∀ (c : ∀ n : ChainNode oneStep.{w},
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G) (_ : c = a) nat',
      (⟨𝟙 _, 𝟙 R, hp, fun n => nodeMap g g' hp n (a n), nat⟩ :
        ChainPoint.Hom (loopPoint x g) (loopPoint x g')) =
        ⟨𝟙 _, 𝟙 R, hp, fun n => nodeMap g g' hp n (c n), nat'⟩ := by
    rintro _ rfl _
    rfl
  exact ⟨a diskNode, a diskNodeAfter, hb, e _ (funext hn) _⟩

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Elements at the nodes around the point that undo the transitions of a loop extend it over the
disc. -/
theorem exists_eq_arcLoop (g : Loop.{u, w} (G := G) x)
    (a : ∀ n : ChainNode oneStep.{w},
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G)
    (h : ∀ {n n' : ChainNode oneStep.{w}} (h : n ≤ n'), n'.support.Nonempty →
      (functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ a n) * transition g n n' =
        a n') : ∃ b : Arc.{u, w} (G := G) x, g = arcLoop b := by
  have same : ∀ {n n' : ChainNode oneStep.{w}} (le : n ≤ n'), n'.support.Nonempty →
      n.inputs = n'.inputs →
        functionsTestHom X (ChainNode.discHom (disjoint_point x) le) ≫ a n = a n' := by
    intro n n' le hn e
    simpa only [transition_eq_one g e, mul_one] using h le hn
  have hs : (offNode.{w}).support.Nonempty := ⟨(0 : Fin 1), trivial⟩
  have h₁ := h (offNode_le (n := offNodeAfter) subset_rfl) hs
  rw [transition_off g, ← same diskNodeAfter_le hs rfl] at h₁
  have h₂ : arcLoop (a diskNode) * g = arcLoop (a diskNodeAfter) := by
    refine (congrArg (· * g) ?_).trans h₁
    refine Eq.trans ?_ ((congrArg (· ≫ a offNode) (ChainPoint.Sanity.functionsTestHom_eq_id
      (D := offNode.{w}.disc fun _ => x) _ rfl)).trans (Category.id_comp _)).symm
    exact same diskNode_le hs rfl
  have key : ∀ b₀ b₁ : Arc.{u, w} (G := G) x, arcLoop b₀ * g = arcLoop b₁ →
      ∃ b : Arc.{u, w} (G := G) x, g = arcLoop b := fun b₀ b₁ e => ⟨b₀⁻¹ * b₁, by
    rw [arcLoop, MonObj.comp_mul, GrpObj.comp_inv]
    exact eq_inv_mul_iff_mul_eq.2 e⟩
  exact key (a diskNode) (a diskNodeAfter) h₂

/-- A map of the colour with one label to itself is the identity when it forgets nothing. -/
theorem eq_id_of_index (h : (oneStep.{w}).src ⟶ (oneStep.{w}).src)
    (h₀ : h.index (0 : Fin 1) = some (0 : Fin 1)) : h = 𝟙 _ := by
  refine FactorisationOperad.Hom.ext_of (funext fun (a : Fin 1) => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j (a a' : Fin 1) => ?_
  · obtain rfl := Subsingleton.elim a 0
    exact h₀
  · obtain rfl := Subsingleton.elim a a'
    exact iff_of_false (h.before_irrefl b j a) id

/-- The colour with one label is a part of itself in one way. -/
theorem eq_id_oneStep (f : oneStep.{w} ⟶ oneStep) : f = 𝟙 _ := by
  have h₁ : f.post.index (0 : Fin 1) = some (0 : Fin 1) := f.map_root
  have h₂ : f.pre.index (0 : Fin 1) = some (0 : Fin 1) := by
    have e : (f.pre ≫ 𝟙 _ ≫ f.post).index (0 : Fin 1) = some (0 : Fin 1) :=
      congrArg (fun h : (oneStep.{w}).src ⟶ (oneStep.{w}).src => h.index (0 : Fin 1)) f.fac
    obtain ⟨b, hb, -⟩ := FactorisationOperad.exists_of_comp_eq_some e
    exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) b 0))
  exact InfinityCat.Operation.Hom.ext (eq_id_of_index _ h₂) (eq_id_of_index _ h₁)

end SatakeTheory

end
