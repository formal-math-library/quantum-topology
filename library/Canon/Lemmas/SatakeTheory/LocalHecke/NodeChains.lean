import Canon.ClassicalLanglands.TorsorMap

/-!
# Bundles on a preordered family of bases from bundles at three nodes

Let the bases of a preordered set of nodes restrict along its relations.  When every node is a
restriction of one of two nodes, and of a third when it is one of both, two bundles at the two nodes
with one at the third that restricts to both are those of a compatible family of bundles at all
nodes.  The nodes of chains of modifications with one step are such, on discs and on the curve.

## Main results

* `SatakeTheory.LocalHecke.exists_chain_of_nodes`: the family.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory.LocalHecke

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {N : Type v} [Preorder N] {U : N → Over B}
  {d : ∀ {n n' : N}, n ≤ n' → (U n' ⟶ U n)} (hd : ∀ n, d (le_refl n) = 𝟙 (U n))
  (hdd : ∀ {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n''), d h' ≫ d h = d (h.trans h'))
  {n₀ n₁ m : N} (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m) (hcover : ∀ n, n₀ ≤ n ∨ n₁ ≤ n)
  (hboth : ∀ n, n₀ ≤ n → n₁ ≤ n → m ≤ n) {E₀ : SchemeTorsor G (U n₀)} {E₁ : SchemeTorsor G (U n₁)}
  {E : SchemeTorsor G (U m)} (a₀ : SchemeTorsor.MapOver (d h₀) E E₀)
  (a₁ : SchemeTorsor.MapOver (d h₁) E E₁)

/-- A bundle at a node with maps to those at the nodes that restrict to it, compatibly. -/
structure NodeBundle (n : N) where
  /-- The bundle. -/
  tot : SchemeTorsor G (U n)
  /-- Its map to the bundle at the first node. -/
  fst (h : n₀ ≤ n) : SchemeTorsor.MapOver (d h) tot E₀
  /-- Its map to the bundle at the second node. -/
  snd (h : n₁ ≤ n) : SchemeTorsor.MapOver (d h) tot E₁
  exists_both (h₀' : n₀ ≤ n) (h₁' : n₁ ≤ n) (h : m ≤ n) :
    ∃ e : SchemeTorsor.MapOver (d h) tot E,
      e.hom ≫ a₀.hom = (fst h₀').hom ∧ e.hom ≫ a₁.hom = (snd h₁').hom

include hdd hcover hboth in
/-- There is such a bundle at every node. -/
theorem nonempty_nodeBundle (n : N) : Nonempty (NodeBundle h₀ h₁ a₀ a₁ n) := by
  by_cases h : n₀ ≤ n
  · let e := SchemeTorsor.MapOver.ofPullback E₀ (d h)
    exact ⟨⟨E₀.pullback (d h), fun _ => e,
      fun h' => (a₀.lift e (d (hboth n h h')) (hdd _ _)).compOver a₁ (hdd _ _),
      fun _ h' _ => ⟨a₀.lift e (d (hboth n h h')) (hdd _ _),
        SchemeTorsor.MapOver.lift_hom_fst _ _ _ _, rfl⟩⟩⟩
  · have h' := (hcover n).resolve_left h
    exact ⟨⟨E₁.pullback (d h'), fun h'' => absurd h'' h,
      fun _ => SchemeTorsor.MapOver.ofPullback E₁ (d h'), fun h'' => absurd h'' h⟩⟩

variable {h₀ h₁ a₀ a₁}

/-- A map between such bundles that keeps their maps. -/
def NodeBundle.Keeps {n n' : N} (A : NodeBundle h₀ h₁ a₀ a₁ n) (A' : NodeBundle h₀ h₁ a₀ a₁ n')
    (h : n ≤ n') (r : SchemeTorsor.MapOver (d h) A'.tot A.tot) : Prop :=
  (∀ g : n₀ ≤ n, r.hom ≫ (A.fst g).hom = (A'.fst (g.trans h)).hom) ∧
    ∀ g : n₁ ≤ n, r.hom ≫ (A.snd g).hom = (A'.snd (g.trans h)).hom

include hdd hcover hboth in
/-- There is exactly one keeping map along every restriction. -/
theorem NodeBundle.existsUnique_keeps {n n' : N} (A : NodeBundle h₀ h₁ a₀ a₁ n)
    (A' : NodeBundle h₀ h₁ a₀ a₁ n') (h : n ≤ n') : ∃! r, A.Keeps A' h r := by
  refine existsUnique_of_exists_of_unique ?_ fun r r' hr hr' => (hcover n).elim
    (fun g => SchemeTorsor.MapOver.hom_ext_of_comp _ ((hr.1 g).trans (hr'.1 g).symm))
    fun g => SchemeTorsor.MapOver.hom_ext_of_comp _ ((hr.2 g).trans (hr'.2 g).symm)
  by_cases g : n₀ ≤ n
  · let r := (A.fst g).lift (A'.fst (g.trans h)) (d h) (hdd _ _)
    have hr := SchemeTorsor.MapOver.lift_hom_fst (A.fst g) (A'.fst (g.trans h)) (d h) (hdd _ _)
    refine ⟨r, fun _ => hr, fun g' => ?_⟩
    obtain ⟨e, he₀, he₁⟩ := A.exists_both g g' (hboth n g g')
    obtain ⟨e', he₀', he₁'⟩ := A'.exists_both (g.trans h) (g'.trans h) ((hboth n g g').trans h)
    have key : r.compOver e (hdd _ _) = e' := a₀.hom_ext_of_comp (by
      change (r.hom ≫ e.hom) ≫ a₀.hom = e'.hom ≫ a₀.hom
      rw [Category.assoc, he₀, he₀']
      exact hr)
    rw [← he₁, ← he₁', ← key]
    exact (Category.assoc _ _ _).symm
  · have g' := (hcover n).resolve_left g
    exact ⟨(A.snd g').lift (A'.snd (g'.trans h)) (d h) (hdd _ _), fun h' => absurd h' g,
      fun _ => SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩

variable (h₀ h₁ a₀ a₁)

include hd hdd hcover hboth in
/-- **Bundles at three nodes are those of a compatible family.** -/
theorem exists_chain_of_nodes :
    ∃ (T : ∀ n, SchemeTorsor G (U n))
      (r : ∀ {n n' : N} (h : n ≤ n'), SchemeTorsor.MapOver (d h) (T n') (T n))
      (_ : ∀ n, (r (le_refl n)).hom = 𝟙 _)
      (_ : ∀ {n n' n'' : N} (h : n ≤ n') (h' : n' ≤ n''),
        (r h').hom ≫ (r h).hom = (r (h.trans h')).hom)
      (e₀ : T n₀ ≅ E₀) (e₁ : T n₁ ≅ E₁) (e : T m ≅ E),
      e.hom.hom ≫ a₀.hom = (r h₀).hom ≫ e₀.hom.hom ∧
        e.hom.hom ≫ a₁.hom = (r h₁).hom ≫ e₁.hom.hom := by
  let A := fun n => (nonempty_nodeBundle hdd h₀ h₁ hcover hboth a₀ a₁ n).some
  choose r hr hu using fun (n n' : N) (h : n ≤ n') =>
    (A n).existsUnique_keeps hdd hcover hboth (A n') h
  obtain ⟨e, he₀, he₁⟩ := (A m).exists_both h₀ h₁ le_rfl
  refine ⟨fun n => (A n).tot, fun {n n'} h => r n n' h, fun n => ?_, fun {n n' n''} h h' => ?_,
    ((A n₀).fst le_rfl).toIso (hd _), ((A n₁).snd le_rfl).toIso (hd _), e.toIso (hd _), ?_, ?_⟩
  · exact congrArg SchemeTorsor.MapOver.hom (hu n n le_rfl (.idMap _ (hd n))
      ⟨fun _ => Category.id_comp _, fun _ => Category.id_comp _⟩).symm
  · exact congrArg SchemeTorsor.MapOver.hom (hu n n'' (h.trans h')
      ((r n' n'' h').compOver (r n n' h) (hdd h h'))
      ⟨fun g => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((hr n n' h).1 g)).trans
          ((hr n' n'' h').1 (g.trans h))),
        fun g => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((hr n n' h).2 g)).trans
          ((hr n' n'' h').2 (g.trans h)))⟩)
  · rw [SchemeTorsor.MapOver.toIso_hom_hom, SchemeTorsor.MapOver.toIso_hom_hom]
    exact he₀.trans ((hr n₀ m h₀).1 le_rfl).symm
  · rw [SchemeTorsor.MapOver.toIso_hom_hom, SchemeTorsor.MapOver.toIso_hom_hom]
    exact he₁.trans ((hr n₁ m h₁).2 le_rfl).symm

end SatakeTheory.LocalHecke

end
