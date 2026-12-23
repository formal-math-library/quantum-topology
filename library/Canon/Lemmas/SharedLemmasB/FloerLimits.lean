/-
The direct limit and the compatible families of the Floer groups of a based manifold.
-/
import Canon.StatementNotions.FloerLimit

/-!
# The two forms of the Floer homology of a based manifold

The Floer groups of the diagrams of a based manifold are put together as a direct limit along steps,
or as the families that respect the composites of edges.  Steps and edges differ in one point: a
step changes the complex structure through regular choices, an edge deforms it by any family.

By naturality the maps of the steps form a transitive system.  If deformations have the maps of this
system and changes through regular choices are composites of edges, the two forms agree: a family
goes to the class of each of its members.

## Main results

* `SharedLemmasB.FloerLimits.exists_equiv`
-/

open FloerAnalysis HeegaardFloer StatementNotions

open scoped Polynomial DirectSum

noncomputable section

namespace SharedLemmasB.FloerLimits

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- In a transitive system the isomorphism back is the inverse. -/
theorem symm_eq (hΦ : IsTransitiveSystem Φ) (n n' : FloerVertex X f s) :
    (Φ n n').symm = Φ n' n := by
  refine LinearEquiv.ext fun v => (Φ n n').injective ?_
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, hΦ.2, hΦ.1, LinearEquiv.refl_apply]

/-- The composites of edges are isomorphisms of the system of the steps, if deformations are. -/
theorem eq_of_isMoveComposite (hΦ : IsTransitiveSystem Φ)
    (hs : ∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap)
    (hd : ∀ n n' m, IsDeformationMap f s n.diagram n.path n'.diagram n'.path m →
      m = (Φ n n').toLinearMap) {n n' : FloerVertex X f s}
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (h : IsMoveComposite n n' m) : m = Φ n n' := by
  induction h with
  | refl n => exact (hΦ.1 n).symm
  | trans _ _ ih ih' => rw [ih, ih', hΦ.2]
  | move μ m hm =>
    refine LinearEquiv.toLinearMap_injective ?_
    cases μ with
    | tautological _ _ φ hφ _ => exact hs _ _ _ (.diffeomorphism φ hφ _ hm)
    | continuation _ J hP => exact hs _ _ _ (.continuation (hJ := hP) _ hm)
    | deformation _ _ _ => exact hd _ _ _ hm
    | upper _ _ σ => exact hs _ _ _ (.upper σ _ hm)
    | lower _ _ σ => exact hs _ _ _ (.lower σ _ hm)
    | stabilisation _ _ K ha hK ε J' stretched long =>
      exact hs _ _ _ (.stabilisation K ha hK ε J' stretched long _ hm)
    | destabilisation _ _ K ha hK ε J' stretched long =>
      obtain ⟨e, he, hm⟩ := hm
      rw [hm]
      exact hs _ _ _ (.symm e (.stabilisation K ha hK ε J' stretched long _ he))

/-- A step that is no change through regular choices is an edge, with the same maps, or an edge
backwards. -/
theorem apply_eq_of_isStepMap (hΦ : IsTransitiveSystem Φ)
    (hs : ∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap)
    (hp : ∀ n n' : FloerVertex X f s,
      AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path →
        IsMoveComposite n n' (Φ n n'))
    (x : floerModule f s) {n n' : FloerVertex X f s}
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (h : IsStepMap n n' m) :
    Φ n n' (x.1 n) = x.1 n' := by
  have key : ∀ {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
      (μ : ElementaryMove n n'), IsStepMap n n' m → μ.IsMap m → Φ n n' (x.1 n) = x.1 n' := by
    intro n n' m μ h hm
    exact x.2 n n' _ (.move μ _ (hs n n' m h ▸ hm))
  induction h with
  | @diffeomorphism n n' d hd m hm =>
    have hi : n.IsImage d n' := hm.2.imp fun _ h => h.1
    exact key (.tautological _ _ d hd hi) (.diffeomorphism d hd m hm) hm
  | @continuation _ J hJ m hm => exact key (.continuation _ J hJ) (.continuation m hm) hm
  | perturbation hp' => exact x.2 _ _ _ (hp _ _ hp')
  | upper σ m hm => exact key (.upper _ _ σ) (.upper σ m hm) hm
  | lower σ m hm => exact key (.lower _ _ σ) (.lower σ m hm) hm
  | stabilisation K ha hK ε J' stretched long m hm =>
    exact key (.stabilisation _ _ K ha hK ε J' stretched long)
      (.stabilisation K ha hK ε J' stretched long m hm) hm
  | @symm n n' m _ ih => rw [← symm_eq hΦ, ← ih, LinearEquiv.symm_apply_apply]

/-- **The two forms agree.**  Let `Φ` be the transitive system of naturality: the steps have no
other maps and join all vertices.  If deformations have no other maps either, and the map of a
change through regular choices is a composite of edges, then the compatible families and the direct
limit are isomorphic, a family going to the class of each of its members. -/
theorem exists_equiv (hΦ : IsTransitiveSystem Φ)
    (hs : ∀ n n' m, IsStepMap n n' m → m = (Φ n n').toLinearMap)
    (hc : ∀ n n' : FloerVertex X f s,
      Relation.ReflTransGen (fun a b => ∃ m, IsStepMap a b m) n n')
    (hd : ∀ n n' m, IsDeformationMap f s n.diagram n.path n'.diagram n'.path m →
      m = (Φ n n').toLinearMap)
    (hp : ∀ n n' : FloerVertex X f s,
      AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path →
        IsMoveComposite n n' (Φ n n')) :
    ∃ e : floerModule f s ≃ₗ[(ZMod 2)[X]] FloerLimit X f s,
      ∀ x n, e x = FloerLimit.of n (x.1 n) := by
  classical
  have hmem : ∀ (x : floerModule f s) (n n' : FloerVertex X f s), Φ n n' (x.1 n) = x.1 n' := by
    intro x n n'
    induction hc n n' with
    | refl => rw [hΦ.1, LinearEquiv.refl_apply]
    | @tail b c _ h ih =>
      obtain ⟨m, hm⟩ := h
      rw [← apply_eq_of_isStepMap hΦ hs hp x hm, ← ih, ← hΦ.2 n b c, LinearEquiv.trans_apply]
  have hof : ∀ (n n' : FloerVertex X f s) (v : n.floerGroup),
      FloerLimit.of n' (Φ n n' v) = FloerLimit.of n v := by
    intro n n' v
    induction hc n n' with
    | refl => rw [hΦ.1, LinearEquiv.refl_apply]
    | @tail b c _ h ih =>
      obtain ⟨m, hm⟩ := h
      have hm' := hs b c m hm
      subst hm'
      rw [← ih, ← hΦ.2 n b c, LinearEquiv.trans_apply]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, c, _, _, hm, rfl⟩)
  -- the families that a class of the limit comes from
  let G : (⨁ n : FloerVertex X f s, n.floerGroup) →ₗ[(ZMod 2)[X]] floerModule f s :=
    DirectSum.toModule _ _ _ fun n =>
      (LinearMap.pi fun k => (Φ n k).toLinearMap).codRestrict _ fun v k k' m hm => by
        rw [eq_of_isMoveComposite hΦ hs hd hm]
        exact LinearEquiv.congr_fun (hΦ.2 n k k') v
  have hG : ∀ n v k, (G (DirectSum.lof (ZMod 2)[X] _ (fun n : FloerVertex X f s => n.floerGroup)
      n v)).1 k = Φ n k v := fun n v k => by
    rw [DirectSum.toModule_lof]
    rfl
  let a : FloerLimit X f s →ₗ[(ZMod 2)[X]] floerModule f s :=
    Submodule.liftQ _ G <| Submodule.span_le.2 <| by
      rintro _ ⟨n, n', m, v, hm, rfl⟩
      refine (map_sub G _ _).trans (sub_eq_zero.2 (Subtype.ext (funext fun k => ?_)))
      have hm' := hs n n' m hm
      subst hm'
      exact (hG n' _ k).trans ((LinearEquiv.congr_fun (hΦ.2 n n' k) v).trans (hG n v k).symm)
  have ha : ∀ n v k, (a (FloerLimit.of n v)).1 k = Φ n k v := hG
  rcases isEmpty_or_nonempty (FloerVertex X f s) with hn | ⟨⟨n⟩⟩
  · have h₁ : Subsingleton (FloerLimit X f s) := (Submodule.mkQ_surjective _).subsingleton
    have h₂ : Subsingleton (floerModule f s) := ⟨fun x y => Subtype.ext (funext fun n => hn.elim n)⟩
    exact ⟨0, fun x n => hn.elim n⟩
  · refine ⟨.ofLinearMap (FloerLimit.of n ∘ₗ LinearMap.proj n ∘ₗ (floerModule f s).subtype) a
      (Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun k => LinearMap.ext fun v => ?_))
      (LinearMap.ext fun x => Subtype.ext (funext fun k => ?_)), fun x k => ?_⟩
    · exact (congrArg (FloerLimit.of n) (ha k v n)).trans (hof k n v)
    · exact (ha n (x.1 n) k).trans (hmem x n k)
    · exact (hof n k (x.1 n)).symm.trans (congrArg _ (hmem x n k))

end SharedLemmasB.FloerLimits
