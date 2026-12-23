import Canon.Lemmas.Quasicategory.NerveCube

/-!
# Functions between nerves of preorders and their excisive functors

The simplicial set of maps from `N(P)` to `N(Q)` is the nerve of the monotone maps `P →o Q`.  In a
simplicial set isomorphic to the nerve of a preorder a reflection into a class of vertices is a
least member of the class above the given vertex.  So the excisive maps of nerves and the reduced
ones are computed from the maps of elements.

## Main results

* `SSet.NerveFunction.funIso`: `Fun(N(P), N(Q)) ≅ N(P →o Q)`.
* `SSet.NerveFunction.isReflection_iff`: reflections as least upper members.
* `SSet.NerveFunction.isNExcisive_iff`: a map of nerves is `n`-excisive exactly when it is
  constant, up to the preorder, on comparable elements.
* `SSet.NerveFunction.isNReduced_iff`: a map out of the nerve of a preorder with a greatest element
  is `n`-reduced exactly when its value there is a greatest element.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace SSet

namespace NerveFunction

open InitialVertex NerveLimit NerveCube

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The monotone map of elements of a vertex of the function complex of two nerves. -/
noncomputable def toOrderHom (v : ((ihom (nerve P)).obj (nerve Q)) _⦋0⦌) : P →o Q :=
  ⟨value (homOfVertex v), value_monotone _⟩

lemma nerveEquiv_evalAt (v : ((ihom (nerve P)).obj (nerve Q)) _⦋0⦌) (a : P) :
    nerveEquiv ((evalAt (nerve Q) (nerveEquiv.symm a)).app _ v) = toOrderHom v a := by
  exact congrArg nerveEquiv ((NerveLimit.evalAt_app _ _).trans (homOfVertex_app v _).symm)

/-- The map from the function complex of two nerves to the nerve of the monotone maps. -/
noncomputable def funHom : (ihom (nerve P)).obj (nerve Q) ⟶ nerve (P →o Q) where
  app m := ↾fun σ ↦ Monotone.functor (f := fun i ↦ toOrderHom
      (((ihom (nerve P)).obj (nerve Q)).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ))
    (fun i j hij a ↦ by
      have h := ((evalAt (nerve Q) (nerveEquiv.symm a)).app m σ).monotone hij
      have hi := obj_app (evalAt (nerve Q) (nerveEquiv.symm a)) σ i
      have hj := obj_app (evalAt (nerve Q) (nerveEquiv.symm a)) σ j
      rw [nerveEquiv_evalAt] at hi hj
      exact hi.symm.le.trans (h.trans hj.le))
  naturality m m' θ := by
    ext σ i a
    exact congrArg (fun v ↦ toOrderHom v a) ((Functor.map_comp_apply _ _ _ _).symm)

lemma nerveEquiv_funHom (v : ((ihom (nerve P)).obj (nerve Q)) _⦋0⦌) :
    nerveEquiv (funHom.app _ v) = toOrderHom v := by
  refine congrArg toOrderHom ((congrArg
    (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((ihom (nerve P)).obj (nerve Q)).map θ.op v) (?_ : _ = 𝟙 _)).trans
      (((ihom (nerve P)).obj (nerve Q)).map_id_apply (op ⦋0⦌) v))
  ext j : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Evaluation of monotone maps, on nerves. -/
def evalNerve : nerve P ⊗ nerve (P →o Q) ⟶ nerve Q where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ x.2.obj i (x.1.obj i))
    fun i _ h ↦ ((x.2.obj i).monotone (x.1.monotone h)).trans (x.2.monotone h _)
  naturality _ _ _ := rfl

/-- The map from the nerve of the monotone maps to the function complex of two nerves. -/
noncomputable def funInv : nerve (P →o Q) ⟶ (ihom (nerve P)).obj (nerve Q) :=
  curry evalNerve

lemma toOrderHom_funInv (f : (nerve (P →o Q)) _⦋0⦌) :
    toOrderHom (funInv.app _ f) = nerveEquiv f := by
  ext a
  exact congrArg nerveEquiv ((homOfVertex_app _ _).trans (ev_curry evalNerve _ f))

/-- The function complex of two nerves of preorders is separated by vertices. -/
lemma vertexSeparated_fun : VertexSeparated ((ihom (nerve P)).obj (nerve Q)) := fun A F G h ↦ by
  apply uncurry_injective
  refine vertexSeparated_nerve Q _ _ fun z ↦ ?_
  obtain ⟨a, t⟩ := z
  rw [uncurry_eq, uncurry_eq]
  exact congrArg (fun s ↦ ((ihom.ev (nerve P)).app (nerve Q)).app (op ⦋0⦌) (a, s)) (h t)

lemma toOrderHom_injective : Function.Injective (toOrderHom (P := P) (Q := Q)) := fun v w h ↦ by
  have h' : homOfVertex v = homOfVertex w := by
    rw [eq_nerveMap (homOfVertex v), eq_nerveMap (homOfVertex w)]
    have hv : value (homOfVertex v) = value (homOfVertex w) := congrArg DFunLike.coe h
    simp only [hv]
  simp only [homOfVertex] at h'
  have h2 : uncurry (yonedaEquiv.symm v) = uncurry (yonedaEquiv.symm w) := by
    have : IsIso (lift (𝟙 (nerve P)) (stdSimplex.isTerminalObj₀.from (nerve P))) :=
      ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
    exact (cancel_epi _).1 h'
  exact yonedaEquiv.symm.injective (uncurry_injective h2)

/-- The function complex of two nerves of preorders is the nerve of the monotone maps. -/
noncomputable def funIso : (ihom (nerve P)).obj (nerve Q) ≅ nerve (P →o Q) where
  hom := funHom
  inv := funInv
  hom_inv_id := vertexSeparated_fun _ _ fun v ↦
    toOrderHom_injective ((toOrderHom_funInv _).trans (nerveEquiv_funHom v))
  inv_hom_id := nerve_hom_ext_of_vertices fun f ↦
    nerveEquiv.injective ((nerveEquiv_funHom _).trans (toOrderHom_funInv f))

section Transport

variable {X : SSet.{u}} {M : Type u} [Preorder M] (e : X ≅ nerve M) {K : SSet.{u}}

include e in
lemma vertexSeparated_of_iso : VertexSeparated X :=
  (vertexSeparated_nerve M).of_mono e.hom

/-- The apex of a cocone lies above the vertices of the diagram, in the order of the nerve. -/
lemma le_apex (q : K ⟶ X) (w : (coconeSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    nerveEquiv (e.hom.app _ (q.app _ k)) ≤ nerveEquiv (e.hom.app _ (coconeApex w)) := by
  let g : ((ihom Δ[1]).obj X) _⦋0⦌ :=
    ((ihom.ev K).app ((ihom Δ[1]).obj X)).app _ (k,
      (pullback.fst _ _ : coconeSpace q ⟶ _).app _ w)
  have h := arrow_le (((ihom Δ[1]).map e.hom).app _ g)
  rw [ev_ihom_map, ev_ihom_map] at h
  have h0 : ((ihom.ev Δ[1]).app X).app _ (V 0, g) = q.app _ k := ChainColimit.ev₂_legs_zero q w k
  have h1 : ((ihom.ev Δ[1]).app X).app _ (V 1, g) = coconeApex w :=
    ChainColimit.ev₂_legs_one q w k
  rwa [h0, h1] at h

lemma inv_app_hom_app (v : X _⦋0⦌) : e.inv.app _ (e.hom.app _ v) = v :=
  congrArg (fun f : X ⟶ X ↦ f.app (op ⦋0⦌) v) e.hom_inv_id

lemma hom_app_inv_app (v : (nerve M) _⦋0⦌) : e.hom.app _ (e.inv.app _ v) = v :=
  congrArg (fun f : nerve M ⟶ nerve M ↦ f.app (op ⦋0⦌) v) e.inv_hom_id

lemma coconePull_legs (q : K ⟶ X) (i : Fin 2) (k : K _⦋0⦌)
    (y : (coconeSpace (q ≫ e.hom)) _⦋0⦌) :
    ev₂ ((pullback.fst _ _ : coconeSpace (q ≫ e.hom) ⟶ _) ≫
      (ihom K).map ((ihom Δ[1]).map e.inv)) (V i) k y =
        e.inv.app _ (ev₂ (pullback.fst _ _ : coconeSpace (q ≫ e.hom) ⟶ _) (V i) k y) :=
  (congrArg (fun z ↦ ((ihom.ev Δ[1]).app X).app (op ⦋0⦌) (V i, z))
    (ev_ihom_map K ((ihom Δ[1]).map e.inv) k _)).trans (ev_ihom_map Δ[1] e.inv _ _)

lemma coconePull_condition (q : K ⟶ X) :
    ((pullback.fst _ _ : coconeSpace (q ≫ e.hom) ⟶ _) ≫ (ihom K).map ((ihom Δ[1]).map e.inv)) ≫
        lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      ((pullback.snd _ _ : coconeSpace (q ≫ e.hom) ⟶ _) ≫ e.inv) ≫
        lift (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))
          (curry (snd K X ≫ X.toEHomStdSimplexZero)) := by
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).symm
    refine (vertexSeparated_of_iso e).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ _ 0 p k y).trans ((coconePull_legs e q 0 k y).trans ?_)
    refine Eq.trans ?_ (ev₂_const_diagramVertex q p k _).symm
    exact (congrArg (e.inv.app _) (ChainColimit.ev₂_legs_zero (q ≫ e.hom) y k)).trans
      (inv_app_hom_app e _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm
    refine (vertexSeparated_of_iso e).hom_ext_ihom_ihom fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ _ 1 p k y).trans ((coconePull_legs e q 1 k y).trans ?_)
    refine Eq.trans ?_ (ev₂_curry_snd_toEHom K _ p k _).symm
    exact congrArg (e.inv.app _) (ChainColimit.ev₂_legs_one (q ≫ e.hom) y k)

/-- The cocones under the image of a diagram in the nerve give cocones under the diagram. -/
noncomputable def coconePull (q : K ⟶ X) : coconeSpace (q ≫ e.hom) ⟶ coconeSpace q :=
  pullback.lift (pullback.fst _ _ ≫ (ihom K).map ((ihom Δ[1]).map e.inv))
    (pullback.snd _ _ ≫ e.inv) (coconePull_condition e q)

/-- A family of cocones under `q` with prescribed apexes above the diagram. -/
lemma exists_coconeFamily {Y : SSet.{u}} (q : K ⟶ X) (a : Y ⟶ nerve M)
    (ha : ∀ (y : Y _⦋0⦌) (k : K _⦋0⦌),
      nerveEquiv (e.hom.app _ (q.app _ k)) ≤ nerveEquiv (a.app _ y)) :
    ∃ l : Y ⟶ coconeSpace q, l ≫ pullback.snd _ _ = a ≫ e.inv := by
  refine ⟨coconeLift (q ≫ e.hom) a ha ≫ coconePull e q, ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ e.inv) (coconeLift_snd (q ≫ e.hom) a ha)

/-- The vertices above the vertices of a diagram are apexes of cocones under it. -/
lemma exists_apex_eq (q : K ⟶ X) (x : X _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, nerveEquiv (e.hom.app _ (q.app _ k)) ≤ nerveEquiv (e.hom.app _ x)) :
    ∃ w : (coconeSpace q) _⦋0⦌, coconeApex w = x := by
  obtain ⟨l, hl⟩ := exists_coconeFamily e q (Y := Δ[0]) (const (e.hom.app _ x)) fun y k ↦ by
    rw [InitialVertex.const_app_zero]
    exact h k
  refine ⟨l.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ X ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hl
  refine this.trans ?_
  exact (congrArg (e.inv.app _) (InitialVertex.const_app_zero _ _)).trans (inv_app_hom_app e x)

/-- In a simplicial set isomorphic to the nerve of a preorder, the terminal vertices are the
greatest elements. -/
lemma isHomTerminal_iff (v : X _⦋0⦌) :
    IsHomTerminal X v ↔ ∀ m : M, m ≤ nerveEquiv (e.hom.app _ v) := by
  constructor
  · intro h m
    obtain ⟨z⟩ := nonempty_hom_of_trivialFibrations_toUnit (h (e.inv.app _ (nerveEquiv.symm m)))
    obtain ⟨d⟩ := nonempty_edge_of_homSpace _ _ _ z
    have hd := edge_le (d.map e.hom)
    exact ((congrArg nerveEquiv (hom_app_inv_app e _)).trans
      (Equiv.apply_symm_apply _ m)).ge.trans hd
  · intro h w
    refine (vertexSeparated_of_iso e).trivialFibrations_toUnit_homSpace
      (edgeMap (h (nerveEquiv (e.hom.app _ w))) ≫ e.inv) ?_ ?_
    · exact (congrArg (e.inv.app _) ((edgeMap_zero _).trans (Equiv.symm_apply_apply _ _))).trans
        (inv_app_hom_app e w)
    · exact (congrArg (e.inv.app _) ((edgeMap_one _).trans (Equiv.symm_apply_apply _ _))).trans
        (inv_app_hom_app e v)

/-- In a simplicial set isomorphic to the nerve of a preorder, a cocone at `x` is a reflection
into `S` exactly when its apex is a least member of `S` above `x`. -/
theorem isReflection_iff (S : X _⦋0⦌ → Prop) {x : X _⦋0⦌}
    (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c ↔ S (coconeApex c) ∧ ∀ y, S y →
      nerveEquiv (e.hom.app _ x) ≤ nerveEquiv (e.hom.app _ y) →
      nerveEquiv (e.hom.app _ (coconeApex c)) ≤ nerveEquiv (e.hom.app _ y) := by
  have hv : ∀ t : (Δ[0] : SSet.{u}) _⦋0⦌, (yonedaEquiv.symm x).app _ t = x :=
    InitialVertex.yonedaEquiv_symm_app x
  have hm : ∀ w : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌,
      w ∈ (fullSubcomplex _ fun d ↦ S (coconeApex d)).obj (op ⦋0⦌) ↔ S (coconeApex w) :=
    fun _ ↦ mem_fullSubcomplex_zero
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨(hm c).1 h, fun y hy hxy ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_apex_eq e (yonedaEquiv.symm x) y fun t ↦ by rwa [hv t]
    obtain ⟨z⟩ := nonempty_hom_of_trivialFibrations_toUnit
      (hi ⟨w, (hm w).2 (hw.symm ▸ hy)⟩)
    obtain ⟨d⟩ := nonempty_edge_of_homSpace _ _ _ z
    have hd := edge_le (d.map ((fullSubcomplex _ fun d ↦ S (coconeApex d)).ι ≫
      pullback.snd _ _ ≫ e.hom))
    exact hd.trans_eq (congrArg (fun v ↦ nerveEquiv (e.hom.app _ v)) hw)
  · rintro ⟨h, hle⟩
    refine ⟨(hm c).2 h, fun w ↦ ?_⟩
    have hsep := vertexSeparated_of_iso e
    have hxw : nerveEquiv (e.hom.app _ x) ≤ nerveEquiv (e.hom.app _ (coconeApex w.1)) := by
      simpa only [hv] using le_apex e _ w.1 (stdSimplex.obj₀Equiv.symm 0)
    have hcw := hle _ ((hm w.1).1 w.2) hxw
    obtain ⟨l, hl⟩ := exists_coconeFamily e (yonedaEquiv.symm x) (edgeMap hcw) fun t k ↦ by
      rw [hv k]
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · refine le_of_le_of_eq ?_ (congrArg nerveEquiv (edgeMap_zero hcw)).symm
        rw [Equiv.apply_symm_apply]
        simpa only [hv] using le_apex e _ c (stdSimplex.obj₀Equiv.symm 0)
      · refine le_of_le_of_eq ?_ (congrArg nerveEquiv (edgeMap_one hcw)).symm
        rwa [Equiv.apply_symm_apply]
    have hl' : ∀ t, coconeApex (l.app _ t) = e.inv.app _ ((edgeMap hcw).app _ t) := fun t ↦
      (congrArg (fun f ↦ f.app (op ⦋0⦌) t) hl).trans (NatTrans.comp_app_apply _ _ _ _)
    have hinv : ∀ v : X _⦋0⦌, e.inv.app (op ⦋0⦌)
        (nerveEquiv.symm (nerveEquiv (e.hom.app (op ⦋0⦌) v)) : (nerve M) _⦋0⦌) = v :=
      fun v ↦ (congrArg (e.inv.app _) (Equiv.symm_apply_apply _ _)).trans (inv_app_hom_app e v)
    have h0 : l.app _ (V 0) = c :=
      hsep.coconeApex_injective _ ((hl' _).trans (by rw [edgeMap_zero]; exact hinv _))
    have h1 : l.app _ (V 1) = w.1 :=
      hsep.coconeApex_injective _ ((hl' _).trans (by rw [edgeMap_one]; exact hinv _))
    have hmem : Subcomplex.range l ≤ fullSubcomplex _ fun d ↦ S (coconeApex d) := by
      rintro m _ ⟨s, rfl⟩ θ
      rw [← NatTrans.naturality_apply]
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map θ.op s)
      rw [← hi]
      fin_cases i
      · exact h0.symm ▸ h
      · exact h1.symm ▸ (hm w.1).1 w.2
    exact ((vertexSeparated_coconeSpace hsep _).of_mono
      (fullSubcomplex _ fun d ↦ S (coconeApex d)).ι).trivialFibrations_toUnit_homSpace
      (Subcomplex.lift l hmem) (Subtype.ext h0) (Subtype.ext h1)

end Transport

/-- A map of nerves of preorders is `n`-excisive exactly when it carries comparable elements to
equivalent ones. -/
theorem isNExcisive_iff (n : ℕ) (F : nerve P ⟶ nerve Q) :
    IsNExcisive n F ↔ ∀ a b : P, a ≤ b → value F b ≤ value F a := by
  classical
  constructor
  · intro h a b hab
    let f : ULift.{u} (Finset (Fin (n + 1))) →o P :=
      ⟨fun U ↦ if U.down = ∅ then a else b, fun U V hUV ↦ by
        show (if U.down = ∅ then a else b) ≤ if V.down = ∅ then a else b
        split_ifs with h₁ h₂ h₂
        exacts [le_rfl, hab, absurd (Finset.subset_empty.1 (h₂ ▸ (hUV : U.down ⊆ V.down))) h₁,
          le_rfl]⟩
    have hf : IsStronglyCocartesianCube (nerveMap f.monotone.functor) := by
      refine (isStronglyCocartesianCube_iff _).2 fun T ↦ ⟨?_, fun y hy ↦ ?_⟩
      · rintro _ ⟨U, ⟨hUT, -⟩, rfl⟩
        exact f.monotone hUT
      · rcases T.down.eq_empty_or_nonempty with hT | ⟨i, hi⟩
        · exact hy ⟨T, ⟨le_rfl, by simp [hT]⟩, rfl⟩
        · refine le_of_eq_of_le ?_ (hy ⟨⟨{i}⟩,
            ⟨ULift.down_le.1 (Finset.singleton_subset_iff.2 hi), by simp⟩, rfl⟩)
          show f T = f ⟨{i}⟩
          have hT : T.down ≠ ∅ := Finset.ne_empty_of_mem hi
          show (if T.down = ∅ then a else b) = if ({i} : Finset (Fin (n + 1))) = ∅ then a else b
          rw [if_neg hT, if_neg (Finset.singleton_ne_empty i)]
    have hg := (isCartesianCube_iff _).1 (h _ hf)
    have hfa : value (nerveMap f.monotone.functor) ⟨∅⟩ = a := by
      rw [value_nerveMap]
      show (if (∅ : Finset (Fin (n + 1))) = ∅ then a else b) = a
      exact if_pos rfl
    rw [value_comp, hfa] at hg
    refine hg.2 ?_
    rintro _ ⟨U, hU, rfl⟩
    rw [value_comp, value_nerveMap]
    have hfb : f U = b := if_neg hU.ne_empty
    rw [hfb]
  · intro h q _
    refine (isCartesianCube_iff _).2 ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      exact value_monotone _ (ULift.down_le.1 (Finset.empty_subset _))
    · refine (hy ⟨⟨{0}⟩, Finset.singleton_nonempty 0, rfl⟩).trans ?_
      rw [value_comp, value_comp]
      exact h _ _ (value_monotone q (ULift.down_le.1 (Finset.empty_subset _)))

/-- A map out of the nerve of a preorder with a greatest element `⊤` is `n`-reduced exactly when
its value at `⊤` is a greatest element. -/
theorem isNReduced_iff [OrderTop P] (n : ℕ+) (F : nerve P ⟶ nerve Q) :
    IsNReduced n F ↔ ∀ y, y ≤ value F ⊤ := by
  let E : (ihom (nerve P)).obj (nerve Q) ≅ nerve (P →o Q) := funIso
  have hE : ∀ v, nerveEquiv (E.hom.app _ v) = toOrderHom v := nerveEquiv_funHom
  have hS : ∀ v : ((ihom (nerve P)).obj (nerve Q)) _⦋0⦌,
      IsNExcisive (n - 1 : ℕ) (homOfVertex v) ↔ ∀ a b : P, a ≤ b → toOrderHom v b ≤ toOrderHom v a :=
    fun v ↦ isNExcisive_iff _ _
  have hF : ∀ a, toOrderHom (diagramVertex F) a = value F a := fun a ↦ by
    show value (homOfVertex _) a = _
    rw [NerveLimit.homOfVertex_diagramVertex]
  obtain ⟨G, hG⟩ : ∃ G, toOrderHom (P := P) (Q := Q) G = OrderHom.const P (value F ⊤) :=
    ⟨funInv.app _ (nerveEquiv.symm _), (toOrderHom_funInv _).trans (Equiv.apply_symm_apply _ _)⟩
  have hGS : IsNExcisive (n - 1 : ℕ) (homOfVertex G) :=
    (hS G).2 fun a b _ ↦ by rw [hG]; exact le_rfl
  have hFG : ∀ a, toOrderHom (diagramVertex F) a ≤ toOrderHom G a := fun a ↦ by
    rw [hF, hG]; exact value_monotone F le_top
  constructor
  · rintro ⟨c, hc, ht⟩ y
    obtain ⟨-, hle⟩ := (isReflection_iff E _ c).1 hc
    have h1 := hle G hGS (by rw [hE, hE]; exact hFG)
    have h2 := (isHomTerminal_iff E _).1 ht (OrderHom.const P y)
    rw [hE, hE, hG] at h1
    rw [hE] at h2
    exact (h2 ⊤).trans (h1 ⊤)
  · intro h
    obtain ⟨c, hc⟩ := exists_apex_eq E (yonedaEquiv.symm (diagramVertex F)) G fun t ↦ by
      rw [InitialVertex.yonedaEquiv_symm_app, hE, hE]
      exact hFG
    refine ⟨c, (isReflection_iff E _ c).2 ⟨hc.symm ▸ hGS, fun v hv hxv a ↦ ?_⟩,
      (isHomTerminal_iff E _).2 fun m a ↦ ?_⟩
    · rw [hE, hE] at hxv
      rw [hE, hE, hc, hG]
      exact ((hF ⊤).ge.trans (hxv ⊤)).trans ((hS v).1 hv a ⊤ le_top)
    · rw [hE, hc, hG]
      exact h _

end NerveFunction

end SSet
